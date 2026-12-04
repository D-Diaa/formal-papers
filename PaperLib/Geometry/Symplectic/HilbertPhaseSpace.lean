/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Geometry.Symplectic.StrongSymplectic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.PSeries

/-!
# Hilbert Skew-Adjoint Symplectic Forms, Canonical Phase Spaces, and Symplectomorphisms

This module constructs Riesz-induced differential two-forms `ω_J(u, v) = ⟪J u, v⟫_ℝ` on real
Hilbert spaces from bounded skew-adjoint operators `J` (`J† = -J`), develops the canonical
Hilbert phase space `H ⊕₂ H`, characterizes weak and strong nondegeneracy in terms of
`ker J = ⊥` and bounded invertibility of `J`, derives the Hilbert-gradient formulas
`X_H(u) = J⁻¹ ∇H(u)` and `{F, G}_{ω_J}(u) = ⟪∇F(u), J⁻¹ ∇G(u)⟫_ℝ`, establishes
self-adjointness of the Fréchet Hessian `D(∇V)(q)` of a `C²` functional on a real Hilbert space,
proves the operator-adjoint criterion `(DΦ_u)† J (DΦ_u) = J` for `C^n` Hilbert
symplectomorphisms, and constructs an explicit weak symplectic form on
`ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)` that is not strongly nondegenerate.

All results are proved under standard Lean axioms.

## Main definitions

* `SymplecticGeometry.hilbertSymplecticLinearAlt`, `SymplecticGeometry.hilbertSymplecticAlt`,
  `SymplecticGeometry.hilbertSmoothTwoForm`: algebraic, continuous, and constant smooth
  differential two-forms induced by a bounded skew-adjoint operator `J` on a real Hilbert space.
* `SymplecticGeometry.CanonicalPhaseSpace`, `SymplecticGeometry.canonicalPhaseJ`,
  `SymplecticGeometry.canonicalPhaseSmoothTwoForm`: the canonical Hilbert phase space
  `WithLp 2 (H × H)`, its orthogonal complex structure `J(q, p) = (-p, q)`, and its canonical
  smooth two-form.
* `SymplecticGeometry.ell2WeightCLM`, `SymplecticGeometry.ell2HarmonicSeq`,
  `SymplecticGeometry.ell2WeakPhaseJ`, `SymplecticGeometry.ell2WeakSmoothTwoForm`: the diagonal
  weight operator `(D x)_n = (n + 1)⁻¹ x_n` on `ℓ²(ℕ, ℝ)` and the induced weak symplectic form on
  `ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)`.

## Main results

* `SymplecticGeometry.isNondegenerate_hilbertSmoothTwoForm_iff`,
  `SymplecticGeometry.isStronglyNondegenerate_hilbertSmoothTwoForm_iff`,
  `SymplecticGeometry.isStronglySymplectic_hilbertSmoothTwoForm`: characterizations of weak and
  strong nondegeneracy and strong symplecticity of `ω_J`.
* `SymplecticGeometry.isStronglySymplectic_canonicalPhaseSmoothTwoForm`: strong symplecticity of
  the canonical Hilbert phase space `(H ⊕₂ H, ω_can)`.
* `SymplecticGeometry.hamiltonianVectorField_hilbertSmoothTwoForm`,
  `SymplecticGeometry.poissonBracket_hilbertSmoothTwoForm`: Hilbert-gradient formulas for
  Hamiltonian vector fields and Poisson brackets.
* `SymplecticGeometry.inner_fderiv_gradient_symm`,
  `SymplecticGeometry.isSelfAdjoint_fderiv_gradient`: symmetry and self-adjointness of the
  Fréchet Hessian `fderiv ℝ (gradient V) q` for a `C²` functional.
* `SymplecticGeometry.isSymplectomorphism_hilbertSmoothTwoForm_iff`,
  `SymplecticGeometry.isSymplectomorphism_toDiffeomorph_hilbertSmoothTwoForm_iff`:
  operator-adjoint characterizations of nonlinear and linear Hilbert symplectomorphisms.
* `SymplecticGeometry.isSymplectic_ell2WeakSmoothTwoForm`,
  `SymplecticGeometry.not_isStronglyNondegenerate_ell2WeakSmoothTwoForm`,
  `SymplecticGeometry.not_isStronglySymplectic_ell2WeakSmoothTwoForm`: separation of weak and
  strong symplecticity on `ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)`.

## References

* P. R. Chernoff and J. E. Marsden, *Properties of Infinite Dimensional Hamiltonian Systems*,
  Lecture Notes in Mathematics 425, Springer-Verlag, 1974.
* J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in
  Applied Mathematics 17, Springer, 1999.
* R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978.
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology lp

namespace SymplecticGeometry

/-! ### Hilbert skew-adjoint symplectic forms and Hilbert-gradient Hamiltonian vector fields -/

section HilbertSymplectic

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

private theorem inner_skewAdjoint_swap {J : P →L[ℝ] P}
    (hJ : ContinuousLinearMap.adjoint J = -J) (u v : P) : ⟪J v, u⟫_ℝ = -⟪J u, v⟫_ℝ := by
  calc
    ⟪J v, u⟫_ℝ = ⟪v, ContinuousLinearMap.adjoint J u⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right J v u).symm
    _ = ⟪v, -J u⟫_ℝ := by rw [hJ, neg_apply]
    _ = -⟪J u, v⟫_ℝ := by rw [inner_neg_right, real_inner_comm]

private theorem inner_skewAdjoint_self {J : P →L[ℝ] P}
    (hJ : ContinuousLinearMap.adjoint J = -J) (u : P) : ⟪J u, u⟫_ℝ = 0 := by
  have h1 := inner_skewAdjoint_swap hJ u u
  linarith

/-- The algebraic alternating two-form `ω_J(u, v) = ⟪J u, v⟫_ℝ` on a real Hilbert space `P`
induced by a bounded skew-adjoint operator `J` (`J† = -J`). -/
@[expose]
def hilbertSymplecticLinearAlt (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J) :
    P [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := ⟪J (v 0), v 1⟫_ℝ
  map_update_add' m i x y := by
    fin_cases i
    · simp [inner_add_left]
    · simp [inner_add_right]
  map_update_smul' m i c x := by
    fin_cases i
    · simp [inner_smul_left]
    · simp [inner_smul_right]
  map_eq_zero_of_eq' v i j hij hne := by
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact hij
      · exact hij.symm
      · exact absurd rfl hne
    rw [← h01]
    exact inner_skewAdjoint_self hJ (v 0)

/-- The continuous alternating two-form `ω_J(u, v) = ⟪J u, v⟫_ℝ` on a real Hilbert space `P`
induced by a bounded skew-adjoint operator `J` (`J† = -J`). -/
@[expose]
def hilbertSymplecticAlt (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J) :
    P [⋀^Fin 2]→L[ℝ] ℝ :=
  (hilbertSymplecticLinearAlt J hJ).mkContinuous ‖J‖ fun v ↦ by
    rw [Fin.prod_univ_two]
    calc
      ‖⟪J (v 0), v 1⟫_ℝ‖ ≤ ‖J (v 0)‖ * ‖v 1‖ := norm_inner_le_norm _ _
      _ ≤ (‖J‖ * ‖v 0‖) * ‖v 1‖ :=
        mul_le_mul_of_nonneg_right (J.le_opNorm (v 0)) (norm_nonneg _)
      _ = ‖J‖ * (‖v 0‖ * ‖v 1‖) := mul_assoc _ _ _

/-- Pointwise evaluation formula for `hilbertSymplecticAlt J hJ`. -/
theorem hilbertSymplecticAlt_def (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (v : Fin 2 → P) : hilbertSymplecticAlt J hJ v = ⟪J (v 0), v 1⟫_ℝ :=
  rfl

@[simp, grind =]
theorem hilbertSymplecticAlt_apply₂ (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (u v : P) : hilbertSymplecticAlt J hJ ![u, v] = ⟪J u, v⟫_ℝ :=
  rfl

/-- The constant smooth differential two-form on a real Hilbert space `P` induced by a bounded
skew-adjoint operator `J` (`J† = -J`), evaluating to `⟪J u, v⟫_ℝ` on every tangent fiber. -/
@[expose]
def hilbertSmoothTwoForm (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J) :
    SmoothTwoForm 𝓘(ℝ, P) P :=
  SmoothForm.const (hilbertSymplecticAlt J hJ)

/-- Definitional unfolding of `hilbertSmoothTwoForm J hJ` as a constant smooth two-form. -/
theorem hilbertSmoothTwoForm_def (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J) :
    hilbertSmoothTwoForm J hJ = SmoothForm.const (hilbertSymplecticAlt J hJ) :=
  rfl

/-- Under `NormedSpace.fromTangentSpace`, evaluating `hilbertSmoothTwoForm J hJ` on tangent
vectors computes `⟪J u, v⟫_ℝ`. -/
theorem fromTangentSpace_eval₂_hilbertSmoothTwoForm (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (x : P) (u v : TangentSpace 𝓘(ℝ, P) x) :
    SmoothBundleForm.eval₂ (hilbertSmoothTwoForm J hJ) x u v =
      ⟪J (NormedSpace.fromTangentSpace x u), NormedSpace.fromTangentSpace x v⟫_ℝ := by
  rw [SmoothBundleForm.eval₂_apply, hilbertSmoothTwoForm_def, SmoothForm.const_apply]
  rfl

@[simp, grind =]
theorem eval₂_hilbertSmoothTwoForm (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (x u v : P) :
    SmoothBundleForm.eval₂ (hilbertSmoothTwoForm J hJ) x u v = ⟪J u, v⟫_ℝ := by
  change SmoothBundleForm.eval₂ (hilbertSmoothTwoForm J hJ) x
      ((NormedSpace.fromTangentSpace x).symm u) ((NormedSpace.fromTangentSpace x).symm v) =
    ⟪J u, v⟫_ℝ
  rw [fromTangentSpace_eval₂_hilbertSmoothTwoForm, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- At every point `x : P`, the flat map of `hilbertSmoothTwoForm J hJ` factors through the
Fréchet–Riesz isomorphism `InnerProductSpace.toDual ℝ P` as `ω_J♭ = ℛ ∘ J` under the canonical
self-model tangent identification. -/
theorem fromTangentSpace_flat_hilbertSmoothTwoForm (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (x : P) :
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).arrowCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousLinearMap ∘L
        ((hilbertSmoothTwoForm J hJ).flat x ∘L
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap) =
      (InnerProductSpace.toDual ℝ P).toContinuousLinearEquiv.toContinuousLinearMap ∘L J := by
  ext u v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.refl_apply, SmoothTwoForm.flat_apply,
    fromTangentSpace_eval₂_hilbertSmoothTwoForm, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- At every point `x : P`, reading `TangentSpace 𝓘(ℝ, P) x` directly in the model space `P`, the
flat map of `hilbertSmoothTwoForm J hJ` is `(InnerProductSpace.toDual ℝ P) ∘L J`. -/
theorem flat_hilbertSmoothTwoForm (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (x : P) :
    ((hilbertSmoothTwoForm J hJ).flat x : P →L[ℝ] P →L[ℝ] ℝ) =
      (InnerProductSpace.toDual ℝ P).toContinuousLinearEquiv.toContinuousLinearMap ∘L J := by
  ext u v
  exact ((hilbertSmoothTwoForm J hJ).flat_apply x u v).trans
    (eval₂_hilbertSmoothTwoForm J hJ x u v)

/-- The constant smooth two-form `hilbertSmoothTwoForm J hJ` is closed. -/
theorem isClosed_hilbertSmoothTwoForm (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J) :
    (hilbertSmoothTwoForm J hJ).IsClosed :=
  SmoothForm.isClosed_const (hilbertSymplecticAlt J hJ)

/-- `hilbertSmoothTwoForm J hJ` is weakly (fiberwise) nondegenerate if and only if `ker J = ⊥`. -/
theorem isNondegenerate_hilbertSmoothTwoForm_iff (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) :
    (hilbertSmoothTwoForm J hJ).IsNondegenerate ↔ LinearMap.ker J.toLinearMap = ⊥ := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft, LinearMap.ker_eq_bot']
  constructor
  · intro h u hu
    have h0 := h 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : P)).symm u) fun v ↦ by
      rw [fromTangentSpace_eval₂_hilbertSmoothTwoForm, ContinuousLinearEquiv.apply_symm_apply]
      change ⟪J u, NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : P) v⟫_ℝ = 0
      rw [show J u = 0 from hu, inner_zero_left]
    exact (map_eq_zero_iff _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : P)).symm.injective).mp h0
  · intro h x u hu
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    rw [map_zero]
    apply h
    change J (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u) = 0
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have hself := hu ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (J (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u)))
    rwa [fromTangentSpace_eval₂_hilbertSmoothTwoForm, ContinuousLinearEquiv.apply_symm_apply]
      at hself

/-- `hilbertSmoothTwoForm J hJ` is strongly nondegenerate if and only if `J` is invertible as a
continuous linear map. -/
theorem isStronglyNondegenerate_hilbertSmoothTwoForm_iff (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) :
    (hilbertSmoothTwoForm J hJ).IsStronglyNondegenerate ↔ J.IsInvertible := by
  rw [SmoothTwoForm.isStronglyNondegenerate_iff]
  have heq (x : P) : ((hilbertSmoothTwoForm J hJ).flat x).IsInvertible ↔ J.IsInvertible := by
    have hflat := fromTangentSpace_flat_hilbertSmoothTwoForm J hJ x
    have h1 :
        (((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).arrowCongr
          (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousLinearMap ∘L
          ((hilbertSmoothTwoForm J hJ).flat x ∘L
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)).IsInvertible ↔
        ((InnerProductSpace.toDual ℝ P).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          J).IsInvertible := by
      rw [hflat]
    simpa only [ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] using h1
  exact ⟨fun h ↦ (heq 0).mp (h 0), fun h x ↦ (heq x).mpr h⟩

/-- Whenever `J` is skew-adjoint and invertible, `hilbertSmoothTwoForm J hJ` is strongly
symplectic. -/
theorem isStronglySymplectic_hilbertSmoothTwoForm (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible) :
    (hilbertSmoothTwoForm J hJ).IsStronglySymplectic :=
  ⟨isClosed_hilbertSmoothTwoForm J hJ,
    (isStronglyNondegenerate_hilbertSmoothTwoForm_iff J hJ).mpr hJ_inv⟩

/-- If `H : P → ℝ` has Hilbert gradient `g` at `u` and `J` is invertible, then the Hamiltonian
vector field of `H` with respect to `hilbertSmoothTwoForm J hJ` at `u` equals `J⁻¹ g`. -/
theorem hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt {J : P →L[ℝ] P}
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible) {H : P → ℝ} {g u : P}
    (hH : HasGradientAt H g u) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) u
      ((hilbertSmoothTwoForm J hJ).hamiltonianVectorField H u) = J.inverse g := by
  have hstrong := (isStronglyNondegenerate_hilbertSmoothTwoForm_iff J hJ).mpr hJ_inv
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine (hstrong.isInvertible_flat u).injective (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [hstrong.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply,
    mvfderiv_eq_fderiv_apply, hH.hasFDerivAt.fderiv,
    fromTangentSpace_eval₂_hilbertSmoothTwoForm, ContinuousLinearEquiv.apply_symm_apply,
    hJ_inv.self_apply_inverse]
  exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) u v ▸ rfl)

/-- **Hilbert-gradient Hamiltonian vector field formula**: for an invertible skew-adjoint operator
`J : P →L[ℝ] P` and a function `H : P → ℝ` differentiable at `u`, the Hamiltonian vector field of
`H` at `u` is `X_H(u) = J⁻¹ (∇H(u))`. -/
theorem hamiltonianVectorField_hilbertSmoothTwoForm (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible) {H : P → ℝ} {u : P}
    (hH : DifferentiableAt ℝ H u) :
    ((hilbertSmoothTwoForm J hJ).hamiltonianVectorField H u : P) = J.inverse (gradient H u) :=
  hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt hJ hJ_inv hH.hasGradientAt

/-- Applying `J` to the Hamiltonian vector field of a differentiable function `H : P → ℝ` at `u`
recovers the Hilbert gradient `∇H(u)`. -/
theorem apply_hamiltonianVectorField_hilbertSmoothTwoForm (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible) {H : P → ℝ} {u : P}
    (hH : DifferentiableAt ℝ H u) :
    J ((hilbertSmoothTwoForm J hJ).hamiltonianVectorField H u) = gradient H u := by
  change J (NormedSpace.fromTangentSpace (𝕜 := ℝ) u
    ((hilbertSmoothTwoForm J hJ).hamiltonianVectorField H u)) = gradient H u
  rw [hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt hJ hJ_inv hH.hasGradientAt,
    hJ_inv.self_apply_inverse]

/-- **Hilbert-gradient Poisson bracket formula**: for an invertible skew-adjoint operator
`J : P →L[ℝ] P` and functions `F, G : P → ℝ` differentiable at `u`,
`{F, G}_{ω_J}(u) = ⟪∇F(u), J⁻¹ (∇G(u))⟫_ℝ`. -/
theorem poissonBracket_hilbertSmoothTwoForm (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible) {F G : P → ℝ} {u : P}
    (hF : DifferentiableAt ℝ F u) (hG : DifferentiableAt ℝ G u) :
    (hilbertSmoothTwoForm J hJ).poissonBracket F G u =
      ⟪gradient F u, J.inverse (gradient G u)⟫_ℝ := by
  rw [SmoothTwoForm.poissonBracket_def, fromTangentSpace_eval₂_hilbertSmoothTwoForm,
    hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt hJ hJ_inv hF.hasGradientAt,
    hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt hJ hJ_inv hG.hasGradientAt,
    hJ_inv.self_apply_inverse]

/-! ### Self-adjointness of the Fréchet Hessian on a real Hilbert space -/

/-- For a functional `V : P → ℝ` whose Fréchet derivative `fderiv ℝ V` is differentiable at `q`,
the inner product `⟪D(∇V)(q) h, k⟫_ℝ` equals the second Fréchet derivative `D²V(q)(h, k)`. -/
theorem inner_fderiv_gradient_eq_fderiv_fderiv {V : P → ℝ} {q : P}
    (hV : DifferentiableAt ℝ (fderiv ℝ V) q) (h k : P) :
    ⟪fderiv ℝ (gradient V) q h, k⟫_ℝ = fderiv ℝ (fderiv ℝ V) q h k := by
  let L : StrongDual ℝ P →L[ℝ] P :=
    (InnerProductSpace.toDual ℝ P).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad : gradient V = L ∘ fderiv ℝ V := rfl
  have hfg : fderiv ℝ (gradient V) q = L.comp (fderiv ℝ (fderiv ℝ V) q) := by
    rw [hgrad]
    exact (L.hasFDerivAt.comp q hV.hasFDerivAt).fderiv
  rw [hfg, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ P).symm (fderiv ℝ (fderiv ℝ V) q h), k⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]

/-- Symmetry of the Fréchet Hessian of a `C²` functional `V : P → ℝ` on a real Hilbert space:
`⟪D(∇V)(q) h, k⟫_ℝ = ⟪h, D(∇V)(q) k⟫_ℝ`. -/
theorem inner_fderiv_gradient_symm {V : P → ℝ} {q : P} (hV : ContDiffAt ℝ 2 V q) (h k : P) :
    ⟪fderiv ℝ (gradient V) q h, k⟫_ℝ = ⟪h, fderiv ℝ (gradient V) q k⟫_ℝ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ V) q :=
    (hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [inner_fderiv_gradient_eq_fderiv_fderiv hd h k,
    real_inner_comm (fderiv ℝ (gradient V) q k) h,
    inner_fderiv_gradient_eq_fderiv_fderiv hd k h]
  exact (hV.isSymmSndFDerivAt (by simp)).eq h k

/-- **Self-adjointness of the Fréchet Hessian**: if `V : P → ℝ` is `C²` at `q` on a real Hilbert
space `P`, then its Fréchet Hessian operator `fderiv ℝ (gradient V) q : P →L[ℝ] P` is
self-adjoint. -/
theorem isSelfAdjoint_fderiv_gradient {V : P → ℝ} {q : P} (hV : ContDiffAt ℝ 2 V q) :
    ContinuousLinearMap.adjoint (fderiv ℝ (gradient V) q) = fderiv ℝ (gradient V) q := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro h k
  exact inner_fderiv_gradient_symm hV h k

/-! ### Operator-adjoint characterization of Hilbert symplectomorphisms -/

/-- **Hilbert-adjoint characterization of `C^n` symplectomorphisms**: a `C^n` self-diffeomorphism
`Φ` of a real Hilbert space `P` preserves `hilbertSmoothTwoForm J hJ` if and only if its Fréchet
derivative satisfies `(DΦ_u)† J (DΦ_u) = J` at every `u ∈ P`. -/
theorem isSymplectomorphism_hilbertSmoothTwoForm_iff (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) {n : ℕ∞ω} (Φ : P ≃ₘ^n⟮𝓘(ℝ, P), 𝓘(ℝ, P)⟯ P) :
    (hilbertSmoothTwoForm J hJ).IsSymplectomorphism Φ ↔
      ∀ u : P, ContinuousLinearMap.adjoint (fderiv ℝ Φ u) ∘L J ∘L fderiv ℝ Φ u = J := by
  rw [SmoothTwoForm.isSymplectomorphism_iff_eval₂_mfderiv]
  have hmf (u : P) (z : TangentSpace 𝓘(ℝ, P) u) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ u) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) Φ u z) =
        fderiv ℝ Φ u (NormedSpace.fromTangentSpace (𝕜 := ℝ) u z) := by
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have key (u : P) (v w : TangentSpace 𝓘(ℝ, P) u) :
      SmoothBundleForm.eval₂ (hilbertSmoothTwoForm J hJ) (Φ u)
        (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) Φ u v) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) Φ u w) =
        ⟪(ContinuousLinearMap.adjoint (fderiv ℝ Φ u) ∘L J ∘L fderiv ℝ Φ u)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) u v),
          NormedSpace.fromTangentSpace (𝕜 := ℝ) u w⟫_ℝ := by
    rw [fromTangentSpace_eval₂_hilbertSmoothTwoForm, hmf u v, hmf u w,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
  constructor
  · intro h u
    ext v
    refine ext_inner_right ℝ fun w ↦ ?_
    have hv := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).apply_symm_apply v
    have hw := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).apply_symm_apply w
    have huv := h u ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm w)
    rwa [key, fromTangentSpace_eval₂_hilbertSmoothTwoForm, hv, hw] at huv
  · intro h u v w
    rw [key u v w, h u, fromTangentSpace_eval₂_hilbertSmoothTwoForm]

/-- Linear specialization: a bounded linear automorphism `S : P ≃L[ℝ] P` defines a
symplectomorphism `S.toDiffeomorph` for `hilbertSmoothTwoForm J hJ` if and only if
`S† ∘L J ∘L S = J`. -/
theorem isSymplectomorphism_toDiffeomorph_hilbertSmoothTwoForm_iff (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (S : P ≃L[ℝ] P) :
    (hilbertSmoothTwoForm J hJ).IsSymplectomorphism S.toDiffeomorph ↔
      ContinuousLinearMap.adjoint S.toContinuousLinearMap ∘L J ∘L
        S.toContinuousLinearMap = J := by
  rw [isSymplectomorphism_hilbertSmoothTwoForm_iff]
  have hf (u : P) : fderiv ℝ (S.toDiffeomorph : P → P) u = S.toContinuousLinearMap :=
    S.toContinuousLinearMap.fderiv
  simp_rw [hf]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

end HilbertSymplectic

/-! ### Canonical Hilbert phase space `H ⊕₂ H` -/

section CanonicalPhaseSpace

/-- The **canonical phase space** `H ⊕₂ H` over a space `H`, realized as the `L²`-product
`WithLp 2 (H × H)`. -/
abbrev CanonicalPhaseSpace (H : Type*) := WithLp 2 (H × H)

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The canonical orthogonal complex structure `J(q, p) = (-p, q)` on `CanonicalPhaseSpace H`,
bundled as a linear isometric equivalence. -/
@[expose]
def canonicalPhaseJ : CanonicalPhaseSpace H ≃ₗᵢ[ℝ] CanonicalPhaseSpace H where
  toFun u := WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1)
  invFun u := WithLp.toLp 2 (u.ofLp.2, -u.ofLp.1)
  map_add' u v := WithLp.ofLp_injective 2 <| Prod.ext (by simp [add_comm]) (by simp)
  map_smul' c u := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  left_inv u := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  right_inv u := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

@[simp, grind =]
theorem canonicalPhaseJ_apply (u : CanonicalPhaseSpace H) :
    canonicalPhaseJ H u = WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1) :=
  rfl

@[simp, grind =]
theorem canonicalPhaseJ_symm_apply (u : CanonicalPhaseSpace H) :
    (canonicalPhaseJ H).symm u = WithLp.toLp 2 (u.ofLp.2, -u.ofLp.1) :=
  rfl

/-- On a complete real inner product space `H`, the canonical complex structure
`canonicalPhaseJ H` is skew-adjoint: `J† = -J`. -/
theorem adjoint_canonicalPhaseJ [CompleteSpace H] :
    ContinuousLinearMap.adjoint
        (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap =
      -(canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  change ⟪-canonicalPhaseJ H u, v⟫_ℝ = ⟪u, canonicalPhaseJ H v⟫_ℝ
  rw [inner_neg_left, canonicalPhaseJ_apply, canonicalPhaseJ_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [inner_neg_left, inner_neg_right]
  ring

/-- The **canonical smooth two-form** `ω((q, p), (q', p')) = ⟪q, p'⟫_ℝ - ⟪p, q'⟫_ℝ` on the
canonical Hilbert phase space `CanonicalPhaseSpace H`. -/
@[expose]
def canonicalPhaseSmoothTwoForm [CompleteSpace H] :
    SmoothTwoForm 𝓘(ℝ, CanonicalPhaseSpace H) (CanonicalPhaseSpace H) :=
  hilbertSmoothTwoForm (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap
    (adjoint_canonicalPhaseJ H)

/-- Definitional unfolding of `canonicalPhaseSmoothTwoForm H` as a Hilbert skew-adjoint two-form. -/
theorem canonicalPhaseSmoothTwoForm_def [CompleteSpace H] :
    canonicalPhaseSmoothTwoForm H =
      hilbertSmoothTwoForm (canonicalPhaseJ H).toContinuousLinearEquiv.toContinuousLinearMap
        (adjoint_canonicalPhaseJ H) :=
  rfl

@[simp, grind =]
theorem eval₂_canonicalPhaseSmoothTwoForm [CompleteSpace H]
    (x u v : CanonicalPhaseSpace H) :
    SmoothBundleForm.eval₂ (canonicalPhaseSmoothTwoForm H) x u v =
      ⟪u.ofLp.1, v.ofLp.2⟫_ℝ - ⟪u.ofLp.2, v.ofLp.1⟫_ℝ := by
  rw [canonicalPhaseSmoothTwoForm_def, eval₂_hilbertSmoothTwoForm]
  change ⟪canonicalPhaseJ H u, v⟫_ℝ = _
  rw [canonicalPhaseJ_apply, WithLp.prod_inner_apply]
  simp only [inner_neg_left]
  ring

/-- The canonical Hilbert phase space `(H ⊕₂ H, ω_can)` is strongly symplectic. -/
theorem isStronglySymplectic_canonicalPhaseSmoothTwoForm [CompleteSpace H] :
    (canonicalPhaseSmoothTwoForm H).IsStronglySymplectic :=
  isStronglySymplectic_hilbertSmoothTwoForm _ _ ContinuousLinearMap.isInvertible_equiv

end CanonicalPhaseSpace

/-! ### Infinite-dimensional weak symplectic form that is not strongly nondegenerate -/

section WeakNotStrongEll2

private theorem ell2Weight_term_bound (n : ℕ) (t : ℝ) :
    ‖((n : ℝ) + 1)⁻¹ * t‖ ^ (2 : ENNReal).toReal ≤ ‖t‖ ^ (2 : ENNReal).toReal := by
  have hp : (2 : ENNReal).toReal = 2 := by simp
  rw [hp, Real.rpow_two, Real.rpow_two, norm_mul]
  have hw0 : 0 ≤ ‖((n : ℝ) + 1)⁻¹‖ := norm_nonneg _
  have hw : ‖((n : ℝ) + 1)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmul : ‖((n : ℝ) + 1)⁻¹‖ * ‖t‖ ≤ ‖t‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg t)
  exact pow_le_pow_left₀ (mul_nonneg hw0 (norm_nonneg t)) hmul 2

/-- Coordinatewise multiplication by `(n + 1)⁻¹` preserves membership in `ℓ²(ℕ, ℝ)`. -/
theorem memℓp_ell2Weight (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * x n) 2 :=
  memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ell2Weight_term_bound n _)
    ((lp.memℓp x).summable (by simp)))

/-- The bounded diagonal weight operator `D : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)` multiplying coordinate `n`
by `(n + 1)⁻¹`. -/
@[expose]
def ell2WeightCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * x n, memℓp_ell2Weight x⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change ((n : ℝ) + 1)⁻¹ * (x n + y n) = ((n : ℝ) + 1)⁻¹ * x n + ((n : ℝ) + 1)⁻¹ * y n
        ring
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change ((n : ℝ) + 1)⁻¹ * (c * x n) = c * (((n : ℝ) + 1)⁻¹ * x n)
        ring }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg x) fun s ↦ ?_
      exact (Finset.sum_le_sum fun n _ ↦ ell2Weight_term_bound n (x n)).trans
        (lp.sum_rpow_le_norm_rpow (by simp) x s))

@[simp, grind =]
theorem ell2WeightCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ell2WeightCLM x n = ((n : ℝ) + 1)⁻¹ * x n :=
  rfl

/-- The operator norm of `ell2WeightCLM` is at most `1`. -/
theorem norm_ell2WeightCLM_le : ‖ell2WeightCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The diagonal weight operator `ell2WeightCLM` on `ℓ²(ℕ, ℝ)` is self-adjoint. -/
@[simp]
theorem adjoint_ell2WeightCLM :
    ContinuousLinearMap.adjoint ell2WeightCLM = ell2WeightCLM := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [ell2WeightCLM_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- The diagonal weight operator `ell2WeightCLM` is injective (`ker = ⊥`). -/
theorem ker_ell2WeightCLM : LinearMap.ker ell2WeightCLM.toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  refine lp.ext (funext fun n ↦ ?_)
  have hn : ell2WeightCLM x n = (0 : lp (fun _ : ℕ ↦ ℝ) 2) n := congrArg (fun z ↦ z n) hx
  simp only [ell2WeightCLM_apply, lp.coeFn_zero, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at hn
  exact hn.resolve_left (by positivity)

/-- The harmonic sequence `y_n = (n + 1)⁻¹` in `ℓ²(ℕ, ℝ)`. -/
@[expose]
def ell2HarmonicSeq : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, by
    refine memℓp_gen ?_
    have hsum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    refine hsum.congr fun n ↦ ?_
    have hp : (2 : ENNReal).toReal = 2 := by simp
    rw [hp, Real.rpow_two, Real.norm_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one,
      inv_pow]⟩

@[simp, grind =]
theorem ell2HarmonicSeq_apply (n : ℕ) : ell2HarmonicSeq n = ((n : ℝ) + 1)⁻¹ :=
  rfl

/-- The harmonic sequence `ell2HarmonicSeq` does not lie in the range of `ell2WeightCLM`, because
any preimage would equal the constant sequence `1`, which is not in `ℓ²(ℕ, ℝ)`. -/
theorem ell2HarmonicSeq_notMem_range_ell2WeightCLM :
    ell2HarmonicSeq ∉ Set.range ell2WeightCLM := by
  rintro ⟨x, hx⟩
  have hx1 : ∀ n : ℕ, x n = 1 := fun n ↦ by
    have hn : ell2WeightCLM x n = ell2HarmonicSeq n := congrArg (fun z ↦ z n) hx
    simp only [ell2WeightCLM_apply, ell2HarmonicSeq_apply] at hn
    have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact mul_left_cancel₀ hne (hn.trans (mul_one _).symm)
  have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp x).summable (by simp)
  have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine hsum.congr fun n ↦ ?_
    simp [hx1 n]
  exact zero_ne_one (tendsto_nhds_unique hconst.tendsto_atTop_zero tendsto_const_nhds)

/-- `ell2WeightCLM` is not surjective on `ℓ²(ℕ, ℝ)`. -/
theorem not_surjective_ell2WeightCLM : ¬Function.Surjective ell2WeightCLM := by
  intro hsurj
  exact ell2HarmonicSeq_notMem_range_ell2WeightCLM (hsurj ell2HarmonicSeq)

/-- `ell2WeightCLM` is not invertible as a bounded linear operator on `ℓ²(ℕ, ℝ)`. -/
theorem not_isInvertible_ell2WeightCLM : ¬ell2WeightCLM.IsInvertible :=
  fun hinv ↦ not_surjective_ell2WeightCLM hinv.surjective

/-- The weighted skew-adjoint phase operator `J_w(q, p) = (-D p, D q)` on
`CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
@[expose]
def ell2WeakPhaseJ :
    CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ]
      CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
      (lp (fun _ : ℕ ↦ ℝ) 2)).symm.toContinuousLinearMap ∘L
    ((-ell2WeightCLM).comp (WithLp.sndL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2))).prod
      (ell2WeightCLM.comp (WithLp.fstL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)))

@[simp, grind =]
theorem ell2WeakPhaseJ_apply (u : CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2)) :
    ell2WeakPhaseJ u = WithLp.toLp 2 (-ell2WeightCLM u.ofLp.2, ell2WeightCLM u.ofLp.1) :=
  rfl

/-- `ell2WeakPhaseJ` is skew-adjoint on `ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)`. -/
@[simp]
theorem adjoint_ell2WeakPhaseJ :
    ContinuousLinearMap.adjoint ell2WeakPhaseJ = -ell2WeakPhaseJ := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [neg_apply, inner_neg_left, ell2WeakPhaseJ_apply, ell2WeakPhaseJ_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [inner_neg_left, inner_neg_right]
  have hsymm (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
      ⟪ell2WeightCLM x, y⟫_ℝ = ⟪x, ell2WeightCLM y⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_ell2WeightCLM]
  rw [hsymm u.ofLp.2 v.ofLp.1, hsymm u.ofLp.1 v.ofLp.2]
  ring

/-- `ell2WeakPhaseJ` has trivial kernel (`ker = ⊥`). -/
theorem ker_ell2WeakPhaseJ : LinearMap.ker ell2WeakPhaseJ.toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have h1 : -ell2WeightCLM u.ofLp.2 = 0 := congrArg (fun z ↦ z.ofLp.1) hu
  have h2 : ell2WeightCLM u.ofLp.1 = 0 := congrArg (fun z ↦ z.ofLp.2) hu
  have hu2 : u.ofLp.2 = 0 :=
    (LinearMap.ker_eq_bot'.mp ker_ell2WeightCLM) u.ofLp.2 (neg_eq_zero.mp h1)
  have hu1 : u.ofLp.1 = 0 := (LinearMap.ker_eq_bot'.mp ker_ell2WeightCLM) u.ofLp.1 h2
  exact WithLp.ofLp_injective 2 (Prod.ext hu1 hu2)

/-- `ell2WeakPhaseJ` is not surjective on `ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)`. -/
theorem not_surjective_ell2WeakPhaseJ : ¬Function.Surjective ell2WeakPhaseJ := by
  intro hsurj
  obtain ⟨u, hu⟩ := hsurj (WithLp.toLp 2 (0, ell2HarmonicSeq))
  have h2 : ell2WeightCLM u.ofLp.1 = ell2HarmonicSeq := congrArg (fun z ↦ z.ofLp.2) hu
  exact ell2HarmonicSeq_notMem_range_ell2WeightCLM ⟨u.ofLp.1, h2⟩

/-- `ell2WeakPhaseJ` is not invertible as a bounded linear operator. -/
theorem not_isInvertible_ell2WeakPhaseJ : ¬ell2WeakPhaseJ.IsInvertible :=
  fun hinv ↦ not_surjective_ell2WeakPhaseJ hinv.surjective

/-- The smooth differential two-form `ω_w((q, p), (q', p')) = ⟪D q, p'⟫ - ⟪D p, q'⟫` on
`ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)`, providing a canonical infinite-dimensional weak symplectic form that fails
to be strongly nondegenerate. -/
@[expose]
def ell2WeakSmoothTwoForm :
    SmoothTwoForm 𝓘(ℝ, CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2))
      (CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  hilbertSmoothTwoForm ell2WeakPhaseJ adjoint_ell2WeakPhaseJ

/-- Definitional unfolding of `ell2WeakSmoothTwoForm` as a Hilbert skew-adjoint two-form. -/
theorem ell2WeakSmoothTwoForm_def :
    ell2WeakSmoothTwoForm = hilbertSmoothTwoForm ell2WeakPhaseJ adjoint_ell2WeakPhaseJ :=
  rfl

@[simp, grind =]
theorem eval₂_ell2WeakSmoothTwoForm
    (x u v : CanonicalPhaseSpace (lp (fun _ : ℕ ↦ ℝ) 2)) :
    SmoothBundleForm.eval₂ ell2WeakSmoothTwoForm x u v =
      ⟪ell2WeightCLM u.ofLp.1, v.ofLp.2⟫_ℝ - ⟪ell2WeightCLM u.ofLp.2, v.ofLp.1⟫_ℝ := by
  rw [ell2WeakSmoothTwoForm_def, eval₂_hilbertSmoothTwoForm]
  simp only [ell2WeakPhaseJ_apply, WithLp.prod_inner_apply, inner_neg_left]
  ring

/-- `ell2WeakSmoothTwoForm` is a (weak) symplectic form on `ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)`: it is closed
and fiberwise nondegenerate. -/
theorem isSymplectic_ell2WeakSmoothTwoForm : ell2WeakSmoothTwoForm.IsSymplectic :=
  ⟨isClosed_hilbertSmoothTwoForm _ _,
    (isNondegenerate_hilbertSmoothTwoForm_iff _ _).mpr ker_ell2WeakPhaseJ⟩

/-- `ell2WeakSmoothTwoForm` is **not** strongly nondegenerate on `ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)`. -/
theorem not_isStronglyNondegenerate_ell2WeakSmoothTwoForm :
    ¬ell2WeakSmoothTwoForm.IsStronglyNondegenerate := by
  rw [ell2WeakSmoothTwoForm_def, isStronglyNondegenerate_hilbertSmoothTwoForm_iff]
  exact not_isInvertible_ell2WeakPhaseJ

/-- `ell2WeakSmoothTwoForm` is symplectic yet not strongly symplectic on
`ℓ²(ℕ, ℝ) ⊕₂ ℓ²(ℕ, ℝ)`. -/
theorem not_isStronglySymplectic_ell2WeakSmoothTwoForm :
    ¬ell2WeakSmoothTwoForm.IsStronglySymplectic :=
  fun h ↦ not_isStronglyNondegenerate_ell2WeakSmoothTwoForm h.isStronglyNondegenerate

end WeakNotStrongEll2

end SymplecticGeometry

end
