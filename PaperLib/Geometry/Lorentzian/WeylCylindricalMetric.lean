/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.VectorField.AddCircle
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Weyl Cylindrical Spacetimes: Manifold, Diagonal Metric, and Killing Symmetries

This module constructs the four-dimensional Weyl cylindrical spacetime manifold
`WeylCylindricalSpace = ℝ × WeylPosReal × WeylAngleCircle × ℝ` (`(t, ρ, φ, z)` with `ρ > 0`
and `φ ∈ ℝ ⧸ 2πℤ`), equips it with the general time-dependent diagonal Weyl cylindrical metric
$$ds^2 = e^{2(\gamma - \psi)}(-dt^2 + d\rho^2) + \rho^2 e^{-2\psi} d\phi^2 + e^{2\psi} dz^2,$$
establishes Lorentzian signature `(3, 1)` everywhere via a global pseudo-orthonormal tetrad, and
proves commutation, causal character, and Killing symmetry characterizations for the coordinate
vector fields `(∂_t, ∂_ρ, ∂_φ, ∂_z)`.

## Main declarations

* `WeylPosReal`, `WeylAngleCircle`, `WeylCylindricalSpace`, `weylModel`, `weylCoordEquiv`,
  `weylCoordBasis`, `weylCoordBasisAt`, `symmL_trivializationAt_weylCylindricalSpace`,
  `trivializationAt_weylCylindricalSpace_symm`, `localFrame_weylCylindricalSpace`.
* `weylDiagWeight`, `weylCylindricalMetric`, `weylCylindricalMetric_def`,
  `weylCylindricalMetric_apply`, `weylCylindricalMetric_basis`, `weylTetradBasis`,
  `weylCylindricalMetric_weylTetradBasis`, `signature_weylCylindricalMetric`,
  `isLorentzianMetric_weylCylindricalMetric`.
* `weylDt`, `weylDrho`, `weylDphi`, `weylDz`, `weylCoordField`, `mlieBracket_weylCoordField`,
  `mlieBracket_weylDphi_weylDz`, `isTimelikeVector_weylDt`, `isSpacelikeVector_weylDrho`,
  `isSpacelikeVector_weylDphi`, `isSpacelikeVector_weylDz`, `isKillingField_weylDphi`,
  `isKillingField_weylDz`, `isKillingField_weylDt_iff`,
  `not_isKillingField_weylDt_of_deriv_ne_zero`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti.Manifold VectorField
open scoped ContDiff Matrix Manifold Topology

noncomputable section

namespace Lorentzian

/-! ### 1. Genuine Cylindrical 4-Manifold and Coordinate Basis -/

/-- Positivity of the angular period `2π` for `WeylAngleCircle = AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoMulPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The positive radial half-line `(0, ∞)` as an open submanifold of `ℝ`. -/
@[expose] def WeylPosReal : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩

@[simp] theorem mem_weylPosReal_iff (r : ℝ) : r ∈ WeylPosReal ↔ 0 < r := Iff.rfl

/-- Positivity of the radial coordinate `ρ : WeylPosReal`. -/
theorem weylPosReal_pos (ρ : WeylPosReal) : (0 : ℝ) < (ρ : ℝ) := ρ.2

/-- The angular circle `ℝ ⧸ 2πℤ`. -/
abbrev WeylAngleCircle : Type := AddCircle (2 * Real.pi)

/-- The four-dimensional Weyl cylindrical spacetime `ℝ × (0, ∞) × (ℝ ⧸ 2πℤ) × ℝ`. -/
abbrev WeylCylindricalSpace : Type := ℝ × WeylPosReal × WeylAngleCircle × ℝ

/-- Product model with corners for `WeylCylindricalSpace`. -/
abbrev weylModel := 𝓘(ℝ).prod (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))

/-- Coordinate equivalence `(ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
@[expose] def weylCoordEquiv : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v.1, v.2.1, v.2.2.1, v.2.2.2]
  invFun c := (c 0, c 1, c 2, c 3)
  left_inv _ := rfl
  right_inv c := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem weylCoordEquiv_apply (v : ℝ × ℝ × ℝ × ℝ) :
    weylCoordEquiv v = ![v.1, v.2.1, v.2.2.1, v.2.2.2] := rfl

@[simp, grind =] theorem weylCoordEquiv_symm_apply (c : Fin 4 → ℝ) :
    weylCoordEquiv.symm c = (c 0, c 1, c 2, c 3) := rfl

/-- The canonical coordinate basis `(∂_t, ∂_ρ, ∂_φ, ∂_z)` of `ℝ × ℝ × ℝ × ℝ`. -/
@[expose] def weylCoordBasis : Module.Basis (Fin 4) ℝ (ℝ × ℝ × ℝ × ℝ) :=
  Module.Basis.ofEquivFun weylCoordEquiv

@[simp, grind =] theorem weylCoordBasis_zero : weylCoordBasis 0 = (1, 0, 0, 0) := by
  ext <;> simp [weylCoordBasis]

@[simp, grind =] theorem weylCoordBasis_one : weylCoordBasis 1 = (0, 1, 0, 0) := by
  ext <;> simp [weylCoordBasis]

@[simp, grind =] theorem weylCoordBasis_two : weylCoordBasis 2 = (0, 0, 1, 0) := by
  ext <;> simp [weylCoordBasis]

@[simp, grind =] theorem weylCoordBasis_three : weylCoordBasis 3 = (0, 0, 0, 1) := by
  ext <;> simp [weylCoordBasis]

@[simp, grind =] theorem weylCoordBasis_repr_apply (v : ℝ × ℝ × ℝ × ℝ) (i : Fin 4) :
    weylCoordBasis.repr v i = ![v.1, v.2.1, v.2.2.1, v.2.2.2] i := by
  simp [weylCoordBasis]

private theorem symmL_trivializationAt_weylPosReal (ρ₀ ρ : WeylPosReal) (v : ℝ) :
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) ρ₀).symmL ℝ ρ v = v := by
  have hmem : ρ ∈ (extChartAt 𝓘(ℝ) ρ₀).source := by
    simp [TopologicalSpace.Opens.chartAt_eq]
  rw [← inverse_mfderiv_extChartAt (I := 𝓘(ℝ)) ρ₀ hmem, ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := 𝓘(ℝ)) hmem)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ)) hmem)]
  have hsymm :
      ((Subtype.val : WeylPosReal → ℝ) ∘ (extChartAt 𝓘(ℝ) ρ₀).symm) =ᶠ[𝓝 (ρ : ℝ)] id := by
    filter_upwards [isOpen_Ioi.mem_nhds ρ.2] with z hz
    exact TopologicalSpace.Opens.coe_extChartAt_symm_apply WeylPosReal ρ₀
      (by rw [TopologicalSpace.Opens.extChartAt_opens_target]; exact hz)
  have hext : extChartAt 𝓘(ℝ) ρ₀ ρ = (ρ : ℝ) := by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val ∘ (extChartAt 𝓘(ℝ) ρ₀).symm) (ρ : ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [hsymm.mfderiv_eq]; exact mfderiv_id
  rw [hext, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) ρ₀).symm (ρ : ℝ) :=
    (mdifferentiableWithinAt_extChartAt_symm
      (by rw [TopologicalSpace.Opens.extChartAt_opens_target]; exact ρ.2)).mdifferentiableAt
      (by simp)
  have hcomp := mfderiv_comp (ρ : ℝ)
    (contMDiff_subtype_val.mdifferentiableAt (n := (∞ : ℕ∞ω)) (by simp)) hmd
  rw [mfderiv_subtype_val] at hcomp
  have hv := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) (hcomp.symm.trans hmf)
  change (tangentSpaceOpenEquiv _)
    ((mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) ρ₀).symm (ρ : ℝ)) v) = v at hv
  rwa [tangentSpaceOpenEquiv_apply] at hv

private theorem symmL_trivializationAt_weylAngleCircle {φ₀ φ : WeylAngleCircle}
    (hφ : φ ∈ (extChartAt 𝓘(ℝ) φ₀).source) (v : ℝ) :
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) φ₀).symmL ℝ φ v = v := by
  rw [← inverse_mfderiv_extChartAt (I := 𝓘(ℝ)) φ₀ hφ, ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := 𝓘(ℝ)) hφ)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ)) hφ),
    modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v)
    (AddCircle.mfderiv_extChartAt_symm φ₀ ((extChartAt 𝓘(ℝ) φ₀).map_source hφ))

/-- On `WeylCylindricalSpace`, the inverse of the canonical tangent-bundle trivialization at any
chart centre `x₀` acts as the identity on `ℝ × ℝ × ℝ × ℝ` throughout the chart source. -/
theorem symmL_trivializationAt_weylCylindricalSpace {x₀ y : WeylCylindricalSpace}
    (hy : y ∈ (extChartAt weylModel x₀).source) (v : ℝ × ℝ × ℝ × ℝ) :
    (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel) x₀).symmL ℝ y v = v := by
  have hy' : y ∈ (chartAt (ModelProd ℝ (ModelProd ℝ (ModelProd ℝ ℝ))) x₀).source := by
    simpa [extChartAt_source] using hy
  have hy12 : y.1 ∈ (chartAt ℝ x₀.1).source ∧
      y.2 ∈ (chartAt (ModelProd ℝ (ModelProd ℝ ℝ)) x₀.2).source := by
    simpa [prodChartedSpace_chartAt] using hy'
  have hy23 :
      y.2.1 ∈ (chartAt ℝ x₀.2.1).source ∧ y.2.2 ∈ (chartAt (ModelProd ℝ ℝ) x₀.2.2).source := by
    simpa [prodChartedSpace_chartAt] using hy12.2
  have hyφ : y.2.2.1 ∈ (extChartAt 𝓘(ℝ) x₀.2.2.1).source := by
    rw [extChartAt_source]
    exact (by simpa [prodChartedSpace_chartAt] using hy23.2 :
      y.2.2.1 ∈ (chartAt ℝ x₀.2.2.1).source ∧ y.2.2.2 ∈ (chartAt ℝ x₀.2.2.2).source).1
  have h0 := tangentSpaceProdEquiv_symmL_trivializationAt
    (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) hy' v
  have h1 := tangentSpaceProdEquiv_symmL_trivializationAt
    (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod 𝓘(ℝ)) hy12.2 v.2
  have h2 := tangentSpaceProdEquiv_symmL_trivializationAt
    (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) hy23.2 v.2.2
  rw [tangentSpaceProdEquiv_apply] at h0 h1 h2
  rw [h0, h1, h2]
  simp only [TangentBundle.symmL_model_space]
  exact Prod.ext rfl (Prod.ext (symmL_trivializationAt_weylPosReal _ _ _)
    (Prod.ext (symmL_trivializationAt_weylAngleCircle hyφ _) rfl))

/-- On `WeylCylindricalSpace`, `trivializationAt ... x₀` acts symmetrically as the identity. -/
theorem trivializationAt_weylCylindricalSpace_symm {x₀ y : WeylCylindricalSpace}
    (hy : y ∈ (extChartAt weylModel x₀).source) (v : ℝ × ℝ × ℝ × ℝ) :
    (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel) x₀).symm y v = v := by
  have hbase : y ∈ (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hbase v]
  exact symmL_trivializationAt_weylCylindricalSpace hy v

/-- The local frame of `weylCoordBasis` in the canonical trivialization is constant. -/
theorem localFrame_weylCylindricalSpace {x₀ y : WeylCylindricalSpace}
    (hy : y ∈ (extChartAt weylModel x₀).source) (i : Fin 4) :
    (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel) x₀).localFrame
        weylCoordBasis i y = weylCoordBasis i := by
  have hbase : y ∈ (trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  rw [← symmL_basis_eq_localFrame weylCoordBasis hbase i]
  exact symmL_trivializationAt_weylCylindricalSpace hy (weylCoordBasis i)

/-- The extended chart `extChartAt weylModel x₀` preserves the first coordinate `y.1`. -/
theorem extChartAt_weylCylindricalSpace_apply_fst (x₀ y : WeylCylindricalSpace) :
    (extChartAt weylModel x₀ y).1 = y.1 := by
  rw [TauCeti.extChartAt_prod_apply]; simp

/-- The extended chart `extChartAt weylModel x₀` acts on the radial coordinate of `y` as the
coercion `(y.2.1 : ℝ)`. -/
theorem extChartAt_weylCylindricalSpace_apply_rho (x₀ y : WeylCylindricalSpace) :
    (extChartAt weylModel x₀ y).2.1 = (y.2.1 : ℝ) := by
  rw [TauCeti.extChartAt_prod_apply, TauCeti.extChartAt_prod_apply]
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]

/-- The inverse extended chart `(extChartAt weylModel x₀).symm` preserves the first coordinate
`z.1` for every `z : ℝ × ℝ × ℝ × ℝ`. -/
theorem extChartAt_weylCylindricalSpace_symm_fst {x₀ : WeylCylindricalSpace}
    (z : ℝ × ℝ × ℝ × ℝ) :
    ((extChartAt weylModel x₀).symm z).1 = z.1 := by
  rw [TauCeti.extChartAt_prod_symm_apply]; simp

/-- Points in the target of `extChartAt weylModel x₀` have positive second coordinate `ρ > 0`. -/
theorem extChartAt_weylCylindricalSpace_target_pos {x₀ : WeylCylindricalSpace}
    {z : ℝ × ℝ × ℝ × ℝ} (hz : z ∈ (extChartAt weylModel x₀).target) :
    0 < z.2.1 ∧ (((extChartAt weylModel x₀).symm z).2.1 : ℝ) = z.2.1 := by
  rw [TauCeti.extChartAt_prod_target, TauCeti.extChartAt_prod_target,
    TauCeti.extChartAt_prod_target, TopologicalSpace.Opens.extChartAt_opens_target] at hz
  refine ⟨hz.2.1, ?_⟩
  rw [TauCeti.extChartAt_prod_symm_apply, TauCeti.extChartAt_prod_symm_apply]
  exact TopologicalSpace.Opens.coe_extChartAt_symm_apply WeylPosReal x₀.2.1
    (by rw [TopologicalSpace.Opens.extChartAt_opens_target]; exact hz.2.1)

/-! ### 2. General Diagonal Weyl Cylindrical Metric -/

/-- Coordinate projection on `ℝ × ℝ × ℝ × ℝ`. -/
@[expose] def weylProj : Fin 4 → (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  | 1 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  | 2 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  | 3 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

@[simp] theorem weylProj_zero (v : ℝ × ℝ × ℝ × ℝ) : weylProj 0 v = v.1 := rfl

@[simp] theorem weylProj_one (v : ℝ × ℝ × ℝ × ℝ) : weylProj 1 v = v.2.1 := rfl

@[simp] theorem weylProj_two (v : ℝ × ℝ × ℝ × ℝ) : weylProj 2 v = v.2.2.1 := rfl

@[simp] theorem weylProj_three (v : ℝ × ℝ × ℝ × ℝ) : weylProj 3 v = v.2.2.2 := rfl

private def basisBilinWeyl (i : Fin 4) :
    (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (weylProj i).smulRight (weylProj i)

private def weylDiagBilin (w₀ w₁ w₂ w₃ : ℝ) :
    (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  w₀ • basisBilinWeyl 0 + w₁ • basisBilinWeyl 1 + w₂ • basisBilinWeyl 2 + w₃ • basisBilinWeyl 3

private theorem weylDiagBilin_apply (w₀ w₁ w₂ w₃ : ℝ) (u v : ℝ × ℝ × ℝ × ℝ) :
    weylDiagBilin w₀ w₁ w₂ w₃ u v =
      w₀ * u.1 * v.1 + w₁ * u.2.1 * v.2.1 + w₂ * u.2.2.1 * v.2.2.1 +
        w₃ * u.2.2.2 * v.2.2.2 := by
  simp only [weylDiagBilin, basisBilinWeyl, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, weylProj_zero, weylProj_one, weylProj_two, weylProj_three,
    smul_eq_mul]
  ring

/-- The four diagonal metric weights of `ds² = e^{2(γ - ψ)}(-dt² + dρ²) + ρ² e^{-2ψ} dφ² +
e^{2ψ} dz²` at `(t, r)`. -/
@[expose] def weylDiagWeight (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) : Fin 4 → ℝ
  | 0 => -Real.exp (2 * (γ t r - ψ t r))
  | 1 => Real.exp (2 * (γ t r - ψ t r))
  | 2 => r ^ 2 * Real.exp (-2 * ψ t r)
  | 3 => Real.exp (2 * ψ t r)

@[simp] theorem weylDiagWeight_zero (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) :
    weylDiagWeight ψ γ t r 0 = -Real.exp (2 * (γ t r - ψ t r)) := rfl

@[simp] theorem weylDiagWeight_one (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) :
    weylDiagWeight ψ γ t r 1 = Real.exp (2 * (γ t r - ψ t r)) := rfl

@[simp] theorem weylDiagWeight_two (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) :
    weylDiagWeight ψ γ t r 2 = r ^ 2 * Real.exp (-2 * ψ t r) := rfl

@[simp] theorem weylDiagWeight_three (ψ γ : ℝ → ℝ → ℝ) (t r : ℝ) :
    weylDiagWeight ψ γ t r 3 = Real.exp (2 * ψ t r) := rfl

/-- Smoothness of each diagonal metric weight `weylDiagWeight ψ γ · · i` on `ℝ × (0, ∞)`. -/
theorem contDiffOn_weylDiagWeight {ψ γ : ℝ → ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t r ↦ weylDiagWeight ψ γ t r i))
      (Set.univ ×ˢ Set.Ioi 0) := by
  fin_cases i
  · exact ((contDiffOn_const.mul (hγ.sub hψ)).exp).neg
  · exact (contDiffOn_const.mul (hγ.sub hψ)).exp
  · exact ((contDiffOn_snd).pow 2).mul (contDiffOn_const.mul hψ).exp
  · exact (contDiffOn_const.mul hψ).exp

private def weylCylindricalBilin (ψ γ : ℝ → ℝ → ℝ) (x : WeylCylindricalSpace) :
    TangentSpace weylModel x →L[ℝ] TangentSpace weylModel x →L[ℝ] ℝ :=
  weylDiagBilin (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 0)
    (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 1) (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 2)
    (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 3)

private theorem weylCylindricalBilin_apply (ψ γ : ℝ → ℝ → ℝ) (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    weylCylindricalBilin ψ γ x v w =
      Real.exp (2 * (γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ))) * (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * ψ x.1 (x.2.1 : ℝ)) * v.2.2.1 * w.2.2.1 +
        Real.exp (2 * ψ x.1 (x.2.1 : ℝ)) * v.2.2.2 * w.2.2.2 := by
  let v' : ℝ × ℝ × ℝ × ℝ := v
  let w' : ℝ × ℝ × ℝ × ℝ := w
  change weylDiagBilin (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 0)
    (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 1) (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 2)
    (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 3) v' w' = _
  rw [weylDiagBilin_apply]
  change -Real.exp (2 * (γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ))) * v'.1 * w'.1 +
      Real.exp (2 * (γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ))) * v'.2.1 * w'.2.1 +
      (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * ψ x.1 (x.2.1 : ℝ)) * v'.2.2.1 * w'.2.2.1 +
      Real.exp (2 * ψ x.1 (x.2.1 : ℝ)) * v'.2.2.2 * w'.2.2.2 = _
  ring

private theorem contMDiff_weylTRho :
    ContMDiff weylModel 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : WeylCylindricalSpace ↦ (x.1, (x.2.1 : ℝ))) :=
  contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd.fst)

private theorem contMDiff_weylEval {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Ioi 0)) :
    ContMDiff weylModel 𝓘(ℝ) ∞ (fun x : WeylCylindricalSpace ↦ f x.1 (x.2.1 : ℝ)) := by
  change ContMDiff weylModel 𝓘(ℝ) ∞
    ((Function.uncurry f) ∘ fun x : WeylCylindricalSpace ↦ (x.1, (x.2.1 : ℝ)))
  exact hf.contMDiffOn.comp_contMDiff contMDiff_weylTRho fun x ↦ ⟨Set.mem_univ x.1, x.2.1.2⟩

/-- Local cached normed group instance on dual covectors of `ℝ × ℝ × ℝ × ℝ`. -/
local instance instNormedAddCommGroupWeylDual :
    NormedAddCommGroup ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) := inferInstance

/-- Local cached normed space instance on dual covectors of `ℝ × ℝ × ℝ × ℝ`. -/
local instance instNormedSpaceWeylDual :
    NormedSpace ℝ ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) := inferInstance

/-- Local cached normed group instance on bilinear forms of `ℝ × ℝ × ℝ × ℝ`. -/
local instance instNormedAddCommGroupWeylBilin :
    NormedAddCommGroup ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) := inferInstance

/-- Local cached normed space instance on bilinear forms of `ℝ × ℝ × ℝ × ℝ`. -/
local instance instNormedSpaceWeylBilin :
    NormedSpace ℝ ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) := inferInstance

/-- Local cached total-space topology on the cotangent bundle of `WeylCylindricalSpace`. -/
local instance instTopologicalSpaceWeylDualTotalSpace :
    TopologicalSpace (TotalSpace ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
      (fun y : WeylCylindricalSpace ↦ TangentSpace weylModel y →L[ℝ] ℝ)) := inferInstance

/-- Local cached fiber-bundle structure on the cotangent bundle of `WeylCylindricalSpace`. -/
local instance instFiberBundleWeylDual :
    FiberBundle ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
      (fun y : WeylCylindricalSpace ↦ TangentSpace weylModel y →L[ℝ] ℝ) := inferInstance

local instance instVectorBundleWeylDual :
    VectorBundle ℝ ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
      (fun y : WeylCylindricalSpace ↦ TangentSpace weylModel y →L[ℝ] ℝ) := inferInstance

local instance instIsTopologicalAddGroupWeylDual (y : WeylCylindricalSpace) :
    IsTopologicalAddGroup (TangentSpace weylModel y →L[ℝ] ℝ) := inferInstance

local instance instContinuousSMulWeylDual (y : WeylCylindricalSpace) :
    ContinuousSMul ℝ (TangentSpace weylModel y →L[ℝ] ℝ) := inferInstance

private theorem contMDiff_weylCylindricalBilin {ψ γ : ℝ → ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0)) :
    ContMDiff weylModel (weylModel.prod 𝓘(ℝ, (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)) ∞
      (fun x : WeylCylindricalSpace ↦
        TotalSpace.mk' ((ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace weylModel y →L[ℝ] TangentSpace weylModel y →L[ℝ] ℝ)
          x (weylCylindricalBilin ψ γ x)) := by
  have hw (i : Fin 4) : ContMDiff weylModel 𝓘(ℝ) ∞
      (fun x : WeylCylindricalSpace ↦ weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) i) :=
    contMDiff_weylEval (contDiffOn_weylDiagWeight hψ hγ i)
  have hc (i : Fin 4) :
      ContMDiff weylModel 𝓘(ℝ, (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) ∞
        (fun _ : WeylCylindricalSpace ↦ basisBilinWeyl i) := contMDiff_const
  have hflat : ContMDiff weylModel 𝓘(ℝ, (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) ∞
      (fun x : WeylCylindricalSpace ↦ weylDiagBilin (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 0)
        (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 1) (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 2)
        (weylDiagWeight ψ γ x.1 (x.2.1 : ℝ) 3)) :=
    ((((hw 0).smul (hc 0)).add ((hw 1).smul (hc 1))).add
      ((hw 2).smul (hc 2))).add ((hw 3).smul (hc 3))
  intro x₀
  rw [contMDiffAt_section_iff]
  refine (hflat x₀).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (ℝ × ℝ × ℝ × ℝ) (TangentSpace weylModel)
    x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)] with y hy
  have hy_src : y ∈ (extChartAt weylModel x₀).source := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hy hy (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rw [trivializationAt_weylCylindricalSpace_symm hy_src u,
    trivializationAt_weylCylindricalSpace_symm hy_src v]
  rfl

section WeylFamily

variable (ψ γ : ℝ → ℝ → ℝ)
  (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
  (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))

/-- The general time-dependent diagonal **Weyl cylindrical metric**
`ds² = e^{2(γ - ψ)}(-dt² + dρ²) + ρ² e^{-2ψ} dφ² + e^{2ψ} dz²`
on `WeylCylindricalSpace`, given smooth functions `ψ, γ` on `ℝ × (0, ∞)`. -/
def weylCylindricalMetric :
    ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace) where
  toContMDiffSection := ⟨weylCylindricalBilin ψ γ, contMDiff_weylCylindricalBilin hψ hγ⟩
  symm x := ⟨fun v w ↦ by
    change weylCylindricalBilin ψ γ x v w = weylCylindricalBilin ψ γ x w v
    rw [weylCylindricalBilin_apply, weylCylindricalBilin_apply]; ring⟩
  nondegenerate x := by
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun v hv ↦ ?_
    let e (i : Fin 4) : TangentSpace weylModel x := weylCoordBasis i
    have hb (i : Fin 4) := hv (e i)
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    change weylCylindricalBilin ψ γ x v (e 0) = 0 at h0
    change weylCylindricalBilin ψ γ x v (e 1) = 0 at h1
    change weylCylindricalBilin ψ γ x v (e 2) = 0 at h2
    change weylCylindricalBilin ψ γ x v (e 3) = 0 at h3
    rw [weylCylindricalBilin_apply] at h0 h1 h2 h3
    simp only [e, weylCoordBasis_zero, weylCoordBasis_one, weylCoordBasis_two,
      weylCoordBasis_three, mul_zero, add_zero, zero_add, mul_one] at h0 h1 h2 h3
    exact Prod.ext (neg_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _)))
      (Prod.ext ((mul_eq_zero.mp h1).resolve_left (Real.exp_ne_zero _))
        (Prod.ext ((mul_eq_zero.mp h2).resolve_left
          (mul_ne_zero (pow_ne_zero 2 x.2.1.2.ne') (Real.exp_ne_zero _)))
          ((mul_eq_zero.mp h3).resolve_left (Real.exp_ne_zero _))))

/-- Explicit coordinate formula evaluating `weylCylindricalMetric ψ γ hψ hγ` at `x` on tangent
vectors `v, w : TangentSpace weylModel x`. -/
theorem weylCylindricalMetric_def (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    weylCylindricalMetric ψ γ hψ hγ x v w =
      Real.exp (2 * (γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ))) * (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * ψ x.1 (x.2.1 : ℝ)) * v.2.2.1 * w.2.2.1 +
        Real.exp (2 * ψ x.1 (x.2.1 : ℝ)) * v.2.2.2 * w.2.2.2 :=
  weylCylindricalBilin_apply ψ γ x v w

@[simp, grind =] theorem weylCylindricalMetric_apply (x : WeylCylindricalSpace)
    (v w : TangentSpace weylModel x) :
    weylCylindricalMetric ψ γ hψ hγ x v w =
      Real.exp (2 * (γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ))) * (-v.1 * w.1 + v.2.1 * w.2.1) +
        (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * ψ x.1 (x.2.1 : ℝ)) * v.2.2.1 * w.2.2.1 +
        Real.exp (2 * ψ x.1 (x.2.1 : ℝ)) * v.2.2.2 * w.2.2.2 :=
  weylCylindricalMetric_def ψ γ hψ hγ x v w

@[simp, grind =] theorem weylCylindricalMetric_basis (x : WeylCylindricalSpace) (i j : Fin 4) :
    weylCylindricalMetric ψ γ hψ hγ x (weylCoordBasis i) (weylCoordBasis j) =
      if i = j then match i with
        | 0 => -Real.exp (2 * (γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ)))
        | 1 => Real.exp (2 * (γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ)))
        | 2 => (x.2.1 : ℝ) ^ 2 * Real.exp (-2 * ψ x.1 (x.2.1 : ℝ))
        | 3 => Real.exp (2 * ψ x.1 (x.2.1 : ℝ))
      else 0 := by
  let ei : TangentSpace weylModel x := weylCoordBasis i
  let ej : TangentSpace weylModel x := weylCoordBasis j
  change weylCylindricalMetric ψ γ hψ hγ x ei ej = _
  rw [weylCylindricalMetric_apply]
  fin_cases i <;> fin_cases j <;> simp [ei, ej, neg_mul]

/-- The coordinate basis viewed as a basis of `TangentSpace weylModel x`. -/
@[expose] def weylCoordBasisAt (x : WeylCylindricalSpace) :
    Module.Basis (Fin 4) ℝ (TangentSpace weylModel x) :=
  Module.Basis.ofEquivFun (weylCoordEquiv : TangentSpace weylModel x ≃ₗ[ℝ] (Fin 4 → ℝ))

@[simp] theorem weylCoordBasisAt_apply (x : WeylCylindricalSpace) (i : Fin 4) :
    weylCoordBasisAt x i = (weylCoordBasis i : TangentSpace weylModel x) := by
  change (Module.Basis.ofEquivFun weylCoordEquiv i : ℝ × ℝ × ℝ × ℝ) = weylCoordBasis i; rfl

/-- Pseudo-orthonormal tetrad `(E₀, E₁, E₂, E₃)` at `x : WeylCylindricalSpace` for
`weylCylindricalMetric ψ γ`. -/
def weylTetradBasis (x : WeylCylindricalSpace) :
    Module.Basis (Fin 4) ℝ (TangentSpace weylModel x) :=
  (weylCoordBasisAt x).unitsSMul
    ![Units.mk0 (Real.exp (-(γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ)))) (Real.exp_ne_zero _),
      Units.mk0 (Real.exp (-(γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ)))) (Real.exp_ne_zero _),
      Units.mk0 ((x.2.1 : ℝ)⁻¹ * Real.exp (ψ x.1 (x.2.1 : ℝ)))
        (mul_ne_zero (inv_ne_zero x.2.1.2.ne') (Real.exp_ne_zero _)),
      Units.mk0 (Real.exp (-ψ x.1 (x.2.1 : ℝ))) (Real.exp_ne_zero _)]

@[simp] theorem weylTetradBasis_zero (x : WeylCylindricalSpace) : weylTetradBasis ψ γ x 0 =
    Real.exp (-(γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ))) • weylCoordBasisAt x 0 := by
  rw [weylTetradBasis, Basis.unitsSMul_apply]; rfl

@[simp] theorem weylTetradBasis_one (x : WeylCylindricalSpace) : weylTetradBasis ψ γ x 1 =
    Real.exp (-(γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ))) • weylCoordBasisAt x 1 := by
  rw [weylTetradBasis, Basis.unitsSMul_apply]; rfl

@[simp] theorem weylTetradBasis_two (x : WeylCylindricalSpace) : weylTetradBasis ψ γ x 2 =
    ((x.2.1 : ℝ)⁻¹ * Real.exp (ψ x.1 (x.2.1 : ℝ))) • weylCoordBasisAt x 2 := by
  rw [weylTetradBasis, Basis.unitsSMul_apply]; rfl

@[simp] theorem weylTetradBasis_three (x : WeylCylindricalSpace) : weylTetradBasis ψ γ x 3 =
    Real.exp (-ψ x.1 (x.2.1 : ℝ)) • weylCoordBasisAt x 3 := by
  rw [weylTetradBasis, Basis.unitsSMul_apply]; rfl

/-- The tetrad `weylTetradBasis ψ γ x` is pseudo-orthonormal for `weylCylindricalMetric ψ γ`. -/
theorem weylCylindricalMetric_weylTetradBasis (x : WeylCylindricalSpace) (i j : Fin 4) :
    weylCylindricalMetric ψ γ hψ hγ x (weylTetradBasis ψ γ x i) (weylTetradBasis ψ γ x j) =
      if i = j then (![-1, 1, 1, 1] : Fin 4 → ℝ) i else 0 := by
  have hr : (x.2.1 : ℝ) ≠ 0 := x.2.1.2.ne'
  set α := γ x.1 (x.2.1 : ℝ) - ψ x.1 (x.2.1 : ℝ); set p := ψ x.1 (x.2.1 : ℝ)
  have ha : Real.exp (-α) * Real.exp (-α) * Real.exp (2 * α) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -α + -α + 2 * α = 0 by ring, Real.exp_zero]
  have hp2 : Real.exp p * Real.exp p * Real.exp (-2 * p) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show p + p + -2 * p = 0 by ring, Real.exp_zero]
  have hp3 : Real.exp (-p) * Real.exp (-p) * Real.exp (2 * p) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -p + -p + 2 * p = 0 by ring, Real.exp_zero]
  have hbasis (a b : Fin 4) :
      weylCylindricalMetric ψ γ hψ hγ x (weylCoordBasisAt x a) (weylCoordBasisAt x b) =
        weylCylindricalMetric ψ γ hψ hγ x (weylCoordBasis a) (weylCoordBasis b) := rfl
  rcases eq_or_ne i j with rfl | hij
  · fin_cases i <;> dsimp
    · rw [weylTetradBasis_zero]; simp only [map_smul, smul_apply, smul_eq_mul, hbasis,
        weylCylindricalMetric_basis, ↓reduceIte]; linear_combination -ha
    · rw [weylTetradBasis_one]; simp only [map_smul, smul_apply, smul_eq_mul, hbasis,
        weylCylindricalMetric_basis, ↓reduceIte]; linear_combination ha
    · rw [weylTetradBasis_two]; simp only [map_smul, smul_apply, smul_eq_mul, hbasis,
        weylCylindricalMetric_basis, ↓reduceIte]
      calc ((x.2.1 : ℝ)⁻¹ * Real.exp p) *
              (((x.2.1 : ℝ)⁻¹ * Real.exp p) * ((x.2.1 : ℝ) ^ 2 * Real.exp (-2 * p)))
          = ((x.2.1 : ℝ) ^ 2 * ((x.2.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹)) *
              (Real.exp p * Real.exp p * Real.exp (-2 * p)) := by ring
        _ = 1 := by rw [hp2, mul_one]; field_simp [hr]
    · rw [weylTetradBasis_three]; simp only [map_smul, smul_apply, smul_eq_mul, hbasis,
        weylCylindricalMetric_basis, ↓reduceIte]; linear_combination hp3
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    have hs (a : Fin 4) : ∃ c : ℝ, weylTetradBasis ψ γ x a = c • weylCoordBasisAt x a := by
      fin_cases a <;> [exact ⟨_, weylTetradBasis_zero ψ γ x⟩;
        exact ⟨_, weylTetradBasis_one ψ γ x⟩;
        exact ⟨_, weylTetradBasis_two ψ γ x⟩;
        exact ⟨_, weylTetradBasis_three ψ γ x⟩]
    obtain ⟨ci, hci⟩ := hs i; obtain ⟨cj, hcj⟩ := hs j
    rw [hci, hcj]
    simp only [map_smul, smul_apply, smul_eq_mul, hbasis, weylCylindricalMetric_basis,
      ite_eq_right_iff.mpr fun h ↦ (hij h).elim, mul_zero]

private def weylSigSplitEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 3 ⊕ Fin 1 → ℝ) where
  toFun c := Sum.elim ![c 1, c 2, c 3] ![c 0]
  invFun u := ![u (Sum.inr 0), u (Sum.inl 0), u (Sum.inl 1), u (Sum.inl 2)]
  left_inv c := by ext i; fin_cases i <;> rfl
  right_inv u := by ext s; rcases s with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  map_add' _ _ := by ext s; rcases s with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  map_smul' _ _ := by ext s; rcases s with i | j <;> [fin_cases i; fin_cases j] <;> rfl

/-- At every point `x : WeylCylindricalSpace`, `weylCylindricalMetric ψ γ hψ hγ` has
signature `(3, 1)`. -/
theorem signature_weylCylindricalMetric (x : WeylCylindricalSpace) :
    (weylCylindricalMetric ψ γ hψ hγ).signature x = (3, 1) := by
  let g := weylCylindricalMetric ψ γ hψ hγ; let b := weylTetradBasis ψ γ x
  let Q := (g x).toBilinForm.toQuadraticMap
  let e : TangentSpace weylModel x ≃ₗ[ℝ] (Fin 3 ⊕ Fin 1 → ℝ) :=
    b.equivFun.trans weylSigSplitEquiv
  have hequiv : Q.Equivalent (QuadraticForm.realSignatureForm 3 1) := by
    refine ⟨{ toLinearEquiv := e, map_app' := fun v ↦ ?_ }⟩
    have hv : v = ∑ i : Fin 4, b.equivFun v i • b i := (b.sum_equivFun v).symm
    have heval (i j : Fin 4) :
        g x (b i) (b j) = if i = j then (![-1, 1, 1, 1] : Fin 4 → ℝ) i else 0 :=
      weylCylindricalMetric_weylTetradBasis ψ γ hψ hγ x i j
    have hQv : Q v = -(b.equivFun v 0) ^ 2 + (b.equivFun v 1) ^ 2 +
        (b.equivFun v 2) ^ 2 + (b.equivFun v 3) ^ 2 := by
      rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, heval, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Fin.sum_univ_four]
      have hc0 : (![-1, 1, 1, 1] : Fin 4 → ℝ) 0 = -1 := rfl
      have hc1 : (![-1, 1, 1, 1] : Fin 4 → ℝ) 1 = 1 := rfl
      have hc2 : (![-1, 1, 1, 1] : Fin 4 → ℝ) 2 = 1 := rfl
      have hc3 : (![-1, 1, 1, 1] : Fin 4 → ℝ) 3 = 1 := rfl
      rw [hc0, hc1, hc2, hc3]; ring
    simp only [QuadraticForm.realSignatureForm_apply, Fin.sum_univ_three, Fin.sum_univ_one]
    change (e v (Sum.inl 0) ^ 2 + e v (Sum.inl 1) ^ 2 + e v (Sum.inl 2) ^ 2) -
      e v (Sum.inr 0) ^ 2 = Q v
    rw [hQv]
    exact show (b.equivFun v 1 ^ 2 + b.equivFun v 2 ^ 2 + b.equivFun v 3 ^ 2) -
      b.equivFun v 0 ^ 2 = _ by ring
  have hnd : Q.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsig :=
    (QuadraticForm.equivalent_realSignatureForm_iff_sigPos_eq_and_sigNeg_eq hnd 3 1).1 hequiv
  exact Prod.ext (by rw [ContMDiffNondegenerateMetric.signature_fst, hsig.1])
    (by rw [ContMDiffNondegenerateMetric.signature_snd, hsig.2])

/-- Every Weyl cylindrical metric `weylCylindricalMetric ψ γ hψ hγ` is a Lorentzian metric of
spatial dimension `3` (signature `(3, 1)` everywhere). -/
theorem isLorentzianMetric_weylCylindricalMetric :
    IsLorentzianMetric 3 (weylCylindricalMetric ψ γ hψ hγ) :=
  (isLorentzianMetric_iff 3 _).2 fun x ↦ signature_weylCylindricalMetric ψ γ hψ hγ x

end WeylFamily

/-- Smoothness instance for the Levi-Civita connection of any smooth nondegenerate metric on
`WeylCylindricalSpace`. -/
scoped instance instContMDiffCovariantDerivativeLeviCivita
    (g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-! ### 3. Coordinate Vector Fields, Commutation, Causal Character, and Killing Symmetry -/

private def unitFieldReal : Π y : ℝ, TangentSpace 𝓘(ℝ) y := fun _ ↦ (1 : ℝ)

private def unitFieldPosReal : Π y : WeylPosReal, TangentSpace 𝓘(ℝ) y := fun _ ↦ (1 : ℝ)

/-- The coordinate time vector field `∂_t` on `WeylCylindricalSpace`. -/
def weylDt : Π x : WeylCylindricalSpace, TangentSpace weylModel x :=
  prodVectorField unitFieldReal (prodVectorField 0 (prodVectorField 0 0))

/-- The coordinate radial vector field `∂_ρ` on `WeylCylindricalSpace`. -/
def weylDrho : Π x : WeylCylindricalSpace, TangentSpace weylModel x :=
  prodVectorField 0 (prodVectorField unitFieldPosReal (prodVectorField 0 0))

/-- The coordinate angular vector field `∂_φ` on `WeylCylindricalSpace`. -/
def weylDphi : Π x : WeylCylindricalSpace, TangentSpace weylModel x :=
  prodVectorField 0 (prodVectorField 0
    (prodVectorField (AddCircle.timeVectorField (2 * Real.pi)) 0))

/-- The coordinate axial vector field `∂_z` on `WeylCylindricalSpace`. -/
def weylDz : Π x : WeylCylindricalSpace, TangentSpace weylModel x :=
  prodVectorField 0 (prodVectorField 0 (prodVectorField 0 unitFieldReal))

/-- Indexed family `(∂_t, ∂_ρ, ∂_φ, ∂_z)` of the four global coordinate vector fields. -/
def weylCoordField : Fin 4 → Π x : WeylCylindricalSpace, TangentSpace weylModel x
  | 0 => weylDt
  | 1 => weylDrho
  | 2 => weylDphi
  | 3 => weylDz

private theorem prodVectorField4_apply (X₀ : Π x : ℝ, TangentSpace 𝓘(ℝ) x)
    (X₁ : Π x : WeylPosReal, TangentSpace 𝓘(ℝ) x)
    (X₂ : Π x : WeylAngleCircle, TangentSpace 𝓘(ℝ) x)
    (X₃ : Π x : ℝ, TangentSpace 𝓘(ℝ) x) (x : WeylCylindricalSpace) :
    prodVectorField X₀ (prodVectorField X₁ (prodVectorField X₂ X₃)) x =
      (X₀ x.1, X₁ x.2.1, X₂ x.2.2.1, X₃ x.2.2.2) := by
  refine Prod.ext (prodVectorField_fst _ _ _) ?_; rw [prodVectorField_snd]
  refine Prod.ext (prodVectorField_fst _ _ _) ?_; rw [prodVectorField_snd]
  refine Prod.ext (prodVectorField_fst _ _ _) ?_; rw [prodVectorField_snd]

@[simp, grind =] theorem weylDt_apply (x : WeylCylindricalSpace) :
    weylDt x = weylCoordBasis 0 := by
  rw [weylDt, prodVectorField4_apply, weylCoordBasis_zero]; rfl

@[simp, grind =] theorem weylDrho_apply (x : WeylCylindricalSpace) :
    weylDrho x = weylCoordBasis 1 := by
  rw [weylDrho, prodVectorField4_apply, weylCoordBasis_one]; rfl

@[simp, grind =] theorem weylDphi_apply (x : WeylCylindricalSpace) :
    weylDphi x = weylCoordBasis 2 := by
  rw [weylDphi, prodVectorField4_apply, weylCoordBasis_two]
  simp [AddCircle.timeVectorField_apply]; rfl

@[simp, grind =] theorem weylDz_apply (x : WeylCylindricalSpace) :
    weylDz x = weylCoordBasis 3 := by
  rw [weylDz, prodVectorField4_apply, weylCoordBasis_three]; rfl

@[simp, grind =] theorem weylCoordField_apply (i : Fin 4) (x : WeylCylindricalSpace) :
    weylCoordField i x = weylCoordBasis i := by
  fin_cases i <;>
    [exact weylDt_apply x; exact weylDrho_apply x; exact weylDphi_apply x; exact weylDz_apply x]

private theorem contMDiff_unitFieldReal : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% unitFieldReal) := by
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (0 : ℝ)
  have hbase : e.baseSet = Set.univ := by simp [e, TangentBundle.trivializationAt_baseSet]
  have hsm := contMDiffOn_symm_baseSet (I := 𝓘(ℝ)) (V := TangentSpace 𝓘(ℝ)) (e := e)
    (n := ∞) (1 : ℝ)
  rw [hbase, contMDiffOn_univ] at hsm
  refine hsm.congr fun y ↦ ?_
  have hby : y ∈ e.baseSet := by rw [hbase]; trivial
  have hsym : e.symmL ℝ y (1 : ℝ) = (1 : ℝ) := by
    dsimp only [e]; rw [TangentBundle.symmL_model_space]; rfl
  rw [Bundle.Trivialization.symmL_apply _ hby] at hsym
  change TotalSpace.mk' ℝ y (unitFieldReal y) = TotalSpace.mk' ℝ y (e.symm y 1)
  rw [hsym]; rfl

private theorem contMDiff_unitFieldPosReal :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% unitFieldPosReal) := by
  let ρ₀ : WeylPosReal := ⟨1, one_pos⟩
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ)) ρ₀
  have hbase : e.baseSet = Set.univ := by
    simp [e, TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq]
  have hsm := contMDiffOn_symm_baseSet (I := 𝓘(ℝ)) (V := TangentSpace 𝓘(ℝ)) (e := e)
    (n := ∞) (1 : ℝ)
  rw [hbase, contMDiffOn_univ] at hsm
  refine hsm.congr fun y ↦ ?_
  have hby : y ∈ e.baseSet := by rw [hbase]; trivial
  have hsym := symmL_trivializationAt_weylPosReal ρ₀ y (1 : ℝ)
  rw [Bundle.Trivialization.symmL_apply _ hby] at hsym
  change TotalSpace.mk' ℝ y (unitFieldPosReal y) = TotalSpace.mk' ℝ y (e.symm y 1)
  dsimp only [e]; rw [hsym]; rfl

private theorem contMDiff_prodVectorField4
    {X₀ : Π x : ℝ, TangentSpace 𝓘(ℝ) x} {X₁ : Π x : WeylPosReal, TangentSpace 𝓘(ℝ) x}
    {X₂ : Π x : WeylAngleCircle, TangentSpace 𝓘(ℝ) x} {X₃ : Π x : ℝ, TangentSpace 𝓘(ℝ) x}
    (h₀ : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% X₀))
    (h₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% X₁))
    (h₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% X₂))
    (h₃ : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% X₃)) :
    ContMDiff weylModel weylModel.tangent ∞
      (T% (prodVectorField X₀ (prodVectorField X₁ (prodVectorField X₂ X₃)))) :=
  contMDiff_prodVectorField h₀ (contMDiff_prodVectorField h₁ (contMDiff_prodVectorField h₂ h₃))

/-- Smoothness of `∂_t`. -/
theorem contMDiff_weylDt : ContMDiff weylModel weylModel.tangent ∞ (T% weylDt) :=
  contMDiff_prodVectorField4 contMDiff_unitFieldReal (contMDiff_zeroSection ℝ _)
    (contMDiff_zeroSection ℝ _) (contMDiff_zeroSection ℝ _)

/-- Smoothness of `∂_ρ`. -/
theorem contMDiff_weylDrho : ContMDiff weylModel weylModel.tangent ∞ (T% weylDrho) :=
  contMDiff_prodVectorField4 (contMDiff_zeroSection ℝ _) contMDiff_unitFieldPosReal
    (contMDiff_zeroSection ℝ _) (contMDiff_zeroSection ℝ _)

/-- Smoothness of `∂_φ`. -/
theorem contMDiff_weylDphi : ContMDiff weylModel weylModel.tangent ∞ (T% weylDphi) :=
  contMDiff_prodVectorField4 (contMDiff_zeroSection ℝ _) (contMDiff_zeroSection ℝ _)
    (AddCircle.contMDiff_timeVectorField (2 * Real.pi)) (contMDiff_zeroSection ℝ _)

/-- Smoothness of `∂_z`. -/
theorem contMDiff_weylDz : ContMDiff weylModel weylModel.tangent ∞ (T% weylDz) :=
  contMDiff_prodVectorField4 (contMDiff_zeroSection ℝ _) (contMDiff_zeroSection ℝ _)
    (contMDiff_zeroSection ℝ _) contMDiff_unitFieldReal

/-- Smoothness of each coordinate vector field `weylCoordField i`. -/
theorem contMDiff_weylCoordField (i : Fin 4) :
    ContMDiff weylModel weylModel.tangent ∞ (T% (weylCoordField i)) := by
  fin_cases i <;>
    [exact contMDiff_weylDt; exact contMDiff_weylDrho;
      exact contMDiff_weylDphi; exact contMDiff_weylDz]

private theorem mlieBracket_prodVectorField4
    {X₀ Y₀ : Π x : ℝ, TangentSpace 𝓘(ℝ) x} {X₁ Y₁ : Π x : WeylPosReal, TangentSpace 𝓘(ℝ) x}
    {X₂ Y₂ : Π x : WeylAngleCircle, TangentSpace 𝓘(ℝ) x}
    {X₃ Y₃ : Π x : ℝ, TangentSpace 𝓘(ℝ) x} {x : WeylCylindricalSpace}
    (hX₀ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% X₀) x.1)
    (hY₀ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% Y₀) x.1)
    (hX₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% X₁) x.2.1)
    (hY₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% Y₁) x.2.1)
    (hX₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% X₂) x.2.2.1)
    (hY₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% Y₂) x.2.2.1)
    (hX₃ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% X₃) x.2.2.2)
    (hY₃ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% Y₃) x.2.2.2) :
    mlieBracket weylModel (prodVectorField X₀ (prodVectorField X₁ (prodVectorField X₂ X₃)))
        (prodVectorField Y₀ (prodVectorField Y₁ (prodVectorField Y₂ Y₃))) x =
      (mlieBracket 𝓘(ℝ) X₀ Y₀ x.1, mlieBracket 𝓘(ℝ) X₁ Y₁ x.2.1,
        mlieBracket 𝓘(ℝ) X₂ Y₂ x.2.2.1, mlieBracket 𝓘(ℝ) X₃ Y₃ x.2.2.2) := by
  rw [mlieBracket_prodVectorField hX₀ hY₀
      (mdifferentiableAt_prodVectorField hX₁ (mdifferentiableAt_prodVectorField hX₂ hX₃))
      (mdifferentiableAt_prodVectorField hY₁ (mdifferentiableAt_prodVectorField hY₂ hY₃))]
  refine Prod.ext (prodVectorField_fst _ _ _) ?_
  rw [prodVectorField_snd, mlieBracket_prodVectorField (p := x.2) hX₁ hY₁
      (mdifferentiableAt_prodVectorField hX₂ hX₃) (mdifferentiableAt_prodVectorField hY₂ hY₃)]
  refine Prod.ext (prodVectorField_fst _ _ _) ?_
  rw [prodVectorField_snd, mlieBracket_prodVectorField (p := x.2.2) hX₂ hY₂ hX₃ hY₃]
  exact Prod.ext (prodVectorField_fst _ _ _) (prodVectorField_snd _ _ _)

private theorem mlieBracket_weyl_lt {i j : Fin 4} (hij : i < j) (x : WeylCylindricalSpace) :
    mlieBracket weylModel (weylCoordField i) (weylCoordField j) x = 0 := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 := contMDiff_unitFieldReal.mdifferentiable hne x.1
  have h2 := contMDiff_unitFieldPosReal.mdifferentiable hne x.2.1
  have h3 := (AddCircle.contMDiff_timeVectorField (2 * Real.pi)).mdifferentiable hne x.2.2.1
  have h4 := contMDiff_unitFieldReal.mdifferentiable hne x.2.2.2
  have hz0 (y : ℝ) :
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% (0 : Π z : ℝ, TangentSpace 𝓘(ℝ) z)) y :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)) (n := (∞ : ℕ∞ω))).mdifferentiable hne _
  have hz1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (T% (0 : Π z : WeylPosReal, TangentSpace 𝓘(ℝ) z)) x.2.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)) (n := (∞ : ℕ∞ω))).mdifferentiable hne _
  have hz2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (T% (0 : Π z : WeylAngleCircle, TangentSpace 𝓘(ℝ) z)) x.2.2.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)) (n := (∞ : ℕ∞ω))).mdifferentiable hne _
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact (mlieBracket_prodVectorField4 h1 (hz0 x.1) hz1 h2 hz2 hz2
      (hz0 x.2.2.2) (hz0 x.2.2.2)).trans (by simp; rfl)
  · exact (mlieBracket_prodVectorField4 h1 (hz0 x.1) hz1 hz1 hz2 h3
      (hz0 x.2.2.2) (hz0 x.2.2.2)).trans (by simp; rfl)
  · exact (mlieBracket_prodVectorField4 h1 (hz0 x.1) hz1 hz1 hz2 hz2
      (hz0 x.2.2.2) h4).trans (by simp; rfl)
  · exact (mlieBracket_prodVectorField4 (hz0 x.1) (hz0 x.1) h2 hz1 hz2 h3
      (hz0 x.2.2.2) (hz0 x.2.2.2)).trans (by simp; rfl)
  · exact (mlieBracket_prodVectorField4 (hz0 x.1) (hz0 x.1) h2 hz1 hz2 hz2
      (hz0 x.2.2.2) h4).trans (by simp; rfl)
  · exact (mlieBracket_prodVectorField4 (hz0 x.1) (hz0 x.1) hz1 hz1 h3 hz2
      (hz0 x.2.2.2) h4).trans (by simp; rfl)

/-- All pairs of coordinate vector fields `(∂_t, ∂_ρ, ∂_φ, ∂_z)` commute on
`WeylCylindricalSpace`. -/
@[simp] theorem mlieBracket_weylCoordField (i j : Fin 4) (x : WeylCylindricalSpace) :
    mlieBracket weylModel (weylCoordField i) (weylCoordField j) x = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact mlieBracket_weyl_lt hij x
  · simp
  · rw [mlieBracket_swap_apply, mlieBracket_weyl_lt hji x, neg_zero]

@[simp] theorem mlieBracket_weylDphi_weylDz (x : WeylCylindricalSpace) :
    mlieBracket weylModel weylDphi weylDz x = 0 := mlieBracket_weylCoordField 2 3 x

section WeylFamily

variable (ψ γ : ℝ → ℝ → ℝ)
  (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
  (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))

/-- `∂_t` is timelike everywhere with respect to `weylCylindricalMetric ψ γ`. -/
theorem isTimelikeVector_weylDt (x : WeylCylindricalSpace) :
    IsTimelikeVector (weylCylindricalMetric ψ γ hψ hγ) x (weylDt x) := by
  rw [isTimelikeVector_iff, weylDt_apply, weylCylindricalMetric_basis]; simp [Real.exp_pos]

/-- `∂_ρ` is spacelike everywhere with respect to `weylCylindricalMetric ψ γ`. -/
theorem isSpacelikeVector_weylDrho (x : WeylCylindricalSpace) :
    IsSpacelikeVector (weylCylindricalMetric ψ γ hψ hγ) x (weylDrho x) := by
  rw [isSpacelikeVector_iff, weylDrho_apply, weylCylindricalMetric_basis]; simp [Real.exp_pos]

/-- `∂_φ` is spacelike everywhere with respect to `weylCylindricalMetric ψ γ`. -/
theorem isSpacelikeVector_weylDphi (x : WeylCylindricalSpace) :
    IsSpacelikeVector (weylCylindricalMetric ψ γ hψ hγ) x (weylDphi x) := by
  rw [isSpacelikeVector_iff, weylDphi_apply, weylCylindricalMetric_basis]
  simp [mul_pos (sq_pos_of_pos x.2.1.2) (Real.exp_pos _)]

/-- `∂_z` is spacelike everywhere with respect to `weylCylindricalMetric ψ γ`. -/
theorem isSpacelikeVector_weylDz (x : WeylCylindricalSpace) :
    IsSpacelikeVector (weylCylindricalMetric ψ γ hψ hγ) x (weylDz x) := by
  rw [isSpacelikeVector_iff, weylDz_apply, weylCylindricalMetric_basis]; simp [Real.exp_pos]

end WeylFamily

private theorem hasMFDerivAt_weylTRho (x : WeylCylindricalSpace) :
    HasMFDerivAt weylModel (𝓘(ℝ).prod 𝓘(ℝ))
      (fun y : WeylCylindricalSpace ↦ (y.1, (y.2.1 : ℝ))) x ((weylProj 0).prod (weylProj 1)) := by
  have h1 := hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) x
  have h2_sub : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : WeylPosReal → ℝ) x.2.1
      (ContinuousLinearMap.id ℝ ℝ) := by
    have h := ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := WeylPosReal)).mdifferentiableAt
      (n := (∞ : ℕ∞ω)) (by simp) (x := x.2.1)).hasMFDerivAt
    rw [mfderiv_subtype_val] at h
    exact h.congr_mfderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [tangentSpaceOpenEquiv_apply]; rfl)
  have h2_proj : HasMFDerivAt weylModel 𝓘(ℝ) (fun y : WeylCylindricalSpace ↦ y.2.1) x
      (weylProj 1) :=
    (hasMFDerivAt_fst (I := 𝓘(ℝ)) (M := WeylPosReal) (I' := 𝓘(ℝ).prod 𝓘(ℝ))
      (M' := WeylAngleCircle × ℝ) x.2).comp x (hasMFDerivAt_snd (I := 𝓘(ℝ)) (M := ℝ)
        (I' := 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) (M' := WeylPosReal × WeylAngleCircle × ℝ) x)
  exact h1.prodMk ((h2_sub.comp x h2_proj).congr_mfderiv (ContinuousLinearMap.id_comp _))

/-- Directional derivative along `weylCoordField i` of a function depending only on `(t, ρ)`. -/
theorem mvfderiv_weylEval {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Ioi 0))
    (x : WeylCylindricalSpace) (i : Fin 4) :
    mvfderiv weylModel (fun y : WeylCylindricalSpace ↦ f y.1 (y.2.1 : ℝ)) x (weylCoordField i x) =
      match i with
      | 0 => deriv (fun s ↦ f s (x.2.1 : ℝ)) x.1
      | 1 => deriv (fun s ↦ f x.1 s) (x.2.1 : ℝ)
      | 2 => 0
      | 3 => 0 := by
  have hmem : (x.1, (x.2.1 : ℝ)) ∈ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := ⟨trivial, x.2.1.2⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (x.1, (x.2.1 : ℝ)) :=
    (hf.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hmem)).differentiableAt (by simp)
  have hmf := (hdiff.hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_weylTRho x)).mfderiv
  change (mfderiv weylModel 𝓘(ℝ) (Function.uncurry f ∘ fun y : WeylCylindricalSpace ↦
    (y.1, (y.2.1 : ℝ))) x) (weylCoordField i x) = _
  rw [hmf]
  change fderiv ℝ (Function.uncurry f) (x.1, (x.2.1 : ℝ))
      (((weylProj 0).prod (weylProj 1)) (weylCoordField i x)) = _
  rw [weylCoordField_apply]
  simp only [ContinuousLinearMap.prod_apply, weylProj_zero, weylProj_one]
  fin_cases i <;> dsimp
  · have hdt : HasDerivAt (fun s ↦ (s, (x.2.1 : ℝ))) (1, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 _)
    rw [show ((weylCoordBasis 0).1, (weylCoordBasis 0).2.1) = (1, 0) by simp]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt x.1 hdt).deriv.symm
  · have hdr : HasDerivAt (fun s ↦ (x.1, s)) (0, 1) (x.2.1 : ℝ) :=
      (hasDerivAt_const (x.2.1 : ℝ) x.1).prodMk (hasDerivAt_id (x.2.1 : ℝ))
    rw [show ((weylCoordBasis 1).1, (weylCoordBasis 1).2.1) = (0, 1) by simp]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (x.2.1 : ℝ) hdr).deriv.symm
  · rw [show ((weylCoordBasis 2).1, (weylCoordBasis 2).2.1) = (0, 0) by simp]; exact map_zero _
  · rw [show ((weylCoordBasis 3).1, (weylCoordBasis 3).2.1) = (0, 0) by simp]; exact map_zero _

/-- Along `r ∈ (0, ∞)`, `s ↦ f s r` has derivative `deriv (fun s ↦ f s r) t` at `t`. -/
theorem hasDerivAt_weylT {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Set.Ioi 0))
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ f s r) (deriv (fun s ↦ f s r) t) t :=
  ((hf.comp_contDiff (contDiff_id.prodMk contDiff_const) fun _ ↦ ⟨trivial, hr⟩).differentiable
    (by simp) t).hasDerivAt

private theorem isKillingField_weyl_of_coord
    {g : ContMDiffNondegenerateMetric (I := weylModel) (M := WeylCylindricalSpace)}
    {V : Π x : WeylCylindricalSpace, TangentSpace weylModel x}
    (hV : MDifferentiable weylModel weylModel.tangent (T% V))
    (hbr : ∀ i x, mlieBracket weylModel V (weylCoordField i) x = 0)
    (hzero : ∀ x i j,
      mvfderiv weylModel (fun y ↦ g y (weylCoordField i y) (weylCoordField j y)) x (V x) = 0) :
    g.IsKillingField g.leviCivitaConnection V := by
  rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]
  intro x u v
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have hbasis (i j : Fin 4) :
      g.lieDerivMetric g.leviCivitaConnection V x (weylCoordBasisAt x i)
          (weylCoordBasisAt x j) = 0 := by
    have hXi := (contMDiff_weylCoordField i).mdifferentiable (by simp) x
    have hXj := (contMDiff_weylCoordField j).mdifferentiable (by simp) x
    change g.lieDerivMetric g.leviCivitaConnection V x (weylCoordBasis i) (weylCoordBasis j) = 0
    rw [← weylCoordField_apply i x, ← weylCoordField_apply j x,
      hcov.lieDerivMetric_eq_mvfderiv (hV x) hXi hXj, hzero x i j, hbr i x, hbr j x]
    simp only [map_zero, zero_apply, sub_zero]
  let e := weylCoordBasisAt x
  have hbilin : g.lieDerivMetric g.leviCivitaConnection V x u v = 0 := by
    conv_lhs => rw [← e.sum_repr u, ← e.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, e,
      hbasis, mul_zero, Finset.sum_const_zero]
  simpa only [ContMDiffNondegenerateMetric.lieDerivMetric_apply] using hbilin

section WeylKilling

variable (ψ γ : ℝ → ℝ → ℝ)
  (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioi 0))
  (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.univ ×ˢ Set.Ioi 0))

private theorem isKillingField_weyl_of_two_or_three (c : Fin 4) (hc : c = 2 ∨ c = 3) :
    (weylCylindricalMetric ψ γ hψ hγ).IsKillingField
      (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection (weylCoordField c) := by
  refine isKillingField_weyl_of_coord ((contMDiff_weylCoordField c).mdifferentiable (by simp))
    (fun i x ↦ mlieBracket_weylCoordField c i x) fun x i j ↦ ?_
  have hfun : (fun y ↦ weylCylindricalMetric ψ γ hψ hγ y (weylCoordField i y)
      (weylCoordField j y)) =
      fun y ↦ (if i = j then (weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) i) else 0) := by
    funext y
    rw [weylCoordField_apply, weylCoordField_apply, weylCylindricalMetric_basis]
    split_ifs <;> fin_cases i <;> rfl
  rw [hfun]
  split_ifs with hij
  · subst hij
    change mvfderiv weylModel (fun y ↦ weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) i) x
      (weylCoordField c x) = 0
    rcases hc with rfl | rfl <;> exact mvfderiv_weylEval (contDiffOn_weylDiagWeight hψ hγ i) x _
  · simp only [mvfderiv_const, zero_apply]

/-- The angular coordinate vector field `∂_φ` is always a Killing field of
`weylCylindricalMetric ψ γ`. -/
theorem isKillingField_weylDphi : (weylCylindricalMetric ψ γ hψ hγ).IsKillingField
    (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection weylDphi :=
  isKillingField_weyl_of_two_or_three ψ γ hψ hγ 2 (Or.inl rfl)

/-- The axial coordinate vector field `∂_z` is always a Killing field of
`weylCylindricalMetric ψ γ`. -/
theorem isKillingField_weylDz : (weylCylindricalMetric ψ γ hψ hγ).IsKillingField
    (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection weylDz :=
  isKillingField_weyl_of_two_or_three ψ γ hψ hγ 3 (Or.inr rfl)

/-- **Stationarity characterization**: `∂_t` is a Killing field of `weylCylindricalMetric ψ γ`
if and only if `∂_t ψ = 0` and `∂_t γ = 0` everywhere on `ℝ × (0, ∞)`. -/
theorem isKillingField_weylDt_iff :
    (weylCylindricalMetric ψ γ hψ hγ).IsKillingField
        (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection weylDt ↔
      ∀ t : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
        deriv (fun s ↦ ψ s r) t = 0 ∧ deriv (fun s ↦ γ s r) t = 0 := by
  let g := weylCylindricalMetric ψ γ hψ hγ
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have hdiag (x : WeylCylindricalSpace) (i : Fin 4) :
      g.lieDerivMetric g.leviCivitaConnection weylDt x (weylCoordBasis i) (weylCoordBasis i) =
        deriv (fun s ↦ weylDiagWeight ψ γ s (x.2.1 : ℝ) i) x.1 := by
    have hXi := (contMDiff_weylCoordField i).mdifferentiable (by simp) x
    have hV := contMDiff_weylDt.mdifferentiable (by simp) x
    have hbr : mlieBracket weylModel weylDt (weylCoordField i) x = 0 :=
      mlieBracket_weylCoordField 0 i x
    rw [← weylCoordField_apply i x, hcov.lieDerivMetric_eq_mvfderiv hV hXi hXi, hbr]
    simp only [map_zero, zero_apply, sub_zero]
    have hfun : (fun y ↦ g y (weylCoordField i y) (weylCoordField i y)) =
        fun y ↦ weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) i := by
      funext y
      rw [weylCoordField_apply, weylCylindricalMetric_basis,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      fin_cases i <;> rfl
    rw [hfun]
    change mvfderiv weylModel (fun y ↦ weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) i) x
      (weylCoordField 0 x) = _
    exact mvfderiv_weylEval (contDiffOn_weylDiagWeight hψ hγ i) x 0
  constructor
  · intro hK t r hr
    let x : WeylCylindricalSpace := (t, ⟨r, hr⟩, 0, 0)
    have hKx := (ContMDiffNondegenerateMetric.isKillingField_iff _ _ _).1 hK x
    have h3 : deriv (fun s ↦ Real.exp (2 * ψ s r)) t = 0 := by
      have h0 := congr($(hKx) (weylCoordBasis 3) (weylCoordBasis 3))
      change g.lieDerivMetric g.leviCivitaConnection weylDt x (weylCoordBasis 3)
        (weylCoordBasis 3) = 0 at h0
      exact (hdiag x 3).symm.trans h0
    have h1 : deriv (fun s ↦ Real.exp (2 * (γ s r - ψ s r))) t = 0 := by
      have h0 := congr($(hKx) (weylCoordBasis 1) (weylCoordBasis 1))
      change g.lieDerivMetric g.leviCivitaConnection weylDt x (weylCoordBasis 1)
        (weylCoordBasis 1) = 0 at h0
      exact (hdiag x 1).symm.trans h0
    have hdψ := hasDerivAt_weylT hψ t hr; have hdγ := hasDerivAt_weylT hγ t hr
    have hψ0 : deriv (fun s ↦ ψ s r) t = 0 := by
      rcases mul_eq_zero.mp ((((hdψ.const_mul 2).exp).deriv).symm.trans h3) with h | h
      · exact False.elim ((Real.exp_ne_zero _) h)
      · linarith
    have hγ0 : deriv (fun s ↦ γ s r) t = 0 := by
      rcases mul_eq_zero.mp (((((hdγ.sub hdψ).const_mul 2).exp).deriv).symm.trans h1) with h | h
      · exact False.elim ((Real.exp_ne_zero _) h)
      · linarith
    exact ⟨hψ0, hγ0⟩
  · intro hstat
    refine isKillingField_weyl_of_coord (contMDiff_weylDt.mdifferentiable (by simp))
      (fun i x ↦ mlieBracket_weylCoordField 0 i x) fun x i j ↦ ?_
    have hfun : (fun y ↦ g y (weylCoordField i y) (weylCoordField j y)) =
        fun y ↦ (if i = j then (weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) i) else 0) := by
      funext y
      rw [weylCoordField_apply, weylCoordField_apply, weylCylindricalMetric_basis]
      split_ifs <;> fin_cases i <;> rfl
    rw [hfun]
    split_ifs with hij
    · subst hij
      change mvfderiv weylModel (fun y ↦ weylDiagWeight ψ γ y.1 (y.2.1 : ℝ) i) x
        (weylCoordField 0 x) = 0
      rw [mvfderiv_weylEval (contDiffOn_weylDiagWeight hψ hγ i) x 0]
      obtain ⟨hψ0, hγ0⟩ := hstat x.1 (x.2.1 : ℝ) x.2.1.2
      have hdψ := hasDerivAt_weylT hψ x.1 x.2.1.2; have hdγ := hasDerivAt_weylT hγ x.1 x.2.1.2
      fin_cases i
      · exact ((((hdγ.sub hdψ).const_mul 2).exp).neg).deriv.trans (by simp [hψ0, hγ0])
      · exact (((hdγ.sub hdψ).const_mul 2).exp).deriv.trans (by simp [hψ0, hγ0])
      · exact (((hdψ.const_mul (-2)).exp).const_mul ((x.2.1 : ℝ) ^ 2)).deriv.trans
          (by simp [hψ0])
      · exact ((hdψ.const_mul 2).exp).deriv.trans (by simp [hψ0])
    · simp only [mvfderiv_const, zero_apply]

/-- **Non-stationarity criterion**: if `∂_t ψ ≠ 0` at some point of `ℝ × (0, ∞)`, then `∂_t` is
not a Killing field of `weylCylindricalMetric ψ γ`. -/
theorem not_isKillingField_weylDt_of_deriv_ne_zero {t r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ))
    (hdt : deriv (fun s ↦ ψ s r) t ≠ 0) :
    ¬ (weylCylindricalMetric ψ γ hψ hγ).IsKillingField
      (weylCylindricalMetric ψ γ hψ hγ).leviCivitaConnection weylDt :=
  fun hK ↦ hdt ((isKillingField_weylDt_iff ψ γ hψ hγ).1 hK t r hr).1

end WeylKilling

end Lorentzian

end
