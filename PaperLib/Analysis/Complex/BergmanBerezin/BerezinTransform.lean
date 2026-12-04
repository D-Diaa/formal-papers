/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.ReproducingKernel.Berezin
public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Berezin Transform on Reproducing Kernel and Multivariate Bergman Hilbert Spaces

Develops the operator-theoretic Berezin transform on both abstract scalar reproducing kernel
Hilbert spaces (`RKHS 𝕜 H X 𝕜` over `RCLike 𝕜`, complementing
`PaperLib.Analysis.ReproducingKernel.Berezin`) and multivariate Bergman Hilbert spaces
`Complex.bergmanSpace μ U` over open bounded domains `U ⊆ E` in finite-dimensional complex
Hilbert spaces `E`:

* **Abstract scalar RKHS Berezin transform extensions (`PaperLib.RKHS`)**: point separation and
  kernel non-vanishing on nontrivial spaces, unnormalized kernel pairing, supremum and
  submultiplicativity identities for `berezinNumber` and `berezinNorm`, nontrivial-space identity
  values without global non-vanishing, the Adjoint–Gram identity
  `berezinNorm A ^ 2 = berezinNumber (A.adjoint ∘L A)`, positive square-root Berezin bounds via
  continuous functional calculus, and orthonormal basis expansions of reproducing kernels.
* **Multivariate Bergman RKHS bridge and Berezin transform (`PaperLib.Complex`)**: the canonical
  `RKHS ℂ (bergmanSpace μ U) U ℂ` realization `bergmanSpaceRKHS`, Fréchet–Riesz representers
  `bergmanRepresenter`, normalized Bergman kernels `bergmanNormKernel`, and the Bergman Berezin
  transform `bergmanBerezinTransform`, Berezin range `bergmanBerezinRange`, and Berezin radius
  `bergmanBerezinRadius` bridged directly to the abstract RKHS Berezin calculus.
* **Conjugation symmetry and automorphism composition operators (`PaperLib.Complex`)**:
  conjugation invariance of planar convexity (`convex_image_star_iff`), bounded composition
  operators `bergmanAutCompOp` for biholomorphic automorphisms with uniformly bounded inverse
  complex Jacobian determinant, semigroup laws, the explicit kernel-ratio formula
  `bergmanBerezinTransform_compOp`, and a non-vacuity and separation witness on the unit disk.

## Main definitions

* `PaperLib.Complex.bergmanRepresenter`, `PaperLib.Complex.bergmanNormKernel`: Fréchet–Riesz
  reproducing representers and normalized reproducing kernels on `Complex.bergmanSpace μ U`.
* `PaperLib.Complex.bergmanSpaceRKHS`: canonical scalar `RKHS ℂ (bergmanSpace μ U) U ℂ`
  structure on `Complex.bergmanSpace μ U`.
* `PaperLib.Complex.bergmanBerezinTransform`, `PaperLib.Complex.bergmanBerezinRange`,
  `PaperLib.Complex.bergmanBerezinRadius`: Berezin transform, range, and radius of bounded
  operators on `Complex.bergmanSpace μ U`.
* `PaperLib.Complex.bergmanAutCompOp`: bounded composition operator induced by a biholomorphic
  automorphism with uniformly bounded inverse complex Jacobian determinant.

## Main results

* Kernel separation, Berezin symbol/set/number/norm extensions, Adjoint–Gram identity, positive
  square-root bounds, and Hilbert basis kernel expansions (`PaperLib.RKHS`):
  `eq_zero_of_forall_inner_scalarKer_eq_zero`, `eq_zero_of_forall_inner_scalarKer_right_eq_zero`,
  `exists_scalarKer_ne_zero`, `berezinSymbol_of_scalarKer_eq_zero`,
  `inner_scalarKer_apply_scalarKer`, `norm_berezinSymbol_le_opNorm`,
  `berezinSymbol_one_of_scalarKer_ne_zero`, `berezinSymbol_id_of_scalarKer_ne_zero`,
  `berezinSet_nonempty`, `berezinSet_nonempty_of_nontrivial`, `berezinSet_adjoint`,
  `berezinNumber_eq_iSup`, `berezinNorm_eq_iSup`, `berezinNorm_comp_le`,
  `berezinNumber_one_of_nontrivial`, `berezinNumber_id_of_nontrivial`,
  `berezinNorm_one_of_nontrivial`, `berezinNorm_id_of_nontrivial`,
  `berezinSymbol_adjoint_comp_self`, `berezinNorm_sq_eq_berezinNumber_adjoint_comp`,
  `berezinNorm_eq_sqrt_berezinNumber_adjoint_comp`, `berezinNorm_sqrt`,
  `berezinNumber_sqrt_le`, `berezinNumber_sqrt_conj_le`, `hasSum_scalarKer`,
  `hasSum_scalarKer_apply`, `summable_norm_apply_sq`, `norm_scalarKer_sq_eq_tsum`.
* Bergman reproducing kernels, RKHS bridges, and Berezin range/radius bounds (`PaperLib.Complex`):
  `inner_bergmanRepresenter`, `representative_bergmanRepresenter`, `norm_sq_bergmanRepresenter`,
  `inner_bergmanRepresenter_self`, `bergmanRepresenter_ne_zero`, `norm_bergmanNormKernel`,
  `representative_bergmanNormKernel`, `scalarKer_bergmanSpaceRKHS`,
  `normKerFun_bergmanSpaceRKHS`, `berezinSymbol_bergmanSpaceRKHS`, `berezinSet_bergmanSpaceRKHS`,
  `berezinNumber_bergmanSpaceRKHS`, `bergmanBerezinRange_subset_numericalRange`,
  `bergmanBerezinRadius_le_numericalRadius`, `bergmanBerezinRadius_le_opNorm`,
  `bergmanBerezinRange_id`, `convex_image_star_iff`.
* Bergman automorphism composition operators and kernel-ratio formula (`PaperLib.Complex`):
  `memLp_comp_of_isBiholomorphicOn`, `bergmanAutCompOp_representative`,
  `norm_bergmanAutCompOp_le`, `bergmanAutCompOp_id`, `bergmanAutCompOp_comp`,
  `bergmanBerezinTransform_compOp`, `bergmanBerezinTransform_bergmanAutCompOp`,
  `exists_bergmanBerezinRange_ne`.

## References

* K. Zhu, *Operator Theory in Function Spaces*, 2nd ed., Mathematical Surveys and Monographs
  **138**, American Mathematical Society (2007), DOI `10.1090/surv/138`, ISBN `9780821839652`.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press (2016), DOI `10.1017/cbo9781316219232`.
* F. A. Berezin, *Quantization*, Math. USSR-Izvestiya **8** (1974), 1109–1165,
  DOI `10.1070/im1974v008n05abeh002140`.
* A. Unterberger and H. Upmeier, *The Berezin transform and invariant differential operators*,
  Comm. Math. Phys. **164** (1994), 563–597, DOI `10.1007/bf02101491`.
* S. Axler and D. Zheng, *Compact operators via the Berezin transform*, Indiana Univ. Math. J.
  **47** (1998), 387–400, DOI `10.1512/iumj.1998.47.1407`.
* N. Zorboska, *Toeplitz operators with BMO symbols and the Berezin transform*, Int. J. Math.
  Math. Sci. (2003), DOI `10.1155/s0161171203212035`.
* M. T. Karaev, *Berezin symbol and invertibility of operators on the functional Hilbert spaces*,
  J. Funct. Anal. **238** (2006), 181–193, DOI `10.1016/j.jfa.2006.04.030`.
-/

public section

noncomputable section

/-! ### Part I: Abstract Scalar RKHS Berezin Transform Extensions -/

namespace PaperLib.RKHS

open ContinuousLinearMap Filter InnerProductSpace Metric Set Submodule Topology
open _root_.RKHS
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal lp

/-! #### 1. Kernel Separation and Non-Vanishing in Scalar RKHS -/

section KernelDensity

variable {𝕜 X : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X 𝕜]

/-- A vector in a scalar RKHS orthogonal on the left to every reproducing kernel `scalarKer H x`
is zero. -/
theorem eq_zero_of_forall_inner_scalarKer_eq_zero {f : H}
    (hf : ∀ x : X, ⟪scalarKer H x, f⟫_𝕜 = 0) : f = 0 :=
  _root_.RKHS.ext fun x ↦ by
    simpa only [inner_scalarKer_left, _root_.RKHS.coe_zero, Pi.zero_apply] using hf x

/-- A vector in a scalar RKHS orthogonal on the right to every reproducing kernel `scalarKer H x`
is zero. -/
theorem eq_zero_of_forall_inner_scalarKer_right_eq_zero {f : H}
    (hf : ∀ x : X, ⟪f, scalarKer H x⟫_𝕜 = 0) : f = 0 :=
  eq_zero_of_forall_inner_scalarKer_eq_zero fun x ↦ by
    simpa only [← inner_conj_symm f, map_eq_zero] using hf x

/-- Every nontrivial scalar RKHS possesses at least one point with nonzero reproducing kernel. -/
theorem exists_scalarKer_ne_zero [Nontrivial H] : ∃ x : X, scalarKer H x ≠ 0 := by
  by_contra! h
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  exact hf (eq_zero_of_forall_inner_scalarKer_eq_zero fun x ↦ by simp [h x])

end KernelDensity

/-! #### 2. Berezin Symbol and Berezin Set Extensions -/

section BerezinCoreExt

variable {𝕜 X : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X 𝕜]

/-- At a point where `scalarKer H x = 0`, `berezinSymbol A x = 0`. -/
theorem berezinSymbol_of_scalarKer_eq_zero (A : H →L[𝕜] H) {x : X} (hx : scalarKer H x = 0) :
    berezinSymbol A x = 0 := by
  simp [berezinSymbol_def, hx]

/-- Recovering the unnormalized kernel pairing `⟪scalarKer H x, A (scalarKer H x)⟫_𝕜` from
`berezinSymbol A x`. -/
theorem inner_scalarKer_apply_scalarKer (A : H →L[𝕜] H) (x : X) :
    ⟪scalarKer H x, A (scalarKer H x)⟫_𝕜 =
      ((‖scalarKer H x‖ ^ 2 : ℝ) : 𝕜) * berezinSymbol A x := by
  conv_lhs => rw [scalarKer_eq_norm_smul_normKerFun H x]
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
    ← RCLike.ofReal_mul, ← sq, berezinSymbol_def]

/-- Pointwise operator-norm bound `‖berezinSymbol A x‖ ≤ ‖A‖`. -/
theorem norm_berezinSymbol_le_opNorm (A : H →L[𝕜] H) (x : X) :
    ‖berezinSymbol A x‖ ≤ ‖A‖ :=
  (norm_berezinSymbol_le_norm_apply A x).trans (norm_apply_normKerFun_le_opNorm A x)

/-- At any point with `scalarKer H x ≠ 0`, the Berezin symbol of `1` equals `1`. -/
theorem berezinSymbol_one_of_scalarKer_ne_zero {x : X} (hx : scalarKer H x ≠ 0) :
    berezinSymbol (1 : H →L[𝕜] H) x = 1 := by
  rw [berezinSymbol_def, one_def, id_apply, inner_self_eq_norm_sq_to_K, norm_normKerFun hx,
    RCLike.ofReal_one, one_pow]

/-- At any point with `scalarKer H x ≠ 0`, the Berezin symbol of `ContinuousLinearMap.id 𝕜 H`
equals `1`. -/
theorem berezinSymbol_id_of_scalarKer_ne_zero {x : X} (hx : scalarKer H x ≠ 0) :
    berezinSymbol (.id 𝕜 H) x = 1 :=
  berezinSymbol_one_of_scalarKer_ne_zero hx

/-- Over a nonempty domain `X`, `berezinSet A` is nonempty. -/
theorem berezinSet_nonempty [Nonempty X] (A : H →L[𝕜] H) : (berezinSet A).Nonempty := by
  rw [berezinSet_def]
  exact Set.range_nonempty _

/-- On any nontrivial scalar RKHS, `berezinSet A` is nonempty. -/
theorem berezinSet_nonempty_of_nontrivial [Nontrivial H] (A : H →L[𝕜] H) :
    (berezinSet A).Nonempty := by
  obtain ⟨x, -⟩ := exists_scalarKer_ne_zero (H := H)
  exact ⟨berezinSymbol A x, mem_berezinSet_iff.mpr ⟨x, rfl⟩⟩

/-- Adjoint conjugation of the Berezin set: `berezinSet A.adjoint = star '' berezinSet A`. -/
@[simp]
theorem berezinSet_adjoint (A : H →L[𝕜] H) :
    berezinSet A.adjoint = star '' berezinSet A := by
  ext z
  simp only [mem_berezinSet_iff, berezinSymbol_adjoint, Set.mem_image, RCLike.star_def]
  exact ⟨fun ⟨x, hz⟩ ↦ ⟨berezinSymbol A x, ⟨x, rfl⟩, hz⟩,
    fun ⟨_, ⟨x, rfl⟩, hz⟩ ↦ ⟨x, hz⟩⟩

end BerezinCoreExt

/-! #### 3. Supremum Formulas, Composition Bounds, Adjoint–Gram Identity, and Square-Root Bounds -/

section BerezinInequalitiesExt

variable {𝕜 X₁ : Type*} [RCLike 𝕜]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [RKHS 𝕜 H₁ X₁ 𝕜]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Indexed supremum formula `berezinNumber A = ⨆ x₁ : X₁, ‖berezinSymbol A x₁‖`. -/
theorem berezinNumber_eq_iSup (A : H₁ →L[𝕜] H₁) :
    berezinNumber A = ⨆ x₁ : X₁, ‖berezinSymbol A x₁‖ := by
  have hbdd : BddAbove (Set.range fun x₁ : X₁ ↦ ‖berezinSymbol A x₁‖) :=
    ⟨‖A‖, by rintro _ ⟨x₁, rfl⟩; exact norm_berezinSymbol_le_opNorm A x₁⟩
  refine le_antisymm ?_ ?_
  · rw [berezinNumber_le_iff (Real.iSup_nonneg fun x₁ ↦ norm_nonneg _)]
    exact fun x₁ ↦ le_ciSup hbdd x₁
  · exact Real.sSup_le (by rintro _ ⟨x₁, rfl⟩; exact norm_berezinSymbol_le_berezinNumber A x₁)
      (berezinNumber_nonneg A)

/-- Indexed supremum formula `berezinNorm A = ⨆ x₁ : X₁, ‖A (normKerFun H₁ x₁)‖`. -/
theorem berezinNorm_eq_iSup (A : H₁ →L[𝕜] H₁) :
    berezinNorm A = ⨆ x₁ : X₁, ‖A (normKerFun H₁ x₁)‖ := by
  have hbdd := bddAbove_range_norm_apply_normKerFun A
  refine le_antisymm ?_ ?_
  · rw [berezinNorm_le_iff (Real.iSup_nonneg fun x₁ ↦ norm_nonneg _)]
    exact fun x₁ ↦ le_ciSup hbdd x₁
  · exact Real.sSup_le (by rintro _ ⟨x₁, rfl⟩; exact norm_apply_normKerFun_le_berezinNorm A x₁)
      (berezinNorm_nonneg A)

/-- Left operator-norm submultiplicativity of `berezinNorm` under composition of endomorphisms. -/
theorem berezinNorm_comp_le (B A : H₁ →L[𝕜] H₁) :
    berezinNorm (B ∘L A) ≤ ‖B‖ * berezinNorm A := by
  rw [berezinNorm_le_iff (mul_nonneg (opNorm_nonneg B) (berezinNorm_nonneg A))]
  intro x₁
  exact (B.le_opNorm (A (normKerFun H₁ x₁))).trans <|
    mul_le_mul_of_nonneg_left (norm_apply_normKerFun_le_berezinNorm A x₁) (opNorm_nonneg B)

/-- On a nontrivial scalar RKHS, `berezinNumber 1 = 1`. -/
@[simp, grind =]
theorem berezinNumber_one_of_nontrivial [Nontrivial H₁] :
    berezinNumber (1 : H₁ →L[𝕜] H₁) = 1 := by
  refine le_antisymm ((berezinNumber_le_opNorm 1).trans norm_one.le) ?_
  obtain ⟨x₁, hx₁⟩ := exists_scalarKer_ne_zero (H := H₁)
  simpa only [berezinSymbol_one_of_scalarKer_ne_zero hx₁, norm_one] using
    norm_berezinSymbol_le_berezinNumber (1 : H₁ →L[𝕜] H₁) x₁

/-- On a nontrivial scalar RKHS, `berezinNumber (.id 𝕜 H₁) = 1`. -/
@[simp, grind =]
theorem berezinNumber_id_of_nontrivial [Nontrivial H₁] :
    berezinNumber (.id 𝕜 H₁) = 1 :=
  berezinNumber_one_of_nontrivial

/-- On a nontrivial scalar RKHS, `berezinNorm 1 = 1`. -/
@[simp, grind =]
theorem berezinNorm_one_of_nontrivial [Nontrivial H₁] :
    berezinNorm (1 : H₁ →L[𝕜] H₁) = 1 :=
  le_antisymm ((berezinNorm_le_opNorm 1).trans norm_one.le)
    ((berezinNumber_one_of_nontrivial (H₁ := H₁)).symm.trans_le (berezinNumber_le_berezinNorm 1))

/-- On a nontrivial scalar RKHS, `berezinNorm (.id 𝕜 H₁) = 1`. -/
@[simp, grind =]
theorem berezinNorm_id_of_nontrivial [Nontrivial H₁] :
    berezinNorm (.id 𝕜 H₁) = 1 :=
  berezinNorm_one_of_nontrivial

section AdjointGram

variable [CompleteSpace H₂]

/-- Pointwise Berezin symbol of the Gram operator `A.adjoint ∘L A`:
`berezinSymbol (A.adjoint ∘L A) x₁ = ‖A (normKerFun H₁ x₁)‖ ^ 2`. -/
theorem berezinSymbol_adjoint_comp_self (A : H₁ →L[𝕜] H₂) (x₁ : X₁) :
    berezinSymbol (A.adjoint ∘L A) x₁ = ((‖A (normKerFun H₁ x₁)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [berezinSymbol_def, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_pow]

/-- **Adjoint–Gram identity**: `berezinNorm A ^ 2 = berezinNumber (A.adjoint ∘L A)`. -/
theorem berezinNorm_sq_eq_berezinNumber_adjoint_comp (A : H₁ →L[𝕜] H₁) :
    berezinNorm A ^ 2 = berezinNumber (A.adjoint ∘L A) := by
  have hmod : A.modulus ^ 2 = A.adjoint ∘L A := by
    ext x
    simp [sq, mul_apply_eq_comp, ContinuousLinearMap.modulus_modulus_apply]
  rw [← hmod, berezinNumber_modulus_sq]

/-- Square-root form of the Adjoint–Gram identity:
`berezinNorm A = √(berezinNumber (A.adjoint ∘L A))`. -/
theorem berezinNorm_eq_sqrt_berezinNumber_adjoint_comp (A : H₁ →L[𝕜] H₁) :
    berezinNorm A = √(berezinNumber (A.adjoint ∘L A)) := by
  rw [← berezinNorm_sq_eq_berezinNumber_adjoint_comp, Real.sqrt_sq (berezinNorm_nonneg A)]

end AdjointGram

section PositiveSqrt

variable [Algebra ℝ (H₁ →L[𝕜] H₁)] [IsScalarTower ℝ 𝕜 (H₁ →L[𝕜] H₁)]

/-- For any positive operator `0 ≤ B` on a scalar RKHS `H₁`,
`berezinNorm (CFC.sqrt B) = √(berezinNumber B)`. -/
theorem berezinNorm_sqrt {B : H₁ →L[𝕜] H₁} (hB : 0 ≤ B) :
    berezinNorm (CFC.sqrt B) = √(berezinNumber B) := by
  have hself : (CFC.sqrt B).adjoint = CFC.sqrt B :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)).isSelfAdjoint
  have hcomp : (CFC.sqrt B).adjoint ∘L CFC.sqrt B = B := by
    rw [hself]
    exact CFC.sqrt_mul_sqrt_self B hB
  rw [berezinNorm_eq_sqrt_berezinNumber_adjoint_comp, hcomp]

/-- **Positive square-root Berezin inequality**: for any positive operator `0 ≤ B` on a scalar
RKHS `H₁`, `berezinNumber (CFC.sqrt B) ≤ √(berezinNumber B)`. -/
theorem berezinNumber_sqrt_le {B : H₁ →L[𝕜] H₁} (hB : 0 ≤ B) :
    berezinNumber (CFC.sqrt B) ≤ √(berezinNumber B) :=
  (berezinNumber_le_berezinNorm (CFC.sqrt B)).trans_eq (berezinNorm_sqrt hB)

/-- **Conjugated positive square-root Berezin inequality**: for any positive operator `0 ≤ P` on
`H₂` and any bounded linear operator `A : H₁ →L[𝕜] H₂`,
`berezinNumber (CFC.sqrt (A.adjoint ∘L P ∘L A)) ≤ √(berezinNumber (A.adjoint ∘L P ∘L A))`. -/
theorem berezinNumber_sqrt_conj_le [CompleteSpace H₂] {P : H₂ →L[𝕜] H₂} (hP : 0 ≤ P)
    (A : H₁ →L[𝕜] H₂) :
    berezinNumber (CFC.sqrt (A.adjoint ∘L P ∘L A)) ≤
      √(berezinNumber (A.adjoint ∘L P ∘L A)) := by
  have hpos : 0 ≤ A.adjoint ∘L P ∘L A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hP).adjoint_conj A)
  exact berezinNumber_sqrt_le hpos

end PositiveSqrt

end BerezinInequalitiesExt

/-! #### 4. Orthonormal Basis Expansion of the Reproducing Kernel -/

section OrthonormalExpansion

variable {𝕜 X ι : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X 𝕜]

/-- **Orthonormal basis expansion of `scalarKer`**: for any Hilbert basis `b : HilbertBasis ι 𝕜 H`
and `x : X`, `scalarKer H x = ∑' i : ι, conj (b i x) • b i` unconditionally in `H`. -/
theorem hasSum_scalarKer (b : HilbertBasis ι 𝕜 H) (x : X) :
    HasSum (fun i : ι ↦ conj (b i x) • b i) (scalarKer H x) := by
  simpa only [HilbertBasis.repr_apply_apply, inner_scalarKer_right] using
    b.hasSum_repr (scalarKer H x)

/-- Two-point reproducing kernel expansion along a Hilbert basis `b : HilbertBasis ι 𝕜 H`:
`HasSum (fun i : ι ↦ conj (b i x) * b i y) (scalarKer H x y)`. -/
theorem hasSum_scalarKer_apply (b : HilbertBasis ι 𝕜 H) (x y : X) :
    HasSum (fun i : ι ↦ conj (b i x) * b i y) (scalarKer H x y) := by
  simpa only [eval_apply, map_smul, smul_eq_mul] using (eval H y).hasSum (hasSum_scalarKer b x)

/-- Square-summability of point evaluations `i ↦ ‖b i x‖ ^ 2` along any Hilbert basis `b`. -/
theorem summable_norm_apply_sq (b : HilbertBasis ι 𝕜 H) (x : X) :
    Summable (fun i : ι ↦ ‖b i x‖ ^ 2) := by
  have h := (lp.memℓp (b.repr (scalarKer H x))).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine h.congr fun i ↦ ?_
  have hi : ‖(b.repr (scalarKer H x)) i‖ = ‖b i x‖ := by
    rw [HilbertBasis.repr_apply_apply, inner_scalarKer_right, RCLike.norm_conj]
  rw [hi, ENNReal.toReal_ofNat, Real.rpow_two]

/-- Diagonal kernel norm identity `‖scalarKer H x‖ ^ 2 = ∑' i : ι, ‖b i x‖ ^ 2` for any Hilbert
basis `b : HilbertBasis ι 𝕜 H`. -/
theorem norm_scalarKer_sq_eq_tsum (b : HilbertBasis ι 𝕜 H) (x : X) :
    ‖scalarKer H x‖ ^ 2 = ∑' i : ι, ‖b i x‖ ^ 2 := by
  have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (b.repr (scalarKer H x))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hnorm
  rw [hnorm]
  refine tsum_congr fun i ↦ ?_
  have hi : ‖(b.repr (scalarKer H x)) i‖ = ‖b i x‖ := by
    rw [HilbertBasis.repr_apply_apply, inner_scalarKer_right, RCLike.norm_conj]
  rw [hi]

end OrthonormalExpansion

end PaperLib.RKHS

/-! ### Part II: Multivariate Bergman Space RKHS Bridge, Berezin Transform, and Composition -/

namespace PaperLib.Complex

open Filter Function MeasureTheory Metric Set Topology
open _root_.Complex
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! #### 1. Normalized Bergman Kernels, RKHS Realization, and Berezin Transform -/

section ReproducingKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fréchet–Riesz reproducing representer of point evaluation at `z` in `bergmanSpace μ U`. -/
def bergmanRepresenter (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (z : E) : bergmanSpace μ U :=
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  (InnerProductSpace.toDual ℂ (bergmanSpace μ U)).symm (bergmanEvalCLM μ hU z)

/-- Definitional expansion of `PaperLib.Complex.bergmanRepresenter`. -/
theorem bergmanRepresenter_def (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (z : E) :
    bergmanRepresenter μ hU z =
      let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
      (InnerProductSpace.toDual ℂ (bergmanSpace μ U)).symm (bergmanEvalCLM μ hU z) := by
  rfl

/-- Inner product with `bergmanRepresenter μ hU z` evaluates `bergmanEvalCLM μ hU z`. -/
@[grind =]
theorem inner_bergmanRepresenter (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (z : E) (u : bergmanSpace μ U) :
    ⟪bergmanRepresenter μ hU z, u⟫_ℂ = bergmanEvalCLM μ hU z u := by
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  exact InnerProductSpace.toDual_symm_apply

omit [FiniteDimensional ℂ E] [BorelSpace E] in
private lemma inner_bergmanSpace_eq_setIntegral {μ : Measure E} {U : Set E}
    {u v : bergmanSpace μ U} {g f : E → ℂ}
    (hu : (u : Lp ℂ 2 (μ.restrict U)) =ᵐ[μ.restrict U] g)
    (hv : (v : Lp ℂ 2 (μ.restrict U)) =ᵐ[μ.restrict U] f) :
    ⟪u, v⟫_ℂ = ∫ x in U, conj (g x) * f x ∂μ := by
  rw [Submodule.coe_inner, L2.inner_def]
  exact integral_congr_ae (hu.mp (hv.mono fun x hfx hgx ↦ by
    dsimp only; rw [hfx, hgx, RCLike.inner_apply, mul_comm]))

/-- For `z, w ∈ U`, the holomorphic representative of `bergmanRepresenter μ hU z` at `w` equals
`bergmanKernel μ U w z`. -/
@[simp, grind =]
theorem representative_bergmanRepresenter {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    BergmanSpace.representative (bergmanRepresenter μ hU z) w = bergmanKernel μ U w z := by
  let k := bergmanRepresenter μ hU z
  have hrep : ∀ f : E → ℂ, DifferentiableOn ℂ f U → MemLp f 2 (μ.restrict U) →
      ∫ x in U, conj (BergmanSpace.representative k x) * f x ∂μ = f z := by
    intro f hf hfm
    rw [← inner_bergmanSpace_eq_setIntegral (BergmanSpace.coeFn_ae_eq_representative k)
      (BergmanSpace.coeFn_of f hf hfm)]
    rw [inner_bergmanRepresenter, bergmanEvalCLM_apply_of_mem μ hU hz,
      BergmanSpace.representative_of hU f hf hfm hz]
  have hk_mem : MemLp (BergmanSpace.representative k) 2 (μ.restrict U) :=
    (Lp.memLp (k : Lp ℂ 2 (μ.restrict U))).ae_eq (BergmanSpace.coeFn_ae_eq_representative k)
  exact (eq_bergmanKernel_of_reproducing hU hz
    (BergmanSpace.differentiableOn_representative k) hk_mem hrep w hw).symm

/-- For `z ∈ U`, the squared norm of `bergmanRepresenter μ hU z` equals
`(bergmanKernel μ U z z).re`. -/
theorem norm_sq_bergmanRepresenter {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) :
    ‖bergmanRepresenter μ hU z‖ ^ 2 = (bergmanKernel μ U z z).re := by
  have hre : ((‖bergmanRepresenter μ hU z‖ ^ 2 : ℝ) : ℂ) =
      ⟪bergmanRepresenter μ hU z, bergmanRepresenter μ hU z⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
  have hev : ⟪bergmanRepresenter μ hU z, bergmanRepresenter μ hU z⟫_ℂ =
      bergmanKernel μ U z z := by
    rw [inner_bergmanRepresenter, bergmanEvalCLM_apply_of_mem μ hU hz,
      representative_bergmanRepresenter hU hz hz]
  have h := congrArg _root_.Complex.re (hre.trans hev)
  rwa [ofReal_re] at h

/-- For `z ∈ U`,
`⟪bergmanRepresenter μ hU z, bergmanRepresenter μ hU z⟫_ℂ = bergmanKernel μ U z z`. -/
theorem inner_bergmanRepresenter_self {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) :
    ⟪bergmanRepresenter μ hU z, bergmanRepresenter μ hU z⟫_ℂ = bergmanKernel μ U z z := by
  rw [inner_bergmanRepresenter, bergmanEvalCLM_apply_of_mem μ hU hz,
    representative_bergmanRepresenter hU hz hz]

/-- On a bounded open set `U`, `bergmanRepresenter μ hU z ≠ 0` for every `z ∈ U`. -/
theorem bergmanRepresenter_ne_zero {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) :
    bergmanRepresenter μ hU z ≠ 0 := by
  intro h0
  have hsq := norm_sq_bergmanRepresenter (μ := μ) hU hz
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  exact (re_bergmanKernel_self_pos (μ := μ) hU hbdd hz).ne' hsq.symm

/-- Normalized Bergman reproducing kernel `k_z = K_z / ‖K_z‖` at `z ∈ U`. -/
def bergmanNormKernel (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (z : E) : bergmanSpace μ U :=
  ((‖bergmanRepresenter μ hU z‖ : ℝ)⁻¹ : ℂ) • bergmanRepresenter μ hU z

/-- Definitional expansion of `PaperLib.Complex.bergmanNormKernel`. -/
theorem bergmanNormKernel_def (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (z : E) :
    bergmanNormKernel μ hU z =
      ((‖bergmanRepresenter μ hU z‖ : ℝ)⁻¹ : ℂ) • bergmanRepresenter μ hU z := by
  rfl

/-- On a bounded open set `U`, `‖bergmanNormKernel μ hU z‖ = 1` for every `z ∈ U`. -/
theorem norm_bergmanNormKernel {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) :
    ‖bergmanNormKernel μ hU z‖ = 1 := by
  have hpos : 0 < ‖bergmanRepresenter μ hU z‖ :=
    norm_pos_iff.mpr (bergmanRepresenter_ne_zero hU hbdd hz)
  rw [bergmanNormKernel_def, norm_smul, norm_inv, _root_.Complex.norm_real,
    Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Representative evaluation of `bergmanNormKernel μ hU z` at `w ∈ U`. -/
@[simp, grind =]
theorem representative_bergmanNormKernel {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    BergmanSpace.representative (bergmanNormKernel μ hU z) w =
      ((Real.sqrt (bergmanKernel μ U z z).re : ℝ)⁻¹ : ℂ) * bergmanKernel μ U w z := by
  rw [bergmanNormKernel_def, BergmanSpace.representative_smul hU _ _ hw,
    representative_bergmanRepresenter hU hz hw, smul_eq_mul,
    ← Real.sqrt_sq (norm_nonneg (bergmanRepresenter μ hU z)),
    norm_sq_bergmanRepresenter hU hz]

/-- Canonical scalar `RKHS` structure on `bergmanSpace μ U` over `U` via holomorphic point
evaluation `bergmanEvalCLM μ hU`. -/
@[instance_reducible]
def bergmanSpaceRKHS (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure] :
    RKHS ℂ (bergmanSpace μ U) U ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : U ↦ bergmanEvalCLM μ hU z.1
  coeCLM_injective u₁ u₂ h := BergmanSpace.ext hU fun z hz ↦ by
    have hpt := congrFun h ⟨z, hz⟩
    simpa only [ContinuousLinearMap.pi_apply, bergmanEvalCLM_apply_of_mem μ hU hz] using hpt

/-- Identification of the RKHS reproducing kernel `RKHS.scalarKer` on `bergmanSpace μ U` with
`bergmanRepresenter`. -/
theorem scalarKer_bergmanSpaceRKHS (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (z : U) :
    let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
    let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
    _root_.RKHS.scalarKer (bergmanSpace μ U) z = bergmanRepresenter μ hU z.1 := by
  dsimp only
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [_root_.RKHS.inner_scalarKer_left, inner_bergmanRepresenter]
  change (ContinuousLinearMap.pi fun w : U ↦ bergmanEvalCLM μ hU w.1) u z = _
  simp

/-- Identification of the normalized RKHS kernel `RKHS.normKerFun` on `bergmanSpace μ U` with
`bergmanNormKernel`. -/
theorem normKerFun_bergmanSpaceRKHS (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (z : U) :
    let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
    let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
    _root_.RKHS.normKerFun (bergmanSpace μ U) z = bergmanNormKernel μ hU z.1 := by
  dsimp only
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  rw [_root_.RKHS.normKerFun_eq_smul, scalarKer_bergmanSpaceRKHS μ hU z, bergmanNormKernel_def,
    RCLike.ofReal_eq_complex_ofReal]

/-- On a bounded open set `U`, `bergmanSpaceRKHS μ hU` is nonvanishing. -/
theorem isNonvanishing_bergmanSpaceRKHS (μ : Measure E) {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure] :
    let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
    _root_.RKHS.IsNonvanishing (bergmanSpace μ U) := by
  dsimp only
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  rw [_root_.RKHS.isNonvanishing_iff_scalarKer_ne_zero]
  intro z
  rw [scalarKer_bergmanSpaceRKHS μ hU z]
  exact bergmanRepresenter_ne_zero hU hbdd z.2

end ReproducingKernel

section Berezin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Berezin transform** `T̃(z) = ⟪k_z, T k_z⟫_ℂ` of a bounded linear operator
`T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U`, extended by `0` outside `U`. -/
def bergmanBerezinTransform (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) (z : E) : ℂ :=
  @ite _ (z ∈ U) (Classical.propDecidable _)
    ⟪bergmanNormKernel μ hU z, T (bergmanNormKernel μ hU z)⟫_ℂ 0

/-- Definitional expansion of `PaperLib.Complex.bergmanBerezinTransform`. -/
theorem bergmanBerezinTransform_def (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) (z : E) :
    bergmanBerezinTransform μ hU T z =
      @ite _ (z ∈ U) (Classical.propDecidable _)
        ⟪bergmanNormKernel μ hU z, T (bergmanNormKernel μ hU z)⟫_ℂ 0 := by
  rfl

/-- Evaluation of `PaperLib.Complex.bergmanBerezinTransform` at `z ∈ U`. -/
@[simp, grind =]
theorem bergmanBerezinTransform_apply_of_mem {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) {z : E} (hz : z ∈ U) :
    bergmanBerezinTransform μ hU T z =
      ⟪bergmanNormKernel μ hU z, T (bergmanNormKernel μ hU z)⟫_ℂ := by
  rw [bergmanBerezinTransform_def]
  split_ifs
  rfl

/-- Outside `U`, `PaperLib.Complex.bergmanBerezinTransform` vanishes. -/
@[simp, grind =]
theorem bergmanBerezinTransform_apply_of_notMem {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) {z : E} (hz : z ∉ U) :
    bergmanBerezinTransform μ hU T z = 0 := by
  rw [bergmanBerezinTransform_def]
  split_ifs
  rfl

/-- **Berezin range** `B(T) = {T̃(z) : z ∈ U}` of `T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U`. -/
def bergmanBerezinRange (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) : Set ℂ :=
  Set.range fun z : U ↦ bergmanBerezinTransform μ hU T z

/-- Definitional expansion of `PaperLib.Complex.bergmanBerezinRange`. -/
theorem bergmanBerezinRange_def (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    bergmanBerezinRange μ hU T = Set.range fun z : U ↦ bergmanBerezinTransform μ hU T z := by
  rfl

/-- Membership characterization of `PaperLib.Complex.bergmanBerezinRange`. -/
@[grind =]
theorem mem_bergmanBerezinRange_iff {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U} {w : ℂ} :
    w ∈ bergmanBerezinRange μ hU T ↔ ∃ z ∈ U, bergmanBerezinTransform μ hU T z = w := by
  rw [bergmanBerezinRange_def, Set.mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz⟩, fun ⟨z, hz, hw⟩ ↦ ⟨⟨z, hz⟩, hw⟩⟩

/-- **Berezin radius** of `T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U`. -/
def bergmanBerezinRadius (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) : ℝ :=
  sSup (norm '' bergmanBerezinRange μ hU T)

/-- Definitional expansion of `PaperLib.Complex.bergmanBerezinRadius`. -/
theorem bergmanBerezinRadius_def (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    bergmanBerezinRadius μ hU T = sSup (norm '' bergmanBerezinRange μ hU T) := by
  rfl

/-- Bridge: on `U`, `RKHS.berezinSymbol T` under `bergmanSpaceRKHS μ hU` coincides with
`bergmanBerezinTransform μ hU T`. -/
theorem berezinSymbol_bergmanSpaceRKHS {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) (z : U) :
    let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
    let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
    _root_.RKHS.berezinSymbol T z = bergmanBerezinTransform μ hU T z.1 := by
  dsimp only
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  rw [_root_.RKHS.berezinSymbol_def, normKerFun_bergmanSpaceRKHS μ hU z,
    bergmanBerezinTransform_apply_of_mem hU T z.2]

/-- Bridge: `RKHS.berezinSet T` under `bergmanSpaceRKHS μ hU` coincides with
`bergmanBerezinRange μ hU T`. -/
theorem berezinSet_bergmanSpaceRKHS {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
    let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
    _root_.RKHS.berezinSet T = bergmanBerezinRange μ hU T := by
  dsimp only
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  rw [_root_.RKHS.berezinSet_def, bergmanBerezinRange_def]
  congr 1
  funext z
  exact berezinSymbol_bergmanSpaceRKHS hU T z

/-- Bridge: `RKHS.berezinNumber T` under `bergmanSpaceRKHS μ hU` coincides with
`bergmanBerezinRadius μ hU T`. -/
theorem berezinNumber_bergmanSpaceRKHS {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
    let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
    _root_.RKHS.berezinNumber T = bergmanBerezinRadius μ hU T := by
  dsimp only
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  rw [_root_.RKHS.berezinNumber_def, bergmanBerezinRadius_def, berezinSet_bergmanSpaceRKHS hU T]

/-- When `U` is nonempty, `bergmanBerezinRange μ hU T` is nonempty. -/
theorem bergmanBerezinRange_nonempty {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] (hne : U.Nonempty) (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    (bergmanBerezinRange μ hU T).Nonempty := by
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  let _ : Nonempty U := hne.to_subtype
  rw [← berezinSet_bergmanSpaceRKHS hU T]
  exact PaperLib.RKHS.berezinSet_nonempty T

/-- On a bounded open set `U`, `bergmanBerezinRange μ hU T` is contained in `T.numericalRange`. -/
theorem bergmanBerezinRange_subset_numericalRange {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    bergmanBerezinRange μ hU T ⊆ T.numericalRange := by
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  let _ : _root_.RKHS.IsNonvanishing (bergmanSpace μ U) :=
    isNonvanishing_bergmanSpaceRKHS μ hU hbdd
  rw [← berezinSet_bergmanSpaceRKHS hU T]
  exact _root_.RKHS.berezinSet_subset_numericalRange T

/-- The Berezin range of every bounded operator on `bergmanSpace μ U` (`U` open, bounded) is
bounded. -/
theorem isBounded_bergmanBerezinRange {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    Bornology.IsBounded (bergmanBerezinRange μ hU T) :=
  T.isBounded_numericalRange.subset (bergmanBerezinRange_subset_numericalRange hU hbdd T)

/-- Norms of elements of `bergmanBerezinRange μ hU T` are bounded above. -/
theorem bddAbove_norm_image_bergmanBerezinRange {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    BddAbove (norm '' bergmanBerezinRange μ hU T) :=
  T.bddAbove_norm_image_numericalRange.mono
    (Set.image_mono (bergmanBerezinRange_subset_numericalRange hU hbdd T))

/-- Every Berezin transform value on `U` has norm at most `bergmanBerezinRadius μ hU T`. -/
theorem norm_bergmanBerezinTransform_le_bergmanBerezinRadius {μ : Measure E} {U : Set E}
    (hU : IsOpen U) (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure]
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) {z : E} (hz : z ∈ U) :
    ‖bergmanBerezinTransform μ hU T z‖ ≤ bergmanBerezinRadius μ hU T :=
  le_csSup (bddAbove_norm_image_bergmanBerezinRange hU hbdd T)
    ⟨bergmanBerezinTransform μ hU T z, (mem_bergmanBerezinRange_iff hU).mpr ⟨z, hz, rfl⟩, rfl⟩

/-- The Berezin radius is bounded above by the numerical radius. -/
theorem bergmanBerezinRadius_le_numericalRadius {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure] (hne : U.Nonempty)
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    bergmanBerezinRadius μ hU T ≤ T.numericalRadius :=
  csSup_le_csSup T.bddAbove_norm_image_numericalRange
    ((bergmanBerezinRange_nonempty hU hne T).image norm)
    (Set.image_mono (bergmanBerezinRange_subset_numericalRange hU hbdd T))

/-- The Berezin radius is bounded above by the operator norm. -/
theorem bergmanBerezinRadius_le_opNorm {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure] (hne : U.Nonempty)
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U) :
    bergmanBerezinRadius μ hU T ≤ ‖T‖ :=
  (bergmanBerezinRadius_le_numericalRadius hU hbdd hne T).trans T.numericalRadius_le_opNorm

/-- The Berezin transform of the identity operator equals `1` on `U`. -/
theorem bergmanBerezinTransform_id {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ U) :
    bergmanBerezinTransform μ hU (ContinuousLinearMap.id ℂ (bergmanSpace μ U)) z = 1 := by
  let _ : CompleteSpace (bergmanSpace μ U) := BergmanSpace.completeSpace hU
  let _ : RKHS ℂ (bergmanSpace μ U) U ℂ := bergmanSpaceRKHS μ hU
  let _ : _root_.RKHS.IsNonvanishing (bergmanSpace μ U) :=
    isNonvanishing_bergmanSpaceRKHS μ hU hbdd
  rw [← berezinSymbol_bergmanSpaceRKHS hU _ ⟨z, hz⟩, _root_.RKHS.berezinSymbol_id]

/-- When `U` is nonempty and bounded, the Berezin range of the identity operator is `{1}`. -/
@[simp]
theorem bergmanBerezinRange_id {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure] (hne : U.Nonempty) :
    bergmanBerezinRange μ hU (ContinuousLinearMap.id ℂ (bergmanSpace μ U)) = {1} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨bergmanBerezinRange_nonempty hU hne _, fun w hw ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := (mem_bergmanBerezinRange_iff hU).mp hw
  exact bergmanBerezinTransform_id hU hbdd hz

end Berezin

/-! #### 2. Convexity Under Complex Conjugation -/

section ConvexityConjugation

/-- Real convexity in `ℂ` is invariant under complex conjugation (`star`). -/
theorem convex_image_star_iff {s : Set ℂ} :
    Convex ℝ (star '' s) ↔ Convex ℝ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.linear_image _root_.Complex.conjCLE.toLinearMap⟩
  have heq : s = star '' (star '' s) := by
    ext z
    simp only [Set.mem_image]
    exact ⟨fun hz ↦ ⟨star z, ⟨z, hz, rfl⟩, star_star z⟩,
      fun ⟨w, ⟨y, hy, hyw⟩, hzw⟩ ↦ by rwa [← hzw, ← hyw, star_star]⟩
  rw [heq]
  exact h.linear_image _root_.Complex.conjCLE.toLinearMap

end ConvexityConjugation

/-! #### 3. Composition Operators on Bergman Spaces and Kernel Ratio Formula -/

section CompositionOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_det_fderiv_real_eq_norm_sq {φ : E → E} {x : E} (hd : DifferentiableAt ℂ φ x) :
    |(fderiv ℝ φ x).det| = ‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 := by
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars_eq_normSq, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

/-- A biholomorphic automorphism `φ : U → U` whose inverse has uniformly bounded complex Jacobian
determinant on `U` induces `MemLp (representative u ∘ φ) 2 (μ.restrict U)` with explicit norm
bound. -/
theorem memLp_comp_of_isBiholomorphicOn {μ : Measure E} {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {φ : E → E} (hφ : IsBiholomorphicOn φ U U) {M : ℝ} (hM0 : 0 ≤ M)
    (hdet : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U → LeftInvOn ψ φ U → RightInvOn ψ φ U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M)
    (u : bergmanSpace μ U) :
    MemLp (fun z ↦ BergmanSpace.representative u (φ z)) 2 (μ.restrict U) ∧
      eLpNorm (fun z ↦ BergmanSpace.representative u (φ z)) 2 (μ.restrict U) ≤
        ENNReal.ofReal (M * ‖u‖) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨hφd, hbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hφ
  obtain ⟨ψ, hψ, hleft, hright⟩ := hφ.exists_symm
  obtain ⟨hψd, hψbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hψ
  let f : E → ℂ := BergmanSpace.representative u
  have hf_diff : DifferentiableOn ℂ f U := BergmanSpace.differentiableOn_representative u
  have hcomp_meas : AEStronglyMeasurable (fun z ↦ f (φ z)) (μ.restrict U) :=
    (hf_diff.comp hφd hbij.mapsTo).continuousOn.aestronglyMeasurable hU.measurableSet
  have hdet_bd : ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M :=
    hdet hψ hleft hright
  have hsq_u : IntegrableOn (fun y ↦ ‖f y‖ ^ 2) U μ := by
    have hm : MemLp f 2 (μ.restrict U) :=
      (Lp.memLp (u : Lp ℂ 2 (μ.restrict U))).ae_eq (BergmanSpace.coeFn_ae_eq_representative u)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hint_sq : IntegrableOn (fun z ↦ ‖f (φ z)‖ ^ 2) U μ ∧
      ∫ z in U, ‖f (φ z)‖ ^ 2 ∂μ ≤ M ^ 2 * ∫ y in U, ‖f y‖ ^ 2 ∂μ := by
    have himg : ψ '' U = U := hψbij.image_eq
    have hψ_at : ∀ y ∈ U, HasFDerivWithinAt ψ ((fderiv ℝ ψ y : E →L[ℝ] E)) U y := fun y hy ↦
      ((hψd.differentiableAt (hU.mem_nhds hy)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    have hdom : IntegrableOn (fun y ↦ M ^ 2 * ‖f y‖ ^ 2) U μ := hsq_u.const_mul (M ^ 2)
    have hmeas_pull : AEStronglyMeasurable
        (fun y ↦ |(fderiv ℝ ψ y).det| • ‖f (φ (ψ y))‖ ^ 2) (μ.restrict U) := by
      have hdet_cont : ContinuousOn (fun y ↦ |(fderiv ℝ ψ y).det|) U := fun y hy ↦ by
        have hψc : ContDiffAt ℝ 2 ψ y :=
          ((hψd.contDiffOn_of_finiteDimensional hU).contDiffAt
            (hU.mem_nhds hy)).restrict_scalars ℝ
        exact ((continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt.comp
          ((hψc.fderiv_right (m := 1) (by norm_num)).continuousAt)).continuousWithinAt
      exact (hdet_cont.smul (((hf_diff.comp hφd hbij.mapsTo).comp hψd
        hψbij.mapsTo).continuousOn.norm.pow 2)).aestronglyMeasurable hU.measurableSet
    have hpull_int : IntegrableOn (fun y ↦ |(fderiv ℝ ψ y).det| • ‖f (φ (ψ y))‖ ^ 2) U μ := by
      refine hdom.mono' hmeas_pull ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      have hdψ := hψd.differentiableAt (hU.mem_nhds hy)
      rw [smul_eq_mul, abs_det_fderiv_real_eq_norm_sq hdψ, hright hy,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hdet_bd y hy) 2) (sq_nonneg _)
    have hcomp_int : IntegrableOn (fun z ↦ ‖f (φ z)‖ ^ 2) U μ := by
      rw [← himg]
      exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hU.measurableSet
        hψ_at hψbij.injOn (fun z ↦ ‖f (φ z)‖ ^ 2)).mpr hpull_int
    have heq_int : ∫ z in U, ‖f (φ z)‖ ^ 2 ∂μ =
        ∫ y in U, |(fderiv ℝ ψ y).det| • ‖f (φ (ψ y))‖ ^ 2 ∂μ := by
      conv_lhs => rw [← himg]
      exact integral_image_eq_integral_abs_det_fderiv_smul μ hU.measurableSet
        hψ_at hψbij.injOn (fun z ↦ ‖f (φ z)‖ ^ 2)
    have hle_int : ∫ y in U, |(fderiv ℝ ψ y).det| • ‖f (φ (ψ y))‖ ^ 2 ∂μ ≤
        ∫ y in U, M ^ 2 * ‖f y‖ ^ 2 ∂μ := by
      refine setIntegral_mono_on hpull_int hdom hU.measurableSet fun y hy ↦ ?_
      have hdψ := hψd.differentiableAt (hU.mem_nhds hy)
      rw [smul_eq_mul, abs_det_fderiv_real_eq_norm_sq hdψ, hright hy]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hdet_bd y hy) 2) (sq_nonneg _)
    rw [integral_const_mul] at hle_int
    exact ⟨hcomp_int, heq_int.trans_le hle_int⟩
  have hmem : MemLp (fun z ↦ f (φ z)) 2 (μ.restrict U) :=
    (memLp_two_iff_integrable_sq_norm hcomp_meas).mpr hint_sq.1
  have hu_sq : ∫ y in U, ‖f y‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
    have hre : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
    have hin : ⟪u, u⟫_ℂ = ((∫ y in U, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [inner_bergmanSpace_eq_setIntegral (BergmanSpace.coeFn_ae_eq_representative u)
        (BergmanSpace.coeFn_ae_eq_representative u)]
      calc ∫ y in U, conj (f y) * f y ∂μ
          = ∫ y in U, _root_.Complex.ofRealCLM (‖f y‖ ^ 2) ∂μ := by
              refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
              rw [mul_comm, _root_.Complex.mul_conj', ← ofReal_pow]; rfl
        _ = _root_.Complex.ofRealCLM (∫ y in U, ‖f y‖ ^ 2 ∂μ) :=
              _root_.Complex.ofRealCLM.integral_comp_comm hsq_u
    exact (ofReal_inj.mp (hre.trans hin)).symm
  have hp_sq : ∫ z in U, ‖f (φ z)‖ ^ 2 ∂μ =
      (eLpNorm (fun z ↦ f (φ z)) 2 (μ.restrict U)).toReal ^ 2 := by
    let v : bergmanSpace μ U :=
      BergmanSpace.of (fun z ↦ f (φ z)) (hf_diff.comp hφd hbij.mapsTo) hmem
    have hre : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow]
    have hin : ⟪v, v⟫_ℂ = ((∫ z in U, ‖f (φ z)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [inner_bergmanSpace_eq_setIntegral (BergmanSpace.coeFn_of _ _ hmem)
        (BergmanSpace.coeFn_of _ _ hmem)]
      calc ∫ z in U, conj (f (φ z)) * f (φ z) ∂μ
          = ∫ z in U, _root_.Complex.ofRealCLM (‖f (φ z)‖ ^ 2) ∂μ := by
              refine setIntegral_congr_fun hU.measurableSet fun z _ ↦ ?_
              rw [mul_comm, _root_.Complex.mul_conj', ← ofReal_pow]; rfl
        _ = _root_.Complex.ofRealCLM (∫ z in U, ‖f (φ z)‖ ^ 2 ∂μ) :=
              _root_.Complex.ofRealCLM.integral_comp_comm hint_sq.1
    have hv_norm : ‖v‖ = (eLpNorm (fun z ↦ f (φ z)) 2 (μ.restrict U)).toReal :=
      BergmanSpace.norm_of _ _ hmem
    rw [hv_norm] at hre
    exact (ofReal_inj.mp (hre.trans hin)).symm
  have hle_sq : (eLpNorm (fun z ↦ f (φ z)) 2 (μ.restrict U)).toReal ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    calc (eLpNorm (fun z ↦ f (φ z)) 2 (μ.restrict U)).toReal ^ 2
        = ∫ z in U, ‖f (φ z)‖ ^ 2 ∂μ := hp_sq.symm
      _ ≤ M ^ 2 * ∫ y in U, ‖f y‖ ^ 2 ∂μ := hint_sq.2
      _ = (M * ‖u‖) ^ 2 := by rw [hu_sq, mul_pow]
  have hle_real : (eLpNorm (fun z ↦ f (φ z)) 2 (μ.restrict U)).toReal ≤ M * ‖u‖ :=
    le_of_sq_le_sq hle_sq (mul_nonneg hM0 (norm_nonneg u))
  refine ⟨hmem, ?_⟩
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Bounded composition operator `C_φ u = u ∘ φ` on `bergmanSpace μ U` induced by a biholomorphic
automorphism `φ : U → U` with inverse complex Jacobian determinant bounded by `M`. -/
def bergmanAutCompOp (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    {φ : E → E} (hφ : IsBiholomorphicOn φ U U) (M : ℝ) (hM0 : 0 ≤ M)
    (hdet : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U → LeftInvOn ψ φ U → RightInvOn ψ φ U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M) :
    bergmanSpace μ U →L[ℂ] bergmanSpace μ U :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ BergmanSpace.of
        (fun z ↦ BergmanSpace.representative u (φ z))
        ((BergmanSpace.differentiableOn_representative u).comp
          (isBiholomorphicOn_iff.mp hφ).1 (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo)
        (memLp_comp_of_isBiholomorphicOn hU hφ hM0 hdet u).1
      map_add' := fun u v ↦ by
        refine BergmanSpace.ext hU fun z hz ↦ ?_
        have hφz : φ z ∈ U := (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo hz
        rw [BergmanSpace.representative_of hU _ _ _ hz,
          BergmanSpace.representative_add hU _ _ hz,
          BergmanSpace.representative_of hU _ _ _ hz,
          BergmanSpace.representative_of hU _ _ _ hz,
          BergmanSpace.representative_add hU u v hφz]
      map_smul' := fun c u ↦ by
        refine BergmanSpace.ext hU fun z hz ↦ ?_
        have hφz : φ z ∈ U := (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo hz
        simp only [RingHom.id_apply]
        rw [BergmanSpace.representative_of hU _ _ _ hz,
          BergmanSpace.representative_smul hU c _ hz,
          BergmanSpace.representative_of hU _ _ _ hz,
          BergmanSpace.representative_smul hU c u hφz] }
    M
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hbd := memLp_comp_of_isBiholomorphicOn hU hφ hM0 hdet u
      rw [BergmanSpace.norm_of _ _ hbd.1]
      exact (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 (norm_nonneg u)) hbd.2))

/-- Definitional evaluation of `PaperLib.Complex.bergmanAutCompOp` on holomorphic
representatives. -/
@[simp, grind =]
theorem bergmanAutCompOp_representative (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {φ : E → E} (hφ : IsBiholomorphicOn φ U U) (M : ℝ) (hM0 : 0 ≤ M)
    (hdet : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U → LeftInvOn ψ φ U → RightInvOn ψ φ U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M)
    (u : bergmanSpace μ U) {z : E} (hz : z ∈ U) :
    BergmanSpace.representative (bergmanAutCompOp μ hU hφ M hM0 hdet u) z =
      BergmanSpace.representative u (φ z) :=
  BergmanSpace.representative_of hU _ _ _ hz

/-- Operator-norm bound `‖bergmanAutCompOp ...‖ ≤ M`. -/
theorem norm_bergmanAutCompOp_le (μ : Measure E) {U : Set E} (hU : IsOpen U)
    [μ.IsAddHaarMeasure] {φ : E → E} (hφ : IsBiholomorphicOn φ U U) (M : ℝ) (hM0 : 0 ≤ M)
    (hdet : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U → LeftInvOn ψ φ U → RightInvOn ψ φ U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M) :
    ‖bergmanAutCompOp μ hU hφ M hM0 hdet‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM0 _

/-- `bergmanAutCompOp` for the identity map is the identity operator. -/
@[simp]
theorem bergmanAutCompOp_id (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    (M : ℝ) (hM0 : 0 ≤ M)
    (hdet : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U → LeftInvOn ψ id U → RightInvOn ψ id U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M) :
    bergmanAutCompOp μ hU (isBiholomorphicOn_id U) M hM0 hdet =
      ContinuousLinearMap.id ℂ (bergmanSpace μ U) := by
  refine ContinuousLinearMap.ext fun u ↦ BergmanSpace.ext hU fun z hz ↦ ?_
  rw [bergmanAutCompOp_representative μ hU _ M hM0 hdet u hz, ContinuousLinearMap.id_apply, id_eq]

/-- Composition law `C_{φ₂ ∘ φ₁} = C_{φ₁} ∘ C_{φ₂}` for `PaperLib.Complex.bergmanAutCompOp`. -/
theorem bergmanAutCompOp_comp (μ : Measure E) {U : Set E} (hU : IsOpen U) [μ.IsAddHaarMeasure]
    {φ₁ φ₂ : E → E} (hφ₁ : IsBiholomorphicOn φ₁ U U) (hφ₂ : IsBiholomorphicOn φ₂ U U)
    (M₁ M₂ M₁₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₂ : 0 ≤ M₁₂)
    (hdet₁ : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U → LeftInvOn ψ φ₁ U → RightInvOn ψ φ₁ U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M₁)
    (hdet₂ : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U → LeftInvOn ψ φ₂ U → RightInvOn ψ φ₂ U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M₂)
    (hdet₁₂ : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U →
      LeftInvOn ψ (φ₂ ∘ φ₁) U → RightInvOn ψ (φ₂ ∘ φ₁) U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M₁₂) :
    bergmanAutCompOp μ hU (hφ₂.comp hφ₁) M₁₂ hM₁₂ hdet₁₂ =
      (bergmanAutCompOp μ hU hφ₁ M₁ hM₁ hdet₁).comp
        (bergmanAutCompOp μ hU hφ₂ M₂ hM₂ hdet₂) := by
  refine ContinuousLinearMap.ext fun u ↦ BergmanSpace.ext hU fun z hz ↦ ?_
  have hφ₁z : φ₁ z ∈ U := (isBiholomorphicOn_iff.mp hφ₁).2.1.mapsTo hz
  rw [bergmanAutCompOp_representative μ hU _ M₁₂ hM₁₂ hdet₁₂ u hz,
    ContinuousLinearMap.comp_apply,
    bergmanAutCompOp_representative μ hU _ M₁ hM₁ hdet₁ _ hz,
    bergmanAutCompOp_representative μ hU _ M₂ hM₂ hdet₂ u hφ₁z,
    Function.comp_apply]

/-- **Berezin transform of a general composition operator**: if
`T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U` acts on holomorphic representatives by
precomposition with `φ : U → U`, then for every `z ∈ U`,
`bergmanBerezinTransform μ hU T z = bergmanKernel μ U (φ z) z / bergmanKernel μ U z z`. -/
theorem bergmanBerezinTransform_compOp {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure]
    (φ : E → E) (hφ_maps : MapsTo φ U U)
    (T : bergmanSpace μ U →L[ℂ] bergmanSpace μ U)
    (hT : ∀ (u : bergmanSpace μ U), ∀ z ∈ U,
      BergmanSpace.representative (T u) z = BergmanSpace.representative u (φ z))
    {z : E} (hz : z ∈ U) :
    bergmanBerezinTransform μ hU T z =
      bergmanKernel μ U (φ z) z / bergmanKernel μ U z z := by
  let Kz : bergmanSpace μ U := bergmanRepresenter μ hU z
  have hKzz_pos : 0 < (bergmanKernel μ U z z).re := re_bergmanKernel_self_pos hU hbdd hz
  have hKzz_real : bergmanKernel μ U z z = ((bergmanKernel μ U z z).re : ℂ) :=
    _root_.Complex.ext rfl (im_bergmanKernel_self μ U z)
  have hKzz_ne : bergmanKernel μ U z z ≠ 0 := by
    rw [hKzz_real]; exact ofReal_ne_zero.mpr hKzz_pos.ne'
  have hnorm_sq : (‖Kz‖ : ℂ) ^ 2 = bergmanKernel μ U z z := by
    rw [hKzz_real, ← ofReal_pow, norm_sq_bergmanRepresenter hU hz]
  have hnorm_ne : (‖Kz‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (bergmanRepresenter_ne_zero hU hbdd hz))
  rw [bergmanBerezinTransform_apply_of_mem hU T hz, bergmanNormKernel_def,
    map_smul, inner_smul_left, inner_smul_right,
    inner_bergmanRepresenter, bergmanEvalCLM_apply_of_mem μ hU hz,
    hT Kz z hz, representative_bergmanRepresenter hU hz (hφ_maps hz),
    map_inv₀, _root_.Complex.conj_ofReal]
  have hinv : (‖Kz‖ : ℂ)⁻¹ * (‖Kz‖ : ℂ)⁻¹ = (bergmanKernel μ U z z)⁻¹ := by
    rw [← mul_inv, ← sq, hnorm_sq]
  rw [← mul_assoc, hinv, div_eq_mul_inv, mul_comm]

/-- Specialization of `PaperLib.Complex.bergmanBerezinTransform_compOp` to
`PaperLib.Complex.bergmanAutCompOp`. -/
theorem bergmanBerezinTransform_bergmanAutCompOp {μ : Measure E} {U : Set E} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) [μ.IsAddHaarMeasure]
    {φ : E → E} (hφ : IsBiholomorphicOn φ U U) (M : ℝ) (hM0 : 0 ≤ M)
    (hdet : ∀ {ψ : E → E}, IsBiholomorphicOn ψ U U → LeftInvOn ψ φ U → RightInvOn ψ φ U →
      ∀ y ∈ U, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ M)
    {z : E} (hz : z ∈ U) :
    bergmanBerezinTransform μ hU (bergmanAutCompOp μ hU hφ M hM0 hdet) z =
      bergmanKernel μ U (φ z) z / bergmanKernel μ U z z :=
  bergmanBerezinTransform_compOp hU hbdd φ (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo
    (bergmanAutCompOp μ hU hφ M hM0 hdet)
    (fun u _ hw ↦ bergmanAutCompOp_representative μ hU hφ M hM0 hdet u hw) hz

end CompositionOperators

/-! #### 4. Non-Vacuity and Separation Witnesses on the Unit Disk -/

section Witnesses

/-- Non-vacuity and separation witness on `Metric.ball (0 : ℂ) 1`: `C_id` and `C_{-id}` are
bounded automorphism composition operators on `bergmanSpace volume (ball (0 : ℂ) 1)` with
distinct Berezin ranges. -/
theorem exists_bergmanBerezinRange_ne :
    Nontrivial (bergmanSpace (volume : Measure ℂ) (ball (0 : ℂ) 1)) ∧
      ∃ (T₁ T₂ : bergmanSpace (volume : Measure ℂ) (ball (0 : ℂ) 1) →L[ℂ]
          bergmanSpace (volume : Measure ℂ) (ball (0 : ℂ) 1)),
        bergmanBerezinRange volume isOpen_ball T₁ ≠
          bergmanBerezinRange volume isOpen_ball T₂ := by
  have hnt : Nontrivial (bergmanSpace (volume : Measure ℂ) (ball (0 : ℂ) 1)) := by
    obtain ⟨u, hu0, hu_mem⟩ := exists_mem_bergmanSpace_witness (volume : Measure ℂ)
    exact ⟨⟨⟨u, hu_mem⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩
  let negMap : ℂ → ℂ := fun z ↦ -z
  have hneg_maps : MapsTo negMap (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa [negMap, mem_ball_zero_iff] using hz
  have hneg_bihol : IsBiholomorphicOn negMap (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    IsBiholomorphicOn.of_inv differentiable_neg.differentiableOn
      differentiable_neg.differentiableOn hneg_maps hneg_maps
      (fun z _ ↦ by simp [negMap]) (fun z _ ↦ by simp [negMap])
  have hdet_id : ∀ {ψ : ℂ → ℂ}, IsBiholomorphicOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
      LeftInvOn ψ id (ball (0 : ℂ) 1) → RightInvOn ψ id (ball (0 : ℂ) 1) →
      ∀ y ∈ ball (0 : ℂ) 1, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ 1 := by
    intro ψ _ hl _ y hy
    have hev : ψ =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w hw ↦ hl hw
    have hfd : fderiv ℂ ψ y = ContinuousLinearMap.id ℂ ℂ := by
      rw [hev.fderiv_eq]; simp
    simp [hfd]
  have hdet_neg : ∀ {ψ : ℂ → ℂ}, IsBiholomorphicOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
      LeftInvOn ψ negMap (ball (0 : ℂ) 1) → RightInvOn ψ negMap (ball (0 : ℂ) 1) →
      ∀ y ∈ ball (0 : ℂ) 1, ‖LinearMap.det (fderiv ℂ ψ y).toLinearMap‖ ≤ 1 := by
    intro ψ _ hl _ y hy
    have hev : ψ =ᶠ[𝓝 y] negMap :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w hw ↦ by
        have hnw : negMap w ∈ ball (0 : ℂ) 1 := by simpa [negMap] using hw
        simpa [negMap] using hl hnw
    have hfd : fderiv ℂ ψ y = -ContinuousLinearMap.id ℂ ℂ := by
      rw [hev.fderiv_eq]
      exact (-ContinuousLinearMap.id ℂ ℂ).fderiv
    simp [hfd]
  let T₁ := bergmanAutCompOp (volume : Measure ℂ) isOpen_ball (isBiholomorphicOn_id _) 1
    zero_le_one hdet_id
  let T₂ := bergmanAutCompOp (volume : Measure ℂ) isOpen_ball hneg_bihol 1 zero_le_one hdet_neg
  refine ⟨hnt, T₁, T₂, fun heq ↦ ?_⟩
  have hT₁_eq : T₁ = ContinuousLinearMap.id ℂ _ :=
    bergmanAutCompOp_id volume isOpen_ball 1 zero_le_one hdet_id
  have hR₁ : bergmanBerezinRange volume isOpen_ball T₁ = {1} := by
    rw [hT₁_eq]
    exact bergmanBerezinRange_id isOpen_ball isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩
  have hmem_z : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one, _root_.Complex.norm_ofNat]; norm_num
  have hval : bergmanBerezinTransform volume isOpen_ball T₂ (1 / 2 : ℂ) ≠ 1 := by
    intro h1
    let k : bergmanSpace (volume : Measure ℂ) (ball (0 : ℂ) 1) :=
      bergmanNormKernel (volume : Measure ℂ) isOpen_ball (1 / 2 : ℂ)
    have hk_norm : ‖k‖ = 1 := norm_bergmanNormKernel isOpen_ball isBounded_ball hmem_z
    have hT₂_le : ‖T₂‖ ≤ 1 :=
      norm_bergmanAutCompOp_le volume isOpen_ball hneg_bihol 1 zero_le_one hdet_neg
    have hT₂k_le : ‖T₂ k‖ ≤ 1 := (T₂.le_opNorm k).trans (by rw [hk_norm, mul_one]; exact hT₂_le)
    have hinner_k : ⟪k, T₂ k⟫_ℂ = 1 := by
      simpa [k] using (bergmanBerezinTransform_apply_of_mem isOpen_ball T₂ hmem_z).symm.trans h1
    have hsub_sq : ‖T₂ k - k‖ ^ 2 = ‖T₂ k‖ ^ 2 - 2 * (⟪T₂ k, k⟫_ℂ).re + ‖k‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) (T₂ k) k
    have hre_k : (⟪T₂ k, k⟫_ℂ).re = 1 := by
      rw [← inner_conj_symm, hinner_k, map_one, one_re]
    have hT₂k_sq : ‖T₂ k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (T₂ k)]
    have hT₂k_eq : T₂ k = k := by
      rw [hk_norm, one_pow] at hsub_sq
      have hle0 : ‖T₂ k - k‖ ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm hle0 (sq_nonneg _))))
    have hz_mem : MemLp (fun z : ℂ ↦ z) 2 (volume.restrict (ball (0 : ℂ) 1)) := by
      have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball (0 : ℂ) 1)) :=
        ⟨by simp [measure_ball_lt_top]⟩
      refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      exact (mem_ball_zero_iff.mp hz).le
    let u : bergmanSpace (volume : Measure ℂ) (ball (0 : ℂ) 1) :=
      BergmanSpace.of (fun z : ℂ ↦ z) differentiableOn_id hz_mem
    have hT₂u : T₂ u = -u := by
      refine BergmanSpace.ext isOpen_ball fun z hz ↦ ?_
      have hnz : -z ∈ ball (0 : ℂ) 1 := by simpa using hz
      rw [bergmanAutCompOp_representative volume isOpen_ball hneg_bihol 1 zero_le_one hdet_neg u hz,
        BergmanSpace.representative_neg isOpen_ball u hz]
      dsimp only [u, negMap]
      rw [BergmanSpace.representative_of isOpen_ball (fun z : ℂ ↦ z) differentiableOn_id hz_mem hnz,
        BergmanSpace.representative_of isOpen_ball (fun z : ℂ ↦ z) differentiableOn_id hz_mem hz]
    have hisom : ⟪T₂ k, T₂ u⟫_ℂ = ⟪k, u⟫_ℂ := by
      rw [inner_bergmanSpace_eq_setIntegral (BergmanSpace.coeFn_ae_eq_representative (T₂ k))
          (BergmanSpace.coeFn_ae_eq_representative (T₂ u)),
        inner_bergmanSpace_eq_setIntegral (BergmanSpace.coeFn_ae_eq_representative k)
          (BergmanSpace.coeFn_ae_eq_representative u)]
      have hpre : (Neg.neg : ℂ → ℂ) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
        ext z; simp
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℂ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℂ).measurableEmbedding
        (fun z ↦ conj (BergmanSpace.representative k z) * BergmanSpace.representative u z)
        (ball (0 : ℂ) 1)
      rw [hpre] at hmp
      rw [← hmp]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
      rw [bergmanAutCompOp_representative volume isOpen_ball hneg_bihol 1 zero_le_one hdet_neg k hz,
        bergmanAutCompOp_representative volume isOpen_ball hneg_bihol 1 zero_le_one hdet_neg u hz]
    have hzero : ⟪k, u⟫_ℂ = 0 := by
      have h1' : ⟪k, u⟫_ℂ = -⟪k, u⟫_ℂ := by
        calc ⟪k, u⟫_ℂ = ⟪T₂ k, T₂ u⟫_ℂ := hisom.symm
          _ = ⟪k, -u⟫_ℂ := by rw [hT₂k_eq, hT₂u]
          _ = -⟪k, u⟫_ℂ := inner_neg_right k u
      have h2 : (2 : ℂ) * ⟪k, u⟫_ℂ = 0 := by linear_combination h1'
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hval_u : ⟪k, u⟫_ℂ =
        ((‖bergmanRepresenter (volume : Measure ℂ) (U := ball (0 : ℂ) 1)
          isOpen_ball (1 / 2 : ℂ)‖ : ℝ)⁻¹ : ℂ) * (1 / 2 : ℂ) := by
      dsimp only [k, u]
      rw [bergmanNormKernel_def, inner_smul_left, map_inv₀, _root_.Complex.conj_ofReal,
        inner_bergmanRepresenter, bergmanEvalCLM_apply_of_mem volume isOpen_ball hmem_z,
        BergmanSpace.representative_of isOpen_ball (fun z : ℂ ↦ z) differentiableOn_id hz_mem
          hmem_z]
    have hnorm_ne : ((‖bergmanRepresenter (volume : Measure ℂ) (U := ball (0 : ℂ) 1)
        isOpen_ball (1 / 2 : ℂ)‖ : ℝ)⁻¹ : ℂ) ≠ 0 := by
      simpa [ofReal_inv] using ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr
        (bergmanRepresenter_ne_zero (μ := volume) isOpen_ball isBounded_ball hmem_z)))
    rw [hval_u, mul_eq_zero] at hzero
    exact absurd (hzero.resolve_left hnorm_ne) (by norm_num)
  have hmem_range : bergmanBerezinTransform volume isOpen_ball T₂ (1 / 2 : ℂ) ∈
      bergmanBerezinRange volume isOpen_ball T₁ := by
    rw [heq]
    exact (mem_bergmanBerezinRange_iff isOpen_ball).mpr ⟨1 / 2, hmem_z, rfl⟩
  rw [hR₁, Set.mem_singleton_iff] at hmem_range
  exact hval hmem_range

end Witnesses

end PaperLib.Complex

end
