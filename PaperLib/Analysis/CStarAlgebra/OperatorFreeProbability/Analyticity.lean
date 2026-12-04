module

public import PaperLib.Analysis.CStarAlgebra.OperatorFreeProbability.HalfPlane
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.BanachHolomorphic.Analyticity
import PaperLib.Analysis.BanachHolomorphic.EarleHamilton
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Operator-Valued Holomorphic Maps, Analyticity, and Subordination Fixed Points

This module develops Banach-space holomorphicity and Earle--Hamilton fixed-point theory on the
operator-valued upper and lower half-planes `PaperLib.CStarAlgebra.upperHalfPlane B`,
`PaperLib.CStarAlgebra.lowerHalfPlane B`, and `PaperLib.CStarAlgebra.upperHalfPlaneBall B ε R` of
a unital C⋆-algebra `B`.

## Main definitions

* `PaperLib.CStarAlgebra.operatorCauchyTransform`: operator-valued Cauchy transform
  `G_a(b) = E ((ι b - a)⁻¹ʳ)` for a C⋆-conditional expectation `E : A → B`.
* `PaperLib.CStarAlgebra.operatorReciprocalCauchy`: reciprocal Cauchy transform
  `F_a(b) = (G_a(b))⁻¹ʳ`.
* `PaperLib.CStarAlgebra.operatorSelfEnergy`: operator-valued Voiculescu self-energy
  `h_a(b) = F_a(b) - b`.

## Main results

* `PaperLib.CStarAlgebra.hasFDerivAt_ringInverse_of_mem_upperHalfPlane`,
  `PaperLib.CStarAlgebra.hasFDerivAt_ringInverse_of_mem_lowerHalfPlane`,
  `PaperLib.CStarAlgebra.differentiableOn_ringInverse_upperHalfPlane`,
  `PaperLib.CStarAlgebra.analyticOnNhd_ringInverse_upperHalfPlane`,
  `PaperLib.CStarAlgebra.norm_ringInverse_sub_le_of_mem_upperHalfPlaneAt`: Fréchet
  differentiability, analyticity, and Lipschitz bounds of `Ring.inverse` on half-planes.
* `PaperLib.CStarAlgebra.operatorCauchyTransform_mem_lowerHalfPlane`,
  `PaperLib.CStarAlgebra.norm_operatorCauchyTransform_le_inv`,
  `PaperLib.CStarAlgebra.norm_operatorCauchyTransform_sub_le`,
  `PaperLib.CStarAlgebra.differentiableOn_operatorCauchyTransform`,
  `PaperLib.CStarAlgebra.analyticOnNhd_operatorCauchyTransform`: half-plane mapping, norm/Lipschitz
  estimates, and analyticity of `operatorCauchyTransform`.
* `PaperLib.CStarAlgebra.operatorReciprocalCauchy_mem_upperHalfPlane`,
  `PaperLib.CStarAlgebra.differentiableOn_operatorReciprocalCauchy`,
  `PaperLib.CStarAlgebra.analyticOnNhd_operatorReciprocalCauchy`,
  `PaperLib.CStarAlgebra.differentiableOn_operatorSelfEnergy`,
  `PaperLib.CStarAlgebra.analyticOnNhd_operatorSelfEnergy`: mapping and analyticity of the
  reciprocal Cauchy transform and self-energy.
* `PaperLib.CStarAlgebra.existsUnique_additiveSubordination_ball`,
  `PaperLib.CStarAlgebra.tendsto_additiveSubordination_ball`,
  `PaperLib.CStarAlgebra.existsUnique_additiveSubordination_fixedPoint`: Earle--Hamilton
  strict-inclusion theorem and unique global fixed point for `ω ↦ b + Φ(ω)`.

## References

* [A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*][nica_speicher_2006]
* [J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*][mingo_speicher_2017]
* [S. T. Belinschi, T. Mai, and R. Speicher, *Analytic subordination theory of operator-valued
  free additive convolution and the solution of a general random matrix problem*,
  J. Reine Angew. Math. 2015][belinschi_mai_speicher_2015]
* [J. D. Williams, *Analytic function theory for operator-valued free probability*,
  J. Reine Angew. Math. 2015][williams_2015]
* [S. T. Belinschi and H. Bercovici, *A new approach to subordination results in free probability*,
  J. Anal. Math. 2007][belinschi_bercovici_2007]
-/

noncomputable section

open Complex ComplexStarModule Filter Metric Set Topology
open scoped CStarAlgebra ComplexOrder ComplexStarModule Ring

namespace PaperLib

public section

namespace CStarAlgebra

section InversionHolomorphicity

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Fréchet derivative of `Ring.inverse` at any `b ∈ upperHalfPlane B`:
`t ↦ -(b⁻¹ʳ * t * b⁻¹ʳ)`. -/
theorem hasFDerivAt_ringInverse_of_mem_upperHalfPlane {b : B}
    (hb : b ∈ upperHalfPlane B) :
    HasFDerivAt (@Ring.inverse B _)
      (-ContinuousLinearMap.mulLeftRight ℂ B b⁻¹ʳ b⁻¹ʳ) b := by
  obtain ⟨u, hu⟩ := isUnit_of_mem_upperHalfPlane hb
  have h := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  have hu_inv : (↑u⁻¹ : B) = b⁻¹ʳ := by rw [← hu, Ring.inverse_unit]
  rw [hu, hu_inv] at h
  exact h

/-- Fréchet derivative of `Ring.inverse` at any `b ∈ lowerHalfPlane B`:
`t ↦ -(b⁻¹ʳ * t * b⁻¹ʳ)`. -/
theorem hasFDerivAt_ringInverse_of_mem_lowerHalfPlane {b : B}
    (hb : b ∈ lowerHalfPlane B) :
    HasFDerivAt (@Ring.inverse B _)
      (-ContinuousLinearMap.mulLeftRight ℂ B b⁻¹ʳ b⁻¹ʳ) b := by
  obtain ⟨u, hu⟩ := isUnit_of_mem_lowerHalfPlane hb
  have h := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  have hu_inv : (↑u⁻¹ : B) = b⁻¹ʳ := by rw [← hu, Ring.inverse_unit]
  rw [hu, hu_inv] at h
  exact h

/-- `Ring.inverse` is complex differentiable on `upperHalfPlane B`. -/
theorem differentiableOn_ringInverse_upperHalfPlane :
    DifferentiableOn ℂ (@Ring.inverse B _) (upperHalfPlane B) :=
  fun _ hb ↦
    (hasFDerivAt_ringInverse_of_mem_upperHalfPlane hb).differentiableAt.differentiableWithinAt

/-- `Ring.inverse` is complex differentiable on `lowerHalfPlane B`. -/
theorem differentiableOn_ringInverse_lowerHalfPlane :
    DifferentiableOn ℂ (@Ring.inverse B _) (lowerHalfPlane B) :=
  fun _ hb ↦
    (hasFDerivAt_ringInverse_of_mem_lowerHalfPlane hb).differentiableAt.differentiableWithinAt

/-- `Ring.inverse` is complex analytic on `upperHalfPlane B`. -/
theorem analyticOnNhd_ringInverse_upperHalfPlane :
    AnalyticOnNhd ℂ (@Ring.inverse B _) (upperHalfPlane B) :=
  differentiableOn_ringInverse_upperHalfPlane.analyticOnNhd_of_completeSpace isOpen_upperHalfPlane

/-- `Ring.inverse` is complex analytic on `lowerHalfPlane B`. -/
theorem analyticOnNhd_ringInverse_lowerHalfPlane :
    AnalyticOnNhd ℂ (@Ring.inverse B _) (lowerHalfPlane B) :=
  differentiableOn_ringInverse_lowerHalfPlane.analyticOnNhd_of_completeSpace isOpen_lowerHalfPlane

/-- Quantitative Lipschitz estimate for `Ring.inverse` on `upperHalfPlaneAt B γ` (`0 < γ`):
`‖b₁⁻¹ʳ - b₂⁻¹ʳ‖ ≤ γ⁻¹ ^ 2 * ‖b₁ - b₂‖`. -/
theorem norm_ringInverse_sub_le_of_mem_upperHalfPlaneAt {γ : ℝ} (hγ : 0 < γ)
    {b₁ b₂ : B} (hb₁ : b₁ ∈ upperHalfPlaneAt B γ) (hb₂ : b₂ ∈ upperHalfPlaneAt B γ) :
    ‖b₁⁻¹ʳ - b₂⁻¹ʳ‖ ≤ γ⁻¹ ^ 2 * ‖b₁ - b₂‖ := by
  have hu₁ : IsUnit b₁ := isUnit_of_mem_upperHalfPlane ⟨γ, hγ, hb₁⟩
  have hu₂ : IsUnit b₂ := isUnit_of_mem_upperHalfPlane ⟨γ, hγ, hb₂⟩
  have hres : b₁⁻¹ʳ - b₂⁻¹ʳ = b₁⁻¹ʳ * (b₂ - b₁) * b₂⁻¹ʳ := by
    calc b₁⁻¹ʳ - b₂⁻¹ʳ
        = b₁⁻¹ʳ * (b₂ * b₂⁻¹ʳ) - (b₁⁻¹ʳ * b₁) * b₂⁻¹ʳ := by
          rw [Ring.mul_inverse_cancel b₂ hu₂, Ring.inverse_mul_cancel b₁ hu₁, mul_one, one_mul]
      _ = b₁⁻¹ʳ * (b₂ - b₁) * b₂⁻¹ʳ := by noncomm_ring
  have hnorm₁ : ‖b₁⁻¹ʳ‖ ≤ γ⁻¹ := norm_ringInverse_le_inv_of_mem_upperHalfPlaneAt hγ hb₁
  have hnorm₂ : ‖b₂⁻¹ʳ‖ ≤ γ⁻¹ := norm_ringInverse_le_inv_of_mem_upperHalfPlaneAt hγ hb₂
  calc ‖b₁⁻¹ʳ - b₂⁻¹ʳ‖ = ‖b₁⁻¹ʳ * (b₂ - b₁) * b₂⁻¹ʳ‖ := by rw [hres]
    _ ≤ ‖b₁⁻¹ʳ * (b₂ - b₁)‖ * ‖b₂⁻¹ʳ‖ := norm_mul_le _ _
    _ ≤ (‖b₁⁻¹ʳ‖ * ‖b₂ - b₁‖) * ‖b₂⁻¹ʳ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖b₁⁻¹ʳ‖ * ‖b₂⁻¹ʳ‖ * ‖b₁ - b₂‖ := by rw [norm_sub_rev]; ring
    _ ≤ (γ⁻¹ * γ⁻¹) * ‖b₁ - b₂‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hnorm₁ hnorm₂ (norm_nonneg _) (inv_nonneg.mpr hγ.le)) (norm_nonneg _)
    _ = γ⁻¹ ^ 2 * ‖b₁ - b₂‖ := by rw [sq]

end InversionHolomorphicity

section OperatorCauchyTransform

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The operator-valued Cauchy transform `G_a(b) = E ((ι b - a)⁻¹ʳ)` of an element `a : A`
with respect to a C⋆-conditional expectation `E : A → B` along `ι : B →⋆ₐ[ℂ] A`. -/
@[expose]
def operatorCauchyTransform {ι : B →⋆ₐ[ℂ] A} (E : TauCeti.CStarConditionalExpectation ι)
    (a : A) (b : B) : B :=
  E ((ι b - a)⁻¹ʳ)

/-- Definitional unfolding of `PaperLib.CStarAlgebra.operatorCauchyTransform`. -/
theorem operatorCauchyTransform_def {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) (a : A) (b : B) :
    operatorCauchyTransform E a b = E ((ι b - a)⁻¹ʳ) := rfl

/-- Evaluation formula for `PaperLib.CStarAlgebra.operatorCauchyTransform`. -/
@[grind =]
theorem operatorCauchyTransform_apply {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) (a : A) (b : B) :
    operatorCauchyTransform E a b = E ((ι b - a)⁻¹ʳ) := rfl

/-- The operator-valued reciprocal Cauchy transform `F_a(b) = (G_a(b))⁻¹ʳ`. -/
@[expose]
def operatorReciprocalCauchy {ι : B →⋆ₐ[ℂ] A} (E : TauCeti.CStarConditionalExpectation ι)
    (a : A) (b : B) : B :=
  (operatorCauchyTransform E a b)⁻¹ʳ

/-- Definitional unfolding of `PaperLib.CStarAlgebra.operatorReciprocalCauchy`. -/
theorem operatorReciprocalCauchy_def {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) (a : A) (b : B) :
    operatorReciprocalCauchy E a b = (operatorCauchyTransform E a b)⁻¹ʳ := rfl

/-- Evaluation formula for `PaperLib.CStarAlgebra.operatorReciprocalCauchy`. -/
@[grind =]
theorem operatorReciprocalCauchy_apply {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) (a : A) (b : B) :
    operatorReciprocalCauchy E a b = (operatorCauchyTransform E a b)⁻¹ʳ := rfl

/-- The operator-valued Voiculescu self-energy / subordination discrepancy
`h_a(b) = F_a(b) - b`. -/
@[expose]
def operatorSelfEnergy {ι : B →⋆ₐ[ℂ] A} (E : TauCeti.CStarConditionalExpectation ι)
    (a : A) (b : B) : B :=
  operatorReciprocalCauchy E a b - b

/-- Definitional unfolding of `PaperLib.CStarAlgebra.operatorSelfEnergy`. -/
theorem operatorSelfEnergy_def {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) (a : A) (b : B) :
    operatorSelfEnergy E a b = operatorReciprocalCauchy E a b - b := rfl

/-- Evaluation formula for `PaperLib.CStarAlgebra.operatorSelfEnergy`. -/
@[grind =]
theorem operatorSelfEnergy_apply {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) (a : A) (b : B) :
    operatorSelfEnergy E a b = operatorReciprocalCauchy E a b - b := rfl

private lemma shifted_mem_upperHalfPlaneAt {ι : B →⋆ₐ[ℂ] A}
    {a : A} (ha : IsSelfAdjoint a) {γ : ℝ} {b : B}
    (hb : b ∈ upperHalfPlaneAt B γ) :
    ι b - a ∈ upperHalfPlaneAt A γ := by
  rw [sub_eq_add_neg, add_selfAdjoint_mem_upperHalfPlaneAt_iff ha.neg]
  exact PaperLib.StarAlgHom.map_mem_upperHalfPlaneAt ι hb

private lemma shifted_mem_upperHalfPlane {ι : B →⋆ₐ[ℂ] A}
    {a : A} (ha : IsSelfAdjoint a) {b : B} (hb : b ∈ upperHalfPlane B) :
    ι b - a ∈ upperHalfPlane A := by
  obtain ⟨γ, hγ, hb'⟩ := hb
  exact ⟨γ, hγ, shifted_mem_upperHalfPlaneAt ha hb'⟩

/-- If `a : A` is self-adjoint and `b ∈ upperHalfPlane B`, then `ι b - a` is invertible in `A`. -/
theorem isUnit_sub_of_mem_upperHalfPlane {ι : B →⋆ₐ[ℂ] A} {a : A} (ha : IsSelfAdjoint a)
    {b : B} (hb : b ∈ upperHalfPlane B) :
    IsUnit (ι b - a) :=
  isUnit_of_mem_upperHalfPlane (shifted_mem_upperHalfPlane ha hb)

/-- For self-adjoint `a : A`, `operatorCauchyTransform E a` maps `upperHalfPlane B` into
`lowerHalfPlane B`. -/
theorem operatorCauchyTransform_mem_lowerHalfPlane {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a)
    {b : B} (hb : b ∈ upperHalfPlane B) :
    operatorCauchyTransform E a b ∈ lowerHalfPlane B := by
  rw [operatorCauchyTransform_apply]
  exact PaperLib.CStarConditionalExpectation.map_mem_lowerHalfPlane E
    (ringInverse_mem_lowerHalfPlane_of_mem_upperHalfPlane (shifted_mem_upperHalfPlane ha hb))

/-- Quantitative norm bound for `operatorCauchyTransform E a` on `upperHalfPlaneAt B γ`:
`‖operatorCauchyTransform E a b‖ ≤ γ⁻¹` when `0 < γ` and `IsSelfAdjoint a`. -/
theorem norm_operatorCauchyTransform_le_inv {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a)
    {γ : ℝ} (hγ : 0 < γ) {b : B} (hb : b ∈ upperHalfPlaneAt B γ) :
    ‖operatorCauchyTransform E a b‖ ≤ γ⁻¹ := by
  rw [operatorCauchyTransform_apply]
  refine (E.norm_map_le _).trans ?_
  exact norm_ringInverse_le_inv_of_mem_upperHalfPlaneAt hγ (shifted_mem_upperHalfPlaneAt ha hb)

/-- Quantitative Lipschitz estimate for `operatorCauchyTransform E a` on `upperHalfPlaneAt B γ`:
`‖G_a(b₁) - G_a(b₂)‖ ≤ γ⁻¹ ^ 2 * ‖b₁ - b₂‖` when `0 < γ` and `IsSelfAdjoint a`. -/
theorem norm_operatorCauchyTransform_sub_le {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a)
    {γ : ℝ} (hγ : 0 < γ) {b₁ b₂ : B}
    (hb₁ : b₁ ∈ upperHalfPlaneAt B γ) (hb₂ : b₂ ∈ upperHalfPlaneAt B γ) :
    ‖operatorCauchyTransform E a b₁ - operatorCauchyTransform E a b₂‖ ≤
      γ⁻¹ ^ 2 * ‖b₁ - b₂‖ := by
  rw [operatorCauchyTransform_apply, operatorCauchyTransform_apply, ← map_sub]
  refine (E.norm_map_le _).trans ?_
  have h1 : ι b₁ - a ∈ upperHalfPlaneAt A γ := shifted_mem_upperHalfPlaneAt ha hb₁
  have h2 : ι b₂ - a ∈ upperHalfPlaneAt A γ := shifted_mem_upperHalfPlaneAt ha hb₂
  have hsub := norm_ringInverse_sub_le_of_mem_upperHalfPlaneAt hγ h1 h2
  have hdiff : (ι b₁ - a) - (ι b₂ - a) = ι (b₁ - b₂) := by
    rw [map_sub]
    abel
  have hnorm_ι : ‖ι (b₁ - b₂)‖ ≤ ‖b₁ - b₂‖ := by
    have hiso : Isometry ι := NonUnitalStarAlgHom.isometry ι E.inclusion_injective
    exact (hiso.norm_map_of_map_zero (map_zero ι) (b₁ - b₂)).le
  rw [hdiff] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_left hnorm_ι (by positivity))

/-- `operatorCauchyTransform E a` is complex differentiable on `upperHalfPlane B` when
`IsSelfAdjoint a`. -/
theorem differentiableOn_operatorCauchyTransform {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a) :
    DifferentiableOn ℂ (operatorCauchyTransform E a) (upperHalfPlane B) := by
  intro b hb
  let ι_clm : B →L[ℂ] A := ι.toLinearMap.mkContinuous 1 fun x ↦ by
    have hiso : Isometry ι := NonUnitalStarAlgHom.isometry ι E.inclusion_injective
    change ‖ι x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact (hiso.norm_map_of_map_zero (map_zero ι) x).le
  have hshift : HasFDerivAt (fun x : B ↦ ι x - a) ι_clm b :=
    ι_clm.hasFDerivAt.sub_const a
  have hinv := (hasFDerivAt_ringInverse_of_mem_upperHalfPlane
    (shifted_mem_upperHalfPlane ha hb)).comp b hshift
  have hE_eq : (fun x : A ↦ E x) = (E.toContinuousLinearMap : A → B) :=
    funext fun x ↦ (TauCeti.CStarConditionalExpectation.toContinuousLinearMap_apply E x).symm
  have hE : HasFDerivAt (fun x : A ↦ E x) E.toContinuousLinearMap ((ι b - a)⁻¹ʳ) := by
    rw [hE_eq]
    exact E.toContinuousLinearMap.hasFDerivAt
  exact (hE.comp b hinv).differentiableAt.differentiableWithinAt

/-- `operatorCauchyTransform E a` is complex analytic on `upperHalfPlane B` when
`IsSelfAdjoint a`. -/
theorem analyticOnNhd_operatorCauchyTransform {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a) :
    AnalyticOnNhd ℂ (operatorCauchyTransform E a) (upperHalfPlane B) :=
  (differentiableOn_operatorCauchyTransform E ha).analyticOnNhd_of_completeSpace
    isOpen_upperHalfPlane

/-- For self-adjoint `a : A`, `operatorReciprocalCauchy E a` maps `upperHalfPlane B` into
`upperHalfPlane B`. -/
theorem operatorReciprocalCauchy_mem_upperHalfPlane {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a)
    {b : B} (hb : b ∈ upperHalfPlane B) :
    operatorReciprocalCauchy E a b ∈ upperHalfPlane B :=
  ringInverse_mem_upperHalfPlane_of_mem_lowerHalfPlane
    (operatorCauchyTransform_mem_lowerHalfPlane E ha hb)

/-- `operatorReciprocalCauchy E a` is complex differentiable on `upperHalfPlane B` when
`IsSelfAdjoint a`. -/
theorem differentiableOn_operatorReciprocalCauchy {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a) :
    DifferentiableOn ℂ (operatorReciprocalCauchy E a) (upperHalfPlane B) :=
  differentiableOn_ringInverse_lowerHalfPlane.comp
    (differentiableOn_operatorCauchyTransform E ha)
    fun _ hb ↦ operatorCauchyTransform_mem_lowerHalfPlane E ha hb

/-- `operatorReciprocalCauchy E a` is complex analytic on `upperHalfPlane B` when
`IsSelfAdjoint a`. -/
theorem analyticOnNhd_operatorReciprocalCauchy {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a) :
    AnalyticOnNhd ℂ (operatorReciprocalCauchy E a) (upperHalfPlane B) :=
  (differentiableOn_operatorReciprocalCauchy E ha).analyticOnNhd_of_completeSpace
    isOpen_upperHalfPlane

/-- `operatorSelfEnergy E a` is complex differentiable on `upperHalfPlane B` when
`IsSelfAdjoint a`. -/
theorem differentiableOn_operatorSelfEnergy {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a) :
    DifferentiableOn ℂ (operatorSelfEnergy E a) (upperHalfPlane B) :=
  (differentiableOn_operatorReciprocalCauchy E ha).sub differentiableOn_id

/-- `operatorSelfEnergy E a` is complex analytic on `upperHalfPlane B` when
`IsSelfAdjoint a`. -/
theorem analyticOnNhd_operatorSelfEnergy {ι : B →⋆ₐ[ℂ] A}
    (E : TauCeti.CStarConditionalExpectation ι) {a : A} (ha : IsSelfAdjoint a) :
    AnalyticOnNhd ℂ (operatorSelfEnergy E a) (upperHalfPlane B) :=
  (differentiableOn_operatorSelfEnergy E ha).analyticOnNhd_of_completeSpace
    isOpen_upperHalfPlane

end OperatorCauchyTransform

section SubordinationFixedPoint

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma isConnected_upperHalfPlaneBall {ε R : ℝ}
    (hne : (upperHalfPlaneBall B ε R).Nonempty) :
    IsConnected (upperHalfPlaneBall B ε R) := by
  have hc := convex_upperHalfPlaneBall (B := B) ε R
  exact @Convex.isConnected B _ _ _ _ _ _ hc hne

private lemma additiveSubordination_maps_ball {γ ε R M : ℝ} (hε_pos : 0 < ε) {b : B}
    (hb : b ∈ upperHalfPlaneAt B γ) {Φ : B → B}
    (hΦ_im : ∀ ω ∈ upperHalfPlane B, 0 ≤ (ℑ (Φ ω) : B))
    (hΦ_bdd : ∀ ω ∈ upperHalfPlane B, ‖Φ ω‖ ≤ M) :
    ∀ ω ∈ upperHalfPlaneBall B ε R,
      Metric.ball (b + Φ ω) (min (γ - ε) (R - (‖b‖ + M))) ⊆ upperHalfPlaneBall B ε R := by
  intro ω hω y hy
  have hω_uhp : ω ∈ upperHalfPlane B := upperHalfPlaneBall_subset_upperHalfPlane hε_pos hω
  have hfw_at : b + Φ ω ∈ upperHalfPlaneAt B γ :=
    add_mem_upperHalfPlaneAt_of_nonneg_im hb (hΦ_im ω hω_uhp)
  have hfw_norm : ‖b + Φ ω‖ ≤ ‖b‖ + M :=
    (norm_add_le b (Φ ω)).trans (add_le_add le_rfl (hΦ_bdd ω hω_uhp))
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let r : ℝ := (‖y - (b + Φ ω)‖ + min (γ - ε) (R - (‖b‖ + M))) / 2
  have hy_r : y ∈ Metric.ball (b + Φ ω) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [r]
    linarith
  have hy_at : y ∈ upperHalfPlaneAt B (γ - r) :=
    ball_subset_upperHalfPlaneAt_sub hfw_at hy_r
  have hε_lt : ε < γ - r := by
    have h1 : r < min (γ - ε) (R - (‖b‖ + M)) := by
      dsimp [r]
      linarith
    have h2 : min (γ - ε) (R - (‖b‖ + M)) ≤ γ - ε := min_le_left _ _
    linarith
  have hy_norm : ‖y‖ < R := by
    have h1 : ‖y - (b + Φ ω)‖ < R - (‖b‖ + M) := hy.trans_le (min_le_right _ _)
    calc ‖y‖ = ‖(y - (b + Φ ω)) + (b + Φ ω)‖ := by simp
      _ ≤ ‖y - (b + Φ ω)‖ + ‖b + Φ ω‖ := norm_add_le _ _
      _ < (R - (‖b‖ + M)) + (‖b‖ + M) := add_lt_add_of_lt_of_le h1 hfw_norm
      _ = R := by ring
  exact mem_upperHalfPlaneBall_of_mem_upperHalfPlaneAt hε_lt hy_at hy_norm

/-- **Earle--Hamilton strict-inclusion fixed-point theorem on `upperHalfPlaneBall B ε R`**:
let `b ∈ upperHalfPlaneAt B γ` (`0 < γ`), and let `Φ : B → B` be complex differentiable on
`upperHalfPlane B` with nonnegative imaginary part (`0 ≤ (ℑ (Φ ω) : B)`) and uniform norm bound
`‖Φ ω‖ ≤ M` for all `ω ∈ upperHalfPlane B`. For any `0 < ε < γ` and `R > ‖b‖ + M`, the map
`ω ↦ b + Φ ω` maps `upperHalfPlaneBall B ε R` strictly inside itself (with ball radius
`δ = min (γ - ε) (R - (‖b‖ + M)) > 0`) and admits a unique fixed point
`ω_star ∈ upperHalfPlaneBall B ε R`. -/
theorem existsUnique_additiveSubordination_ball
    {γ ε R M : ℝ} (hε_pos : 0 < ε) (hεγ : ε < γ) {b : B}
    (hb : b ∈ upperHalfPlaneAt B γ) {Φ : B → B}
    (hΦ_diff : DifferentiableOn ℂ Φ (upperHalfPlane B))
    (hΦ_im : ∀ ω ∈ upperHalfPlane B, 0 ≤ (ℑ (Φ ω) : B))
    (hΦ_bdd : ∀ ω ∈ upperHalfPlane B, ‖Φ ω‖ ≤ M)
    (hR : ‖b‖ + M < R) :
    ∃! ω_star ∈ upperHalfPlaneBall B ε R, b + Φ ω_star = ω_star := by
  have hD_open : IsOpen (upperHalfPlaneBall B ε R) := isOpen_upperHalfPlaneBall ε R
  have hD_bdd : Bornology.IsBounded (upperHalfPlaneBall B ε R) := isBounded_upperHalfPlaneBall ε R
  have hγ_pos : 0 < γ := hε_pos.trans hεγ
  have hM_nn : 0 ≤ M := (norm_nonneg (Φ b)).trans (hΦ_bdd b ⟨γ, hγ_pos, hb⟩)
  have hb_norm : ‖b‖ < R := by linarith
  have hb_in : b ∈ upperHalfPlaneBall B ε R :=
    mem_upperHalfPlaneBall_of_mem_upperHalfPlaneAt hεγ hb hb_norm
  have hD_conn : IsConnected (upperHalfPlaneBall B ε R) :=
    isConnected_upperHalfPlaneBall ⟨b, hb_in⟩
  have hf_diff : DifferentiableOn ℂ (fun ω ↦ b + Φ ω) (upperHalfPlaneBall B ε R) :=
    (differentiableOn_const b).add
      (hΦ_diff.mono (upperHalfPlaneBall_subset_upperHalfPlane hε_pos))
  have hδ_pos : 0 < min (γ - ε) (R - (‖b‖ + M)) := lt_min (sub_pos.mpr hεγ) (sub_pos.mpr hR)
  have hball := additiveSubordination_maps_ball (R := R) hε_pos hb hΦ_im hΦ_bdd
  exact @_root_.Complex.existsUnique_fixedPoint_earleHamilton B _ _ _
    (upperHalfPlaneBall B ε R) hD_open hD_bdd hD_conn (min (γ - ε) (R - (‖b‖ + M))) hδ_pos
    (fun ω ↦ b + Φ ω) hf_diff hball

/-- Under the hypotheses of `existsUnique_additiveSubordination_ball`, the iterates
`(fun ω ↦ b + Φ ω)^[n] ω₀` converge to the unique fixed point `ω_star` from every
`ω₀ ∈ upperHalfPlaneBall B ε R`. -/
theorem tendsto_additiveSubordination_ball
    {γ ε R M : ℝ} (hε_pos : 0 < ε) (hεγ : ε < γ) {b : B}
    (hb : b ∈ upperHalfPlaneAt B γ) {Φ : B → B}
    (hΦ_diff : DifferentiableOn ℂ Φ (upperHalfPlane B))
    (hΦ_im : ∀ ω ∈ upperHalfPlane B, 0 ≤ (ℑ (Φ ω) : B))
    (hΦ_bdd : ∀ ω ∈ upperHalfPlane B, ‖Φ ω‖ ≤ M)
    (hR : ‖b‖ + M < R)
    {ω_star : B} (hω_star : ω_star ∈ upperHalfPlaneBall B ε R)
    (hfix : b + Φ ω_star = ω_star)
    {ω₀ : B} (hω₀ : ω₀ ∈ upperHalfPlaneBall B ε R) :
    Tendsto (fun n ↦ (fun ω ↦ b + Φ ω)^[n] ω₀) atTop (𝓝 ω_star) := by
  have hD_open : IsOpen (upperHalfPlaneBall B ε R) := isOpen_upperHalfPlaneBall ε R
  have hD_bdd : Bornology.IsBounded (upperHalfPlaneBall B ε R) := isBounded_upperHalfPlaneBall ε R
  have hD_conn : IsConnected (upperHalfPlaneBall B ε R) :=
    isConnected_upperHalfPlaneBall ⟨ω_star, hω_star⟩
  have hf_diff : DifferentiableOn ℂ (fun ω ↦ b + Φ ω) (upperHalfPlaneBall B ε R) :=
    (differentiableOn_const b).add
      (hΦ_diff.mono (upperHalfPlaneBall_subset_upperHalfPlane hε_pos))
  have hδ_pos : 0 < min (γ - ε) (R - (‖b‖ + M)) := lt_min (sub_pos.mpr hεγ) (sub_pos.mpr hR)
  have hball := additiveSubordination_maps_ball (R := R) hε_pos hb hΦ_im hΦ_bdd
  exact @_root_.Complex.tendsto_iterate_earleHamilton B _ _ _
    (upperHalfPlaneBall B ε R) hD_open hD_bdd hD_conn (min (γ - ε) (R - (‖b‖ + M))) hδ_pos
    (fun ω ↦ b + Φ ω) hf_diff hball ω_star hω_star hfix ω₀ hω₀

/-- Global existence and uniqueness of the subordination fixed point `ω = b + Φ ω` in
`upperHalfPlane B` when `Φ` is holomorphic on `upperHalfPlane B`, maps `upperHalfPlane B` to
elements with nonnegative imaginary part, and is uniformly norm-bounded on `upperHalfPlane B`. -/
theorem existsUnique_additiveSubordination_fixedPoint
    {γ M : ℝ} (hγ : 0 < γ) {b : B} (hb : b ∈ upperHalfPlaneAt B γ) {Φ : B → B}
    (hΦ_diff : DifferentiableOn ℂ Φ (upperHalfPlane B))
    (hΦ_im : ∀ ω ∈ upperHalfPlane B, 0 ≤ (ℑ (Φ ω) : B))
    (hΦ_bdd : ∀ ω ∈ upperHalfPlane B, ‖Φ ω‖ ≤ M) :
    ∃! ω_star ∈ upperHalfPlane B, b + Φ ω_star = ω_star := by
  obtain ⟨ω₀, ⟨hω₀_mem, hω₀_fix⟩, _⟩ :=
    existsUnique_additiveSubordination_ball (ε := γ / 2) (R := ‖b‖ + M + 1)
      (half_pos hγ) (half_lt_self hγ) hb hΦ_diff hΦ_im hΦ_bdd (by linarith)
  refine ⟨ω₀, ⟨upperHalfPlaneBall_subset_upperHalfPlane (half_pos hγ) hω₀_mem, hω₀_fix⟩, ?_⟩
  intro ω ⟨hω_uhp, hω_fix⟩
  obtain ⟨γ', hγ', hω_at⟩ := hω_uhp
  let ε₁ : ℝ := min (γ / 4) (γ' / 2)
  let R₁ : ℝ := max (‖b‖ + M + 1) (‖ω‖ + 1)
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (half_pos hγ')
  have hε₁_lt_γ : ε₁ < γ := (min_le_left _ _).trans_lt (by linarith)
  have hR₁_gt : ‖b‖ + M < R₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨ω₁, _, hω₁_uniq⟩ :=
    existsUnique_additiveSubordination_ball hε₁_pos hε₁_lt_γ hb hΦ_diff hΦ_im hΦ_bdd hR₁_gt
  have hω₀_in_D1 : ω₀ ∈ upperHalfPlaneBall B ε₁ R₁ := by
    have hω₀_at : ω₀ ∈ upperHalfPlaneAt B (γ / 2) :=
      upperHalfPlaneBall_subset_upperHalfPlaneAt (γ / 2) (‖b‖ + M + 1) hω₀_mem
    have hω₀_norm : ‖ω₀‖ < ‖b‖ + M + 1 := (mem_upperHalfPlaneBall_iff.mp hω₀_mem).2
    exact mem_upperHalfPlaneBall_of_mem_upperHalfPlaneAt
      ((min_le_left _ _).trans_lt (by linarith)) hω₀_at
      (hω₀_norm.trans_le (le_max_left _ _))
  have hω_in_D1 : ω ∈ upperHalfPlaneBall B ε₁ R₁ :=
    mem_upperHalfPlaneBall_of_mem_upperHalfPlaneAt
      ((min_le_right _ _).trans_lt (half_lt_self hγ')) hω_at
      ((lt_add_one ‖ω‖).trans_le (le_max_right _ _))
  have h1 : ω = ω₁ := hω₁_uniq ω ⟨hω_in_D1, hω_fix⟩
  have h2 : ω₀ = ω₁ := hω₁_uniq ω₀ ⟨hω₀_in_D1, hω₀_fix⟩
  exact h1.trans h2.symm

end SubordinationFixedPoint

end CStarAlgebra

end -- public section

section Witnesses

open _root_.PaperLib.CStarAlgebra

-- Scalar Cauchy transform witness: for `E = id : ℂ → ℂ`, `a = 0`, and `z = Complex.I`,
-- `operatorCauchyTransform E 0 Complex.I = -Complex.I ∈ lowerHalfPlane ℂ`.
example :
    let E : TauCeti.CStarConditionalExpectation (_root_.StarAlgHom.id ℂ ℂ) :=
      (_root_.StarAlgHom.id ℂ ℂ).toCStarConditionalExpectation fun _ ↦ rfl
    operatorCauchyTransform E 0 _root_.Complex.I = -_root_.Complex.I ∧
      operatorCauchyTransform E 0 _root_.Complex.I ∈ lowerHalfPlane ℂ := by
  intro E
  have hval : operatorCauchyTransform E 0 _root_.Complex.I = -_root_.Complex.I := by
    rw [operatorCauchyTransform_apply, _root_.StarAlgHom.coe_id, id_eq, sub_zero,
      Ring.inverse_eq_inv', inv_I]
    exact (_root_.StarAlgHom.id ℂ ℂ).toCStarConditionalExpectation_apply (fun _ ↦ rfl)
      (-_root_.Complex.I)
  exact ⟨hval, hval ▸ PaperLib.Complex.neg_I_mem_lowerHalfPlane⟩

-- Non-commutative `2 × 2` matrix Cauchy transform witness: for `B = CStarMatrix (Fin 2) (Fin 2) ℂ`
-- with `a = diag(1, -1)` (self-adjoint) and non-diagonal `M ∈ upperHalfPlane B`,
-- `operatorCauchyTransform E a M` lies in `lowerHalfPlane B` with `‖G(M)‖ ≤ 1`.
example :
    let B := CStarMatrix (Fin 2) (Fin 2) ℂ
    let E : TauCeti.CStarConditionalExpectation (_root_.StarAlgHom.id ℂ B) :=
      (_root_.StarAlgHom.id ℂ B).toCStarConditionalExpectation fun _ ↦ rfl
    let a : B := CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (1 : ℂ) else -1) else 0)
    let M : B := CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 + _root_.Complex.I : ℂ) else 1)
      else (if j = 0 then 1 else 2 * _root_.Complex.I))
    operatorCauchyTransform E a M ∈ lowerHalfPlane B ∧
      ‖operatorCauchyTransform E a M‖ ≤ 1 := by
  intro B E a M
  have ha : IsSelfAdjoint a := by
    rw [IsSelfAdjoint]
    ext i j
    rw [CStarMatrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [a]
  have hM : M ∈ upperHalfPlaneAt B 1 := by
    rw [mem_upperHalfPlaneAt_iff, ← sub_nonneg, map_one]
    have hdiff : (ℑ M : B) - 1 = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = 1 ∧ j = 1 then (1 : ℂ) else 0) := by
      rw [imaginaryPart_apply_coe, ← _root_.Complex.coe_smul]
      ext i j
      rw [CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.smul_apply,
        CStarMatrix.sub_apply, CStarMatrix.star_apply, CStarMatrix.one_apply]
      fin_cases i <;> fin_cases j <;>
        simp [M, _root_.Complex.ext_iff] <;> norm_num
    rw [hdiff, CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro x
    simp only [Fin.sum_univ_two, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fin.isValue]
    norm_num
    exact star_mul_self_nonneg (x 1)
  exact ⟨operatorCauchyTransform_mem_lowerHalfPlane E ha ⟨1, one_pos, hM⟩,
    (norm_operatorCauchyTransform_le_inv E ha one_pos hM).trans_eq inv_one⟩

end Witnesses

end PaperLib

end
