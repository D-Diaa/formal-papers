/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Tomography.Diameter
public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Isotropic Position, Sharp Ball Lower Bound, and Borell Moment Equivalence

This module develops the coordinate-free theory of centered isotropic Borel probability measures
on finite-dimensional real inner product spaces `E`, the isotropic constant of convex bodies with
its sharp Euclidean-ball lower bound $L_{B_2^n} \le L_K$, and Borell's lemma together with its
$\psi_1$ sub-exponential tail, exponential-moment, and reverse H\"older $L^p$--$L^q$ moment
equivalence inequalities for log-concave probability measures. All results are proved under
standard Lean axioms.

## Main declarations

- **Centered isotropic measures**: `ConvexBody.IsIsotropicMeasure`,
  `ConvexBody.isIsotropicMeasure_iff_measureCovarianceOp`,
  `ConvexBody.isIsotropicMeasure_one_iff_isProbIsotropicMeasure`,
  `ConvexBody.IsIsotropicMeasure.integral_norm_sq`,
  `ConvexBody.IsIsotropicMeasure.map_linearIsometryEquiv`,
  `ConvexBody.IsIsotropicMeasure.map_smul`,
  `ConvexBody.exists_affineEquiv_isIsotropicMeasure`,
  `ConvexBody.isLinearIsometry_of_isIsotropicMeasure_map_affineEquiv`,
  `ConvexBody.exists_affineEquiv_isIsotropicMeasure_of_isLogConcaveMeasure`,
  `ConvexBody.exists_affineEquiv_isIsotropicMeasure_uniformBodyMeasure`.
- **Isotropic constant & sharp ball lower bound**: `ConvexBody.isotropicConstant`,
  `ConvexBody.isotropicConstant_nonneg`, `ConvexBody.isotropicConstant_pos`,
  `ConvexBody.isotropicConstant_image_affineEquiv`, `ConvexBody.isotropicConstant_map`,
  `ConvexBody.isotropicConstant_vadd`, `ConvexBody.isotropicConstant_smul`,
  `ConvexBody.isIsotropicMeasure_uniformBodyMeasure_of_isIsotropic`,
  `ConvexBody.setIntegral_norm_sq_closedBall_le`,
  `ConvexBody.isotropicConstant_closedBall_le`.
- **Borell's lemma, $\psi_1$ tails & reverse H\"older equivalence**:
  `ConvexBody.isLogConcaveMeasure_hasPrekopaLeindler`,
  `ConvexBody.borell_measure_compl_smul_le`,
  `ConvexBody.borell_tail_abs_inner_le_of_l1`,
  `ConvexBody.borell_tail_abs_inner_le_of_l2`,
  `ConvexBody.borell_tail_abs_inner_le_of_isIsotropicMeasure`,
  `ConvexBody.borell_integral_exp_abs_inner_le`,
  `ConvexBody.borell_rpow_integral_abs_inner_rpow_le_l1`,
  `ConvexBody.borell_rpow_integral_abs_inner_rpow_le`,
  `ConvexBody.borell_moment_equiv_of_isIsotropicMeasure`.
- **Witnesses & non-examples**: `ConvexBody.isIsotropicMeasure_stdGaussian`,
  `ConvexBody.isIsotropicMeasure_uniformBodyMeasure_Icc`,
  `ConvexBody.isotropicConstant_closedBall_finOne`,
  `ConvexBody.not_isIsotropicMeasure_dirac`.
-/

public section

open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace ENNReal NNReal Topology

namespace ConvexBody

section Helpers

private lemma probReal_le_one' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma eq_of_isSymmetric_inner_self_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (h : ∀ v : E, ⟪A v, v⟫_ℝ = ⟪B v, v⟫_ℝ) : A = B := by
  ext u; apply ext_inner_right ℝ; intro v
  have hAB : (A - B).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right]; rw [hA x y, hB x y]
  have hdiag : ∀ w : E, ⟪(A - B) w, w⟫_ℝ = 0 := fun w ↦ by
    simp only [LinearMap.sub_apply, inner_sub_left, sub_eq_zero, h w]
  have h1 := hdiag (u + v); have h2 := hdiag (u - v)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at h1 h2
  have hsym : ⟪(A - B) v, u⟫_ℝ = ⟪(A - B) u, v⟫_ℝ := by rw [hAB v u, real_inner_comm]
  have h0 : ⟪(A - B) u, v⟫_ℝ = 0 := by linarith
  simpa [LinearMap.sub_apply, inner_sub_left, sub_eq_zero] using h0

private lemma exists_linearIsometryEquiv_map_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U u = v :=
  ⟨Submodule.reflection (ℝ ∙ (u - v))ᗮ, Submodule.reflection_sub (hu.trans hv.symm)⟩

private lemma integrable_abs_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (h2 : MemLp (id : E → E) 2 μ) (v : E) : Integrable (fun x : E ↦ |⟪x, v⟫_ℝ|) μ := by
  refine ((h2.integrable one_le_two).norm.const_mul ‖v‖).mono'
    (continuous_id.inner continuous_const).abs.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  calc |⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    _ = ‖v‖ * ‖(id : E → E) x‖ := by simp [mul_comm]

private lemma integrable_inner_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (h2 : MemLp (id : E → E) 2 μ) (v : E) : Integrable (fun x : E ↦ ⟪x, v⟫_ℝ ^ 2) μ := by
  refine (h2.norm.integrable_sq.const_mul (‖v‖ ^ 2)).mono'
    ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ⟪x, v⟫_ℝ ^ 2 = |⟪x, v⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖x‖ * ‖v‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm x v
    _ = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_two_id_map_linearMap {μ : Measure E} (h2 : MemLp (id : E → E) 2 μ)
    (T : E →ₗ[ℝ] E) : MemLp (id : E → E) 2 (μ.map T) := by
  let TL : E →L[ℝ] E := T.toContinuousLinearMap
  change MemLp (id : E → E) 2 (μ.map TL)
  rw [memLp_map_measure_iff continuous_id.aestronglyMeasurable
    TL.continuous.measurable.aemeasurable]
  refine (h2.norm.const_mul ‖TL‖).mono TL.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖TL x‖ ≤ ‖‖TL‖ * ‖x‖‖
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact TL.le_opNorm x

private lemma memLp_two_id_map_sub_const {μ : Measure E} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : E → E) 2 μ) (m : E) :
    MemLp (id : E → E) 2 (μ.map fun x : E ↦ x - m) := by
  rw [memLp_map_measure_iff continuous_id.aestronglyMeasurable
    (continuous_sub_right m).measurable.aemeasurable]
  exact h2.sub (memLp_const m)

private lemma integrableOn_norm_sq_of_isCompact {K : Set E} (hK : IsCompact K) :
    volume K ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K :=
  ⟨hK.measure_lt_top.ne, (continuous_norm.pow 2).continuousOn.integrableOn_compact hK⟩

private lemma memLp_two_uniformBodyMeasure_of_isCompact {K : Set E} (hK : IsCompact K)
    (hvol0 : volume K ≠ 0) : MemLp (id : E → E) 2 (Convex.uniformBodyMeasure K) := by
  have := Convex.isProbabilityMeasure_uniformBodyMeasure hvol0 hK.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine MemLp.of_bound continuous_id.aestronglyMeasurable R ?_
  rw [ae_iff, Convex.uniformBodyMeasure_def, smul_apply,
    Measure.restrict_apply' hK.isClosed.measurableSet]
  have hempty : {x : E | ¬ ‖id x‖ ≤ R} ∩ K = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, id, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hnx hx; exact hnx (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx)
  rw [hempty, measure_empty, smul_zero]

end Helpers

/-! ### 1. Centered Isotropic Borel Probability Measures -/

section IsotropicMeasureDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A Borel probability measure `μ` on a real inner product space `E` is *centered isotropic*
with isotropic constant `L > 0` if it has finite second moment, mean zero, and satisfies
`∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ = L ^ 2 * ‖v‖ ^ 2` for every `v : E`. -/
def IsIsotropicMeasure (μ : Measure E) (L : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  MemLp (id : E → E) 2 μ ∧
  ∫ x, x ∂μ = 0 ∧
  0 < L ∧
  ∀ v : E, ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ = L ^ 2 * ‖v‖ ^ 2

/-- Definitional unfolding of `ConvexBody.IsIsotropicMeasure`. -/
theorem isIsotropicMeasure_def (μ : Measure E) (L : ℝ) :
    IsIsotropicMeasure μ L =
      (IsProbabilityMeasure μ ∧ MemLp (id : E → E) 2 μ ∧ ∫ x, x ∂μ = 0 ∧
        0 < L ∧ ∀ v : E, ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ = L ^ 2 * ‖v‖ ^ 2) := (rfl)

/-- Characterization of `ConvexBody.IsIsotropicMeasure`. -/
theorem isIsotropicMeasure_iff {μ : Measure E} {L : ℝ} :
    IsIsotropicMeasure μ L ↔
      IsProbabilityMeasure μ ∧ MemLp (id : E → E) 2 μ ∧ ∫ x, x ∂μ = 0 ∧
        0 < L ∧ ∀ v : E, ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ = L ^ 2 * ‖v‖ ^ 2 := Iff.rfl

/-- A centered isotropic measure is a probability measure. -/
theorem IsIsotropicMeasure.isProbabilityMeasure {μ : Measure E} {L : ℝ}
    (h : IsIsotropicMeasure μ L) : IsProbabilityMeasure μ := h.1

/-- A centered isotropic measure has finite second moment. -/
theorem IsIsotropicMeasure.memLp_two_id {μ : Measure E} {L : ℝ}
    (h : IsIsotropicMeasure μ L) : MemLp (id : E → E) 2 μ := h.2.1

/-- A centered isotropic measure has mean zero. -/
theorem IsIsotropicMeasure.integral_id {μ : Measure E} {L : ℝ}
    (h : IsIsotropicMeasure μ L) : ∫ x, x ∂μ = 0 := h.2.2.1

/-- The isotropic parameter `L` of an isotropic measure is strictly positive. -/
theorem IsIsotropicMeasure.pos {μ : Measure E} {L : ℝ}
    (h : IsIsotropicMeasure μ L) : 0 < L := h.2.2.2.1

/-- Second directional moment of a centered isotropic measure. -/
theorem IsIsotropicMeasure.integral_inner_sq {μ : Measure E} {L : ℝ}
    (h : IsIsotropicMeasure μ L) (v : E) :
    ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ = L ^ 2 * ‖v‖ ^ 2 := h.2.2.2.2 v

end IsotropicMeasureDef

section IsotropicMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Characterization of `IsIsotropicMeasure μ L` via centering and the covariance operator
`MeasureTheory.measureCovarianceOp μ = (L ^ 2) • LinearMap.id`. -/
theorem isIsotropicMeasure_iff_measureCovarianceOp {μ : Measure E} {L : ℝ} :
    IsIsotropicMeasure μ L ↔
      MeasureTheory.IsCenteredMeasure μ ∧ MemLp (id : E → E) 2 μ ∧ 0 < L ∧
      MeasureTheory.measureCovarianceOp μ = (L ^ 2) • LinearMap.id := by
  constructor
  · rintro ⟨hprob, h2, hint, hL, hsq⟩
    refine ⟨MeasureTheory.isCenteredMeasure_iff.mpr ⟨hprob, h2.integrable one_le_two, hint⟩,
      h2, hL, eq_of_isSymmetric_inner_self_eq (MeasureTheory.measureCovarianceOp_isSymmetric μ)
        (fun x y ↦ by simp [inner_smul_left, inner_smul_right]) (fun v ↦ ?_)⟩
    rw [MeasureTheory.inner_measureCovarianceOp h2 v v]
    simp only [← sq, hsq v, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
      conj_trivial, real_inner_self_eq_norm_sq]
  · rintro ⟨hc, h2, hL, hcov⟩
    refine ⟨hc.isProbabilityMeasure, h2, hc.integral_id, hL, fun v ↦ ?_⟩
    have hinner := MeasureTheory.inner_measureCovarianceOp h2 v v
    rw [hcov] at hinner
    simpa only [← sq, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
      conj_trivial, real_inner_self_eq_norm_sq] using hinner.symm

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A measure is centered isotropic with parameter `1` if and only if it is probabilistically
isotropic in the sense of `MeasureTheory.IsProbIsotropicMeasure`. -/
theorem isIsotropicMeasure_one_iff_isProbIsotropicMeasure {μ : Measure E} :
    IsIsotropicMeasure μ 1 ↔ MeasureTheory.IsProbIsotropicMeasure μ := by
  rw [isIsotropicMeasure_iff, MeasureTheory.isProbIsotropicMeasure_iff,
    MeasureTheory.isCenteredMeasure_iff]
  constructor
  · rintro ⟨hprob, h2, hint, -, hsq⟩
    exact ⟨⟨hprob, h2.integrable one_le_two, hint⟩, h2, fun v ↦ by simpa using hsq v⟩
  · rintro ⟨⟨hprob, -, hint⟩, h2, hsq⟩
    exact ⟨hprob, h2, hint, one_pos, fun v ↦ by simpa using hsq v⟩

/-- The expected squared norm under an isotropic measure with parameter `L` equals
`L ^ 2 * finrank ℝ E`. -/
theorem IsIsotropicMeasure.integral_norm_sq {μ : Measure E} {L : ℝ}
    (h : IsIsotropicMeasure μ L) :
    ∫ x, ‖x‖ ^ 2 ∂μ = L ^ 2 * Module.finrank ℝ E := by
  obtain ⟨-, h2, -, hcov⟩ := isIsotropicMeasure_iff_measureCovarianceOp.mp h
  rw [← MeasureTheory.trace_measureCovarianceOp h2, hcov, map_smul, LinearMap.trace_id,
    smul_eq_mul]

/-- Orthogonal invariance of isotropic measures: pushing forward by a linear isometry equivalence
preserves `IsIsotropicMeasure μ L`. -/
theorem IsIsotropicMeasure.map_linearIsometryEquiv {μ : Measure E} {L : ℝ}
    (h : IsIsotropicMeasure μ L) (e : E ≃ₗᵢ[ℝ] E) :
    IsIsotropicMeasure (μ.map e) L := by
  obtain ⟨hc, h2, hL, hcov⟩ := isIsotropicMeasure_iff_measureCovarianceOp.mp h
  rw [isIsotropicMeasure_iff_measureCovarianceOp]
  change MeasureTheory.IsCenteredMeasure (μ.map e.toLinearMap) ∧
    MemLp (id : E → E) 2 (μ.map e.toLinearMap) ∧ 0 < L ∧
    MeasureTheory.measureCovarianceOp (μ.map e.toLinearMap) = (L ^ 2) • LinearMap.id
  refine ⟨hc.map_linearMap e.toLinearMap, memLp_two_id_map_linearMap h2 e.toLinearMap, hL, ?_⟩
  rw [MeasureTheory.measureCovarianceOp_map_linearMap h2 e.toLinearMap, hcov]
  have hadj : LinearMap.adjoint e.toLinearMap = e.symm.toLinearMap := by
    apply LinearMap.ext; intro u; apply ext_inner_left ℝ; intro w
    rw [LinearMap.adjoint_inner_right]
    exact e.inner_map_eq_flip w u
  rw [hadj]; ext v; simp [LinearMap.comp_apply]

/-- Scalar dilation of an isotropic measure scales the isotropic parameter by `|c|`. -/
theorem IsIsotropicMeasure.map_smul {μ : Measure E} {L : ℝ} (h : IsIsotropicMeasure μ L)
    {c : ℝ} (hc : c ≠ 0) :
    IsIsotropicMeasure (μ.map (c • ·)) (|c| * L) := by
  let T : E →ₗ[ℝ] E := c • LinearMap.id
  obtain ⟨hcent, h2, hL, hcov⟩ := isIsotropicMeasure_iff_measureCovarianceOp.mp h
  rw [isIsotropicMeasure_iff_measureCovarianceOp]
  change MeasureTheory.IsCenteredMeasure (μ.map T) ∧ MemLp (id : E → E) 2 (μ.map T) ∧
    0 < |c| * L ∧ MeasureTheory.measureCovarianceOp (μ.map T) = ((|c| * L) ^ 2) • LinearMap.id
  refine ⟨hcent.map_linearMap T, memLp_two_id_map_linearMap h2 T,
    mul_pos (abs_pos.mpr hc) hL, ?_⟩
  rw [MeasureTheory.measureCovarianceOp_map_linearMap h2 T, hcov]
  have hadj : LinearMap.adjoint T = T := by
    ext u; apply ext_inner_left ℝ; intro w
    rw [LinearMap.adjoint_inner_right]; simp [T, inner_smul_left, inner_smul_right]
  rw [hadj]; ext v; simp [T, smul_smul, mul_pow, sq_abs]; ring_nf

/-- **Existence of an isotropic affine image**: every non-degenerate Borel probability measure
with finite second moment admits an affine equivalence pushing it forward to a centered isotropic
measure with any prescribed parameter `L > 0`. -/
theorem exists_affineEquiv_isIsotropicMeasure {μ : Measure E} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : E → E) 2 μ)
    (hnd : ∀ v : E, v ≠ 0 → 0 < ∫ x, ⟪x - ∫ y, y ∂μ, v⟫_ℝ ^ 2 ∂μ)
    {L : ℝ} (hL : 0 < L) :
    ∃ e : E ≃ᵃ[ℝ] E, IsIsotropicMeasure (μ.map e) L := by
  let m : E := ∫ y, y ∂μ
  let trans : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-m)
  let ν : Measure E := μ.map trans
  have htrans_fun : (trans : E → E) = fun x ↦ x - m := by
    ext x; simp [trans, sub_eq_neg_add]
  have hmeas_trans : Measurable (trans : E → E) := by
    rw [htrans_fun]; exact (continuous_sub_right m).measurable
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas_trans.aemeasurable).mpr inferInstance
  have h2ν : MemLp (id : E → E) 2 ν := by
    simpa only [ν, htrans_fun] using memLp_two_id_map_sub_const h2 m
  have h1μ : Integrable (fun x : E ↦ x) μ := h2.integrable one_le_two
  have hintν : ∫ x, x ∂ν = 0 := by
    change ∫ x, id x ∂(μ.map trans) = 0
    rw [integral_map hmeas_trans.aemeasurable continuous_id.aestronglyMeasurable]
    simp only [id, htrans_fun]
    rw [integral_sub h1μ (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hcν : MeasureTheory.IsCenteredMeasure ν :=
    MeasureTheory.isCenteredMeasure_iff.mpr ⟨inferInstance, h2ν.integrable one_le_two, hintν⟩
  have hndν : ∀ v : E, v ≠ 0 → 0 < ⟪MeasureTheory.measureCovarianceOp ν v, v⟫_ℝ := by
    intro v hv
    rw [MeasureTheory.inner_measureCovarianceOp h2ν v v]
    have heq : (∫ x, ⟪x, v⟫_ℝ * ⟪x, v⟫_ℝ ∂ν) = ∫ x, ⟪x - m, v⟫_ℝ ^ 2 ∂μ := by
      change ∫ x, (fun z : E ↦ ⟪z, v⟫_ℝ * ⟪z, v⟫_ℝ) x ∂(μ.map trans) = _
      rw [integral_map hmeas_trans.aemeasurable
        ((continuous_id.inner continuous_const).mul
          (continuous_id.inner continuous_const)).aestronglyMeasurable]
      simp [htrans_fun, sq]
    rw [heq]; exact hnd v hv
  have hsym := MeasureTheory.measureCovarianceOp_isSymmetric ν
  let b := hsym.eigenvectorBasis rfl
  let lam := hsym.eigenvalues rfl
  have hlam_pos : ∀ i : Fin (Module.finrank ℝ E), 0 < lam i := by
    intro i
    have hbi : b i ≠ 0 := fun h0 ↦ by
      have h1 := b.orthonormal.1 i; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have heig : ⟪MeasureTheory.measureCovarianceOp ν (b i), b i⟫_ℝ = lam i := by
      rw [hsym.apply_eigenvectorBasis rfl i, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      rfl
    rw [← heig]; exact hndν (b i) hbi
  let sc (i : Fin (Module.finrank ℝ E)) : ℝ := L / Real.sqrt (lam i)
  have hsc : ∀ i, 0 < sc i := fun i ↦ div_pos hL (Real.sqrt_pos.mpr (hlam_pos i))
  let T : E ≃ₗ[ℝ] E := b.toBasis.equiv
    (b.toBasis.unitsSMul fun i ↦ Units.mk0 (sc i) (hsc i).ne') (Equiv.refl _)
  have hTb : ∀ i, T (b i) = sc i • b i := fun i ↦ by
    change (b.toBasis.equiv (b.toBasis.unitsSMul fun j ↦ Units.mk0 (sc j) (hsc j).ne')
      (Equiv.refl _)) (b.toBasis i) = _
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
    simp [Units.smul_def]
  have hTadj : LinearMap.adjoint T.toLinearMap = T.toLinearMap := by
    apply b.toBasis.ext; intro i; apply ext_inner_left ℝ; intro v
    rw [LinearMap.adjoint_inner_right, ← b.sum_repr' v, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, LinearEquiv.coe_toLinearMap, OrthonormalBasis.coe_toBasis, hTb,
      inner_smul_left, inner_smul_right, conj_trivial]
    by_cases hij : j = i
    · subst hij; ring
    · simp [b.orthonormal.2 hij]
  refine ⟨trans.trans T.toAffineEquiv, ?_⟩
  have hmap_eq : μ.map (trans.trans T.toAffineEquiv) = ν.map T.toLinearMap := by
    have hmeasT : Measurable (T.toLinearMap : E → E) :=
      T.toLinearMap.continuous_of_finiteDimensional.measurable
    change μ.map (T.toLinearMap ∘ trans) = (μ.map trans).map T.toLinearMap
    exact (Measure.map_map hmeasT hmeas_trans).symm
  rw [hmap_eq, isIsotropicMeasure_iff_measureCovarianceOp]
  refine ⟨hcν.map_linearMap T.toLinearMap, memLp_two_id_map_linearMap h2ν T.toLinearMap, hL, ?_⟩
  rw [MeasureTheory.measureCovarianceOp_map_linearMap h2ν T.toLinearMap, hTadj]
  apply b.toBasis.ext; intro i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
    LinearMap.id_apply, OrthonormalBasis.coe_toBasis]
  rw [hTb i, map_smul, hsym.apply_eigenvectorBasis rfl i, map_smul, map_smul, hTb i,
    smul_smul, smul_smul]
  congr 1; change sc i * lam i * sc i = L ^ 2; dsimp only [sc]
  field_simp [(Real.sqrt_pos.mpr (hlam_pos i)).ne']; rw [Real.sq_sqrt (hlam_pos i).le]

/-- **Orthogonal uniqueness of isotropic position for measures**: if both `μ` and `μ.map e` are
centered isotropic with the same parameter `L` for an affine equivalence `e : E ≃ᵃ[ℝ] E`, then
`e 0 = 0` and `e.linear` is a linear isometry. -/
theorem isLinearIsometry_of_isIsotropicMeasure_map_affineEquiv {μ : Measure E} {L : ℝ}
    (hμ : IsIsotropicMeasure μ L) (e : E ≃ᵃ[ℝ] E) (hμe : IsIsotropicMeasure (μ.map e) L) :
    e 0 = 0 ∧ ∀ x : E, ‖e.linear x‖ = ‖x‖ := by
  have := hμ.isProbabilityMeasure
  obtain ⟨hcμ, h2μ, hL, hcovμ⟩ := isIsotropicMeasure_iff_measureCovarianceOp.mp hμ
  obtain ⟨hcμe, -, -, hcovμe⟩ := isIsotropicMeasure_iff_measureCovarianceOp.mp hμe
  have he_eq : ∀ x : E, e x = e.linear x + e 0 := fun x ↦ by
    have hmv := e.map_vadd (0 : E) x
    simpa only [vadd_eq_add, add_zero] using hmv
  have hmeas_e : Measurable (e : E → E) := by
    have hfun : (e : E → E) = fun x ↦ e.linear x + e 0 := funext he_eq
    rw [hfun]
    exact (e.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable
  have he0 : e 0 = 0 := by
    have h0 : ∫ x, id x ∂(μ.map e) = 0 := hcμe.integral_id
    rw [integral_map hmeas_e.aemeasurable continuous_id.aestronglyMeasurable] at h0
    have hlin_int : Integrable (fun x : E ↦ e.linear x) μ :=
      e.linear.toContinuousLinearMap.integrable_comp hcμ.integrable_id
    have hlin0 : ∫ x, e.linear x ∂μ = 0 := by
      change ∫ x, e.linear.toContinuousLinearMap (id x) ∂μ = 0
      rw [e.linear.toContinuousLinearMap.integral_comp_comm hcμ.integrable_id]
      change e.linear.toContinuousLinearMap (∫ x, x ∂μ) = 0
      rw [hcμ.integral_id, map_zero]
    have hsplit : (∫ x, e x ∂μ) = (∫ x, e.linear x ∂μ) + e 0 := by
      rw [integral_congr_ae (ae_of_all _ he_eq), integral_add hlin_int (integrable_const (e 0)),
        integral_const, probReal_univ, one_smul]
    change ∫ x, e x ∂μ = 0 at h0
    rw [hsplit, hlin0, zero_add] at h0
    exact h0
  refine ⟨he0, fun x ↦ ?_⟩
  have he_lin : (e : E → E) = e.linear.toLinearMap := by
    ext y; rw [he_eq, he0, add_zero]; rfl
  have hcov_eq : e.linear.toLinearMap ∘ₗ MeasureTheory.measureCovarianceOp μ ∘ₗ
      LinearMap.adjoint e.linear.toLinearMap = (L ^ 2) • LinearMap.id := by
    rw [← MeasureTheory.measureCovarianceOp_map_linearMap h2μ e.linear.toLinearMap, ← he_lin,
      hcovμe]
  rw [hcovμ] at hcov_eq
  have hTT : e.linear.toLinearMap ∘ₗ LinearMap.adjoint e.linear.toLinearMap = LinearMap.id := by
    refine smul_right_injective (E →ₗ[ℝ] E) (sq_pos_of_pos hL).ne' ?_
    simpa [LinearMap.comp_smul, LinearMap.smul_comp] using hcov_eq
  have hadj : LinearMap.adjoint e.linear.toLinearMap = e.linear.symm.toLinearMap := by
    ext u; apply e.linear.injective; simpa using LinearMap.congr_fun hTT u
  have hsq : ‖e.linear x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪e.linear.toLinearMap x, e.linear.toLinearMap x⟫_ℝ = ⟪x, x⟫_ℝ
    rw [← LinearMap.adjoint_inner_left, hadj]; simp
  nlinarith [norm_nonneg (e.linear x), norm_nonneg x]

/-- Every log-concave probability measure on `E` admits an affine equivalence pushing it forward
to a centered isotropic measure with any prescribed parameter `L > 0`. -/
theorem exists_affineEquiv_isIsotropicMeasure_of_isLogConcaveMeasure {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) {L : ℝ} (hL : 0 < L) :
    ∃ e : E ≃ᵃ[ℝ] E, IsIsotropicMeasure (μ.map e) L := by
  have := hμ.isProbabilityMeasure
  have h2 : MemLp (id : E → E) 2 μ := hμ.memLp_id_nat 2
  refine exists_affineEquiv_isIsotropicMeasure h2 ?_ hL
  intro v hv
  let m : E := ∫ y, y ∂μ
  have hnonneg : 0 ≤ᵐ[μ] fun x : E ↦ ⟪x - m, v⟫_ℝ ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
  have hint : Integrable (fun x : E ↦ ⟪x - m, v⟫_ℝ ^ 2) μ := by
    refine (((h2.sub (memLp_const m)).norm.integrable_sq).const_mul (‖v‖ ^ 2)).mono'
      (((continuous_id.sub continuous_const).inner continuous_const).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ⟪x - m, v⟫_ℝ ^ 2 = |⟪x - m, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x - m‖ * ‖v‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm (x - m) v
      _ = ‖v‖ ^ 2 * ‖x - m‖ ^ 2 := by ring
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) fun hzero ↦ ?_
  have hae : (fun x : E ↦ ⟪x - m, v⟫_ℝ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero.symm
  let H : Set E := {x : E | ⟪x - m, v⟫_ℝ = 0}
  have hμHc : μ Hᶜ = 0 := by
    have hae' : μ {x : E | ¬ ⟪x - m, v⟫_ℝ = 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hae
    exact measure_mono_null (fun x hx ↦ hx) hae'
  have hμH_one : μ H = 1 := by
    have hmeasH : MeasurableSet H :=
      (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const)
        continuous_const).measurableSet
    have huniv := measure_add_measure_compl (μ := μ) hmeasH
    rw [hμHc, add_zero, measure_univ] at huniv; exact huniv
  have hvolH : volume H = 0 := by
    have hH_eq : H = m +ᵥ ((ℝ ∙ v)ᗮ : Set E) := by
      ext x
      simp only [H, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, neg_add_eq_sub,
        real_inner_comm]
    have hne : (ℝ ∙ v)ᗮ ≠ ⊤ := fun htop ↦ by
      have hv_mem : v ∈ (ℝ ∙ v)ᗮ := by rw [htop]; trivial
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv_mem
      exact hv (inner_self_eq_zero.mp hv_mem)
    rw [hH_eq, MeasureTheory.measure_vadd, Measure.addHaar_submodule volume (ℝ ∙ v)ᗮ hne]
  obtain ⟨-, f, -, -, hμf⟩ := (MeasureTheory.isLogConcaveMeasure_def μ).mp hμ
  have hμH_zero : μ H = 0 := by
    rw [hμf, withDensity_apply' _ H, setLIntegral_measure_zero H f hvolH]
  rw [hμH_zero] at hμH_one; exact zero_ne_one hμH_one

/-- Every convex body with nonempty interior admits an affine equivalence pushing its uniform
probability measure forward to a centered isotropic measure with any prescribed parameter
`L > 0`. -/
theorem exists_affineEquiv_isIsotropicMeasure_uniformBodyMeasure (K : ConvexBody E)
    (hint : (interior (K : Set E)).Nonempty) {L : ℝ} (hL : 0 < L) :
    ∃ e : E ≃ᵃ[ℝ] E, IsIsotropicMeasure ((Convex.uniformBodyMeasure (K : Set E)).map e) L :=
  exists_affineEquiv_isIsotropicMeasure_of_isLogConcaveMeasure
    (Convex.isLogConcaveMeasure_uniformBodyMeasure K.convex K.isCompact hint) hL

end IsotropicMeasure

/-! ### 2. Isotropic Constant of Convex Bodies and Sharp Ball Lower Bound -/

section IsotropicConstant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The isotropic constant $L_K$ of a convex body `K : ConvexBody E`. -/
noncomputable def isotropicConstant (K : ConvexBody E) : ℝ :=
  Convex.isotropicConstant (K : Set E)

/-- Definitional unfolding of `ConvexBody.isotropicConstant`. -/
theorem isotropicConstant_def (K : ConvexBody E) :
    K.isotropicConstant = Convex.isotropicConstant (K : Set E) := (rfl)

/-- The isotropic constant of any convex body is non-negative. -/
theorem isotropicConstant_nonneg (K : ConvexBody E) : 0 ≤ K.isotropicConstant :=
  Convex.isotropicConstant_nonneg (K : Set E)

/-- The isotropic constant of a convex body with nonempty interior is strictly positive. -/
theorem isotropicConstant_pos {K : ConvexBody E} (hint : (interior (K : Set E)).Nonempty) :
    0 < K.isotropicConstant :=
  Convex.isotropicConstant_pos_of_isBounded K.isCompact.isBounded hint

/-- Affine invariance of `ConvexBody.isotropicConstant`. -/
theorem isotropicConstant_image_affineEquiv {K K' : ConvexBody E} (e : E ≃ᵃ[ℝ] E)
    (h : (K' : Set E) = e '' (K : Set E)) :
    K'.isotropicConstant = K.isotropicConstant := by
  rw [isotropicConstant_def, isotropicConstant_def, h]
  exact Convex.isotropicConstant_image_affineEquiv e (K : Set E)

/-- Linear-equivalence invariance of `ConvexBody.isotropicConstant`. -/
theorem isotropicConstant_map (e : E ≃L[ℝ] E) (K : ConvexBody E) :
    (K.map e.toContinuousLinearMap).isotropicConstant = K.isotropicConstant :=
  isotropicConstant_image_affineEquiv e.toLinearEquiv.toAffineEquiv (ConvexBody.coe_map _ K)

/-- Translation invariance of `ConvexBody.isotropicConstant`. -/
theorem isotropicConstant_vadd (a : E) (K : ConvexBody E) :
    (a +ᵥ K).isotropicConstant = K.isotropicConstant := by
  rw [isotropicConstant_def, isotropicConstant_def, ConvexBody.coe_vadd_eq]
  exact Convex.isotropicConstant_vadd a (K : Set E)

/-- Dilation invariance of `ConvexBody.isotropicConstant` for nonzero scalars. -/
theorem isotropicConstant_smul {c : ℝ} (hc : c ≠ 0) (K : ConvexBody E) :
    (c • K).isotropicConstant = K.isotropicConstant := by
  rw [isotropicConstant_def, isotropicConstant_def, ConvexBody.coe_smul]
  exact Convex.isotropicConstant_smul hc (K : Set E)

/-- If a convex body `K` is in isotropic position in positive dimension, its uniform probability
measure is a centered isotropic measure with parameter `K.isotropicConstant`. -/
theorem isIsotropicMeasure_uniformBodyMeasure_of_isIsotropic {K : ConvexBody E}
    (hn : 0 < Module.finrank ℝ E) (hK : Convex.IsIsotropic (K : Set E)) :
    IsIsotropicMeasure (Convex.uniformBodyMeasure (K : Set E)) K.isotropicConstant := by
  obtain ⟨hfin, hsq⟩ := integrableOn_norm_sq_of_isCompact K.isCompact
  obtain ⟨hvol, hbar, -, -, -⟩ := Convex.isIsotropic_iff.mp hK
  have hvol0 : volume (K : Set E) ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hvol; exact zero_ne_one hvol
  have := Convex.isProbabilityMeasure_uniformBodyMeasure hvol0 hfin
  refine ⟨inferInstance, memLp_two_uniformBodyMeasure_of_isCompact K.isCompact hvol0, ?_,
    hK.isotropicConstant_pos hn hfin hsq, fun v ↦ ?_⟩
  · rw [Convex.integral_uniformBodyMeasure_eq, ← Convex.barycenter_def, hbar]
  · by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let θ : E := ‖v‖⁻¹ • v
      have hθ : ‖θ‖ = 1 := by simp [θ, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hv_eq : v = ‖v‖ • θ := by simp [θ, smul_smul, mul_inv_cancel₀ hvn.ne']
      rw [Convex.integral_uniformBodyMeasure_eq, hvol, inv_one, one_smul]
      calc ∫ x in (K : Set E), ⟪x, v⟫_ℝ ^ 2
          = ∫ x in (K : Set E), ‖v‖ ^ 2 * ⟪x, θ⟫_ℝ ^ 2 :=
            setIntegral_congr_fun K.isClosed.measurableSet fun x _ ↦ by
              conv_lhs => rw [hv_eq]
              rw [inner_smul_right]; ring
        _ = ‖v‖ ^ 2 * ∫ x in (K : Set E), ⟪x, θ⟫_ℝ ^ 2 := integral_const_mul _ _
        _ = ‖v‖ ^ 2 * K.isotropicConstant ^ 2 := by
            rw [hK.setIntegral_inner_sq_eq_isotropicConstant_sq hn hfin hsq hθ,
              isotropicConstant_def]
        _ = K.isotropicConstant ^ 2 * ‖v‖ ^ 2 := mul_comm _ _

/-- **Second-moment minimization of the Euclidean ball**: among all measurable sets `K` of a
given finite volume, the origin-centered closed Euclidean ball of the same volume minimizes
`∫ x in K, ‖x‖ ^ 2`. -/
theorem setIntegral_norm_sq_closedBall_le {K : Set E} (hKm : MeasurableSet K) {r : ℝ} (hr : 0 ≤ r)
    (hvol : volume K = volume (Metric.closedBall (0 : E) r))
    (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) :
    ∫ x in Metric.closedBall (0 : E) r, ‖x‖ ^ 2 ≤ ∫ x in K, ‖x‖ ^ 2 := by
  let B : Set E := Metric.closedBall (0 : E) r
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBfin : volume B ≠ ⊤ := hvol ▸ hfin
  have hBsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) B :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
  have hBK_lt : volume (B ∩ K) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hBfin.lt_top).ne
  have hdiff_vol : volume (B \ K) = volume (K \ B) := by
    have h1 : volume (B \ K) = volume B - volume (B ∩ K) := by
      rw [show B \ K = B \ (B ∩ K) by ext x; simp,
        measure_sdiff Set.inter_subset_left (hBm.inter hKm).nullMeasurableSet hBK_lt]
    have h2 : volume (K \ B) = volume K - volume (K ∩ B) := by
      rw [show K \ B = K \ (K ∩ B) by ext x; simp,
        measure_sdiff Set.inter_subset_left (hKm.inter hBm).nullMeasurableSet
          (by rwa [Set.inter_comm])]
    rw [h1, h2, hvol, Set.inter_comm]
  have hdiff_real : volume.real (B \ K) = volume.real (K \ B) := by
    simp [Measure.real, hdiff_vol]
  have hBK_fin : volume (B \ K) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hBfin.lt_top).ne
  have hKB_fin : volume (K \ B) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hfin.lt_top).ne
  have hle1 : ∫ x in B \ K, ‖x‖ ^ 2 ≤ r ^ 2 * volume.real (B \ K) := by
    rw [← show ∫ _ in B \ K, r ^ 2 = r ^ 2 * volume.real (B \ K) by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (hBsq.mono_set Set.sdiff_subset)
      (integrableOn_const hBK_fin) (hBm.diff hKm) fun x hx ↦
      pow_le_pow_left₀ (norm_nonneg x)
        (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx.1) 2
  have hle2 : r ^ 2 * volume.real (K \ B) ≤ ∫ x in K \ B, ‖x‖ ^ 2 := by
    rw [← show ∫ _ in K \ B, r ^ 2 = r ^ 2 * volume.real (K \ B) by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const hKB_fin)
      (hsq.mono_set Set.sdiff_subset) (hKm.diff hBm) fun x hx ↦ ?_
    have hxr : r < ‖x‖ :=
      lt_of_not_ge (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx.2)
    exact pow_le_pow_left₀ hr hxr.le 2
  have hdisj1 : Disjoint (B ∩ K) (B \ K) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hdisj2 : Disjoint (K ∩ B) (K \ B) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hB_split : ∫ x in B, ‖x‖ ^ 2 = (∫ x in B ∩ K, ‖x‖ ^ 2) + ∫ x in B \ K, ‖x‖ ^ 2 := by
    rw [← setIntegral_union hdisj1 (hBm.diff hKm)
      (hBsq.mono_set Set.inter_subset_left) (hBsq.mono_set Set.sdiff_subset),
      Set.inter_union_sdiff]
  have hK_split : ∫ x in K, ‖x‖ ^ 2 = (∫ x in B ∩ K, ‖x‖ ^ 2) + ∫ x in K \ B, ‖x‖ ^ 2 := by
    rw [Set.inter_comm B K, ← setIntegral_union hdisj2 (hKm.diff hBm)
      (hsq.mono_set Set.inter_subset_left) (hsq.mono_set Set.sdiff_subset),
      Set.inter_union_sdiff]
  rw [hdiff_real] at hle1
  change ∫ x in B, ‖x‖ ^ 2 ≤ ∫ x in K, ‖x‖ ^ 2
  linarith

private lemma isIsotropic_closedBall_of_volume_one {r : ℝ} (hr : 0 < r)
    (hn : 0 < Module.finrank ℝ E)
    (hvol : volume.real (Metric.closedBall (0 : E) r) = 1) :
    Convex.IsIsotropic (Metric.closedBall (0 : E) r) := by
  let D : Set E := Metric.closedBall (0 : E) r
  have hbar : Convex.barycenter D = 0 := Convex.barycenter_eq_zero_of_neg_eq <| by
    ext x; simp [D, Metric.mem_closedBall, dist_zero_right]
  have hinv : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      ∫ x in D, ⟪x, u⟫_ℝ ^ 2 = ∫ x in D, ⟪x, v⟫_ℝ ^ 2 := by
    intro u v hu hv
    obtain ⟨U, hUu⟩ := exists_linearIsometryEquiv_map_unit hu hv
    have hUD : U '' D = D := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simpa [D, Metric.mem_closedBall, dist_zero_right] using hx
      · intro hy; exact ⟨U.symm y, by simpa [D, Metric.mem_closedBall, dist_zero_right] using hy,
          U.apply_symm_apply y⟩
    have hrestrict : Measure.map U (volume.restrict D) = volume.restrict D := by
      conv_rhs => rw [← hUD]
      ext s hs
      rw [Measure.map_apply U.continuous.measurable hs,
        Measure.restrict_apply (U.continuous.measurable hs), Measure.restrict_apply hs]
      have heq : U ⁻¹' s ∩ D = U ⁻¹' (s ∩ U '' D) := by ext x; simp [U.injective.mem_set_image]
      rw [heq, ← U.measurePreserving.measure_preimage
        (hs.inter (hUD.symm ▸ Metric.isClosed_closedBall.measurableSet)).nullMeasurableSet]
    have h1 : ∫ y in D, ⟪y, v⟫_ℝ ^ 2 = ∫ x in D, ⟪U x, v⟫_ℝ ^ 2 := by
      conv_lhs => rw [← hrestrict]
      exact U.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map _
    rw [h1]
    exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x _ ↦ by
      rw [← hUu, U.inner_map_map]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : E, ‖u₀‖ = 1 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  let c : ℝ := ∫ x in D, ⟪x, u₀⟫_ℝ ^ 2
  have hc_pos : 0 < c := by
    obtain ⟨hfin, hsq⟩ := integrableOn_norm_sq_of_isCompact (isCompact_closedBall (0 : E) r)
    have hvol0 : volume D ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hvol; exact zero_ne_one hvol
    have hmemLp := memLp_two_uniformBodyMeasure_of_isCompact (isCompact_closedBall (0 : E) r) hvol0
    have hint : (interior D).Nonempty :=
      ⟨0, mem_interior.mpr ⟨Metric.ball 0 r, Metric.ball_subset_closedBall,
        Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀; exact zero_ne_one hu₀
    have hcov_pos := Convex.inner_covarianceOp_self_pos hfin hsq hint hu₀_ne
    have hmc := MeasureTheory.measureCovarianceOp_uniformBodyMeasure
      (by linarith : 0 < volume.real D) hfin hbar hsq
    rw [← hmc, MeasureTheory.inner_measureCovarianceOp hmemLp u₀ u₀,
      Convex.integral_uniformBodyMeasure_eq, hvol, inv_one, one_smul] at hcov_pos
    simpa only [← sq] using hcov_pos
  refine Convex.isIsotropic_iff.mpr ⟨hvol, hbar, Real.sqrt c, Real.sqrt_pos.mpr hc_pos,
    fun θ hθ ↦ by rw [Real.sq_sqrt hc_pos.le, hinv θ u₀ hθ hu₀]⟩

/-- **Sharp Euclidean-ball lower bound for the isotropic constant**: in every positive-dimensional
real inner product space, every convex body `K` with nonempty interior satisfies
`L_{B₂ⁿ} ≤ L_K`. -/
theorem isotropicConstant_closedBall_le {K : ConvexBody E}
    (hn : 0 < Module.finrank ℝ E) (hint : (interior (K : Set E)).Nonempty) :
    (ConvexBody.closedBall (0 : E) 1 zero_le_one).isotropicConstant ≤ K.isotropicConstant := by
  obtain ⟨T, hTK⟩ := Convex.exists_affineEquiv_isIsotropic hn K.isCompact.isBounded hint
  let K₁ : Set E := T '' ((-Convex.barycenter (K : Set E)) +ᵥ (K : Set E))
  have hK₁_comp : IsCompact K₁ :=
    (K.isCompact.image (continuous_const_vadd _)).image T.toContinuousLinearEquiv.continuous
  obtain ⟨hK₁_fin, hK₁_sq⟩ := integrableOn_norm_sq_of_isCompact hK₁_comp
  have hK₁_L : Convex.isotropicConstant K₁ = K.isotropicConstant := by
    rw [isotropicConstant_def, Convex.isotropicConstant_image_linearEquiv,
      Convex.isotropicConstant_vadd]
  have hK₁_vol : volume.real K₁ = 1 := (Convex.isIsotropic_iff.mp hTK).1
  let B₁ : Set E := Metric.closedBall (0 : E) 1
  have hB₁_pos : 0 < volume.real B₁ :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩)
        (measure_mono Metric.ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  let r : ℝ := (volume.real B₁) ^ (-n⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hB₁_pos _
  let D : Set E := Metric.closedBall (0 : E) r
  have hD_smul : D = r • B₁ := by
    ext x
    simp only [D, B₁, Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', Metric.mem_closedBall,
      dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    rw [inv_mul_le_iff₀ hr_pos, mul_one]
  have hD_vol_real : volume.real D = 1 := by
    rw [hD_smul, Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hr_pos _)]
    change r ^ Module.finrank ℝ E * volume.real B₁ = 1
    rw [← Real.rpow_natCast r (Module.finrank ℝ E), show r = (volume.real B₁) ^ (-n⁻¹) from rfl,
      ← Real.rpow_mul hB₁_pos.le, show (Module.finrank ℝ E : ℝ) = n from rfl,
      show -n⁻¹ * n = -1 by field_simp [hn_pos.ne'], Real.rpow_neg_one,
      inv_mul_cancel₀ hB₁_pos.ne']
  have hD_fin : volume D ≠ ⊤ := (isCompact_closedBall (0 : E) r).measure_lt_top.ne
  have hvol_eq : volume K₁ = volume D := by
    rw [← ENNReal.ofReal_toReal hK₁_fin, ← ENNReal.ofReal_toReal hD_fin]
    change ENNReal.ofReal (volume.real K₁) = ENNReal.ofReal (volume.real D)
    rw [hK₁_vol, hD_vol_real]
  have hD_iso : Convex.IsIsotropic D := isIsotropic_closedBall_of_volume_one hr_pos hn hD_vol_real
  have hD_L : Convex.isotropicConstant D =
      (ConvexBody.closedBall (0 : E) 1 zero_le_one).isotropicConstant := by
    rw [isotropicConstant_def, ConvexBody.coe_closedBall, hD_smul,
      Convex.isotropicConstant_smul hr_pos.ne']
  have htrace_eq : ∀ {S : Set E} (hS : Convex.IsIsotropic S) (hScomp : IsCompact S),
      ∫ x in S, ‖x‖ ^ 2 = (Convex.isotropicConstant S) ^ 2 * n := by
    intro S hS hScomp
    obtain ⟨hSfin, hSsq⟩ := integrableOn_norm_sq_of_isCompact hScomp
    have hSvol : volume.real S = 1 := (Convex.isIsotropic_iff.mp hS).1
    have hSbar : Convex.barycenter S = 0 := (Convex.isIsotropic_iff.mp hS).2.1
    have hScov : Convex.covarianceOp S = (Convex.isotropicConstant S ^ 2) • LinearMap.id := by
      simpa [hSvol] using Convex.covarianceOp_eq_of_forall_inner_sq_eq hSfin hSsq hSbar
        (fun θ hθ ↦ hS.setIntegral_inner_sq_eq_isotropicConstant_sq hn hSfin hSsq hθ)
    have hvol0 : volume S ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hSvol; exact zero_ne_one hSvol
    have htr := MeasureTheory.trace_measureCovarianceOp
      (memLp_two_uniformBodyMeasure_of_isCompact hScomp hvol0)
    rw [MeasureTheory.measureCovarianceOp_uniformBodyMeasure (by linarith : 0 < volume.real S)
      hSfin hSbar hSsq, hScov, map_smul, LinearMap.trace_id, smul_eq_mul,
      Convex.integral_uniformBodyMeasure_eq, hSvol, inv_one, one_smul] at htr
    exact htr.symm
  have hle_int := setIntegral_norm_sq_closedBall_le hK₁_comp.isClosed.measurableSet hr_pos.le
    hvol_eq hK₁_fin hK₁_sq
  rw [htrace_eq hD_iso (isCompact_closedBall 0 r), htrace_eq hTK hK₁_comp, hD_L, hK₁_L] at hle_int
  have hsq_le := le_of_mul_le_mul_right hle_int hn_pos
  nlinarith [isotropicConstant_nonneg (ConvexBody.closedBall (0 : E) 1 zero_le_one),
    isotropicConstant_nonneg K]

end IsotropicConstant

/-! ### 3. Borell's Lemma, Sub-Exponential Tails, and Reverse Hölder Equivalence -/

section Borell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every log-concave probability measure satisfies the Prékopa–Leindler inequality for all
interpolation weights `θ ∈ [0, 1]`. -/
theorem isLogConcaveMeasure_hasPrekopaLeindler {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    μ.HasPrekopaLeindler θ := by
  obtain ⟨-, f, hf, hflc, hμf⟩ := (MeasureTheory.isLogConcaveMeasure_def μ).mp hμ
  rw [hμf]
  exact (TauCeti.hasPrekopaLeindler_volume E hθ₀ hθ₁).withDensity hθ₀ hθ₁ hf hflc

/-- **Borell's geometric tail lemma**: for any log-concave probability measure `μ` and measurable
symmetric convex set `A` with `θ = μ.real A > 1 / 2`, every dilation factor `t ≥ 1` satisfies
`μ.real (t • A)ᶜ ≤ θ * ((1 - θ) / θ) ^ ((t + 1) / 2)`. -/
theorem borell_measure_compl_smul_le {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) {A : Set E}
    (hA : MeasurableSet A) (hAc : Convex ℝ A) (hAs : ∀ x ∈ A, -x ∈ A)
    (hθ : 1 / 2 < μ.real A) {t : ℝ} (ht : 1 ≤ t) :
    μ.real (t • A)ᶜ ≤ μ.real A * ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2) := by
  have := hμ.isProbabilityMeasure
  have hθ_pos : 0 < μ.real A := by linarith
  have hθ_le : μ.real A ≤ 1 := probReal_le_one' A
  have hcompl_A : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
  rcases eq_or_lt_of_le ht with rfl | ht1
  · simp only [one_smul, hcompl_A]
    rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hθ_pos.ne']
  · let lam : ℝ := 2 / (t + 1)
    have ht1_pos : 0 < t + 1 := by linarith
    have ht_pos : 0 < t := by linarith
    have hlam_pos : 0 < lam := div_pos (by norm_num) ht1_pos
    have hlam_lt : lam < 1 := by dsimp only [lam]; rw [div_lt_one ht1_pos]; linarith
    have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
    let B : Set E := (t • A)ᶜ
    have hBm : MeasurableSet B := by
      have htA : t • A = (fun x : E ↦ t⁻¹ • x) ⁻¹' A := by
        ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne']
      dsimp only [B]; rw [htA]
      exact (hA.preimage (continuous_const_smul t⁻¹).measurable).compl
    have hincl : ∀ x ∈ A, ∀ y ∈ B, (1 - lam) • x + lam • y ∈ Aᶜ := by
      intro x hx y hy hz; apply hy
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne']
      let a : ℝ := (t + 1) / (2 * t); let b : ℝ := (t - 1) / (2 * t)
      have hw : a • ((1 - lam) • x + lam • y) + b • (-x) ∈ A :=
        hAc hz (hAs x hx) (div_nonneg (by linarith) (by linarith))
          (div_nonneg (by linarith) (by linarith))
          (by dsimp only [a, b]; field_simp [ht_pos.ne']; ring)
      have heq : a • ((1 - lam) • x + lam • y) + b • (-x) = t⁻¹ • y := by
        rw [smul_add, smul_smul, smul_smul, smul_neg, add_right_comm, ← sub_eq_add_neg, ← sub_smul]
        rw [show a * (1 - lam) - b = 0 by
          dsimp only [a, b, lam]; field_simp [ht_pos.ne', ht1_pos.ne']; ring,
          show a * lam = t⁻¹ by dsimp only [a, lam]; field_simp [ht_pos.ne', ht1_pos.ne'],
          zero_smul, zero_add]
      rwa [← heq]
    have hineq := ((MeasureTheory.Measure.hasPrekopaLeindler_def μ lam).mp
      (isLogConcaveMeasure_hasPrekopaLeindler hμ hlam_pos.le hlam_lt.le))
      (measurable_const.indicator hA : Measurable (A.indicator (1 : E → ℝ≥0∞)))
      (measurable_const.indicator hBm : Measurable (B.indicator (1 : E → ℝ≥0∞)))
      (measurable_const.indicator hA.compl : Measurable (Aᶜ.indicator (1 : E → ℝ≥0∞)))
      (fun x y ↦ by
        by_cases hx : x ∈ A
        · by_cases hy : y ∈ B
          · simp [hx, hy, hincl x hx y hy]
          · simp [hy, ENNReal.zero_rpow_of_pos hlam_pos]
        · simp [hx, ENNReal.zero_rpow_of_pos h1m_pos])
    change (∫⁻ x, A.indicator 1 x ∂μ) ^ (1 - lam) * (∫⁻ x, B.indicator 1 x ∂μ) ^ lam ≤
      ∫⁻ x, Aᶜ.indicator 1 x ∂μ at hineq
    rw [lintegral_indicator_one hA, lintegral_indicator_one hBm,
      lintegral_indicator_one hA.compl] at hineq
    have hreal : (μ.real A) ^ (1 - lam) * (μ.real B) ^ lam ≤ 1 - μ.real A := by
      have htoReal := ENNReal.toReal_mono (measure_ne_top μ Aᶜ) hineq
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal
      rw [← hcompl_A]
      simpa only [Measure.real] using htoReal
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hθ_pos.le _) (Real.rpow_nonneg measureReal_nonneg _))
      hreal (div_nonneg zero_le_one hlam_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hθ_pos.le _) (Real.rpow_nonneg measureReal_nonneg _),
      ← Real.rpow_mul hθ_pos.le, ← Real.rpow_mul measureReal_nonneg,
      mul_one_div_cancel hlam_pos.ne', Real.rpow_one, mul_one_div,
      show (1 - lam) / lam = (t + 1) / 2 - 1 by dsimp only [lam]; field_simp [ht1_pos.ne'],
      show 1 / lam = (t + 1) / 2 by dsimp only [lam]; field_simp [ht1_pos.ne']] at hpow
    have hle_div : μ.real B ≤ (1 - μ.real A) ^ ((t + 1) / 2) / (μ.real A) ^ ((t + 1) / 2 - 1) :=
      (le_div_iff₀' (Real.rpow_pos_of_pos hθ_pos _)).mpr hpow
    refine hle_div.trans_eq ?_
    rw [Real.rpow_sub hθ_pos, Real.rpow_one, div_div_eq_mul_div,
      Real.div_rpow (sub_nonneg.mpr hθ_le) hθ_pos.le]
    ring

private lemma borell_tail_abs_inner_le_of_measure_gt {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (v : E) {R : ℝ} (hR : 0 < R)
    (hgt : μ.real {x : E | R < |⟪x, v⟫_ℝ|} ≤ 1 / 4) (s : ℝ) :
    μ.real {x : E | s < |⟪x, v⟫_ℝ|} ≤ 2 * Real.exp (-s / (2 * R)) := by
  have := hμ.isProbabilityMeasure
  have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_cases hsR : s < R
  · have h1 : -1 / 2 ≤ -s / (2 * R) := by
      have h2 : s / (2 * R) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      rw [neg_div, neg_div]; linarith
    have hexp_half : 1 ≤ 2 * Real.exp (-1 / 2) := by
      have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      have hlt2 : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        one_le_div (Real.exp_pos _)]
      exact hlt2.le
    calc μ.real {x : E | s < |⟪x, v⟫_ℝ|}
        ≤ 1 := probReal_le_one' _
      _ ≤ 2 * Real.exp (-1 / 2) := hexp_half
      _ ≤ 2 * Real.exp (-s / (2 * R)) := by gcongr
  · push Not at hsR
    let A : Set E := {x : E | |⟪x, v⟫_ℝ| ≤ R}
    have hAm : MeasurableSet A :=
      (isClosed_le (continuous_id.inner continuous_const).abs continuous_const).measurableSet
    have hAc : Convex ℝ A := fun x hx y hy a b ha hb hab ↦ by
      simp only [A, Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
      calc |a * ⟪x, v⟫_ℝ + b * ⟪y, v⟫_ℝ|
          ≤ |a * ⟪x, v⟫_ℝ| + |b * ⟪y, v⟫_ℝ| := abs_add_le _ _
        _ = a * |⟪x, v⟫_ℝ| + b * |⟪y, v⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R + b * R := by gcongr
        _ = R := by rw [← add_mul, hab, one_mul]
    have hAs : ∀ x ∈ A, -x ∈ A := fun x hx ↦ by simpa [A, inner_neg_left, abs_neg] using hx
    have hθ_ge : 3 / 4 ≤ μ.real A := by
      have h := probReal_compl_eq_one_sub (μ := μ) hAm
      rw [show Aᶜ = {x : E | R < |⟪x, v⟫_ℝ|} by ext x; simp [A]] at h; linarith
    let t : ℝ := s / R
    have ht : 1 ≤ t := (one_le_div hR).mpr hsR
    have ht_pos : 0 < t := by linarith
    have htA_compl : (t • A)ᶜ = {x : E | s < |⟪x, v⟫_ℝ|} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', A,
        Set.mem_ofPred_eq, inner_smul_left, conj_trivial, abs_mul, abs_inv,
        abs_of_pos ht_pos, not_le]
      rw [lt_inv_mul_iff₀ ht_pos, show t * R = s by dsimp only [t]; exact div_mul_cancel₀ s hR.ne']
    have hborell := borell_measure_compl_smul_le hμ hAm hAc hAs (by linarith) ht
    rw [htA_compl] at hborell
    have hratio : (1 - μ.real A) / μ.real A ≤ Real.exp (-1) := by
      have h13 : (1 - μ.real A) / μ.real A ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact h13.trans (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) hexp1_lt3.le)
    have hratio_nn : 0 ≤ (1 - μ.real A) / μ.real A :=
      div_nonneg (sub_nonneg.mpr (probReal_le_one' A)) (by linarith)
    have hpow_le : ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2) ≤
        (Real.exp (-1)) ^ ((t + 1) / 2) :=
      Real.rpow_le_rpow hratio_nn hratio (by linarith)
    calc μ.real {x : E | s < |⟪x, v⟫_ℝ|}
        ≤ μ.real A * ((1 - μ.real A) / μ.real A) ^ ((t + 1) / 2) := hborell
      _ ≤ 1 * (Real.exp (-1)) ^ ((t + 1) / 2) :=
          mul_le_mul (probReal_le_one' A) hpow_le (Real.rpow_nonneg hratio_nn _) zero_le_one
      _ = Real.exp (-(t + 1) / 2) := by rw [one_mul, ← Real.exp_mul]; congr 1; ring
      _ ≤ Real.exp (-t / 2) := by gcongr; linarith
      _ ≤ 2 * Real.exp (-t / 2) := by linarith [Real.exp_pos (-t / 2)]
      _ = 2 * Real.exp (-s / (2 * R)) := by congr 2; dsimp only [t]; field_simp [hR.ne']

/-- **Borell $\psi_1$ tail bound from the $L^1$ norm**: for any log-concave probability measure
`μ` and direction `v` with `M₁ = ∫ x, |⟪x, v⟫_ℝ| ∂μ > 0`,
`μ.real {x | s < |⟪x, v⟫_ℝ|} ≤ 2 * exp (-s / (8 * M₁))` for all `s : ℝ`. -/
theorem borell_tail_abs_inner_le_of_l1 {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (v : E)
    (hM₁ : 0 < ∫ x, |⟪x, v⟫_ℝ| ∂μ) (s : ℝ) :
    μ.real {x : E | s < |⟪x, v⟫_ℝ|} ≤
      2 * Real.exp (-s / (8 * ∫ x, |⟪x, v⟫_ℝ| ∂μ)) := by
  have := hμ.isProbabilityMeasure
  let M₁ : ℝ := ∫ x, |⟪x, v⟫_ℝ| ∂μ
  have hM₁_ne : M₁ ≠ 0 := hM₁.ne'
  have hmarkov : μ.real {x : E | 4 * M₁ < |⟪x, v⟫_ℝ|} ≤ 1 / 4 := by
    have hsub : {x : E | 4 * M₁ < |⟪x, v⟫_ℝ|} ⊆ {x : E | 4 * M₁ ≤ |⟪x, v⟫_ℝ|} :=
      fun _ hx ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x : E ↦ abs_nonneg ⟪x, v⟫_ℝ)
      (integrable_abs_inner_of_memLp_two (hμ.memLp_id_nat 2) v) (4 * M₁)
    have hle : (4 * M₁) * μ.real {x : E | 4 * M₁ < |⟪x, v⟫_ℝ|} ≤ M₁ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by linarith)).trans hm
    calc μ.real {x : E | 4 * M₁ < |⟪x, v⟫_ℝ|}
        ≤ M₁ / (4 * M₁) := (le_div_iff₀' (by linarith)).mpr hle
      _ = 1 / 4 := by field_simp [hM₁_ne]
  simpa [show 2 * (4 * M₁) = 8 * M₁ by ring] using
    borell_tail_abs_inner_le_of_measure_gt hμ v (by linarith : 0 < 4 * M₁) hmarkov s

/-- **Borell $\psi_1$ tail bound from the $L^2$ norm**: for any log-concave probability measure
`μ` and direction `v` with `M₂ = √(∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ) > 0`,
`μ.real {x | s < |⟪x, v⟫_ℝ|} ≤ 2 * exp (-s / (4 * M₂))` for all `s : ℝ`. -/
theorem borell_tail_abs_inner_le_of_l2 {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (v : E)
    (hM₂ : 0 < Real.sqrt (∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ)) (s : ℝ) :
    μ.real {x : E | s < |⟪x, v⟫_ℝ|} ≤
      2 * Real.exp (-s / (4 * Real.sqrt (∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ))) := by
  have := hμ.isProbabilityMeasure
  let M₂ : ℝ := Real.sqrt (∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ)
  have hM₂_ne : M₂ ≠ 0 := hM₂.ne'
  have hM₂_sq : M₂ ^ 2 = ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hmarkov : μ.real {x : E | 2 * M₂ < |⟪x, v⟫_ℝ|} ≤ 1 / 4 := by
    have hsub : {x : E | 2 * M₂ < |⟪x, v⟫_ℝ|} ⊆ {x : E | (2 * M₂) ^ 2 ≤ ⟪x, v⟫_ℝ ^ 2} :=
      fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        calc (2 * M₂) ^ 2 ≤ |⟪x, v⟫_ℝ| ^ 2 := by gcongr
          _ = ⟪x, v⟫_ℝ ^ 2 := sq_abs _
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x : E ↦ sq_nonneg ⟪x, v⟫_ℝ)
      (integrable_inner_sq_of_memLp_two (hμ.memLp_id_nat 2) v) ((2 * M₂) ^ 2)
    have hle : (2 * M₂) ^ 2 * μ.real {x : E | 2 * M₂ < |⟪x, v⟫_ℝ|} ≤ M₂ ^ 2 :=
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans hm).trans_eq
        hM₂_sq.symm
    calc μ.real {x : E | 2 * M₂ < |⟪x, v⟫_ℝ|}
        ≤ M₂ ^ 2 / (2 * M₂) ^ 2 := (le_div_iff₀' (sq_pos_of_pos (by linarith))).mpr hle
      _ = 1 / 4 := by field_simp [hM₂_ne]; ring
  simpa [show 2 * (2 * M₂) = 4 * M₂ by ring] using
    borell_tail_abs_inner_le_of_measure_gt hμ v (by linarith : 0 < 2 * M₂) hmarkov s

/-- **Borell $\psi_1$ tail bound for an isotropic log-concave measure**: for every unit vector
`v` and `s : ℝ`, `μ.real {x | s < |⟪x, v⟫_ℝ|} ≤ 2 * exp (-s / (4 * L))`. -/
theorem borell_tail_abs_inner_le_of_isIsotropicMeasure {μ : Measure E} {L : ℝ}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (hiso : IsIsotropicMeasure μ L)
    {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    μ.real {x : E | s < |⟪x, v⟫_ℝ|} ≤ 2 * Real.exp (-s / (4 * L)) := by
  have hM₂ : Real.sqrt (∫ x, ⟪x, v⟫_ℝ ^ 2 ∂μ) = L := by
    rw [hiso.integral_inner_sq v, hv, one_pow, mul_one, Real.sqrt_sq hiso.pos.le]
  simpa only [hM₂] using borell_tail_abs_inner_le_of_l2 hμ v (hM₂.symm ▸ hiso.pos) s

/-- **Borell $\psi_1$ Orlicz exponential-moment bound**: for any log-concave probability measure
`μ` and direction `v` with `M₁ = ∫ x, |⟪x, v⟫_ℝ| ∂μ > 0`, the function
`x ↦ exp (|⟪x, v⟫_ℝ| / (24 * M₁))` is integrable with integral at most `2`. -/
theorem borell_integral_exp_abs_inner_le {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (v : E)
    (hM₁ : 0 < ∫ x, |⟪x, v⟫_ℝ| ∂μ) :
    Integrable (fun x : E ↦ Real.exp (|⟪x, v⟫_ℝ| / (24 * ∫ x, |⟪x, v⟫_ℝ| ∂μ))) μ ∧
    ∫ x, Real.exp (|⟪x, v⟫_ℝ| / (24 * ∫ x, |⟪x, v⟫_ℝ| ∂μ)) ∂μ ≤ 2 := by
  have := hμ.isProbabilityMeasure
  let M₁ : ℝ := ∫ x, |⟪x, v⟫_ℝ| ∂μ
  let α : ℝ := (24 * M₁)⁻¹
  have hα : 0 < α := inv_pos.mpr (by linarith)
  have hfun_eq : (fun x : E ↦ Real.exp (|⟪x, v⟫_ℝ| / (24 * M₁))) =
      fun x : E ↦ Real.exp (α * |⟪x, v⟫_ℝ|) := by ext x; simp [α, div_eq_inv_mul]
  rw [hfun_eq]
  let g' : ℝ → ℝ := fun t ↦ α * Real.exp (α * t)
  have hg'_cont : Continuous g' :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hftc : ∀ y : ℝ, ∫ t in (0 : ℝ)..y, g' t = Real.exp (α * y) - 1 := fun y ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun s : ℝ ↦ Real.exp (α * s)) (g' t) t :=
      fun t _ ↦ by simpa [g', mul_comm] using ((hasDerivAt_id t).const_mul α).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg'_cont.intervalIntegrable 0 y),
      mul_zero, Real.exp_zero]
  have hlayer := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul μ
    (ae_of_all _ fun x : E ↦ abs_nonneg ⟪x, v⟫_ℝ)
    (continuous_id.inner continuous_const).abs.measurable.aemeasurable
    (fun t _ ↦ hg'_cont.intervalIntegrable 0 t)
    (ae_of_all _ fun t ↦ mul_nonneg hα.le (Real.exp_pos _).le)
  simp_rw [hftc] at hlayer
  have hle_lint : ∫⁻ x, ENNReal.ofReal (Real.exp (α * |⟪x, v⟫_ℝ|) - 1) ∂μ ≤ 1 := by
    rw [hlayer]
    have hmono : ∀ t ∈ Set.Ioi (0 : ℝ),
        μ {x : E | t < |⟪x, v⟫_ℝ|} * ENNReal.ofReal (g' t) ≤
        ENNReal.ofReal (2 * α * Real.exp (-(2 * α) * t)) := fun t _ ↦ by
      have hμ_le : μ {x : E | t < |⟪x, v⟫_ℝ|} ≤
          ENNReal.ofReal (2 * Real.exp (-t / (8 * M₁))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal (borell_tail_abs_inner_le_of_l1 hμ v hM₁ t)
      calc μ {x : E | t < |⟪x, v⟫_ℝ|} * ENNReal.ofReal (g' t)
          ≤ ENNReal.ofReal (2 * Real.exp (-t / (8 * M₁))) * ENNReal.ofReal (g' t) := by gcongr
        _ = ENNReal.ofReal (2 * Real.exp (-t / (8 * M₁)) * (α * Real.exp (α * t))) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.exp_pos _).le)]
        _ = ENNReal.ofReal (2 * α * Real.exp (-(2 * α) * t)) := by
            congr 1
            have hexp : Real.exp (-t / (8 * M₁)) * Real.exp (α * t) =
                Real.exp (-(2 * α) * t) := by
              rw [← Real.exp_add]; congr 1; dsimp only [α]; field_simp [hM₁.ne']; ring
            calc 2 * Real.exp (-t / (8 * M₁)) * (α * Real.exp (α * t))
                = 2 * α * (Real.exp (-t / (8 * M₁)) * Real.exp (α * t)) := by ring
              _ = 2 * α * Real.exp (-(2 * α) * t) := by rw [hexp]
    have hint_exp : ∫ t in Set.Ioi (0 : ℝ), 2 * α * Real.exp (-(2 * α) * t) = 1 := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2 * α) < 0) 0]
      simp [mul_zero, Real.exp_zero]; field_simp [hα.ne']
    have hint_int : IntegrableOn (fun t : ℝ ↦ 2 * α * Real.exp (-(2 * α) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(2 * α) < 0) 0).const_mul (2 * α)
    calc ∫⁻ t in Set.Ioi (0 : ℝ), μ {x : E | t < |⟪x, v⟫_ℝ|} * ENNReal.ofReal (g' t)
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * α * Real.exp (-(2 * α) * t)) :=
          setLIntegral_mono' measurableSet_Ioi hmono
      _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), 2 * α * Real.exp (-(2 * α) * t)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_int
            (ae_of_all _ fun _ ↦ mul_nonneg (by linarith) (Real.exp_pos _).le)).symm
      _ = 1 := by rw [hint_exp, ENNReal.ofReal_one]
  have hlint_exp : ∫⁻ x, ENNReal.ofReal (Real.exp (α * |⟪x, v⟫_ℝ|)) ∂μ ≤ 2 := by
    have hsplit : ∀ x : E, ENNReal.ofReal (Real.exp (α * |⟪x, v⟫_ℝ|)) =
        ENNReal.ofReal (Real.exp (α * |⟪x, v⟫_ℝ|) - 1) + 1 := fun x ↦ by
      have hgnn : 0 ≤ Real.exp (α * |⟪x, v⟫_ℝ|) - 1 := by
        linarith [Real.one_le_exp (mul_nonneg hα.le (abs_nonneg ⟪x, v⟫_ℝ))]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hgnn zero_le_one, sub_add_cancel]
    simp_rw [hsplit]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    calc (∫⁻ x, ENNReal.ofReal (Real.exp (α * |⟪x, v⟫_ℝ|) - 1) ∂μ) + 1 ≤ 1 + 1 := by gcongr
      _ = 2 := by norm_num
  have hcont : Continuous (fun x : E ↦ Real.exp (α * |⟪x, v⟫_ℝ|)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.inner continuous_const).abs)
  refine ⟨⟨hcont.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral]
    have heq : (fun x : E ↦ ‖Real.exp (α * |⟪x, v⟫_ℝ|)‖ₑ) =
        fun x : E ↦ ENNReal.ofReal (Real.exp (α * |⟪x, v⟫_ℝ|)) := by
      ext x; rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq]; exact lt_of_le_of_lt hlint_exp (by norm_num)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hcont.aestronglyMeasurable]
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hlint_exp

private lemma rpow_le_const_mul_exp {u p : ℝ} (hu : 0 ≤ u) (hp : 1 ≤ p) :
    u ^ p ≤ (p / Real.exp 1) ^ p * Real.exp u := by
  have hp_pos : 0 < p := by linarith
  have h1 : u / p ≤ Real.exp (u / p - 1) := by
    simpa [sub_add_cancel] using Real.add_one_le_exp (u / p - 1)
  have h2 : (u / p) ^ p ≤ Real.exp (u - p) :=
    (Real.rpow_le_rpow (div_nonneg hu hp_pos.le) h1 hp_pos.le).trans_eq <| by
      rw [← Real.exp_mul]; congr 1; field_simp [hp_pos.ne']
  rw [Real.div_rpow hu hp_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hp_pos p)] at h2
  refine h2.trans_eq ?_
  rw [Real.div_rpow hp_pos.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul, Real.exp_sub]; ring

private lemma integrable_abs_inner_rpow {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (v : E) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x : E ↦ |⟪x, v⟫_ℝ| ^ p) μ := by
  have := hμ.isProbabilityMeasure
  let M₁ : ℝ := ∫ x, |⟪x, v⟫_ℝ| ∂μ
  rcases eq_or_lt_of_le (integral_nonneg fun _ ↦ abs_nonneg ⟪_, v⟫_ℝ : 0 ≤ M₁) with h0 | hpos
  · have hae : (fun x : E ↦ |⟪x, v⟫_ℝ|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_abs_inner_of_memLp_two (hμ.memLp_id_nat 2) v)).mp h0.symm
    refine (integrable_zero E ℝ μ).congr ?_
    filter_upwards [hae] with x hx
    simp [hx, Real.zero_rpow (by linarith : p ≠ 0)]
  · obtain ⟨hexp, -⟩ := borell_integral_exp_abs_inner_le hμ v hpos
    have hC_pos : 0 < 24 * M₁ := by linarith
    refine (hexp.const_mul ((24 * M₁) ^ p * (p / Real.exp 1) ^ p)).mono'
      ((continuous_id.inner continuous_const).abs.rpow_const
        (fun _ ↦ Or.inr (by linarith))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hpt := rpow_le_const_mul_exp (div_nonneg (abs_nonneg ⟪x, v⟫_ℝ) hC_pos.le) hp
    rw [Real.div_rpow (abs_nonneg _) hC_pos.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hC_pos p)] at hpt
    linarith [mul_comm ((24 * M₁) ^ p) ((p / Real.exp 1) ^ p *
      Real.exp (|⟪x, v⟫_ℝ| / (24 * M₁))),
      mul_assoc ((24 * M₁) ^ p) ((p / Real.exp 1) ^ p) (Real.exp (|⟪x, v⟫_ℝ| / (24 * M₁)))]

private lemma integral_abs_inner_le_rpow_integral_rpow {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (v : E) {q : ℝ} (hq : 1 ≤ q) :
    ∫ x, |⟪x, v⟫_ℝ| ∂μ ≤ (∫ x, |⟪x, v⟫_ℝ| ^ q ∂μ) ^ (1 / q) := by
  have := hμ.isProbabilityMeasure
  have hq_pos : 0 < q := by linarith
  have hint_q := integrable_abs_inner_rpow hμ v hq
  have hint_1 := integrable_abs_inner_of_memLp_two (hμ.memLp_id_nat 2) v
  let B : ℝ := (∫ x, |⟪x, v⟫_ℝ| ^ q ∂μ) ^ (1 / q)
  have hIq_nn : 0 ≤ ∫ x, |⟪x, v⟫_ℝ| ^ q ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le hIq_nn with hIq0 | hIq_pos
  · have hae : (fun x : E ↦ |⟪x, v⟫_ℝ| ^ q) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_q).mp hIq0.symm
    have hae1 : (fun x : E ↦ |⟪x, v⟫_ℝ|) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae] with x hx
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) q).ne' hx
    rw [integral_congr_ae hae1, integral_zero]; exact Real.rpow_nonneg hIq_nn _
  · have hB_pos : 0 < B := Real.rpow_pos_of_pos hIq_pos _
    have hBq : B ^ q = ∫ x, |⟪x, v⟫_ℝ| ^ q ∂μ := by
      dsimp only [B]; rw [← Real.rpow_mul hIq_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hpt : ∀ x : E, |⟪x, v⟫_ℝ| / B ≤ (1 - 1 / q) + (1 / q) * (|⟪x, v⟫_ℝ| / B) ^ q := by
      intro x
      have hgm := Real.geom_mean_le_arith_mean2_weighted
        (sub_nonneg.mpr ((div_le_one hq_pos).mpr hq)) (div_nonneg zero_le_one hq_pos.le)
        zero_le_one (Real.rpow_nonneg (div_nonneg (abs_nonneg ⟪x, v⟫_ℝ) hB_pos.le) q)
        (sub_add_cancel 1 (1 / q))
      rwa [Real.one_rpow, one_mul, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hB_pos.le),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one, mul_one] at hgm
    have hpow_eq : ∀ x : E, (|⟪x, v⟫_ℝ| / B) ^ q = (B ^ q)⁻¹ * |⟪x, v⟫_ℝ| ^ q := fun x ↦ by
      rw [Real.div_rpow (abs_nonneg _) hB_pos.le, div_eq_inv_mul]
    have hrhs_int : Integrable (fun x : E ↦ (1 - 1 / q) + (1 / q) * (|⟪x, v⟫_ℝ| / B) ^ q) μ := by
      simp_rw [hpow_eq]; exact (integrable_const _).add ((hint_q.const_mul _).const_mul _)
    have hint_le := integral_mono (hint_1.div_const B) hrhs_int hpt
    rw [integral_div B _] at hint_le
    have hrhs : ∫ x, ((1 - 1 / q) + (1 / q) * (|⟪x, v⟫_ℝ| / B) ^ q) ∂μ = 1 := by
      simp_rw [hpow_eq]
      rw [integral_add (integrable_const _) ((hint_q.const_mul _).const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_const_mul, ← hBq,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hB_pos q).ne', mul_one, sub_add_cancel]
    rw [hrhs, div_le_one hB_pos] at hint_le; exact hint_le

/-- **Borell reverse Hölder inequality ($L^p$ vs. $L^1$)**: for any log-concave probability
measure `μ`, direction `v`, and exponent `p ≥ 1`,
`(∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p) ≤ 32 * p * ∫ x, |⟪x, v⟫_ℝ| ∂μ`. -/
theorem borell_rpow_integral_abs_inner_rpow_le_l1 {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (v : E) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p) ≤ 32 * p * ∫ x, |⟪x, v⟫_ℝ| ∂μ := by
  have := hμ.isProbabilityMeasure
  have hp_pos : 0 < p := by linarith
  let M₁ : ℝ := ∫ x, |⟪x, v⟫_ℝ| ∂μ
  rcases eq_or_lt_of_le (integral_nonneg fun _ ↦ abs_nonneg ⟪_, v⟫_ℝ : 0 ≤ M₁) with h0 | hpos
  · have hae : (fun x : E ↦ |⟪x, v⟫_ℝ|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_abs_inner_of_memLp_two (hμ.memLp_id_nat 2) v)).mp h0.symm
    have hae_pow : (fun x : E ↦ |⟪x, v⟫_ℝ| ^ p) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae] with x hx; simp [hx, Real.zero_rpow hp_pos.ne']
    rw [integral_congr_ae hae_pow, integral_zero,
      Real.zero_rpow (div_ne_zero one_ne_zero hp_pos.ne')]
    have hM₁_zero : M₁ = 0 := h0.symm
    change 0 ≤ 32 * p * M₁; rw [hM₁_zero, mul_zero]
  · obtain ⟨hexp_int, hexp_le⟩ := borell_integral_exp_abs_inner_le hμ v hpos
    have hC_pos : 0 < 24 * M₁ := by linarith
    have hpt : ∀ x : E, |⟪x, v⟫_ℝ| ^ p ≤
        (24 * M₁ * p / Real.exp 1) ^ p * Real.exp (|⟪x, v⟫_ℝ| / (24 * M₁)) := fun x ↦ by
      have h1 := rpow_le_const_mul_exp (div_nonneg (abs_nonneg ⟪x, v⟫_ℝ) hC_pos.le) hp
      rw [Real.div_rpow (abs_nonneg _) hC_pos.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hC_pos p)] at h1
      refine h1.trans_eq ?_
      rw [← mul_right_comm, ← Real.mul_rpow (div_nonneg hp_pos.le (Real.exp_pos 1).le) hC_pos.le]
      congr 2; ring
    have hint_le : ∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ ≤ (24 * M₁ * p / Real.exp 1) ^ p * 2 :=
      (integral_mono (integrable_abs_inner_rpow hμ v hp) (hexp_int.const_mul _) hpt).trans <| by
        rw [integral_const_mul]; gcongr
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
    have hbase_le : 24 * M₁ * p / Real.exp 1 * 2 ≤ 32 * p * M₁ := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [mul_comm _ (2 : ℝ), ← mul_div_assoc, div_le_iff₀ (Real.exp_pos 1)]
      nlinarith [mul_pos hpos hp_pos]
    have hpow_le : ∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ ≤ (32 * p * M₁) ^ p := by
      calc ∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ
          ≤ (24 * M₁ * p / Real.exp 1) ^ p * 2 := hint_le
        _ ≤ (24 * M₁ * p / Real.exp 1) ^ p * (2 : ℝ) ^ p := by gcongr
        _ = (24 * M₁ * p / Real.exp 1 * 2) ^ p :=
            (Real.mul_rpow (div_nonneg (by positivity) (Real.exp_pos 1).le) zero_le_two).symm
        _ ≤ (32 * p * M₁) ^ p := Real.rpow_le_rpow (by positivity) hbase_le hp_pos.le
    calc (∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p)
        ≤ ((32 * p * M₁) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpow_le
            (div_nonneg zero_le_one hp_pos.le)
      _ = 32 * p * M₁ := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Borell reverse Hölder / $L^p$--$L^q$ moment equivalence**: for any log-concave probability
measure `μ`, direction `v`, and exponents `1 ≤ q ≤ p`,
`(∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p) ≤ 32 * p * (∫ x, |⟪x, v⟫_ℝ| ^ q ∂μ) ^ (1 / q)`. -/
theorem borell_rpow_integral_abs_inner_rpow_le {μ : Measure E}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (v : E) {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p) ≤ 32 * p * (∫ x, |⟪x, v⟫_ℝ| ^ q ∂μ) ^ (1 / q) :=
  (borell_rpow_integral_abs_inner_rpow_le_l1 hμ v (hq.trans hqp)).trans <|
    mul_le_mul_of_nonneg_left (integral_abs_inner_le_rpow_integral_rpow hμ v hq) (by linarith)

/-- **Moment equivalence for isotropic log-concave measures**: if `μ` is log-concave and
centered isotropic with parameter `L`, then for every unit vector `v` and every `p ≥ 1`,
`(∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p) ≤ 32 * p * L`. -/
theorem borell_moment_equiv_of_isIsotropicMeasure {μ : Measure E} {L : ℝ}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (hiso : IsIsotropicMeasure μ L)
    {v : E} (hv : ‖v‖ = 1) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p) ≤ 32 * p * L := by
  have hl2 : (∫ x, |⟪x, v⟫_ℝ| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = L := by
    have heq : (fun x : E ↦ |⟪x, v⟫_ℝ| ^ (2 : ℝ)) = fun x : E ↦ ⟪x, v⟫_ℝ ^ 2 := by
      ext x; rw [Real.rpow_two, sq_abs]
    rw [heq, hiso.integral_inner_sq v, hv, one_pow, mul_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hiso.pos.le]
  calc (∫ x, |⟪x, v⟫_ℝ| ^ p ∂μ) ^ (1 / p)
      ≤ 32 * p * ∫ x, |⟪x, v⟫_ℝ| ∂μ := borell_rpow_integral_abs_inner_rpow_le_l1 hμ v hp
    _ ≤ 32 * p * (∫ x, |⟪x, v⟫_ℝ| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_abs_inner_le_rpow_integral_rpow hμ v (by norm_num))
          (by linarith)
    _ = 32 * p * L := by rw [hl2]

end Borell

/-! ### 4. Non-Vacuity Witnesses and Sharpness Checks -/

section Witnesses

/-- The standard Gaussian measure on any finite-dimensional real inner product space is centered
isotropic with parameter `1`. -/
theorem isIsotropicMeasure_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsIsotropicMeasure (ProbabilityTheory.stdGaussian E) 1 :=
  isIsotropicMeasure_one_iff_isProbIsotropicMeasure.mpr
    (MeasureTheory.isProbIsotropicMeasure_stdGaussian E)

/-- The uniform probability measure on `[-√3, √3]` is centered isotropic with parameter `1`. -/
theorem isIsotropicMeasure_uniformBodyMeasure_Icc :
    IsIsotropicMeasure (Convex.uniformBodyMeasure (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))) 1 := by
  rw [isIsotropicMeasure_one_iff_isProbIsotropicMeasure,
    MeasureTheory.isProbIsotropicMeasure_uniformBodyMeasure_iff
      ((continuous_norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)]
  exact Convex.isProbIsotropic_Icc_neg_sqrt_three_sqrt_three

/-- In one dimension, the unit Euclidean ball has isotropic constant `1 / √12`. -/
theorem isotropicConstant_closedBall_finOne :
    (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 zero_le_one).isotropicConstant =
      1 / Real.sqrt 12 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun x ↦ by
        change |x.ofLp 0| = ‖x‖
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs] }
  have hB : e '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = Set.Icc (-1 : ℝ) 1 := by
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩
      have hle : |e x| ≤ 1 := by
        rw [← Real.norm_eq_abs, e.norm_map]; simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact abs_le.mp hle
    · intro ht
      refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
      simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map, Real.norm_eq_abs, abs_le]
        using ht
  obtain ⟨hD_fin, hD_sq⟩ := integrableOn_norm_sq_of_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
  have hvol_eq : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    have hmeas : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) =
        volume (Set.Icc (-1 : ℝ) 1) := by
      rw [← e.measurePreserving.measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet, ← hB]
      congr 1; ext x; simp
    rw [Measure.real, hmeas, Real.volume_Icc]; norm_num
  have hbar : Convex.barycenter (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 :=
    Convex.barycenter_eq_zero_of_neg_eq <| by ext x; simp [Metric.mem_closedBall, dist_zero_right]
  have hinner_sq : ∀ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ = 1 →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ⟪x, θ⟫_ℝ ^ 2 = 2 / 3 := by
    intro θ hθ
    have hrestrict : Measure.map e
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) =
        volume.restrict (Set.Icc (-1 : ℝ) 1) := by
      conv_rhs => rw [← hB]
      ext s hs
      rw [Measure.map_apply e.continuous.measurable hs,
        Measure.restrict_apply (e.continuous.measurable hs), Measure.restrict_apply hs]
      have heq : e ⁻¹' s ∩ Metric.closedBall 0 1 = e ⁻¹' (s ∩ e '' Metric.closedBall 0 1) := by
        ext x; simp
      rw [heq, ← e.measurePreserving.measure_preimage
        (hs.inter (hB.symm ▸ isClosed_Icc.measurableSet)).nullMeasurableSet]
    have h1 : ∫ y in Set.Icc (-1 : ℝ) 1, ⟪y, e θ⟫_ℝ ^ 2 =
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ⟪e x, e θ⟫_ℝ ^ 2 := by
      conv_lhs => rw [← hrestrict]
      exact e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map _
    have h2 : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ⟪x, θ⟫_ℝ ^ 2 =
        ∫ y in Set.Icc (-1 : ℝ) 1, ⟪y, e θ⟫_ℝ ^ 2 := by
      rw [h1]
      exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x _ ↦ by
        rw [e.inner_map_map]
    rw [h2]
    have heθ : (e θ) ^ 2 = 1 := by
      have : |e θ| = 1 := by rw [← Real.norm_eq_abs, e.norm_map]; exact hθ
      nlinarith [sq_abs (e θ)]
    have hfun : (fun y : ℝ ↦ ⟪y, e θ⟫_ℝ ^ 2) = fun y : ℝ ↦ y ^ 2 := by
      ext y; simp only [RCLike.inner_apply, conj_trivial]; ring_nf; rw [heθ, one_mul]
    rw [hfun, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
    norm_num
  have hn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  have hsq_eq := Convex.isotropicConstant_sq_of_forall_inner_sq_eq hn (by linarith) hD_fin hD_sq
    hbar (by norm_num : (0 : ℝ) ≤ 2 / 3) hinner_sq
  rw [hvol_eq, finrank_euclideanSpace_fin] at hsq_eq
  let B : ConvexBody (EuclideanSpace ℝ (Fin 1)) := ConvexBody.closedBall 0 1 zero_le_one
  have hsq : B.isotropicConstant ^ 2 = (1 / Real.sqrt 12) ^ 2 := by
    rw [isotropicConstant_def, ConvexBody.coe_closedBall, hsq_eq]
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  nlinarith [isotropicConstant_nonneg B, show (0 : ℝ) ≤ 1 / Real.sqrt 12 by positivity]

/-- Non-example: the Dirac point mass at `0` on `ℝ` is not isotropic. -/
theorem not_isIsotropicMeasure_dirac :
    ¬ IsIsotropicMeasure (Measure.dirac (0 : ℝ)) 1 := by
  intro h
  have h1 := h.integral_inner_sq (1 : ℝ)
  simp at h1

end Witnesses

end ConvexBody
