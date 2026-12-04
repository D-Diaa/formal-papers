/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.MeasureCauchyTransform.Basic
public import PaperLib.Analysis.Complex.MeasureCauchyTransform.LocalInverse
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.Complex.MeasureCauchyTransform.MacGregor
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Univalence Radius and Koebe Image Inclusion for Measure Cauchy Transforms

This module applies MacGregor's univalence theorem and Koebe's one-quarter theorem to the
inverted Cauchy transform of compactly supported positive Borel measures on `ℂ`:

1. **Inversion at infinity and rescaled normalization**:
   `MeasureTheory.complexCauchyTransformInv` (`s ↦ C^μ(s⁻¹)` off `0`) is holomorphic on
   `{s : ℂ | r * ‖s‖ < 1}` with derivative `μ(ℂ)` at `0` and belongs to
   `Complex.IsUniformLocalHolomorphic`; `MeasureTheory.rescaledCauchy`
   (`z ↦ (R / μ(ℂ)) * C^μ(R / z)` off `0`) belongs to `Complex.IsNormalizedAnalytic` with
   `0 < (rescaledCauchy μ R z / z).re` on `Metric.ball (0 : ℂ) 1 \ {0}` for `0 ≤ r < R`.
2. **MacGregor univalence radius**:
   `MeasureTheory.injOn_complexCauchyTransform_of_subset_closedBall`: for `μ ≠ 0` with
   `μ.support ⊆ Metric.closedBall 0 r` (`0 ≤ r`), `complexCauchyTransform μ` is injective on
   `{z : ℂ | (Real.sqrt 2 + 1) * r < ‖z‖}`.
3. **Schlicht property and Koebe 1/4 image inclusions**:
   `MeasureTheory.isSchlicht_rescaledCauchy` (`Complex.IsSchlicht (rescaledCauchy μ R)` for
   `(Real.sqrt 2 + 1) * r < R`), Koebe 1/4 inner coverings and outer enclosures on
   `{R < ‖z‖}` and `{R ≤ ‖z‖}`, and holomorphy and derivative of `Function.invFunOn` on
   `Metric.ball (0 : ℂ) (μ.real Set.univ / (4 * R)) \ {0}`.
4. **Non-vacuity and sharpness witnesses**:
   `Measure.dirac 0`, `2⁻¹ • δ_{-1} + 2⁻¹ • δ_1`, `0` measure, and `δ_1 + δ_{-1}`.

## Main declarations

* `MeasureTheory.complexCauchyTransformInv`, `MeasureTheory.rescaledCauchy`
* `MeasureTheory.hasDerivAt_complexCauchyTransformInv_zero`,
  `MeasureTheory.differentiableOn_complexCauchyTransformInv`,
  `MeasureTheory.analyticOnNhd_complexCauchyTransformInv`,
  `MeasureTheory.isUniformLocalHolomorphic_complexCauchyTransformInv`,
  `MeasureTheory.isUniformLocalHolomorphic_inv_mul_complexCauchyTransformInv`
* `MeasureTheory.isNormalizedAnalytic_rescaledCauchy`,
  `MeasureTheory.re_rescaledCauchy_div_pos`,
  `MeasureTheory.injOn_complexCauchyTransform_of_subset_closedBall`,
  `MeasureTheory.isSchlicht_rescaledCauchy`
* `MeasureTheory.ball_sub_zero_subset_image_complexCauchyTransform`,
  `MeasureTheory.closedBall_sub_zero_subset_image_complexCauchyTransform`,
  `MeasureTheory.closedBall_subset_insert_zero_image_complexCauchyTransform`,
  `MeasureTheory.image_complexCauchyTransform_subset_closedBall`,
  `MeasureTheory.image_complexCauchyTransform_subset_closedBall_sdiff_zero`,
  `MeasureTheory.differentiableOn_invFunOn_complexCauchyTransform`,
  `MeasureTheory.hasDerivAt_invFunOn_complexCauchyTransform`
-/

@[expose] public section

noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Inverted and rescaled Cauchy transforms -/

section Definitions

/-- Inverted Cauchy transform of a Borel measure `μ` on `ℂ`, defined by `s ↦ C^μ(s⁻¹)` for
`s ≠ 0` and `0` at `s = 0`. -/
def complexCauchyTransformInv (μ : Measure ℂ) (s : ℂ) : ℂ :=
  if s = 0 then 0 else complexCauchyTransform μ s⁻¹

/-- Definitional unfolding of `complexCauchyTransformInv`. -/
theorem complexCauchyTransformInv_def (μ : Measure ℂ) (s : ℂ) :
    complexCauchyTransformInv μ s = if s = 0 then 0 else complexCauchyTransform μ s⁻¹ :=
  rfl

/-- `complexCauchyTransformInv μ` vanishes at `0`. -/
@[simp, grind =]
theorem complexCauchyTransformInv_zero_right (μ : Measure ℂ) :
    complexCauchyTransformInv μ 0 = 0 := by simp [complexCauchyTransformInv_def]

/-- Evaluation of `complexCauchyTransformInv μ` away from `0`. -/
theorem complexCauchyTransformInv_apply_of_ne_zero (μ : Measure ℂ) {s : ℂ} (hs : s ≠ 0) :
    complexCauchyTransformInv μ s = complexCauchyTransform μ s⁻¹ := by
  simp [complexCauchyTransformInv_def, hs]

/-- The inverted Cauchy transform of the zero measure vanishes identically. -/
@[simp, grind =]
theorem complexCauchyTransformInv_zero_left (s : ℂ) :
    complexCauchyTransformInv (0 : Measure ℂ) s = 0 := by simp [complexCauchyTransformInv_def]

/-- Scaling of `complexCauchyTransformInv` under `ℝ≥0∞`-scalar multiplication of measures. -/
@[simp, grind =]
theorem complexCauchyTransformInv_smul (c : ℝ≥0∞) (μ : Measure ℂ) (s : ℂ) :
    complexCauchyTransformInv (c • μ) s =
      (c.toReal : ℂ) * complexCauchyTransformInv μ s := by
  by_cases hs : s = 0 <;> simp [complexCauchyTransformInv_def, hs]

/-- Scaling of `complexCauchyTransformInv` under `ℝ≥0`-scalar multiplication of measures. -/
@[simp, grind =]
theorem complexCauchyTransformInv_smul_nnreal (c : ℝ≥0) (μ : Measure ℂ) (s : ℂ) :
    complexCauchyTransformInv (c • μ) s = (c : ℂ) * complexCauchyTransformInv μ s := by
  simpa using complexCauchyTransformInv_smul (c : ℝ≥0∞) μ s

/-- The inverted Cauchy transform of the Dirac point mass at `0` is the identity map. -/
@[simp, grind =]
theorem complexCauchyTransformInv_dirac_zero (s : ℂ) :
    complexCauchyTransformInv (Measure.dirac 0) s = s := by
  by_cases hs : s = 0 <;> simp [complexCauchyTransformInv_def, hs]

/-- Rescaled inverted Cauchy transform `z ↦ (R / μ(ℂ)) * C^μ(R / z)` for `z ≠ 0` and `0` at
`z = 0`, normalized so that `f(0) = 0` and `f'(0) = 1` when `μ ≠ 0` and `R ≠ 0`. -/
def rescaledCauchy (μ : Measure ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0
  else ((R : ℂ) / (μ.real Set.univ : ℂ)) * complexCauchyTransform μ ((R : ℂ) / z)

/-- Definitional unfolding of `rescaledCauchy`. -/
theorem rescaledCauchy_def (μ : Measure ℂ) (R : ℝ) (z : ℂ) :
    rescaledCauchy μ R z =
      if z = 0 then 0
      else ((R : ℂ) / (μ.real Set.univ : ℂ)) * complexCauchyTransform μ ((R : ℂ) / z) :=
  rfl

/-- `rescaledCauchy μ R` vanishes at `0`. -/
@[simp, grind =]
theorem rescaledCauchy_zero_right (μ : Measure ℂ) (R : ℝ) :
    rescaledCauchy μ R 0 = 0 := by simp [rescaledCauchy_def]

/-- Evaluation of `rescaledCauchy μ R` away from `0`. -/
theorem rescaledCauchy_apply_of_ne_zero (μ : Measure ℂ) (R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    rescaledCauchy μ R z =
      ((R : ℂ) / (μ.real Set.univ : ℂ)) * complexCauchyTransform μ ((R : ℂ) / z) := by
  simp [rescaledCauchy_def, hz]

/-- `rescaledCauchy` of the zero measure vanishes identically. -/
@[simp, grind =]
theorem rescaledCauchy_zero_left (R : ℝ) (z : ℂ) :
    rescaledCauchy (0 : Measure ℂ) R z = 0 := by simp [rescaledCauchy_def]

/-- Invariance of `rescaledCauchy` under nonzero finite `ℝ≥0∞`-scaling of a finite nonzero
measure. -/
theorem rescaledCauchy_smul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤)
    {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (R : ℝ) (z : ℂ) :
    rescaledCauchy (c • μ) R z = rescaledCauchy μ R z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hc_pos : (c.toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hc0 hc_top).ne'
    have hμ_pos : (μ.real Set.univ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (ENNReal.toReal_pos (Measure.measure_univ_pos.2 hμ).ne' (measure_ne_top μ Set.univ)).ne'
    have hreal :
        ((c • μ).real Set.univ : ℂ) = (c.toReal : ℂ) * (μ.real Set.univ : ℂ) := by
      rw [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]; push_cast; rfl
    rw [rescaledCauchy_apply_of_ne_zero _ _ hz, rescaledCauchy_apply_of_ne_zero _ _ hz,
      complexCauchyTransform_smul, hreal]
    field_simp [hc_pos, hμ_pos]

/-- Invariance of `rescaledCauchy` under nonzero `ℝ≥0`-scaling of a finite nonzero measure. -/
theorem rescaledCauchy_smul_nnreal {c : ℝ≥0} (hc0 : c ≠ 0)
    {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (R : ℝ) (z : ℂ) :
    rescaledCauchy (c • μ) R z = rescaledCauchy μ R z :=
  rescaledCauchy_smul (ENNReal.coe_ne_zero.2 hc0) ENNReal.coe_ne_top hμ R z

/-- Relation between `rescaledCauchy` and `complexCauchyTransformInv` for `R ≠ 0`. -/
theorem rescaledCauchy_eq_mul_complexCauchyTransformInv (μ : Measure ℂ) {R : ℝ} (hR : R ≠ 0)
    (z : ℂ) :
    rescaledCauchy μ R z =
      ((R : ℂ) / (μ.real Set.univ : ℂ)) * complexCauchyTransformInv μ (z / (R : ℂ)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    rw [rescaledCauchy_apply_of_ne_zero _ _ hz,
      complexCauchyTransformInv_apply_of_ne_zero _ (div_ne_zero hz hRC), inv_div]

/-- Simplified evaluation of `rescaledCauchy` for a probability measure away from `0`. -/
theorem rescaledCauchy_apply_of_isProbabilityMeasure (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    rescaledCauchy μ R z = (R : ℂ) * complexCauchyTransform μ ((R : ℂ) / z) := by
  simp [rescaledCauchy_apply_of_ne_zero _ _ hz]

/-- For `R ≠ 0`, `rescaledCauchy` of `Measure.dirac 0` is the identity map. -/
@[simp, grind =]
theorem rescaledCauchy_dirac_zero {R : ℝ} (hR : R ≠ 0) (z : ℂ) :
    rescaledCauchy (Measure.dirac 0) R z = z := by
  rw [rescaledCauchy_eq_mul_complexCauchyTransformInv _ hR, complexCauchyTransformInv_dirac_zero]
  simp only [probReal_univ, Complex.ofReal_one, div_one]
  exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hR)

end Definitions

/-! ### Holomorphy, derivative at `0`, and `IsUniformLocalHolomorphic` for inverse transform -/

section LocalHolomorphic

private lemma measure_real_univ_pos {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    0 < μ.real Set.univ :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.2 hμ).ne' (measure_ne_top μ Set.univ)

private lemma notMem_support_of_norm_gt {μ : Measure ℂ} {r : ℝ}
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) {z : ℂ} (hz : r < ‖z‖) :
    z ∉ μ.support := fun h ↦ hz.not_ge (mem_closedBall_zero_iff.1 (hsupp h))

/-- Complex derivative of `complexCauchyTransformInv μ` at `0`: for any compactly supported
finite measure `μ`, `deriv (complexCauchyTransformInv μ) 0 = (μ.real Set.univ : ℂ)`. -/
theorem hasDerivAt_complexCauchyTransformInv_zero {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) :
    HasDerivAt (complexCauchyTransformInv μ) (μ.real Set.univ : ℂ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim :
      Tendsto (fun s : ℂ ↦ s⁻¹ * complexCauchyTransform μ s⁻¹) (𝓝[≠] 0)
        (𝓝 (μ.real Set.univ : ℂ)) :=
    (tendsto_mul_complexCauchyTransform_cobounded μ hsupp).comp tendsto_inv₀_nhdsNE_zero
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, sub_zero, complexCauchyTransformInv_zero_right, sub_zero,
    complexCauchyTransformInv_apply_of_ne_zero _ hs, div_eq_inv_mul]

/-- Value of `deriv (complexCauchyTransformInv μ) 0` for a compactly supported finite measure. -/
theorem deriv_complexCauchyTransformInv_zero {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) :
    deriv (complexCauchyTransformInv μ) 0 = (μ.real Set.univ : ℂ) :=
  (hasDerivAt_complexCauchyTransformInv_zero hsupp).deriv

/-- Holomorphy of `complexCauchyTransformInv μ` on `{s : ℂ | r * ‖s‖ < 1}` when
`μ.support ⊆ Metric.closedBall 0 r`. -/
theorem differentiableOn_complexCauchyTransformInv {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r : ℝ} (hsupp : μ.support ⊆ Metric.closedBall 0 r) :
    DifferentiableOn ℂ (complexCauchyTransformInv μ) {s : ℂ | r * ‖s‖ < 1} := by
  have hopen : IsOpen {s : ℂ | r * ‖s‖ < 1} :=
    isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hcomp_supp : IsCompact μ.support :=
    (isCompact_closedBall 0 r).of_isClosed_subset Measure.isClosed_support hsupp
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hopen.mem_nhds (show (0 : ℂ) ∈ {s : ℂ | r * ‖s‖ < 1} by simp))]
  refine ⟨?_, (hasDerivAt_complexCauchyTransformInv_zero hcomp_supp).continuousAt⟩
  have hdiff_inv : DifferentiableOn ℂ (fun s : ℂ ↦ complexCauchyTransform μ s⁻¹)
      ({s : ℂ | r * ‖s‖ < 1} \ {0}) := by
    refine (differentiableOn_complexCauchyTransform μ).comp
      (differentiableOn_inv.mono fun _ hs ↦ hs.2) fun s hs ↦ ?_
    refine notMem_support_of_norm_gt hsupp ?_
    rw [norm_inv, inv_eq_one_div, lt_div_iff₀ (norm_pos_iff.mpr hs.2)]
    exact hs.1
  exact hdiff_inv.congr fun _ hs ↦ complexCauchyTransformInv_apply_of_ne_zero _ hs.2

/-- Analyticity on neighborhoods of `complexCauchyTransformInv μ` on `{s : ℂ | r * ‖s‖ < 1}`
when `μ.support ⊆ Metric.closedBall 0 r`. -/
theorem analyticOnNhd_complexCauchyTransformInv {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r : ℝ} (hsupp : μ.support ⊆ Metric.closedBall 0 r) :
    AnalyticOnNhd ℂ (complexCauchyTransformInv μ) {s : ℂ | r * ‖s‖ < 1} :=
  (analyticOnNhd_iff_differentiableOn
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const)).2
    (differentiableOn_complexCauchyTransformInv hsupp)

/-- Analyticity on neighborhoods of `complexCauchyTransformInv μ` on `Metric.closedBall 0 R⁻¹`
when `0 ≤ r < R` and `μ.support ⊆ Metric.closedBall 0 r`. -/
theorem analyticOnNhd_complexCauchyTransformInv_closedBall {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    AnalyticOnNhd ℂ (complexCauchyTransformInv μ) (Metric.closedBall 0 R⁻¹) :=
  (analyticOnNhd_complexCauchyTransformInv hsupp).mono fun _ hs ↦
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hs) hr0).trans_lt
      (by rw [← div_eq_mul_inv, div_lt_one (hr0.trans_lt hrR)]; exact hrR)

/-- Holomorphy of `complexCauchyTransformInv μ` on `Metric.ball (0 : ℂ) R⁻¹` when
`0 ≤ r < R` and `μ.support ⊆ Metric.closedBall 0 r`. -/
theorem differentiableOn_complexCauchyTransformInv_ball {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    DifferentiableOn ℂ (complexCauchyTransformInv μ) (Metric.ball 0 R⁻¹) :=
  (analyticOnNhd_complexCauchyTransformInv_closedBall hr0 hsupp hrR).differentiableOn.mono
    ball_subset_closedBall

/-- Exterior modulus upper bound `‖C^μ(z)‖ ≤ μ(ℂ) / (R - r)` for `R ≤ ‖z‖` when
`μ.support ⊆ Metric.closedBall 0 r` (`r < R`). -/
theorem norm_complexCauchyTransform_le_of_subset_closedBall {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r R : ℝ} (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R)
    {z : ℂ} (hz : R ≤ ‖z‖) :
    ‖complexCauchyTransform μ z‖ ≤ μ.real Set.univ / (R - r) := by
  have hRr_pos : 0 < R - r := sub_pos.2 hrR
  rw [complexCauchyTransform_eq_integral, div_eq_inv_mul]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [Measure.support_mem_ae] with y hy
  have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 (hsupp hy)
  have hzy_ge : R - r ≤ ‖z - y‖ :=
    (by linarith : R - r ≤ ‖z‖ - ‖y‖).trans (norm_sub_norm_le z y)
  rw [norm_inv]
  exact inv_anti₀ hRr_pos hzy_ge

/-- Uniform modulus upper bound `‖complexCauchyTransformInv μ s‖ ≤ μ(ℂ) / (R - r)` on
`Metric.closedBall (0 : ℂ) R⁻¹` when `0 ≤ r < R` and `μ.support ⊆ closedBall 0 r`. -/
theorem norm_complexCauchyTransformInv_le {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R)
    {s : ℂ} (hs : s ∈ Metric.closedBall (0 : ℂ) R⁻¹) :
    ‖complexCauchyTransformInv μ s‖ ≤ μ.real Set.univ / (R - r) := by
  have hR_pos : 0 < R := hr0.trans_lt hrR
  by_cases hs0 : s = 0
  · subst hs0
    rw [complexCauchyTransformInv_zero_right, norm_zero]
    exact div_nonneg measureReal_nonneg (sub_nonneg.2 hrR.le)
  · rw [complexCauchyTransformInv_apply_of_ne_zero _ hs0]
    have hinv_ge : R ≤ ‖s⁻¹‖ := by
      rw [norm_inv, inv_eq_one_div, le_div_iff₀ (norm_pos_iff.mpr hs0)]
      calc R * ‖s‖ ≤ R * R⁻¹ :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hs) hR_pos.le
        _ = 1 := mul_inv_cancel₀ hR_pos.ne'
    exact norm_complexCauchyTransform_le_of_subset_closedBall hsupp hrR hinv_ge

/-- Membership of `complexCauchyTransformInv μ` in `Complex.IsUniformLocalHolomorphic` on
`Metric.closedBall 0 R⁻¹` with bound `μ(ℂ) / (R - r)` and derivative `μ(ℂ)` at `0`. -/
theorem isUniformLocalHolomorphic_complexCauchyTransformInv {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hrR : r < R) :
    Complex.IsUniformLocalHolomorphic (complexCauchyTransformInv μ) R⁻¹
      (μ.real Set.univ / (R - r)) (μ.real Set.univ) := by
  have hcomp : IsCompact μ.support :=
    (isCompact_closedBall 0 r).of_isClosed_subset Measure.isClosed_support hsupp
  exact ⟨inv_pos.2 (hr0.trans_lt hrR), div_pos (measure_real_univ_pos hμ) (sub_pos.2 hrR),
    measure_real_univ_pos hμ, analyticOnNhd_complexCauchyTransformInv_closedBall hr0 hsupp hrR,
    fun _ hs ↦ norm_complexCauchyTransformInv_le hr0 hsupp hrR hs,
    complexCauchyTransformInv_zero_right μ, deriv_complexCauchyTransformInv_zero hcomp⟩

/-- Normalized `IsUniformLocalHolomorphic` membership of
`s ↦ (μ.real Set.univ : ℂ)⁻¹ * complexCauchyTransformInv μ s` with bound `(R - r)⁻¹` and
derivative `1` at `0`. -/
theorem isUniformLocalHolomorphic_inv_mul_complexCauchyTransformInv {μ : Measure ℂ}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    Complex.IsUniformLocalHolomorphic
      (fun s : ℂ ↦ (μ.real Set.univ : ℂ)⁻¹ * complexCauchyTransformInv μ s)
      R⁻¹ (R - r)⁻¹ 1 := by
  have hμ_pos : 0 < μ.real Set.univ := measure_real_univ_pos hμ
  have hcomp : IsCompact μ.support :=
    (isCompact_closedBall 0 r).of_isClosed_subset Measure.isClosed_support hsupp
  have hd0 : HasDerivAt
      (fun s : ℂ ↦ (μ.real Set.univ : ℂ)⁻¹ * complexCauchyTransformInv μ s) 1 0 := by
    simpa [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ_pos.ne')] using
      (hasDerivAt_complexCauchyTransformInv_zero hcomp).const_mul (μ.real Set.univ : ℂ)⁻¹
  refine ⟨inv_pos.2 (hr0.trans_lt hrR), inv_pos.2 (sub_pos.2 hrR), one_pos,
    analyticOnNhd_const.mul (analyticOnNhd_complexCauchyTransformInv_closedBall hr0 hsupp hrR),
    fun s hs ↦ ?_, by simp, by simpa using hd0.deriv⟩
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
  calc (μ.real Set.univ)⁻¹ * ‖complexCauchyTransformInv μ s‖
      ≤ (μ.real Set.univ)⁻¹ * (μ.real Set.univ / (R - r)) :=
        mul_le_mul_of_nonneg_left (norm_complexCauchyTransformInv_le hr0 hsupp hrR hs)
          (inv_nonneg.2 hμ_pos.le)
    _ = (R - r)⁻¹ := by field_simp [hμ_pos.ne']

/-- For a compactly supported probability measure `μ`, `complexCauchyTransformInv μ` belongs to
`Complex.IsUniformLocalHolomorphic` on `Metric.closedBall 0 R⁻¹` with bound `(R - r)⁻¹`
and derivative `1` at `0`. -/
theorem isUniformLocalHolomorphic_complexCauchyTransformInv_of_isProbabilityMeasure
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {r R : ℝ} (hr0 : 0 ≤ r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    Complex.IsUniformLocalHolomorphic (complexCauchyTransformInv μ) R⁻¹ (R - r)⁻¹ 1 := by
  simpa [probReal_univ] using isUniformLocalHolomorphic_complexCauchyTransformInv
    (IsProbabilityMeasure.ne_zero μ) hr0 hsupp hrR

end LocalHolomorphic

/-! ### MacGregor normalization and exterior univalence radius -/

section MacGregorUnivalence

/-- Holomorphy of `rescaledCauchy μ R` on `{z : ℂ | r * ‖z‖ < R}` when
`μ.support ⊆ Metric.closedBall 0 r` (`0 ≤ r < R`). -/
theorem differentiableOn_rescaledCauchy {μ : Measure ℂ} [IsFiniteMeasure μ] {r R : ℝ}
    (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    DifferentiableOn ℂ (rescaledCauchy μ R) {z : ℂ | r * ‖z‖ < R} := by
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hdiv_maps : Set.MapsTo (fun z : ℂ ↦ z / (R : ℂ))
      {z : ℂ | r * ‖z‖ < R} {s : ℂ | r * ‖s‖ < 1} := fun z hz ↦ by
    change r * ‖z / (R : ℂ)‖ < 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, mul_div_assoc',
      div_lt_one hR_pos]
    exact hz
  have hcomp : DifferentiableOn ℂ
      (fun z : ℂ ↦ ((R : ℂ) / (μ.real Set.univ : ℂ)) *
        complexCauchyTransformInv μ (z / (R : ℂ))) {z : ℂ | r * ‖z‖ < R} :=
    ((differentiableOn_complexCauchyTransformInv hsupp).comp
      (differentiableOn_id.div_const (R : ℂ)) hdiv_maps).const_mul _
  exact hcomp.congr fun z _ ↦ rescaledCauchy_eq_mul_complexCauchyTransformInv μ hR_pos.ne' z

/-- `rescaledCauchy μ R` has derivative `1` at `0` whenever `μ ≠ 0`, `IsCompact μ.support`, and
`R ≠ 0`. -/
theorem hasDerivAt_rescaledCauchy_zero {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hsupp : IsCompact μ.support) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (rescaledCauchy μ R) 1 0 := by
  have hμC : (μ.real Set.univ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (measure_real_univ_pos hμ).ne'
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hd_inv :
      HasDerivAt (complexCauchyTransformInv μ) (μ.real Set.univ : ℂ) ((0 : ℂ) / R) := by
    simpa using hasDerivAt_complexCauchyTransformInv_zero hsupp
  have hd_div : HasDerivAt (fun z : ℂ ↦ z / (R : ℂ)) (R : ℂ)⁻¹ (0 : ℂ) := by
    simpa [one_div] using (hasDerivAt_id (0 : ℂ)).div_const (R : ℂ)
  have hd_comp :=
    ((hd_inv.comp (0 : ℂ) hd_div).const_mul ((R : ℂ) / (μ.real Set.univ : ℂ)))
      |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ rescaledCauchy_eq_mul_complexCauchyTransformInv μ hR z)
  convert hd_comp using 1
  field_simp [hμC, hRC]

/-- `rescaledCauchy μ R` belongs to `Complex.IsNormalizedAnalytic` whenever `μ ≠ 0`,
`0 ≤ r < R`, and `μ.support ⊆ Metric.closedBall 0 r`. -/
theorem isNormalizedAnalytic_rescaledCauchy {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    Complex.IsNormalizedAnalytic (rescaledCauchy μ R) := by
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hcomp : IsCompact μ.support :=
    (isCompact_closedBall 0 r).of_isClosed_subset Measure.isClosed_support hsupp
  have hball_sub : Metric.ball (0 : ℂ) 1 ⊆ {z : ℂ | r * ‖z‖ < R} := fun z hz ↦
    (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hrR
  exact Complex.isNormalizedAnalytic_iff.2
    ⟨(differentiableOn_rescaledCauchy hr0 hsupp hrR).mono hball_sub,
      rescaledCauchy_zero_right μ R,
      (hasDerivAt_rescaledCauchy_zero hμ hcomp hR_pos.ne').deriv⟩

/-- Strict positivity of `((rescaledCauchy μ R z) / z).re` on `Metric.ball (0 : ℂ) 1 \ {0}`
whenever `μ ≠ 0`, `0 ≤ r < R`, and `μ.support ⊆ Metric.closedBall 0 r`. -/
theorem re_rescaledCauchy_div_pos {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    0 < (rescaledCauchy μ R z / z).re := by
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hμ_pos : 0 < μ.real Set.univ := measure_real_univ_pos hμ
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hRz_gt : r < ‖(R : ℂ) / z‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      lt_div_iff₀ (norm_pos_iff.mpr hz0)]
    exact (mul_le_of_le_one_right hr0 hz_lt.le).trans_lt hrR
  have hRz_notMem : (R : ℂ) / z ∉ μ.support := notMem_support_of_norm_gt hsupp hRz_gt
  have hint : Integrable (fun y : ℂ ↦ ((R : ℂ) / z) * ((R : ℂ) / z - y)⁻¹) μ :=
    (integrable_inv_sub_of_notMem_support hRz_notMem).const_mul ((R : ℂ) / z)
  have hdiv_eq : rescaledCauchy μ R z / z =
      (μ.real Set.univ : ℂ)⁻¹ * ∫ y, ((R : ℂ) / z) * ((R : ℂ) / z - y)⁻¹ ∂μ := by
    rw [rescaledCauchy_apply_of_ne_zero _ _ hz0, complexCauchyTransform_eq_integral,
      integral_const_mul ((R : ℂ) / z)]
    ring
  have h1rR_pos : 0 < 1 - r / R := by rw [sub_pos, div_lt_one hR_pos]; exact hrR
  have hc_pos : 0 < (1 - r / R) / (1 + r / R) ^ 2 := by positivity
  have hpoint : ∀ y ∈ μ.support,
      (1 - r / R) / (1 + r / R) ^ 2 ≤ (((R : ℂ) / z) * ((R : ℂ) / z - y)⁻¹).re := by
    intro y hy
    have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 (hsupp hy)
    have hzy_norm_le : ‖z * y / (R : ℂ)‖ ≤ r / R := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hyr (norm_nonneg z)).trans (mul_le_of_le_one_left hr0 hz_lt.le))
        hR_pos.le
    have h1sub_ne : 1 - z * y / (R : ℂ) ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (hzy_norm_le.trans_lt ((div_lt_one hR_pos).2 hrR))).ne_zero
    have hRzy_ne : (R : ℂ) / z - y ≠ 0 := sub_ne_zero.2 fun h ↦ hRz_notMem (h ▸ hy)
    have hid : ((R : ℂ) / z) * ((R : ℂ) / z - y)⁻¹ = (1 - z * y / (R : ℂ))⁻¹ := by
      field_simp [hz0, hRC, hRzy_ne]
    have hre_ge : 1 - r / R ≤ (1 - z * y / (R : ℂ)).re := by
      have hre : (z * y / (R : ℂ)).re ≤ r / R := (Complex.re_le_norm _).trans hzy_norm_le
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hnorm_le : ‖1 - z * y / (R : ℂ)‖ ≤ 1 + r / R :=
      (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
    have hnorm_pos : 0 < ‖1 - z * y / (R : ℂ)‖ := norm_pos_iff.mpr h1sub_ne
    rw [hid, Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_le_div₀ (h1rR_pos.le.trans hre_ge) hre_ge (sq_pos_of_pos hnorm_pos)
      (pow_le_pow_left₀ hnorm_pos.le hnorm_le 2)
  have hre_int : ((1 - r / R) / (1 + r / R) ^ 2) * μ.real Set.univ ≤
      (∫ y, ((R : ℂ) / z) * ((R : ℂ) / z - y)⁻¹ ∂μ).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    have hint_mono := integral_mono_ae (integrable_const _) hint.re
      (by filter_upwards [Measure.support_mem_ae] with y hy using hpoint y hy)
    simpa [integral_const, smul_eq_mul, mul_comm] using hint_mono
  rw [hdiv_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  refine hc_pos.trans_le ?_
  calc (1 - r / R) / (1 + r / R) ^ 2
      = (μ.real Set.univ)⁻¹ * (((1 - r / R) / (1 + r / R) ^ 2) * μ.real Set.univ) := by
        field_simp [hμ_pos.ne']
    _ ≤ (μ.real Set.univ)⁻¹ * (∫ y, ((R : ℂ) / z) * ((R : ℂ) / z - y)⁻¹ ∂μ).re :=
        mul_le_mul_of_nonneg_left hre_int (inv_nonneg.2 hμ_pos.le)

/-- Nonnegativity of `((rescaledCauchy μ R z) / z).re` on `Metric.ball (0 : ℂ) 1 \ {0}`
whenever `μ ≠ 0`, `0 ≤ r < R`, and `μ.support ⊆ Metric.closedBall 0 r`. -/
theorem re_rescaledCauchy_div_nonneg {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    0 ≤ (rescaledCauchy μ R z / z).re :=
  (re_rescaledCauchy_div_pos hμ hr0 hsupp hrR hz hz0).le

/-- Injectivity of `rescaledCauchy μ R` on `Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)` by
MacGregor's univalence theorem. -/
theorem injOn_rescaledCauchy_ball_sqrt_two_sub_one {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hrR : r < R) :
    Set.InjOn (rescaledCauchy μ R) (Metric.ball 0 (Real.sqrt 2 - 1)) :=
  (isNormalizedAnalytic_rescaledCauchy hμ hr0 hsupp hrR)
    |>.injOn_ball_sqrt_two_sub_one_of_re_div_nonneg
      fun _ hz hz0 ↦ re_rescaledCauchy_div_nonneg hμ hr0 hsupp hrR hz hz0

private lemma sqrt_two_add_one_mul_sub_one : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); linarith

private lemma sqrt_two_add_one_pos : (0 : ℝ) < Real.sqrt 2 + 1 := by positivity

private lemma div_mem_ball_sqrt_two_sub_one {R₀ : ℝ} (hR₀ : 0 < R₀) {z : ℂ}
    (hz : (Real.sqrt 2 + 1) * R₀ < ‖z‖) :
    (R₀ : ℂ) / z ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1) := by
  have hz_ne : z ≠ 0 := norm_pos_iff.1 ((mul_pos sqrt_two_add_one_pos hR₀).trans hz)
  have hsub_pos : 0 < Real.sqrt 2 - 1 := by
    nlinarith [sqrt_two_add_one_pos, sqrt_two_add_one_mul_sub_one]
  rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR₀.le,
    div_lt_iff₀ (norm_pos_iff.mpr hz_ne)]
  have h1 : R₀ < (Real.sqrt 2 - 1) * ‖z‖ := by
    calc R₀ = 1 * R₀ := (one_mul R₀).symm
      _ = (Real.sqrt 2 - 1) * ((Real.sqrt 2 + 1) * R₀) := by
        rw [← mul_assoc, mul_comm (Real.sqrt 2 - 1), sqrt_two_add_one_mul_sub_one]
      _ < (Real.sqrt 2 - 1) * ‖z‖ := mul_lt_mul_of_pos_left hz hsub_pos
  linarith [mul_comm (Real.sqrt 2 - 1) ‖z‖]

/-- **MacGregor Univalence Radius for Measure Cauchy Transforms.**
If `μ` is a nonzero finite Borel measure on `ℂ` with `μ.support ⊆ Metric.closedBall 0 r`
(`0 ≤ r`), then `complexCauchyTransform μ` is injective on
`{z : ℂ | (Real.sqrt 2 + 1) * r < ‖z‖}`. -/
theorem injOn_complexCauchyTransform_of_subset_closedBall {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r) :
    Set.InjOn (complexCauchyTransform μ) {z : ℂ | (Real.sqrt 2 + 1) * r < ‖z‖} := by
  intro z₁ hz₁ z₂ hz₂ heq
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hμC : (μ.real Set.univ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (measure_real_univ_pos hμ).ne'
    have hformula : ∀ {z : ℂ}, z ≠ 0 →
        complexCauchyTransform μ z = (μ.real Set.univ : ℂ) * z⁻¹ := fun {z} _ ↦ by
      have hae : ∀ᵐ y ∂μ, (z - y)⁻¹ = z⁻¹ := by
        filter_upwards [Measure.support_mem_ae] with y hy
        simp [show y = 0 by simpa using hsupp hy]
      rw [complexCauchyTransform_eq_integral, integral_congr_ae hae, integral_const,
        Complex.real_smul]
    rw [hformula (norm_pos_iff.1 (by simpa using hz₁)),
      hformula (norm_pos_iff.1 (by simpa using hz₂))] at heq
    exact inv_injective (mul_left_cancel₀ hμC heq)
  · set m : ℝ := min ‖z₁‖ ‖z₂‖
    have hm_gt : (Real.sqrt 2 + 1) * r < m :=
      lt_min (show (Real.sqrt 2 + 1) * r < ‖z₁‖ from hz₁) hz₂
    set R₀ : ℝ := (r + m / (Real.sqrt 2 + 1)) / 2 with hR₀_def
    have hm_div_gt : r < m / (Real.sqrt 2 + 1) :=
      (lt_div_iff₀ sqrt_two_add_one_pos).2 (by linarith)
    have hR₀_gt : r < R₀ := by linarith [hR₀_def]
    have hR₀_pos : 0 < R₀ := hr_pos.trans hR₀_gt
    have hm_gt_mul : (Real.sqrt 2 + 1) * R₀ < m := by
      rw [mul_comm, ← lt_div_iff₀ sqrt_two_add_one_pos]; linarith [hR₀_def]
    have hz₁_gt : (Real.sqrt 2 + 1) * R₀ < ‖z₁‖ := hm_gt_mul.trans_le (min_le_left _ _)
    have hz₂_gt : (Real.sqrt 2 + 1) * R₀ < ‖z₂‖ := hm_gt_mul.trans_le (min_le_right _ _)
    have hR₀C : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀_pos.ne'
    have hw₁_ne : (R₀ : ℂ) / z₁ ≠ 0 :=
      div_ne_zero hR₀C (norm_pos_iff.1 ((mul_pos sqrt_two_add_one_pos hR₀_pos).trans hz₁_gt))
    have hw₂_ne : (R₀ : ℂ) / z₂ ≠ 0 :=
      div_ne_zero hR₀C (norm_pos_iff.1 ((mul_pos sqrt_two_add_one_pos hR₀_pos).trans hz₂_gt))
    have hres_eq :
        rescaledCauchy μ R₀ ((R₀ : ℂ) / z₁) =
          rescaledCauchy μ R₀ ((R₀ : ℂ) / z₂) := by
      rw [rescaledCauchy_apply_of_ne_zero _ _ hw₁_ne,
        rescaledCauchy_apply_of_ne_zero _ _ hw₂_ne,
        div_div_cancel₀ hR₀C, div_div_cancel₀ hR₀C, heq]
    have hw_eq := (injOn_rescaledCauchy_ball_sqrt_two_sub_one hμ hr_pos.le hsupp hR₀_gt)
      (div_mem_ball_sqrt_two_sub_one hR₀_pos hz₁_gt)
      (div_mem_ball_sqrt_two_sub_one hR₀_pos hz₂_gt) hres_eq
    exact inv_injective (mul_left_cancel₀ hR₀C (by simpa [div_eq_mul_inv] using hw_eq))

/-- Probability-measure specialization of `injOn_complexCauchyTransform_of_subset_closedBall`. -/
theorem injOn_complexCauchyTransform_of_subset_closedBall_of_isProbabilityMeasure
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {r : ℝ} (hr0 : 0 ≤ r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) :
    Set.InjOn (complexCauchyTransform μ) {z : ℂ | (Real.sqrt 2 + 1) * r < ‖z‖} :=
  injOn_complexCauchyTransform_of_subset_closedBall (IsProbabilityMeasure.ne_zero μ) hr0 hsupp

end MacGregorUnivalence

/-! ### Schlicht property, Koebe 1/4 image inclusions, and holomorphic inverse -/

section KoebeAndInverse

private lemma r_lt_of_sqrt_two_add_one_mul_lt {r R : ℝ} (hr0 : 0 ≤ r)
    (hR : (Real.sqrt 2 + 1) * r < R) : r < R := by
  have h1 : (1 : ℝ) < Real.sqrt 2 + 1 := by
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  nlinarith

private lemma rescaledCauchy_ne_zero_of_ball {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hrR : r < R) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) (hw0 : w ≠ 0) :
    rescaledCauchy μ R w ≠ 0 := by
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hcoeff_ne : (R : ℂ) / (μ.real Set.univ : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
      (Complex.ofReal_ne_zero.mpr (measure_real_univ_pos hμ).ne')
  have hRw_gt : r < ‖(R : ℂ) / w‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      lt_div_iff₀ (norm_pos_iff.mpr hw0)]
    exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp hw)).trans_lt hrR
  have hnot : (R : ℂ) / w ∉ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff]; exact hRw_gt.not_ge
  rw [rescaledCauchy_apply_of_ne_zero _ _ hw0]
  exact mul_ne_zero hcoeff_ne (complexCauchyTransform_ne_zero_of_convex hμ
    (isCompact_closedBall 0 r) (convex_closedBall 0 r) hsupp hnot)

/-- For every nonzero finite measure `μ` with `μ.support ⊆ Metric.closedBall 0 r` (`0 ≤ r`)
and `(Real.sqrt 2 + 1) * r < R`, `rescaledCauchy μ R` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_rescaledCauchy {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : (Real.sqrt 2 + 1) * r < R) :
    Complex.IsSchlicht (rescaledCauchy μ R) := by
  have hrR : r < R := r_lt_of_sqrt_two_add_one_mul_lt hr0 hR
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hcoeff_ne : (R : ℂ) / (μ.real Set.univ : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
      (Complex.ofReal_ne_zero.mpr (measure_real_univ_pos hμ).ne')
  refine Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn.2
    ⟨isNormalizedAnalytic_rescaledCauchy hμ hr0 hsupp hrR, ?_⟩
  intro w₁ hw₁ w₂ hw₂ heq
  by_cases hw₁0 : w₁ = 0
  · subst hw₁0
    by_cases hw₂0 : w₂ = 0
    · exact hw₂0.symm
    · exfalso; rw [rescaledCauchy_zero_right] at heq
      exact rescaledCauchy_ne_zero_of_ball hμ hr0 hsupp hrR (ball_subset_closedBall hw₂)
        hw₂0 heq.symm
  · by_cases hw₂0 : w₂ = 0
    · subst hw₂0; exfalso; rw [rescaledCauchy_zero_right] at heq
      exact rescaledCauchy_ne_zero_of_ball hμ hr0 hsupp hrR (ball_subset_closedBall hw₁)
        hw₁0 heq
    · have hRw₁ : (Real.sqrt 2 + 1) * r < ‖(R : ℂ) / w₁‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          lt_div_iff₀ (norm_pos_iff.mpr hw₁0)]
        exact (mul_le_of_le_one_right (mul_nonneg sqrt_two_add_one_pos.le hr0)
          (mem_ball_zero_iff.mp hw₁).le).trans_lt hR
      have hRw₂ : (Real.sqrt 2 + 1) * r < ‖(R : ℂ) / w₂‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          lt_div_iff₀ (norm_pos_iff.mpr hw₂0)]
        exact (mul_le_of_le_one_right (mul_nonneg sqrt_two_add_one_pos.le hr0)
          (mem_ball_zero_iff.mp hw₂).le).trans_lt hR
      rw [rescaledCauchy_apply_of_ne_zero _ _ hw₁0,
        rescaledCauchy_apply_of_ne_zero _ _ hw₂0] at heq
      have hRz_eq := injOn_complexCauchyTransform_of_subset_closedBall hμ hr0 hsupp hRw₁ hRw₂
        (mul_left_cancel₀ hcoeff_ne heq)
      exact inv_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne')
        (by simpa [div_eq_mul_inv] using hRz_eq))

private lemma mem_image_of_rescaledCauchy_mem {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {R : ℝ} (hR_pos : 0 < R) {S : Set ℂ} {ζ w : ℂ} (hζ : ζ ∈ S)
    (hζ_eq : rescaledCauchy μ R ζ = ((R : ℂ) / (μ.real Set.univ : ℂ)) * w)
    (hw_ne : w ≠ 0) :
    ∃ z : ℂ, (∃ u ∈ S, u ≠ 0 ∧ z = (R : ℂ) / u) ∧
      complexCauchyTransform μ z = w := by
  have hcoeff_ne : (R : ℂ) / (μ.real Set.univ : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
      (Complex.ofReal_ne_zero.mpr (measure_real_univ_pos hμ).ne')
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
    subst h0; rw [rescaledCauchy_zero_right] at hζ_eq
    exact mul_ne_zero hcoeff_ne hw_ne hζ_eq.symm
  refine ⟨(R : ℂ) / ζ, ⟨ζ, hζ, hζ_ne, rfl⟩, ?_⟩
  rw [rescaledCauchy_apply_of_ne_zero _ _ hζ_ne] at hζ_eq
  exact mul_left_cancel₀ hcoeff_ne hζ_eq

private lemma norm_rescaled_coeff_mul {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {R : ℝ} (hR_pos : 0 < R) (w : ℂ) :
    ‖((R : ℂ) / (μ.real Set.univ : ℂ)) * w‖ = (R / μ.real Set.univ) * ‖w‖ := by
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hR_pos.le, Real.norm_of_nonneg (measure_real_univ_pos hμ).le]

/-- **Koebe 1/4 image inclusion (open exterior disk, finite measure).**
For a nonzero finite measure `μ` with `μ.support ⊆ Metric.closedBall 0 r` (`0 ≤ r`) and
`(Real.sqrt 2 + 1) * r < R`,
`Metric.ball 0 (μ(ℂ) / (4 * R)) \ {0} ⊆ complexCauchyTransform μ '' {z | R < ‖z‖}`. -/
theorem ball_sub_zero_subset_image_complexCauchyTransform {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : (Real.sqrt 2 + 1) * r < R) :
    Metric.ball (0 : ℂ) (μ.real Set.univ / (4 * R)) \ {0} ⊆
      complexCauchyTransform μ '' {z : ℂ | R < ‖z‖} := by
  have hR_pos : 0 < R := hr0.trans_lt (r_lt_of_sqrt_two_add_one_mul_lt hr0 hR)
  have hμ_pos : 0 < μ.real Set.univ := measure_real_univ_pos hμ
  have hkoebe := Complex.ball_one_fourth_subset_image_of_isSchlicht
    (isSchlicht_rescaledCauchy hμ hr0 hsupp hR)
  rintro w ⟨hw_ball, hw_ne⟩
  have hu_ball : ((R : ℂ) / (μ.real Set.univ : ℂ)) * w ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff, norm_rescaled_coeff_mul hμ hR_pos]
    calc (R / μ.real Set.univ) * ‖w‖
        < (R / μ.real Set.univ) * (μ.real Set.univ / (4 * R)) :=
          mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw_ball) (div_pos hR_pos hμ_pos)
      _ = 1 / 4 := by field_simp [hR_pos.ne', hμ_pos.ne']
  obtain ⟨ζ, hζ_ball, hζ_eq⟩ := hkoebe hu_ball
  obtain ⟨z, ⟨u, hu, hu0, rfl⟩, hzw⟩ :=
    mem_image_of_rescaledCauchy_mem hμ hR_pos hζ_ball hζ_eq hw_ne
  refine ⟨(R : ℂ) / u, ?_, hzw⟩
  change R < ‖(R : ℂ) / u‖
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
    lt_div_iff₀ (norm_pos_iff.mpr hu0)]
  nlinarith [mem_ball_zero_iff.mp hu]

/-- Probability-measure specialization of `ball_sub_zero_subset_image_complexCauchyTransform`. -/
theorem ball_sub_zero_subset_image_complexCauchyTransform_of_isProbabilityMeasure
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {r R : ℝ} (hr0 : 0 ≤ r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hR : (Real.sqrt 2 + 1) * r < R) :
    Metric.ball (0 : ℂ) (1 / (4 * R)) \ {0} ⊆
      complexCauchyTransform μ '' {z : ℂ | R < ‖z‖} := by
  simpa [probReal_univ] using
    ball_sub_zero_subset_image_complexCauchyTransform
      (IsProbabilityMeasure.ne_zero μ) hr0 hsupp hR

/-- **Koebe 1/4 image inclusion (closed exterior disk, finite measure).**
For a nonzero finite measure `μ` with `μ.support ⊆ Metric.closedBall 0 r` (`0 ≤ r`) and
`(Real.sqrt 2 + 1) * r < R`,
`Metric.closedBall 0 (μ(ℂ) / (4 * R)) \ {0} ⊆ C^μ '' {z | R ≤ ‖z‖}`. -/
theorem closedBall_sub_zero_subset_image_complexCauchyTransform {μ : Measure ℂ}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hR : (Real.sqrt 2 + 1) * r < R) :
    Metric.closedBall (0 : ℂ) (μ.real Set.univ / (4 * R)) \ {0} ⊆
      complexCauchyTransform μ '' {z : ℂ | R ≤ ‖z‖} := by
  have hrR : r < R := r_lt_of_sqrt_two_add_one_mul_lt hr0 hR
  have hR_pos : 0 < R := hr0.trans_lt hrR
  have hμ_pos : 0 < μ.real Set.univ := measure_real_univ_pos hμ
  have hdiff_cl : DifferentiableOn ℂ (rescaledCauchy μ R) (Metric.closedBall 0 1) :=
    (differentiableOn_rescaledCauchy hr0 hsupp hrR).mono fun z hz ↦
      (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp hz)).trans_lt hrR
  have himg_closed : IsClosed (rescaledCauchy μ R '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hdiff_cl.continuousOn).isClosed
  have hkoebe_cl : Metric.closedBall (0 : ℂ) (1 / 4) ⊆
      rescaledCauchy μ R '' Metric.closedBall 0 1 := by
    have hsub : Metric.ball (0 : ℂ) (1 / 4) ⊆ rescaledCauchy μ R '' Metric.closedBall 0 1 :=
      (Complex.ball_one_fourth_subset_image_of_isSchlicht
        (isSchlicht_rescaledCauchy hμ hr0 hsupp hR)).trans (image_mono ball_subset_closedBall)
    have hcl := closure_minimal hsub himg_closed
    rwa [closure_ball (0 : ℂ) (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hcl
  rintro w ⟨hw_cl, hw_ne⟩
  have hu_cl :
      ((R : ℂ) / (μ.real Set.univ : ℂ)) * w ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
    rw [mem_closedBall_zero_iff, norm_rescaled_coeff_mul hμ hR_pos]
    calc (R / μ.real Set.univ) * ‖w‖
        ≤ (R / μ.real Set.univ) * (μ.real Set.univ / (4 * R)) :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw_cl)
            (div_nonneg hR_pos.le hμ_pos.le)
      _ = 1 / 4 := by field_simp [hR_pos.ne', hμ_pos.ne']
  obtain ⟨ζ, hζ_cl, hζ_eq⟩ := hkoebe_cl hu_cl
  obtain ⟨z, ⟨u, hu, hu0, rfl⟩, hzw⟩ :=
    mem_image_of_rescaledCauchy_mem hμ hR_pos hζ_cl hζ_eq hw_ne
  refine ⟨(R : ℂ) / u, ?_, hzw⟩
  change R ≤ ‖(R : ℂ) / u‖
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
    le_div_iff₀ (norm_pos_iff.mpr hu0)]
  nlinarith [mem_closedBall_zero_iff.mp hu]

/-- Closed disk inclusion with `0` inserted:
`Metric.closedBall 0 (μ.real Set.univ / (4 * R)) ⊆ insert 0 (C^μ '' {z | R ≤ ‖z‖})`. -/
theorem closedBall_subset_insert_zero_image_complexCauchyTransform {μ : Measure ℂ}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hR : (Real.sqrt 2 + 1) * r < R) :
    Metric.closedBall (0 : ℂ) (μ.real Set.univ / (4 * R)) ⊆
      insert 0 (complexCauchyTransform μ '' {z : ℂ | R ≤ ‖z‖}) := fun w hw ↦ by
  by_cases hw0 : w = 0
  · exact hw0 ▸ mem_insert _ _
  · exact mem_insert_of_mem _
      (closedBall_sub_zero_subset_image_complexCauchyTransform hμ hr0 hsupp hR ⟨hw, hw0⟩)

/-- Probability-measure specialization of `closedBall_sub_zero_subset_image_complexCauchyTransform`.
-/
theorem closedBall_sub_zero_subset_image_complexCauchyTransform_of_isProbabilityMeasure
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {r R : ℝ} (hr0 : 0 ≤ r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hR : (Real.sqrt 2 + 1) * r < R) :
    Metric.closedBall (0 : ℂ) (1 / (4 * R)) \ {0} ⊆
      complexCauchyTransform μ '' {z : ℂ | R ≤ ‖z‖} := by
  simpa [probReal_univ] using
    closedBall_sub_zero_subset_image_complexCauchyTransform
      (IsProbabilityMeasure.ne_zero μ) hr0 hsupp hR

/-- Outer modulus enclosure: for `μ.support ⊆ Metric.closedBall 0 r` (`r < R`),
`complexCauchyTransform μ '' {z | R ≤ ‖z‖} ⊆ Metric.closedBall 0 (μ(ℂ) / (R - r))`. -/
theorem image_complexCauchyTransform_subset_closedBall {μ : Measure ℂ} [IsFiniteMeasure μ]
    {r R : ℝ} (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    complexCauchyTransform μ '' {z : ℂ | R ≤ ‖z‖} ⊆
      Metric.closedBall (0 : ℂ) (μ.real Set.univ / (R - r)) := by
  rintro _ ⟨z, hz, rfl⟩
  exact mem_closedBall_zero_iff.2 (norm_complexCauchyTransform_le_of_subset_closedBall hsupp hrR hz)

/-- Punctured outer modulus enclosure for nonzero measures:
`C^μ '' {z | R ≤ ‖z‖} ⊆ Metric.closedBall 0 (μ(ℂ) / (R - r)) \ {0}`. -/
theorem image_complexCauchyTransform_subset_closedBall_sdiff_zero {μ : Measure ℂ}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {r R : ℝ} (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hrR : r < R) :
    complexCauchyTransform μ '' {z : ℂ | R ≤ ‖z‖} ⊆
      Metric.closedBall (0 : ℂ) (μ.real Set.univ / (R - r)) \ {0} := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨image_complexCauchyTransform_subset_closedBall hsupp hrR ⟨z, hz, rfl⟩,
    complexCauchyTransform_ne_zero_of_convex hμ (isCompact_closedBall 0 r)
      (convex_closedBall 0 r) hsupp
      fun hm ↦ (hrR.trans_le hz).not_ge (mem_closedBall_zero_iff.1 hm)⟩

/-- Probability-measure specialization of
`image_complexCauchyTransform_subset_closedBall_sdiff_zero`. -/
theorem image_complexCauchyTransform_subset_closedBall_sdiff_zero_of_isProbabilityMeasure
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {r R : ℝ}
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    complexCauchyTransform μ '' {z : ℂ | R ≤ ‖z‖} ⊆
      Metric.closedBall (0 : ℂ) (1 / (R - r)) \ {0} := by
  simpa [probReal_univ] using
    image_complexCauchyTransform_subset_closedBall_sdiff_zero
      (IsProbabilityMeasure.ne_zero μ) hsupp hrR

private lemma differentiableOn_complexCauchyTransform_exterior {μ : Measure ℂ}
    [IsFiniteMeasure μ] {r R : ℝ} (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hrR : r < R) :
    DifferentiableOn ℂ (complexCauchyTransform μ) {z : ℂ | R < ‖z‖} :=
  (differentiableOn_complexCauchyTransform μ).mono fun _ hz ↦
    notMem_support_of_norm_gt hsupp (hrR.trans hz)

private lemma injOn_complexCauchyTransform_exterior {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : (Real.sqrt 2 + 1) * r < R) :
    Set.InjOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖} :=
  (injOn_complexCauchyTransform_of_subset_closedBall hμ hr0 hsupp).mono fun _ hz ↦ hR.trans hz

/-- Holomorphy of the inverse Cauchy transform
`Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖}` on the punctured Koebe disk
`Metric.ball (0 : ℂ) (μ.real Set.univ / (4 * R)) \ {0}`. -/
theorem differentiableOn_invFunOn_complexCauchyTransform {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : (Real.sqrt 2 + 1) * r < R) :
    DifferentiableOn ℂ (Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖})
      (Metric.ball (0 : ℂ) (μ.real Set.univ / (4 * R)) \ {0}) :=
  ((differentiableOn_complexCauchyTransform_exterior hsupp
      (r_lt_of_sqrt_two_add_one_mul_lt hr0 hR)).invFunOn
    (isOpen_lt continuous_const continuous_norm)
    (injOn_complexCauchyTransform_exterior hμ hr0 hsupp hR)).mono
    (ball_sub_zero_subset_image_complexCauchyTransform hμ hr0 hsupp hR)

/-- Probability-measure specialization of `differentiableOn_invFunOn_complexCauchyTransform`. -/
theorem differentiableOn_invFunOn_complexCauchyTransform_of_isProbabilityMeasure
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {r R : ℝ} (hr0 : 0 ≤ r)
    (hsupp : μ.support ⊆ Metric.closedBall 0 r) (hR : (Real.sqrt 2 + 1) * r < R) :
    DifferentiableOn ℂ (Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖})
      (Metric.ball (0 : ℂ) (1 / (4 * R)) \ {0}) := by
  simpa [probReal_univ] using
    differentiableOn_invFunOn_complexCauchyTransform
      (IsProbabilityMeasure.ne_zero μ) hr0 hsupp hR

/-- Derivative of `Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖}` at
`complexCauchyTransform μ z₀` for `R < ‖z₀‖`. -/
theorem hasDerivAt_invFunOn_complexCauchyTransform {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : (Real.sqrt 2 + 1) * r < R) {z₀ : ℂ} (hz₀ : R < ‖z₀‖) :
    HasDerivAt (Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖})
      (deriv (complexCauchyTransform μ) z₀)⁻¹ (complexCauchyTransform μ z₀) :=
  TauCeti.hasDerivAt_invFunOn
    (differentiableOn_complexCauchyTransform_exterior hsupp
      (r_lt_of_sqrt_two_add_one_mul_lt hr0 hR))
    (isOpen_lt continuous_const continuous_norm)
    (injOn_complexCauchyTransform_exterior hμ hr0 hsupp hR) hz₀

/-- Derivative of `Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖}` at
`w ∈ Metric.ball (0 : ℂ) (μ.real Set.univ / (4 * R)) \ {0}`. -/
theorem hasDerivAt_invFunOn_complexCauchyTransform_mem_ball {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {r R : ℝ} (hr0 : 0 ≤ r) (hsupp : μ.support ⊆ Metric.closedBall 0 r)
    (hR : (Real.sqrt 2 + 1) * r < R)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (μ.real Set.univ / (4 * R)) \ {0}) :
    HasDerivAt (Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖})
      (deriv (complexCauchyTransform μ)
        (Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖} w))⁻¹ w := by
  obtain ⟨z₀, hz₀, hzw⟩ :=
    ball_sub_zero_subset_image_complexCauchyTransform hμ hr0 hsupp hR hw
  have hinv_eq :
      Function.invFunOn (complexCauchyTransform μ) {z : ℂ | R < ‖z‖} w = z₀ := by
    rw [← hzw]
    exact (injOn_complexCauchyTransform_exterior hμ hr0 hsupp hR).leftInvOn_invFunOn hz₀
  rw [hinv_eq, ← hzw]
  exact hasDerivAt_invFunOn_complexCauchyTransform hμ hr0 hsupp hR hz₀

end KoebeAndInverse

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma notMem_support_smul_dirac (c : ℝ≥0) {a y : ℂ} (hy : y ≠ a) :
    y ∉ (c • Measure.dirac a).support :=
  Measure.notMem_support_iff_exists.2 ⟨{a}ᶜ, isOpen_compl_singleton.mem_nhds hy,
    by simp [Measure.dirac_apply' _ isOpen_compl_singleton.measurableSet]⟩

private lemma support_smul_dirac_add_subset {c₁ c₂ : ℝ≥0} {a₁ a₂ : ℂ} {r : ℝ}
    (ha₁ : ‖a₁‖ ≤ r) (ha₂ : ‖a₂‖ ≤ r) :
    (c₁ • Measure.dirac a₁ + c₂ • Measure.dirac a₂).support ⊆
      Metric.closedBall 0 r := by
  rw [Measure.support_add]
  rintro y (hy1 | hy2)
  · have : y = a₁ := by by_contra h; exact notMem_support_smul_dirac c₁ h hy1
    simp [this, ha₁]
  · have : y = a₂ := by by_contra h; exact notMem_support_smul_dirac c₂ h hy2
    simp [this, ha₂]

/-- Positive witness: `Measure.dirac (0 : ℂ)` satisfies all hypotheses of MacGregor univalence
and Koebe 1/4 covering with `rescaledCauchy (Measure.dirac 0) 2 = id`. -/
theorem exists_isProbabilityMeasure_isSchlicht_rescaledCauchy_dirac_zero :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ.support ⊆ Metric.closedBall 0 0 ∧
      Complex.IsSchlicht (rescaledCauchy μ 2) ∧
      Set.InjOn (complexCauchyTransform μ) {z : ℂ | 0 < ‖z‖} ∧
      Complex.IsUniformLocalHolomorphic (complexCauchyTransformInv μ) 2⁻¹ 2⁻¹ 1 := by
  have hsupp : (Measure.dirac (0 : ℂ)).support ⊆ Metric.closedBall 0 0 := fun y hy ↦ by
    have hy0 : y = 0 := by by_contra h; exact notMem_support_smul_dirac 1 h (by simpa using hy)
    simp [hy0]
  refine ⟨Measure.dirac 0, inferInstance, hsupp,
    isSchlicht_rescaledCauchy (IsProbabilityMeasure.ne_zero _) le_rfl hsupp (by norm_num),
    by simp, ?_⟩
  simpa using isUniformLocalHolomorphic_complexCauchyTransformInv_of_isProbabilityMeasure
    (μ := Measure.dirac 0) le_rfl hsupp (R := 2) (by norm_num)

/-- Nontrivial `r > 0` positive witness: `2⁻¹ • δ_{-1} + 2⁻¹ • δ_1` is supported in
`Metric.closedBall 0 1`, has schlicht `rescaledCauchy` at `R = 3 > Real.sqrt 2 + 1`, and covers
`Metric.ball 0 (1 / 12) \ {0}` on `{z | 3 < ‖z‖}`. -/
theorem exists_isProbabilityMeasure_radius_one_isSchlicht_rescaledCauchy :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ.support ⊆ Metric.closedBall 0 1 ∧
      Complex.IsSchlicht (rescaledCauchy μ 3) ∧
      Metric.ball (0 : ℂ) (1 / (4 * 3)) \ {0} ⊆
        complexCauchyTransform μ '' {z : ℂ | 3 < ‖z‖} := by
  set c : ℝ≥0 := 2⁻¹
  set μ : Measure ℂ := c • Measure.dirac (-1 : ℂ) + c • Measure.dirac (1 : ℂ)
  have hprob : IsProbabilityMeasure μ := ⟨by
    change (c : ℝ≥0∞) * Measure.dirac (-1 : ℂ) Set.univ +
      (c : ℝ≥0∞) * Measure.dirac (1 : ℂ) Set.univ = 1
    simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one, c]
    rw [← ENNReal.coe_add, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by norm_num, ENNReal.coe_one]⟩
  have hsupp : μ.support ⊆ Metric.closedBall 0 1 :=
    support_smul_dirac_add_subset (by norm_num) (by norm_num)
  have hsqrt : (Real.sqrt 2 + 1) * 1 < 3 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  exact ⟨μ, hprob, hsupp,
    isSchlicht_rescaledCauchy (IsProbabilityMeasure.ne_zero μ) zero_le_one hsupp hsqrt,
    ball_sub_zero_subset_image_complexCauchyTransform_of_isProbabilityMeasure
      zero_le_one hsupp hsqrt⟩

/-- Negative witness: for `μ = 0`, `rescaledCauchy 0 R` fails `Complex.IsSchlicht`. -/
theorem not_isSchlicht_rescaledCauchy_zero (R : ℝ) :
    ¬ Complex.IsSchlicht (rescaledCauchy (0 : Measure ℂ) R) := fun h ↦ by
  have hd := h.deriv_zero
  rw [show rescaledCauchy (0 : Measure ℂ) R = 0 from funext (rescaledCauchy_zero_left R)] at hd
  simp at hd

/-- Negative witness: `complexCauchyTransform (0 : Measure ℂ)` is not injective on
`{z : ℂ | r < ‖z‖}` for any `r : ℝ`. -/
theorem not_injOn_complexCauchyTransform_zero (r : ℝ) :
    ¬ Set.InjOn (complexCauchyTransform (0 : Measure ℂ))
      {z : ℂ | r < ‖z‖} := fun hinj ↦ by
  set s : ℝ := max r 0 + 1
  have hs : ∀ x : ℝ, s ≤ x → r < ‖(x : ℂ)‖ := fun x hx ↦ by
    have hs0 : 0 ≤ s := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg (hs0.trans hx)]; linarith [le_max_left r 0]
  linarith [Complex.ofReal_injective (hinj (hs s le_rfl) (hs (s + 1) (by linarith)) (by simp))]

/-- Sharpness counterexample for small radii: `μ = Measure.dirac 1 + Measure.dirac (-1)` is a
nonzero finite measure supported in `Metric.closedBall 0 1` whose Cauchy transform fails
injectivity on `{z : ℂ | (1 / 3 : ℝ) < ‖z‖}` (`C^μ(2) = C^μ(-2⁻¹) = 4 / 3`). -/
theorem not_injOn_complexCauchyTransform_dirac_add_dirac :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ ≠ 0 ∧
      μ.support ⊆ Metric.closedBall 0 1 ∧
      ¬ Set.InjOn (complexCauchyTransform μ) {z : ℂ | (1 / 3 : ℝ) < ‖z‖} := by
  set μ : Measure ℂ := (1 : ℝ≥0) • Measure.dirac 1 + (1 : ℝ≥0) • Measure.dirac (-1)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    simpa [μ] using congrArg (fun τ : Measure ℂ ↦ τ Set.univ) h0
  refine ⟨μ, inferInstance, hμ_ne, support_smul_dirac_add_subset (by norm_num) (by norm_num),
    fun hinj ↦ ?_⟩
  have hval : complexCauchyTransform μ 2 = complexCauchyTransform μ (-(2⁻¹ : ℂ)) := by
    simp only [μ, one_smul,
      complexCauchyTransform_add
        (by simpa using notMem_support_smul_dirac 1 (by norm_num : (2 : ℂ) ≠ 1))
        (by simpa using notMem_support_smul_dirac 1 (by norm_num : (2 : ℂ) ≠ -1)),
      complexCauchyTransform_add
        (by simpa using notMem_support_smul_dirac 1 (by norm_num : -(2⁻¹ : ℂ) ≠ 1))
        (by simpa using notMem_support_smul_dirac 1 (by norm_num : -(2⁻¹ : ℂ) ≠ -1)),
      complexCauchyTransform_dirac]
    norm_num
  have hcontra := hinj (by simp; norm_num) (by simp; norm_num) hval
  norm_num at hcontra

end Witnesses

end MeasureTheory
