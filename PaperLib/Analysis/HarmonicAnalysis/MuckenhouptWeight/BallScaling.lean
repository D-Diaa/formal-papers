module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
public import PaperLib.Analysis.MetricMeasure.DoublingMeasure

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Doubling
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.WeightedMaximal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Reverse Doubling, Dyadic Geometric Series, and Ball Scaling for Muckenhoupt Weights

This module develops the theory of open-ball reverse doubling measures, dyadic geometric series
tail bounds, geometric deductions of reverse doubling from global doubling on nontrivial real
normed spaces and coordinate half-spaces, the five fundamental ball-scaling and subset properties
for Muckenhoupt $A_p$ ($1 \le p < \infty$) and $A_\infty$ weights, and positive and negative
sharpness witnesses under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsReverseDoublingWith`, `MeasureTheory.isReverseDoublingWith_def`,
  `MeasureTheory.isReverseDoublingWith_iff`, `MeasureTheory.IsReverseDoubling`,
  `MeasureTheory.isReverseDoubling_def`, `MeasureTheory.isReverseDoubling_iff`,
  `MeasureTheory.IsReverseDoublingWith.isReverseDoubling`,
  `MeasureTheory.reverseDoublingConstant`, `MeasureTheory.reverseDoublingConstant_def`,
  `MeasureTheory.one_lt_reverseDoublingConstant`,
  `MeasureTheory.isReverseDoublingWith_reverseDoublingConstant`,
  `MeasureTheory.IsReverseDoublingWith.mono`, `MeasureTheory.isReverseDoublingWith_one`,
  `MeasureTheory.isReverseDoublingWith_zero`, `MeasureTheory.IsReverseDoublingWith.smul`,
  `MeasureTheory.IsReverseDoubling.smul`,
  `MeasureTheory.IsReverseDoublingWith.ball_le_two_pow_mul`,
  `MeasureTheory.IsReverseDoublingWith.div_two_pow_mul_le`: open-ball reverse doubling predicates,
  algebraic invariance, and dyadic ball-ratio decay.
* `MeasureTheory.tsum_rpow_div_ball_two_pow_le`,
  `MeasureTheory.tsum_rpow_div_ball_two_pow_lt_top`,
  `MeasureTheory.tsum_nat_add_one_mul_rpow_div_ball_two_pow_le`,
  `MeasureTheory.tsum_nat_add_one_mul_rpow_div_ball_two_pow_lt_top`: dyadic geometric series tail
  bounds `∑' k, (μ (ball x r) / μ (ball x (2 ^ (k + 1) * r))) ^ θ` and weighted commutator-tail
  bounds `∑' k, (k + 1) * (μ (ball x r) / μ (ball x (2 ^ (k + 1) * r))) ^ θ`.
* `MeasureTheory.IsDoublingMeasureWith.with_openBall_two_mul_le`,
  `MeasureTheory.IsDoublingMeasureWith.with_openBall_two_pow_mul_le`,
  `MeasureTheory.IsDoublingMeasureWith.one_lt_one_add_inv_pow_eight`,
  `MeasureTheory.IsDoublingMeasureWith.isReverseDoublingWith_normedSpace_of_exists_ball_pos`,
  `MeasureTheory.IsDoublingMeasureWith.isReverseDoublingWith_normedSpace`,
  `MeasureTheory.IsDoublingMeasureWith.isReverseDoubling_normedSpace`,
  `MeasureTheory.IsDoublingMeasureWith.isReverseDoublingWith_restrict_halfSpace`,
  `MeasureTheory.IsDoublingMeasureWith.mul_inter_halfSpace_le`: exact open-ball $2$-doubling
  implies strict reverse doubling with constant `1 + D⁻¹ ^ 8` on nontrivial real normed spaces and
  coordinate half-spaces `{y : ι → ℝ | 0 < y i₀}`.
* `MeasureTheory.withDensity_isOpenPosMeasure`,
  `MeasureTheory.IsMuckenhouptOneWith.rpow_div_measure_mul_withDensity_ball_le`,
  `MeasureTheory.IsMuckenhouptOne.rpow_div_measure_mul_withDensity_ball_le`,
  `MeasureTheory.IsMuckenhouptOne.isDoublingMeasureWith_withDensity`,
  `MeasureTheory.IsMuckenhouptWeight.withDensity_ball_rpow_le`,
  `MeasureTheory.IsMuckenhouptOneWith.withDensity_ball_rpow_le`,
  `MeasureTheory.IsMuckenhouptOne.withDensity_ball_rpow_le`,
  `MeasureTheory.IsMuckenhouptInfty.exists_withDensity_ball_rpow_le`,
  `MeasureTheory.IsMuckenhouptWeight.withDensity_closedBall_rpow_le`,
  `MeasureTheory.IsMuckenhouptOne.withDensity_closedBall_rpow_le`,
  `MeasureTheory.IsMuckenhouptWeight.withDensity_ball_two_mul_le`,
  `MeasureTheory.IsMuckenhouptOne.withDensity_ball_two_mul_le`,
  `MeasureTheory.IsMuckenhouptInfty.withDensity_ball_two_mul_le`,
  `MeasureTheory.IsMuckenhouptWeight.exists_isReverseDoublingWith`,
  `MeasureTheory.IsMuckenhouptOne.exists_isReverseDoublingWith`,
  `MeasureTheory.IsMuckenhouptInfty.exists_isReverseDoublingWith`,
  `MeasureTheory.IsMuckenhouptWeight.exists_isReverseDoublingWith_restrict_halfSpace`,
  `MeasureTheory.IsMuckenhouptOne.exists_isReverseDoublingWith_restrict_halfSpace`,
  `MeasureTheory.IsMuckenhouptInfty.exists_isReverseDoublingWith_restrict_halfSpace`,
  `MeasureTheory.IsReverseHolderWith.closedBall_le`,
  `MeasureTheory.IsMuckenhouptWeight.exists_reverseHolder_ball_and_closedBall`,
  `MeasureTheory.IsMuckenhouptOne.exists_reverseHolder_ball_and_closedBall`,
  `MeasureTheory.IsMuckenhouptInfty.exists_reverseHolder_ball_and_closedBall`,
  `MeasureTheory.IsMuckenhouptWeight.exists_subset_bound`,
  `MeasureTheory.IsMuckenhouptOne.exists_subset_bound`,
  `MeasureTheory.IsMuckenhouptInfty.exists_subset_bound_closedBall`: all five Muckenhoupt ball
  properties (doubling, reverse doubling, open/closed-ball Reverse Hölder, polynomial scaling
  `λ ^ (dim * p)`, and $A_\infty$ subset concentration).
* `MeasureTheory.isMuckenhouptWeight_two_realPowerWeight_half`,
  `MeasureTheory.exists_isReverseDoublingWith_withDensity_realPowerWeight_half`,
  `MeasureTheory.withDensity_realPowerWeight_half_ball_rpow_le`,
  `MeasureTheory.isReverseDoublingWith_two_volume_real`,
  `MeasureTheory.isReverseDoublingWith_three_halves_volume_real_halfSpace`,
  `MeasureTheory.not_isReverseDoublingWith_dirac`,
  `MeasureTheory.not_exists_one_lt_isReverseDoublingWith_dirac`,
  `MeasureTheory.not_isDoublingMeasure_dirac_and_not_reverseDoubling`,
  `MeasureTheory.not_isReverseDoublingWith_volume_restrict_ball_real`,
  `MeasureTheory.not_isReverseDoublingWith_subsingleton`:
  positive and negative sharpness witnesses.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Reverse Doubling Measures and Dyadic Geometric Series (`sec:mbs-reverse-doubling`) -/

section ReverseDoublingDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on a pseudometric space `X` satisfies *open-ball reverse doubling with constant
`C : ℝ≥0`* if `(C : ℝ≥0∞) * μ (ball x r) ≤ μ (ball x (2 * r))` for every `x : X` and `0 < r`.
-/
def IsReverseDoublingWith (C : ℝ≥0) (μ : Measure X) : Prop :=
  ∀ (x : X) {r : ℝ}, 0 < r → (C : ℝ≥0∞) * μ (ball x r) ≤ μ (ball x (2 * r))

/-- Definitional unfolding of `MeasureTheory.IsReverseDoublingWith`. -/
theorem isReverseDoublingWith_def (C : ℝ≥0) (μ : Measure X) :
    IsReverseDoublingWith C μ =
      (∀ (x : X) {r : ℝ}, 0 < r → (C : ℝ≥0∞) * μ (ball x r) ≤ μ (ball x (2 * r))) := by
  rfl

/-- Logical characterization of `MeasureTheory.IsReverseDoublingWith`. -/
@[simp, grind =]
theorem isReverseDoublingWith_iff {C : ℝ≥0} {μ : Measure X} :
    IsReverseDoublingWith C μ ↔
      ∀ (x : X) {r : ℝ}, 0 < r → (C : ℝ≥0∞) * μ (ball x r) ≤ μ (ball x (2 * r)) := by
  rfl

/-- Predicate asserting that a measure `μ` on a pseudometric space `X` satisfies open-ball reverse
doubling for some nontrivial constant `1 < C`. -/
def IsReverseDoubling (μ : Measure X) : Prop :=
  ∃ C : ℝ≥0, 1 < C ∧ IsReverseDoublingWith C μ

/-- Definitional unfolding of `MeasureTheory.IsReverseDoubling`. -/
theorem isReverseDoubling_def (μ : Measure X) :
    IsReverseDoubling μ = (∃ C : ℝ≥0, 1 < C ∧ IsReverseDoublingWith C μ) := by rfl

/-- Logical characterization of `MeasureTheory.IsReverseDoubling`. -/
@[simp, grind =]
theorem isReverseDoubling_iff {μ : Measure X} :
    IsReverseDoubling μ ↔ ∃ C : ℝ≥0, 1 < C ∧ IsReverseDoublingWith C μ := by rfl

/-- Any `IsReverseDoublingWith C μ` with `1 < C` satisfies `IsReverseDoubling μ`. -/
theorem IsReverseDoublingWith.isReverseDoubling {C : ℝ≥0} {μ : Measure X}
    (hC : 1 < C) (h : IsReverseDoublingWith C μ) : IsReverseDoubling μ :=
  ⟨C, hC, h⟩

/-- Chosen strict open-ball reverse doubling constant (`> 1`) from an `IsReverseDoubling`
witness. -/
noncomputable def reverseDoublingConstant {μ : Measure X} (h : IsReverseDoubling μ) : ℝ≥0 :=
  (isReverseDoubling_iff.mp h).choose

/-- Definitional unfolding of `MeasureTheory.reverseDoublingConstant`. -/
theorem reverseDoublingConstant_def {μ : Measure X} (h : IsReverseDoubling μ) :
    reverseDoublingConstant h = (isReverseDoubling_iff.mp h).choose := by rfl

/-- The chosen constant `reverseDoublingConstant h` strictly exceeds `1`. -/
theorem one_lt_reverseDoublingConstant {μ : Measure X} (h : IsReverseDoubling μ) :
    1 < reverseDoublingConstant h :=
  (isReverseDoubling_iff.mp h).choose_spec.1

/-- A measure satisfying `h : IsReverseDoubling μ` satisfies
`IsReverseDoublingWith (reverseDoublingConstant h) μ`. -/
theorem isReverseDoublingWith_reverseDoublingConstant {μ : Measure X} (h : IsReverseDoubling μ) :
    IsReverseDoublingWith (reverseDoublingConstant h) μ :=
  (isReverseDoubling_iff.mp h).choose_spec.2

end ReverseDoublingDefs

section ReverseDoublingBasic

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {C C₁ C₂ : ℝ≥0} {μ : Measure X}

/-- Antitonicity of `IsReverseDoublingWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsReverseDoublingWith.mono (h : IsReverseDoublingWith C₂ μ) (hC : C₁ ≤ C₂) :
    IsReverseDoublingWith C₁ μ := by
  rw [isReverseDoublingWith_iff] at h ⊢
  intro x r hr
  exact (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _).trans (h x hr)

/-- Every measure satisfies `IsReverseDoublingWith 1 μ` by monotonicity of balls. -/
theorem isReverseDoublingWith_one (μ : Measure X) : IsReverseDoublingWith 1 μ := by
  rw [isReverseDoublingWith_iff]
  intro x r hr
  rw [ENNReal.coe_one, one_mul]
  exact measure_mono (ball_subset_ball (by linarith))

/-- The zero measure satisfies `IsReverseDoublingWith C (0 : Measure X)` for every `C : ℝ≥0`. -/
theorem isReverseDoublingWith_zero (C : ℝ≥0) : IsReverseDoublingWith C (0 : Measure X) := by
  rw [isReverseDoublingWith_iff]
  intro x r _
  simp

/-- Scalar invariance of `IsReverseDoublingWith` under multiplication by `c : ℝ≥0∞`. -/
theorem IsReverseDoublingWith.smul (h : IsReverseDoublingWith C μ) (c : ℝ≥0∞) :
    IsReverseDoublingWith C (c • μ) := by
  rw [isReverseDoublingWith_iff] at h ⊢
  intro x r hr
  simp only [smul_apply, smul_eq_mul]
  calc (C : ℝ≥0∞) * (c * μ (ball x r))
    _ = c * ((C : ℝ≥0∞) * μ (ball x r)) := mul_left_comm _ _ _
    _ ≤ c * μ (ball x (2 * r)) := mul_le_mul_right (h x hr) c

/-- Rescaling a reverse doubling measure by `c : ℝ≥0∞` preserves `IsReverseDoubling`. -/
theorem IsReverseDoubling.smul (h : IsReverseDoubling μ) (c : ℝ≥0∞) :
    IsReverseDoubling (c • μ) :=
  ((isReverseDoublingWith_reverseDoublingConstant h).smul c).isReverseDoubling
    (one_lt_reverseDoublingConstant h)

/-- Dyadic iteration of reverse doubling:
`(C : ℝ≥0∞) ^ k * μ (ball x r) ≤ μ (ball x ((2 : ℝ) ^ k * r))` for `k : ℕ` and `0 < r`. -/
theorem IsReverseDoublingWith.ball_le_two_pow_mul (h : IsReverseDoublingWith C μ)
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    (C : ℝ≥0∞) ^ k * μ (ball x r) ≤ μ (ball x ((2 : ℝ) ^ k * r)) := by
  rw [isReverseDoublingWith_iff] at h
  induction k with
  | zero => simp
  | succ k ih =>
    calc (C : ℝ≥0∞) ^ (k + 1) * μ (ball x r)
      _ = (C : ℝ≥0∞) * ((C : ℝ≥0∞) ^ k * μ (ball x r)) := by rw [pow_succ', mul_assoc]
      _ ≤ (C : ℝ≥0∞) * μ (ball x ((2 : ℝ) ^ k * r)) := mul_le_mul_right ih _
      _ ≤ μ (ball x (2 * ((2 : ℝ) ^ k * r))) := h x (by positivity)
      _ = μ (ball x ((2 : ℝ) ^ (k + 1) * r)) := by rw [pow_succ', mul_assoc]

/-- Dyadic ball-ratio upper bound: if `IsReverseDoublingWith C μ` and `0 < C`, then for every
`k : ℕ`, `x : X`, and `0 < r`,
`μ (ball x r) / μ (ball x ((2 : ℝ) ^ k * r)) ≤ (C : ℝ≥0∞)⁻¹ ^ k`. -/
theorem IsReverseDoublingWith.div_two_pow_mul_le (h : IsReverseDoublingWith C μ) (hC : 0 < C)
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (ball x r) / μ (ball x ((2 : ℝ) ^ k * r)) ≤ (C : ℝ≥0∞)⁻¹ ^ k := by
  let B := ball x r
  let Bk := ball x ((2 : ℝ) ^ k * r)
  change μ B / μ Bk ≤ (C : ℝ≥0∞)⁻¹ ^ k
  rcases eq_or_ne (μ Bk) 0 with h0 | h0
  · have hsub : B ⊆ Bk := ball_subset_ball (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two))
    have hB0 : μ B = 0 := nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq h0)
    simp [hB0]
  rcases eq_or_ne (μ Bk) ∞ with htop | htop
  · simp [htop]
  refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl htop)).mpr ?_
  have hC_ne0 : (C : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k (ENNReal.coe_ne_zero.mpr hC.ne')
  have hC_netop : (C : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  calc μ B
    _ = (C : ℝ≥0∞)⁻¹ ^ k * ((C : ℝ≥0∞) ^ k * μ B) := by
        rw [← ENNReal.inv_pow, ← mul_assoc, ENNReal.inv_mul_cancel hC_ne0 hC_netop, one_mul]
    _ ≤ (C : ℝ≥0∞)⁻¹ ^ k * μ Bk := mul_le_mul_right (h.ball_le_two_pow_mul k x hr) _

end ReverseDoublingBasic

section DyadicGeometricSums

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma ennreal_tsum_nat_add_one_mul_geometric {q : ℝ≥0} (hq : q < 1) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞) ^ (k + 1) =
      (q : ℝ≥0∞) / (1 - (q : ℝ≥0∞)) ^ 2 := by
  have hq_norm : ‖(q : ℝ)‖ < 1 := by
    simpa [Real.norm_of_nonneg q.coe_nonneg] using (hq : (q : ℝ) < 1)
  have hreal : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (k + 1))
      ((q : ℝ) / (1 - (q : ℝ)) ^ 2) := by
    have h0 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * (q : ℝ) ^ n) 1).mpr
      (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm)
    simpa [add_comm] using h0
  have hnn : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0) * q ^ (k + 1)) (q / (1 - q) ^ 2) := by
    refine NNReal.hasSum_coe.mp ?_
    simpa [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_sub hq.le] using hreal
  have heq := ENNReal.tsum_coe_eq hnn
  have hcoe : ((q / (1 - q) ^ 2 : ℝ≥0) : ℝ≥0∞) = (q : ℝ≥0∞) / (1 - (q : ℝ≥0∞)) ^ 2 := by
    rw [ENNReal.coe_div (pow_ne_zero 2 (tsub_pos_iff_lt.mpr hq).ne'), ENNReal.coe_pow,
      ENNReal.coe_sub, ENNReal.coe_one]
  simpa using heq.trans hcoe

private lemma ennreal_rpow_inv_sub_one_eq {C : ℝ≥0} (hC : 1 < C) {θ : ℝ} (hθ : 0 < θ) :
    ((C : ℝ≥0∞)⁻¹ ^ θ) * (1 - (C : ℝ≥0∞)⁻¹ ^ θ)⁻¹ = ((C : ℝ≥0∞) ^ θ - 1)⁻¹ := by
  let c : ℝ≥0 := C ^ θ
  have hc_gt : 1 < c := NNReal.one_lt_rpow hC hθ
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hc_eq : (C : ℝ≥0∞) ^ θ = (c : ℝ≥0∞) := (ENNReal.coe_rpow_of_nonneg C hθ.le).symm
  rw [ENNReal.inv_rpow, hc_eq]
  have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  rw [← ENNReal.mul_inv (.inl hc_ne0) (.inl ENNReal.coe_ne_top)]
  congr 1
  have hnn : c * (1 - c⁻¹) = c - 1 := by
    apply NNReal.coe_injective
    have hcR_ne0 : (c : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hc_pos).ne'
    rw [NNReal.coe_mul, NNReal.coe_sub (inv_le_one_of_one_le₀ hc_gt.le), NNReal.coe_one,
      NNReal.coe_inv, NNReal.coe_sub hc_gt.le, NNReal.coe_one, mul_sub, mul_one,
      mul_inv_cancel₀ hcR_ne0]
  calc (c : ℝ≥0∞) * (1 - (c : ℝ≥0∞)⁻¹)
    _ = ((c * (1 - c⁻¹) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_inv hc_pos.ne']
    _ = ((c - 1 : ℝ≥0) : ℝ≥0∞) := by rw [hnn]
    _ = (c : ℝ≥0∞) - 1 := by rw [ENNReal.coe_sub, ENNReal.coe_one]

private lemma ennreal_rpow_inv_div_sq_sub_one_eq {C : ℝ≥0} (hC : 1 < C) {θ : ℝ} (hθ : 0 < θ) :
    ((C : ℝ≥0∞)⁻¹ ^ θ) / (1 - (C : ℝ≥0∞)⁻¹ ^ θ) ^ 2 =
      (C : ℝ≥0∞) ^ θ / ((C : ℝ≥0∞) ^ θ - 1) ^ 2 := by
  let c : ℝ≥0 := C ^ θ
  have hc_gt : 1 < c := NNReal.one_lt_rpow hC hθ
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hc_eq : (C : ℝ≥0∞) ^ θ = (c : ℝ≥0∞) := (ENNReal.coe_rpow_of_nonneg C hθ.le).symm
  rw [ENNReal.inv_rpow, hc_eq]
  have hnn : c⁻¹ / (1 - c⁻¹) ^ 2 = c / (c - 1) ^ 2 := by
    apply NNReal.coe_injective
    have hcR : (0 : ℝ) < c := hc_pos
    have hc1R : (0 : ℝ) < (c : ℝ) - 1 := sub_pos.mpr hc_gt
    rw [NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
      NNReal.coe_sub (inv_le_one_of_one_le₀ hc_gt.le), NNReal.coe_one, NNReal.coe_inv,
      NNReal.coe_div, NNReal.coe_pow, NNReal.coe_sub hc_gt.le, NNReal.coe_one]
    field_simp [hcR.ne', hc1R.ne']
  calc (c : ℝ≥0∞)⁻¹ / (1 - (c : ℝ≥0∞)⁻¹) ^ 2
    _ = ((c⁻¹ / (1 - c⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        have hlt : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt
        rw [ENNReal.coe_div (pow_ne_zero 2 (tsub_pos_iff_lt.mpr hlt).ne'),
          ENNReal.coe_pow, ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_inv hc_pos.ne']
    _ = ((c / (c - 1) ^ 2 : ℝ≥0) : ℝ≥0∞) := by rw [hnn]
    _ = (c : ℝ≥0∞) / ((c : ℝ≥0∞) - 1) ^ 2 := by
        rw [ENNReal.coe_div (pow_ne_zero 2 (tsub_pos_iff_lt.mpr hc_gt).ne'), ENNReal.coe_pow,
          ENNReal.coe_sub, ENNReal.coe_one]

/-- Dyadic geometric series summation bound under strict reverse doubling (`1 < C`, `0 < θ`):
`∑' k : ℕ, (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ ≤ ((C : ℝ≥0∞) ^ θ - 1)⁻¹`. -/
theorem tsum_rpow_div_ball_two_pow_le {C : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingWith C μ) (hC : 1 < C) {θ : ℝ} (hθ : 0 < θ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    ∑' k : ℕ, (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ ≤
      ((C : ℝ≥0∞) ^ θ - 1)⁻¹ := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  let q : ℝ≥0∞ := (C : ℝ≥0∞)⁻¹ ^ θ
  have hterm : ∀ k : ℕ,
      (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ ≤ q ^ (k + 1) := fun k ↦ by
    calc (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ
      _ ≤ ((C : ℝ≥0∞)⁻¹ ^ (k + 1)) ^ θ :=
          ENNReal.rpow_le_rpow (h.div_two_pow_mul_le hC_pos (k + 1) x hr) hθ.le
      _ = q ^ (k + 1) := by
          dsimp [q]
          rw [← ENNReal.rpow_natCast ((C : ℝ≥0∞)⁻¹) (k + 1), ← ENNReal.rpow_mul, mul_comm,
            ENNReal.rpow_mul, ENNReal.rpow_natCast]
  calc ∑' k : ℕ, (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ
    _ ≤ ∑' k : ℕ, q ^ (k + 1) := tsum_le_tsum hterm
    _ = q * (1 - q)⁻¹ := ENNReal.tsum_geometric_add_one q
    _ = ((C : ℝ≥0∞) ^ θ - 1)⁻¹ := ennreal_rpow_inv_sub_one_eq hC hθ

/-- Finiteness of the dyadic geometric series `∑' k, (μ (ball x r) / μ (ball x (2^(k+1)*r))) ^ θ`
when `IsReverseDoublingWith C μ`, `1 < C`, and `0 < θ`. -/
theorem tsum_rpow_div_ball_two_pow_lt_top {C : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingWith C μ) (hC : 1 < C) {θ : ℝ} (hθ : 0 < θ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    ∑' k : ℕ, (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ < ∞ := by
  refine (tsum_rpow_div_ball_two_pow_le h hC hθ x hr).trans_lt ?_
  have h1C : (1 : ℝ≥0∞) < (C : ℝ≥0∞) ^ θ :=
    ENNReal.one_lt_rpow (ENNReal.one_lt_coe_iff.mpr hC) hθ
  exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr h1C)

/-- Weighted dyadic geometric series summation bound (used for weighted BMO commutator tails)
under strict reverse doubling (`1 < C`, `0 < θ`):
`∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ ≤
  (C : ℝ≥0∞) ^ θ / ((C : ℝ≥0∞) ^ θ - 1) ^ 2`. -/
theorem tsum_nat_add_one_mul_rpow_div_ball_two_pow_le {C : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingWith C μ) (hC : 1 < C) {θ : ℝ} (hθ : 0 < θ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ ≤
      (C : ℝ≥0∞) ^ θ / ((C : ℝ≥0∞) ^ θ - 1) ^ 2 := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  let qnn : ℝ≥0 := C⁻¹ ^ θ
  have hqnn_lt : qnn < 1 := NNReal.rpow_lt_one (inv_lt_one_of_one_lt₀ hC) hθ
  have hqnn_coe : (qnn : ℝ≥0∞) = (C : ℝ≥0∞)⁻¹ ^ θ := by
    dsimp [qnn]
    rw [ENNReal.coe_rpow_of_nonneg _ hθ.le, ENNReal.coe_inv hC_pos.ne']
  have hterm : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ≥0∞) * (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ ≤
        ((k + 1 : ℕ) : ℝ≥0∞) * (qnn : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    refine mul_le_mul_right ?_ _
    calc (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ
      _ ≤ ((C : ℝ≥0∞)⁻¹ ^ (k + 1)) ^ θ :=
          ENNReal.rpow_le_rpow (h.div_two_pow_mul_le hC_pos (k + 1) x hr) hθ.le
      _ = (qnn : ℝ≥0∞) ^ (k + 1) := by
          rw [hqnn_coe, ← ENNReal.rpow_natCast ((C : ℝ≥0∞)⁻¹) (k + 1), ← ENNReal.rpow_mul,
            mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]
  calc ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ
    _ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (qnn : ℝ≥0∞) ^ (k + 1) := tsum_le_tsum hterm
    _ = (qnn : ℝ≥0∞) / (1 - (qnn : ℝ≥0∞)) ^ 2 := ennreal_tsum_nat_add_one_mul_geometric hqnn_lt
    _ = (C : ℝ≥0∞) ^ θ / ((C : ℝ≥0∞) ^ θ - 1) ^ 2 := by
        rw [hqnn_coe]; exact ennreal_rpow_inv_div_sq_sub_one_eq hC hθ

/-- Finiteness of the weighted dyadic geometric series
`∑' k, ((k + 1 : ℕ) : ℝ≥0∞) * (μ (ball x r) / μ (ball x (2 ^ (k + 1) * r))) ^ θ` when `1 < C` and
`0 < θ`. -/
theorem tsum_nat_add_one_mul_rpow_div_ball_two_pow_lt_top {C : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingWith C μ) (hC : 1 < C) {θ : ℝ} (hθ : 0 < θ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) *
        (μ (ball x r) / μ (ball x ((2 : ℝ) ^ (k + 1) * r))) ^ θ < ∞ := by
  refine (tsum_nat_add_one_mul_rpow_div_ball_two_pow_le h hC hθ x hr).trans_lt ?_
  have h1C : (1 : ℝ≥0∞) < (C : ℝ≥0∞) ^ θ :=
    ENNReal.one_lt_rpow (ENNReal.one_lt_coe_iff.mpr hC) hθ
  have htop : (C : ℝ≥0∞) ^ θ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hθ.le ENNReal.coe_ne_top
  exact ENNReal.div_lt_top htop (pow_ne_zero 2 (tsub_pos_iff_lt.mpr h1C).ne')

end DyadicGeometricSums

/-! ### 2. Open-Ball Doubling Implies Reverse Doubling (`sec:mbs-normed-halfspace`) -/

section OpenBallDoublingBridges

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {D : ℝ≥0} {ν : Measure X}

/-- Open-ball $2$-doubling bridge from global closed-ball doubling (`IsDoublingMeasureWith D ν`):
`ν (ball x (2 * r)) ≤ (D : ℝ≥0∞) ^ 2 * ν (ball x r)` for every `x : X` and `0 < r`. -/
theorem IsDoublingMeasureWith.with_openBall_two_mul_le (h : IsDoublingMeasureWith D ν)
    (x : X) {r : ℝ} (hr : 0 < r) :
    ν (ball x (2 * r)) ≤ (D : ℝ≥0∞) ^ 2 * ν (ball x r) :=
  h.measure_ball_two_mul_le x hr

/-- Dyadic iteration of open-ball doubling:
`ν (ball x ((2 : ℝ) ^ k * r)) ≤ (D : ℝ≥0∞) ^ (2 * k) * ν (ball x r)` for `k : ℕ` and `0 < r`. -/
theorem IsDoublingMeasureWith.with_openBall_two_pow_mul_le (h : IsDoublingMeasureWith D ν)
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    ν (ball x ((2 : ℝ) ^ k * r)) ≤ (D : ℝ≥0∞) ^ (2 * k) * ν (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ν (ball x ((2 : ℝ) ^ (k + 1) * r))
      _ = ν (ball x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ (D : ℝ≥0∞) ^ 2 * ν (ball x ((2 : ℝ) ^ k * r)) :=
          h.with_openBall_two_mul_le x (by positivity)
      _ ≤ (D : ℝ≥0∞) ^ 2 * ((D : ℝ≥0∞) ^ (2 * k) * ν (ball x r)) := mul_le_mul_right ih _
      _ = (D : ℝ≥0∞) ^ (2 * (k + 1)) * ν (ball x r) := by
          rw [← mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]

end OpenBallDoublingBridges

section NormedGeometryHelpers

private lemma ball_shift_subset_sdiff_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    ball (x + ((3 / 2 : ℝ) * r) • u) (r / 4) ⊆ ball x (2 * r) \ ball x r := by
  let y := x + ((3 / 2 : ℝ) * r) • u
  have hyx : dist y x = 3 / 2 * r := by
    dsimp [y]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hu,
      mul_one]
  intro w hw
  rw [mem_ball] at hw
  refine ⟨mem_ball.mpr ?_, fun hbx ↦ ?_⟩
  · linarith [dist_triangle w y x]
  · rw [mem_ball] at hbx
    have htri := dist_triangle y w x
    rw [dist_comm y w] at htri
    linarith

private lemma ball_two_mul_subset_ball_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    ball x (2 * r) ⊆ ball (x + ((3 / 2 : ℝ) * r) • u) (4 * r) := by
  let y := x + ((3 / 2 : ℝ) * r) • u
  have hxy : dist x y = 3 / 2 * r := by
    dsimp [y]
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hu, mul_one]
  intro w hw
  rw [mem_ball] at hw ⊢
  linarith [dist_triangle w x y]

private lemma measure_ball_four_mul_le_of_isDoublingMeasureWith {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {D : ℝ≥0} {ν : Measure X} (h : IsDoublingMeasureWith D ν) (y : X)
    {r : ℝ} (hr : 0 < r) :
    ν (ball y (4 * r)) ≤ (D : ℝ≥0∞) ^ 8 * ν (ball y (r / 4)) := by
  have h4 : (4 : ℝ) * r = (2 : ℝ) ^ 4 * (r / 4) := by ring
  simpa only [h4, show 2 * 4 = 8 by norm_num] using
    h.with_openBall_two_pow_mul_le 4 y (by positivity : 0 < r / 4)

private lemma reverseDoubling_step_of_shell_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {D : ℝ≥0} (hD : 0 < D) {A B : Set α} (hAB : A ⊆ B) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) (hshell : ν B ≤ (D : ℝ≥0∞) ^ 8 * ν (B \ A)) :
    ((1 + D⁻¹ ^ 8 : ℝ≥0) : ℝ≥0∞) * ν A ≤ ν B := by
  have hD8_ne0 : (D : ℝ≥0∞) ^ 8 ≠ 0 := pow_ne_zero 8 (ENNReal.coe_ne_zero.mpr hD.ne')
  have hD8_netop : (D : ℝ≥0∞) ^ 8 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hann : ((D : ℝ≥0∞)⁻¹ ^ 8) * ν A ≤ ν (B \ A) := by
    calc ((D : ℝ≥0∞)⁻¹ ^ 8) * ν A
      _ ≤ ((D : ℝ≥0∞)⁻¹ ^ 8) * ν B := mul_le_mul_right (measure_mono hAB) _
      _ ≤ ((D : ℝ≥0∞)⁻¹ ^ 8) * ((D : ℝ≥0∞) ^ 8 * ν (B \ A)) := mul_le_mul_right hshell _
      _ = (((D : ℝ≥0∞) ^ 8)⁻¹ * (D : ℝ≥0∞) ^ 8) * ν (B \ A) := by
          rw [← ENNReal.inv_pow, mul_assoc]
      _ = ν (B \ A) := by rw [ENNReal.inv_mul_cancel hD8_ne0 hD8_netop, one_mul]
  have hsplit : ν B = ν A + ν (B \ A) := by
    rw [← measure_union disjoint_sdiff_self_right (hBm.diff hAm), union_sdiff_cancel hAB]
  have hcoe : ((1 + D⁻¹ ^ 8 : ℝ≥0) : ℝ≥0∞) = 1 + (D : ℝ≥0∞)⁻¹ ^ 8 := by
    rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_inv hD.ne']
  rw [hcoe, add_mul, one_mul, hsplit]
  exact add_le_add le_rfl hann

end NormedGeometryHelpers

section NormedSpaceReverseDoubling

/-- When `IsDoublingMeasureWith D ν` holds and at least one open ball of positive radius has
positive measure, `1 < 1 + D⁻¹ ^ 8`. -/
theorem IsDoublingMeasureWith.one_lt_one_add_inv_pow_eight {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {D : ℝ≥0} {ν : Measure X} (h : IsDoublingMeasureWith D ν)
    (hpos : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < ν (ball x₀ r₀)) :
    1 < 1 + D⁻¹ ^ 8 := by
  obtain ⟨x₀, r₀, hr₀, hν₀⟩ := hpos
  have hD : 0 < D := h.pos_of_exists_closedBall_pos
    ⟨x₀, r₀, hr₀, hν₀.trans_le (measure_mono ball_subset_closedBall)⟩
  exact lt_add_of_pos_right 1 (pow_pos (inv_pos.mpr hD) 8)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {D : ℝ≥0} {ν : Measure E}

/-- Global closed-ball doubling on a nontrivial real normed space implies open-ball reverse
doubling with explicit constant `1 + D⁻¹ ^ 8 > 1`, assuming at least one open ball of positive
radius has positive measure. -/
theorem IsDoublingMeasureWith.isReverseDoublingWith_normedSpace_of_exists_ball_pos
    (h : IsDoublingMeasureWith D ν) (hpos : ∃ (x₀ : E) (r₀ : ℝ), 0 < r₀ ∧ 0 < ν (ball x₀ r₀)) :
    IsReverseDoublingWith (1 + D⁻¹ ^ 8) ν := by
  obtain ⟨x₀, r₀, hr₀, hν₀⟩ := hpos
  have hD : 0 < D := h.pos_of_exists_closedBall_pos
    ⟨x₀, r₀, hr₀, hν₀.trans_le (measure_mono ball_subset_closedBall)⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let u : E := ‖v₀‖⁻¹ • v₀
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv₀
  rw [isReverseDoublingWith_iff]
  intro x r hr
  let y := x + ((3 / 2 : ℝ) * r) • u
  have hshell : ν (ball x (2 * r)) ≤ (D : ℝ≥0∞) ^ 8 * ν (ball x (2 * r) \ ball x r) := calc
    ν (ball x (2 * r)) ≤ ν (ball y (4 * r)) :=
        measure_mono (ball_two_mul_subset_ball_shift x hu hr)
    _ ≤ (D : ℝ≥0∞) ^ 8 * ν (ball y (r / 4)) :=
        measure_ball_four_mul_le_of_isDoublingMeasureWith h y hr
    _ ≤ (D : ℝ≥0∞) ^ 8 * ν (ball x (2 * r) \ ball x r) :=
        mul_le_mul_right (measure_mono (ball_shift_subset_sdiff_ball x hu hr)) _
  exact reverseDoubling_step_of_shell_bound hD (ball_subset_ball (by linarith))
    measurableSet_ball measurableSet_ball hshell

/-- Global closed-ball doubling on a nontrivial real normed space with an open-positive measure
implies open-ball reverse doubling with explicit constant `1 + D⁻¹ ^ 8 > 1`. -/
theorem IsDoublingMeasureWith.isReverseDoublingWith_normedSpace (h : IsDoublingMeasureWith D ν)
    [ν.IsOpenPosMeasure] :
    IsReverseDoublingWith (1 + D⁻¹ ^ 8) ν :=
  h.isReverseDoublingWith_normedSpace_of_exists_ball_pos
    ⟨0, 1, one_pos, isOpen_ball.measure_pos ν (nonempty_ball.mpr one_pos)⟩

/-- Every globally doubling open-positive measure on a nontrivial real normed space is reverse
doubling (`IsReverseDoubling ν`). -/
theorem IsDoublingMeasureWith.isReverseDoubling_normedSpace (h : IsDoublingMeasureWith D ν)
    [ν.IsOpenPosMeasure] :
    IsReverseDoubling ν :=
  h.isReverseDoublingWith_normedSpace.isReverseDoubling
    (h.one_lt_one_add_inv_pow_eight
      ⟨0, 1, one_pos, isOpen_ball.measure_pos ν (nonempty_ball.mpr one_pos)⟩)

end NormedSpaceReverseDoubling

section HalfSpaceReverseDoubling

variable {ι : Type*} [Fintype ι] {D : ℝ≥0} {ν : Measure (ι → ℝ)}

/-- **Half-space reverse doubling** (existential positivity form): if `ν` satisfies
`IsDoublingMeasureWith D ν` on `(ι → ℝ)` and some open ball has positive `ν`-measure, then the
restriction of `ν` to the open half-space `{y : ι → ℝ | 0 < y i₀}` satisfies
`IsReverseDoublingWith (1 + D⁻¹ ^ 8)` globally. -/
theorem IsDoublingMeasureWith.isReverseDoublingWith_restrict_halfSpace_of_exists_ball_pos
    (h : IsDoublingMeasureWith D ν) (i₀ : ι)
    (hpos : ∃ (x₀ : ι → ℝ) (r₀ : ℝ), 0 < r₀ ∧ 0 < ν (ball x₀ r₀)) :
    IsReverseDoublingWith (1 + D⁻¹ ^ 8) (ν.restrict {y : ι → ℝ | 0 < y i₀}) := by
  classical
  let H : Set (ι → ℝ) := {y : ι → ℝ | 0 < y i₀}
  have hHm : MeasurableSet H := (isOpen_lt continuous_const (continuous_apply i₀)).measurableSet
  obtain ⟨x₀, r₀, hr₀, hν₀⟩ := hpos
  have hD : 0 < D := h.pos_of_exists_closedBall_pos
    ⟨x₀, r₀, hr₀, hν₀.trans_le (measure_mono ball_subset_closedBall)⟩
  let u : ι → ℝ := Pi.single i₀ 1
  have hu : ‖u‖ = 1 := by simp [u, Pi.norm_single]
  rw [isReverseDoublingWith_iff]
  intro z r hr
  rw [Measure.restrict_apply measurableSet_ball, Measure.restrict_apply measurableSet_ball]
  rcases eq_empty_or_nonempty (ball z r ∩ H) with hempty | ⟨x, hxB, hxH⟩
  · have hempty' : ball z r ∩ {y : ι → ℝ | 0 < y i₀} = ∅ := hempty
    rw [hempty', measure_empty, mul_zero]
    exact zero_le
  have hzi₀ : -r < z i₀ := by
    have hcoord : |x i₀ - z i₀| ≤ ‖x - z‖ := norm_le_pi_norm (x - z) i₀
    have hxz : ‖x - z‖ < r := mem_ball.mp hxB
    have hlt : |x i₀ - z i₀| < r := hcoord.trans_lt hxz
    have := abs_lt.mp hlt
    linarith [show 0 < x i₀ from hxH]
  let y : ι → ℝ := z + ((3 / 2 : ℝ) * r) • u
  have hyi₀ : y i₀ = z i₀ + 3 / 2 * r := by simp [y, u]
  have hball_in_H : ball y (r / 4) ⊆ H := fun w hw ↦ by
    have hw_norm : |w i₀ - y i₀| ≤ ‖w - y‖ := norm_le_pi_norm (w - y) i₀
    have hw_lt : |w i₀ - y i₀| < r / 4 := hw_norm.trans_lt (mem_ball.mp hw)
    have := abs_lt.mp hw_lt
    change (0 : ℝ) < w i₀
    linarith
  have hsub_sdiff : ball y (r / 4) ⊆ (ball z (2 * r) ∩ H) \ (ball z r ∩ H) := fun w hw ↦ by
    have hws := ball_shift_subset_sdiff_ball z hu hr hw
    exact ⟨⟨hws.1, hball_in_H hw⟩, fun hmem ↦ hws.2 hmem.1⟩
  have hshell : ν (ball z (2 * r) ∩ H) ≤
      (D : ℝ≥0∞) ^ 8 * ν ((ball z (2 * r) ∩ H) \ (ball z r ∩ H)) := calc
    ν (ball z (2 * r) ∩ H) ≤ ν (ball z (2 * r)) := measure_mono inter_subset_left
    _ ≤ ν (ball y (4 * r)) := measure_mono (ball_two_mul_subset_ball_shift z hu hr)
    _ ≤ (D : ℝ≥0∞) ^ 8 * ν (ball y (r / 4)) :=
        measure_ball_four_mul_le_of_isDoublingMeasureWith h y hr
    _ ≤ (D : ℝ≥0∞) ^ 8 * ν ((ball z (2 * r) ∩ H) \ (ball z r ∩ H)) :=
        mul_le_mul_right (measure_mono hsub_sdiff) _
  exact reverseDoubling_step_of_shell_bound hD
    (inter_subset_inter_left H (ball_subset_ball (by linarith)))
    (measurableSet_ball.inter hHm) (measurableSet_ball.inter hHm) hshell

/-- **Half-space reverse doubling**: if `ν` is globally doubling and open-positive on `(ι → ℝ)`,
then `ν.restrict {y : ι → ℝ | 0 < y i₀}` satisfies `IsReverseDoublingWith (1 + D⁻¹ ^ 8)` with
`1 < 1 + D⁻¹ ^ 8`. -/
theorem IsDoublingMeasureWith.isReverseDoublingWith_restrict_halfSpace
    (h : IsDoublingMeasureWith D ν) [ν.IsOpenPosMeasure] (i₀ : ι) :
    IsReverseDoublingWith (1 + D⁻¹ ^ 8) (ν.restrict {y : ι → ℝ | 0 < y i₀}) :=
  h.isReverseDoublingWith_restrict_halfSpace_of_exists_ball_pos i₀
    ⟨0, 1, one_pos, isOpen_ball.measure_pos ν (nonempty_ball.mpr one_pos)⟩

/-- Explicit intersection inequality for half-space reverse doubling on `(ι → ℝ)`:
`((1 + D⁻¹ ^ 8 : ℝ≥0) : ℝ≥0∞) * ν (ball z r ∩ H) ≤ ν (ball z (2 * r) ∩ H)`
for every `z : ι → ℝ` and `0 < r`, where `H = {y | 0 < y i₀}`. -/
theorem IsDoublingMeasureWith.mul_inter_halfSpace_le (h : IsDoublingMeasureWith D ν)
    [ν.IsOpenPosMeasure] (i₀ : ι) (z : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ((1 + D⁻¹ ^ 8 : ℝ≥0) : ℝ≥0∞) * ν (ball z r ∩ {y : ι → ℝ | 0 < y i₀}) ≤
      ν (ball z (2 * r) ∩ {y : ι → ℝ | 0 < y i₀}) := by
  have hRD := h.isReverseDoublingWith_restrict_halfSpace i₀
  rw [isReverseDoublingWith_iff] at hRD
  have hstep := hRD z hr
  rwa [Measure.restrict_apply measurableSet_ball,
    Measure.restrict_apply measurableSet_ball] at hstep

end HalfSpaceReverseDoubling

/-! ### 3. The Five Muckenhoupt $A_p$ Ball Properties (`sec:mbs-muckenhoupt`) -/

section HaarAndDensityBridges

/-- Any density measure `μ.withDensity w` of an open-positive measure `μ` with an a.e. measurable,
a.e. positive weight `w` is open-positive (`IsOpenPosMeasure`). -/
theorem withDensity_isOpenPosMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) :
    (μ.withDensity w).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    have hball : 0 < μ (ball x r) := isOpen_ball.measure_pos μ (nonempty_ball.mpr hr)
    exact ((withDensity_ball_pos hw_meas hw_pos hball).trans_le (measure_mono hsub)).ne'

/-- Subset concentration inequality for $A_1(\mu)$ weights (`IsMuckenhouptOneWith C μ w`) on open
balls `ball x r` (`0 < r`) with `μ (ball x r) < ∞` and measurable `S ⊆ ball x r`:
`(μ S / μ (ball x r)) * (μ.withDensity w) (ball x r) ≤ (C : ℝ≥0∞) * (μ.withDensity w) S`. -/
theorem IsMuckenhouptOneWith.rpow_div_measure_mul_withDensity_ball_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {C : ℝ≥0} {μ : Measure X}
    {w : X → ℝ≥0∞} (h1 : IsMuckenhouptOneWith C μ w) {x : X} {r : ℝ}
    (hB_top : μ (ball x r) ≠ ∞) {S : Set X} (hSm : MeasurableSet S) (hSB : S ⊆ ball x r) :
    (μ S / μ (ball x r)) * (μ.withDensity w) (ball x r) ≤ (C : ℝ≥0∞) * (μ.withDensity w) S := by
  let B := ball x r
  rcases eq_or_ne (μ S) 0 with hS0 | hS0
  · simp [hS0]
  have hB0 : μ B ≠ 0 := fun h0 ↦ hS0 (nonpos_iff_eq_zero.mp ((measure_mono hSB).trans_eq h0))
  have hae : ∀ᵐ y ∂(μ.restrict S), ⨍⁻ z in B, w z ∂μ ≤ (C : ℝ≥0∞) * w y := by
    filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae (isMuckenhouptOneWith_iff.mp h1)]
      with y hyS hy1
    have havg : ⨍⁻ z in B, w z ∂μ ≤ TauCeti.uncenteredMaximalFunction μ w y := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction μ w (hSB hyS)
    exact havg.trans hy1
  have hint : μ S * ⨍⁻ z in B, w z ∂μ ≤ (C : ℝ≥0∞) * (μ.withDensity w) S := by
    calc μ S * ⨍⁻ z in B, w z ∂μ
      _ = ∫⁻ _ in S, (⨍⁻ z in B, w z ∂μ) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in S, (C : ℝ≥0∞) * w y ∂μ := lintegral_mono_ae hae
      _ = (C : ℝ≥0∞) * (μ.withDensity w) S := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, withDensity_apply _ hSm]
  calc (μ S / μ B) * (μ.withDensity w) B
    _ = (μ B)⁻¹ * μ S * (μ B * ⨍⁻ z in B, w z ∂μ) := by
        rw [ENNReal.div_eq_inv_mul, withDensity_apply _ measurableSet_ball,
          measure_mul_setLAverage _ hB_top]
    _ = ((μ B)⁻¹ * μ B) * (μ S * ⨍⁻ z in B, w z ∂μ) := by ring
    _ = μ S * ⨍⁻ z in B, w z ∂μ := by rw [ENNReal.inv_mul_cancel hB0 hB_top, one_mul]
    _ ≤ (C : ℝ≥0∞) * (μ.withDensity w) S := hint

/-- Subset concentration inequality for $A_1(\mu)$ weights (`IsMuckenhouptOne μ w`) in terms of
the canonical characteristic `muckenhouptOneConst μ w`. -/
theorem IsMuckenhouptOne.rpow_div_measure_mul_withDensity_ball_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) {x : X} {r : ℝ} (hB_top : μ (ball x r) ≠ ∞)
    {S : Set X} (hSm : MeasurableSet S) (hSB : S ⊆ ball x r) :
    (μ S / μ (ball x r)) * (μ.withDensity w) (ball x r) ≤
      muckenhouptOneConst μ w * (μ.withDensity w) S := by
  have hlt := (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have h1 : IsMuckenhouptOneWith (muckenhouptOneConst μ w).toNNReal μ w := by
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hlt.ne]
    exact ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul
      (isMuckenhouptOne_iff.mp hw).2.1
  simpa [ENNReal.coe_toNNReal hlt.ne] using
    h1.rpow_div_measure_mul_withDensity_ball_le hB_top hSm hSB

/-- Global closed-ball doubling of `μ.withDensity w` for $w \in A_1(\mu)$ with explicit constant
`(muckenhouptOneConst μ w).toNNReal * D ^ 3`. -/
theorem IsMuckenhouptOne.isDoublingMeasureWith_withDensity {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {D : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) :
    IsDoublingMeasureWith ((muckenhouptOneConst μ w).toNNReal * D ^ 3) (μ.withDensity w) := by
  have hlt := (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  rw [isDoublingMeasureWith_iff]
  intro x r hr
  have h4r : 0 < 4 * r := by positivity
  obtain ⟨hB0, _⟩ := hball x hr
  obtain ⟨hB4_pos, hB4_top⟩ := hball x h4r
  have hvol : μ (ball x (4 * r)) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball x r) :=
    (measure_mono ball_subset_closedBall).trans (hD.measure_closedBall_four_mul_le_ball x hr)
  have hD_pos : 0 < D := hD.pos_of_exists_closedBall_pos
    ⟨x, r, hr, hB0.trans_le (measure_mono ball_subset_closedBall)⟩
  have hconc := hw.rpow_div_measure_mul_withDensity_ball_le hB4_top.ne measurableSet_ball
    (ball_subset_ball (by linarith))
  have hD3_ne0 : (D : ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hD_pos.ne')
  have hD3_netop : (D : ℝ≥0∞) ^ 3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hratio : ((D : ℝ≥0∞) ^ 3)⁻¹ ≤ μ (ball x r) / μ (ball x (4 * r)) := by
    rw [ENNReal.div_eq_inv_mul]
    calc ((D : ℝ≥0∞) ^ 3)⁻¹
      _ = ((D : ℝ≥0∞) ^ 3)⁻¹ * ((μ (ball x (4 * r)))⁻¹ * μ (ball x (4 * r))) := by
          rw [ENNReal.inv_mul_cancel hB4_pos.ne' hB4_top.ne, mul_one]
      _ ≤ ((D : ℝ≥0∞) ^ 3)⁻¹ * ((μ (ball x (4 * r)))⁻¹ * ((D : ℝ≥0∞) ^ 3 * μ (ball x r))) :=
          mul_le_mul_right (mul_le_mul_right hvol _) _
      _ = (((D : ℝ≥0∞) ^ 3)⁻¹ * (D : ℝ≥0∞) ^ 3) * ((μ (ball x (4 * r)))⁻¹ * μ (ball x r)) := by
          ring
      _ = (μ (ball x (4 * r)))⁻¹ * μ (ball x r) := by
          rw [ENNReal.inv_mul_cancel hD3_ne0 hD3_netop, one_mul]
  calc (μ.withDensity w) (closedBall x (2 * r))
    _ ≤ (D : ℝ≥0∞) ^ 3 * (((D : ℝ≥0∞) ^ 3)⁻¹ * (μ.withDensity w) (ball x (4 * r))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hD3_ne0 hD3_netop, one_mul]
        exact measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ (D : ℝ≥0∞) ^ 3 * (muckenhouptOneConst μ w * (μ.withDensity w) (ball x r)) :=
        mul_le_mul_right ((mul_le_mul_left hratio _).trans hconc) _
    _ ≤ (((muckenhouptOneConst μ w).toNNReal * D ^ 3 : ℝ≥0) : ℝ≥0∞) *
          (μ.withDensity w) (closedBall x r) := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hlt.ne, ENNReal.coe_pow,
          show (D : ℝ≥0∞) ^ 3 * (muckenhouptOneConst μ w * (μ.withDensity w) (ball x r)) =
            (muckenhouptOneConst μ w * (D : ℝ≥0∞) ^ 3) * (μ.withDensity w) (ball x r) by ring]
        exact mul_le_mul_right (measure_mono ball_subset_closedBall) _

end HaarAndDensityBridges

section MuckenhouptFiveProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma addHaar_ball_div_mul {x : E} {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    μ (ball x r) / μ (ball x (lam * r)) = (ENNReal.ofReal (lam ^ finrank ℝ E))⁻¹ := by
  have hvol : μ (ball x (lam * r)) = ENNReal.ofReal (lam ^ finrank ℝ E) * μ (ball x r) := by
    rw [Measure.addHaar_ball_mul_of_pos μ x hlam r, Measure.addHaar_ball_center μ x]
  have hlam_pos : ENNReal.ofReal (lam ^ finrank ℝ E) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hlam _)).ne'
  rw [hvol, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inl hlam_pos) (.inl ENNReal.ofReal_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne, mul_one]

/-- **(d) Polynomial ball scaling for $A_p$ weights (`1 < p`)**: for `w ∈ A_p(μ)`, `x : E`,
`0 < r`, and `1 ≤ lam`,
`(μ.withDensity w) (ball x (lam * r)) ≤
  muckenhouptConst μ p w * ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) *
    (μ.withDensity w) (ball x r)`. -/
theorem IsMuckenhouptWeight.withDensity_ball_rpow_le {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (x : E) {r lam : ℝ} (hr : 0 < r) (hlam : 1 ≤ lam) :
    (μ.withDensity w) (ball x (lam * r)) ≤
      muckenhouptConst μ p w * ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) *
        (μ.withDensity w) (ball x r) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hconc := hw.rpow_div_measure_mul_withDensity_ball_le hp (by positivity : 0 < lam * r)
    (measure_ball_pos μ x (by positivity)) measure_ball_lt_top.ne measurableSet_ball
    (ball_subset_ball (le_mul_of_one_le_left hr.le hlam))
  rw [addHaar_ball_div_mul hr hlam_pos, ENNReal.inv_rpow] at hconc
  have hpow_eq : ENNReal.ofReal (lam ^ finrank ℝ E) ^ p =
      ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) := by
    rw [ENNReal.ofReal_rpow_of_pos (pow_pos hlam_pos _)]
    congr 1
    rw [← Real.rpow_natCast lam (finrank ℝ E), ← Real.rpow_mul hlam_pos.le]
  rw [hpow_eq] at hconc
  have hfac_ne0 : ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlam_pos _)).ne'
  calc (μ.withDensity w) (ball x (lam * r))
    _ = ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) *
          ((ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)))⁻¹ *
            (μ.withDensity w) (ball x (lam * r))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hfac_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) *
          (muckenhouptConst μ p w * (μ.withDensity w) (ball x r)) := mul_le_mul_right hconc _
    _ = muckenhouptConst μ p w * ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) *
          (μ.withDensity w) (ball x r) := by ring

/-- **(d) Polynomial ball scaling for $A_1$ weights (`IsMuckenhouptOneWith`)**: for `0 < r` and
`1 ≤ lam`,
`(μ.withDensity w) (ball x (lam * r)) ≤
  (C : ℝ≥0∞) * ENNReal.ofReal (lam ^ finrank ℝ E) * (μ.withDensity w) (ball x r)`. -/
theorem IsMuckenhouptOneWith.withDensity_ball_rpow_le {C : ℝ≥0} {w : E → ℝ≥0∞}
    (h1 : IsMuckenhouptOneWith C μ w) (x : E) {r lam : ℝ} (hr : 0 < r) (hlam : 1 ≤ lam) :
    (μ.withDensity w) (ball x (lam * r)) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (lam ^ finrank ℝ E) * (μ.withDensity w) (ball x r) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hsub : ball x r ⊆ ball x (lam * r) := ball_subset_ball (le_mul_of_one_le_left hr.le hlam)
  have hconc := h1.rpow_div_measure_mul_withDensity_ball_le (x := x) (r := lam * r)
    measure_ball_lt_top.ne measurableSet_ball hsub
  rw [addHaar_ball_div_mul hr hlam_pos] at hconc
  have hfac_ne0 : ENNReal.ofReal (lam ^ finrank ℝ E) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hlam_pos _)).ne'
  calc (μ.withDensity w) (ball x (lam * r))
    _ = ENNReal.ofReal (lam ^ finrank ℝ E) *
          ((ENNReal.ofReal (lam ^ finrank ℝ E))⁻¹ * (μ.withDensity w) (ball x (lam * r))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hfac_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (lam ^ finrank ℝ E) * ((C : ℝ≥0∞) * (μ.withDensity w) (ball x r)) :=
        mul_le_mul_right hconc _
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (lam ^ finrank ℝ E) * (μ.withDensity w) (ball x r) := by ring

/-- **(d) Polynomial ball scaling for $A_1$ weights (`IsMuckenhouptOne`)**: for `w ∈ A_1(μ)`,
`x : E`, `0 < r`, and `1 ≤ lam`,
`(μ.withDensity w) (ball x (lam * r)) ≤
  muckenhouptOneConst μ w * ENNReal.ofReal (lam ^ finrank ℝ E) * (μ.withDensity w) (ball x r)`. -/
theorem IsMuckenhouptOne.withDensity_ball_rpow_le {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) (x : E) {r lam : ℝ} (hr : 0 < r) (hlam : 1 ≤ lam) :
    (μ.withDensity w) (ball x (lam * r)) ≤
      muckenhouptOneConst μ w * ENNReal.ofReal (lam ^ finrank ℝ E) *
        (μ.withDensity w) (ball x r) := by
  have hlt := (isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have h1 : IsMuckenhouptOneWith (muckenhouptOneConst μ w).toNNReal μ w := by
    rw [isMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hlt.ne]
    exact ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul
      (isMuckenhouptOne_iff.mp hw).2.1
  simpa [ENNReal.coe_toNNReal hlt.ne] using h1.withDensity_ball_rpow_le x hr hlam

/-- **(d) Polynomial ball scaling for $A_\infty$ weights**: for `w ∈ A_∞(μ)`, there exist
`K : ℝ≥0` (`0 < K`) and `s : ℝ` (`0 < s`) such that
`(μ.withDensity w) (ball x (lam * r)) ≤
  (K : ℝ≥0∞) * ENNReal.ofReal (lam ^ s) * (μ.withDensity w) (ball x r)`
for all `x : E`, `0 < r`, and `1 ≤ lam`. -/
theorem IsMuckenhouptInfty.exists_withDensity_ball_rpow_le {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) :
    ∃ (K : ℝ≥0) (s : ℝ), 0 < K ∧ 0 < s ∧ ∀ (x : E) {r lam : ℝ}, 0 < r → 1 ≤ lam →
      (μ.withDensity w) (ball x (lam * r)) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal (lam ^ s) * (μ.withDensity w) (ball x r) := by
  obtain ⟨p, hp, h⟩ := isMuckenhouptInfty_iff.mp hw
  let K : ℝ≥0 := Max.max (muckenhouptConst μ p w).toNNReal 1
  let s : ℝ := Max.max ((finrank ℝ E : ℝ) * p) 1
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨K, s, hK_pos, hs_pos, fun x r lam hr hlam ↦ ?_⟩
  have hK : muckenhouptConst μ p w ≤ (K : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal h.2.2.ne]
    exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hs : lam ^ ((finrank ℝ E : ℝ) * p) ≤ lam ^ s :=
    Real.rpow_le_rpow_of_exponent_le hlam (le_max_left _ _)
  calc (μ.withDensity w) (ball x (lam * r))
    _ ≤ muckenhouptConst μ p w * ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) *
          (μ.withDensity w) (ball x r) := h.withDensity_ball_rpow_le hp x hr hlam
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (lam ^ s) * (μ.withDensity w) (ball x r) := by
        gcongr

/-- **(a) Sharp open-ball doubling for $A_p$ weights (`1 < p`)**:
`(μ.withDensity w) (ball x (2 * r)) ≤
  muckenhouptConst μ p w * ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) * p)) *
    (μ.withDensity w) (ball x r)`. -/
theorem IsMuckenhouptWeight.withDensity_ball_two_mul_le {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (x : E) {r : ℝ} (hr : 0 < r) :
    (μ.withDensity w) (ball x (2 * r)) ≤
      muckenhouptConst μ p w * ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ) * p)) *
        (μ.withDensity w) (ball x r) :=
  hw.withDensity_ball_rpow_le hp x hr one_le_two

/-- **(a) Sharp open-ball doubling for $A_1$ weights**:
`(μ.withDensity w) (ball x (2 * r)) ≤
  muckenhouptOneConst μ w * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
    (μ.withDensity w) (ball x r)`. -/
theorem IsMuckenhouptOne.withDensity_ball_two_mul_le {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) (x : E) {r : ℝ} (hr : 0 < r) :
    (μ.withDensity w) (ball x (2 * r)) ≤
      muckenhouptOneConst μ w * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
        (μ.withDensity w) (ball x r) :=
  hw.withDensity_ball_rpow_le x hr one_le_two

/-- **(a) Open-ball doubling for $A_\infty$ weights**: there exists `C : ℝ≥0` (`0 < C`) such that
`(μ.withDensity w) (ball x (2 * r)) ≤ (C : ℝ≥0∞) * (μ.withDensity w) (ball x r)` for all `x : E`
and `0 < r`. -/
theorem IsMuckenhouptInfty.withDensity_ball_two_mul_le {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (x : E) {r : ℝ}, 0 < r →
      (μ.withDensity w) (ball x (2 * r)) ≤ (C : ℝ≥0∞) * (μ.withDensity w) (ball x r) := by
  obtain ⟨K, s, hK, _, hpow⟩ := hw.exists_withDensity_ball_rpow_le
  refine ⟨K * Real.toNNReal ((2 : ℝ) ^ s), mul_pos hK (Real.toNNReal_pos.mpr (by positivity)),
    fun x r hr ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
  exact hpow x hr one_le_two

/-- **(e) $A_\infty$ subset-concentration inequality for $A_p$ weights (`1 < p`)**:
there exist `C : ℝ≥0` (`0 < C`) and `δ : ℝ` (`0 < δ`) such that for every open ball `ball x r`
(`0 < r`) and every measurable `S ⊆ ball x r`,
`(μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤ C * (μ S / μ (ball x r)) ^ δ`. -/
theorem IsMuckenhouptWeight.exists_subset_bound {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) :
    ∃ (C : ℝ≥0) (δ : ℝ), 0 < C ∧ 0 < δ ∧ ∀ (x : E) {r : ℝ}, 0 < r → ∀ {S : Set E},
      MeasurableSet S → S ⊆ ball x r →
        (μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤
          (C : ℝ≥0∞) * (μ S / μ (ball x r)) ^ δ :=
  (hw.isMuckenhouptInfty hp).exists_subset_bound

/-- **(e) $A_\infty$ subset-concentration inequality for $A_1$ weights**. -/
theorem IsMuckenhouptOne.exists_subset_bound {w : E → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) :
    ∃ (C : ℝ≥0) (δ : ℝ), 0 < C ∧ 0 < δ ∧ ∀ (x : E) {r : ℝ}, 0 < r → ∀ {S : Set E},
      MeasurableSet S → S ⊆ ball x r →
        (μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤
          (C : ℝ≥0∞) * (μ S / μ (ball x r)) ^ δ :=
  hw.isMuckenhouptInfty.exists_subset_bound

section NontrivialNormedMuckenhoupt

variable [Nontrivial E]

private lemma withDensity_closedBall_eq_ball (w : E → ℝ≥0∞) (x : E) (r : ℝ) :
    (μ.withDensity w) (closedBall x r) = (μ.withDensity w) (ball x r) := by
  have hdiff_zero : (μ.withDensity w) (closedBall x r \ ball x r) = 0 := by
    rw [closedBall_sdiff_ball]
    exact withDensity_absolutelyContinuous μ w (Measure.addHaar_sphere μ x r)
  have hsplit : (μ.withDensity w) (closedBall x r) =
      (μ.withDensity w) (ball x r) + (μ.withDensity w) (closedBall x r \ ball x r) := by
    rw [← measure_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_ball),
      union_sdiff_cancel ball_subset_closedBall]
  rw [hsplit, hdiff_zero, add_zero]

/-- **(d) Closed-ball polynomial scaling for $A_p$ weights (`1 < p`)** on nontrivial
finite-dimensional real normed spaces. -/
theorem IsMuckenhouptWeight.withDensity_closedBall_rpow_le {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (x : E) {r lam : ℝ} (hr : 0 < r) (hlam : 1 ≤ lam) :
    (μ.withDensity w) (closedBall x (lam * r)) ≤
      muckenhouptConst μ p w * ENNReal.ofReal (lam ^ ((finrank ℝ E : ℝ) * p)) *
        (μ.withDensity w) (closedBall x r) := by
  rw [withDensity_closedBall_eq_ball, withDensity_closedBall_eq_ball]
  exact hw.withDensity_ball_rpow_le hp x hr hlam

/-- **(d) Closed-ball polynomial scaling for $A_1$ weights** on nontrivial finite-dimensional real
normed spaces. -/
theorem IsMuckenhouptOne.withDensity_closedBall_rpow_le {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) (x : E) {r lam : ℝ} (hr : 0 < r) (hlam : 1 ≤ lam) :
    (μ.withDensity w) (closedBall x (lam * r)) ≤
      muckenhouptOneConst μ w * ENNReal.ofReal (lam ^ finrank ℝ E) *
        (μ.withDensity w) (closedBall x r) := by
  rw [withDensity_closedBall_eq_ball, withDensity_closedBall_eq_ball]
  exact hw.withDensity_ball_rpow_le x hr hlam

/-- **(b) Open-ball reverse doubling for $A_p$ weights (`1 < p`)**: there exists `C : ℝ≥0`
(`1 < C`) with `IsReverseDoublingWith C (μ.withDensity w)`. -/
theorem IsMuckenhouptWeight.exists_isReverseDoublingWith {p : ℝ} (hp : 1 < p) {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) :
    ∃ C : ℝ≥0, 1 < C ∧ IsReverseDoublingWith C (μ.withDensity w) := by
  let D : ℝ≥0 := (muckenhouptConst μ p w).toNNReal * (2 ^ finrank ℝ E) ^ (3 * p)
  have hdoub : IsDoublingMeasureWith D (μ.withDensity w) :=
    hw.isDoublingMeasureWith_withDensity (isDoublingMeasureWith_addHaar μ)
      (fun x _ hr ↦ ⟨measure_ball_pos μ x hr, measure_ball_lt_top⟩) hp
  have hpos : ∃ (x₀ : E) (r₀ : ℝ), 0 < r₀ ∧ 0 < (μ.withDensity w) (ball x₀ r₀) :=
    ⟨0, 1, one_pos, hw.withDensity_ball_pos (measure_ball_pos μ 0 one_pos)⟩
  exact ⟨1 + D⁻¹ ^ 8, hdoub.one_lt_one_add_inv_pow_eight hpos,
    hdoub.isReverseDoublingWith_normedSpace_of_exists_ball_pos hpos⟩

/-- **(b) Open-ball reverse doubling for $A_1$ weights**: there exists `C : ℝ≥0` (`1 < C`) with
`IsReverseDoublingWith C (μ.withDensity w)`. -/
theorem IsMuckenhouptOne.exists_isReverseDoublingWith {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) :
    ∃ C : ℝ≥0, 1 < C ∧ IsReverseDoublingWith C (μ.withDensity w) :=
  (hw.isMuckenhouptWeight one_lt_two).exists_isReverseDoublingWith one_lt_two

/-- **(b) Open-ball reverse doubling for $A_\infty$ weights**: there exists `C : ℝ≥0` (`1 < C`)
with `IsReverseDoublingWith C (μ.withDensity w)`. -/
theorem IsMuckenhouptInfty.exists_isReverseDoublingWith {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) :
    ∃ C : ℝ≥0, 1 < C ∧ IsReverseDoublingWith C (μ.withDensity w) := by
  obtain ⟨p, hp, h⟩ := isMuckenhouptInfty_iff.mp hw
  exact h.exists_isReverseDoublingWith hp

/-- **(c) Closed-ball transfer for `IsReverseHolderWith`** on nontrivial finite-dimensional real
normed spaces with additive Haar measure. -/
theorem IsReverseHolderWith.closedBall_le {s : ℝ} {C : ℝ≥0} {w : E → ℝ≥0∞}
    (hRH : IsReverseHolderWith μ s C w) (x : E) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in closedBall x r, w y ^ s ∂μ) ^ (1 / s) ≤
      (C : ℝ≥0∞) * ⨍⁻ y in closedBall x r, w y ∂μ := by
  have hres : μ.restrict (closedBall x r) = μ.restrict (ball x r) := by
    refine Measure.restrict_congr_set (ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_)
      (Measure.addHaar_sphere μ x r)))
    change ¬ (y ∈ closedBall x r ↔ y ∈ ball x r) at hy
    rw [mem_closedBall, mem_ball] at hy
    by_cases hle : dist y x ≤ r
    · exact mem_sphere.mpr (le_antisymm hle (not_lt.mp fun hlt ↦ hy ⟨fun _ ↦ hlt, fun _ ↦ hle⟩))
    · exact False.elim (hy ⟨fun h ↦ (hle h).elim, fun h ↦ (hle h.le).elim⟩)
  simp only [setLAverage_eq, hres]
  simpa only [setLAverage_eq] using (isReverseHolderWith_iff.mp hRH) x hr

/-- **(c) Reverse Hölder open- and closed-ball wrapper for $A_p$ weights (`1 < p`)**. -/
theorem IsMuckenhouptWeight.exists_reverseHolder_ball_and_closedBall {p : ℝ} (hp : 1 < p)
    {w : E → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) :
    ∃ (s : ℝ) (C : ℝ≥0), 1 < s ∧ 0 < C ∧ IsReverseHolderWith μ s C w ∧
      ∀ (x : E) {r : ℝ}, 0 < r →
        (⨍⁻ y in closedBall x r, w y ^ s ∂μ) ^ (1 / s) ≤
          (C : ℝ≥0∞) * ⨍⁻ y in closedBall x r, w y ∂μ := by
  obtain ⟨s, C, hs, hC, hRH⟩ := exists_reverseHolder_of_isMuckenhouptWeight hp hw
  exact ⟨s, C, hs, hC, hRH, fun x _ hr ↦ hRH.closedBall_le x hr⟩

/-- **(c) Reverse Hölder open- and closed-ball wrapper for $A_1$ weights**. -/
theorem IsMuckenhouptOne.exists_reverseHolder_ball_and_closedBall {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) :
    ∃ (s : ℝ) (C : ℝ≥0), 1 < s ∧ 0 < C ∧ IsReverseHolderWith μ s C w ∧
      ∀ (x : E) {r : ℝ}, 0 < r →
        (⨍⁻ y in closedBall x r, w y ^ s ∂μ) ^ (1 / s) ≤
          (C : ℝ≥0∞) * ⨍⁻ y in closedBall x r, w y ∂μ :=
  (hw.isMuckenhouptWeight one_lt_two).exists_reverseHolder_ball_and_closedBall one_lt_two

/-- **(c) Reverse Hölder open- and closed-ball wrapper for $A_\infty$ weights**. -/
theorem IsMuckenhouptInfty.exists_reverseHolder_ball_and_closedBall {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) :
    ∃ (s : ℝ) (C : ℝ≥0), 1 < s ∧ 0 < C ∧ IsReverseHolderWith μ s C w ∧
      ∀ (x : E) {r : ℝ}, 0 < r →
        (⨍⁻ y in closedBall x r, w y ^ s ∂μ) ^ (1 / s) ≤
          (C : ℝ≥0∞) * ⨍⁻ y in closedBall x r, w y ∂μ := by
  obtain ⟨p, hp, h⟩ := isMuckenhouptInfty_iff.mp hw
  exact h.exists_reverseHolder_ball_and_closedBall hp

/-- **(e) Closed-ball $A_\infty$ subset-concentration inequality** on nontrivial
finite-dimensional real normed spaces with additive Haar measure. -/
theorem IsMuckenhouptInfty.exists_subset_bound_closedBall {w : E → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) :
    ∃ (C : ℝ≥0) (δ : ℝ), 0 < C ∧ 0 < δ ∧ ∀ (x : E) {r : ℝ}, 0 < r → ∀ {S : Set E},
      MeasurableSet S → S ⊆ closedBall x r →
        (μ.withDensity w) S / (μ.withDensity w) (closedBall x r) ≤
          (C : ℝ≥0∞) * (μ S / μ (closedBall x r)) ^ δ := by
  obtain ⟨C, δ, hC, hδ, hsub⟩ := hw.exists_subset_bound
  refine ⟨C, δ, hC, hδ, fun x r hr S hSm hSB ↦ ?_⟩
  have hS_inter : S \ (S ∩ ball x r) ⊆ sphere x r := fun y ⟨hyS, hyN⟩ ↦ by
    have hyc : y ∈ closedBall x r := hSB hyS
    have hyn : y ∉ ball x r := fun hyb ↦ hyN ⟨hyS, hyb⟩
    exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hyc) (not_lt.mp (by simpa using hyn)))
  have hμ_null : μ (S \ (S ∩ ball x r)) = 0 :=
    measure_mono_null hS_inter (Measure.addHaar_sphere μ x r)
  have hw_null : (μ.withDensity w) (S \ (S ∩ ball x r)) = 0 :=
    withDensity_absolutelyContinuous μ w hμ_null
  have hμ_S : μ S = μ (S ∩ ball x r) := by
    have hsp : μ S = μ (S ∩ ball x r) + μ (S \ (S ∩ ball x r)) := by
      rw [← measure_union disjoint_sdiff_self_right (hSm.diff (hSm.inter measurableSet_ball)),
        union_sdiff_cancel inter_subset_left]
    rw [hsp, hμ_null, add_zero]
  have hw_S : (μ.withDensity w) S = (μ.withDensity w) (S ∩ ball x r) := by
    have hsp : (μ.withDensity w) S =
        (μ.withDensity w) (S ∩ ball x r) + (μ.withDensity w) (S \ (S ∩ ball x r)) := by
      rw [← measure_union disjoint_sdiff_self_right (hSm.diff (hSm.inter measurableSet_ball)),
        union_sdiff_cancel inter_subset_left]
    rw [hsp, hw_null, add_zero]
  rw [hw_S, hμ_S, withDensity_closedBall_eq_ball, Measure.addHaar_closedBall_eq_addHaar_ball]
  exact hsub x hr (hSm.inter measurableSet_ball) inter_subset_right

end NontrivialNormedMuckenhoupt

section HalfSpaceMuckenhoupt

variable {ι : Type*} [Fintype ι]

/-- Half-space open-ball reverse doubling for `volume.withDensity w` when `w ∈ A_p` (`1 < p`)
on `(ι → ℝ)`. -/
theorem IsMuckenhouptWeight.exists_isReverseDoublingWith_restrict_halfSpace (i₀ : ι)
    {p : ℝ} (hp : 1 < p) {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptWeight (volume : Measure (ι → ℝ)) p w) :
    ∃ C : ℝ≥0, 1 < C ∧
      IsReverseDoublingWith C ((volume.withDensity w).restrict {y : ι → ℝ | 0 < y i₀}) := by
  let D : ℝ≥0 := (muckenhouptConst volume p w).toNNReal * (2 ^ Fintype.card ι) ^ (3 * p)
  have hdoub : IsDoublingMeasureWith D (volume.withDensity w) :=
    hw.isDoublingMeasureWith_withDensity isDoublingMeasureWith_volume_pi
      (fun x _ hr ↦ ⟨measure_ball_pos volume x hr, measure_ball_lt_top⟩) hp
  have hpos : ∃ (x₀ : ι → ℝ) (r₀ : ℝ), 0 < r₀ ∧ 0 < (volume.withDensity w) (ball x₀ r₀) :=
    ⟨0, 1, one_pos, hw.withDensity_ball_pos (measure_ball_pos volume 0 one_pos)⟩
  exact ⟨1 + D⁻¹ ^ 8, hdoub.one_lt_one_add_inv_pow_eight hpos,
    hdoub.isReverseDoublingWith_restrict_halfSpace_of_exists_ball_pos i₀ hpos⟩

/-- Half-space open-ball reverse doubling for `volume.withDensity w` when `w ∈ A_1` on `(ι → ℝ)`.
-/
theorem IsMuckenhouptOne.exists_isReverseDoublingWith_restrict_halfSpace (i₀ : ι)
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne (volume : Measure (ι → ℝ)) w) :
    ∃ C : ℝ≥0, 1 < C ∧
      IsReverseDoublingWith C ((volume.withDensity w).restrict {y : ι → ℝ | 0 < y i₀}) :=
  (hw.isMuckenhouptWeight one_lt_two).exists_isReverseDoublingWith_restrict_halfSpace
    i₀ one_lt_two

/-- Half-space open-ball reverse doubling for `volume.withDensity w` when `w ∈ A_\infty` on
`(ι → ℝ)`. -/
theorem IsMuckenhouptInfty.exists_isReverseDoublingWith_restrict_halfSpace (i₀ : ι)
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty (volume : Measure (ι → ℝ)) w) :
    ∃ C : ℝ≥0, 1 < C ∧
      IsReverseDoublingWith C ((volume.withDensity w).restrict {y : ι → ℝ | 0 < y i₀}) := by
  obtain ⟨p, hp, h⟩ := isMuckenhouptInfty_iff.mp hw
  exact h.exists_isReverseDoublingWith_restrict_halfSpace i₀ hp

end HalfSpaceMuckenhoupt

end MuckenhouptFiveProperties

/-! ### 4. Positive and Negative Sharpness Witnesses (`sec:mbs-witnesses`) -/

section Witnesses

/-- Positive witness on `ℝ`: the power weight `realPowerWeight (1 / 2) x = ‖x‖ₑ ^ (1 / 2)` belongs
to `IsMuckenhouptWeight volume 2`. -/
theorem isMuckenhouptWeight_two_realPowerWeight_half :
    IsMuckenhouptWeight (volume : Measure ℝ) 2 (realPowerWeight (1 / 2)) :=
  isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num)

/-- Positive reverse-doubling witness on `ℝ`: `volume.withDensity (realPowerWeight (1 / 2))`
satisfies `IsReverseDoublingWith C` for an explicit constant `1 < C`. -/
theorem exists_isReverseDoublingWith_withDensity_realPowerWeight_half :
    ∃ C : ℝ≥0, 1 < C ∧
      IsReverseDoublingWith C ((volume : Measure ℝ).withDensity (realPowerWeight (1 / 2))) :=
  isMuckenhouptWeight_two_realPowerWeight_half.exists_isReverseDoublingWith one_lt_two

/-- Positive polynomial ball-scaling witness on `ℝ`:
`volume.withDensity (realPowerWeight (1 / 2))` scales polynomially with exponent `1 * 2 = 2` on
dilated balls (`1 ≤ lam`). -/
theorem withDensity_realPowerWeight_half_ball_rpow_le (x : ℝ) {r lam : ℝ} (hr : 0 < r)
    (hlam : 1 ≤ lam) :
    ((volume : Measure ℝ).withDensity (realPowerWeight (1 / 2))) (ball x (lam * r)) ≤
      muckenhouptConst (volume : Measure ℝ) 2 (realPowerWeight (1 / 2)) *
        ENNReal.ofReal (lam ^ 2) *
        ((volume : Measure ℝ).withDensity (realPowerWeight (1 / 2))) (ball x r) := by
  have h := isMuckenhouptWeight_two_realPowerWeight_half.withDensity_ball_rpow_le
    one_lt_two x hr hlam
  simpa only [Module.finrank_self, Nat.cast_one, one_mul, Real.rpow_two] using h

/-- Positive exact-constant witness: Lebesgue measure on `ℝ` satisfies `IsReverseDoublingWith 2`.
-/
theorem isReverseDoublingWith_two_volume_real :
    IsReverseDoublingWith 2 (volume : Measure ℝ) := by
  rw [isReverseDoublingWith_iff]
  intro x r _
  rw [Real.volume_ball, Real.volume_ball, ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul zero_le_two]

/-- Positive sharp half-space witness on `ℝ`: the restriction of Lebesgue measure to `(0, ∞)`
satisfies `IsReverseDoublingWith (3 / 2)` (with `1 < 3 / 2`, attained as `z → -r⁺` or `z = r`). -/
theorem isReverseDoublingWith_three_halves_volume_real_halfSpace :
    IsReverseDoublingWith (3 / 2) ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
  rw [isReverseDoublingWith_iff]
  intro z r hr
  have hcoe : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat,
      ENNReal.coe_div two_ne_zero, ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [Measure.restrict_apply measurableSet_ball, Measure.restrict_apply measurableSet_ball,
    Real.ball_eq_Ioo, Real.ball_eq_Ioo, Ioo_inter_Ioi, Ioo_inter_Ioi,
    Real.volume_Ioo, Real.volume_Ioo]
  by_cases h1 : z + r ≤ max (z - r) 0
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h1), mul_zero]
    exact zero_le
  · push Not at h1
    rw [hcoe, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (z - r) 0 with hzr | hzr
    · rw [max_eq_right hzr, max_eq_right (by linarith : z - 2 * r ≤ 0)]
      linarith
    · rw [max_eq_left hzr]
      rcases le_total (z - 2 * r) 0 with hz2r | hz2r
      · rw [max_eq_right hz2r]; linarith
      · rw [max_eq_left hz2r]; linarith

/-- Negative sharpness witness: no Dirac point mass `Measure.dirac x₀` on an opens-measurable
pseudometric space satisfies `IsReverseDoublingWith C` for any `1 < C`. -/
theorem not_isReverseDoublingWith_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) {C : ℝ≥0} (hC : 1 < C) :
    ¬ IsReverseDoublingWith C (Measure.dirac x₀) := by
  intro hRD
  rw [isReverseDoublingWith_iff] at hRD
  have hstep := hRD x₀ one_pos
  have hx1 : x₀ ∈ ball x₀ 1 := mem_ball_self one_pos
  have hx2 : x₀ ∈ ball x₀ (2 * 1) := mem_ball_self (by norm_num)
  rw [Measure.dirac_apply' _ measurableSet_ball, Measure.dirac_apply' _ measurableSet_ball,
    indicator_of_mem hx1, indicator_of_mem hx2, Pi.one_apply, mul_one] at hstep
  exact hC.not_ge (ENNReal.coe_le_coe.mp (hstep.trans_eq ENNReal.coe_one.symm))

/-- Negative witness: `Measure.dirac x₀` is not `IsReverseDoubling` (`¬ ∃ C > 1, ...`). -/
theorem not_exists_one_lt_isReverseDoublingWith_dirac {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x₀ : X) :
    ¬ ∃ C : ℝ≥0, 1 < C ∧ IsReverseDoublingWith C (Measure.dirac x₀) := by
  rintro ⟨C, hC, hRD⟩
  exact not_isReverseDoublingWith_dirac x₀ hC hRD

/-- Combined negative witness on `ℝ`: `Measure.dirac 0` fails both global doubling and strict
reverse doubling (`1 < C`). -/
theorem not_isDoublingMeasure_dirac_and_not_reverseDoubling :
    ¬ IsDoublingMeasure (Measure.dirac (0 : ℝ)) ∧
      ¬ ∃ C : ℝ≥0, 1 < C ∧ IsReverseDoublingWith C (Measure.dirac (0 : ℝ)) :=
  ⟨not_isDoublingMeasure_dirac_real 0, not_exists_one_lt_isReverseDoublingWith_dirac 0⟩

/-- Bounded-support negative witness: `(volume : Measure ℝ).restrict (ball 0 1)` fails strict
open-ball reverse doubling `IsReverseDoublingWith C` for every `1 < C`, showing global doubling
cannot be replaced by restriction to bounded domains. -/
theorem not_isReverseDoublingWith_volume_restrict_ball_real {C : ℝ≥0} (hC : 1 < C) :
    ¬ IsReverseDoublingWith C ((volume : Measure ℝ).restrict (ball (0 : ℝ) 1)) := by
  intro hRD
  rw [isReverseDoublingWith_iff] at hRD
  have hstep := hRD (0 : ℝ) one_pos
  have h1 : ((volume : Measure ℝ).restrict (ball (0 : ℝ) 1)) (ball (0 : ℝ) 1) = 2 := by
    rw [Measure.restrict_apply measurableSet_ball, inter_self, Real.volume_ball]; norm_num
  have h2 : ((volume : Measure ℝ).restrict (ball (0 : ℝ) 1)) (ball (0 : ℝ) (2 * 1)) = 2 := by
    rw [Measure.restrict_apply measurableSet_ball,
      inter_eq_right.mpr (ball_subset_ball (by norm_num)), Real.volume_ball]; norm_num
  rw [h1, h2] at hstep
  have hle : (C : ℝ≥0∞) ≤ 1 := by
    have hmul : (C : ℝ≥0∞) * 2 ≤ 1 * 2 := by simpa only [one_mul] using hstep
    exact (ENNReal.mul_le_mul_iff_left (by norm_num) (by norm_num)).mp hmul
  exact hC.not_ge (ENNReal.coe_le_coe.mp (hle.trans_eq ENNReal.coe_one.symm))

/-- Dimension-zero sharpness witness: on a subsingleton pseudometric space, no measure assigning
positive finite mass to some open ball can satisfy `IsReverseDoublingWith C` for any `1 < C`
(showing `[Nontrivial E]` is necessary). -/
theorem not_isReverseDoublingWith_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X]
    [MeasurableSpace X] {μ : Measure X} {C : ℝ≥0} (hC : 1 < C)
    (hpos : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (ball x₀ r₀) ∧ μ (ball x₀ r₀) < ∞) :
    ¬ IsReverseDoublingWith C μ := by
  intro hRD
  obtain ⟨x₀, r₀, hr₀, hμ₀, hμ_top⟩ := hpos
  rw [isReverseDoublingWith_iff] at hRD
  have hball_eq : ball x₀ (2 * r₀) = ball x₀ r₀ := by
    ext y; rw [Subsingleton.elim y x₀]; simp [hr₀, two_mul]
  have hstep := hRD x₀ hr₀
  rw [hball_eq] at hstep
  have hle : (C : ℝ≥0∞) ≤ 1 := by
    have hmul : (C : ℝ≥0∞) * μ (ball x₀ r₀) ≤ 1 * μ (ball x₀ r₀) := by
      simpa only [one_mul] using hstep
    exact (ENNReal.mul_le_mul_iff_left hμ₀.ne' hμ_top.ne).mp hmul
  exact hC.not_ge (ENNReal.coe_le_coe.mp (hle.trans_eq ENNReal.coe_one.symm))

end Witnesses

end MeasureTheory

end
