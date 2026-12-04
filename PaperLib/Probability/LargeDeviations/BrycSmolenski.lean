/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LargeDeviations.AutoregressiveRiccati
public import PaperLib.Probability.LargeDeviations.IntervalGartnerEllis

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.LargeDeviations.Dirac

/-!
# Closed-Form Bryc–Smolenski Rate Function, Large Deviation Theorem, and Tail Bounds

Closed-form Bryc–Smolenski rate functions (`brycSmolenskiRate` at unit variance and
`brycSmolenskiScaledRate` for arbitrary innovation variance `v : ℝ≥0`, including the deterministic
`v = 0` Dirac case), Legendre–Fenchel identification with `brycSmolenskiCgf`, goodness, unique
zero at the stationary variance `v / (1 - ρ²)`, strict monotonicity on `[v / (1 - ρ²), ∞)`, the
full Gärtner–Ellis `HasLDP` theorem for empirical autoregressive quadratic averages
(`hasLDP_ar1QuadAvg_brycSmolenski`, `hasLDP_ar1QuadAvg_of_iIndepFun`), and asymptotic/eventual
exponential right-tail bounds above `v / (1 - ρ²)` (Bryc and Smolenski, *Statistics & Probability
Letters* **17** (1993), 281–285).

## Main declarations

- `ProbabilityTheory.brycSmolenskiRateReal`, `ProbabilityTheory.brycSmolenskiRate`,
  `ProbabilityTheory.brycSmolenskiScaledRate`,
  `ProbabilityTheory.brycSmolenskiScaledRate_of_pos_of_pos`,
  `ProbabilityTheory.brycSmolenskiRate_zero_rho`.
- `ProbabilityTheory.legendreIntervalRate_brycSmolenskiCgf_one`,
  `ProbabilityTheory.legendreIntervalRate_brycSmolenskiCgf`,
  `ProbabilityTheory.isGoodRateFunction_brycSmolenskiRate`,
  `ProbabilityTheory.isGoodRateFunction_brycSmolenskiScaledRate`,
  `ProbabilityTheory.brycSmolenskiRate_eq_zero_iff`,
  `ProbabilityTheory.brycSmolenskiScaledRate_eq_zero_iff`,
  `ProbabilityTheory.brycSmolenskiScaledRate_pos_of_ne_mean`,
  `ProbabilityTheory.brycSmolenskiRate_strictMonoOn_Ici`,
  `ProbabilityTheory.brycSmolenskiScaledRate_strictMonoOn_Ici`,
  `ProbabilityTheory.biInf_Ici_brycSmolenskiScaledRate`.
- `ProbabilityTheory.hasLDP_ar1QuadAvg_zero_var`,
  `ProbabilityTheory.hasLDP_ar1QuadAvg_brycSmolenski`,
  `ProbabilityTheory.hasLDP_ar1QuadAvg_of_iIndepFun`,
  `ProbabilityTheory.limsup_mul_log_ar1QuadAvg_Ici`,
  `ProbabilityTheory.eventually_prob_ar1QuadAvg_ge_le_exp_of_lt`,
  `ProbabilityTheory.eventually_prob_ar1QuadAvg_gt_le`,
  `ProbabilityTheory.exists_pos_eventually_prob_ar1QuadAvg_gt_le`,
  `ProbabilityTheory.tendsto_prob_ar1QuadAvg_gt_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Closed-Form Bryc–Smolenski Rate Functions and Rate Properties -/

section RateFunction

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [sq_abs ρ, abs_nonneg ρ]

private lemma deriv_brycSmolenskiCgf_one_zero {ρ : ℝ} (hρ : |ρ| < 1) :
    deriv (brycSmolenskiCgf ρ 1) 0 = (1 - ρ ^ 2)⁻¹ := by
  rw [deriv_brycSmolenskiCgf_zero hρ zero_lt_one, one_div]

/-- Real closed-form expression of the unit-variance Bryc–Smolenski rate function on `(0, ∞)`. -/
@[expose]
def brycSmolenskiRateReal (ρ x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (2 * x / (1 + √(4 * ρ ^ 2 * x ^ 2 + 1))) +
    ((ρ ^ 2 + 1) * x - √(4 * ρ ^ 2 * x ^ 2 + 1)) / 2

/-- Definitional expansion of `brycSmolenskiRateReal`. -/
theorem brycSmolenskiRateReal_def (ρ x : ℝ) :
    brycSmolenskiRateReal ρ x =
      -(1 / 2 : ℝ) * Real.log (2 * x / (1 + √(4 * ρ ^ 2 * x ^ 2 + 1))) +
        ((ρ ^ 2 + 1) * x - √(4 * ρ ^ 2 * x ^ 2 + 1)) / 2 := rfl

/-- Unit-variance Bryc–Smolenski rate function `I_ρ : ℝ → ℝ≥0∞`, equal to `∞` on `(-∞, 0]` and
`ENNReal.ofReal (brycSmolenskiRateReal ρ x)` on `(0, ∞)`. -/
@[expose]
def brycSmolenskiRate (ρ x : ℝ) : ℝ≥0∞ :=
  if x ≤ 0 then ∞ else ENNReal.ofReal (brycSmolenskiRateReal ρ x)

/-- Definitional expansion of `brycSmolenskiRate`. -/
theorem brycSmolenskiRate_def (ρ x : ℝ) :
    brycSmolenskiRate ρ x = if x ≤ 0 then ∞ else ENNReal.ofReal (brycSmolenskiRateReal ρ x) := rfl

@[simp]
theorem brycSmolenskiRate_of_nonpos (ρ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    brycSmolenskiRate ρ x = ∞ := by simp [brycSmolenskiRate, hx]

theorem brycSmolenskiRate_of_pos (ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    brycSmolenskiRate ρ x = ENNReal.ofReal (brycSmolenskiRateReal ρ x) := by
  simp [brycSmolenskiRate, not_le.mpr hx]

/-- At `ρ = 0` and `x > 0`, `brycSmolenskiRate 0 x` specializes to the `χ²(1)` Cramér rate
`ENNReal.ofReal ((x - 1 - Real.log x) / 2)`. -/
theorem brycSmolenskiRate_zero_rho {x : ℝ} (hx : 0 < x) :
    brycSmolenskiRate 0 x = ENNReal.ofReal ((x - 1 - Real.log x) / 2) := by
  rw [brycSmolenskiRate_of_pos 0 hx, brycSmolenskiRateReal_def]; congr 1
  rw [show √(4 * (0 : ℝ) ^ 2 * x ^ 2 + 1) = 1 by simp, show 2 * x / (1 + 1) = x by ring]; ring

private lemma saddlePt_value_eq_rateReal (ρ : ℝ) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    brycSmolenskiSaddlePt ρ v x * x - brycSmolenskiCgf ρ v (brycSmolenskiSaddlePt ρ v x) =
      brycSmolenskiRateReal ρ (x / v) := by
  set z : ℝ := x / v
  have hrad : √(4 * ρ ^ 2 * x ^ 2 + v ^ 2) = v * √(4 * ρ ^ 2 * z ^ 2 + 1) := by
    have heq : 4 * ρ ^ 2 * x ^ 2 + v ^ 2 = v ^ 2 * (4 * ρ ^ 2 * z ^ 2 + 1) := by
      dsimp [z]; field_simp [hv.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]
  have hterm1 : brycSmolenskiSaddlePt ρ v x * x =
      ((ρ ^ 2 + 1) * z - √(4 * ρ ^ 2 * z ^ 2 + 1)) / 2 := by
    rw [brycSmolenskiSaddlePt_def, hrad]; dsimp [z]; field_simp [hv.ne', hx.ne']; ring
  have hu : (1 + ρ ^ 2 - 2 * v * brycSmolenskiSaddlePt ρ v x +
      √(brycSmolenskiDiscr ρ v (brycSmolenskiSaddlePt ρ v x))) / 2 =
      (2 * z / (1 + √(4 * ρ ^ 2 * z ^ 2 + 1)))⁻¹ := by
    have hsub : 1 + ρ ^ 2 - 2 * v * brycSmolenskiSaddlePt ρ v x =
        √(4 * ρ ^ 2 * x ^ 2 + v ^ 2) / x := by
      rw [brycSmolenskiSaddlePt_def]; field_simp [hv.ne']; ring
    rw [hsub, brycSmolenskiDiscr_saddlePt ρ hv hx, Real.sqrt_sq (div_pos hv hx).le, hrad]
    have hden_pos : 0 < 1 + √(4 * ρ ^ 2 * z ^ 2 + 1) := by positivity
    dsimp [z]; field_simp [hv.ne', hx.ne', hden_pos.ne']; ring
  rw [sub_eq_add_neg, hterm1, brycSmolenskiCgf_def, hu, Real.log_inv, brycSmolenskiRateReal_def]
  ring

private lemma saddlePt_one_value_eq_rateReal (ρ : ℝ) {z : ℝ} (hz : 0 < z) :
    brycSmolenskiSaddlePt ρ 1 z * z - brycSmolenskiCgf ρ 1 (brycSmolenskiSaddlePt ρ 1 z) =
      brycSmolenskiRateReal ρ z := by
  simpa using saddlePt_value_eq_rateReal ρ zero_lt_one hz

private lemma convexOn_ereal_Iio_brycSmolenskiCgf_one (ρ : ℝ) :
    ConvexOn ℝ {t : ℝ | ⊥ < (t : EReal) ∧
      (t : EReal) < ((brycSmolenskiThreshold ρ 1 : ℝ) : EReal)} (brycSmolenskiCgf ρ 1) := by
  have hset : {t : ℝ | ⊥ < (t : EReal) ∧
      (t : EReal) < ((brycSmolenskiThreshold ρ 1 : ℝ) : EReal)} =
      Iio (brycSmolenskiThreshold ρ 1) := by ext t; simp [EReal.bot_lt_coe]
  rw [hset]; exact convexOn_brycSmolenskiCgf ρ zero_lt_one

/-- Nonnegativity of `brycSmolenskiRateReal ρ z` for `|ρ| < 1` and `0 < z`. -/
theorem brycSmolenskiRateReal_nonneg {ρ : ℝ} (hρ : |ρ| < 1) {z : ℝ} (hz : 0 < z) :
    0 ≤ brycSmolenskiRateReal ρ z := by
  rw [← saddlePt_one_value_eq_rateReal ρ hz]
  have hs := brycSmolenskiSaddlePt_lt_threshold ρ zero_lt_one hz
  have htan := convexOn_tangent_le (convexOn_brycSmolenskiCgf ρ zero_lt_one) hs
    (hasDerivAt_brycSmolenskiCgf_saddlePt ρ zero_lt_one hz) 0
    (brycSmolenskiThreshold_pos hρ zero_lt_one)
  rw [brycSmolenskiCgf_zero hρ 1] at htan; linarith

/-- **Legendre–Fenchel identification (`v = 1`)**: when `|ρ| < 1`, `brycSmolenskiRate ρ` equals the
interval Legendre–Fenchel dual of `brycSmolenskiCgf ρ 1` on `(-∞, (1 - |ρ|)² / 2)`. -/
theorem legendreIntervalRate_brycSmolenskiCgf_one {ρ : ℝ} (hρ : |ρ| < 1) :
    legendreIntervalRate ⊥ ((brycSmolenskiThreshold ρ 1 : ℝ) : EReal) (brycSmolenskiCgf ρ 1) =
      brycSmolenskiRate ρ := by
  ext x
  rcases le_or_gt x 0 with hx | hx
  · rw [brycSmolenskiRate_of_nonpos ρ hx, eq_top_iff]
    refine le_of_forall_lt fun α hα ↦ ?_
    lift α to ℝ≥0 using hα.ne_top
    have hbot := (tendsto_brycSmolenskiCgf_atBot ρ zero_lt_one).eventually
      (eventually_le_atBot (-((α : ℝ) + 1)))
    obtain ⟨t, ht_le, ht_neg⟩ := (hbot.and (eventually_le_atBot (-1 : ℝ))).exists
    have htb : (t : EReal) < ((brycSmolenskiThreshold ρ 1 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (lt_trans (by linarith) (brycSmolenskiThreshold_pos hρ zero_lt_one))
    have hval : (α : ℝ) < t * x - brycSmolenskiCgf ρ 1 t := by
      linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : t ≤ 0) hx]
    refine lt_of_lt_of_le ?_ (le_legendreIntervalRate (EReal.bot_lt_coe t) htb x)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt α.coe_nonneg hval)).mpr hval
  · have hs := brycSmolenskiSaddlePt_lt_threshold ρ zero_lt_one hx
    rw [legendreIntervalRate_eq_of_hasDerivAt (convexOn_ereal_Iio_brycSmolenskiCgf_one ρ)
      (EReal.bot_lt_coe _) (EReal.coe_lt_coe_iff.mpr hs)
      (hasDerivAt_brycSmolenskiCgf_saddlePt ρ zero_lt_one hx),
      saddlePt_one_value_eq_rateReal ρ hx, brycSmolenskiRate_of_pos ρ hx]

/-- For `x > 0`, `brycSmolenskiRate ρ x` is finite. -/
theorem brycSmolenskiRate_ne_top_of_pos (ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    brycSmolenskiRate ρ x ≠ ∞ := by
  rw [brycSmolenskiRate_of_pos ρ hx]; exact ENNReal.ofReal_ne_top

/-- When `|ρ| < 1`, `brycSmolenskiRate ρ ((1 - ρ²)⁻¹) = 0`. -/
theorem brycSmolenskiRate_mean {ρ : ℝ} (hρ : |ρ| < 1) :
    brycSmolenskiRate ρ ((1 - ρ ^ 2)⁻¹) = 0 := by
  rw [← legendreIntervalRate_brycSmolenskiCgf_one hρ]
  have h0_lt : (0 : ℝ) < brycSmolenskiThreshold ρ 1 := brycSmolenskiThreshold_pos hρ zero_lt_one
  have hd0 : HasDerivAt (brycSmolenskiCgf ρ 1) ((1 - ρ ^ 2)⁻¹) 0 :=
    deriv_brycSmolenskiCgf_one_zero hρ ▸
      (differentiableAt_brycSmolenskiCgf zero_lt_one h0_lt).hasDerivAt
  rw [legendreIntervalRate_eq_of_hasDerivAt (convexOn_ereal_Iio_brycSmolenskiCgf_one ρ)
    (EReal.bot_lt_coe 0) (EReal.coe_lt_coe_iff.mpr h0_lt) hd0, brycSmolenskiCgf_zero hρ 1]
  simp

/-- Strict positivity of `brycSmolenskiRate ρ x` away from `(1 - ρ²)⁻¹` when `|ρ| < 1`. -/
theorem brycSmolenskiRate_pos_of_ne_mean {ρ : ℝ} (hρ : |ρ| < 1) {x : ℝ}
    (hne : x ≠ (1 - ρ ^ 2)⁻¹) :
    0 < brycSmolenskiRate ρ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [brycSmolenskiRate_of_nonpos ρ hx]; exact ENNReal.zero_lt_top
  · rw [brycSmolenskiRate_of_pos ρ hx, ENNReal.ofReal_pos, ← saddlePt_one_value_eq_rateReal ρ hx]
    set y₀ := brycSmolenskiSaddlePt ρ 1 x
    have hy₀_lt : y₀ < brycSmolenskiThreshold ρ 1 :=
      brycSmolenskiSaddlePt_lt_threshold ρ zero_lt_one hx
    have h0_lt : (0 : ℝ) < brycSmolenskiThreshold ρ 1 :=
      brycSmolenskiThreshold_pos hρ zero_lt_one
    have hderivy₀ : deriv (brycSmolenskiCgf ρ 1) y₀ = x :=
      deriv_brycSmolenskiCgf_saddlePt ρ zero_lt_one hx
    have hy₀_ne : y₀ ≠ 0 := fun hy0 ↦
      hne (by rw [← hderivy₀, hy0, deriv_brycSmolenskiCgf_one_zero hρ])
    have hdiff_all : ∀ b < brycSmolenskiThreshold ρ 1,
        DifferentiableOn ℝ (brycSmolenskiCgf ρ 1) (Iic b) := fun b hb t ht ↦
      (differentiableAt_brycSmolenskiCgf zero_lt_one
        (lt_of_le_of_lt ht hb)).differentiableWithinAt
    rcases lt_or_gt_of_ne hy₀_ne with hy₀_neg | hy₀_pos
    · obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (brycSmolenskiCgf ρ 1) hy₀_neg
        ((hdiff_all 0 h0_lt).continuousOn.mono Icc_subset_Iic_self)
        ((hdiff_all 0 h0_lt).mono (Ioo_subset_Ioc_self.trans Ioc_subset_Iic_self))
      have hxc : x < deriv (brycSmolenskiCgf ρ 1) c := hderivy₀ ▸
        strictMonoOn_deriv_brycSmolenskiCgf ρ zero_lt_one hy₀_lt (lt_trans hc.2 h0_lt) hc.1
      rw [brycSmolenskiCgf_zero hρ 1, zero_sub, zero_sub, neg_div_neg_eq] at hc_eq
      have hmul := mul_lt_mul_of_neg_left (hc_eq ▸ hxc) hy₀_neg
      rw [mul_div_cancel₀ _ hy₀_neg.ne] at hmul; linarith
    · obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (brycSmolenskiCgf ρ 1) hy₀_pos
        ((hdiff_all y₀ hy₀_lt).continuousOn.mono Icc_subset_Iic_self)
        ((hdiff_all y₀ hy₀_lt).mono (Ioo_subset_Ioc_self.trans Ioc_subset_Iic_self))
      have hcx : deriv (brycSmolenskiCgf ρ 1) c < x := hderivy₀ ▸
        strictMonoOn_deriv_brycSmolenskiCgf ρ zero_lt_one (lt_trans hc.2 hy₀_lt) hy₀_lt hc.2
      rw [brycSmolenskiCgf_zero hρ 1, sub_zero, sub_zero] at hc_eq
      have hmul := mul_lt_mul_of_pos_left (hc_eq ▸ hcx) hy₀_pos
      rw [mul_div_cancel₀ _ hy₀_pos.ne'] at hmul; linarith

/-- Unique-zero characterization: when `|ρ| < 1`, `brycSmolenskiRate ρ x = 0 ↔ x = (1 - ρ²)⁻¹`. -/
theorem brycSmolenskiRate_eq_zero_iff {ρ : ℝ} (hρ : |ρ| < 1) {x : ℝ} :
    brycSmolenskiRate ρ x = 0 ↔ x = (1 - ρ ^ 2)⁻¹ :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (brycSmolenskiRate_pos_of_ne_mean hρ hne).ne' h0,
    fun hEq ↦ hEq ▸ brycSmolenskiRate_mean hρ⟩

/-- When `|ρ| < 1`, `brycSmolenskiRate ρ` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_brycSmolenskiRate {ρ : ℝ} (hρ : |ρ| < 1) :
    IsGoodRateFunction (brycSmolenskiRate ρ) := by
  rw [← legendreIntervalRate_brycSmolenskiCgf_one hρ]
  exact isGoodRateFunction_legendreIntervalRate (EReal.bot_lt_coe 0)
    (EReal.coe_pos.mpr (brycSmolenskiThreshold_pos hρ zero_lt_one)) _

/-- Strict monotonicity of `brycSmolenskiRate ρ` on `Ici ((1 - ρ²)⁻¹)` when `|ρ| < 1`. -/
theorem brycSmolenskiRate_strictMonoOn_Ici {ρ : ℝ} (hρ : |ρ| < 1) :
    StrictMonoOn (brycSmolenskiRate ρ) (Ici ((1 - ρ ^ 2)⁻¹)) := by
  intro x₁ hx₁ x₂ _ hlt
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (inv_pos.mpr (one_sub_sq_pos hρ)) hx₁
  rcases eq_or_lt_of_le (mem_Ici.mp hx₁) with rfl | hgt_mean
  · rw [brycSmolenskiRate_mean hρ]; exact brycSmolenskiRate_pos_of_ne_mean hρ hlt.ne'
  · set y₁ := brycSmolenskiSaddlePt ρ 1 x₁
    have hy₁_lt : y₁ < brycSmolenskiThreshold ρ 1 :=
      brycSmolenskiSaddlePt_lt_threshold ρ zero_lt_one hx₁_pos
    have h0_lt : (0 : ℝ) < brycSmolenskiThreshold ρ 1 :=
      brycSmolenskiThreshold_pos hρ zero_lt_one
    have hy₁_pos : 0 < y₁ := by
      by_contra hle0
      have hmono := (strictMonoOn_deriv_brycSmolenskiCgf ρ zero_lt_one).monotoneOn
        hy₁_lt h0_lt (not_lt.mp hle0)
      rw [deriv_brycSmolenskiCgf_saddlePt ρ zero_lt_one hx₁_pos,
        deriv_brycSmolenskiCgf_one_zero hρ] at hmono; linarith
    rw [← legendreIntervalRate_brycSmolenskiCgf_one hρ]
    have hval₁ : legendreIntervalRate ⊥ ((brycSmolenskiThreshold ρ 1 : ℝ) : EReal)
        (brycSmolenskiCgf ρ 1) x₁ = ENNReal.ofReal (y₁ * x₁ - brycSmolenskiCgf ρ 1 y₁) := by
      rw [legendreIntervalRate_brycSmolenskiCgf_one hρ, brycSmolenskiRate_of_pos ρ hx₁_pos,
        ← saddlePt_one_value_eq_rateReal ρ hx₁_pos]
    rw [hval₁]
    have hstrict : y₁ * x₁ - brycSmolenskiCgf ρ 1 y₁ < y₁ * x₂ - brycSmolenskiCgf ρ 1 y₁ := by
      nlinarith
    have hnn₁ : 0 ≤ y₁ * x₁ - brycSmolenskiCgf ρ 1 y₁ :=
      (saddlePt_one_value_eq_rateReal ρ hx₁_pos).trans_ge (brycSmolenskiRateReal_nonneg hρ hx₁_pos)
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hnn₁ hstrict)).mpr hstrict)
      (le_legendreIntervalRate (EReal.bot_lt_coe y₁) (EReal.coe_lt_coe_iff.mpr hy₁_lt) x₂)

/-- Variance-`v` Bryc–Smolenski rate function `I_{ρ,v} : ℝ → ℝ≥0∞`: equal to the Dirac rate at `0`
when `v = 0`, and `brycSmolenskiRate ρ (x / v)` when `0 < v`. -/
@[expose]
def brycSmolenskiScaledRate (ρ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  if v = 0 then (if x = 0 then 0 else ∞) else brycSmolenskiRate ρ (x / (v : ℝ))

/-- Definitional expansion of `brycSmolenskiScaledRate`. -/
theorem brycSmolenskiScaledRate_def (ρ : ℝ) (v : ℝ≥0) (x : ℝ) :
    brycSmolenskiScaledRate ρ v x =
      if v = 0 then (if x = 0 then 0 else ∞) else brycSmolenskiRate ρ (x / (v : ℝ)) := rfl

@[simp, grind =]
theorem brycSmolenskiScaledRate_zero_var (ρ x : ℝ) :
    brycSmolenskiScaledRate ρ 0 x = if x = 0 then 0 else ∞ := by simp [brycSmolenskiScaledRate]

@[simp, grind =]
theorem brycSmolenskiScaledRate_one_var (ρ x : ℝ) :
    brycSmolenskiScaledRate ρ 1 x = brycSmolenskiRate ρ x := by simp [brycSmolenskiScaledRate]

theorem brycSmolenskiScaledRate_of_pos (ρ : ℝ) {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    brycSmolenskiScaledRate ρ v x = brycSmolenskiRate ρ (x / (v : ℝ)) := by
  simp [brycSmolenskiScaledRate, hv.ne']

/-- Explicit closed-form formula for `brycSmolenskiScaledRate ρ v x` when `0 < v` and `0 < x`. -/
theorem brycSmolenskiScaledRate_of_pos_of_pos (ρ : ℝ) {v : ℝ≥0} (hv : 0 < v) {x : ℝ}
    (hx : 0 < x) :
    brycSmolenskiScaledRate ρ v x =
      ENNReal.ofReal (-(1 / 2 : ℝ) *
        Real.log (2 * (x / (v : ℝ)) / (1 + √(4 * ρ ^ 2 * (x / (v : ℝ)) ^ 2 + 1))) +
        ((ρ ^ 2 + 1) * x - √(4 * ρ ^ 2 * x ^ 2 + (v : ℝ) ^ 2)) / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  rw [brycSmolenskiScaledRate_of_pos ρ hv x, brycSmolenskiRate_of_pos ρ (div_pos hx hv_pos),
    brycSmolenskiRateReal_def]
  congr 1
  have hrad : √(4 * ρ ^ 2 * x ^ 2 + (v : ℝ) ^ 2) =
      (v : ℝ) * √(4 * ρ ^ 2 * (x / (v : ℝ)) ^ 2 + 1) := by
    have heq : 4 * ρ ^ 2 * x ^ 2 + (v : ℝ) ^ 2 =
        (v : ℝ) ^ 2 * (4 * ρ ^ 2 * (x / (v : ℝ)) ^ 2 + 1) := by field_simp [hv_pos.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg (v : ℝ)), Real.sqrt_sq hv_pos.le]
  rw [hrad]; field_simp [hv_pos.ne']

theorem brycSmolenskiScaledRate_nonpos_of_pos (ρ : ℝ) {v : ℝ≥0} (hv : 0 < v) {x : ℝ}
    (hx : x ≤ 0) :
    brycSmolenskiScaledRate ρ v x = ∞ := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  rw [brycSmolenskiScaledRate_of_pos ρ hv x,
    brycSmolenskiRate_of_nonpos ρ (div_nonpos_of_nonpos_of_nonneg hx hv_pos.le)]

/-- **Legendre–Fenchel identification (`0 < v`)**: when `|ρ| < 1` and `0 < v`,
`brycSmolenskiScaledRate ρ v` equals the interval Legendre–Fenchel dual of
`brycSmolenskiCgf ρ v` on `(-∞, brycSmolenskiThreshold ρ v)`. -/
theorem legendreIntervalRate_brycSmolenskiCgf {ρ : ℝ} (hρ : |ρ| < 1) {v : ℝ≥0} (hv : 0 < v) :
    legendreIntervalRate ⊥ ((brycSmolenskiThreshold ρ (v : ℝ) : ℝ) : EReal)
      (brycSmolenskiCgf ρ (v : ℝ)) = brycSmolenskiScaledRate ρ v := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  ext x
  rw [brycSmolenskiScaledRate_of_pos ρ hv x, ← legendreIntervalRate_brycSmolenskiCgf_one hρ]
  refine le_antisymm (legendreIntervalRate_le_iff.mpr fun t _ htb ↦ ?_)
    (legendreIntervalRate_le_iff.mpr fun s _ hsb ↦ ?_)
  · have ht_lt := two_mul_lt_of_lt_brycSmolenskiThreshold hv_pos (EReal.coe_lt_coe_iff.mp htb)
    have htb' : (((v : ℝ) * t : ℝ) : EReal) < ((brycSmolenskiThreshold ρ 1 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by rw [brycSmolenskiThreshold_def]; linarith)
    refine (le_legendreIntervalRate (EReal.bot_lt_coe ((v : ℝ) * t)) htb' (x / (v : ℝ))).trans_eq'
      ?_
    rw [← brycSmolenskiCgf_eq_unit ρ (v : ℝ) t]; congr 2; field_simp [hv_pos.ne']
  · have hs_lt := two_mul_lt_of_lt_brycSmolenskiThreshold zero_lt_one (EReal.coe_lt_coe_iff.mp hsb)
    have hsb' : ((s / (v : ℝ) : ℝ) : EReal) <
        ((brycSmolenskiThreshold ρ (v : ℝ) : ℝ) : EReal) := by
      rw [brycSmolenskiThreshold_def]
      exact EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ (by positivity : 0 < 2 * (v : ℝ))).mpr
        (by have : s / (v : ℝ) * (2 * (v : ℝ)) = 2 * s := by field_simp [hv_pos.ne']
            linarith))
    refine (le_legendreIntervalRate (EReal.bot_lt_coe (s / (v : ℝ))) hsb' x).trans_eq' ?_
    rw [brycSmolenskiCgf_eq_unit ρ (v : ℝ) (s / (v : ℝ)), mul_div_cancel₀ _ hv_pos.ne']
    congr 2; ring

/-- At the stationary variance `(v : ℝ) / (1 - ρ²)`, `brycSmolenskiScaledRate ρ v` vanishes. -/
theorem brycSmolenskiScaledRate_mean {ρ : ℝ} (hρ : |ρ| < 1) (v : ℝ≥0) :
    brycSmolenskiScaledRate ρ v ((v : ℝ) / (1 - ρ ^ 2)) = 0 := by
  rcases eq_zero_or_pos v with rfl | hv
  · simp
  · have hv_pos : (0 : ℝ) < (v : ℝ) := hv
    rw [brycSmolenskiScaledRate_of_pos ρ hv,
      show (v : ℝ) / (1 - ρ ^ 2) / (v : ℝ) = (1 - ρ ^ 2)⁻¹ by field_simp [hv_pos.ne'],
      brycSmolenskiRate_mean hρ]

/-- Strict positivity of `brycSmolenskiScaledRate ρ v x` away from `(v : ℝ) / (1 - ρ²)`. -/
theorem brycSmolenskiScaledRate_pos_of_ne_mean {ρ : ℝ} (hρ : |ρ| < 1) (v : ℝ≥0) {x : ℝ}
    (hne : x ≠ (v : ℝ) / (1 - ρ ^ 2)) :
    0 < brycSmolenskiScaledRate ρ v x := by
  rcases eq_zero_or_pos v with rfl | hv
  · simp only [NNReal.coe_zero, zero_div] at hne; simp [hne]
  · have hv_pos : (0 : ℝ) < (v : ℝ) := hv
    rw [brycSmolenskiScaledRate_of_pos ρ hv]
    refine brycSmolenskiRate_pos_of_ne_mean hρ fun hEq ↦ hne ?_
    have h1 : (v : ℝ) * (x / (v : ℝ)) = (v : ℝ) * (1 - ρ ^ 2)⁻¹ := congrArg ((v : ℝ) * ·) hEq
    rwa [mul_div_cancel₀ _ hv_pos.ne', ← div_eq_mul_inv] at h1

/-- Unique-zero characterization: for `|ρ| < 1` and any `v : ℝ≥0`,
`brycSmolenskiScaledRate ρ v x = 0 ↔ x = (v : ℝ) / (1 - ρ²)`. -/
theorem brycSmolenskiScaledRate_eq_zero_iff {ρ : ℝ} (hρ : |ρ| < 1) (v : ℝ≥0) {x : ℝ} :
    brycSmolenskiScaledRate ρ v x = 0 ↔ x = (v : ℝ) / (1 - ρ ^ 2) :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (brycSmolenskiScaledRate_pos_of_ne_mean hρ v hne).ne' h0,
    fun hEq ↦ hEq ▸ brycSmolenskiScaledRate_mean hρ v⟩

/-- Finiteness of `brycSmolenskiScaledRate ρ v x` for `0 < v` and `0 < x`. -/
theorem brycSmolenskiScaledRate_ne_top (ρ : ℝ) {v : ℝ≥0} (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    brycSmolenskiScaledRate ρ v x ≠ ∞ := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  rw [brycSmolenskiScaledRate_of_pos ρ hv]
  exact brycSmolenskiRate_ne_top_of_pos ρ (div_pos hx hv_pos)

/-- For `|ρ| < 1` and every `v : ℝ≥0` (including `v = 0`), `brycSmolenskiScaledRate ρ v` is a good
rate function on `ℝ`. -/
theorem isGoodRateFunction_brycSmolenskiScaledRate {ρ : ℝ} (hρ : |ρ| < 1) (v : ℝ≥0) :
    IsGoodRateFunction (brycSmolenskiScaledRate ρ v) := by
  rcases eq_zero_or_pos v with rfl | hv
  · refine ⟨?_, fun α hα ↦ ?_⟩
    · convert isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator
        (s := ({(0 : ℝ)} : Set ℝ)ᶜ) (y := (∞ : ℝ≥0∞)) bot_le using 1
      ext x; simp [Set.indicator_apply]
    · rw [show {x : ℝ | brycSmolenskiScaledRate ρ 0 x ≤ α} = {0} from by
        ext x; by_cases hx : x = 0 <;> simp [hx, hα]]
      exact isCompact_singleton
  · rw [← legendreIntervalRate_brycSmolenskiCgf hρ hv]
    have hv_pos : (0 : ℝ) < (v : ℝ) := hv
    exact isGoodRateFunction_legendreIntervalRate (EReal.bot_lt_coe 0)
      (EReal.coe_pos.mpr (brycSmolenskiThreshold_pos hρ hv_pos)) _

/-- Strict monotonicity of `brycSmolenskiScaledRate ρ v` on `Ici ((v : ℝ) / (1 - ρ²))` (`0 < v`). -/
theorem brycSmolenskiScaledRate_strictMonoOn_Ici {ρ : ℝ} (hρ : |ρ| < 1) {v : ℝ≥0} (hv : 0 < v) :
    StrictMonoOn (brycSmolenskiScaledRate ρ v) (Ici ((v : ℝ) / (1 - ρ ^ 2))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [brycSmolenskiScaledRate_of_pos ρ hv x₁, brycSmolenskiScaledRate_of_pos ρ hv x₂]
  have hmem : ∀ x ∈ Ici ((v : ℝ) / (1 - ρ ^ 2)), x / (v : ℝ) ∈ Ici ((1 - ρ ^ 2)⁻¹) := fun x hx ↦ by
    rw [mem_Ici] at hx ⊢
    simpa [show (v : ℝ) / (1 - ρ ^ 2) / (v : ℝ) = (1 - ρ ^ 2)⁻¹ by field_simp [hv_pos.ne']] using
      div_le_div_of_nonneg_right hx hv_pos.le
  exact brycSmolenskiRate_strictMonoOn_Ici hρ (hmem x₁ hx₁) (hmem x₂ hx₂)
    (div_lt_div_of_pos_right hlt hv_pos)

/-- Infimum of `brycSmolenskiScaledRate ρ v` over `Ici K` above `(v : ℝ) / (1 - ρ²)`. -/
theorem biInf_Ici_brycSmolenskiScaledRate {ρ : ℝ} (hρ : |ρ| < 1) (v : ℝ≥0) {K : ℝ}
    (hK : (v : ℝ) / (1 - ρ ^ 2) ≤ K) :
    (⨅ x ∈ Ici K, brycSmolenskiScaledRate ρ v x) = brycSmolenskiScaledRate ρ v K := by
  refine le_antisymm (biInf_le _ self_mem_Ici) (le_iInf₂ fun x hx ↦ ?_)
  rcases eq_zero_or_pos v with rfl | hv
  · simp only [NNReal.coe_zero, zero_div] at hK
    rcases eq_or_lt_of_le hK with rfl | hK_pos
    · simp
    · simp [hK_pos.ne', (lt_of_lt_of_le hK_pos hx).ne']
  · exact (brycSmolenskiScaledRate_strictMonoOn_Ici hρ hv).monotoneOn hK (hK.trans hx) hx

end RateFunction

/-! ### 2. Main Bryc–Smolenski Large Deviation Theorem and Right-Tail Bounds -/

section MainLDP

private lemma tendsto_inv_nat_nnreal :
    Tendsto (fun T : ℕ ↦ (T : ℝ≥0)⁻¹) atTop (𝓝 0) :=
  NNReal.tendsto_coe.mp
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun T ↦ by simp)

private lemma eventually_inv_nat_pos :
    ∀ᶠ T : ℕ in atTop, (0 : ℝ≥0) < (T : ℝ≥0)⁻¹ := by
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact inv_pos.mpr (Nat.cast_pos.mpr hT)

private lemma isProbabilityMeasure_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have huniv : (P.map X) Set.univ = 1 := by rw [hX.map_eq]; exact measure_univ
  rwa [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, preimage_univ] at huniv

private lemma map_ar1FinQuadAvg_zero_var (ρ : ℝ) (T : ℕ) :
    (Measure.pi fun _ : Fin T ↦ gaussianReal 0 (0 : ℝ≥0)).map (ar1FinQuadAvg ρ T) =
      Measure.dirac 0 := by
  have hdirac : (Measure.pi fun _ : Fin T ↦ gaussianReal 0 (0 : ℝ≥0)) =
      Measure.dirac (0 : Fin T → ℝ) := by
    simp_rw [gaussianReal_zero_var]
    refine Measure.pi_eq (μ := fun _ : Fin T ↦ (Measure.dirac 0 : Measure ℝ))
      (μ' := Measure.dirac (0 : Fin T → ℝ)) fun s hs ↦ ?_
    rw [Measure.dirac_apply' 0 (MeasurableSet.univ_pi hs)]
    by_cases h0 : (0 : Fin T → ℝ) ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h0, Pi.one_apply]
      exact (Finset.prod_congr rfl (fun i _ ↦ by
        have hi0 : (0 : ℝ) ∈ s i := by simpa using h0 i trivial
        rw [Measure.dirac_apply' 0 (hs i), Set.indicator_of_mem hi0,
          Pi.one_apply]) |>.trans Finset.prod_const_one).symm
    · rw [Set.indicator_of_notMem h0]
      obtain ⟨i, hi⟩ := not_forall.mp fun h ↦ h0 fun j _ ↦ h j
      have hi0 : (0 : ℝ) ∉ s i := by simpa using hi
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Measure.dirac_apply' 0 (hs i), Set.indicator_of_notMem hi0])).symm
  rw [hdirac, Measure.map_dirac' (measurable_ar1FinQuadAvg ρ T) 0, ar1FinQuadAvg_zero_vec]

/-- Deterministic zero-variance base case (`v = 0`): for any `ρ : ℝ`, the laws of
`ar1FinQuadAvg ρ T` under `Measure.pi (fun _ : Fin T ↦ gaussianReal 0 0)` satisfy `HasLDP` with
rate `brycSmolenskiScaledRate ρ 0`. -/
theorem hasLDP_ar1QuadAvg_zero_var (ρ : ℝ) :
    HasLDP atTop (fun T : ℕ ↦ (T : ℝ≥0)⁻¹)
      (fun T ↦ (Measure.pi fun _ : Fin T ↦ gaussianReal 0 (0 : ℝ≥0)).map (ar1FinQuadAvg ρ T))
      (brycSmolenskiScaledRate ρ 0) := by
  classical
  simp_rw [map_ar1FinQuadAvg_zero_var, funext (brycSmolenskiScaledRate_zero_var ρ)]
  exact hasLDP_dirac atTop eventually_inv_nat_pos (0 : ℝ)

/-- **Bryc–Smolenski Large Deviation Theorem (`ar1FinQuadAvg`)**: when `|ρ| < 1` and `v : ℝ≥0`,
the laws of `ar1FinQuadAvg ρ T` under `Measure.pi (fun _ : Fin T ↦ gaussianReal 0 v)` satisfy a
large deviation principle as `T → ∞` at speed `T⁻¹` with good rate function
`brycSmolenskiScaledRate ρ v`. -/
theorem hasLDP_ar1QuadAvg_brycSmolenski {ρ : ℝ} (hρ : |ρ| < 1) (v : ℝ≥0) :
    HasLDP atTop (fun T : ℕ ↦ (T : ℝ≥0)⁻¹)
      (fun T ↦ (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v).map (ar1FinQuadAvg ρ T))
      (brycSmolenskiScaledRate ρ v) := by
  rcases eq_zero_or_pos v with rfl | hv
  · exact hasLDP_ar1QuadAvg_zero_var ρ
  · have hv_pos : (0 : ℝ) < (v : ℝ) := hv
    have hprob : ∀ T : ℕ, IsProbabilityMeasure
        ((Measure.pi fun _ : Fin T ↦ gaussianReal 0 v).map (ar1FinQuadAvg ρ T)) :=
      fun T ↦ (Measure.isProbabilityMeasure_map_iff (measurable_ar1FinQuadAvg ρ T).aemeasurable).mpr
        inferInstance
    rw [← legendreIntervalRate_brycSmolenskiCgf hρ hv]
    refine hasLDP_of_tendsto_scaledCgf_nonneg tendsto_inv_nat_nnreal
      (eventually_inv_nat_pos.mono fun _ hT ↦ NNReal.coe_pos.mpr hT)
      (EReal.coe_pos.mpr (brycSmolenskiThreshold_pos hρ hv_pos))
      (fun t htb ↦ ?_)
      (fun _ htb ↦ differentiableAt_brycSmolenskiCgf hv_pos (EReal.coe_lt_coe_iff.mp htb))
      (tendsto_brycSmolenskiCgf_atBot ρ hv_pos)
      (fun x hx ↦ ⟨brycSmolenskiSaddlePt ρ (v : ℝ) x,
        EReal.coe_lt_coe_iff.mpr (brycSmolenskiSaddlePt_lt_threshold ρ hv_pos hx),
        deriv_brycSmolenskiCgf_saddlePt ρ hv_pos hx⟩)
    have ht_lt : t < brycSmolenskiThreshold ρ (v : ℝ) := EReal.coe_lt_coe_iff.mp htb
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with T _
      rw [show t / (((T : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = t * (T : ℝ) by simp [div_inv_eq_mul]]
      simp only [integrableExpSet, mem_ofPred_eq, id_eq]
      rw [integrable_map_measure (by fun_prop) (measurable_ar1FinQuadAvg ρ T).aemeasurable]
      exact mem_integrableExpSet_ar1FinQuadAvg ρ v T fun k _ ↦
        two_mul_ar1RiccatiIter_lt_one hρ hv_pos ht_lt k
    · refine (tendsto_scaledCgf_ar1FinQuadAvg hρ hv ht_lt).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T _
      rw [show t / (((T : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = t * (T : ℝ) by simp [div_inv_eq_mul]]
      simp only [NNReal.coe_inv, NNReal.coe_natCast, cgf]
      rw [mgf_id_map (measurable_ar1FinQuadAvg ρ T).aemeasurable]

/-- **Bryc–Smolenski Large Deviation Theorem (`ar1QuadAvg` for i.i.d. innovations)**: for any
sequence `ξ : ℕ → Ω → ℝ` of independent `gaussianReal 0 v` random variables on `(Ω, P)` and
`|ρ| < 1`, the laws of `ar1QuadAvg ρ T (fun t ↦ ξ t ω)` satisfy `HasLDP` at speed `T⁻¹` with good
rate function `brycSmolenskiScaledRate ρ v`. -/
theorem hasLDP_ar1QuadAvg_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun ξ P)
    (hlaw : ∀ t : ℕ, HasLaw (ξ t) (gaussianReal 0 v) P) {ρ : ℝ} (hρ : |ρ| < 1) :
    HasLDP atTop (fun T : ℕ ↦ (T : ℝ≥0)⁻¹)
      (fun T ↦ P.map (fun ω ↦ ar1QuadAvg ρ T (fun t ↦ ξ t ω)))
      (brycSmolenskiScaledRate ρ v) := by
  have heq : (fun T : ℕ ↦ P.map (fun ω ↦ ar1QuadAvg ρ T (fun t ↦ ξ t ω))) =
      fun T : ℕ ↦ (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v).map (ar1FinQuadAvg ρ T) :=
    funext fun T ↦ (hasLaw_ar1QuadAvg_of_iIndepFun hindep hlaw ρ T).map_eq
  rw [heq]; exact hasLDP_ar1QuadAvg_brycSmolenski hρ v

/-- Asymptotic right-tail upper bound on `[K, ∞)` above `(v : ℝ) / (1 - ρ²)`. -/
theorem limsup_mul_log_ar1QuadAvg_Ici {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun ξ P)
    (hlaw : ∀ t : ℕ, HasLaw (ξ t) (gaussianReal 0 v) P) {ρ : ℝ} (hρ : |ρ| < 1)
    {K : ℝ} (hK : (v : ℝ) / (1 - ρ ^ 2) ≤ K) :
    limsup (fun T : ℕ ↦ (((T : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P {ω | K ≤ ar1QuadAvg ρ T (fun t ↦ ξ t ω)})) atTop ≤
      -(brycSmolenskiScaledRate ρ v K : EReal) := by
  have hub := (hasLDP_ar1QuadAvg_of_iIndepFun hindep hlaw hρ).upper_bound (Ici K) isClosed_Ici
  rw [biInf_Ici_brycSmolenskiScaledRate hρ v hK] at hub
  refine le_trans (limsup_le_limsup ?_) hub
  filter_upwards [eventually_ge_atTop 1] with T _
  have hS := hasLaw_ar1QuadAvg_of_iIndepFun hindep hlaw ρ T
  rw [Measure.map_apply_of_aemeasurable hS.aemeasurable measurableSet_Ici,
    NNReal.coe_inv, NNReal.coe_natCast]
  rfl

/-- Eventual exponential right-tail bound on `{ω | K ≤ ar1QuadAvg ρ T (fun t ↦ ξ t ω)}` for any
rate threshold `r < brycSmolenskiScaledRate ρ v K` above the stationary variance. -/
theorem eventually_prob_ar1QuadAvg_ge_le_exp_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun ξ P)
    (hlaw : ∀ t : ℕ, HasLaw (ξ t) (gaussianReal 0 v) P) {ρ : ℝ} (hρ : |ρ| < 1)
    {K : ℝ} (hK : (v : ℝ) / (1 - ρ ^ 2) ≤ K) {r : ℝ}
    (hr : (r : EReal) < (brycSmolenskiScaledRate ρ v K : EReal)) :
    ∀ᶠ T : ℕ in atTop,
      P {ω | K ≤ ar1QuadAvg ρ T (fun t ↦ ξ t ω)} ≤ ENNReal.ofReal (exp (-(T : ℝ) * r)) := by
  have hprob := isProbabilityMeasure_of_hasLaw_gaussianReal (hlaw 0)
  have hlt : limsup (fun T : ℕ ↦ (((T : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P {ω | K ≤ ar1QuadAvg ρ T (fun t ↦ ξ t ω)})) atTop < ((-r : ℝ) : EReal) :=
    (limsup_mul_log_ar1QuadAvg_Ici hindep hlaw hρ hK).trans_lt
      (by simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.mpr hr)
  filter_upwards [eventually_ge_atTop 1, eventually_lt_of_limsup_lt hlt] with T hT hT_lt
  set E : Set Ω := {ω | K ≤ ar1QuadAvg ρ T (fun t ↦ ξ t ω)}
  by_cases hP0 : P E = 0
  · rw [hP0]; exact bot_le
  · have hP_top : P E ≠ ∞ := measure_ne_top P E
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [ENNReal.log_pos_real hP0 hP_top, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hT_lt
    have hlog_lt : Real.log (P E).toReal < -(T : ℝ) * r := by
      have h1 := mul_lt_mul_of_pos_left hT_lt hT_pos
      rw [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at h1; linarith
    rw [← ENNReal.ofReal_toReal hP_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log (ENNReal.toReal_pos hP0 hP_top)]
    exact exp_le_exp.mpr hlog_lt.le

/-- **Eventual half-rate right-tail bound** for `0 < v` and `K > (v : ℝ) / (1 - ρ²)`: eventually
`P.real {ω | K < ar1QuadAvg ρ T (fun t ↦ ξ t ω)} ≤ exp (-(T : ℝ) * I(K) / 2)`. -/
theorem eventually_prob_ar1QuadAvg_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {v : ℝ≥0} (hv : 0 < v) (hindep : iIndepFun ξ P)
    (hlaw : ∀ t : ℕ, HasLaw (ξ t) (gaussianReal 0 v) P) {ρ : ℝ} (hρ : |ρ| < 1)
    {K : ℝ} (hK : (v : ℝ) / (1 - ρ ^ 2) < K) :
    ∀ᶠ T : ℕ in atTop,
      P.real {ω | K < ar1QuadAvg ρ T (fun t ↦ ξ t ω)} ≤
        exp (-(T : ℝ) * (brycSmolenskiScaledRate ρ v K).toReal / 2) := by
  have hprob := isProbabilityMeasure_of_hasLaw_gaussianReal (hlaw 0)
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have hK_pos : 0 < K := lt_trans (div_pos hv_pos (one_sub_sq_pos hρ)) hK
  have hI_pos := brycSmolenskiScaledRate_pos_of_ne_mean hρ v hK.ne'
  have hI_top := brycSmolenskiScaledRate_ne_top ρ hv hK_pos
  have hI_real_pos : 0 < (brycSmolenskiScaledRate ρ v K).toReal :=
    ENNReal.toReal_pos hI_pos.ne' hI_top
  let r : ℝ := (brycSmolenskiScaledRate ρ v K).toReal / 2
  have hr_lt : (r : EReal) < (brycSmolenskiScaledRate ρ v K : EReal) := by
    rw [← ENNReal.ofReal_toReal hI_top, EReal.coe_ennreal_ofReal,
      max_eq_left hI_real_pos.le, EReal.coe_lt_coe_iff]
    dsimp [r]; linarith
  filter_upwards [eventually_prob_ar1QuadAvg_ge_le_exp_of_lt hindep hlaw hρ hK.le hr_lt]
    with T hT
  have hsub : {ω | K < ar1QuadAvg ρ T (fun t ↦ ξ t ω)} ⊆
      {ω | K ≤ ar1QuadAvg ρ T (fun t ↦ ξ t ω)} := fun _ (hω : K < _) ↦ hω.le
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hT)
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at hreal_le
  exact hreal_le.trans_eq (by dsimp [r]; congr 1; ring)

/-- Uniform exponential tail-decay existence for arbitrary `v : ℝ≥0` (including `v = 0`) whenever
`K > (v : ℝ) / (1 - ρ²)`. -/
theorem exists_pos_eventually_prob_ar1QuadAvg_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun ξ P)
    (hlaw : ∀ t : ℕ, HasLaw (ξ t) (gaussianReal 0 v) P) {ρ : ℝ} (hρ : |ρ| < 1)
    {K : ℝ} (hK : (v : ℝ) / (1 - ρ ^ 2) < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
      P.real {ω | K < ar1QuadAvg ρ T (fun t ↦ ξ t ω)} ≤ exp (-(T : ℝ) * c) := by
  have hprob := isProbabilityMeasure_of_hasLaw_gaussianReal (hlaw 0)
  rcases eq_zero_or_pos v with rfl | hv
  · refine ⟨1, zero_lt_one, ?_⟩
    have hr : ((1 : ℝ) : EReal) < (brycSmolenskiScaledRate ρ 0 K : EReal) := by
      simp only [NNReal.coe_zero, zero_div] at hK
      simp only [brycSmolenskiScaledRate_zero_var, hK.ne', ↓reduceIte, EReal.coe_ennreal_top]
      exact EReal.coe_lt_top 1
    filter_upwards [eventually_prob_ar1QuadAvg_ge_le_exp_of_lt hindep hlaw hρ hK.le hr]
      with T hT
    have hsub : {ω | K < ar1QuadAvg ρ T (fun t ↦ ξ t ω)} ⊆
        {ω | K ≤ ar1QuadAvg ρ T (fun t ↦ ξ t ω)} := fun _ (hω : K < _) ↦ hω.le
    have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hT)
    rwa [ENNReal.toReal_ofReal (exp_pos _).le] at hreal_le
  · have hv_pos : (0 : ℝ) < (v : ℝ) := hv
    have hK_pos : 0 < K := lt_trans (div_pos hv_pos (one_sub_sq_pos hρ)) hK
    have hI_pos : 0 < (brycSmolenskiScaledRate ρ v K).toReal :=
      ENNReal.toReal_pos (brycSmolenskiScaledRate_pos_of_ne_mean hρ v hK.ne').ne'
        (brycSmolenskiScaledRate_ne_top ρ hv hK_pos)
    refine ⟨(brycSmolenskiScaledRate ρ v K).toReal / 2, half_pos hI_pos, ?_⟩
    exact (eventually_prob_ar1QuadAvg_gt_le hv hindep hlaw hρ hK).mono fun T hT ↦
      hT.trans_eq (by congr 1; ring)

/-- Convergence to `0` of `P.real {ω | K < ar1QuadAvg ρ T (fun t ↦ ξ t ω)}` for every `v : ℝ≥0`
and `K > (v : ℝ) / (1 - ρ²)`. -/
theorem tendsto_prob_ar1QuadAvg_gt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun ξ P)
    (hlaw : ∀ t : ℕ, HasLaw (ξ t) (gaussianReal 0 v) P) {ρ : ℝ} (hρ : |ρ| < 1)
    {K : ℝ} (hK : (v : ℝ) / (1 - ρ ^ 2) < K) :
    Tendsto (fun T : ℕ ↦ P.real {ω | K < ar1QuadAvg ρ T (fun t ↦ ξ t ω)}) atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, hev⟩ := exists_pos_eventually_prob_ar1QuadAvg_gt_le hindep hlaw hρ hK
  have hexp : Tendsto (fun T : ℕ ↦ exp (-(T : ℝ) * c)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (neg_neg_of_pos hc_pos)).congr
        fun _ ↦ by ring)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev hexp

end MainLDP

end ProbabilityTheory
