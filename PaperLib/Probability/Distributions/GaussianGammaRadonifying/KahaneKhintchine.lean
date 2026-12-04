/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.GaussianGammaRadonifying.GammaRadonifying
public import PaperLib.Probability.Distributions.GaussianGammaRadonifying.RadonProduct

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Kahane–Khintchine Inequalities and Multilinear Moment Equivalence

Universal Gaussian Kahane–Khintchine $L^p$–$L^q$ moment equivalence on arbitrary real Banach
spaces, its finite Gaussian sum and $i$-fold continuous multilinear extensions over `radonPi γ i`,
and concrete non-vacuity witnesses on `gaussianReal 0 1`.

## Main declarations

* `ProbabilityTheory.gaussianKahaneConst`, `ProbabilityTheory.gaussianKahaneConst_def`,
  `ProbabilityTheory.one_le_gaussianKahaneConst`, `ProbabilityTheory.gaussianKahaneConst_pos`:
  explicit universal Kahane–Khintchine constant `K(p, q) ≥ 1` depending only on `p, q`.
* `ProbabilityTheory.IsGaussian.lp_norm_le_lq_norm`:
  `(∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q) ≤ gaussianKahaneConst p q * (∫ x, ‖x‖ ^ p ∂γ) ^ (1 / p)` for any
  centered inner-regular Gaussian measure `γ` on any real Banach space and `1 ≤ p, q`.
* `ProbabilityTheory.IsGaussian.clm_lp_norm_le_lq_norm`: pushforward form for `L : X →L[ℝ] Y`.
* `ProbabilityTheory.gaussian_sum_lp_le_lq`: finite Gaussian sum form over `stdGaussian`.
* `ProbabilityTheory.IsGaussian.multilinear_lp_norm_le_lq_norm`: multilinear extension to
  `ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ X) Y` on `radonPi γ i` with constant
  `(gaussianKahaneConst p q) ^ i`.
* `ProbabilityTheory.norm_covarianceRKHSEmbGamma_gaussianReal_std`,
  `ProbabilityTheory.gaussian_sum_lp_le_lq_witness_real`,
  `ProbabilityTheory.multilinear_lp_norm_witness_gaussianReal_std`: concrete non-vacuity witnesses.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Section 1: Universal Kahane–Khintchine Constant and Fernique Bound -/

/-- Universal exponential-tail constant at ball probability `3 / 4` in Fernique's theorem. -/
noncomputable def ferniqueTailSum : ℝ :=
  Real.exp (Fernique.logRatio (3 / 4 : ℝ≥0∞)) +
    ∑' n : ℕ, Real.exp (-2⁻¹ * Real.log ((3 / 4 : ℝ≥0∞) / (1 - (3 / 4 : ℝ≥0∞))).toReal * 2 ^ n)

private lemma three_div_four_gt_inv_two : (2 : ℝ≥0∞)⁻¹ < (3 / 4 : ℝ≥0∞) := by
  have h : (2 : ℝ≥0∞)⁻¹ = (2 / 4 : ℝ≥0∞) := by
    rw [ENNReal.div_eq_inv_mul]
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  rw [h]
  exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)

private lemma three_div_four_lt_one : (3 / 4 : ℝ≥0∞) < 1 := by
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
  norm_num

private lemma three_div_four_add_one_div_four : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma one_sub_three_div_four : (1 : ℝ≥0∞) - (3 / 4 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
  nth_rw 1 [← three_div_four_add_one_div_four]
  rw [add_comm]
  exact ENNReal.add_sub_cancel_right (ENNReal.div_ne_top (by norm_num : (3 : ℝ≥0∞) ≠ ∞)
    (by norm_num : (4 : ℝ≥0∞) ≠ 0))

private lemma three_div_four_ratio_toReal :
    ((3 / 4 : ℝ≥0∞) / (1 - (3 / 4 : ℝ≥0∞))).toReal = 3 := by
  rw [one_sub_three_div_four, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
  norm_num

private lemma logRatio_three_div_four_pos : 0 < Fernique.logRatio (3 / 4 : ℝ≥0∞) :=
  Fernique.logRatio_pos three_div_four_gt_inv_two three_div_four_lt_one

private lemma summable_ferniqueTail :
    Summable fun n : ℕ ↦
      Real.exp (-2⁻¹ * Real.log ((3 / 4 : ℝ≥0∞) / (1 - (3 / 4 : ℝ≥0∞))).toReal * 2 ^ n) := by
  rw [three_div_four_ratio_toReal]
  have hneg : -2⁻¹ * Real.log 3 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))
  exact Real.summable_exp_nat_mul_of_ge hneg (fun n ↦ mod_cast (Nat.lt_pow_self (by norm_num)).le)

private lemma ferniqueTailSum_pos : 0 < ferniqueTailSum := by
  refine add_pos_of_pos_of_nonneg (Real.exp_pos _) ?_
  exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma ofReal_ferniqueTailSum :
    ENNReal.ofReal ferniqueTailSum =
      ENNReal.ofReal (Real.exp (Fernique.logRatio (3 / 4 : ℝ≥0∞))) +
        ∑' n : ℕ, ENNReal.ofReal
          (Real.exp (-2⁻¹ * Real.log ((3 / 4 : ℝ≥0∞) / (1 - (3 / 4 : ℝ≥0∞))).toReal * 2 ^ n)) := by
  rw [ferniqueTailSum, ENNReal.ofReal_add (Real.exp_pos _).le
    (tsum_nonneg fun _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) summable_ferniqueTail]

private lemma rpow_le_const_mul_exp {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    u ^ r ≤ (r / Real.exp 1) ^ r * Real.exp u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [Real.zero_rpow hr.ne']; positivity
  · have hlog : Real.log (u / r) ≤ u / r - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hr)
    have hmul : r * Real.log (u / r) ≤ u - r := by
      have h1 := mul_le_mul_of_nonneg_left hlog hr.le
      rwa [mul_sub, mul_div_cancel₀ _ hr.ne', mul_one] at h1
    have hexp : Real.exp (r * Real.log (u / r)) ≤ Real.exp (u - r) := Real.exp_le_exp.mpr hmul
    rw [Real.exp_sub, mul_comm r, ← Real.rpow_def_of_pos (div_pos hu_pos hr),
      Real.div_rpow hu_pos.le hr.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hr r) (Real.exp_pos r)] at hexp
    calc u ^ r = u ^ r * Real.exp r / Real.exp r := by
            rw [mul_div_cancel_right₀ _ (Real.exp_pos r).ne']
      _ ≤ Real.exp u * r ^ r / Real.exp r :=
            div_le_div_of_nonneg_right hexp (Real.exp_pos r).le
      _ = (r / Real.exp 1) ^ r * Real.exp u := by
            rw [Real.div_rpow hr.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul]; ring

/-- Explicit universal Gaussian Kahane–Khintchine constant `K(p, q) ≥ 1` depending only on `p, q`
such that `(∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q) ≤ gaussianKahaneConst p q * (∫ x, ‖x‖ ^ p ∂γ) ^ (1 / p)`
for every centered inner-regular Gaussian measure `γ` on any real Banach space and `1 ≤ p, q`. -/
noncomputable def gaussianKahaneConst (p q : ℝ) : ℝ :=
  if q ≤ p then 1
  else max 1 (4 / √(Fernique.logRatio (3 / 4 : ℝ≥0∞)) *
    ((q / 2 / Real.exp 1) ^ (q / 2) * ferniqueTailSum) ^ (1 / q))

/-- Definitional unfolding of `gaussianKahaneConst`. -/
theorem gaussianKahaneConst_def (p q : ℝ) :
    gaussianKahaneConst p q =
      if q ≤ p then 1
      else max 1 (4 / √(Fernique.logRatio (3 / 4 : ℝ≥0∞)) *
        ((q / 2 / Real.exp 1) ^ (q / 2) * ferniqueTailSum) ^ (1 / q)) := by
  rfl

/-- `gaussianKahaneConst p q ≥ 1` for all `p, q : ℝ`. -/
theorem one_le_gaussianKahaneConst (p q : ℝ) : 1 ≤ gaussianKahaneConst p q := by
  rw [gaussianKahaneConst_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- `gaussianKahaneConst p q > 0` for all `p, q : ℝ`. -/
theorem gaussianKahaneConst_pos (p q : ℝ) : 0 < gaussianKahaneConst p q :=
  zero_lt_one.trans_le (one_le_gaussianKahaneConst p q)

private lemma eLpNorm_rpow_eq_integral_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    ((hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable)]
  exact congrArg ENNReal.toReal (lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le])

private lemma lp_norm_le_lq_norm_of_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → E}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) ≤ (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  have hfq : MemLp f (ENNReal.ofReal q) μ := hf.mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  rw [← eLpNorm_rpow_eq_integral_rpow hq hfq, ← eLpNorm_rpow_eq_integral_rpow hp hf]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqp))

private lemma measure_norm_le_four_mul_integral_ge_three_div_four {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (γ : Measure E) [IsProbabilityMeasure γ] (hint : Integrable (id : E → E) γ)
    (hm₁_pos : 0 < ∫ x, ‖x‖ ∂γ) :
    (3 / 4 : ℝ≥0∞) ≤ γ {x : E | ‖x‖ ≤ 4 * ∫ y, ‖y‖ ∂γ} := by
  set m₁ : ℝ := ∫ x, ‖x‖ ∂γ
  let a : ℝ := 4 * m₁
  have hgt_le : γ {x : E | a < ‖x‖} ≤ (1 / 4 : ℝ≥0∞) := by
    have hge := mul_meas_ge_le_lintegral₀ hint.aestronglyMeasurable.eNorm (ENNReal.ofReal a)
    have hsub : {x : E | a < ‖x‖} ⊆ {x : E | ENNReal.ofReal a ≤ ‖id x‖ₑ} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, id_eq] at hx ⊢
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx.le
    have hlint : ∫⁻ x, ‖id x‖ₑ ∂γ = ENNReal.ofReal m₁ := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      have h2 : ENNReal.ofReal (∫ x : E, ‖id x‖ ∂γ) = ENNReal.ofReal m₁ := rfl
      rw [← h2, h1]
      exact lintegral_congr fun x ↦ by rw [id_eq, ofReal_norm]
    have h1 : ENNReal.ofReal a * γ {x : E | a < ‖x‖} ≤ ENNReal.ofReal m₁ :=
      (mul_le_mul_right (measure_mono hsub) _).trans (hge.trans_eq hlint)
    have ha_eq : ENNReal.ofReal a = 4 * ENNReal.ofReal m₁ := by
      rw [show a = 4 * m₁ from rfl, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [ha_eq, mul_assoc] at h1
    have hcancel : (4 : ℝ≥0∞) * γ {x : E | a < ‖x‖} ≤ 1 := by
      have hm0 : ENNReal.ofReal m₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hm₁_pos).ne'
      have hmT : ENNReal.ofReal m₁ ≠ ∞ := ENNReal.ofReal_ne_top
      refine (ENNReal.mul_le_mul_iff_left hm0 hmT).mp ?_
      calc (4 * γ {x : E | a < ‖x‖}) * ENNReal.ofReal m₁
          = 4 * (ENNReal.ofReal m₁ * γ {x : E | a < ‖x‖}) := by
            rw [mul_assoc, mul_comm (γ _) (ENNReal.ofReal m₁)]
        _ ≤ ENNReal.ofReal m₁ := h1
        _ = 1 * ENNReal.ofReal m₁ := (one_mul _).symm
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
    exact hcancel
  have hcompl : {x : E | ‖x‖ ≤ a}ᶜ = {x : E | a < ‖x‖} := by ext x; simp
  have hmeas_ball : MeasurableSet {x : E | ‖x‖ ≤ a} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hsum := measure_add_measure_compl (μ := γ) hmeas_ball
  rw [measure_univ, hcompl] at hsum
  have h1 : (3 / 4 : ℝ≥0∞) + γ {x : E | a < ‖x‖} ≤ 1 :=
    (add_le_add_right hgt_le _).trans_eq three_div_four_add_one_div_four
  rw [← hsum] at h1
  exact (ENNReal.add_le_add_iff_right (measure_ne_top γ _)).mp h1

private lemma lp_norm_le_lq_norm_secondCountable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] (hγ0 : ∫ x, x ∂γ = 0)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q) ≤ gaussianKahaneConst p q * (∫ x, ‖x‖ ^ p ∂γ) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  by_cases hqp : q ≤ p
  · simp only [gaussianKahaneConst_def, hqp, ↓reduceIte, one_mul]
    exact lp_norm_le_lq_norm_of_le hp_pos hq_pos hqp
      (IsGaussian.memLp_id γ (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
  have hL1_le_Lp : ∫ x, ‖x‖ ∂γ ≤ (∫ x, ‖x‖ ^ p ∂γ) ^ (1 / p) := by
    have h1 := lp_norm_le_lq_norm_of_le hp_pos zero_lt_one hp
      (IsGaussian.memLp_id γ (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    simpa [Real.rpow_one] using h1
  set m₁ : ℝ := ∫ x, ‖x‖ ∂γ
  have hm₁_nonneg : 0 ≤ m₁ := integral_nonneg fun _ ↦ norm_nonneg _
  by_cases hm₁ : m₁ = 0
  · have hae0 : (fun x : E ↦ ‖x‖) =ᵐ[γ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
        IsGaussian.integrable_id.norm).mp hm₁
    have hq0 : ∫ x, ‖x‖ ^ q ∂γ = 0 := by
      have h0 : (fun x : E ↦ ‖x‖ ^ q) =ᵐ[γ] fun _ ↦ (0 : ℝ) := hae0.mono fun x hx ↦ by
        simp only [Pi.zero_apply] at hx
        change ‖x‖ ^ q = 0
        rw [hx, Real.zero_rpow hq_pos.ne']
      rw [integral_congr_ae h0, integral_zero]
    rw [hq0, Real.zero_rpow (one_div_pos.mpr hq_pos).ne']
    exact mul_nonneg (gaussianKahaneConst_pos p q).le
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
  have hm₁_pos : 0 < m₁ := lt_of_le_of_ne hm₁_nonneg (Ne.symm hm₁)
  let a : ℝ := 4 * m₁
  have ha_pos : 0 < a := by positivity
  have hmarkov : (3 / 4 : ℝ≥0∞) ≤ γ {x : E | ‖x‖ ≤ a} :=
    measure_norm_le_four_mul_integral_ge_three_div_four γ IsGaussian.integrable_id hm₁_pos
  have hrot := IsGaussian.map_rotation_eq_self (μ := γ) hγ0 (-(π / 4))
  have hfern := lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self hrot hmarkov
    three_div_four_gt_inv_two
  rw [← ofReal_ferniqueTailSum] at hfern
  let C : ℝ := Fernique.logRatio (3 / 4 : ℝ≥0∞) * a⁻¹ ^ 2
  have hC_pos : 0 < C := mul_pos logRatio_three_div_four_pos (by positivity)
  have hpt : ∀ x : E,
      ENNReal.ofReal (C ^ (q / 2) * ‖x‖ ^ q) ≤
        ENNReal.ofReal ((q / 2 / Real.exp 1) ^ (q / 2)) *
          ENNReal.ofReal (Real.exp (C * ‖x‖ ^ 2)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : C ^ (q / 2) * ‖x‖ ^ q = (C * ‖x‖ ^ 2) ^ (q / 2) := by
      rw [Real.mul_rpow hC_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2; ring
    rw [hpow]
    exact rpow_le_const_mul_exp (half_pos hq_pos) (mul_nonneg hC_pos.le (sq_nonneg _))
  have hlint_q : ENNReal.ofReal (C ^ (q / 2) * ∫ x, ‖x‖ ^ q ∂γ) ≤
      ENNReal.ofReal ((q / 2 / Real.exp 1) ^ (q / 2) * ferniqueTailSum) := by
    have hint_q : Integrable (fun x : E ↦ ‖x‖ ^ q) γ :=
      (IsGaussian.memLp_id γ (ENNReal.ofReal q) ENNReal.ofReal_ne_top).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top |>.congr (ae_of_all _ fun x ↦ by
          rw [ENNReal.toReal_ofReal hq_pos.le]; rfl)
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hint_q.const_mul _)
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg hC_pos.le _)
          (Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    calc ∫⁻ x, ENNReal.ofReal (C ^ (q / 2) * ‖x‖ ^ q) ∂γ
        ≤ ∫⁻ x, ENNReal.ofReal ((q / 2 / Real.exp 1) ^ (q / 2)) *
            ENNReal.ofReal (Real.exp (C * ‖x‖ ^ 2)) ∂γ := lintegral_mono hpt
      _ = ENNReal.ofReal ((q / 2 / Real.exp 1) ^ (q / 2)) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (C * ‖x‖ ^ 2)) ∂γ :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal ((q / 2 / Real.exp 1) ^ (q / 2)) * ENNReal.ofReal ferniqueTailSum :=
            mul_le_mul_right hfern _
  have hreal_q : C ^ (q / 2) * ∫ x, ‖x‖ ^ q ∂γ ≤
      (q / 2 / Real.exp 1) ^ (q / 2) * ferniqueTailSum :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      ferniqueTailSum_pos.le)).mp hlint_q
  have hpow_q : (C ^ (q / 2) * ∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q) ≤
      ((q / 2 / Real.exp 1) ^ (q / 2) * ferniqueTailSum) ^ (1 / q) :=
    Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hC_pos.le _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) hreal_q
      (one_div_pos.mpr hq_pos).le
  rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul hC_pos.le, show (q / 2) * (1 / q) = 1 / 2 by field_simp,
    ← Real.sqrt_eq_rpow] at hpow_q
  have hsqrtC : √C = √(Fernique.logRatio (3 / 4 : ℝ≥0∞)) / a := by
    rw [show C = Fernique.logRatio (3 / 4 : ℝ≥0∞) * a⁻¹ ^ 2 from rfl,
      Real.sqrt_mul logRatio_three_div_four_pos.le, Real.sqrt_sq (inv_nonneg.mpr ha_pos.le),
      ← div_eq_mul_inv]
  rw [hsqrtC] at hpow_q
  have hbound_m1 : (∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q) ≤
      (4 / √(Fernique.logRatio (3 / 4 : ℝ≥0∞)) *
        ((q / 2 / Real.exp 1) ^ (q / 2) * ferniqueTailSum) ^ (1 / q)) * m₁ := by
    have hsqrt_pos : 0 < √(Fernique.logRatio (3 / 4 : ℝ≥0∞)) :=
      Real.sqrt_pos.mpr logRatio_three_div_four_pos
    have h1 := mul_le_mul_of_nonneg_left hpow_q (div_pos ha_pos hsqrt_pos).le
    have hcancel : a / √(Fernique.logRatio (3 / 4 : ℝ≥0∞)) *
        (√(Fernique.logRatio (3 / 4 : ℝ≥0∞)) / a * (∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q)) =
        (∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q) := by field_simp [ha_pos.ne', hsqrt_pos.ne']
    rw [hcancel] at h1
    refine h1.trans_eq ?_
    simp only [a]; ring
  have hK : 4 / √(Fernique.logRatio (3 / 4 : ℝ≥0∞)) *
      ((q / 2 / Real.exp 1) ^ (q / 2) * ferniqueTailSum) ^ (1 / q) ≤
      gaussianKahaneConst p q := by
    simp only [gaussianKahaneConst_def, hqp, ↓reduceIte]
    exact le_max_right _ _
  calc (∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q)
      ≤ (4 / √(Fernique.logRatio (3 / 4 : ℝ≥0∞)) *
          ((q / 2 / Real.exp 1) ^ (q / 2) * ferniqueTailSum) ^ (1 / q)) * m₁ := hbound_m1
    _ ≤ gaussianKahaneConst p q * m₁ := mul_le_mul_of_nonneg_right hK hm₁_nonneg
    _ ≤ gaussianKahaneConst p q * (∫ x, ‖x‖ ^ p ∂γ) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left hL1_le_Lp (gaussianKahaneConst_pos p q).le

/-! ### Section 2: General Banach Space, CLM, Gaussian Sum, and Multilinear Kahane–Khintchine -/

/-- **Gaussian Kahane–Khintchine inequality** on arbitrary real Banach spaces: for any centered
inner-regular Gaussian measure `γ` on a real Banach space `E` and `1 ≤ p, q`,
`(∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q) ≤ gaussianKahaneConst p q * (∫ x, ‖x‖ ^ p ∂γ) ^ (1 / p)`. -/
theorem IsGaussian.lp_norm_le_lq_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (γ : Measure E) [IsGaussian γ] [γ.InnerRegular] (hγ0 : ∫ x, x ∂γ = 0)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∫ x, ‖x‖ ^ q ∂γ) ^ (1 / q) ≤ gaussianKahaneConst p q * (∫ x, ‖x‖ ^ p ∂γ) ^ (1 / p) := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem γ
  let γ₀ := γ.comap (Subtype.val : X₀ → E)
  have _ : CompleteSpace X₀ := hclosed.completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → E) :=
    MeasurableEmbedding.subtype_coe hclosed.measurableSet
  have hmap : γ₀.map Subtype.val = γ := map_comap_subtypeVal_eq hclosed hnull
  have _ : IsGaussian γ₀ := isGaussian_comap_subtypeVal γ hclosed hnull
  have hmp : MeasurePreserving (Subtype.val : X₀ → E) γ₀ γ := ⟨hemb.measurable, hmap⟩
  have hγ₀0 : ∫ x : X₀, x ∂γ₀ = 0 := by
    apply Subtype.ext
    have h1 := X₀.subtypeL.integral_comp_comm (IsGaussian.integrable_id (μ := γ₀))
    have h2 : ∫ x : X₀, (x : E) ∂γ₀ = ∫ x : E, x ∂γ := hmp.integral_comp hemb (id : E → E)
    change X₀.subtypeL (∫ x : X₀, id x ∂γ₀) = 0
    rw [← h1]
    simpa only [Submodule.coe_subtypeL, Submodule.coe_subtype, id_eq, h2] using hγ0
  have hint_r : ∀ r : ℝ, ∫ x : X₀, ‖x‖ ^ r ∂γ₀ = ∫ x : E, ‖x‖ ^ r ∂γ := fun r ↦
    hmp.integral_comp hemb (fun x : E ↦ ‖x‖ ^ r)
  rw [← hint_r q, ← hint_r p]
  exact lp_norm_le_lq_norm_secondCountable γ₀ hγ₀0 hp hq

/-- **Continuous-linear-map Gaussian Kahane–Khintchine inequality**: for any centered inner-regular
Gaussian measure `γ` on a real Banach space `X`, any `L : X →L[ℝ] Y` into a real Banach space `Y`,
and `1 ≤ p, q`,
`(∫ h, ‖L h‖ ^ q ∂γ) ^ (1 / q) ≤ gaussianKahaneConst p q * (∫ h, ‖L h‖ ^ p ∂γ) ^ (1 / p)`. -/
theorem IsGaussian.clm_lp_norm_le_lq_norm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (γ : Measure X) [IsGaussian γ] [γ.InnerRegular] (hγ0 : ∫ h, h ∂γ = 0)
    (L : X →L[ℝ] Y) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∫ h, ‖L h‖ ^ q ∂γ) ^ (1 / q) ≤ gaussianKahaneConst p q * (∫ h, ‖L h‖ ^ p ∂γ) ^ (1 / p) := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  let ν : Measure Y := γ.map L
  have _ : IsGaussian ν := isGaussian_map L
  have _ : ν.InnerRegular := Measure.InnerRegular.map_of_continuous L.continuous
  have hν0 : ∫ y, y ∂ν = 0 := by
    have hmeas : AEStronglyMeasurable (id : Y → Y) ν :=
      (IsGaussian.integrable_id_of_innerRegular ν).aestronglyMeasurable
    change ∫ y, id y ∂ν = 0
    rw [integral_map L.continuous.measurable.aemeasurable hmeas]
    simpa [hγ0] using L.integral_comp_comm (IsGaussian.integrable_id_of_innerRegular γ)
  have hint_r : ∀ r : ℝ, 1 ≤ r → ∫ y, ‖y‖ ^ r ∂ν = ∫ h, ‖L h‖ ^ r ∂γ := fun r hr ↦ by
    have hr_pos : 0 < r := by linarith
    have hmem : MemLp (id : Y → Y) (ENNReal.ofReal r) ν :=
      IsGaussian.memLp_id_of_innerRegular ν (ENNReal.ofReal r) ENNReal.ofReal_ne_top
    have hmeas : AEStronglyMeasurable (fun y : Y ↦ ‖y‖ ^ r) ν :=
      (hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top).aestronglyMeasurable.congr (ae_of_all _ fun y ↦ by
          rw [ENNReal.toReal_ofReal hr_pos.le]; rfl)
    exact integral_map L.continuous.measurable.aemeasurable hmeas
  rw [← hint_r q hq, ← hint_r p hp]
  exact IsGaussian.lp_norm_le_lq_norm ν hν0 hp hq

/-- **Finite Gaussian sum Kahane–Khintchine inequality**: for any finite family `y : ι → Y` in a
real Banach space and `1 ≤ p, q`,
`(∫ g, ‖∑ k, g k • y k‖ ^ q ∂stdGaussian) ^ (1 / q) ≤
gaussianKahaneConst p q * (∫ g, ‖∑ k, g k • y k‖ ^ p ∂stdGaussian) ^ (1 / p)`. -/
theorem gaussian_sum_lp_le_lq {ι Y : Type*} [Fintype ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (y : ι → Y) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∫ g : EuclideanSpace ℝ ι, ‖∑ k, g k • y k‖ ^ q ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / q) ≤
      gaussianKahaneConst p q *
        (∫ g : EuclideanSpace ℝ ι, ‖∑ k, g k • y k‖ ^ p
          ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (1 / p) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] Y := ∑ k : ι, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (y k)
  have hL : ∀ g : EuclideanSpace ℝ ι, L g = ∑ k, g k • y k := fun g ↦ by
    simp [L, ContinuousLinearMap.smulRight_apply]
  simpa only [hL] using
    IsGaussian.clm_lp_norm_le_lq_norm (stdGaussian (EuclideanSpace ℝ ι))
      integral_id_stdGaussian L hp hq

private lemma multilinear_slice_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (γ : Measure X) [IsGaussian γ] [γ.InnerRegular] (i : ℕ)
    [MeasurableSpace (Fin i → X)] [BorelSpace (Fin i → X)]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (i + 1) ↦ X) Y) :
    ∃ Φ : X →L[ℝ] Lp Y (ENNReal.ofReal p) (radonPi γ i),
      ∀ y : X, (Φ y : (Fin i → X) → Y) =ᵐ[radonPi γ i] fun z ↦ L (Fin.cons y z) := by
  have hp_pos : 0 < p := by linarith
  have hν_p : MemLp (id : X → X) (ENNReal.ofReal p) γ :=
    IsGaussian.memLp_id_of_innerRegular γ (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hmem : ∀ y : X, MemLp (fun z : Fin i → X ↦ L (Fin.cons y z)) (ENNReal.ofReal p)
      (radonPi γ i) := fun y ↦ by
    simpa only [ContinuousMultilinearMap.curryLeft_apply] using
      memLp_multilinear_radonPi γ i ENNReal.ofReal_ne_top hν_p (L.curryLeft y)
  let Cprod : ℝ := (∫ z : Fin i → X, (∏ t : Fin i, ‖z t‖) ^ p ∂radonPi γ i) ^ (1 / p)
  have hCprod_int : Integrable (fun z : Fin i → X ↦ (∏ t : Fin i, ‖z t‖) ^ p) (radonPi γ i) :=
    integrable_prod_norm_rpow_radonPi γ i hp_pos hν_p
  refine ⟨LinearMap.mkContinuous
    { toFun := fun y ↦ (hmem y).toLp (fun z ↦ L (Fin.cons y z))
      map_add' := fun y₁ y₂ ↦ Lp.ext <| by
        filter_upwards [(hmem (y₁ + y₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem y₁).toLp _) ((hmem y₂).toLp _),
          (hmem y₁).coeFn_toLp, (hmem y₂).coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, ← L.curryLeft_apply, map_add,
          add_apply, L.curryLeft_apply, L.curryLeft_apply]
      map_smul' := fun c y ↦ Lp.ext <| by
        filter_upwards [(hmem (c • y)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem y).toLp _), (hmem y).coeFn_toLp] with z h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, ← L.curryLeft_apply, map_smul,
          smul_apply, L.curryLeft_apply] }
    (‖L‖ * Cprod) (fun y ↦ ?_), fun y ↦ (hmem y).coeFn_toLp⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_toLp, eLpNorm_rpow_eq_integral_rpow hp_pos (hmem y)]
  have hint_y : Integrable (fun z : Fin i → X ↦ ‖L (Fin.cons y z)‖ ^ p) (radonPi γ i) :=
    (hmem y).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top |>.congr
      (ae_of_all _ fun z ↦ by rw [ENNReal.toReal_ofReal hp_pos.le])
  have hle : ∫ z : Fin i → X, ‖L (Fin.cons y z)‖ ^ p ∂radonPi γ i ≤
      (‖L‖ * ‖y‖) ^ p * ∫ z : Fin i → X, (∏ t : Fin i, ‖z t‖) ^ p ∂radonPi γ i := by
    rw [← integral_const_mul]
    refine integral_mono hint_y (hCprod_int.const_mul _) fun z ↦ ?_
    rw [← Real.mul_rpow (mul_nonneg (norm_nonneg L) (norm_nonneg y))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
    have hpt : ‖L (Fin.cons y z)‖ ≤ ‖L‖ * ‖y‖ * ∏ t : Fin i, ‖z t‖ := by
      calc ‖L (Fin.cons y z)‖ = ‖L.curryLeft y z‖ := by rw [L.curryLeft_apply]
        _ ≤ ‖L.curryLeft y‖ * ∏ t : Fin i, ‖z t‖ := (L.curryLeft y).le_opNorm z
        _ ≤ ‖L.curryLeft‖ * ‖y‖ * ∏ t : Fin i, ‖z t‖ :=
            mul_le_mul_of_nonneg_right (L.curryLeft.le_opNorm y)
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        _ = ‖L‖ * ‖y‖ * ∏ t : Fin i, ‖z t‖ := by rw [L.curryLeft_norm]
    exact Real.rpow_le_rpow (norm_nonneg _) hpt hp_pos.le
  calc (∫ z : Fin i → X, ‖L (Fin.cons y z)‖ ^ p ∂radonPi γ i) ^ (1 / p)
      ≤ ((‖L‖ * ‖y‖) ^ p * ∫ z : Fin i → X, (∏ t : Fin i, ‖z t‖) ^ p ∂radonPi γ i) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle
          (one_div_pos.mpr hp_pos).le
    _ = ‖L‖ * Cprod * ‖y‖ := by
        rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg y)) _)
          (integral_nonneg fun _ ↦
            Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _),
          ← Real.rpow_mul (mul_nonneg (norm_nonneg L) (norm_nonneg y)),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        ring

/-- **Multilinear Gaussian Kahane–Khintchine inequality**: for any centered inner-regular Gaussian
measure `γ` on a real Banach space `X`, any continuous `i`-linear map
`L : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ X) Y` into a real Banach space `Y`, and
`1 ≤ p, q`,
`(∫ h, ‖L h‖ ^ q ∂radonPi γ i) ^ (1 / q) ≤
(gaussianKahaneConst p q) ^ i * (∫ h, ‖L h‖ ^ p ∂radonPi γ i) ^ (1 / p)`. -/
theorem IsGaussian.multilinear_lp_norm_le_lq_norm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (γ : Measure X) [IsGaussian γ] [γ.InnerRegular] (hγ0 : ∫ h, h ∂γ = 0)
    (i : ℕ) [m_i : MeasurableSpace (Fin i → X)] [hb_i : BorelSpace (Fin i → X)]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ X) Y)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∫ h, ‖L h‖ ^ q ∂radonPi γ i) ^ (1 / q) ≤
      (gaussianKahaneConst p q) ^ i * (∫ h, ‖L h‖ ^ p ∂radonPi γ i) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  by_cases hqp : q ≤ p
  · simp only [gaussianKahaneConst_def, hqp, ↓reduceIte, one_pow, one_mul]
    exact lp_norm_le_lq_norm_of_le hp_pos hq_pos hqp
      (memLp_multilinear_radonPi γ i ENNReal.ofReal_ne_top
        (IsGaussian.memLp_id_of_innerRegular γ (ENNReal.ofReal p) ENNReal.ofReal_ne_top) L)
  revert m_i hb_i L
  induction i with
  | zero =>
    intro m_0 hb_0 L
    rw [radonPi_zero, integral_dirac, integral_dirac, pow_zero, one_mul,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hq_pos.ne', mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  | succ i ih =>
    intro m_succ hb_succ L
    let m_sub : MeasurableSpace (Fin i → X) := borel (Fin i → X)
    have hb_sub : @BorelSpace (Fin i → X) _ m_sub := ⟨rfl⟩
    have hν_q : MemLp (id : X → X) (ENNReal.ofReal q) γ :=
      IsGaussian.memLp_id_of_innerRegular γ (ENNReal.ofReal q) ENNReal.ofReal_ne_top
    have hν_p : MemLp (id : X → X) (ENNReal.ofReal p) γ :=
      IsGaussian.memLp_id_of_innerRegular γ (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    have hLq_int : Integrable (fun h : Fin (i + 1) → X ↦ ‖L h‖ ^ q) (radonPi γ (i + 1)) :=
      (memLp_multilinear_radonPi γ (i + 1) ENNReal.ofReal_ne_top hν_q L).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top |>.congr (ae_of_all _ fun h ↦ by
          rw [ENNReal.toReal_ofReal hq_pos.le])
    have hLp_int : Integrable (fun h : Fin (i + 1) → X ↦ ‖L h‖ ^ p) (radonPi γ (i + 1)) :=
      (memLp_multilinear_radonPi γ (i + 1) ENNReal.ofReal_ne_top hν_p L).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top |>.congr (ae_of_all _ fun h ↦ by
          rw [ENNReal.toReal_ofReal hp_pos.le])
    have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    obtain ⟨Φ, hΦ_ae⟩ := multilinear_slice_clm γ i hp L
    have hΦ_norm : ∀ y : X,
        ‖Φ y‖ = (∫ z : Fin i → X, ‖L (Fin.cons y z)‖ ^ p ∂radonPi γ i) ^ (1 / p) := by
      intro y
      have hmem : MemLp (fun z : Fin i → X ↦ L (Fin.cons y z)) (ENNReal.ofReal p) (radonPi γ i) :=
        (Lp.memLp (Φ y)).ae_eq (hΦ_ae y)
      rw [Lp.norm_def, eLpNorm_congr_ae (hΦ_ae y), eLpNorm_rpow_eq_integral_rpow hp_pos hmem]
    have hslice_ih : ∀ y : X,
        ∫ z : Fin i → X, ‖L (Fin.cons y z)‖ ^ q ∂radonPi γ i ≤
          ((gaussianKahaneConst p q) ^ i) ^ q * ‖Φ y‖ ^ q := fun y ↦ by
      have h1 := @ih m_sub hb_sub (L.curryLeft y)
      simp only [ContinuousMultilinearMap.curryLeft_apply] at h1
      rw [← hΦ_norm y] at h1
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _) h1 hq_pos.le
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one,
        Real.mul_rpow (pow_nonneg (gaussianKahaneConst_pos p q).le i) (norm_nonneg _)] at h2
      exact h2
    have hΦ_int_q : Integrable (fun y : X ↦ ‖Φ y‖ ^ q) γ :=
      (Φ.comp_memLp' hν_q).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top |>.congr (ae_of_all _ fun y ↦ by
          rw [ENNReal.toReal_ofReal hq_pos.le]; rfl)
    have houter_int_q : Integrable (fun y : X ↦ ∫ z : Fin i → X, ‖L (Fin.cons y z)‖ ^ q
        ∂radonPi γ i) γ := integrable_integral_radonPi_succ γ i hLq_int
    have hstep1 : (∫ h : Fin (i + 1) → X, ‖L h‖ ^ q ∂radonPi γ (i + 1)) ^ (1 / q) ≤
        (gaussianKahaneConst p q) ^ i * (∫ y : X, ‖Φ y‖ ^ q ∂γ) ^ (1 / q) := by
      rw [integral_radonPi_succ γ i hLq_int]
      have hle := integral_mono houter_int_q (hΦ_int_q.const_mul _) hslice_ih
      rw [integral_const_mul] at hle
      calc (∫ y : X, (∫ z : Fin i → X, ‖L (Fin.cons y z)‖ ^ q ∂radonPi γ i) ∂γ) ^ (1 / q)
          ≤ (((gaussianKahaneConst p q) ^ i) ^ q * ∫ y : X, ‖Φ y‖ ^ q ∂γ) ^ (1 / q) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
              Real.rpow_nonneg (norm_nonneg _) _) hle (one_div_pos.mpr hq_pos).le
        _ = (gaussianKahaneConst p q) ^ i * (∫ y : X, ‖Φ y‖ ^ q ∂γ) ^ (1 / q) := by
            rw [Real.mul_rpow (Real.rpow_nonneg (pow_nonneg (gaussianKahaneConst_pos p q).le i) _)
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul (pow_nonneg (gaussianKahaneConst_pos p q).le i),
              mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hstep2 := IsGaussian.clm_lp_norm_le_lq_norm γ hγ0 Φ hp hq
    have hΦ_p : ∫ y : X, ‖Φ y‖ ^ p ∂γ = ∫ h : Fin (i + 1) → X, ‖L h‖ ^ p ∂radonPi γ (i + 1) := by
      rw [integral_radonPi_succ γ i hLp_int]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [hΦ_norm y, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hΦ_p] at hstep2
    calc (∫ h : Fin (i + 1) → X, ‖L h‖ ^ q ∂radonPi γ (i + 1)) ^ (1 / q)
        ≤ (gaussianKahaneConst p q) ^ i * (∫ y : X, ‖Φ y‖ ^ q ∂γ) ^ (1 / q) := hstep1
      _ ≤ (gaussianKahaneConst p q) ^ i * (gaussianKahaneConst p q *
            (∫ h : Fin (i + 1) → X, ‖L h‖ ^ p ∂radonPi γ (i + 1)) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hstep2 (pow_nonneg (gaussianKahaneConst_pos p q).le i)
      _ = (gaussianKahaneConst p q) ^ (i + 1) *
            (∫ h : Fin (i + 1) → X, ‖L h‖ ^ p ∂radonPi γ (i + 1)) ^ (1 / p) := by
          rw [pow_succ]; ring

/-! ### Section 3: Non-Vacuity Witnesses -/

/-- Non-vacuity witness: for the standard 1D Gaussian `gaussianReal 0 1`, the canonical
$\gamma$-radonifying embedding `covarianceRKHSEmbGamma` has norm `1`. -/
theorem norm_covarianceRKHSEmbGamma_gaussianReal_std :
    ‖IsGaussian.covarianceRKHSEmbGamma (gaussianReal 0 1) (by simp)‖ = 1 := by
  have hsq := IsGaussian.sq_norm_covarianceRKHSEmbGamma (gaussianReal 0 1) (by simp)
  have hint : ∫ h : ℝ, ‖h‖ ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
    rw [variance_eq_integral aemeasurable_id] at hvar
    simpa [Real.norm_eq_abs] using hvar
  rw [hint] at hsq
  nlinarith [norm_nonneg (IsGaussian.covarianceRKHSEmbGamma (gaussianReal 0 1) (by simp))]

/-- Non-vacuity witness for `gaussian_sum_lp_le_lq` on a nontrivial 2-term real Gaussian sum. -/
theorem gaussian_sum_lp_le_lq_witness_real :
    (∫ g : EuclideanSpace ℝ (Fin 2),
        ‖∑ k : Fin 2, g k • (1 : ℝ)‖ ^ (4 : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) ^
        (1 / (4 : ℝ)) ≤
      gaussianKahaneConst 2 4 *
        (∫ g : EuclideanSpace ℝ (Fin 2),
          ‖∑ k : Fin 2, g k • (1 : ℝ)‖ ^ (2 : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) ^
          (1 / (2 : ℝ)) :=
  gaussian_sum_lp_le_lq (fun _ : Fin 2 ↦ (1 : ℝ)) (by norm_num) (by norm_num)

/-- Non-vacuity witness for `IsGaussian.multilinear_lp_norm_le_lq_norm` on the bilinear
multiplication map over `radonPi (gaussianReal 0 1) 2`. -/
theorem multilinear_lp_norm_witness_gaussianReal_std :
    (∫ h : Fin 2 → ℝ, ‖ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ) h‖ ^ (4 : ℝ)
        ∂radonPi (gaussianReal 0 1) 2) ^ (1 / (4 : ℝ)) ≤
      (gaussianKahaneConst 2 4) ^ 2 *
        (∫ h : Fin 2 → ℝ, ‖ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ) h‖ ^ (2 : ℝ)
          ∂radonPi (gaussianReal 0 1) 2) ^ (1 / (2 : ℝ)) :=
  IsGaussian.multilinear_lp_norm_le_lq_norm (gaussianReal 0 1) (by simp) 2
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)) (by norm_num) (by norm_num)

end ProbabilityTheory
