/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.ShadowedRician

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Analytic.Binomial

/-!
# Laplace Transform, Moments, and Mean of the Shadowed-Rician Distribution

This module proves the moment generating / Laplace transform identity, polynomial and damped moment
integrability, and exact mean $2c + \Omega$ for `ProbabilityTheory.shadowedRicianMeasure m c Ω`
over all real parameters $m > 0$, $c > 0$, $\Omega \ge 0$, together with a fractional-shape
non-vacuity witness.

## Main declarations

* `ProbabilityTheory.integrable_exp_neg_mul_shadowedRicianMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_shadowedRicianMeasure`: Laplace transform
  $\mathbb{E}[e^{-s X}] = \alpha (\beta + s)^{m - 1} (\beta + s - \delta)^{-m}$ for
  $s > -(\beta - \delta)$.
* `ProbabilityTheory.integrable_pow_shadowedRicianMeasure`,
  `ProbabilityTheory.integrable_pow_mul_exp_neg_mul_shadowedRicianMeasure`,
  `ProbabilityTheory.integrable_id_shadowedRicianMeasure`: integrability of all polynomial and
  exponentially damped power moments.
* `ProbabilityTheory.integral_id_shadowedRicianMeasure`: exact mean $2c + \Omega$.
* `ProbabilityTheory.exists_isProbabilityMeasure_shadowedRicianMeasure`: fractional-shape and
  integer-shape non-vacuity witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Nat NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

private lemma continuous_re_kummerM_one_moments (m a : ℝ) :
    Continuous fun x : ℝ ↦ (Complex.kummerM (m : ℂ) 1 ((a * x : ℝ) : ℂ)).re := by
  have h0 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have han : AnalyticOnNhd ℂ (Complex.kummerM (m : ℂ) 1) Set.univ :=
    Complex.analyticOnNhd_kummerM (m : ℂ) h0
  have hC : Continuous (Complex.kummerM (m : ℂ) 1) :=
    continuous_iff_continuousAt.mpr fun z ↦ (han z trivial).continuousAt
  exact Complex.continuous_re.comp <|
    hC.comp <| Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)

/-- Integrability of `x ↦ exp (-s * x)` under `shadowedRicianMeasure m c Ω` whenever
`-(β - δ) < s`. -/
theorem integrable_exp_neg_mul_shadowedRicianMeasure {m c Ω s : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω)
    (hs : -(shadowedRicianBeta c - shadowedRicianDelta m c Ω) < s) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (shadowedRicianMeasure m c Ω) := by
  rw [integrable_shadowedRicianMeasure_iff]
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ ‖shadowedRicianPDFReal m c Ω x • Real.exp (-s * x)‖ₑ)
      (fun x : ℝ ↦ ENNReal.ofReal (shadowedRicianAlpha m c Ω) *
        ENNReal.ofReal (Real.exp (-(shadowedRicianBeta c + s) * x) *
          (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re))
      (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    have hf := shadowedRicianPDFReal_pos hm hc hΩ hx
    have hexp : Real.exp (-shadowedRicianBeta c * x) * Real.exp (-s * x) =
        Real.exp (-(shadowedRicianBeta c + s) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [smul_eq_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg hf.le (Real.exp_pos _).le),
      shadowedRicianPDFReal_of_pos hm hc hΩ hx,
      show shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
          (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re *
          Real.exp (-s * x) =
        shadowedRicianAlpha m c Ω *
          (Real.exp (-shadowedRicianBeta c * x) * Real.exp (-s * x) *
            (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re) by ring,
      hexp, ENNReal.ofReal_mul (shadowedRicianAlpha_pos hm hc hΩ).le]
  have hcompl : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ,
      ‖shadowedRicianPDFReal m c Ω x • Real.exp (-s * x)‖ₑ = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
    simp [shadowedRicianPDFReal_of_nonpos hx]
  have hsplit :
      (∫⁻ x in Set.Ioi (0 : ℝ), ‖shadowedRicianPDFReal m c Ω x • Real.exp (-s * x)‖ₑ) +
        (∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, ‖shadowedRicianPDFReal m c Ω x • Real.exp (-s * x)‖ₑ) =
      ∫⁻ x : ℝ, ‖shadowedRicianPDFReal m c Ω x • Real.exp (-s * x)‖ₑ :=
    lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))
  have hr : 0 < shadowedRicianBeta c + s := by
    linarith [shadowedRicianDelta_nonneg hm hc hΩ]
  have hδr : shadowedRicianDelta m c Ω < shadowedRicianBeta c + s := by linarith
  have hmeas_ker : AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-(shadowedRicianBeta c + s) * x) *
        (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re))
      (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_re_kummerM_one_moments m (shadowedRicianDelta m c Ω))).measurable.ennreal_ofReal
      |>.aemeasurable
  simp_rw [Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs]
  rw [← hsplit, hcompl, add_zero, setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul'' _ hmeas_ker,
    setLIntegral_exp_neg_mul_re_kummerM_one_Ioi hm hr (shadowedRicianDelta_nonneg hm hc hΩ) hδr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Exact Laplace transform of `shadowedRicianMeasure m c Ω` for `-(β - δ) < s`:
`∫ x, exp (-s * x) ∂μ = α * (β + s) ^ (m - 1) / (β + s - δ) ^ m`. -/
theorem integral_exp_neg_mul_shadowedRicianMeasure {m c Ω s : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω)
    (hs : -(shadowedRicianBeta c - shadowedRicianDelta m c Ω) < s) :
    ∫ x : ℝ, Real.exp (-s * x) ∂shadowedRicianMeasure m c Ω =
      shadowedRicianAlpha m c Ω * (shadowedRicianBeta c + s) ^ (m - 1) /
        (shadowedRicianBeta c + s - shadowedRicianDelta m c Ω) ^ m := by
  have hint := integrable_exp_neg_mul_shadowedRicianMeasure hm hc hΩ hs
  have hint' := integrable_shadowedRicianMeasure_iff.mp hint
  have hnn : 0 ≤ᵐ[volume] fun x : ℝ ↦ shadowedRicianPDFReal m c Ω x * Real.exp (-s * x) :=
    ae_of_all _ fun x ↦ mul_nonneg (shadowedRicianPDFReal_nonneg m c Ω x) (Real.exp_pos _).le
  have h1 := ofReal_integral_eq_lintegral_ofReal hint' hnn
  simp only [smul_eq_mul] at h1
  have hcompl : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ,
      ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * Real.exp (-s * x)) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
    simp [shadowedRicianPDFReal_of_nonpos hx]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * Real.exp (-s * x)))
      (fun x : ℝ ↦ ENNReal.ofReal (shadowedRicianAlpha m c Ω) *
        ENNReal.ofReal (Real.exp (-(shadowedRicianBeta c + s) * x) *
          (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re))
      (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    have hexp : Real.exp (-shadowedRicianBeta c * x) * Real.exp (-s * x) =
        Real.exp (-(shadowedRicianBeta c + s) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [shadowedRicianPDFReal_of_pos hm hc hΩ hx,
      show shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
          (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re *
          Real.exp (-s * x) =
        shadowedRicianAlpha m c Ω *
          (Real.exp (-shadowedRicianBeta c * x) * Real.exp (-s * x) *
            (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re) by ring,
      hexp, ENNReal.ofReal_mul (shadowedRicianAlpha_pos hm hc hΩ).le]
  have hr : 0 < shadowedRicianBeta c + s := by
    linarith [shadowedRicianDelta_nonneg hm hc hΩ]
  have hδr : shadowedRicianDelta m c Ω < shadowedRicianBeta c + s := by linarith
  have hmeas_ker : AEMeasurable (fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-(shadowedRicianBeta c + s) * x) *
        (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re))
      (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_re_kummerM_one_moments m (shadowedRicianDelta m c Ω))).measurable.ennreal_ofReal
      |>.aemeasurable
  have hsplit :
      (∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * Real.exp (-s * x))) +
        (∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ,
          ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * Real.exp (-s * x))) =
      ∫⁻ x : ℝ, ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * Real.exp (-s * x)) :=
    lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))
  rw [hcompl, add_zero, setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul'' _ hmeas_ker,
    setLIntegral_exp_neg_mul_re_kummerM_one_Ioi hm hr (shadowedRicianDelta_nonneg hm hc hΩ) hδr,
    ← ENNReal.ofReal_mul (shadowedRicianAlpha_pos hm hc hΩ).le] at hsplit
  rw [← hsplit] at h1
  rw [integral_shadowedRicianMeasure_eq]
  simp only [smul_eq_mul]
  have hα := shadowedRicianAlpha_pos hm hc hΩ
  have hrd : 0 < shadowedRicianBeta c + s - shadowedRicianDelta m c Ω := sub_pos.mpr hδr
  have hnonneg : 0 ≤ shadowedRicianAlpha m c Ω *
      ((shadowedRicianBeta c + s) ^ (m - 1) /
        (shadowedRicianBeta c + s - shadowedRicianDelta m c Ω) ^ m) := by positivity
  have heq := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun x ↦ mul_nonneg (shadowedRicianPDFReal_nonneg m c Ω x) (Real.exp_pos _).le)
    hnonneg).mp h1
  rw [heq, mul_div_assoc]

/-- Every natural-power moment `x ↦ x ^ k` is integrable under `shadowedRicianMeasure m c Ω`. -/
theorem integrable_pow_shadowedRicianMeasure {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (shadowedRicianMeasure m c Ω) := by
  let a : ℝ := (shadowedRicianBeta c - shadowedRicianDelta m c Ω) / 2
  have ha : 0 < a := half_pos (shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ)
  have hs : -(shadowedRicianBeta c - shadowedRicianDelta m c Ω) < -a := by
    dsimp only [a]
    linarith [shadowedRicianBeta_sub_shadowedRicianDelta_pos hm hc hΩ]
  have hexp := integrable_exp_neg_mul_shadowedRicianMeasure hm hc hΩ hs
  have ha_pow : 0 < a ^ k := pow_pos ha k
  refine hexp.const_mul ((k.factorial : ℝ) / a ^ k) |>.mono' (by fun_prop) ?_
  filter_upwards [ae_pos_shadowedRicianMeasure m c Ω] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (pow_nonneg hx.le k), neg_neg]
  have hax_le : (a * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (a * x) :=
    Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx.le) k
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at hax_le
  rw [div_mul_eq_mul_div, le_div_iff₀ ha_pow]
  linarith

/-- Every exponentially damped power moment `x ↦ x ^ k * exp (-s * x)` (`0 ≤ s`) is integrable
under `shadowedRicianMeasure m c Ω`. -/
theorem integrable_pow_mul_exp_neg_mul_shadowedRicianMeasure {m c Ω s : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) (hs : 0 ≤ s) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-s * x)) (shadowedRicianMeasure m c Ω) := by
  refine (integrable_pow_shadowedRicianMeasure hm hc hΩ k).mono' (by fun_prop) ?_
  filter_upwards [ae_pos_shadowedRicianMeasure m c Ω] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le k) (Real.exp_pos _).le)]
  have hexp : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact mul_le_of_le_one_right (pow_nonneg hx.le k) hexp

/-- Integrability of the identity under `shadowedRicianMeasure m c Ω`. -/
theorem integrable_id_shadowedRicianMeasure {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    Integrable id (shadowedRicianMeasure m c Ω) := by
  have h1 := integrable_pow_shadowedRicianMeasure hm hc hΩ 1
  exact h1.congr (ae_of_all _ fun x ↦ by simp)

private lemma Ring_choose_eq_ascPochhammer_div_fact (m : ℝ) (n : ℕ) :
    Ring.choose (m + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer m n
  rw [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← h]
  field_simp [hn]

private lemma integral_Ioi_pow_exp_neg (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-r * x) = (n.factorial : ℝ) / r ^ (n + 1) := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ x ^ n * Real.exp (-r * x))
      (fun x : ℝ ↦ x ^ (((n : ℝ) + 1) - 1) * Real.exp (-(r * x))) (Set.Ioi 0) := by
    intro x _
    dsimp only
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity : (0 : ℝ) < (n : ℝ) + 1) hr,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg hr.le,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, inv_mul_eq_div]

private lemma hasSum_binomial_inv_rpow' {m y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) * y ^ n)
      (1 / (1 - y) ^ m) := by
  have hpow := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero m
  have hball : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy0,
      ENNReal.ofReal_lt_one]
    exact hy1
  have hsum : HasSum (fun n : ℕ ↦ y ^ n * Ring.choose (m + (n : ℝ) - 1) n)
      (1 / (1 - y) ^ m) := by
    simpa using hpow.hasSum hball
  refine hsum.congr_fun fun n ↦ ?_
  rw [Ring_choose_eq_ascPochhammer_div_fact, mul_comm]

private lemma hasSum_succ_binomial_inv_rpow {m y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) * y ^ n)
      (1 / (1 - y) ^ m + m * y / (1 - y) ^ (m + 1)) := by
  have h1 := hasSum_binomial_inv_rpow' (m := m) hy0 hy1
  have h2 : HasSum
      (fun k : ℕ ↦ m * y * ((ascPochhammer ℝ k).eval (m + 1) / (k.factorial : ℝ) * y ^ k))
      (m * y * (1 / (1 - y) ^ (m + 1))) :=
    (hasSum_binomial_inv_rpow' (m := m + 1) hy0 hy1).mul_left (m * y)
  have hshift :
      HasSum (fun n : ℕ ↦ (n : ℝ) * (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) * y ^ n)
        (m * y * (1 / (1 - y) ^ (m + 1))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine h2.congr_fun fun k ↦ ?_
    have hsucc : (ascPochhammer ℝ (k + 1)).eval m =
        m * (ascPochhammer ℝ k).eval (m + 1) := by
      have h1' : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
      rw [ascPochhammer_succ_left, eval_mul, eval_X, h1', ascPochhammer_eval_comp]
      simp
    rw [hsucc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk, hk1]
  simpa only [mul_one_div] using (h1.add hshift).congr_fun fun n ↦ by ring

/-- Exact mean `∫ x, x ∂(shadowedRicianMeasure m c Ω) = 2 * c + Ω` for all real `m > 0`,
`c > 0`, `Ω ≥ 0`. -/
theorem integral_id_shadowedRicianMeasure {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    ∫ x : ℝ, x ∂shadowedRicianMeasure m c Ω = 2 * c + Ω := by
  have hint := integrable_id_shadowedRicianMeasure hm hc hΩ
  have hint' : Integrable (fun x : ℝ ↦ shadowedRicianPDFReal m c Ω x * x) volume := by
    simpa [smul_eq_mul] using integrable_shadowedRicianMeasure_iff.mp hint
  have hnn : 0 ≤ᵐ[volume] fun x : ℝ ↦ shadowedRicianPDFReal m c Ω x * x := by
    filter_upwards with x
    by_cases hx : 0 < x
    · exact mul_nonneg (shadowedRicianPDFReal_nonneg m c Ω x) hx.le
    · rw [not_lt] at hx; simp [shadowedRicianPDFReal_of_nonpos hx]
  have h1 := ofReal_integral_eq_lintegral_ofReal hint' hnn
  let α := shadowedRicianAlpha m c Ω
  let β := shadowedRicianBeta c
  let δ := shadowedRicianDelta m c Ω
  let t : ℕ → ℝ → ℝ := fun n x ↦
    α * ((ascPochhammer ℝ n).eval m / ((n.factorial : ℝ) ^ 2) * δ ^ n) *
      (x ^ (n + 1) * Real.exp (-β * x))
  have ht_nn : ∀ n : ℕ, ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ t n x := fun n x (hx : 0 < x) ↦ by
    have hpoch := ascPochhammer_pos n m hm
    have hα := shadowedRicianAlpha_pos hm hc hΩ
    have hδ := shadowedRicianDelta_nonneg hm hc hΩ
    dsimp only [t]; positivity
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * x))
      (fun x : ℝ ↦ ∑' n : ℕ, ENNReal.ofReal (t n x))
      (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    have hsum_real : HasSum (fun n : ℕ ↦ t n x) (shadowedRicianPDFReal m c Ω x * x) := by
      rw [shadowedRicianPDFReal_of_pos hm hc hΩ hx, mul_right_comm]
      refine ((hasSum_re_kummerM_one m (shadowedRicianDelta m c Ω * x)).mul_left
        (shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) * x)).congr_fun
        fun n ↦ ?_
      dsimp only [t, α, β, δ]
      rw [mul_pow, pow_succ]
      ring
    rw [← hsum_real.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ht_nn n x hx)
      hsum_real.summable]
  have hcompl : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ,
      ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * x) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
    simp [shadowedRicianPDFReal_of_nonpos hx]
  have hterm : ∀ n : ℕ,
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (t n x) =
        ENNReal.ofReal ((α / β ^ 2) *
          (((n : ℝ) + 1) * (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) * (δ / β) ^ n)) := by
    intro n
    have hβ := shadowedRicianBeta_pos hc
    have hint_t : IntegrableOn (t n) (Set.Ioi 0) :=
      ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
        (by positivity : (0 : ℝ) < (n + 1 : ℕ) + 1) hβ le_rfl).congr_fun
        (fun x _ ↦ by rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul])
        measurableSet_Ioi).const_mul _
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] t n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact ht_nn n x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_ae]
    congr 1
    rw [integral_const_mul, integral_Ioi_pow_exp_neg (n + 1) hβ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hβ0 : β ≠ 0 := hβ.ne'
    rw [div_pow, show n + 1 + 1 = n + 2 by ring, pow_add]
    field_simp [hn, hβ0]
    ring
  have hsplit :
      (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * x)) +
        (∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * x)) =
      ∫⁻ x : ℝ, ENNReal.ofReal (shadowedRicianPDFReal m c Ω x * x) :=
    lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))
  have hβ := shadowedRicianBeta_pos hc
  have hy0 : 0 ≤ δ / β := div_nonneg (shadowedRicianDelta_nonneg hm hc hΩ) hβ.le
  have hy1 : δ / β < 1 := (div_lt_one hβ).mpr (shadowedRicianDelta_lt_shadowedRicianBeta hm hc hΩ)
  have hsum := (hasSum_succ_binomial_inv_rpow (m := m) hy0 hy1).mul_left (α / β ^ 2)
  have hval : (α / β ^ 2) * (1 / (1 - δ / β) ^ m + m * (δ / β) / (1 - δ / β) ^ (m + 1)) =
      2 * c + Ω := by
    have hαβ : α / β = (1 - δ / β) ^ m := shadowedRicianAlpha_div_shadowedRicianBeta hm hc hΩ
    have h1y_pos : 0 < 1 - δ / β := sub_pos.mpr hy1
    have h1y : 1 - δ / β = (2 * c * m) / (2 * c * m + Ω) := by
      dsimp only [δ, β]
      rw [shadowedRicianDelta_div_shadowedRicianBeta hc]
      have hden : 2 * c * m + Ω ≠ 0 := (by positivity : 0 < 2 * c * m + Ω).ne'
      field_simp [hden]
      ring
    have hy_eq : δ / β = Ω / (2 * c * m + Ω) := shadowedRicianDelta_div_shadowedRicianBeta hc
    rw [show α / β ^ 2 = (α / β) / β by ring, hαβ,
      Real.rpow_add h1y_pos, Real.rpow_one, mul_add]
    have hpow_ne : (1 - δ / β) ^ m ≠ 0 := (Real.rpow_pos_of_pos h1y_pos m).ne'
    have h1y_ne : 1 - δ / β ≠ 0 := h1y_pos.ne'
    rw [show (1 - δ / β) ^ m / β * (1 / (1 - δ / β) ^ m) = 1 / β by field_simp [hpow_ne],
      show (1 - δ / β) ^ m / β * (m * (δ / β) / ((1 - δ / β) ^ m * (1 - δ / β))) =
        (m * (δ / β) / (1 - δ / β)) / β by field_simp [hpow_ne, h1y_ne],
      h1y, hy_eq]
    dsimp only [β]
    rw [shadowedRicianBeta_def]
    have hc0 : c ≠ 0 := hc.ne'
    have hm0 : m ≠ 0 := hm.ne'
    have hden : 2 * c * m + Ω ≠ 0 := (by positivity : 0 < 2 * c * m + Ω).ne'
    field_simp [hc0, hm0, hden]
  rw [hval] at hsum
  have hsum_nn : ∀ n : ℕ, 0 ≤ (α / β ^ 2) *
      (((n : ℝ) + 1) * (ascPochhammer ℝ n).eval m / (n.factorial : ℝ) * (δ / β) ^ n) :=
    fun n ↦ by
      have hα := shadowedRicianAlpha_pos hm hc hΩ
      have hpoch := ascPochhammer_pos n m hm
      positivity
  have hlhs_meas : ∀ n : ℕ, Measurable fun x : ℝ ↦ ENNReal.ofReal (t n x) := fun n ↦ by
    dsimp only [t]; fun_prop
  rw [hcompl, add_zero, setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_tsum (fun n ↦ (hlhs_meas n).aemeasurable)] at hsplit
  simp_rw [hterm] at hsplit
  rw [← ENNReal.ofReal_tsum_of_nonneg hsum_nn hsum.summable, hsum.tsum_eq] at hsplit
  rw [← hsplit] at h1
  rw [integral_shadowedRicianMeasure_eq]
  simp only [smul_eq_mul]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hnn) (by positivity : 0 ≤ 2 * c + Ω)).mp h1

/-- Non-vacuity witness: `shadowedRicianMeasure 2 1 1` and the fractional-shape law
`shadowedRicianMeasure 10.1 0.126 0.835` are probability measures with positive mean and positive
density at `x = 1`. -/
theorem exists_isProbabilityMeasure_shadowedRicianMeasure :
    (∃ m c Ω : ℝ, ¬ (∃ k : ℕ, (k : ℝ) = m) ∧
      IsProbabilityMeasure (shadowedRicianMeasure m c Ω) ∧
      0 < shadowedRicianPDFReal m c Ω 1 ∧
      ∫ x : ℝ, x ∂shadowedRicianMeasure m c Ω = 2 * c + Ω) ∧
    (IsProbabilityMeasure (shadowedRicianMeasure 2 1 1) ∧
      ∫ x : ℝ, x ∂shadowedRicianMeasure 2 1 1 = 3) := by
  refine ⟨⟨10.1, 0.126, 0.835, ?_,
    isProbabilityMeasure_shadowedRicianMeasure (by norm_num) (by norm_num) (by norm_num),
    shadowedRicianPDFReal_pos (by norm_num) (by norm_num) (by norm_num) one_pos,
    integral_id_shadowedRicianMeasure (by norm_num) (by norm_num) (by norm_num)⟩,
    isProbabilityMeasure_shadowedRicianMeasure (by norm_num) one_pos zero_le_one, ?_⟩
  · rintro ⟨k, hk⟩
    have h1 : (10 : ℝ) < (k : ℝ) := by linarith
    have h2 : (k : ℝ) < (11 : ℝ) := by linarith
    have hk1 : 10 < k := by exact_mod_cast h1
    have hk2 : k < 11 := by exact_mod_cast h2
    omega
  · have h := integral_id_shadowedRicianMeasure (m := 2) (c := 1) (Ω := 1)
      (by norm_num) one_pos zero_le_one
    norm_num at h
    exact h

end ProbabilityTheory

end
