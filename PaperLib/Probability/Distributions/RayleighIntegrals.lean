/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.Distributions.Rayleigh
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Tail Integrals, Gaussian Expectations, and Logarithmic Moments for the Rayleigh Law

This module extends `PaperLib.Probability.Distributions.Rayleigh` with the unit-shape
Nakagami identification, half-line and finite-interval integrals of `rayleighPDFReal σ`, closed-form
first- and second-order expectations of the standard normal CDF and tail functions under
`ProbabilityTheory.rayleighMeasure σ`, the bivariate normal orthant integral, and logarithmic–
exponential Rayleigh integrals evaluated in terms of `Real.upperIncompleteGamma 0`.

## Main declarations

* `ProbabilityTheory.rayleighMeasure_eq_nakagamiMeasure`: exact measure-theoretic identification
  `rayleighMeasure σ = TauCeti.Probability.nakagamiMeasure 1 (2 * σ ^ 2)` for `0 < σ`.
* `ProbabilityTheory.integral_rayleighPDFReal_Ioc_zero`,
  `ProbabilityTheory.integral_rayleighPDFReal_Ioi`: closed-form interval and upper-tail integrals
  of `rayleighPDFReal σ`.
* `ProbabilityTheory.integral_Ioc_cdf_gaussianReal_mul_rayleighPDFReal`,
  `ProbabilityTheory.integral_Ioc_one_sub_cdf_gaussianReal_mul_rayleighPDFReal`,
  `ProbabilityTheory.integral_cdf_gaussianReal_mul_rayleighMeasure`,
  `ProbabilityTheory.integral_one_sub_cdf_gaussianReal_mul_rayleighMeasure`,
  `ProbabilityTheory.integral_Ioi_one_sub_cdf_gaussianReal_mul_gaussianPDFReal`,
  `ProbabilityTheory.integral_sq_one_sub_cdf_gaussianReal_mul_rayleighMeasure`: truncated and
  full-line Gaussian tail expectations against `rayleighMeasure σ` and bivariate normal orthant
  integral.
* `ProbabilityTheory.integrableOn_mul_log_one_add_mul_sq_mul_exp_neg_Ioi`,
  `ProbabilityTheory.integral_Ioi_mul_log_one_add_mul_sq_mul_exp_neg`,
  `ProbabilityTheory.integrable_log_one_add_mul_sq_rayleighMeasure`,
  `ProbabilityTheory.integral_log_one_add_mul_sq_rayleighMeasure`: integrability and closed-form
  logarithmic–exponential Rayleigh integrals via `Real.upperIncompleteGamma 0`.
* `ProbabilityTheory.integral_cdf_gaussianReal_mul_rayleighMeasure_one_witness`,
  `ProbabilityTheory.integral_log_one_add_mul_sq_rayleighMeasure_zero_sharpness`: positive
  evaluation witnesses (`σ = 1` and `σ = 1 / √2`) and boundary sharpness (`σ = 0`, `σ = -1`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Nakagami identification and density tail integrals -/

/-- For positive scale `0 < σ`, `rayleighMeasure σ` coincides with the unit-shape Nakagami law
`TauCeti.Probability.nakagamiMeasure 1 (2 * σ ^ 2)`. -/
theorem rayleighMeasure_eq_nakagamiMeasure {σ : ℝ} (hσ : 0 < σ) :
    rayleighMeasure σ = TauCeti.Probability.nakagamiMeasure 1 (2 * σ ^ 2) := by
  rw [rayleighMeasure_eq_chiMeasure hσ,
    TauCeti.Probability.nakagamiMeasure_eq_chiMeasure (m := 1) (Ω := 2 * σ ^ 2)]
  congr 1
  · norm_num
  · rw [mul_one, show 2 * σ ^ 2 / 2 = σ ^ 2 by ring, Real.sqrt_sq hσ.le]

private lemma hasDerivAt_one_sub_exp_neg_sq_div {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 - Real.exp (-z ^ 2 / (2 * σ ^ 2)))
      ((t / σ ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
  have hpow : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (2 * σ ^ 2)) (-(t / σ ^ 2)) t := by
    convert (hasDerivAt_pow 2 t).neg.div_const (2 * σ ^ 2) using 1
    simp only [Nat.cast_ofNat]
    field_simp [hσ.ne']
    ring
  convert hpow.exp.const_sub 1 using 1
  ring

/-- Finite-interval integral of `rayleighPDFReal σ` on `[0, x]` for `0 < σ` and `0 ≤ x`. -/
theorem integral_rayleighPDFReal_Ioc_zero {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, rayleighPDFReal σ t = 1 - Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  have hcongr : ∫ t in (0 : ℝ)..x, rayleighPDFReal σ t =
      ∫ t in (0 : ℝ)..x, (t / σ ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact rayleighPDFReal_of_pos hσ ht.1
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_one_sub_exp_neg_sq_div hσ t)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (t / σ ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2))).intervalIntegrable 0 x)]
  simp

/-- Upper-tail integral of `rayleighPDFReal σ` on `(x, ∞)` for `0 < σ` and `0 ≤ x`. -/
theorem integral_rayleighPDFReal_Ioi {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    ∫ t in Ioi x, rayleighPDFReal σ t = Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  have hmeas : (rayleighMeasure σ).real (Ioi x) = ∫ t in Ioi x, rayleighPDFReal σ t := by
    rw [← integral_indicator_one measurableSet_Ioi, integral_rayleighMeasure_eq,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioi x <;> simp [ht]
  rw [← hmeas, measureReal_Ioi_rayleighMeasure hσ hx]

/-! ### 2. Gaussian tail expectations and bivariate orthant integral -/

private lemma exp_neg_sq_div_mul_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) (k x : ℝ) :
    Real.exp (-x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal 0 1 (k * x) =
      gaussianPDFReal 0 1 (Real.sqrt (k ^ 2 + 1 / σ ^ 2) * x) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hc : 0 ≤ k ^ 2 + 1 / σ ^ 2 := by positivity
  have hsq : (Real.sqrt (k ^ 2 + 1 / σ ^ 2) * x) ^ 2 = (k ^ 2 + 1 / σ ^ 2) * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc]
  rw [hsq, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hσ.ne']
  ring

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) := by
  rw [funext TauCeti.Probability.cdf_gaussianReal_zero_one]
  fun_prop

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]
  fun_prop

private lemma hasDerivAt_aux_cdf_rayleigh {σ : ℝ} (hσ : 0 < σ) (k x : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        1 / 2 - Real.exp (-u ^ 2 / (2 * σ ^ 2)) * cdf (gaussianReal 0 1) (k * u) +
          (k / Real.sqrt (k ^ 2 + 1 / σ ^ 2)) *
            (cdf (gaussianReal 0 1) (Real.sqrt (k ^ 2 + 1 / σ ^ 2) * u) - 1 / 2))
      (cdf (gaussianReal 0 1) (k * x) * ((x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)))) x := by
  set c : ℝ := Real.sqrt (k ^ 2 + 1 / σ ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * σ ^ 2)))
      (-(x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) x := by
    have hpow : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * σ ^ 2)) (-(x / σ ^ 2)) x := by
      convert (hasDerivAt_pow 2 x).neg.div_const (2 * σ ^ 2) using 1
      simp only [Nat.cast_ofNat]
      field_simp [hσ.ne']
      ring
    convert hpow.exp using 1
    ring
  have hcdf1 : HasDerivAt (fun u : ℝ ↦ cdf (gaussianReal 0 1) (k * u))
      (gaussianPDFReal 0 1 (k * x) * k) x := by
    have hd := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (k * x)).comp x
      ((hasDerivAt_id x).const_mul k)
    simpa [Function.comp_def] using hd
  have hcdf2 : HasDerivAt (fun u : ℝ ↦ cdf (gaussianReal 0 1) (c * u) - 1 / 2)
      (gaussianPDFReal 0 1 (c * x) * c) x := by
    have hd := ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).sub_const (1 / 2)
    simpa [Function.comp_def] using hd
  have hprod := hexp.mul hcdf1
  have htot := (hprod.const_sub (1 / 2)).add (hcdf2.const_mul (k / c))
  refine htot.congr_deriv ?_
  have hbridge : Real.exp (-x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal 0 1 (k * x) =
      gaussianPDFReal 0 1 (c * x) :=
    exp_neg_sq_div_mul_gaussianPDFReal hσ k x
  have hkc : (k / c) * (gaussianPDFReal 0 1 (c * x) * c) =
      k * (Real.exp (-x ^ 2 / (2 * σ ^ 2)) * gaussianPDFReal 0 1 (k * x)) := by
    rw [hbridge]
    field_simp [hc.ne']
  linear_combination hkc

/-- Truncated expectation of `Φ(k * x)` against `rayleighPDFReal σ` on `[0, M]` for `0 < σ` and
`0 ≤ M`. -/
theorem integral_Ioc_cdf_gaussianReal_mul_rayleighPDFReal {σ : ℝ} (hσ : 0 < σ) (k : ℝ) {M : ℝ}
    (hM : 0 ≤ M) :
    ∫ x in (0 : ℝ)..M, cdf (gaussianReal 0 1) (k * x) * rayleighPDFReal σ x =
      1 / 2 - Real.exp (-M ^ 2 / (2 * σ ^ 2)) * cdf (gaussianReal 0 1) (k * M) +
        (k / Real.sqrt (k ^ 2 + 1 / σ ^ 2)) *
          (cdf (gaussianReal 0 1) (Real.sqrt (k ^ 2 + 1 / σ ^ 2) * M) - 1 / 2) := by
  have hcongr : ∫ x in (0 : ℝ)..M, cdf (gaussianReal 0 1) (k * x) * rayleighPDFReal σ x =
      ∫ x in (0 : ℝ)..M,
        cdf (gaussianReal 0 1) (k * x) * ((x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
    rw [intervalIntegral.integral_of_le hM, intervalIntegral.integral_of_le hM]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [rayleighPDFReal_of_pos hσ hx.1]
  have hint : IntervalIntegrable
      (fun x : ℝ ↦
        cdf (gaussianReal 0 1) (k * x) * ((x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))))
      volume 0 M := by
    refine Continuous.intervalIntegrable ?_ 0 M
    exact (continuous_cdf_gaussianReal_zero_one.comp
      (continuous_const.mul continuous_id)).mul (by fun_prop)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_aux_cdf_rayleigh hσ k x) hint]
  simp

/-- Truncated expectation of `Q(k * x) = 1 - Φ(k * x)` against `rayleighPDFReal σ` on `[0, M]`
for `0 < σ` and `0 ≤ M`. -/
theorem integral_Ioc_one_sub_cdf_gaussianReal_mul_rayleighPDFReal {σ : ℝ} (hσ : 0 < σ) (k : ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∫ x in (0 : ℝ)..M, (1 - cdf (gaussianReal 0 1) (k * x)) * rayleighPDFReal σ x =
      (1 - 2 * (1 - cdf (gaussianReal 0 1) (k * M)) * Real.exp (-M ^ 2 / (2 * σ ^ 2))) / 2 -
        (k / Real.sqrt (k ^ 2 + 1 / σ ^ 2)) *
          (cdf (gaussianReal 0 1) (Real.sqrt (k ^ 2 + 1 / σ ^ 2) * M) - 1 / 2) := by
  have h1 : IntervalIntegrable (rayleighPDFReal σ) volume 0 M :=
    (integrable_rayleighPDFReal σ).intervalIntegrable
  have h2 : IntervalIntegrable
      (fun x : ℝ ↦ cdf (gaussianReal 0 1) (k * x) * rayleighPDFReal σ x) volume 0 M :=
    h1.continuousOn_mul (continuous_cdf_gaussianReal_zero_one.comp
      (continuous_const.mul continuous_id)).continuousOn
  have hsub : (fun x : ℝ ↦ (1 - cdf (gaussianReal 0 1) (k * x)) * rayleighPDFReal σ x) =
      fun x : ℝ ↦ rayleighPDFReal σ x - cdf (gaussianReal 0 1) (k * x) * rayleighPDFReal σ x := by
    funext x; ring
  rw [hsub, intervalIntegral.integral_sub h1 h2, integral_rayleighPDFReal_Ioc_zero hσ hM,
    integral_Ioc_cdf_gaussianReal_mul_rayleighPDFReal hσ k hM]
  ring

private lemma tendsto_cdf_gaussianReal_atTop :
    Tendsto (cdf (gaussianReal 0 1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add TauCeti.Real.tendsto_erf_atTop
  have hdiv : Tendsto (fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / √2)) / 2)
      atTop (𝓝 ((1 + 1) / 2)) :=
    (h.comp (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two))).div_const 2
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at hdiv
  exact hdiv.congr fun x ↦ (TauCeti.Probability.cdf_gaussianReal_zero_one x).symm

/-- First-order Gaussian CDF expectation against `rayleighMeasure σ`: for `0 < σ` and `a : ℝ`,
`∫ x, Φ(a * x) ∂rayleighMeasure σ = (1 + a * σ / √(a ^ 2 * σ ^ 2 + 1)) / 2`. -/
theorem integral_cdf_gaussianReal_mul_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x : ℝ, cdf (gaussianReal 0 1) (a * x) ∂rayleighMeasure σ =
      (1 + a * σ / Real.sqrt (a ^ 2 * σ ^ 2 + 1)) / 2 := by
  rw [integral_rayleighMeasure_eq]
  simp_rw [smul_eq_mul, mul_comm (rayleighPDFReal σ _)]
  have hint : Integrable (fun x : ℝ ↦ cdf (gaussianReal 0 1) (a * x) * rayleighPDFReal σ x) := by
    refine (integrable_rayleighPDFReal σ).mono'
      ((continuous_cdf_gaussianReal_zero_one.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (measurable_rayleighPDFReal σ).aestronglyMeasurable) ?_
    filter_upwards with x
    have h0 : 0 ≤ cdf (gaussianReal 0 1) (a * x) := cdf_nonneg _ _
    have h1 : cdf (gaussianReal 0 1) (a * x) ≤ 1 := cdf_le_one _ _
    rw [Real.norm_of_nonneg (mul_nonneg h0 (rayleighPDFReal_nonneg σ x))]
    exact mul_le_of_le_one_left (rayleighPDFReal_nonneg σ x) h1
  have hIoi : ∫ x : ℝ, cdf (gaussianReal 0 1) (a * x) * rayleighPDFReal σ x =
      ∫ x in Ioi (0 : ℝ), cdf (gaussianReal 0 1) (a * x) * rayleighPDFReal σ x := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    funext x
    by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, rayleighPDFReal_of_nonpos (not_lt.mp hx)]
  rw [hIoi]
  set c : ℝ := Real.sqrt (a ^ 2 + 1 / σ ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hexp0 : Tendsto
      (fun M : ℝ ↦ Real.exp (-M ^ 2 / (2 * σ ^ 2)) * cdf (gaussianReal 0 1) (a * M))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun M : ℝ ↦ Real.exp (-M ^ 2 / (2 * σ ^ 2))) ?_ ?_
    · filter_upwards with M
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (cdf_nonneg _ _))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (cdf_le_one _ _)
    · have h1 : Tendsto (fun M : ℝ ↦ (2 * σ ^ 2)⁻¹ * M ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop (inv_pos.mpr (by positivity))
      exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun M ↦ by
        simp only [Function.comp_apply]; ring_nf
  have hcdf_lim : Tendsto (fun M : ℝ ↦ cdf (gaussianReal 0 1) (c * M) - 1 / 2)
      atTop (𝓝 (1 - 1 / 2)) :=
    (tendsto_cdf_gaussianReal_atTop.comp (tendsto_id.const_mul_atTop hc)).sub_const _
  have hlim : Tendsto
      (fun M : ℝ ↦ 1 / 2 - Real.exp (-M ^ 2 / (2 * σ ^ 2)) * cdf (gaussianReal 0 1) (a * M) +
        (a / c) * (cdf (gaussianReal 0 1) (c * M) - 1 / 2))
      atTop (𝓝 (1 / 2 - 0 + (a / c) * (1 - 1 / 2))) :=
    (tendsto_const_nhds.sub hexp0).add (hcdf_lim.const_mul (a / c))
  have hlim' : Tendsto
      (fun M : ℝ ↦ ∫ x in (0 : ℝ)..M, cdf (gaussianReal 0 1) (a * x) * rayleighPDFReal σ x)
      atTop (𝓝 (1 / 2 - 0 + (a / c) * (1 - 1 / 2))) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    exact (integral_Ioc_cdf_gaussianReal_mul_rayleighPDFReal hσ a hM).symm
  have heq := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id) hlim'
  rw [heq]
  have halg : a / c = a * σ / Real.sqrt (a ^ 2 * σ ^ 2 + 1) := by
    have h1 : a ^ 2 + 1 / σ ^ 2 = (a ^ 2 * σ ^ 2 + 1) / σ ^ 2 := by field_simp [hσ.ne']
    have hc_eq : c = Real.sqrt (a ^ 2 * σ ^ 2 + 1) / σ := by
      rw [show c = Real.sqrt (a ^ 2 + 1 / σ ^ 2) from rfl, h1, Real.sqrt_div (by positivity),
        Real.sqrt_sq hσ.le]
    rw [hc_eq]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < a ^ 2 * σ ^ 2 + 1)).ne']
  rw [halg]
  ring

/-- First-order Gaussian tail expectation `E[Q(a * X)]` against `rayleighMeasure σ`: for `0 < σ`
and `a : ℝ`,
`∫ x, (1 - Φ(a * x)) ∂rayleighMeasure σ = (1 - a * σ / √(a ^ 2 * σ ^ 2 + 1)) / 2`. -/
theorem integral_one_sub_cdf_gaussianReal_mul_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ x : ℝ, (1 - cdf (gaussianReal 0 1) (a * x)) ∂rayleighMeasure σ =
      (1 - a * σ / Real.sqrt (a ^ 2 * σ ^ 2 + 1)) / 2 := by
  let _ : IsProbabilityMeasure (rayleighMeasure σ) :=
    isProbabilityMeasure_rayleighMeasure hσ
  have hint : Integrable (fun x : ℝ ↦ cdf (gaussianReal 0 1) (a * x)) (rayleighMeasure σ) := by
    rw [integrable_rayleighMeasure_iff]
    refine (integrable_rayleighPDFReal σ).mono'
      ((measurable_rayleighPDFReal σ).aestronglyMeasurable.smul
        (continuous_cdf_gaussianReal_zero_one.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (rayleighPDFReal_nonneg σ x) (cdf_nonneg _ _))]
    exact mul_le_of_le_one_right (rayleighPDFReal_nonneg σ x) (cdf_le_one _ _)
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ,
    one_smul, integral_cdf_gaussianReal_mul_rayleighMeasure hσ a]
  ring

private lemma gaussianPDFReal_zero_one_mul_gaussianPDFReal_zero_one (t x : ℝ) :
    gaussianPDFReal 0 1 (t * x) * gaussianPDFReal 0 1 x =
      (2 * π)⁻¹ * Real.exp (-((1 + t ^ 2) / 2) * x ^ 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsq : (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [mul_mul_mul_comm, hsq, ← Real.exp_add]
  congr 2
  ring

private lemma integral_Ioi_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-c * x ^ 2) = (2 * c)⁻¹ := by
  have hint : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-c * x ^ 2)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (by norm_num)
      (p := 2) two_pos hc
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(2 * c)⁻¹ * Real.exp (-c * u ^ 2))
        (x * Real.exp (-c * x ^ 2)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -c * u ^ 2) (-c * (2 * x)) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-c) using 1
      simp
    convert h1.exp.const_mul (-(2 * c)⁻¹) using 1
    field_simp [hc.ne']
  have hlim : Tendsto (fun u : ℝ ↦ -(2 * c)⁻¹ * Real.exp (-c * u ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ c * u ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun u ↦ by
        simp only [Function.comp_apply]; ring_nf
    simpa using h2.const_mul (-(2 * c)⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp

/-- Bivariate normal orthant integral: for every `t : ℝ`,
`∫ x in Ioi 0, (1 - Φ(t * x)) * φ(x) = 1 / 4 - arctan t / (2 * π)`. -/
theorem integral_Ioi_one_sub_cdf_gaussianReal_mul_gaussianPDFReal (t : ℝ) :
    ∫ x in Ioi (0 : ℝ),
        (1 - cdf (gaussianReal 0 1) (t * x)) * gaussianPDFReal 0 1 x =
      1 / 4 - Real.arctan t / (2 * π) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun s x ↦
    (1 - cdf (gaussianReal 0 1) (s * x)) * gaussianPDFReal 0 1 x
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    -(x * gaussianPDFReal 0 1 (s * x) * gaussianPDFReal 0 1 x)
  let bound : ℝ → ℝ := fun x ↦ x * gaussianPDFReal 0 1 x
  have hbound_int : Integrable bound μ := by
    have h0 : Integrable (fun x : ℝ ↦ |x| * gaussianPDFReal 0 1 x) := by
      simpa [mul_comm] using
        (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          (μ := 0) (v := 1) one_ne_zero (g := fun x : ℝ ↦ |x|)).mp
          (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    refine h0.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp [bound, abs_of_pos hx]
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) μ := fun s ↦
    ((continuous_const.sub (continuous_cdf_gaussianReal_zero_one.comp
      (continuous_const.mul continuous_id))).mul
      continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
  have hF_int : ∀ s : ℝ, Integrable (F s) μ := by
    intro s
    refine (integrable_gaussianPDFReal 0 1).integrableOn.mono' (hF_meas s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have h0 : 0 ≤ 1 - cdf (gaussianReal 0 1) (s * x) := sub_nonneg.mpr (cdf_le_one _ _)
    have h1 : 1 - cdf (gaussianReal 0 1) (s * x) ≤ 1 := by
      linarith [cdf_nonneg (gaussianReal 0 1) (s * x)]
    have hp : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
    rw [Real.norm_of_nonneg (mul_nonneg h0 hp)]
    exact mul_le_of_le_one_left hp h1
  have hderiv_pt : ∀ x : ℝ, ∀ u : ℝ, HasDerivAt (fun v ↦ F v x) (F' u x) u := by
    intro x u
    have hd1 : HasDerivAt (fun v : ℝ ↦ 1 - cdf (gaussianReal 0 1) (v * x))
        (-(gaussianPDFReal 0 1 (u * x) * x)) u := by
      simpa [Function.comp_def] using
        ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (u * x)).comp u
          ((hasDerivAt_id u).mul_const x)).const_sub 1
    convert hd1.mul_const (gaussianPDFReal 0 1 x) using 1
    simp only [F']
    ring
  have hF'_bound : ∀ᵐ x ∂μ, ∀ u : ℝ, ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) u
    have hp1 : 0 ≤ gaussianPDFReal 0 1 (u * x) := gaussianPDFReal_nonneg 0 1 _
    have hp2 : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
    have hp1_le : gaussianPDFReal 0 1 (u * x) ≤ 1 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hsq : 1 ≤ Real.sqrt (2 * π) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [two_le_pi])
      have hinv : (Real.sqrt (2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
      have hexp : Real.exp (-((u * x) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) zero_le_two))
      nlinarith [Real.exp_pos (-((u * x) ^ 2 / 2))]
    dsimp only [F', bound]
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx.le hp1) hp2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp2 hp1_le) hx.le
  have hderiv_I : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ ∫ x, F u x ∂μ) (-(2 * π * (1 + s ^ 2))⁻¹) s := by
    intro s
    have hF'_meas : AEStronglyMeasurable (F' s) μ :=
      ((continuous_id.mul (continuous_gaussianPDFReal_zero_one.comp
        (continuous_const.mul continuous_id))).mul
        continuous_gaussianPDFReal_zero_one).neg.aestronglyMeasurable
    have hLip : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs (bound x)) (fun u ↦ F u x) Set.univ := by
      filter_upwards [hF'_bound, ae_restrict_mem measurableSet_Ioi] with x hx_bd (hx : 0 < x)
      have hb_nn : 0 ≤ bound x := mul_nonneg hx.le (gaussianPDFReal_nonneg 0 1 x)
      rw [lipschitzOnWith_univ]
      refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hderiv_pt x u).differentiableAt) fun u ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, abs_of_nonneg hb_nn,
        (hderiv_pt x u).deriv]
      exact hx_bd u
    have hd := (hasDerivAt_integral_of_dominated_loc_of_lip univ_mem
      (Eventually.of_forall hF_meas) (hF_int s) hF'_meas hLip hbound_int
      (Eventually.of_forall fun x ↦ hderiv_pt x s)).2
    have heval : ∫ x, F' s x ∂μ = -(2 * π * (1 + s ^ 2))⁻¹ := by
      have hcongr : ∫ x, F' s x ∂μ =
          -(2 * π)⁻¹ * ∫ x in Ioi (0 : ℝ), x * Real.exp (-((1 + s ^ 2) / 2) * x ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [F']
        rw [mul_assoc x, gaussianPDFReal_zero_one_mul_gaussianPDFReal_zero_one]
        ring
      rw [hcongr, integral_Ioi_mul_exp_neg_mul_sq (by positivity)]
      field_simp
    rwa [heval] at hd
  let I : ℝ → ℝ := fun s ↦ ∫ x, F s x ∂μ
  let J : ℝ → ℝ := fun s ↦ 1 / 4 - Real.arctan s / (2 * π)
  have hJ_deriv : ∀ s : ℝ, HasDerivAt J (-(2 * π * (1 + s ^ 2))⁻¹) s := fun s ↦ by
    convert ((hasDerivAt_arctan s).div_const (2 * π)).const_sub (1 / 4) using 1
    field_simp
  have hsub_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ I u - J u) 0 s := fun s ↦ by
    convert (hderiv_I s).sub (hJ_deriv s) using 1
    simp
  have hconst : I t - J t = I 0 - J 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hsub_deriv s).differentiableAt)
      (fun s ↦ (hsub_deriv s).deriv) t 0
  have hI0 : I 0 = 1 / 4 := by
    have h0 : ∀ x : ℝ, F 0 x = (1 / 2) * gaussianPDFReal 0 1 x := fun x ↦ by
      dsimp only [F]
      rw [zero_mul, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      ring
    simp only [I, h0, integral_const_mul]
    have hhalf := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero 0
    simp only [sub_zero, zero_div] at hhalf
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hhalf
    rw [hhalf]
    norm_num
  have hJ0 : J 0 = 1 / 4 := by simp [J]
  change I t = J t
  linarith

private lemma hasDerivAt_aux_sq_one_sub_cdf_rayleigh {σ : ℝ} (hσ : 0 < σ) (a x : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        -Real.exp (-u ^ 2 / (2 * σ ^ 2)) * (1 - cdf (gaussianReal 0 1) (a * u)) ^ 2)
      ((1 - cdf (gaussianReal 0 1) (a * x)) ^ 2 * ((x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) +
        (2 * a) * ((1 - cdf (gaussianReal 0 1) (a * x)) *
          gaussianPDFReal 0 1 (Real.sqrt (a ^ 2 + 1 / σ ^ 2) * x))) x := by
  have hexp : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u ^ 2 / (2 * σ ^ 2)))
      ((x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) x := by
    have hpow : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * σ ^ 2)) (-(x / σ ^ 2)) x := by
      convert (hasDerivAt_pow 2 x).neg.div_const (2 * σ ^ 2) using 1
      simp only [Nat.cast_ofNat]
      field_simp [hσ.ne']
      ring
    convert hpow.exp.neg using 1
    ring
  have hQ : HasDerivAt (fun u : ℝ ↦ (1 - cdf (gaussianReal 0 1) (a * u)) ^ 2)
      (2 * (1 - cdf (gaussianReal 0 1) (a * x)) *
        (-(gaussianPDFReal 0 1 (a * x) * a))) x := by
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - cdf (gaussianReal 0 1) (a * u))
        (-(gaussianPDFReal 0 1 (a * x) * a)) x := by
      simpa [Function.comp_def] using
        ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (a * x)).comp x
          ((hasDerivAt_id x).const_mul a)).const_sub 1
    convert hd1.pow 2 using 1
    simp
  refine (hexp.mul hQ).congr_deriv ?_
  have hbridge := exp_neg_sq_div_mul_gaussianPDFReal hσ a x
  have hmul : -Real.exp (-x ^ 2 / (2 * σ ^ 2)) *
      (2 * (1 - cdf (gaussianReal 0 1) (a * x)) *
        (-(gaussianPDFReal 0 1 (a * x) * a))) =
      (2 * a) * ((1 - cdf (gaussianReal 0 1) (a * x)) *
        gaussianPDFReal 0 1 (Real.sqrt (a ^ 2 + 1 / σ ^ 2) * x)) := by
    rw [← hbridge]
    ring
  linarith

/-- Second-order Gaussian tail expectation `E[Q(a * X)^2]` against `rayleighMeasure σ`: for `0 < σ`
and `0 ≤ a`, setting `μ = √(a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1))`,
`∫ x, (1 - Φ(a * x)) ^ 2 ∂rayleighMeasure σ = 1 / 4 - μ / 2 + μ / π * arctan μ`. -/
theorem integral_sq_one_sub_cdf_gaussianReal_mul_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫ x : ℝ, (1 - cdf (gaussianReal 0 1) (a * x)) ^ 2 ∂rayleighMeasure σ =
      1 / 4 - Real.sqrt (a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1)) / 2 +
        Real.sqrt (a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1)) / π *
          Real.arctan (Real.sqrt (a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1))) := by
  rw [integral_rayleighMeasure_eq]
  simp_rw [smul_eq_mul, mul_comm (rayleighPDFReal σ _)]
  have hint : Integrable
      (fun x : ℝ ↦ (1 - cdf (gaussianReal 0 1) (a * x)) ^ 2 * rayleighPDFReal σ x) := by
    refine (integrable_rayleighPDFReal σ).mono'
      (((continuous_const.sub (continuous_cdf_gaussianReal_zero_one.comp
        (continuous_const.mul continuous_id))).pow 2).aestronglyMeasurable.mul
        (measurable_rayleighPDFReal σ).aestronglyMeasurable) ?_
    filter_upwards with x
    have h0 : 0 ≤ 1 - cdf (gaussianReal 0 1) (a * x) := sub_nonneg.mpr (cdf_le_one _ _)
    have h1 : 1 - cdf (gaussianReal 0 1) (a * x) ≤ 1 := by
      linarith [cdf_nonneg (gaussianReal 0 1) (a * x)]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (rayleighPDFReal_nonneg σ x))]
    exact mul_le_of_le_one_left (rayleighPDFReal_nonneg σ x) (by nlinarith)
  have hIoi : ∫ x : ℝ, (1 - cdf (gaussianReal 0 1) (a * x)) ^ 2 * rayleighPDFReal σ x =
      ∫ x in Ioi (0 : ℝ), (1 - cdf (gaussianReal 0 1) (a * x)) ^ 2 * rayleighPDFReal σ x := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    funext x
    by_cases hx : 0 < x
    · simp [hx]
    · simp [hx, rayleighPDFReal_of_nonpos (not_lt.mp hx)]
  rw [hIoi]
  set c : ℝ := Real.sqrt (a ^ 2 + 1 / σ ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ (1 - cdf (gaussianReal 0 1) (a * x)) *
        gaussianPDFReal 0 1 (c * x)) (Ioi 0) := by
    have hcomp : IntegrableOn
        (fun x : ℝ ↦ gaussianPDFReal 0 1 (c * x)) (Ioi 0) :=
      ((integrableOn_Ioi_comp_mul_left_iff
        (gaussianPDFReal 0 1) 0 hc).2
        (integrable_gaussianPDFReal 0 1).integrableOn).congr_fun
        (fun x _ ↦ by simp) measurableSet_Ioi
    refine hcomp.mono'
      ((continuous_const.sub (continuous_cdf_gaussianReal_zero_one.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
        (continuous_gaussianPDFReal_zero_one.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have h0 : 0 ≤ 1 - cdf (gaussianReal 0 1) (a * x) := sub_nonneg.mpr (cdf_le_one _ _)
    have h1 : 1 - cdf (gaussianReal 0 1) (a * x) ≤ 1 := by
      linarith [cdf_nonneg (gaussianReal 0 1) (a * x)]
    have hp : 0 ≤ gaussianPDFReal 0 1 (c * x) := gaussianPDFReal_nonneg 0 1 _
    rw [Real.norm_of_nonneg (mul_nonneg h0 hp)]
    exact mul_le_of_le_one_left hp h1
  have hint_sum : IntegrableOn
      (fun x : ℝ ↦ (1 - cdf (gaussianReal 0 1) (a * x)) ^ 2 * rayleighPDFReal σ x +
        (2 * a) * ((1 - cdf (gaussianReal 0 1) (a * x)) *
          gaussianPDFReal 0 1 (c * x))) (Ioi 0) :=
    hint.integrableOn.add (hint2.const_mul (2 * a))
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt
        (fun u : ℝ ↦ -Real.exp (-u ^ 2 / (2 * σ ^ 2)) * (1 - cdf (gaussianReal 0 1) (a * u)) ^ 2)
        ((1 - cdf (gaussianReal 0 1) (a * x)) ^ 2 * rayleighPDFReal σ x +
          (2 * a) * ((1 - cdf (gaussianReal 0 1) (a * x)) *
            gaussianPDFReal 0 1 (c * x))) x := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
    · have h0 : rayleighPDFReal σ 0 = 0 := rayleighPDFReal_of_nonpos le_rfl
      have h0' : ((0 : ℝ) / σ ^ 2) * Real.exp (-0 ^ 2 / (2 * σ ^ 2)) = 0 := by ring
      simpa [h0, h0'] using hasDerivAt_aux_sq_one_sub_cdf_rayleigh hσ a 0
    · rw [rayleighPDFReal_of_pos hσ hxpos]
      exact hasDerivAt_aux_sq_one_sub_cdf_rayleigh hσ a x
  have hlim : Tendsto
      (fun u : ℝ ↦ -Real.exp (-u ^ 2 / (2 * σ ^ 2)) * (1 - cdf (gaussianReal 0 1) (a * u)) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * σ ^ 2))) ?_ ?_
    · filter_upwards with u
      have h0 : 0 ≤ 1 - cdf (gaussianReal 0 1) (a * u) := sub_nonneg.mpr (cdf_le_one _ _)
      have h1 : 1 - cdf (gaussianReal 0 1) (a * u) ≤ 1 := by
        linarith [cdf_nonneg (gaussianReal 0 1) (a * u)]
      rw [neg_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (by nlinarith)
    · have h1 : Tendsto (fun u : ℝ ↦ (2 * σ ^ 2)⁻¹ * u ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop (inv_pos.mpr (by positivity))
      exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun u ↦ by
        simp only [Function.comp_apply]; ring_nf
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_sum hlim
  rw [integral_add hint.integrableOn (hint2.const_mul (2 * a)), integral_const_mul] at hftc
  have h0_eval :
      -Real.exp (-(0 : ℝ) ^ 2 / (2 * σ ^ 2)) * (1 - cdf (gaussianReal 0 1) (a * 0)) ^ 2 =
        -(1 / 4) := by
    simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  rw [h0_eval, zero_sub, neg_neg] at hftc
  have hchange : ∫ x in Ioi (0 : ℝ), (1 - cdf (gaussianReal 0 1) (a * x)) *
      gaussianPDFReal 0 1 (c * x) =
      c⁻¹ * (1 / 4 - Real.arctan (a / c) / (2 * π)) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ (1 - cdf (gaussianReal 0 1) ((a / c) * y)) *
        gaussianPDFReal 0 1 y) 0 hc
    simp only [mul_zero, smul_eq_mul] at hcomp
    have harg : (fun x : ℝ ↦ (1 - cdf (gaussianReal 0 1) (a * x)) *
        gaussianPDFReal 0 1 (c * x)) =
        (fun x : ℝ ↦ (1 - cdf (gaussianReal 0 1) ((a / c) * (c * x))) *
          gaussianPDFReal 0 1 (c * x)) := by
      funext x
      congr 2
      field_simp [hc.ne']
    rw [harg, hcomp, integral_Ioi_one_sub_cdf_gaussianReal_mul_gaussianPDFReal]
  have hmu : a / c = Real.sqrt (a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1)) := by
    have h1 : a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1) = a ^ 2 / (a ^ 2 + 1 / σ ^ 2) := by
      field_simp [hσ.ne']
    rw [h1, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha]
  rw [hchange, hmu] at hftc
  set μ : ℝ := Real.sqrt (a ^ 2 * σ ^ 2 / (a ^ 2 * σ ^ 2 + 1))
  have h2ac : (2 * a) * (c⁻¹ * (1 / 4 - Real.arctan μ / (2 * π))) =
      μ / 2 - μ / π * Real.arctan μ := by
    have hac : a * c⁻¹ = μ := by rw [← div_eq_mul_inv, hmu]
    calc
      (2 * a) * (c⁻¹ * (1 / 4 - Real.arctan μ / (2 * π)))
          = 2 * (a * c⁻¹) * (1 / 4 - Real.arctan μ / (2 * π)) := by ring
      _ = 2 * μ * (1 / 4 - Real.arctan μ / (2 * π)) := by rw [hac]
      _ = μ / 2 - μ / π * Real.arctan μ := by ring
  linarith

/-! ### 3. Logarithmic–exponential Rayleigh integrals -/

/-- Integrability of `β ↦ β * log (1 + A * β ^ 2) * exp (-B * β ^ 2)` on `(0, ∞)` for
`0 < A` and `0 < B`. -/
theorem integrableOn_mul_log_one_add_mul_sq_mul_exp_neg_Ioi {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun β : ℝ ↦ β * Real.log (1 + A * β ^ 2) * Real.exp (-B * β ^ 2)) (Ioi 0) := by
  have hdom : IntegrableOn (fun β : ℝ ↦ A * (β ^ (3 : ℝ) * Real.exp (-B * β ^ 2))) (Ioi 0) := by
    have h0 : IntegrableOn
        (fun β : ℝ ↦ A * (β ^ (3 : ℝ) * Real.exp (-B * β ^ (2 : ℝ)))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (3 : ℝ)) (by norm_num)
        (p := 2) two_pos hB).const_mul A
    refine h0.congr_fun (fun β _ ↦ ?_) measurableSet_Ioi
    simp
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with β (hβ : 0 < β)
  have hlog_nn : 0 ≤ Real.log (1 + A * β ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg β])
  have hlog_le : Real.log (1 + A * β ^ 2) ≤ A * β ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + A * β ^ 2)]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hβ.le hlog_nn) (Real.exp_pos _).le)]
  have hpow3 : β * (A * β ^ 2) = A * β ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  calc
    β * Real.log (1 + A * β ^ 2) * Real.exp (-B * β ^ 2)
        ≤ β * (A * β ^ 2) * Real.exp (-B * β ^ 2) := by
          gcongr
    _ = A * (β ^ (3 : ℝ) * Real.exp (-B * β ^ 2)) := by
          linear_combination (Real.exp (-B * β ^ 2)) * hpow3

private lemma hasDerivAt_aux_log_exp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (β : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ -(2 * B)⁻¹ * Real.log (1 + A * u ^ 2) * Real.exp (-B * u ^ 2) -
        (2 * B)⁻¹ * Real.exp (B / A) * Real.upperIncompleteGamma 0 (B * u ^ 2 + B / A))
      (β * Real.log (1 + A * β ^ 2) * Real.exp (-B * β ^ 2)) β := by
  have harg1 : 0 < 1 + A * β ^ 2 := by positivity
  have harg2 : 0 < B * β ^ 2 + B / A := by positivity
  have hd_u2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * β) β := by
    convert hasDerivAt_pow 2 β using 1
    simp
  have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 + A * u ^ 2))
      ((2 * A * β) / (1 + A * β ^ 2)) β := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + A * u ^ 2) (2 * A * β) β := by
      convert (hd_u2.const_mul A).const_add 1 using 1
      ring
    convert h1.log harg1.ne' using 1
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-B * u ^ 2))
      (-(2 * B * β) * Real.exp (-B * β ^ 2)) β := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -B * u ^ 2) (-(2 * B * β)) β := by
      convert hd_u2.const_mul (-B) using 1
      ring
    convert h1.exp using 1
    ring
  have hd_term1 : HasDerivAt
      (fun u : ℝ ↦ -(2 * B)⁻¹ * Real.log (1 + A * u ^ 2) * Real.exp (-B * u ^ 2))
      (-(A * β / (B * (1 + A * β ^ 2))) * Real.exp (-B * β ^ 2) +
        β * Real.log (1 + A * β ^ 2) * Real.exp (-B * β ^ 2)) β := by
    have hprod := (hd_log.const_mul (-(2 * B)⁻¹)).mul hd_exp
    refine hprod.congr_deriv ?_
    field_simp [hB.ne', harg1.ne']
  have hd_ig : HasDerivAt (fun u : ℝ ↦ Real.upperIncompleteGamma 0 (B * u ^ 2 + B / A))
      (-((B * β ^ 2 + B / A) ^ (-1 : ℝ) * Real.exp (-(B * β ^ 2 + B / A))) * (2 * B * β)) β := by
    have h1 : HasDerivAt (fun u : ℝ ↦ B * u ^ 2 + B / A) (2 * B * β) β := by
      convert (hd_u2.const_mul B).add_const (B / A) using 1
      ring
    have h2 := Real.hasDerivAt_upperIncompleteGamma 0 harg2
    simpa [Function.comp_def] using h2.comp β h1
  have hd_term2 : HasDerivAt
      (fun u : ℝ ↦ (2 * B)⁻¹ * Real.exp (B / A) *
        Real.upperIncompleteGamma 0 (B * u ^ 2 + B / A))
      (-(A * β / (B * (1 + A * β ^ 2))) * Real.exp (-B * β ^ 2)) β := by
    refine (hd_ig.const_mul ((2 * B)⁻¹ * Real.exp (B / A))).congr_deriv ?_
    rw [Real.rpow_neg_one]
    have hexp_mul : Real.exp (B / A) * Real.exp (-(B * β ^ 2 + B / A)) =
        Real.exp (-B * β ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have halg : (2 * B)⁻¹ * (B * β ^ 2 + B / A)⁻¹ * (2 * B * β) =
        A * β / (B * (1 + A * β ^ 2)) := by
      field_simp [hA.ne', hB.ne', harg1.ne', harg2.ne']
      ring
    calc
      (2 * B)⁻¹ * Real.exp (B / A) *
          (-((B * β ^ 2 + B / A)⁻¹ * Real.exp (-(B * β ^ 2 + B / A))) * (2 * B * β))
          = -((2 * B)⁻¹ * (B * β ^ 2 + B / A)⁻¹ * (2 * B * β)) *
              (Real.exp (B / A) * Real.exp (-(B * β ^ 2 + B / A))) := by ring
      _ = -(A * β / (B * (1 + A * β ^ 2))) * Real.exp (-B * β ^ 2) := by
          rw [halg, hexp_mul]
  refine (hd_term1.sub hd_term2).congr_deriv ?_
  ring

/-- Logarithmic–exponential integral on `(0, ∞)`: for `0 < A` and `0 < B`,
`∫ β in Set.Ioi 0, β * log (1 + A * β ^ 2) * exp (-B * β ^ 2) =`
`(2 * B)⁻¹ * exp (B / A) * upperIncompleteGamma 0 (B / A)`. -/
theorem integral_Ioi_mul_log_one_add_mul_sq_mul_exp_neg {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ β in Ioi (0 : ℝ), β * Real.log (1 + A * β ^ 2) * Real.exp (-B * β ^ 2) =
      (2 * B)⁻¹ * Real.exp (B / A) * Real.upperIncompleteGamma 0 (B / A) := by
  let f : ℝ → ℝ := fun u ↦ -(2 * B)⁻¹ * Real.log (1 + A * u ^ 2) * Real.exp (-B * u ^ 2) -
    (2 * B)⁻¹ * Real.exp (B / A) * Real.upperIncompleteGamma 0 (B * u ^ 2 + B / A)
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt f (x * Real.log (1 + A * x ^ 2) * Real.exp (-B * x ^ 2)) x :=
    fun x _ ↦ hasDerivAt_aux_log_exp hA hB x
  have hint := integrableOn_mul_log_one_add_mul_sq_mul_exp_neg_Ioi hA hB
  have hlim1 : Tendsto
      (fun u : ℝ ↦ -(2 * B)⁻¹ * Real.log (1 + A * u ^ 2) * Real.exp (-B * u ^ 2))
      atTop (𝓝 0) := by
    have hsq_exp : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-B * u ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ B * u ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop hB
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
      have h3 : Tendsto (fun u : ℝ ↦ B⁻¹ * ((B * u ^ 2) ^ 1 * Real.exp (-(B * u ^ 2))))
          atTop (𝓝 (B⁻¹ * 0)) := h2.const_mul B⁻¹
      rw [mul_zero] at h3
      refine h3.congr fun u ↦ ?_
      simp only [pow_one]
      field_simp [hB.ne']
    refine squeeze_zero_norm'
      (a := fun u : ℝ ↦ ((2 * B)⁻¹ * A) * (u ^ 2 * Real.exp (-B * u ^ 2))) ?_ ?_
    · filter_upwards with u
      have hlog_nn : 0 ≤ Real.log (1 + A * u ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg u])
      have hlog_le : Real.log (1 + A * u ^ 2) ≤ A * u ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + A * u ^ 2)]
      rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
        Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        (2 * B)⁻¹ * Real.log (1 + A * u ^ 2) * Real.exp (-B * u ^ 2)
            ≤ (2 * B)⁻¹ * (A * u ^ 2) * Real.exp (-B * u ^ 2) := by gcongr
        _ = ((2 * B)⁻¹ * A) * (u ^ 2 * Real.exp (-B * u ^ 2)) := by ring
    · simpa using hsq_exp.const_mul ((2 * B)⁻¹ * A)
  have hlim2 : Tendsto
      (fun u : ℝ ↦ (2 * B)⁻¹ * Real.exp (B / A) *
        Real.upperIncompleteGamma 0 (B * u ^ 2 + B / A))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun u : ℝ ↦ B * u ^ 2 + B / A) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hB).atTop_add tendsto_const_nhds
    have hcomp := (Real.tendsto_upperIncompleteGamma_atTop 0).comp harg
    simpa using hcomp.const_mul ((2 * B)⁻¹ * Real.exp (B / A))
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa only [sub_zero] using hlim1.sub hlim2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have hf0 : f 0 = -(2 * B)⁻¹ * Real.exp (B / A) * Real.upperIncompleteGamma 0 (B / A) := by
    simp [f]
  rw [hftc, hf0]
  ring

/-- Integrability of `x ↦ log (1 + A * x ^ 2)` against `rayleighMeasure σ` for all `σ : ℝ` and
`0 ≤ A`. -/
theorem integrable_log_one_add_mul_sq_rayleighMeasure (σ : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    Integrable (fun x : ℝ ↦ Real.log (1 + A * x ^ 2)) (rayleighMeasure σ) := by
  by_cases hσ : 0 < σ
  · rcases eq_or_lt_of_le hA with rfl | hApos
    · simp
    · rw [integrable_rayleighMeasure_iff]
      have hIoi :
          IntegrableOn (fun x : ℝ ↦ rayleighPDFReal σ x * Real.log (1 + A * x ^ 2)) (Ioi 0) := by
        have h0 := (integrableOn_mul_log_one_add_mul_sq_mul_exp_neg_Ioi hApos
          (inv_pos.mpr (by positivity : 0 < 2 * σ ^ 2))).const_mul (σ ^ 2)⁻¹
        refine IntegrableOn.congr_fun h0 (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
        rw [rayleighPDFReal_of_pos hσ hx, show -x ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * x ^ 2 by
          ring]
        ring
      refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp hIoi
      by_contra hle
      simp only [Function.mem_support, ne_eq, smul_eq_mul,
        rayleighPDFReal_of_nonpos (not_lt.mp hle), zero_mul, not_true_eq_false] at hx
  · rw [rayleighMeasure_of_scale_nonpos (not_lt.mp hσ)]
    exact integrable_zero_measure

/-- Logarithmic expectation against `rayleighMeasure σ`: for `0 < σ` and `0 < A`,
`∫ x, log (1 + A * x ^ 2) ∂rayleighMeasure σ =`
`exp (1 / (2 * A * σ ^ 2)) * upperIncompleteGamma 0 (1 / (2 * A * σ ^ 2))`. -/
theorem integral_log_one_add_mul_sq_rayleighMeasure {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A) :
    ∫ x : ℝ, Real.log (1 + A * x ^ 2) ∂rayleighMeasure σ =
      Real.exp (1 / (2 * A * σ ^ 2)) * Real.upperIncompleteGamma 0 (1 / (2 * A * σ ^ 2)) := by
  rw [integral_rayleighMeasure_eq]
  simp_rw [smul_eq_mul]
  have hB : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hIoi : ∫ x : ℝ, rayleighPDFReal σ x * Real.log (1 + A * x ^ 2) =
      ∫ x in Ioi (0 : ℝ),
        (σ ^ 2)⁻¹ * (x * Real.log (1 + A * x ^ 2) * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2)) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, rayleighPDFReal_of_pos hσ hx]
      have hexp : -x ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * x ^ 2 := by ring
      rw [hexp]
      ring
    · rw [indicator_of_notMem hx, rayleighPDFReal_of_nonpos (not_lt.mp hx), zero_mul]
  rw [hIoi, integral_const_mul, integral_Ioi_mul_log_one_add_mul_sq_mul_exp_neg hA hB]
  have harg : (2 * σ ^ 2)⁻¹ / A = 1 / (2 * A * σ ^ 2) := by
    field_simp [hσ.ne', hA.ne']
  have hpref : (σ ^ 2)⁻¹ * (2 * (2 * σ ^ 2)⁻¹)⁻¹ = 1 := by
    field_simp [hσ.ne']
  rw [harg]
  calc
    (σ ^ 2)⁻¹ * ((2 * (2 * σ ^ 2)⁻¹)⁻¹ * Real.exp (1 / (2 * A * σ ^ 2)) *
        Real.upperIncompleteGamma 0 (1 / (2 * A * σ ^ 2)))
        = ((σ ^ 2)⁻¹ * (2 * (2 * σ ^ 2)⁻¹)⁻¹) *
            (Real.exp (1 / (2 * A * σ ^ 2)) *
              Real.upperIncompleteGamma 0 (1 / (2 * A * σ ^ 2))) := by ring
    _ = Real.exp (1 / (2 * A * σ ^ 2)) * Real.upperIncompleteGamma 0 (1 / (2 * A * σ ^ 2)) := by
        rw [hpref, one_mul]

/-! ### 4. Non-vacuity and boundary sharpness witnesses -/

/-- Non-vacuity witnesses for `rayleighMeasure` integrals and Nakagami bridge at positive scales
(`σ = 1` and `σ = 1 / √2`). -/
theorem integral_cdf_gaussianReal_mul_rayleighMeasure_one_witness :
    rayleighMeasure 1 = TauCeti.Probability.nakagamiMeasure 1 2 ∧
      (∫ x : ℝ, (1 - cdf (gaussianReal 0 1) x) ∂rayleighMeasure 1 = (1 - 1 / Real.sqrt 2) / 2) ∧
      (∫ x : ℝ, (1 - cdf (gaussianReal 0 1) x) ∂rayleighMeasure (1 / Real.sqrt 2) =
        (1 - 1 / Real.sqrt 3) / 2) ∧
      (∫ x : ℝ, (1 - cdf (gaussianReal 0 1) x) ^ 2 ∂rayleighMeasure (1 / Real.sqrt 2) =
        1 / 4 - 1 / (3 * Real.sqrt 3)) ∧
      (∫ x : ℝ, x ^ 2 ∂rayleighMeasure (1 / Real.sqrt 2) = 1) := by
  have hs : (0 : ℝ) < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt two_pos.le, one_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using rayleighMeasure_eq_nakagamiMeasure one_pos
  · have h := integral_one_sub_cdf_gaussianReal_mul_rayleighMeasure (σ := 1) one_pos 1
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
  · have h := integral_one_sub_cdf_gaussianReal_mul_rayleighMeasure hs 1
    simp only [one_mul, one_pow, hsq2] at h
    have hnum : (1 : ℝ) * (1 / Real.sqrt 2) / Real.sqrt ((1 / 2 : ℝ) + 1) = 1 / Real.sqrt 3 := by
      have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
      rw [h32, Real.sqrt_div (by norm_num)]
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hsqrt2_ne]
    rw [← hnum]
    simpa using h
  · have h := integral_sq_one_sub_cdf_gaussianReal_mul_rayleighMeasure hs (a := 1) zero_le_one
    simp only [one_mul, one_pow, hsq2] at h
    have hmu : Real.sqrt ((1 / 2 : ℝ) / (1 / 2 + 1)) = (Real.sqrt 3)⁻¹ := by
      rw [show (1 / 2 : ℝ) / (1 / 2 + 1) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one,
        Real.sqrt_one, one_div]
    rw [hmu, Real.arctan_inv_sqrt_three] at h
    rw [h]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  · rw [integral_sq_rayleighMeasure hs, hsq2]
    norm_num

/-- Boundary sharpness witness: at `σ = 0` (`rayleighMeasure 0 = 0`), the closed-form
positive-scale expectation fails, and at `σ = -1`, `rayleighMeasure (-1) = 0` separates from
`TauCeti.Probability.nakagamiMeasure 1 (2 * (-1) ^ 2)`. -/
theorem integral_log_one_add_mul_sq_rayleighMeasure_zero_sharpness :
    (∫ x : ℝ, Real.log (1 + x ^ 2) ∂rayleighMeasure 0 = 0) ∧
      (∫ x : ℝ, (1 - cdf (gaussianReal 0 1) x) ∂rayleighMeasure 0 = 0) ∧
      (∫ x : ℝ, (1 - cdf (gaussianReal 0 1) x) ∂rayleighMeasure 0 ≠
        (1 - 1 * 0 / Real.sqrt (1 ^ 2 * 0 ^ 2 + 1)) / 2) ∧
      rayleighMeasure (-1) ≠ TauCeti.Probability.nakagamiMeasure 1 (2 * (-1) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro heq
    have hp : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure 1 (2 * (-1) ^ 2)) :=
      TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure one_pos (by norm_num)
    rw [← heq, isProbabilityMeasure_rayleighMeasure_iff] at hp
    linarith

end ProbabilityTheory
