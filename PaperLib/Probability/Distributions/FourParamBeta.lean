/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Four-Parameter Beta Laws, Pearson Type I Inversion, and Nataf Translation Fields

Reusable distribution infrastructure built on `Mathlib` and `TauCeti`:

1. **Four-parameter Beta law** (`fourParamBetaMeasure`): affine pushforward of `betaMeasure p q`
   under `x ↦ a + (b - a) * x`, with normalization, a.e. range, topological support `Icc a b`,
   closed-form continuous CDF, closed-form quantile, mean, variance, and central-moment scaling.
2. **Higher moments & Pearson Type I bounds**: exact 3rd and 4th central moments of
   `betaMeasure p q`, `betaSkewness`, `betaExcessKurtosis`, standardized moment identities for
   both `betaMeasure` and `fourParamBetaMeasure`, exact factorizations of `γ₂ - γ₁² + 2` and
   `3 γ₁² - 2 γ₂`, and the strict bounds `γ₁² - 2 < γ₂ < (3 / 2) * γ₁²`.
3. **Closed-form algebraic method-of-moments inversion**: `betaShapeSumOfMoments`,
   `betaShapeProdOfMoments`, `betaShapeP`, `betaShapeQ`, `betaSpanOfMoments`, `betaLowerOfMoments`,
   `betaUpperOfMoments`, forward and inverse round-trip bijectivity theorems, the HTA/6376 witness
   `(133/1000, 28/1000, 1, 1/2)`, and boundary non-realizability witnesses.
4. **Squared-exponential covariance, truncated KL expansion, and Nataf translation fields**:
   `sqExpCov`, `truncatedKL`, `klVarianceRetention`, `klStdDevRetention`, `translationField`, and
   `natafTranslation`, proving `P.map (natafTranslation ν G x) = ν`, deterministic range in
   order-connected full-mass sets, and spatial stationarity for `fourParamBetaMeasure`.

## Main declarations

`fourParamBetaMeasure`, `isProbabilityMeasure_fourParamBetaMeasure`,
`ae_mem_Ioo_fourParamBetaMeasure`, `ae_mem_Icc_fourParamBetaMeasure`,
`support_fourParamBetaMeasure`, `cdf_fourParamBetaMeasure_eq`,
`continuous_cdf_fourParamBetaMeasure`, `quantile_fourParamBetaMeasure`,
`integral_id_fourParamBetaMeasure`, `variance_id_fourParamBetaMeasure`,
`centralMoment_id_fourParamBetaMeasure`, `centralMoment_id_three_betaMeasure`,
`centralMoment_id_four_betaMeasure`, `betaSkewness`, `betaExcessKurtosis`,
`betaSkewness_sq_sub_two_lt_betaExcessKurtosis`,
`betaExcessKurtosis_lt_three_halves_mul_betaSkewness_sq`, `betaShapeSumOfMoments`,
`betaShapeProdOfMoments`, `betaShapeP`, `betaShapeQ`, `betaSpanOfMoments`, `betaLowerOfMoments`,
`betaUpperOfMoments`, `integral_id_fourParamBetaMeasure_of_moments`,
`variance_id_fourParamBetaMeasure_of_moments`, `betaSkewness_of_moments`,
`betaExcessKurtosis_of_moments`, `betaShapeP_betaSkewness_betaExcessKurtosis`,
`betaShapeQ_betaSkewness_betaExcessKurtosis`, `exists_fourParamBetaMeasure_witness_hta`,
`sqExpCov`, `truncatedKL`, `klVarianceRetention`, `klStdDevRetention`, `le_klStdDevRetention_iff`,
`translationField`, `natafTranslation`, `map_natafTranslation`, `hasLaw_natafTranslation`,
`map_natafTranslation_fourParamBetaMeasure`, `integral_natafTranslation_fourParamBetaMeasure`,
`variance_natafTranslation_fourParamBetaMeasure`, `skewness_natafTranslation_fourParamBetaMeasure`,
`excessKurtosis_natafTranslation_fourParamBetaMeasure`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Four-parameter Beta distribution -/

section FourParamBeta

variable {p q a b : ℝ}

/-- Four-parameter Beta law with shapes `p, q` and endpoints `a, b`, defined as the pushforward
of `betaMeasure p q` under `x ↦ a + (b - a) * x`. -/
noncomputable def fourParamBetaMeasure (p q a b : ℝ) : Measure ℝ :=
  (betaMeasure p q).map (fun x ↦ a + (b - a) * x)

theorem fourParamBetaMeasure_def (p q a b : ℝ) :
    fourParamBetaMeasure p q a b = (betaMeasure p q).map (fun x ↦ a + (b - a) * x) := rfl

private lemma measurable_affine (a b : ℝ) : Measurable fun x : ℝ ↦ a + (b - a) * x := by fun_prop

@[simp, grind =]
theorem fourParamBetaMeasure_zero_one (p q : ℝ) :
    fourParamBetaMeasure p q 0 1 = betaMeasure p q := by
  rw [fourParamBetaMeasure_def, show (fun x : ℝ ↦ (0 : ℝ) + (1 - 0) * x) = id by ext; simp,
    Measure.map_id]

/-- For `0 < p` and `0 < q`, `fourParamBetaMeasure p q a b` is a probability measure. -/
theorem isProbabilityMeasure_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    IsProbabilityMeasure (fourParamBetaMeasure p q a b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_affine a b).aemeasurable).mpr
    (isProbabilityMeasureBeta hp hq)

/-- When `a < b`, `fourParamBetaMeasure p q a b` is carried almost everywhere by `(a, b)`. -/
theorem ae_mem_Ioo_fourParamBetaMeasure (hab : a < b) :
    ∀ᵐ x ∂fourParamBetaMeasure p q a b, x ∈ Ioo a b := by
  refine (ae_map_iff (measurable_affine a b).aemeasurable measurableSet_Ioo).mpr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure p q] with x hx
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- When `a ≤ b`, `fourParamBetaMeasure p q a b` is carried almost everywhere by `[a, b]`. -/
theorem ae_mem_Icc_fourParamBetaMeasure (hab : a ≤ b) :
    ∀ᵐ x ∂fourParamBetaMeasure p q a b, x ∈ Icc a b := by
  refine (ae_map_iff (measurable_affine a b).aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure p q] with x hx
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- Topological support of `fourParamBetaMeasure p q a b` is `[a, b]` for `0 < p, 0 < q, a < b`. -/
@[simp]
theorem support_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (hab : a < b) :
    (fourParamBetaMeasure p q a b).support = Icc a b := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [fourParamBetaMeasure_def, TauCeti.Probability.support_map_affine,
    TauCeti.Probability.support_betaMeasure hp hq]
  ext y; simp only [mem_image, mem_Icc]
  refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hx⟩ ↦ ?_, fun ⟨hya, hyb⟩ ↦ ?_⟩
  · subst hx; have hba : 0 < b - a := sub_pos.mpr hab; exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hya) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith)⟩, by rw [mul_div_cancel₀ _ hne]; ring⟩

/-- Closed-form CDF of `fourParamBetaMeasure p q a b` for `0 < p`, `0 < q`, and `a < b`. -/
@[simp]
theorem cdf_fourParamBetaMeasure_eq (hp : 0 < p) (hq : 0 < q) (hab : a < b) (x : ℝ) :
    cdf (fourParamBetaMeasure p q a b) x =
      TauCeti.regularizedIncompleteBeta p q ((x - a) / (b - a)) := by
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  rw [fourParamBetaMeasure_def, TauCeti.Probability.cdf_map_affine_of_pos (sub_pos.mpr hab) x,
    TauCeti.Probability.cdf_betaMeasure_eq hp hq]

/-- Continuity of the CDF of `fourParamBetaMeasure p q a b` for `0 < p`, `0 < q`, and `a < b`. -/
theorem continuous_cdf_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (hab : a < b) :
    Continuous (cdf (fourParamBetaMeasure p q a b)) := by
  rw [show ⇑(cdf (fourParamBetaMeasure p q a b)) =
      fun x ↦ TauCeti.regularizedIncompleteBeta p q ((x - a) / (b - a)) from
    funext (cdf_fourParamBetaMeasure_eq hp hq hab)]
  exact (TauCeti.continuous_regularizedIncompleteBeta hp.ne' q).comp (by fun_prop)

/-- Closed-form lower quantile of `fourParamBetaMeasure p q a b` at interior `u ∈ (0, 1)`. -/
@[simp]
theorem quantile_fourParamBetaMeasure {u : ℝ} (hp : 0 < p) (hq : 0 < q) (hab : a < b)
    (hu : u ∈ Ioo 0 1) :
    (fourParamBetaMeasure p q a b).quantile u =
      a + (b - a) * TauCeti.inverseRegularizedIncompleteBeta p q u := by
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  rw [fourParamBetaMeasure_def,
    TauCeti.Probability.quantile_map_affine_pos (sub_pos.mpr hab) hu.1 hu.2,
    TauCeti.Probability.quantile_betaMeasure hp hq hu]

private lemma integrable_id_betaMeasure (hp : 0 < p) (hq : 0 < q) :
    Integrable id (betaMeasure p q) :=
  (TauCeti.Probability.integrable_pow_betaMeasure hp hq 1).congr (ae_of_all _ fun x ↦ pow_one x)

/-- Exact mean of `fourParamBetaMeasure p q a b` for `0 < p` and `0 < q`. -/
@[simp]
theorem integral_id_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    ∫ x, x ∂fourParamBetaMeasure p q a b = a + (b - a) * (p / (p + q)) := by
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  rw [fourParamBetaMeasure_def,
    TauCeti.Probability.integral_id_map_affine (integrable_id_betaMeasure hp hq),
    TauCeti.Probability.integral_id_betaMeasure hp hq]

/-- Exact variance of `fourParamBetaMeasure p q a b` for `0 < p` and `0 < q`. -/
@[simp]
theorem variance_id_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    variance id (fourParamBetaMeasure p q a b) =
      (b - a) ^ 2 * (p * q / ((p + q) ^ 2 * (p + q + 1))) := by
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  rw [fourParamBetaMeasure_def, TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_betaMeasure hp hq]

/-- Central moments of `fourParamBetaMeasure p q a b` scale by `(b - a) ^ n`. -/
theorem centralMoment_id_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ) (n : ℕ) :
    centralMoment id n (fourParamBetaMeasure p q a b) =
      (b - a) ^ n * centralMoment id n (betaMeasure p q) := by
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  rw [fourParamBetaMeasure_def,
    TauCeti.Probability.centralMoment_id_map_affine (integrable_id_betaMeasure hp hq) n]

end FourParamBeta

/-! ### Higher central moments, skewness, excess kurtosis, and Pearson Type I bounds -/

section HigherMoments

variable {p q a b : ℝ}

private lemma centralMoment_id_betaMeasure_eq_sum (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    centralMoment id n (betaMeasure p q) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-(∫ x, x ∂betaMeasure p q)) ^ (n - k) *
        ∫ x, x ^ k ∂betaMeasure p q := by
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq]
  set m := ∫ x, x ∂betaMeasure p q
  have hexp : (fun x : ℝ ↦ (x - m) ^ n) =
      fun x ↦ ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-m) ^ (n - k)) * x ^ k := by
    ext x; rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun k _ ↦
    (TauCeti.Probability.integrable_pow_betaMeasure hp hq k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]

/-- Exact 3rd central moment of `betaMeasure p q` for `0 < p` and `0 < q`. -/
theorem centralMoment_id_three_betaMeasure (hp : 0 < p) (hq : 0 < q) :
    centralMoment id 3 (betaMeasure p q) =
      2 * p * q * (q - p) / ((p + q) ^ 3 * (p + q + 1) * (p + q + 2)) := by
  rw [centralMoment_id_betaMeasure_eq_sum hp hq 3,
    TauCeti.Probability.integral_id_betaMeasure hp hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod hp hq, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.cast_zero, add_zero, one_mul, Nat.cast_one, Nat.cast_ofNat]
  norm_num only [Nat.choose]; field_simp; ring

/-- Exact 4th central moment of `betaMeasure p q` for `0 < p` and `0 < q`. -/
theorem centralMoment_id_four_betaMeasure (hp : 0 < p) (hq : 0 < q) :
    centralMoment id 4 (betaMeasure p q) =
      3 * p * q * (p * q * (p + q - 6) + 2 * (p + q) ^ 2) /
        ((p + q) ^ 4 * (p + q + 1) * (p + q + 2) * (p + q + 3)) := by
  rw [centralMoment_id_betaMeasure_eq_sum hp hq 4,
    TauCeti.Probability.integral_id_betaMeasure hp hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod hp hq, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.cast_zero, add_zero, one_mul, Nat.cast_one, Nat.cast_ofNat]
  norm_num only [Nat.choose]; field_simp; ring

/-- Closed-form skewness of a Beta distribution with shape parameters `p` and `q`. -/
noncomputable def betaSkewness (p q : ℝ) : ℝ :=
  2 * (q - p) * √(p + q + 1) / ((p + q + 2) * √(p * q))

theorem betaSkewness_def (p q : ℝ) :
    betaSkewness p q = 2 * (q - p) * √(p + q + 1) / ((p + q + 2) * √(p * q)) := rfl

theorem betaSkewness_swap (p q : ℝ) : betaSkewness q p = -betaSkewness p q := by
  simp only [betaSkewness_def, add_comm q p, mul_comm q p]; ring

@[simp, grind =] theorem betaSkewness_self (p : ℝ) : betaSkewness p p = 0 := by
  simp [betaSkewness_def]

/-- Squared skewness of a Beta distribution with positive shape parameters `p, q`. -/
theorem betaSkewness_sq (hp : 0 < p) (hq : 0 < q) :
    betaSkewness p q ^ 2 = 4 * (q - p) ^ 2 * (p + q + 1) / ((p + q + 2) ^ 2 * (p * q)) := by
  rw [betaSkewness_def, div_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p + q + 1),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p * q)]; ring

/-- Closed-form excess kurtosis of a Beta distribution with shape parameters `p` and `q`. -/
noncomputable def betaExcessKurtosis (p q : ℝ) : ℝ :=
  6 * ((p - q) ^ 2 * (p + q + 1) - p * q * (p + q + 2)) / (p * q * (p + q + 2) * (p + q + 3))

theorem betaExcessKurtosis_def (p q : ℝ) :
    betaExcessKurtosis p q =
      6 * ((p - q) ^ 2 * (p + q + 1) - p * q * (p + q + 2)) /
        (p * q * (p + q + 2) * (p + q + 3)) := rfl

theorem betaExcessKurtosis_swap (p q : ℝ) : betaExcessKurtosis q p = betaExcessKurtosis p q := by
  simp only [betaExcessKurtosis_def]; ring

/-- Standardized 3rd central moment of `betaMeasure p q` equals `betaSkewness p q`. -/
theorem centralMoment_three_div_sqrt_variance_cube_betaMeasure (hp : 0 < p) (hq : 0 < q) :
    centralMoment id 3 (betaMeasure p q) / (√(variance id (betaMeasure p q))) ^ 3 =
      betaSkewness p q := by
  rw [centralMoment_id_three_betaMeasure hp hq,
    TauCeti.Probability.variance_id_betaMeasure hp hq, betaSkewness_def]
  rw [show √(p * q / ((p + q) ^ 2 * (p + q + 1))) = √(p * q) / ((p + q) * √(p + q + 1)) by
      rw [Real.sqrt_div (mul_pos hp hq).le, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (add_pos hp hq).le],
    div_pow, mul_pow, pow_succ (√(p * q)) 2, Real.sq_sqrt (mul_pos hp hq).le,
    pow_succ (√(p + q + 1)) 2, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p + q + 1)]
  field_simp

/-- Excess kurtosis `μ₄ / σ⁴ - 3` of `betaMeasure p q` equals `betaExcessKurtosis p q`. -/
theorem centralMoment_four_div_variance_sq_sub_three_betaMeasure (hp : 0 < p) (hq : 0 < q) :
    centralMoment id 4 (betaMeasure p q) / (variance id (betaMeasure p q)) ^ 2 - 3 =
      betaExcessKurtosis p q := by
  rw [centralMoment_id_four_betaMeasure hp hq,
    TauCeti.Probability.variance_id_betaMeasure hp hq, betaExcessKurtosis_def]
  field_simp; ring

/-- Standardized 3rd central moment of `fourParamBetaMeasure p q a b` equals `betaSkewness p q`. -/
theorem centralMoment_three_div_sqrt_variance_cube_fourParamBetaMeasure
    (hp : 0 < p) (hq : 0 < q) (hab : a < b) :
    centralMoment id 3 (fourParamBetaMeasure p q a b) /
        (√(variance id (fourParamBetaMeasure p q a b))) ^ 3 = betaSkewness p q := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  rw [centralMoment_id_fourParamBetaMeasure hp hq a b 3, fourParamBetaMeasure_def,
    TauCeti.Probability.variance_id_map_affine, Real.sqrt_mul (sq_nonneg (b - a)),
    Real.sqrt_sq hba.le, mul_pow, mul_div_mul_left _ _ (pow_pos hba 3).ne']
  exact centralMoment_three_div_sqrt_variance_cube_betaMeasure hp hq

/-- Excess kurtosis of `fourParamBetaMeasure p q a b` equals `betaExcessKurtosis p q`. -/
theorem centralMoment_four_div_variance_sq_sub_three_fourParamBetaMeasure
    (hp : 0 < p) (hq : 0 < q) (hab : a ≠ b) :
    centralMoment id 4 (fourParamBetaMeasure p q a b) /
        (variance id (fourParamBetaMeasure p q a b)) ^ 2 - 3 = betaExcessKurtosis p q := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have _ : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  rw [centralMoment_id_fourParamBetaMeasure hp hq a b 4, fourParamBetaMeasure_def,
    TauCeti.Probability.variance_id_map_affine, mul_pow,
    show ((b - a) ^ 2) ^ 2 = (b - a) ^ 4 by ring, mul_div_mul_left _ _ (pow_ne_zero 4 hba)]
  exact centralMoment_four_div_variance_sq_sub_three_betaMeasure hp hq

/-- Exact algebraic factorization for the lower Pearson Type I gap `γ₂ - γ₁² + 2`. -/
theorem betaExcessKurtosis_sub_betaSkewness_sq_add_two (hp : 0 < p) (hq : 0 < q) :
    betaExcessKurtosis p q - betaSkewness p q ^ 2 + 2 =
      2 * (p + q) ^ 3 * (p + q + 1 + p * q) / (p * q * (p + q + 2) ^ 2 * (p + q + 3)) := by
  rw [betaExcessKurtosis_def, betaSkewness_sq hp hq]; field_simp; ring

/-- Exact algebraic factorization for the upper Pearson Type I gap `3 γ₁² - 2 γ₂`. -/
theorem three_mul_betaSkewness_sq_sub_two_mul_betaExcessKurtosis (hp : 0 < p) (hq : 0 < q) :
    3 * betaSkewness p q ^ 2 - 2 * betaExcessKurtosis p q =
      12 * (p + q) ^ 2 * (p + q + 1 + p * q) / (p * q * (p + q + 2) ^ 2 * (p + q + 3)) := by
  rw [betaExcessKurtosis_def, betaSkewness_sq hp hq]; field_simp; ring

/-- Sharp lower Pearson Type I bound: `γ₁² - 2 < γ₂` for all `0 < p`, `0 < q`. -/
theorem betaSkewness_sq_sub_two_lt_betaExcessKurtosis (hp : 0 < p) (hq : 0 < q) :
    betaSkewness p q ^ 2 - 2 < betaExcessKurtosis p q := by
  have hpos : 0 < betaExcessKurtosis p q - betaSkewness p q ^ 2 + 2 := by
    rw [betaExcessKurtosis_sub_betaSkewness_sq_add_two hp hq]; positivity
  linarith

/-- Sharp upper Pearson Type I bound: `γ₂ < (3 / 2) * γ₁²` for all `0 < p`, `0 < q`. -/
theorem betaExcessKurtosis_lt_three_halves_mul_betaSkewness_sq (hp : 0 < p) (hq : 0 < q) :
    betaExcessKurtosis p q < (3 / 2) * betaSkewness p q ^ 2 := by
  have hpos : 0 < 3 * betaSkewness p q ^ 2 - 2 * betaExcessKurtosis p q := by
    rw [three_mul_betaSkewness_sq_sub_two_mul_betaExcessKurtosis hp hq]; positivity
  linarith

end HigherMoments

/-! ### Closed-form algebraic method-of-moments inversion -/

section MethodOfMoments

/-- Shape sum `s = p + q` recovered from skewness `γ₁` and excess kurtosis `γ₂`. -/
noncomputable def betaShapeSumOfMoments (γ₁ γ₂ : ℝ) : ℝ :=
  6 * (γ₂ - γ₁ ^ 2 + 2) / (3 * γ₁ ^ 2 - 2 * γ₂)

theorem betaShapeSumOfMoments_def (γ₁ γ₂ : ℝ) :
    betaShapeSumOfMoments γ₁ γ₂ = 6 * (γ₂ - γ₁ ^ 2 + 2) / (3 * γ₁ ^ 2 - 2 * γ₂) := rfl

/-- Shape product `p * q` recovered from skewness `γ₁` and excess kurtosis `γ₂`. -/
noncomputable def betaShapeProdOfMoments (γ₁ γ₂ : ℝ) : ℝ :=
  let s := betaShapeSumOfMoments γ₁ γ₂
  s ^ 2 / (4 + γ₁ ^ 2 * (s + 2) ^ 2 / (4 * (s + 1)))

theorem betaShapeProdOfMoments_def (γ₁ γ₂ : ℝ) :
    betaShapeProdOfMoments γ₁ γ₂ = betaShapeSumOfMoments γ₁ γ₂ ^ 2 /
      (4 + γ₁ ^ 2 * (betaShapeSumOfMoments γ₁ γ₂ + 2) ^ 2 /
        (4 * (betaShapeSumOfMoments γ₁ γ₂ + 1))) := rfl

/-- First Beta shape `p` recovered from skewness `γ₁` and excess kurtosis `γ₂`. -/
noncomputable def betaShapeP (γ₁ γ₂ : ℝ) : ℝ :=
  let s := betaShapeSumOfMoments γ₁ γ₂; let pq := betaShapeProdOfMoments γ₁ γ₂
  (s - (if 0 ≤ γ₁ then (1 : ℝ) else -1) * √(s ^ 2 - 4 * pq)) / 2

theorem betaShapeP_def (γ₁ γ₂ : ℝ) :
    betaShapeP γ₁ γ₂ = (betaShapeSumOfMoments γ₁ γ₂ - (if 0 ≤ γ₁ then (1 : ℝ) else -1) *
      √(betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂)) / 2 := rfl

/-- Second Beta shape `q` recovered from skewness `γ₁` and excess kurtosis `γ₂`. -/
noncomputable def betaShapeQ (γ₁ γ₂ : ℝ) : ℝ :=
  let s := betaShapeSumOfMoments γ₁ γ₂; let pq := betaShapeProdOfMoments γ₁ γ₂
  (s + (if 0 ≤ γ₁ then (1 : ℝ) else -1) * √(s ^ 2 - 4 * pq)) / 2

theorem betaShapeQ_def (γ₁ γ₂ : ℝ) :
    betaShapeQ γ₁ γ₂ = (betaShapeSumOfMoments γ₁ γ₂ + (if 0 ≤ γ₁ then (1 : ℝ) else -1) *
      √(betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂)) / 2 := rfl

/-- Support width `b - a` recovered from `σ`, `γ₁`, and `γ₂`. -/
noncomputable def betaSpanOfMoments (σ γ₁ γ₂ : ℝ) : ℝ :=
  let s := betaShapeSumOfMoments γ₁ γ₂
  σ * s * √(s + 1) / √(betaShapeProdOfMoments γ₁ γ₂)

theorem betaSpanOfMoments_def (σ γ₁ γ₂ : ℝ) :
    betaSpanOfMoments σ γ₁ γ₂ = σ * betaShapeSumOfMoments γ₁ γ₂ *
      √(betaShapeSumOfMoments γ₁ γ₂ + 1) / √(betaShapeProdOfMoments γ₁ γ₂) := rfl

/-- Lower support endpoint `a` recovered from `(μ, σ, γ₁, γ₂)`. -/
noncomputable def betaLowerOfMoments (μ σ γ₁ γ₂ : ℝ) : ℝ :=
  μ - betaSpanOfMoments σ γ₁ γ₂ * (betaShapeP γ₁ γ₂ / betaShapeSumOfMoments γ₁ γ₂)

theorem betaLowerOfMoments_def (μ σ γ₁ γ₂ : ℝ) :
    betaLowerOfMoments μ σ γ₁ γ₂ =
      μ - betaSpanOfMoments σ γ₁ γ₂ * (betaShapeP γ₁ γ₂ / betaShapeSumOfMoments γ₁ γ₂) := rfl

/-- Upper support endpoint `b` recovered from `(μ, σ, γ₁, γ₂)`. -/
noncomputable def betaUpperOfMoments (μ σ γ₁ γ₂ : ℝ) : ℝ :=
  betaLowerOfMoments μ σ γ₁ γ₂ + betaSpanOfMoments σ γ₁ γ₂

theorem betaUpperOfMoments_def (μ σ γ₁ γ₂ : ℝ) :
    betaUpperOfMoments μ σ γ₁ γ₂ =
      betaLowerOfMoments μ σ γ₁ γ₂ + betaSpanOfMoments σ γ₁ γ₂ := rfl

@[simp, grind =] theorem betaShapeP_add_betaShapeQ (γ₁ γ₂ : ℝ) :
    betaShapeP γ₁ γ₂ + betaShapeQ γ₁ γ₂ = betaShapeSumOfMoments γ₁ γ₂ := by
  simp only [betaShapeP_def, betaShapeQ_def]; ring

@[simp, grind =] theorem betaUpperOfMoments_sub_betaLowerOfMoments (μ σ γ₁ γ₂ : ℝ) :
    betaUpperOfMoments μ σ γ₁ γ₂ - betaLowerOfMoments μ σ γ₁ γ₂ =
      betaSpanOfMoments σ γ₁ γ₂ := by simp only [betaUpperOfMoments_def]; ring

section ForwardRoundTrip

variable {μ σ γ₁ γ₂ : ℝ}

/-- In the open Pearson Type I region, `betaShapeSumOfMoments γ₁ γ₂ > 0`. -/
theorem betaShapeSumOfMoments_pos (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    0 < betaShapeSumOfMoments γ₁ γ₂ := div_pos (by linarith) (by linarith)

/-- In the open Pearson Type I region, `betaShapeProdOfMoments γ₁ γ₂ > 0`. -/
theorem betaShapeProdOfMoments_pos (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    0 < betaShapeProdOfMoments γ₁ γ₂ := by
  have hs := betaShapeSumOfMoments_pos hlo hhi
  rw [betaShapeProdOfMoments_def]; exact div_pos (sq_pos_of_pos hs) (by positivity)

/-- Discriminant nonnegativity: `4 * pq ≤ s ^ 2` in the Pearson Type I region. -/
theorem four_mul_betaShapeProdOfMoments_le_sq (hlo : γ₁ ^ 2 - 2 < γ₂)
    (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    4 * betaShapeProdOfMoments γ₁ γ₂ ≤ betaShapeSumOfMoments γ₁ γ₂ ^ 2 := by
  have hs := betaShapeSumOfMoments_pos hlo hhi
  rw [betaShapeProdOfMoments_def]; set s := betaShapeSumOfMoments γ₁ γ₂
  have ht : 0 ≤ γ₁ ^ 2 * (s + 2) ^ 2 / (4 * (s + 1)) := by positivity
  rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 4 + _)]; nlinarith [sq_nonneg s]

private lemma betaShapeSum_sq_sub_four_mul_prod (hlo : γ₁ ^ 2 - 2 < γ₂)
    (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂ =
      betaShapeProdOfMoments γ₁ γ₂ * (γ₁ ^ 2 * (betaShapeSumOfMoments γ₁ γ₂ + 2) ^ 2 /
        (4 * (betaShapeSumOfMoments γ₁ γ₂ + 1))) := by
  have hs := betaShapeSumOfMoments_pos hlo hhi
  rw [betaShapeProdOfMoments_def]; field_simp; ring

private lemma sqrt_betaDisc_lt_sum (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    √(betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂) <
      betaShapeSumOfMoments γ₁ γ₂ := by
  rw [Real.sqrt_lt' (betaShapeSumOfMoments_pos hlo hhi)]
  linarith [betaShapeProdOfMoments_pos hlo hhi]

/-- The recovered shape parameters satisfy `p * q = betaShapeProdOfMoments γ₁ γ₂`. -/
theorem betaShapeP_mul_betaShapeQ (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    betaShapeP γ₁ γ₂ * betaShapeQ γ₁ γ₂ = betaShapeProdOfMoments γ₁ γ₂ := by
  have hdisc : 0 ≤ betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂ :=
    sub_nonneg.mpr (four_mul_betaShapeProdOfMoments_le_sq hlo hhi)
  rw [betaShapeP_def, betaShapeQ_def]
  by_cases h : 0 ≤ γ₁ <;>
    simp only [h, ↓reduceIte, one_mul, neg_mul, sub_neg_eq_add] <;>
    nlinarith [Real.sq_sqrt hdisc]

/-- Positivity of the recovered first shape parameter `p`. -/
theorem betaShapeP_pos (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    0 < betaShapeP γ₁ γ₂ := by
  rw [betaShapeP_def]
  split_ifs <;> linarith [sqrt_betaDisc_lt_sum hlo hhi,
    Real.sqrt_nonneg (betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂)]

/-- Positivity of the recovered second shape parameter `q`. -/
theorem betaShapeQ_pos (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    0 < betaShapeQ γ₁ γ₂ := by
  rw [betaShapeQ_def]
  split_ifs <;> linarith [sqrt_betaDisc_lt_sum hlo hhi,
    Real.sqrt_nonneg (betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂)]

/-- Positivity of the recovered support width `b - a`. -/
theorem betaSpanOfMoments_pos (hσ : 0 < σ) (hlo : γ₁ ^ 2 - 2 < γ₂)
    (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) : 0 < betaSpanOfMoments σ γ₁ γ₂ := by
  have hs := betaShapeSumOfMoments_pos hlo hhi
  have hpq := betaShapeProdOfMoments_pos hlo hhi
  rw [betaSpanOfMoments_def]; positivity

/-- Strict ordering `a < b` of the recovered support endpoints. -/
theorem betaLowerOfMoments_lt_betaUpperOfMoments (hσ : 0 < σ) (hlo : γ₁ ^ 2 - 2 < γ₂)
    (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    betaLowerOfMoments μ σ γ₁ γ₂ < betaUpperOfMoments μ σ γ₁ γ₂ := by
  rw [betaUpperOfMoments_def]; linarith [betaSpanOfMoments_pos hσ hlo hhi]

/-- Exact mean round-trip identity for the method-of-moments four-parameter Beta law. -/
theorem integral_id_fourParamBetaMeasure_of_moments (hlo : γ₁ ^ 2 - 2 < γ₂)
    (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    ∫ x, x ∂fourParamBetaMeasure (betaShapeP γ₁ γ₂) (betaShapeQ γ₁ γ₂)
      (betaLowerOfMoments μ σ γ₁ γ₂) (betaUpperOfMoments μ σ γ₁ γ₂) = μ := by
  rw [integral_id_fourParamBetaMeasure (betaShapeP_pos hlo hhi) (betaShapeQ_pos hlo hhi),
    betaUpperOfMoments_sub_betaLowerOfMoments, betaShapeP_add_betaShapeQ, betaLowerOfMoments_def]
  ring

/-- Exact variance round-trip identity for the method-of-moments four-parameter Beta law. -/
theorem variance_id_fourParamBetaMeasure_of_moments (hlo : γ₁ ^ 2 - 2 < γ₂)
    (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    variance id (fourParamBetaMeasure (betaShapeP γ₁ γ₂) (betaShapeQ γ₁ γ₂)
      (betaLowerOfMoments μ σ γ₁ γ₂) (betaUpperOfMoments μ σ γ₁ γ₂)) = σ ^ 2 := by
  have hs := betaShapeSumOfMoments_pos hlo hhi
  have hpq := betaShapeProdOfMoments_pos hlo hhi
  rw [variance_id_fourParamBetaMeasure (betaShapeP_pos hlo hhi) (betaShapeQ_pos hlo hhi),
    betaUpperOfMoments_sub_betaLowerOfMoments, betaShapeP_add_betaShapeQ,
    betaShapeP_mul_betaShapeQ hlo hhi, betaSpanOfMoments_def, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ betaShapeSumOfMoments γ₁ γ₂ + 1), Real.sq_sqrt hpq.le]
  field_simp

/-- Exact skewness round-trip identity: `betaSkewness` of recovered shapes equals `γ₁`. -/
theorem betaSkewness_of_moments (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    betaSkewness (betaShapeP γ₁ γ₂) (betaShapeQ γ₁ γ₂) = γ₁ := by
  have hs := betaShapeSumOfMoments_pos hlo hhi
  have hpq := betaShapeProdOfMoments_pos hlo hhi
  have hsqrt : √(betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂) =
      |γ₁| * (betaShapeSumOfMoments γ₁ γ₂ + 2) * √(betaShapeProdOfMoments γ₁ γ₂) /
        (2 * √(betaShapeSumOfMoments γ₁ γ₂ + 1)) := by
    rw [betaShapeSum_sq_sub_four_mul_prod hlo hhi, Real.sqrt_mul hpq.le,
      Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg γ₁), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (by positivity : 0 ≤ betaShapeSumOfMoments γ₁ γ₂ + 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [betaSkewness_def, betaShapeP_add_betaShapeQ, betaShapeP_mul_betaShapeQ hlo hhi,
    show betaShapeQ γ₁ γ₂ - betaShapeP γ₁ γ₂ = (if 0 ≤ γ₁ then (1 : ℝ) else -1) *
      √(betaShapeSumOfMoments γ₁ γ₂ ^ 2 - 4 * betaShapeProdOfMoments γ₁ γ₂) by
      simp only [betaShapeP_def, betaShapeQ_def]; ring, hsqrt]
  by_cases hγ : 0 ≤ γ₁
  · simp only [hγ, ↓reduceIte, one_mul, abs_of_nonneg hγ]; field_simp
  · simp only [hγ, ↓reduceIte, abs_of_neg (lt_of_not_ge hγ)]; field_simp

/-- Exact excess kurtosis round-trip identity: `betaExcessKurtosis` of recovered shapes equals
`γ₂`. -/
theorem betaExcessKurtosis_of_moments (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    betaExcessKurtosis (betaShapeP γ₁ γ₂) (betaShapeQ γ₁ γ₂) = γ₂ := by
  set p := betaShapeP γ₁ γ₂; set q := betaShapeQ γ₁ γ₂
  have hp : 0 < p := betaShapeP_pos hlo hhi
  have hq : 0 < q := betaShapeQ_pos hlo hhi
  have hratio : 6 * (betaExcessKurtosis p q - γ₁ ^ 2 + 2) =
      (p + q) * (3 * γ₁ ^ 2 - 2 * betaExcessKurtosis p q) := by
    rw [← betaSkewness_of_moments hlo hhi, betaExcessKurtosis_sub_betaSkewness_sq_add_two hp hq,
      three_mul_betaSkewness_sq_sub_two_mul_betaExcessKurtosis hp hq]; field_simp; ring
  have hcross : 6 * (betaExcessKurtosis p q - γ₁ ^ 2 + 2) * (3 * γ₁ ^ 2 - 2 * γ₂) =
      6 * (γ₂ - γ₁ ^ 2 + 2) * (3 * γ₁ ^ 2 - 2 * betaExcessKurtosis p q) := by
    rw [hratio, show p + q = 6 * (γ₂ - γ₁ ^ 2 + 2) / (3 * γ₁ ^ 2 - 2 * γ₂) by
      rw [betaShapeP_add_betaShapeQ, betaShapeSumOfMoments_def],
      mul_right_comm, div_mul_cancel₀ _ (by linarith : 3 * γ₁ ^ 2 - 2 * γ₂ ≠ 0)]
  have hfac : (betaExcessKurtosis p q - γ₂) * (γ₁ ^ 2 + 4) = 0 := by nlinarith [hcross]
  exact (mul_eq_zero.mp hfac).elim sub_eq_zero.mp (fun h ↦ absurd h (by positivity))

/-- Standardized 3rd central moment round-trip for the method-of-moments Beta law. -/
theorem centralMoment_three_div_sqrt_variance_cube_of_moments (hσ : 0 < σ)
    (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    let ν := fourParamBetaMeasure (betaShapeP γ₁ γ₂) (betaShapeQ γ₁ γ₂)
      (betaLowerOfMoments μ σ γ₁ γ₂) (betaUpperOfMoments μ σ γ₁ γ₂)
    centralMoment id 3 ν / (√(variance id ν)) ^ 3 = γ₁ := by
  dsimp only; rw [centralMoment_three_div_sqrt_variance_cube_fourParamBetaMeasure
    (betaShapeP_pos hlo hhi) (betaShapeQ_pos hlo hhi)
    (betaLowerOfMoments_lt_betaUpperOfMoments hσ hlo hhi), betaSkewness_of_moments hlo hhi]

/-- Excess 4th central moment round-trip for the method-of-moments Beta law. -/
theorem centralMoment_four_div_variance_sq_sub_three_of_moments (hσ : 0 < σ)
    (hlo : γ₁ ^ 2 - 2 < γ₂) (hhi : γ₂ < (3 / 2) * γ₁ ^ 2) :
    let ν := fourParamBetaMeasure (betaShapeP γ₁ γ₂) (betaShapeQ γ₁ γ₂)
      (betaLowerOfMoments μ σ γ₁ γ₂) (betaUpperOfMoments μ σ γ₁ γ₂)
    centralMoment id 4 ν / (variance id ν) ^ 2 - 3 = γ₂ := by
  dsimp only; rw [centralMoment_four_div_variance_sq_sub_three_fourParamBetaMeasure
    (betaShapeP_pos hlo hhi) (betaShapeQ_pos hlo hhi)
    (betaLowerOfMoments_lt_betaUpperOfMoments hσ hlo hhi).ne, betaExcessKurtosis_of_moments hlo hhi]

end ForwardRoundTrip

section InverseRoundTrip

variable {p q : ℝ}

/-- Inverse round-trip: `betaShapeSumOfMoments` recovers `p + q` from `(γ₁, γ₂)`. -/
theorem betaShapeSumOfMoments_betaSkewness_betaExcessKurtosis (hp : 0 < p) (hq : 0 < q) :
    betaShapeSumOfMoments (betaSkewness p q) (betaExcessKurtosis p q) = p + q := by
  rw [betaShapeSumOfMoments_def, betaExcessKurtosis_sub_betaSkewness_sq_add_two hp hq,
    three_mul_betaSkewness_sq_sub_two_mul_betaExcessKurtosis hp hq]
  field_simp; ring

/-- Inverse round-trip: `betaShapeProdOfMoments` recovers `p * q` from `(γ₁, γ₂)`. -/
theorem betaShapeProdOfMoments_betaSkewness_betaExcessKurtosis (hp : 0 < p) (hq : 0 < q) :
    betaShapeProdOfMoments (betaSkewness p q) (betaExcessKurtosis p q) = p * q := by
  rw [betaShapeProdOfMoments_def, betaShapeSumOfMoments_betaSkewness_betaExcessKurtosis hp hq,
    betaSkewness_sq hp hq]
  field_simp; ring

/-- Inverse round-trip: `betaShapeP` recovers `p` from `(γ₁, γ₂)`. -/
theorem betaShapeP_betaSkewness_betaExcessKurtosis (hp : 0 < p) (hq : 0 < q) :
    betaShapeP (betaSkewness p q) (betaExcessKurtosis p q) = p := by
  rw [betaShapeP_def, betaShapeSumOfMoments_betaSkewness_betaExcessKurtosis hp hq,
    betaShapeProdOfMoments_betaSkewness_betaExcessKurtosis hp hq,
    show (p + q) ^ 2 - 4 * (p * q) = (q - p) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hskew_nonneg : 0 ≤ betaSkewness p q ↔ p ≤ q := by
    rw [betaSkewness_def, le_div_iff₀ (by positivity : 0 < (p + q + 2) * √(p * q)), zero_mul]
    have hf : 0 < √(p + q + 1) := by positivity
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  by_cases hpq : p ≤ q
  · rw [ite_eq_left (hskew_nonneg.mpr hpq), one_mul, abs_of_nonneg (sub_nonneg.mpr hpq)]; ring
  · rw [ite_eq_right (mt hskew_nonneg.mp hpq), abs_of_neg (sub_neg.mpr (lt_of_not_ge hpq))]; ring

/-- Inverse round-trip: `betaShapeQ` recovers `q` from `(γ₁, γ₂)`. -/
theorem betaShapeQ_betaSkewness_betaExcessKurtosis (hp : 0 < p) (hq : 0 < q) :
    betaShapeQ (betaSkewness p q) (betaExcessKurtosis p q) = q := by
  have hsum := betaShapeP_add_betaShapeQ (betaSkewness p q) (betaExcessKurtosis p q)
  rw [betaShapeP_betaSkewness_betaExcessKurtosis hp hq,
    betaShapeSumOfMoments_betaSkewness_betaExcessKurtosis hp hq] at hsum; linarith

end InverseRoundTrip

/-- Positive non-vacuity witness on HTA/6376 data: `(133/1000, 28/1000, 1, 1/2)`. -/
theorem exists_fourParamBetaMeasure_witness_hta :
    ∃ p q a b : ℝ, 0 < p ∧ 0 < q ∧ a < b ∧
      (∫ x, x ∂fourParamBetaMeasure p q a b) = 133 / 1000 ∧
      variance id (fourParamBetaMeasure p q a b) = (28 / 1000 : ℝ) ^ 2 ∧
      betaSkewness p q = 1 ∧ betaExcessKurtosis p q = 1 / 2 := by
  have hlo : (1 : ℝ) ^ 2 - 2 < 1 / 2 := by norm_num
  have hhi : (1 / 2 : ℝ) < (3 / 2) * (1 : ℝ) ^ 2 := by norm_num
  exact ⟨_, _, _, _, betaShapeP_pos hlo hhi, betaShapeQ_pos hlo hhi,
    betaLowerOfMoments_lt_betaUpperOfMoments (by norm_num : (0 : ℝ) < 28 / 1000) hlo hhi,
    integral_id_fourParamBetaMeasure_of_moments hlo hhi,
    variance_id_fourParamBetaMeasure_of_moments hlo hhi,
    betaSkewness_of_moments hlo hhi, betaExcessKurtosis_of_moments hlo hhi⟩

/-- Boundary witness: Gaussian `(0, 0)` is unattainable by any Beta law with positive shapes. -/
theorem not_exists_beta_zero_skewness_zero_excessKurtosis :
    ¬ ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ betaSkewness p q = 0 ∧ betaExcessKurtosis p q = 0 := by
  rintro ⟨p, q, hp, hq, h1, h2⟩
  nlinarith [betaExcessKurtosis_lt_three_halves_mul_betaSkewness_sq hp hq]

/-- Boundary witness: Rademacher `(0, -2)` is unattainable by any Beta law with positive shapes. -/
theorem not_exists_beta_zero_skewness_neg_two_excessKurtosis :
    ¬ ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ betaSkewness p q = 0 ∧ betaExcessKurtosis p q = -2 := by
  rintro ⟨p, q, hp, hq, h1, h2⟩
  nlinarith [betaSkewness_sq_sub_two_lt_betaExcessKurtosis hp hq]

end MethodOfMoments

/-! ### Squared-exponential covariance kernel and truncated Karhunen–Loève expansion -/

section SqExpAndKL

/-- Squared-exponential covariance kernel `K_ℓ(x₁, x₂) = exp (-(x₁ - x₂) ^ 2 / (2 * ℓ ^ 2))`. -/
noncomputable def sqExpCov (ℓ x₁ x₂ : ℝ) : ℝ := Real.exp (-(x₁ - x₂) ^ 2 / (2 * ℓ ^ 2))

theorem sqExpCov_def (ℓ x₁ x₂ : ℝ) :
    sqExpCov ℓ x₁ x₂ = Real.exp (-(x₁ - x₂) ^ 2 / (2 * ℓ ^ 2)) := rfl

theorem sqExpCov_symm (ℓ x₁ x₂ : ℝ) : sqExpCov ℓ x₁ x₂ = sqExpCov ℓ x₂ x₁ := by
  simp only [sqExpCov_def]; congr 1; ring

theorem sqExpCov_pos (ℓ x₁ x₂ : ℝ) : 0 < sqExpCov ℓ x₁ x₂ := Real.exp_pos _

theorem sqExpCov_le_one (ℓ x₁ x₂ : ℝ) : sqExpCov ℓ x₁ x₂ ≤ 1 := by
  rw [sqExpCov_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

@[simp, grind =] theorem sqExpCov_self (ℓ x : ℝ) : sqExpCov ℓ x x = 1 := by simp [sqExpCov_def]

@[simp, grind =] theorem sqExpCov_add_right (ℓ x₁ x₂ h : ℝ) :
    sqExpCov ℓ (x₁ + h) (x₂ + h) = sqExpCov ℓ x₁ x₂ := by
  simp only [sqExpCov_def, add_sub_add_right_eq_sub]

/-- For nonzero correlation length `ℓ`, `sqExpCov ℓ x₁ x₂ = 1` iff `x₁ = x₂`. -/
theorem sqExpCov_eq_one_iff {ℓ x₁ x₂ : ℝ} (hℓ : ℓ ≠ 0) : sqExpCov ℓ x₁ x₂ = 1 ↔ x₁ = x₂ := by
  rw [sqExpCov_def, Real.exp_eq_one_iff, div_eq_zero_iff]
  have hden : 2 * ℓ ^ 2 ≠ 0 := by positivity
  simp only [hden, or_false, neg_eq_zero, sq_eq_zero_iff, sub_eq_zero]

/-- Weak radial decay of `sqExpCov` in the separation `|x₁ - x₂|`. -/
theorem sqExpCov_le_sqExpCov_of_abs_le {ℓ x₁ x₂ y₁ y₂ : ℝ} (h : |x₁ - x₂| ≤ |y₁ - y₂|) :
    sqExpCov ℓ y₁ y₂ ≤ sqExpCov ℓ x₁ x₂ := by
  rw [sqExpCov_def, sqExpCov_def, Real.exp_le_exp]
  have hsq : (x₁ - x₂) ^ 2 ≤ (y₁ - y₂) ^ 2 := by
    rw [← sq_abs (x₁ - x₂), ← sq_abs (y₁ - y₂)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)

/-- Strict radial decay of `sqExpCov` when `ℓ ≠ 0`. -/
theorem sqExpCov_lt_sqExpCov_of_abs_lt {ℓ x₁ x₂ y₁ y₂ : ℝ} (hℓ : ℓ ≠ 0)
    (h : |x₁ - x₂| < |y₁ - y₂|) : sqExpCov ℓ y₁ y₂ < sqExpCov ℓ x₁ x₂ := by
  rw [sqExpCov_def, sqExpCov_def, Real.exp_lt_exp]
  have hsq : (x₁ - x₂) ^ 2 < (y₁ - y₂) ^ 2 := by
    rw [← sq_abs (x₁ - x₂), ← sq_abs (y₁ - y₂)]
    exact sq_lt_sq' (by linarith [abs_nonneg (x₁ - x₂), abs_nonneg (y₁ - y₂)]) h
  exact div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)

/-- Joint continuity of `sqExpCov ℓ` on `ℝ × ℝ`. -/
theorem continuous_sqExpCov (ℓ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ sqExpCov ℓ p.1 p.2) := by
  simp only [sqExpCov_def]; fun_prop

section KL

variable {N : ℕ}

/-- Truncated `N`-term Karhunen–Loève expansion `∑ n, √(lam n) * φ n x * y n`. -/
noncomputable def truncatedKL (lam : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (x : ℝ)
    (y : Fin N → ℝ) : ℝ := ∑ n, √(lam n) * φ n x * y n

theorem truncatedKL_def (lam : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (x : ℝ) (y : Fin N → ℝ) :
    truncatedKL lam φ x y = ∑ n, √(lam n) * φ n x * y n := rfl

@[simp, grind =] theorem truncatedKL_zero (lam : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (x : ℝ) :
    truncatedKL lam φ x 0 = 0 := by simp [truncatedKL_def]

@[simp] theorem truncatedKL_add (lam : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (x : ℝ) (y z : Fin N → ℝ) :
    truncatedKL lam φ x (y + z) = truncatedKL lam φ x y + truncatedKL lam φ x z := by
  simp only [truncatedKL_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem truncatedKL_smul (lam : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (x : ℝ) (c : ℝ)
    (y : Fin N → ℝ) : truncatedKL lam φ x (c • y) = c * truncatedKL lam φ x y := by
  simp only [truncatedKL_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Variance retention ratio `(∑ n, lam n) / totalVar` of a truncated KL expansion. -/
noncomputable def klVarianceRetention (totalVar : ℝ) (lam : Fin N → ℝ) : ℝ :=
  (∑ n, lam n) / totalVar

theorem klVarianceRetention_def (totalVar : ℝ) (lam : Fin N → ℝ) :
    klVarianceRetention totalVar lam = (∑ n, lam n) / totalVar := rfl

/-- Standard-deviation retention ratio `√(klVarianceRetention totalVar lam)`. -/
noncomputable def klStdDevRetention (totalVar : ℝ) (lam : Fin N → ℝ) : ℝ :=
  √(klVarianceRetention totalVar lam)

theorem klStdDevRetention_def (totalVar : ℝ) (lam : Fin N → ℝ) :
    klStdDevRetention totalVar lam = √(klVarianceRetention totalVar lam) := rfl

theorem klVarianceRetention_nonneg {totalVar : ℝ} {lam : Fin N → ℝ} (ht : 0 ≤ totalVar)
    (hlam : ∀ n, 0 ≤ lam n) : 0 ≤ klVarianceRetention totalVar lam :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ hlam n) ht

theorem klStdDevRetention_sq {totalVar : ℝ} {lam : Fin N → ℝ} (ht : 0 ≤ totalVar)
    (hlam : ∀ n, 0 ≤ lam n) :
    klStdDevRetention totalVar lam ^ 2 = klVarianceRetention totalVar lam :=
  Real.sq_sqrt (klVarianceRetention_nonneg ht hlam)

/-- Guarded threshold equivalence between standard-deviation retention and variance retention. -/
theorem le_klStdDevRetention_iff {totalVar θ : ℝ} {lam : Fin N → ℝ} (ht : 0 < totalVar)
    (hlam : ∀ n, 0 ≤ lam n) (hθ : 0 ≤ θ) :
    θ ≤ klStdDevRetention totalVar lam ↔ θ ^ 2 ≤ klVarianceRetention totalVar lam := by
  rw [klStdDevRetention_def, Real.le_sqrt hθ (klVarianceRetention_nonneg ht.le hlam)]

theorem klVarianceRetention_mono {totalVar : ℝ} {lam₁ lam₂ : Fin N → ℝ} (ht : 0 ≤ totalVar)
    (hle : ∀ n, lam₁ n ≤ lam₂ n) :
    klVarianceRetention totalVar lam₁ ≤ klVarianceRetention totalVar lam₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ hle n) ht

theorem klStdDevRetention_mono {totalVar : ℝ} {lam₁ lam₂ : Fin N → ℝ} (ht : 0 ≤ totalVar)
    (hle : ∀ n, lam₁ n ≤ lam₂ n) :
    klStdDevRetention totalVar lam₁ ≤ klStdDevRetention totalVar lam₂ :=
  Real.sqrt_le_sqrt (klVarianceRetention_mono ht hle)

end KL

end SqExpAndKL

/-! ### Nataf / Gaussian-to-non-Gaussian translation fields -/

section NatafTranslation

variable {ι Ω : Type*}

private lemma cdf_stdGauss_mem_Ioo (z : ℝ) : cdf (gaussianReal 0 1) z ∈ Ioo (0 : ℝ) 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z⟩

/-- General marginal translation field `x, ω ↦ ΨInv (Φ (G x ω))`. -/
def translationField (ΨInv Φ : ℝ → ℝ) (G : ι → Ω → ℝ) (x : ι) (ω : Ω) : ℝ := ΨInv (Φ (G x ω))

theorem translationField_def (ΨInv Φ : ℝ → ℝ) (G : ι → Ω → ℝ) (x : ι) (ω : Ω) :
    translationField ΨInv Φ G x ω = ΨInv (Φ (G x ω)) := rfl

/-- Order preservation of `translationField` when both marginal transforms are monotone. -/
theorem translationField_mono {ΨInv Φ : ℝ → ℝ} (hΨ : Monotone ΨInv) (hΦ : Monotone Φ)
    (G : ι → Ω → ℝ) (x : ι) {ω₁ ω₂ : Ω} (h : G x ω₁ ≤ G x ω₂) :
    translationField ΨInv Φ G x ω₁ ≤ translationField ΨInv Φ G x ω₂ := hΨ (hΦ h)

/-- Canonical Nataf translation field pushing `G` through the standard Gaussian CDF and the
target lower quantile `ν.quantile`. -/
noncomputable def natafTranslation (ν : Measure ℝ) (G : ι → Ω → ℝ) (x : ι) (ω : Ω) : ℝ :=
  ν.quantile (cdf (gaussianReal 0 1) (G x ω))

theorem natafTranslation_def (ν : Measure ℝ) (G : ι → Ω → ℝ) (x : ι) (ω : Ω) :
    natafTranslation ν G x ω = ν.quantile (cdf (gaussianReal 0 1) (G x ω)) := rfl

/-- Pointwise monotonicity of `natafTranslation` in `G x`. -/
theorem natafTranslation_mono (ν : Measure ℝ) (G : ι → Ω → ℝ) (x : ι) {ω₁ ω₂ : Ω}
    (h : G x ω₁ ≤ G x ω₂) : natafTranslation ν G x ω₁ ≤ natafTranslation ν G x ω₂ :=
  Measure.monotoneOn_quantile ν (cdf_stdGauss_mem_Ioo _) (cdf_stdGauss_mem_Ioo _)
    ((cdf (gaussianReal 0 1)).mono h)

/-- Deterministic range: for any probability measure `ν` carried a.e. by an order-connected set `s`,
`natafTranslation ν G x ω ∈ s` for every `ω`. -/
theorem natafTranslation_mem_of_ae_mem {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : Set ℝ}
    (hs : s.OrdConnected) (hνs : ∀ᵐ y ∂ν, y ∈ s) (G : ι → Ω → ℝ) (x : ι) (ω : Ω) :
    natafTranslation ν G x ω ∈ s :=
  hs.quantile_mem hνs (cdf_stdGauss_mem_Ioo _).1 (cdf_stdGauss_mem_Ioo _).2

/-- Closed-form pointwise formula for the four-parameter Beta Nataf translation field. -/
theorem natafTranslation_fourParamBetaMeasure_eq {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) (G : ι → Ω → ℝ) (x : ι) (ω : Ω) :
    natafTranslation (fourParamBetaMeasure p q a b) G x ω =
      a + (b - a) * TauCeti.inverseRegularizedIncompleteBeta p q
        (cdf (gaussianReal 0 1) (G x ω)) :=
  quantile_fourParamBetaMeasure hp hq hab (cdf_stdGauss_mem_Ioo _)

/-- Every realization of the four-parameter Beta Nataf field lies strictly inside `(a, b)`. -/
theorem natafTranslation_fourParamBetaMeasure_mem_Ioo {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) (G : ι → Ω → ℝ) (x : ι) (ω : Ω) :
    natafTranslation (fourParamBetaMeasure p q a b) G x ω ∈ Ioo a b := by
  have ht := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo hp hq
    (cdf_stdGauss_mem_Ioo (G x ω)).1 (cdf_stdGauss_mem_Ioo (G x ω)).2
  rw [natafTranslation_fourParamBetaMeasure_eq hp hq hab]
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- Every realization of the four-parameter Beta Nataf field lies in `[a, b]` for `a ≤ b`. -/
theorem natafTranslation_fourParamBetaMeasure_mem_Icc {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a ≤ b) (G : ι → Ω → ℝ) (x : ι) (ω : Ω) :
    natafTranslation (fourParamBetaMeasure p q a b) G x ω ∈ Icc a b := by
  have _ : IsProbabilityMeasure (fourParamBetaMeasure p q a b) :=
    isProbabilityMeasure_fourParamBetaMeasure hp hq a b
  exact natafTranslation_mem_of_ae_mem ordConnected_Icc (ae_mem_Icc_fourParamBetaMeasure hab) G x ω

section NatafLaw

variable [MeasurableSpace Ω] {P : Measure Ω} {G : ι → Ω → ℝ} {x : ι}

/-- `natafTranslation` is `AEMeasurable` whenever `G x` is `AEMeasurable`. -/
theorem aemeasurable_natafTranslation (ν : Measure ℝ) (hG : AEMeasurable (G x) P) :
    AEMeasurable (natafTranslation ν G x) P :=
  ((Measure.measurable_quantile ν).comp (cdf (gaussianReal 0 1)).mono.measurable).comp_aemeasurable
    hG

/-- **Exact pushforward law of the Nataf translation field.** If `G x` is a.e. measurable with
pushforward law `gaussianReal 0 1`, then `P.map (natafTranslation ν G x) = ν`. -/
theorem map_natafTranslation {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hG_meas : AEMeasurable (G x) P) (hG_law : P.map (G x) = gaussianReal 0 1) :
    P.map (natafTranslation ν G x) = ν := by
  have hΦ : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  have hQ : Measurable ν.quantile := Measure.measurable_quantile ν
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  change P.map (ν.quantile ∘ (cdf (gaussianReal 0 1) ∘ G x)) = ν
  rw [← AEMeasurable.map_map_of_aemeasurable hQ.aemeasurable (hΦ.comp_aemeasurable hG_meas),
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hG_meas, hG_law,
    Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1),
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc, Measure.map_quantile_volume_Ioo ν]

/-- `HasLaw` form of the exact Nataf pushforward theorem. -/
theorem hasLaw_natafTranslation {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hG : HasLaw (G x) (gaussianReal 0 1) P) : HasLaw (natafTranslation ν G x) ν P where
  aemeasurable := aemeasurable_natafTranslation ν hG.aemeasurable
  map_eq := map_natafTranslation hG.aemeasurable hG.map_eq

private lemma centralMoment_eq_of_map_eq {X : Ω → ℝ} {ν : Measure ℝ} (hX : AEMeasurable X P)
    (hmap : P.map X = ν) (n : ℕ) : centralMoment X n P = centralMoment id n ν := by
  have hmean : ∫ ω, X ω ∂P = ∫ y, y ∂ν := by
    rw [← hmap]; exact (integral_map (f := fun y : ℝ ↦ y) hX aestronglyMeasurable_id).symm
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq, ← hmean]
  rw [← hmap]; exact (integral_map (f := fun y : ℝ ↦ (y - ∫ ω, X ω ∂P) ^ n) hX (by fun_prop)).symm

section BetaNataf

variable {p q a b : ℝ}

/-- Exact marginal law of the four-parameter Beta Nataf translation field. -/
theorem map_natafTranslation_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ)
    (hG_meas : AEMeasurable (G x) P) (hG_law : P.map (G x) = gaussianReal 0 1) :
    P.map (natafTranslation (fourParamBetaMeasure p q a b) G x) = fourParamBetaMeasure p q a b :=
  have _ := isProbabilityMeasure_fourParamBetaMeasure hp hq a b
  map_natafTranslation hG_meas hG_law

/-- `HasLaw` form of `map_natafTranslation_fourParamBetaMeasure`. -/
theorem hasLaw_natafTranslation_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ)
    (hG : HasLaw (G x) (gaussianReal 0 1) P) :
    HasLaw (natafTranslation (fourParamBetaMeasure p q a b) G x)
      (fourParamBetaMeasure p q a b) P :=
  have _ := isProbabilityMeasure_fourParamBetaMeasure hp hq a b
  hasLaw_natafTranslation hG

/-- Spatially stationary mean of the four-parameter Beta Nataf field (independent of `x`). -/
theorem integral_natafTranslation_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ)
    (hG_meas : AEMeasurable (G x) P) (hG_law : P.map (G x) = gaussianReal 0 1) :
    ∫ ω, natafTranslation (fourParamBetaMeasure p q a b) G x ω ∂P =
      a + (b - a) * (p / (p + q)) :=
  (integral_map (f := fun y : ℝ ↦ y) (aemeasurable_natafTranslation _ hG_meas)
    aestronglyMeasurable_id).symm.trans (by
      rw [map_natafTranslation_fourParamBetaMeasure hp hq a b hG_meas hG_law,
        integral_id_fourParamBetaMeasure hp hq a b])

/-- Spatially stationary variance of the four-parameter Beta Nataf field (independent of `x`). -/
theorem variance_natafTranslation_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ)
    (hG_meas : AEMeasurable (G x) P) (hG_law : P.map (G x) = gaussianReal 0 1) :
    variance (natafTranslation (fourParamBetaMeasure p q a b) G x) P =
      (b - a) ^ 2 * (p * q / ((p + q) ^ 2 * (p + q + 1))) := by
  rw [← variance_id_map (aemeasurable_natafTranslation _ hG_meas),
    map_natafTranslation_fourParamBetaMeasure hp hq a b hG_meas hG_law,
    variance_id_fourParamBetaMeasure hp hq a b]

/-- Spatially stationary `n`-th central moment of the four-parameter Beta Nataf field. -/
theorem centralMoment_natafTranslation_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (a b : ℝ)
    (n : ℕ) (hG_meas : AEMeasurable (G x) P) (hG_law : P.map (G x) = gaussianReal 0 1) :
    centralMoment (natafTranslation (fourParamBetaMeasure p q a b) G x) n P =
      (b - a) ^ n * centralMoment id n (betaMeasure p q) := by
  rw [centralMoment_eq_of_map_eq (aemeasurable_natafTranslation _ hG_meas)
    (map_natafTranslation_fourParamBetaMeasure hp hq a b hG_meas hG_law) n,
    centralMoment_id_fourParamBetaMeasure hp hq a b n]

/-- Spatially stationary skewness of the four-parameter Beta Nataf field. -/
theorem skewness_natafTranslation_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q) (hab : a < b)
    (hG_meas : AEMeasurable (G x) P) (hG_law : P.map (G x) = gaussianReal 0 1) :
    centralMoment (natafTranslation (fourParamBetaMeasure p q a b) G x) 3 P /
        (√(variance (natafTranslation (fourParamBetaMeasure p q a b) G x) P)) ^ 3 =
      betaSkewness p q := by
  have hmeas := aemeasurable_natafTranslation (fourParamBetaMeasure p q a b) hG_meas
  have hmap := map_natafTranslation_fourParamBetaMeasure hp hq a b hG_meas hG_law
  rw [centralMoment_eq_of_map_eq hmeas hmap 3, ← variance_id_map hmeas, hmap]
  exact centralMoment_three_div_sqrt_variance_cube_fourParamBetaMeasure hp hq hab

/-- Spatially stationary excess kurtosis of the four-parameter Beta Nataf field. -/
theorem excessKurtosis_natafTranslation_fourParamBetaMeasure (hp : 0 < p) (hq : 0 < q)
    (hab : a ≠ b) (hG_meas : AEMeasurable (G x) P) (hG_law : P.map (G x) = gaussianReal 0 1) :
    centralMoment (natafTranslation (fourParamBetaMeasure p q a b) G x) 4 P /
        (variance (natafTranslation (fourParamBetaMeasure p q a b) G x) P) ^ 2 - 3 =
      betaExcessKurtosis p q := by
  have hmeas := aemeasurable_natafTranslation (fourParamBetaMeasure p q a b) hG_meas
  have hmap := map_natafTranslation_fourParamBetaMeasure hp hq a b hG_meas hG_law
  rw [centralMoment_eq_of_map_eq hmeas hmap 4, ← variance_id_map hmeas, hmap]
  exact centralMoment_four_div_variance_sq_sub_three_fourParamBetaMeasure hp hq hab

end BetaNataf

end NatafLaw

/-- Non-vacuity witness on `(ℝ, gaussianReal 0 1)`: a stationary Gaussian field whose Nataf
translation has exact `fourParamBetaMeasure p q a b` marginal law and strict range `(a, b)`. -/
theorem exists_natafTranslation_fourParamBetaMeasure_witness {p q a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hab : a < b) :
    ∃ G : ℝ → ℝ → ℝ, ∀ x : ℝ,
      HasLaw (natafTranslation (fourParamBetaMeasure p q a b) G x)
        (fourParamBetaMeasure p q a b) (gaussianReal 0 1) ∧
      (∀ ω : ℝ, natafTranslation (fourParamBetaMeasure p q a b) G x ω ∈ Ioo a b) :=
  ⟨fun _ ω ↦ ω, fun x ↦ ⟨hasLaw_natafTranslation_fourParamBetaMeasure hp hq a b
    ⟨measurable_id.aemeasurable, Measure.map_id⟩,
    fun ω ↦ natafTranslation_fourParamBetaMeasure_mem_Ioo hp hq hab _ x ω⟩⟩

end NatafTranslation

end ProbabilityTheory
