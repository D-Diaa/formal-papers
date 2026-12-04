/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.BernoulliConvolution.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dyadic Uniform Law, Convolution Factorizations, and Silver-Ratio Trapezoidal Density

This module establishes the explicit harmonic-analytic, measure-theoretic, and moment structures of
infinite symmetric Bernoulli convolutions `ProbabilityTheory.bernoulliConvMeasure` at the dyadic
critical parameter `lam = 2`, dyadic powers `lam = 2 ^ k`, and the supercritical silver-ratio
parameter `lam = Real.sqrt 2`:

1. **Viète sinc/sinh infinite products, dyadic uniform law, and moments**:
   evaluation of `charFun (bernoulliConvMeasure 2)` as `sin t / t` and
   `mgf id (bernoulliConvMeasure 2)` as `sinh t / t`, identification of `bernoulliConvMeasure 2`
   with normalized Lebesgue measure on `[-1, 1]`, `(-1, 1]`, and `(-1, 1)`
   (`MeasureTheory.pdf.IsUniform`), and exact even and odd polynomial moments.
2. **Dyadic block factorizations and recursive scaled measure convolutions**:
   `k`-adic characteristic product identities for `bernoulliConvMeasure (2 ^ k)`, uniform law of
   weighted sums `∑ j : Fin k, 2 ^ j.1 * S j ω`, the recursive convolution family
   `ProbabilityTheory.dyadicScaledConv`, and explicit convolution identities at `lam = 4` and
   `lam = 8`.
3. **Trapezoidal Lebesgue density and exact even moments at `Real.sqrt 2`**:
   definition and regularity of `ProbabilityTheory.silverBernoulliDensity`, realization of
   `bernoulliConvMeasure (Real.sqrt 2)` as `volume.withDensity` of `silverBernoulliDensity`,
   absolute continuity, characteristic-function decay at infinity, `HasPDF`/`pdf` bridges, and
   closed-form even moments expressed in powers of the silver ratio `Real.sqrt 2 + 1`.

## Main declarations

* `ProbabilityTheory.hasProd_cos_div_two_pow`, `ProbabilityTheory.hasProd_cosh_div_two_pow`,
  `ProbabilityTheory.charFun_bernoulliConvMeasure_two`,
  `ProbabilityTheory.mgf_id_bernoulliConvMeasure_two`.
* `ProbabilityTheory.bernoulliConvMeasure_two_eq_smul_restrict_Icc`,
  `ProbabilityTheory.bernoulliConvMeasure_two_eq_cond_Icc`,
  `ProbabilityTheory.bernoulliConvMeasure_two_eq_cond_Ioc`,
  `ProbabilityTheory.bernoulliConvMeasure_two_eq_cond_Ioo`,
  `ProbabilityTheory.HasLaw.isUniform_Icc_of_bernoulliConvMeasure_two`,
  `ProbabilityTheory.HasLaw.isUniform_Ioo_of_bernoulliConvMeasure_two`,
  `ProbabilityTheory.integral_pow_even_bernoulliConvMeasure_two`,
  `ProbabilityTheory.integral_pow_odd_bernoulliConvMeasure_two`.
* `ProbabilityTheory.prod_charFun_bernoulliConvMeasure_two_pow`,
  `ProbabilityTheory.hasLaw_sum_two_pow_bernoulliConvMeasure`,
  `ProbabilityTheory.dyadicScaledConv`,
  `ProbabilityTheory.dyadicScaledConv_two_pow`,
  `ProbabilityTheory.bernoulliConvMeasure_four_conv`,
  `ProbabilityTheory.bernoulliConvMeasure_eight_conv`.
* `ProbabilityTheory.silverBernoulliDensity`,
  `ProbabilityTheory.continuous_silverBernoulliDensity`,
  `ProbabilityTheory.integrable_silverBernoulliDensity`,
  `ProbabilityTheory.integral_silverBernoulliDensity_eq_one`,
  `ProbabilityTheory.bernoulliConvMeasure_sqrt_two_eq_withDensity`,
  `ProbabilityTheory.absolutelyContinuous_bernoulliConvMeasure_sqrt_two`,
  `ProbabilityTheory.tendsto_charFun_bernoulliConvMeasure_sqrt_two_atTop`,
  `ProbabilityTheory.HasLaw.hasPDF_of_bernoulliConvMeasure_sqrt_two`,
  `ProbabilityTheory.HasLaw.pdf_ae_eq_silverBernoulliDensity`,
  `ProbabilityTheory.integral_pow_even_bernoulliConvMeasure_sqrt_two`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Viète Sinc/Sinh Products, Dyadic Uniform Law, and Moments -/

section DyadicUniform

private lemma tendsto_div_two_pow_zero (t : ℝ) :
    Tendsto (fun N : ℕ ↦ t / (2 : ℝ) ^ N) atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ ↦ ((2 : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  simpa [div_eq_mul_inv, inv_pow] using hpow.const_mul t

private lemma sinc_eq_mul_prod_cos_div_two_pow (t : ℝ) (N : ℕ) :
    Real.sinc t =
      Real.sinc (t / (2 : ℝ) ^ N) *
        ∏ n ∈ Finset.range N, Real.cos (t / (2 : ℝ) ^ (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.prod_range_succ, mul_comm (∏ x ∈ Finset.range N, _), ← mul_assoc]
    congr 1
    by_cases ht : t = 0
    · simp [ht]
    · have hN : t / (2 : ℝ) ^ N ≠ 0 := div_ne_zero ht (pow_ne_zero N two_ne_zero)
      have hN1 : t / (2 : ℝ) ^ (N + 1) ≠ 0 := div_ne_zero ht (pow_ne_zero (N + 1) two_ne_zero)
      have h2 : t / (2 : ℝ) ^ N = 2 * (t / (2 : ℝ) ^ (N + 1)) := by
        rw [pow_succ']; ring
      rw [Real.sinc_of_ne_zero hN, Real.sinc_of_ne_zero hN1, h2, Real.sin_two_mul]
      field_simp

private def sinhc (x : ℝ) : ℝ := dslope Real.sinh 0 x

private lemma sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc, Real.deriv_sinh]

private lemma sinhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sinhc x = Real.sinh x / x := by
  rw [sinhc, dslope_of_ne Real.sinh hx, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]

private lemma sinhc_eq_ite (x : ℝ) : sinhc x = if x = 0 then 1 else Real.sinh x / x := by
  by_cases hx : x = 0
  · simp [hx, sinhc_zero]
  · simp [hx, sinhc_of_ne_zero hx]

private lemma continuous_sinhc : Continuous sinhc := by
  have heq : sinhc = dslope Real.sinh 0 := rfl
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; exact continuousAt_dslope_same.mpr (Real.differentiable_sinh 0)
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_sinh.continuousAt

private lemma sinhc_eq_mul_prod_cosh_div_two_pow (t : ℝ) (N : ℕ) :
    sinhc t =
      sinhc (t / (2 : ℝ) ^ N) *
        ∏ n ∈ Finset.range N, Real.cosh (t / (2 : ℝ) ^ (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.prod_range_succ, mul_comm (∏ x ∈ Finset.range N, _), ← mul_assoc]
    congr 1
    by_cases ht : t = 0
    · simp [ht, sinhc_zero]
    · have hN : t / (2 : ℝ) ^ N ≠ 0 := div_ne_zero ht (pow_ne_zero N two_ne_zero)
      have hN1 : t / (2 : ℝ) ^ (N + 1) ≠ 0 := div_ne_zero ht (pow_ne_zero (N + 1) two_ne_zero)
      have h2 : t / (2 : ℝ) ^ N = 2 * (t / (2 : ℝ) ^ (N + 1)) := by
        rw [pow_succ']; ring
      rw [sinhc_of_ne_zero hN, sinhc_of_ne_zero hN1, h2, Real.sinh_two_mul]
      field_simp

/-- Viète's infinite cosine product: `∏' n, cos (t / 2 ^ (n + 1))` converges unconditionally to
`1` at `t = 0` and `sin t / t` for `t ≠ 0`. -/
theorem hasProd_cos_div_two_pow (t : ℝ) :
    HasProd (fun n : ℕ ↦ Real.cos (t / (2 : ℝ) ^ (n + 1)))
      (if t = 0 then 1 else Real.sin t / t) := by
  have hmul : Multipliable fun n : ℕ ↦ Real.cos (t / (2 : ℝ) ^ (n + 1)) := by
    simpa only [bernoulliConvWeight_apply, ← div_eq_mul_inv] using
      multipliable_real_cos_of_summable_sq (summable_sq_bernoulliConvWeight one_lt_two) t
  rw [← Real.sinc_apply]
  refine hmul.hasProd_iff_tendsto_nat.mpr ?_
  have hlim_sinc : Tendsto (fun N : ℕ ↦ Real.sinc (t / (2 : ℝ) ^ N)) atTop (𝓝 1) := by
    simpa only [Real.sinc_zero, Function.comp_def] using
      (Real.continuous_sinc.tendsto 0).comp (tendsto_div_two_pow_zero t)
  have hlim_prod := hmul.hasProd.tendsto_prod_nat
  have hmul_lim := hlim_sinc.mul hlim_prod
  simp_rw [← sinc_eq_mul_prod_cos_div_two_pow t] at hmul_lim
  rw [one_mul] at hmul_lim
  have heq : Real.sinc t = ∏' n : ℕ, Real.cos (t / (2 : ℝ) ^ (n + 1)) :=
    tendsto_nhds_unique tendsto_const_nhds hmul_lim
  simpa only [heq] using hlim_prod

/-- Evaluation of Viète's infinite cosine product `∏' n, cos (t / 2 ^ (n + 1))`. -/
theorem tprod_cos_div_two_pow (t : ℝ) :
    (∏' n : ℕ, Real.cos (t / (2 : ℝ) ^ (n + 1))) = if t = 0 then 1 else Real.sin t / t :=
  (hasProd_cos_div_two_pow t).tprod_eq

/-- Hyperbolic Viète product: `∏' n, cosh (t / 2 ^ (n + 1))` converges unconditionally to `1` at
`t = 0` and `sinh t / t` for `t ≠ 0`. -/
theorem hasProd_cosh_div_two_pow (t : ℝ) :
    HasProd (fun n : ℕ ↦ Real.cosh (t / (2 : ℝ) ^ (n + 1)))
      (if t = 0 then 1 else Real.sinh t / t) := by
  have hmul : Multipliable fun n : ℕ ↦ Real.cosh (t / (2 : ℝ) ^ (n + 1)) := by
    simpa only [bernoulliConvWeight_apply, ← div_eq_mul_inv] using
      multipliable_cosh_of_summable_sq (summable_sq_bernoulliConvWeight one_lt_two) t
  rw [← sinhc_eq_ite]
  refine hmul.hasProd_iff_tendsto_nat.mpr ?_
  have hlim_sinhc : Tendsto (fun N : ℕ ↦ sinhc (t / (2 : ℝ) ^ N)) atTop (𝓝 1) := by
    simpa only [sinhc_zero, Function.comp_def] using
      (continuous_sinhc.tendsto 0).comp (tendsto_div_two_pow_zero t)
  have hlim_prod := hmul.hasProd.tendsto_prod_nat
  have hmul_lim := hlim_sinhc.mul hlim_prod
  simp_rw [← sinhc_eq_mul_prod_cosh_div_two_pow t] at hmul_lim
  rw [one_mul] at hmul_lim
  have heq : sinhc t = ∏' n : ℕ, Real.cosh (t / (2 : ℝ) ^ (n + 1)) :=
    tendsto_nhds_unique tendsto_const_nhds hmul_lim
  simpa only [heq] using hlim_prod

/-- Evaluation of the hyperbolic Viète product `∏' n, cosh (t / 2 ^ (n + 1))`. -/
theorem tprod_cosh_div_two_pow (t : ℝ) :
    (∏' n : ℕ, Real.cosh (t / (2 : ℝ) ^ (n + 1))) = if t = 0 then 1 else Real.sinh t / t :=
  (hasProd_cosh_div_two_pow t).tprod_eq

/-- Characteristic function of the dyadic Bernoulli convolution `bernoulliConvMeasure 2`:
`1` at `t = 0` and `(sin t / t : ℂ)` for `t ≠ 0`. -/
theorem charFun_bernoulliConvMeasure_two (t : ℝ) :
    charFun (bernoulliConvMeasure 2) t = if t = 0 then 1 else ((Real.sin t / t : ℝ) : ℂ) := by
  rw [charFun_bernoulliConvMeasure_eq_ofReal one_lt_two t, tprod_cos_div_two_pow t]
  split_ifs <;> simp

/-- Away from `t = 0`, `charFun (bernoulliConvMeasure 2) t = (sin t / t : ℂ)`. -/
theorem charFun_bernoulliConvMeasure_two_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    charFun (bernoulliConvMeasure 2) t = ((Real.sin t / t : ℝ) : ℂ) := by
  rw [charFun_bernoulliConvMeasure_two, ite_eq_right ht]

/-- Moment-generating function of the dyadic Bernoulli convolution `bernoulliConvMeasure 2`:
`1` at `t = 0` and `sinh t / t` for `t ≠ 0`. -/
theorem mgf_id_bernoulliConvMeasure_two (t : ℝ) :
    mgf id (bernoulliConvMeasure 2) t = if t = 0 then 1 else Real.sinh t / t := by
  rw [mgf_id_bernoulliConvMeasure one_lt_two t, tprod_cosh_div_two_pow t]

/-- Away from `t = 0`, `mgf id (bernoulliConvMeasure 2) t = sinh t / t`. -/
theorem mgf_id_bernoulliConvMeasure_two_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    mgf id (bernoulliConvMeasure 2) t = Real.sinh t / t := by
  rw [mgf_id_bernoulliConvMeasure_two, ite_eq_right ht]

/-- Dyadic uniform law on `[-1, 1]`: `bernoulliConvMeasure 2` equals normalized Lebesgue measure
`(2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)`. -/
theorem bernoulliConvMeasure_two_eq_smul_restrict_Icc :
    bernoulliConvMeasure 2 = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hν_univ : ν Set.univ = 1 := by
    simp only [ν, _root_.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  apply Measure.ext_of_charFun; ext t
  rw [charFun_bernoulliConvMeasure_two t]
  by_cases ht : t = 0
  · subst ht; simp
  · rw [ite_eq_right ht, charFun_apply_real, integral_smul_measure,
      ← restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hc : (Complex.I * t) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
    have hexp : (fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (Complex.I * ↑t * ↑x) := by
      ext x; congr 1; ring
    rw [hexp, integral_exp_mul_complex hc, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Complex.real_smul]
    have hsin : Complex.exp (Complex.I * ↑t * ↑(1 : ℝ)) -
        Complex.exp (Complex.I * ↑t * ↑(-1 : ℝ)) = 2 * Complex.I * Real.sin t := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.I * (t : ℂ) * ↑(1 : ℝ) = (t : ℂ) * Complex.I := by push_cast; ring
      have h2 : Complex.I * (t : ℂ) * ↑(-1 : ℝ) = -((t : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, h2]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hsin]
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ht]

/-- Dyadic uniform law on `(-1, 1]`: `bernoulliConvMeasure 2` equals
`(2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioc (-1 : ℝ) 1)`. -/
theorem bernoulliConvMeasure_two_eq_smul_restrict_Ioc :
    bernoulliConvMeasure 2 = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioc (-1 : ℝ) 1) := by
  rw [bernoulliConvMeasure_two_eq_smul_restrict_Icc, restrict_Ioc_eq_restrict_Icc]

/-- Dyadic uniform law on `(-1, 1)`: `bernoulliConvMeasure 2` equals
`(2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo (-1 : ℝ) 1)`. -/
theorem bernoulliConvMeasure_two_eq_smul_restrict_Ioo :
    bernoulliConvMeasure 2 = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioo (-1 : ℝ) 1) := by
  rw [bernoulliConvMeasure_two_eq_smul_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc]

/-- `bernoulliConvMeasure 2` equals Lebesgue measure conditioned on `Set.Icc (-1 : ℝ) 1`. -/
theorem bernoulliConvMeasure_two_eq_cond_Icc :
    bernoulliConvMeasure 2 = volume[|Set.Icc (-1 : ℝ) 1] := by
  rw [bernoulliConvMeasure_two_eq_smul_restrict_Icc, ProbabilityTheory.cond, Real.volume_Icc]
  norm_num

/-- `bernoulliConvMeasure 2` equals Lebesgue measure conditioned on `Set.Ioc (-1 : ℝ) 1`. -/
theorem bernoulliConvMeasure_two_eq_cond_Ioc :
    bernoulliConvMeasure 2 = volume[|Set.Ioc (-1 : ℝ) 1] := by
  rw [bernoulliConvMeasure_two_eq_smul_restrict_Ioc, ProbabilityTheory.cond, Real.volume_Ioc]
  norm_num

/-- `bernoulliConvMeasure 2` equals Lebesgue measure conditioned on `Set.Ioo (-1 : ℝ) 1`. -/
theorem bernoulliConvMeasure_two_eq_cond_Ioo :
    bernoulliConvMeasure 2 = volume[|Set.Ioo (-1 : ℝ) 1] := by
  rw [bernoulliConvMeasure_two_eq_smul_restrict_Ioo, ProbabilityTheory.cond, Real.volume_Ioo]
  norm_num

/-- Any random variable with law `bernoulliConvMeasure 2` is uniformly distributed on
`Set.Icc (-1 : ℝ) 1`. -/
theorem HasLaw.isUniform_Icc_of_bernoulliConvMeasure_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure 2) P) :
    MeasureTheory.pdf.IsUniform S (Set.Icc (-1 : ℝ) 1) P := by
  rwa [bernoulliConvMeasure_two_eq_cond_Icc] at hS

/-- Any random variable with law `bernoulliConvMeasure 2` is uniformly distributed on
`Set.Ioc (-1 : ℝ) 1`. -/
theorem HasLaw.isUniform_Ioc_of_bernoulliConvMeasure_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure 2) P) :
    MeasureTheory.pdf.IsUniform S (Set.Ioc (-1 : ℝ) 1) P := by
  rwa [bernoulliConvMeasure_two_eq_cond_Ioc] at hS

/-- Any random variable with law `bernoulliConvMeasure 2` is uniformly distributed on
`Set.Ioo (-1 : ℝ) 1`. -/
theorem HasLaw.isUniform_Ioo_of_bernoulliConvMeasure_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure 2) P) :
    MeasureTheory.pdf.IsUniform S (Set.Ioo (-1 : ℝ) 1) P := by
  rwa [bernoulliConvMeasure_two_eq_cond_Ioo] at hS

/-- Exact even moments of `bernoulliConvMeasure 2`:
`∫ x, x ^ (2 * n) ∂bernoulliConvMeasure 2 = 1 / (2 * n + 1)` for every `n : ℕ`. -/
theorem integral_pow_even_bernoulliConvMeasure_two (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂bernoulliConvMeasure 2 = 1 / (2 * (n : ℝ) + 1) := by
  rw [bernoulliConvMeasure_two_eq_smul_restrict_Ioc, integral_smul_measure,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, (odd_two_mul_add_one n).neg_one_pow,
    one_pow]
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Odd moments of `bernoulliConvMeasure 2` vanish:
`∫ x, x ^ (2 * n + 1) ∂bernoulliConvMeasure 2 = 0` for every `n : ℕ`. -/
theorem integral_pow_odd_bernoulliConvMeasure_two (n : ℕ) :
    ∫ x, x ^ (2 * n + 1) ∂bernoulliConvMeasure 2 = 0 :=
  integral_pow_odd_bernoulliConvMeasure 2 n

end DyadicUniform

/-! ### Dyadic Block Factorizations and Scaled Convolution Decompositions -/

section DyadicFactorizations

/-- Unconditional `k`-adic product identity for `charFun (bernoulliConvMeasure (2 ^ k))`:
for `1 ≤ k`, `∏ j ∈ Finset.range k, φ_{2^k}(2^j t)` equals `1` at `t = 0` and `sin t / t` for
`t ≠ 0`. -/
theorem prod_charFun_bernoulliConvMeasure_two_pow_ite {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (∏ j ∈ Finset.range k, charFun (bernoulliConvMeasure ((2 : ℝ) ^ k)) ((2 : ℝ) ^ j * t)) =
      if t = 0 then 1 else ((Real.sin t / t : ℝ) : ℂ) := by
  rw [← charFun_bernoulliConvMeasure_eq_prod_pow one_lt_two hk t, charFun_bernoulliConvMeasure_two]

/-- `k`-adic sinc product factorization: for `1 ≤ k` and `t ≠ 0`,
`∏ j ∈ Finset.range k, charFun (bernoulliConvMeasure (2 ^ k)) (2 ^ j * t) = (sin t / t : ℂ)`. -/
theorem prod_charFun_bernoulliConvMeasure_two_pow {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    (∏ j ∈ Finset.range k, charFun (bernoulliConvMeasure ((2 : ℝ) ^ k)) ((2 : ℝ) ^ j * t)) =
      ((Real.sin t / t : ℝ) : ℂ) := by
  rw [prod_charFun_bernoulliConvMeasure_two_pow_ite hk t, ite_eq_right ht]

/-- Distributional `k`-adic factorization of the uniform law on `[-1, 1]`: if `1 ≤ k` and
`S : Fin k → Ω → ℝ` are mutually independent with marginal law `bernoulliConvMeasure (2 ^ k)`,
then `ω ↦ ∑ j : Fin k, 2 ^ j.1 * S j ω` has law `volume[|Set.Icc (-1 : ℝ) 1]`. -/
theorem hasLaw_sum_two_pow_bernoulliConvMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {S : Fin k → Ω → ℝ} (hS_indep : iIndepFun S P)
    (hS_law : ∀ j : Fin k, HasLaw (S j) (bernoulliConvMeasure ((2 : ℝ) ^ k)) P) :
    HasLaw (fun ω ↦ ∑ j : Fin k, (2 : ℝ) ^ j.1 * S j ω) (volume[|Set.Icc (-1 : ℝ) 1]) P := by
  rw [← bernoulliConvMeasure_two_eq_cond_Icc]
  exact hasLaw_sum_pow_mul_bernoulliConvMeasure one_lt_two hk hS_indep hS_law

/-- Uniformity form of `hasLaw_sum_two_pow_bernoulliConvMeasure`: if `1 ≤ k` and
`S : Fin k → Ω → ℝ` are mutually independent with marginal law `bernoulliConvMeasure (2 ^ k)`,
then `ω ↦ ∑ j : Fin k, 2 ^ j.1 * S j ω` satisfies `MeasureTheory.pdf.IsUniform` on
`Set.Icc (-1 : ℝ) 1`. -/
theorem isUniform_Icc_sum_two_pow_bernoulliConvMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (hk : 1 ≤ k) {S : Fin k → Ω → ℝ} (hS_indep : iIndepFun S P)
    (hS_law : ∀ j : Fin k, HasLaw (S j) (bernoulliConvMeasure ((2 : ℝ) ^ k)) P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ ∑ j : Fin k, (2 : ℝ) ^ j.1 * S j ω)
      (Set.Icc (-1 : ℝ) 1) P :=
  (hasLaw_sum_pow_mul_bernoulliConvMeasure one_lt_two hk hS_indep
    hS_law).isUniform_Icc_of_bernoulliConvMeasure_two

/-- Recursive `k`-fold dyadic-scaled convolution of `bernoulliConvMeasure lam`:
`dyadicScaledConv 0 lam = Measure.dirac 0` and
`dyadicScaledConv (m + 1) lam = dyadicScaledConv m lam ∗ (bernoulliConvMeasure lam).map (2^m * ·)`.
-/
def dyadicScaledConv : ℕ → ℝ → Measure ℝ
  | 0, _ => Measure.dirac 0
  | m + 1, lam =>
      dyadicScaledConv m lam ∗ (bernoulliConvMeasure lam).map (fun x ↦ (2 : ℝ) ^ m * x)

/-- Definitional unfolding of `ProbabilityTheory.dyadicScaledConv` by cases on the step count. -/
theorem dyadicScaledConv_def (k : ℕ) (lam : ℝ) :
    dyadicScaledConv k lam =
      match k with
      | 0 => Measure.dirac 0
      | m + 1 =>
          dyadicScaledConv m lam ∗ (bernoulliConvMeasure lam).map (fun x ↦ (2 : ℝ) ^ m * x) := by
  cases k <;> rfl

@[simp, grind =]
theorem dyadicScaledConv_zero (lam : ℝ) : dyadicScaledConv 0 lam = Measure.dirac 0 := rfl

/-- One-step recursion for `ProbabilityTheory.dyadicScaledConv`. -/
theorem dyadicScaledConv_succ (m : ℕ) (lam : ℝ) :
    dyadicScaledConv (m + 1) lam =
      dyadicScaledConv m lam ∗ (bernoulliConvMeasure lam).map (fun x ↦ (2 : ℝ) ^ m * x) := rfl

/-- Every `dyadicScaledConv k lam` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureDyadicScaledConv (k : ℕ) (lam : ℝ) :
    IsFiniteMeasure (dyadicScaledConv k lam) := by
  induction k with
  | zero => rw [dyadicScaledConv_zero]; infer_instance
  | succ m ih => rw [dyadicScaledConv_succ]; infer_instance

/-- For `1 < lam`, every `dyadicScaledConv k lam` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dyadicScaledConv {lam : ℝ} (h : 1 < lam) (k : ℕ) :
    IsProbabilityMeasure (dyadicScaledConv k lam) := by
  have : IsProbabilityMeasure (bernoulliConvMeasure lam) :=
    isProbabilityMeasure_bernoulliConvMeasure h
  induction k with
  | zero => rw [dyadicScaledConv_zero]; infer_instance
  | succ m ih =>
    rw [dyadicScaledConv_succ]
    have : IsProbabilityMeasure ((bernoulliConvMeasure lam).map (fun x ↦ (2 : ℝ) ^ m * x)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    infer_instance

/-- Characteristic function of `dyadicScaledConv k lam`. -/
theorem charFun_dyadicScaledConv (k : ℕ) (lam t : ℝ) :
    charFun (dyadicScaledConv k lam) t =
      ∏ j ∈ Finset.range k, charFun (bernoulliConvMeasure lam) ((2 : ℝ) ^ j * t) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [dyadicScaledConv_succ, charFun_conv, ih, charFun_map_mul, Finset.prod_range_succ]

/-- Measure-convolution `k`-adic factorization: for `1 ≤ k`, the `k`-fold dyadic-scaled
convolution `dyadicScaledConv k (2 ^ k)` equals `bernoulliConvMeasure 2`. -/
theorem dyadicScaledConv_two_pow {k : ℕ} (hk : 1 ≤ k) :
    dyadicScaledConv k ((2 : ℝ) ^ k) = bernoulliConvMeasure 2 := by
  apply Measure.ext_of_charFun; ext t
  rw [charFun_dyadicScaledConv, charFun_bernoulliConvMeasure_eq_prod_pow one_lt_two hk t]

/-- Explicit singular convolution factorization at `lam = 4`:
`μ_4 ∗ (x ↦ 2 * x)_# μ_4 = μ_2`. -/
theorem bernoulliConvMeasure_four_conv :
    bernoulliConvMeasure 4 ∗ (bernoulliConvMeasure 4).map (fun x : ℝ ↦ 2 * x) =
      bernoulliConvMeasure 2 := by
  have h := dyadicScaledConv_two_pow (k := 2) (by omega)
  norm_num [dyadicScaledConv_succ, dyadicScaledConv_zero] at h
  exact h

/-- Explicit singular convolution factorization at `lam = 8`:
`μ_8 ∗ (x ↦ 2 * x)_# μ_8 ∗ (x ↦ 4 * x)_# μ_8 = μ_2`. -/
theorem bernoulliConvMeasure_eight_conv :
    bernoulliConvMeasure 8 ∗ (bernoulliConvMeasure 8).map (fun x : ℝ ↦ 2 * x) ∗
      (bernoulliConvMeasure 8).map (fun x : ℝ ↦ 4 * x) = bernoulliConvMeasure 2 := by
  have h := dyadicScaledConv_two_pow (k := 3) (by omega)
  norm_num [dyadicScaledConv_succ, dyadicScaledConv_zero] at h
  rwa [Measure.conv_assoc] at h

end DyadicFactorizations

/-! ### Trapezoidal Lebesgue Density and Exact Moments at `Real.sqrt 2` -/

section SilverDensity

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Piecewise-linear continuous trapezoidal probability density function of
`bernoulliConvMeasure (Real.sqrt 2)` on `ℝ`: constant `Real.sqrt 2 / 4` on
`|x| ≤ Real.sqrt 2 - 1`, linearly decreasing on `Real.sqrt 2 - 1 ≤ |x| ≤ Real.sqrt 2 + 1`, and
`0` for `|x| > Real.sqrt 2 + 1`. -/
def silverBernoulliDensity (x : ℝ) : ℝ :=
  if |x| ≤ Real.sqrt 2 - 1 then Real.sqrt 2 / 4
  else if |x| ≤ Real.sqrt 2 + 1 then Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8
  else 0

/-- Definitional unfolding of `ProbabilityTheory.silverBernoulliDensity`. -/
theorem silverBernoulliDensity_def (x : ℝ) :
    silverBernoulliDensity x =
      if |x| ≤ Real.sqrt 2 - 1 then Real.sqrt 2 / 4
      else if |x| ≤ Real.sqrt 2 + 1 then Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8
      else 0 := rfl

/-- Flat plateau evaluation of `silverBernoulliDensity` on `|x| ≤ Real.sqrt 2 - 1`. -/
theorem silverBernoulliDensity_of_abs_le {x : ℝ} (hx : |x| ≤ Real.sqrt 2 - 1) :
    silverBernoulliDensity x = Real.sqrt 2 / 4 := by
  rw [silverBernoulliDensity_def, ite_eq_left hx]

/-- Sloped wing evaluation of `silverBernoulliDensity` on
`Real.sqrt 2 - 1 ≤ |x| ∧ |x| ≤ Real.sqrt 2 + 1` (including the corner `|x| = Real.sqrt 2 - 1` by
continuity). -/
theorem silverBernoulliDensity_of_mem_Icc {x : ℝ}
    (hx : |x| ∈ Set.Icc (Real.sqrt 2 - 1) (Real.sqrt 2 + 1)) :
    silverBernoulliDensity x = Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8 := by
  rcases hx with ⟨hlo, hhi⟩
  rw [silverBernoulliDensity_def]
  split_ifs with h1
  · have heq : |x| = Real.sqrt 2 - 1 := le_antisymm h1 hlo
    rw [heq]; ring
  · rfl

/-- Exterior evaluation of `silverBernoulliDensity` for `Real.sqrt 2 + 1 < |x|`. -/
theorem silverBernoulliDensity_of_gt {x : ℝ} (hx : Real.sqrt 2 + 1 < |x|) :
    silverBernoulliDensity x = 0 := by
  have h1 : ¬ |x| ≤ Real.sqrt 2 - 1 := by linarith
  have h2 : ¬ |x| ≤ Real.sqrt 2 + 1 := not_le.mpr hx
  rw [silverBernoulliDensity_def, ite_eq_right h1, ite_eq_right h2]

@[simp, grind =]
theorem silverBernoulliDensity_zero : silverBernoulliDensity 0 = Real.sqrt 2 / 4 := by
  apply silverBernoulliDensity_of_abs_le
  rw [abs_zero]
  linarith [one_lt_sqrt_two]

@[simp, grind =]
theorem silverBernoulliDensity_neg (x : ℝ) :
    silverBernoulliDensity (-x) = silverBernoulliDensity x := by
  simp only [silverBernoulliDensity_def, abs_neg]

private lemma silverBernoulliDensity_eq_min_max (x : ℝ) :
    silverBernoulliDensity x =
      min (Real.sqrt 2 / 4) (max 0 (Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8)) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [silverBernoulliDensity_def]
  split_ifs with h1 h2
  · have hge : Real.sqrt 2 / 4 ≤ Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8 := by nlinarith
    rw [max_eq_right (by linarith), min_eq_left hge]
  · have hnn : 0 ≤ Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8 := by nlinarith
    have hle : Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8 ≤ Real.sqrt 2 / 4 := by nlinarith
    rw [max_eq_right hnn, min_eq_right hle]
  · have hnp : Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8 ≤ 0 := by nlinarith
    rw [max_eq_left hnp, min_eq_right (by positivity)]

/-- `silverBernoulliDensity` is nonnegative everywhere on `ℝ`. -/
theorem silverBernoulliDensity_nonneg (x : ℝ) : 0 ≤ silverBernoulliDensity x := by
  rw [silverBernoulliDensity_eq_min_max]
  exact le_min (by positivity) (le_max_left _ _)

/-- `silverBernoulliDensity` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_silverBernoulliDensity : Continuous silverBernoulliDensity := by
  have heq : silverBernoulliDensity = fun x ↦
      min (Real.sqrt 2 / 4) (max 0 (Real.sqrt 2 * (Real.sqrt 2 + 1 - |x|) / 8)) :=
    funext silverBernoulliDensity_eq_min_max
  rw [heq]
  fun_prop

/-- `silverBernoulliDensity` has compact topological support (enclosed in
`[-(Real.sqrt 2 + 1), Real.sqrt 2 + 1]`). -/
theorem hasCompactSupport_silverBernoulliDensity : HasCompactSupport silverBernoulliDensity := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(Real.sqrt 2 + 1)) (b := Real.sqrt 2 + 1)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Set.mem_Icc, ← abs_le]
  by_contra hgt
  exact hx (silverBernoulliDensity_of_gt (not_le.mp hgt))

/-- `silverBernoulliDensity` is integrable with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_silverBernoulliDensity : Integrable silverBernoulliDensity :=
  continuous_silverBernoulliDensity.integrable_of_hasCompactSupport
    hasCompactSupport_silverBernoulliDensity

private lemma integrable_pow_mul_silverBernoulliDensity (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * silverBernoulliDensity x) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ m * silverBernoulliDensity x) :=
    (continuous_pow m).mul continuous_silverBernoulliDensity
  exact hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_silverBernoulliDensity.mul_left)

private lemma integral_even_pow_mul_silverBernoulliDensity (n : ℕ) :
    ∫ x, x ^ (2 * n) * silverBernoulliDensity x =
      ((Real.sqrt 2 + 1) ^ (2 * n + 2) - ((Real.sqrt 2 + 1) ^ (2 * n + 2))⁻¹) /
        (4 * Real.sqrt 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) := by
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : 1 < s := one_lt_sqrt_two
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let a : ℝ := s - 1
  let b : ℝ := s + 1
  have ha_pos : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let f : ℝ → ℝ := fun x ↦ x ^ (2 * n) * silverBernoulliDensity x
  have hf_int : Integrable f := integrable_pow_mul_silverBernoulliDensity (2 * n)
  have hf_supp : Function.support f ⊆ Set.Ioc (-b) b := fun x hx ↦ by
    rw [Function.mem_support] at hx
    have hg_ne : silverBernoulliDensity x ≠ 0 := fun h0 ↦ hx (by simp [f, h0])
    have habs : |x| < b := by
      by_contra hge
      rw [not_lt] at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · apply hg_ne
        rw [silverBernoulliDensity_of_mem_Icc ⟨by linarith, heq.symm.le⟩, ← heq]
        dsimp [b]; ring
      · exact hg_ne (silverBernoulliDensity_of_gt hgt)
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    exact ⟨h1, h2.le⟩
  have h_iib : ∫ x, f x = ∫ x in (-b)..b, f x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.mp fun hmem ↦ hx (hf_supp hmem)
  have hf_even : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
    simp [f, pow_mul]
  have h_half : ∫ x in (-b)..b, f x = 2 * ∫ x in (0 : ℝ)..b, f x := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := -b) (b := 0) (c := b) hf_int.intervalIntegrable hf_int.intervalIntegrable
    have hneg_int : ∫ x in (-b)..(0 : ℝ), f x = ∫ x in (0 : ℝ)..b, f x := by
      simpa [hf_even] using intervalIntegral.integral_comp_neg f (a := -b) (b := 0)
    linarith
  have h_adj : ∫ x in (0 : ℝ)..b, f x = (∫ x in (0 : ℝ)..a, f x) + ∫ x in a..b, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      hf_int.intervalIntegrable hf_int.intervalIntegrable).symm
  have h_int1 : ∫ x in (0 : ℝ)..a, f x =
      (s / 4) * (a ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) := by
    have hcongr : Set.EqOn f (fun x : ℝ ↦ (s / 4) * x ^ (2 * n)) (Set.uIcc 0 a) := by
      rw [Set.uIcc_of_le ha_pos]
      intro x hx
      have habs : |x| ≤ s - 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
      dsimp [f, s]
      rw [silverBernoulliDensity_of_abs_le habs]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
    simp [zero_pow (by omega : 2 * n + 1 ≠ 0)]
  have h_int2 : ∫ x in a..b, f x =
      (s / 8) * (b * ((b ^ (2 * n + 1) - a ^ (2 * n + 1)) / (2 * (n : ℝ) + 1)) -
        (b ^ (2 * n + 2) - a ^ (2 * n + 2)) / (2 * (n : ℝ) + 2)) := by
    have hcongr : Set.EqOn f (fun x : ℝ ↦ (s / 8) * (b * x ^ (2 * n) - x ^ (2 * n + 1)))
        (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      intro x hx
      have hx_nn : 0 ≤ x := ha_pos.trans hx.1
      have hmem : |x| ∈ Set.Icc (Real.sqrt 2 - 1) (Real.sqrt 2 + 1) := by
        rw [abs_of_nonneg hx_nn]; exact hx
      dsimp [f, s, b]
      rw [silverBernoulliDensity_of_mem_Icc hmem, abs_of_nonneg hx_nn]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (((continuous_pow (2 * n)).const_mul b).intervalIntegrable _ _)
        ((continuous_pow (2 * n + 1)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    push_cast
    ring_nf
  have h_ab : b * a = 1 := by
    dsimp [a, b]; nlinarith [hs_sq]
  have hb_ne : b ≠ 0 := by positivity
  have ha_inv : a = b⁻¹ := eq_inv_of_mul_eq_one_right h_ab
  have ha_pow : a ^ (2 * n + 2) = (b ^ (2 * n + 2))⁻¹ := by
    rw [ha_inv, inv_pow]
  change ∫ x, f x = (b ^ (2 * n + 2) - (b ^ (2 * n + 2))⁻¹) /
    (4 * s * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1))
  rw [h_iib, h_half, h_adj, h_int1, h_int2]
  have hd1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  rw [← ha_pow]
  field_simp
  dsimp only [a, b]
  linear_combination
    (4 * (s ^ 2 + 2 * s + 1) * (1 + s) ^ (n * 2) -
      4 * (s ^ 2 - 2 * s + 1) * (-1 + s) ^ (n * 2)) * hs_sq

/-- `silverBernoulliDensity` integrates to `1` over `ℝ`. -/
theorem integral_silverBernoulliDensity_eq_one : ∫ x, silverBernoulliDensity x = 1 := by
  have h0 := integral_even_pow_mul_silverBernoulliDensity 0
  simp only [mul_zero, pow_zero, one_mul, zero_add, Nat.cast_zero] at h0
  rw [h0]
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbp : (Real.sqrt 2 + 1) ^ 2 ≠ 0 := by positivity
  field_simp
  nlinarith [hs_sq]

/-- Convolution decomposition at `lam = Real.sqrt 2`:
`μ_{√2} = μ_2 ∗ (x ↦ √2 * x)_# μ_2`. -/
theorem bernoulliConvMeasure_sqrt_two_eq_conv :
    bernoulliConvMeasure (Real.sqrt 2) =
      bernoulliConvMeasure 2 ∗ (bernoulliConvMeasure 2).map (fun x : ℝ ↦ Real.sqrt 2 * x) := by
  apply Measure.ext_of_charFun; ext t
  have hprod := charFun_bernoulliConvMeasure_eq_prod_pow one_lt_sqrt_two (k := 2) (by omega) t
  rw [Real.sq_sqrt (by norm_num), Finset.prod_range_succ, Finset.prod_range_one, pow_zero,
    one_mul, pow_one] at hprod
  rw [hprod, charFun_conv, charFun_map_mul]

private lemma map_sqrt_two_mul_bernoulliConvMeasure_two :
    (bernoulliConvMeasure 2).map (fun x : ℝ ↦ Real.sqrt 2 * x) =
      ENNReal.ofReal (Real.sqrt 2 / 4) •
        volume.restrict (Set.Ioo (-Real.sqrt 2) (Real.sqrt 2)) := by
  let s : ℝ := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpre : (fun x : ℝ ↦ s * x) ⁻¹' Set.Ioo (-s) s = Set.Ioo (-1 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  have hmeas : Measurable (fun x : ℝ ↦ s * x) := measurable_const_mul s
  rw [bernoulliConvMeasure_two_eq_smul_restrict_Ioo, Measure.map_smul _ hmeas.aemeasurable, ← hpre,
    ← Measure.restrict_map hmeas measurableSet_Ioo, Real.map_volume_mul_left hs.ne',
    abs_of_pos (inv_pos.mpr hs), Measure.restrict_smul, smul_smul]
  congr 1
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [s]
  field_simp
  linarith [hs_sq]

private lemma ofReal_overlap_eq_silverBernoulliDensity (x : ℝ) :
    ENNReal.ofReal (Real.sqrt 2 / 8) *
        ENNReal.ofReal (min 1 (x + Real.sqrt 2) - max (-1) (x - Real.sqrt 2)) =
      ENNReal.ofReal (silverBernoulliDensity x) := by
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : 1 < s := one_lt_sqrt_two
  suffices ∀ y : ℝ, 0 ≤ y →
      ENNReal.ofReal (s / 8) * ENNReal.ofReal (min 1 (y + s) - max (-1) (y - s)) =
        ENNReal.ofReal (silverBernoulliDensity y) by
    rcases le_total 0 x with hx | hx
    · exact this x hx
    · have hsym : min 1 (x + s) - max (-1) (x - s) = min 1 (-x + s) - max (-1) (-x - s) := by
        have h1 : min (1 : ℝ) (-x + s) = -max (-1) (x - s) := by
          rcases le_total (-1) (x - s) with h | h
          · rw [max_eq_right h, min_eq_right (by linarith)]; ring
          · rw [max_eq_left h, min_eq_left (by linarith)]; ring
        have h2 : max (-1 : ℝ) (-x - s) = -min 1 (x + s) := by
          rcases le_total 1 (x + s) with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]
          · rw [min_eq_right h, max_eq_right (by linarith)]; ring
        rw [h1, h2]; ring
      rw [hsym, ← silverBernoulliDensity_neg x]
      exact this (-x) (neg_nonneg.mpr hx)
  intro y hy
  have hmin : min (1 : ℝ) (y + s) = 1 := min_eq_left (by linarith)
  rw [hmin]
  by_cases h1 : y ≤ s - 1
  · have hmax : max (-1 : ℝ) (y - s) = -1 := max_eq_left (by linarith)
    have habs : |y| ≤ Real.sqrt 2 - 1 := by rw [abs_of_nonneg hy]; exact h1
    rw [hmax, silverBernoulliDensity_of_abs_le habs, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [s]; ring
  · push Not at h1
    by_cases h2 : y ≤ s + 1
    · have hmax : max (-1 : ℝ) (y - s) = y - s := max_eq_right (by linarith)
      have hmem : |y| ∈ Set.Icc (Real.sqrt 2 - 1) (Real.sqrt 2 + 1) := by
        rw [abs_of_nonneg hy]; exact ⟨h1.le, h2⟩
      rw [hmax, silverBernoulliDensity_of_mem_Icc hmem, abs_of_nonneg hy,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [s]; ring
    · push Not at h2
      have hmax : max (-1 : ℝ) (y - s) = y - s := max_eq_right (by linarith)
      have habs : Real.sqrt 2 + 1 < |y| := by rw [abs_of_nonneg hy]; exact h2
      have hz : ENNReal.ofReal (1 - (y - s)) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
      rw [hmax, silverBernoulliDensity_of_gt habs, hz, mul_zero, ENNReal.ofReal_zero]

/-- **Trapezoidal Lebesgue density theorem at `lam = Real.sqrt 2`**:
`bernoulliConvMeasure (Real.sqrt 2)` equals Lebesgue measure weighted by `silverBernoulliDensity`.
-/
theorem bernoulliConvMeasure_sqrt_two_eq_withDensity :
    bernoulliConvMeasure (Real.sqrt 2) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (silverBernoulliDensity x)) := by
  ext E hE
  rw [withDensity_apply _ hE, bernoulliConvMeasure_sqrt_two_eq_conv,
    map_sqrt_two_mul_bernoulliConvMeasure_two, bernoulliConvMeasure_two_eq_smul_restrict_Ioo]
  let s : ℝ := Real.sqrt 2
  let A : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let B : Set ℝ := Set.Ioo (-s) s
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [Measure.conv_smul_left, ← lintegral_indicator_one hE, lintegral_smul_measure,
    Measure.lintegral_conv (measurable_one.indicator hE)]
  have dinner : ∀ u : ℝ,
      ∫⁻ v, E.indicator 1 (u + v) ∂(ENNReal.ofReal (s / 4) • volume.restrict B) =
        ENNReal.ofReal (s / 4) *
          ∫⁻ x, E.indicator 1 x * B.indicator 1 (x - u) ∂volume := fun u ↦ by
    rw [lintegral_smul_measure, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    have hind : (fun a : ℝ ↦ B.indicator (fun a ↦ E.indicator (1 : ℝ → ℝ≥0∞) (u + a)) a) =
        fun a : ℝ ↦ E.indicator 1 (u + a) * B.indicator 1 ((u + a) - u) := by
      ext a; rw [add_sub_cancel_left]
      by_cases ha : a ∈ B <;> simp [ha]
    rw [hind]
    exact lintegral_add_left_eq_self
      (fun x : ℝ ↦ E.indicator (1 : ℝ → ℝ≥0∞) x * B.indicator (1 : ℝ → ℝ≥0∞) (x - u)) u
  have hmE : Measurable fun p : ℝ × ℝ ↦ E.indicator (1 : ℝ → ℝ≥0∞) p.2 :=
    (measurable_one.indicator hE).comp measurable_snd
  have hmB : Measurable fun p : ℝ × ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (p.2 - p.1) :=
    (measurable_one.indicator measurableSet_Ioo).comp (measurable_snd.sub measurable_fst)
  have hmEB_int : Measurable fun u : ℝ ↦ ∫⁻ x, E.indicator 1 x * B.indicator 1 (x - u) ∂volume :=
    Measurable.lintegral_prod_right' (hmE.mul hmB)
  rw [lintegral_congr dinner, lintegral_const_mul _ hmEB_int, smul_eq_mul, ← mul_assoc, h2,
    ← ENNReal.ofReal_mul (by positivity), show (1 / 2 : ℝ) * (s / 4) = s / 8 by ring,
    ← lintegral_indicator measurableSet_Ioo]
  have hjoint : Measurable (Function.uncurry fun u x : ℝ ↦
      A.indicator (1 : ℝ → ℝ≥0∞) u * (E.indicator 1 x * B.indicator 1 (x - u))) :=
    ((measurable_one.indicator measurableSet_Ioo).comp measurable_fst).mul (hmE.mul hmB)
  have hA_pull : (∫⁻ u, A.indicator
        (fun u ↦ ∫⁻ x, E.indicator 1 x * B.indicator 1 (x - u) ∂volume) u ∂volume) =
      ∫⁻ u, ∫⁻ x, A.indicator 1 u * (E.indicator 1 x * B.indicator 1 (x - u)) ∂volume := by
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ A <;> simp [hu]
  rw [hA_pull, lintegral_lintegral_swap hjoint.aemeasurable]
  have hslice : ∀ x : ℝ,
      ENNReal.ofReal (s / 8) *
          (∫⁻ u, A.indicator 1 u * (E.indicator 1 x * B.indicator 1 (x - u)) ∂volume) =
        E.indicator (fun y ↦ ENNReal.ofReal (silverBernoulliDensity y)) x := fun x ↦ by
    have hpull : (∫⁻ u, A.indicator 1 u * (E.indicator 1 x * B.indicator 1 (x - u))) =
        E.indicator 1 x * ∫⁻ u, (A ∩ {u | x - u ∈ B}).indicator 1 u := by
      have hm_inter : Measurable fun u : ℝ ↦ (A ∩ {u : ℝ | x - u ∈ B}).indicator (1 : ℝ → ℝ≥0∞) u :=
        measurable_one.indicator (measurableSet_Ioo.inter
          (measurableSet_Ioo.preimage (measurable_const.sub measurable_id)))
      rw [← lintegral_const_mul _ hm_inter]
      refine lintegral_congr fun u ↦ ?_
      by_cases huA : u ∈ A <;> by_cases hxE : x ∈ E <;> by_cases huB : x - u ∈ B <;>
        simp [huA, hxE, huB]
    have hset : A ∩ {u : ℝ | x - u ∈ B} = Set.Ioo (max (-1) (x - s)) (min 1 (x + s)) := by
      ext u; simp only [A, B, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, max_lt_iff,
        lt_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
    rw [hpull, lintegral_indicator_one
      (by rw [hset]; exact measurableSet_Ioo), hset, Real.volume_Ioo]
    by_cases hxE : x ∈ E
    · simp only [Set.indicator_of_mem hxE, Pi.one_apply, one_mul]
      exact ofReal_overlap_eq_silverBernoulliDensity x
    · simp [hxE]
  rw [← lintegral_const_mul _ (Measurable.lintegral_prod_left hjoint),
    lintegral_congr hslice, lintegral_indicator hE]

/-- `bernoulliConvMeasure (Real.sqrt 2)` is absolutely continuous with respect to Lebesgue
measure. -/
theorem absolutelyContinuous_bernoulliConvMeasure_sqrt_two :
    bernoulliConvMeasure (Real.sqrt 2) ≪ volume := by
  rw [bernoulliConvMeasure_sqrt_two_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- Decay of `charFun (bernoulliConvMeasure (Real.sqrt 2))` to `0` at `+∞` (`atTop`). -/
theorem tendsto_charFun_bernoulliConvMeasure_sqrt_two_atTop :
    Tendsto (charFun (bernoulliConvMeasure (Real.sqrt 2))) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (bernoulliConvMeasure 2) :=
    isProbabilityMeasure_bernoulliConvMeasure one_lt_two
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : t ≠ 0 := by positivity
  rw [bernoulliConvMeasure_sqrt_two_eq_conv, charFun_conv, charFun_map_mul, norm_mul,
    charFun_bernoulliConvMeasure_two_of_ne_zero ht0, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (zero_lt_one.trans_le ht)]
  calc |Real.sin t| / t * ‖charFun (bernoulliConvMeasure 2) (Real.sqrt 2 * t)‖
      ≤ |Real.sin t| / t * 1 :=
        mul_le_mul_of_nonneg_left (norm_charFun_le_one _) (by positivity)
    _ ≤ 1 / t := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (by linarith)
    _ = t⁻¹ := one_div t

/-- Any random variable with law `bernoulliConvMeasure (Real.sqrt 2)` admits a Lebesgue probability
density (`MeasureTheory.HasPDF`). -/
theorem HasLaw.hasPDF_of_bernoulliConvMeasure_sqrt_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure (Real.sqrt 2)) P) :
    MeasureTheory.HasPDF S P :=
  hasPDF_of_map_eq_withDensity hS.aemeasurable
    (fun x ↦ ENNReal.ofReal (silverBernoulliDensity x))
    continuous_silverBernoulliDensity.measurable.ennreal_ofReal.aemeasurable
    (hS.map_eq.trans bernoulliConvMeasure_sqrt_two_eq_withDensity)

/-- If `S` has law `bernoulliConvMeasure (Real.sqrt 2)` under `P`, its Radon–Nikodym density
`MeasureTheory.pdf S P` agrees `volume`-almost everywhere with
`fun x ↦ ENNReal.ofReal (silverBernoulliDensity x)`. -/
theorem HasLaw.pdf_ae_eq_silverBernoulliDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure (Real.sqrt 2)) P) :
    MeasureTheory.pdf S P =ᵐ[volume] fun x ↦ ENNReal.ofReal (silverBernoulliDensity x) := by
  have : MeasureTheory.HasPDF S P := hS.hasPDF_of_bernoulliConvMeasure_sqrt_two
  exact (MeasureTheory.pdf.eq_of_map_eq_withDensity'
    (fun x ↦ ENNReal.ofReal (silverBernoulliDensity x))
    continuous_silverBernoulliDensity.measurable.ennreal_ofReal.aemeasurable).mp
    (hS.map_eq.trans bernoulliConvMeasure_sqrt_two_eq_withDensity)

/-- Real-valued density counterpart of `HasLaw.pdf_ae_eq_silverBernoulliDensity`:
`x ↦ (MeasureTheory.pdf S P volume x).toReal` agrees `volume`-almost everywhere with
`silverBernoulliDensity`. -/
theorem HasLaw.pdf_toReal_ae_eq_silverBernoulliDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure (Real.sqrt 2)) P) :
    (fun x ↦ (MeasureTheory.pdf S P volume x).toReal) =ᵐ[volume] silverBernoulliDensity := by
  filter_upwards [hS.pdf_ae_eq_silverBernoulliDensity] with x hx
  rw [hx, ENNReal.toReal_ofReal (silverBernoulliDensity_nonneg x)]

/-- Exact closed-form even moments of `bernoulliConvMeasure (Real.sqrt 2)` in terms of powers of
the silver ratio `Real.sqrt 2 + 1`. -/
theorem integral_pow_even_bernoulliConvMeasure_sqrt_two (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂bernoulliConvMeasure (Real.sqrt 2) =
      ((Real.sqrt 2 + 1) ^ (2 * n + 2) - ((Real.sqrt 2 + 1) ^ (2 * n + 2))⁻¹) /
        (4 * Real.sqrt 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) := by
  rw [bernoulliConvMeasure_sqrt_two_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      continuous_silverBernoulliDensity.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ ↦ (ENNReal.ofReal (silverBernoulliDensity x)).toReal • x ^ (2 * n)) =
      fun x : ℝ ↦ x ^ (2 * n) * silverBernoulliDensity x := by
    ext x
    rw [ENNReal.toReal_ofReal (silverBernoulliDensity_nonneg x), smul_eq_mul, mul_comm]
  rw [hcongr]
  exact integral_even_pow_mul_silverBernoulliDensity n

/-- Concrete fourth-moment benchmark at `lam = Real.sqrt 2`:
`∫ x, x ^ 4 ∂bernoulliConvMeasure (Real.sqrt 2) = 7 / 3`. -/
theorem integral_pow_four_bernoulliConvMeasure_sqrt_two :
    ∫ x, x ^ 4 ∂bernoulliConvMeasure (Real.sqrt 2) = 7 / 3 := by
  have h := integral_pow_even_bernoulliConvMeasure_sqrt_two 2
  norm_num at h
  rw [h]
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbp : (s + 1) ^ 6 ≠ 0 := by positivity
  change ((s + 1) ^ 6 - ((s + 1) ^ 6)⁻¹) / (4 * s * 3 * 5) = 7 / 3
  field_simp
  have hp6 : (s + 1) ^ 6 = 99 + 70 * s := by
    linear_combination (s ^ 4 + 6 * s ^ 3 + 17 * s ^ 2 + 32 * s + 49) * hs_sq
  have hp12 : (s + 1) ^ 12 = (99 + 70 * s) ^ 2 := by
    rw [show (s + 1) ^ 12 = ((s + 1) ^ 6) ^ 2 by ring, hp6]
  rw [hp12, hp6]
  linear_combination -4900 * hs_sq

end SilverDensity

end ProbabilityTheory
