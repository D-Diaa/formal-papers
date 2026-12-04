/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Gaussian Fourth-Moment Wick Identities, Quadratic-Form Variance, and Fractional Moments

This module develops fractional centered moments, fourth-moment Isserlis–Wick covariance
identities for Gaussian pairs, and quadratic-form variance identities for Gaussian processes, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fractional absolute centered moments**: evaluation of `∫ ω, |X ω - P[X]| ^ q ∂P` for
   all real `q ≥ 0` under `HasGaussianLaw X P`, centered even-moment identities, and
   `∫ ω, ((X ω - P[X]) ^ 2 - c) ^ 2 ∂P = 2 * Var[X; P] ^ 2 + (Var[X; P] - c) ^ 2`.
2. **Jointly Gaussian fourth-moment Isserlis & squared covariance**: four-variable Isserlis
   identity and the squared Gaussian covariance identity
   `cov[fun ω ↦ (X ω - P[X]) ^ 2, fun ω ↦ (Y ω - P[Y]) ^ 2; P] = 2 * cov[X, Y; P] ^ 2`,
   along with centered specializations `∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P`.
3. **Gaussian process quadratic-form variance**: exact expansion of
   `∫ ω, (∑ i ∈ s, (Z i ω ^ 2 - c i)) ^ 2 ∂P` for any centered finite subfamily of an
   `IsGaussianProcess`, together with diagonal collapse when distinct terms are orthogonal.
4. **Non-vacuity & sharpness witnesses**: explicit correlated bivariate Gaussian evaluation on
   `Fin 2` and a non-Gaussian sharpness counterexample on `TauCeti.Probability.rademacherMeasure`.

## Main definitions

* `ProbabilityTheory.gaussianAbsMomentCoeff`: dimensionless ratio
  `2 ^ (q / 2) * Γ((q + 1) / 2) / √π` for `q`-th absolute centered Gaussian moments.
* `ProbabilityTheory.correlatedBivariateCovMatrix`: symmetric positive semidefinite `2 × 2`
  covariance matrix `[[1, 1 / 2], [1 / 2, 1]]`.

## Main results

* `ProbabilityTheory.gaussianAbsMomentCoeff_def`,
  `ProbabilityTheory.gaussianAbsMomentCoeff_zero`,
  `ProbabilityTheory.gaussianAbsMomentCoeff_two`,
  `ProbabilityTheory.gaussianAbsMomentCoeff_pos`,
  `ProbabilityTheory.integral_abs_sub_rpow_gaussianReal`,
  `ProbabilityTheory.HasGaussianLaw.integrable_abs_sub_rpow`,
  `ProbabilityTheory.HasGaussianLaw.integral_abs_sub_rpow`,
  `ProbabilityTheory.HasGaussianLaw.integral_abs_rpow_of_integral_eq_zero`,
  `ProbabilityTheory.HasGaussianLaw.integral_pow_two_mul_of_integral_eq_zero`,
  `ProbabilityTheory.HasGaussianLaw.integral_sq_sub_const_sq`: fractional absolute centered
  Gaussian moments, centered even moments, and univariate square-variance shift identity.
* `ProbabilityTheory.HasGaussianLaw.integrable_mul_sub_four`,
  `ProbabilityTheory.HasGaussianLaw.integral_mul_four_sub`,
  `ProbabilityTheory.HasGaussianLaw.integrable_sq_mul_sq`,
  `ProbabilityTheory.HasGaussianLaw.integral_sq_mul_sq_sub`,
  `ProbabilityTheory.HasGaussianLaw.covariance_sq_sub`,
  `ProbabilityTheory.HasGaussianLaw.integral_sq_mul_sq`,
  `ProbabilityTheory.HasGaussianLaw.covariance_sq`,
  `ProbabilityTheory.HasGaussianLaw.integral_sq_sub_mul_sq_sub`: jointly Gaussian four-variable
  Isserlis identity and squared covariance identities.
* `ProbabilityTheory.IsGaussianProcess.integral_mul_four_sub`,
  `ProbabilityTheory.IsGaussianProcess.integral_sq_mul_sq_sub`,
  `ProbabilityTheory.IsGaussianProcess.covariance_sq_sub`,
  `ProbabilityTheory.IsGaussianProcess.integral_sq_mul_sq`,
  `ProbabilityTheory.IsGaussianProcess.covariance_sq`,
  `ProbabilityTheory.IsGaussianProcess.integral_sum_sq_sub_sq`,
  `ProbabilityTheory.IsGaussianProcess.integral_sum_sq_sub_sq_of_pairwise_cov_zero`:
  Gaussian-process quadratic-form variance identity and orthogonal diagonal collapse.
* `ProbabilityTheory.correlatedBivariateCovMatrix_def`,
  `ProbabilityTheory.posSemidef_correlatedBivariateCovMatrix`,
  `ProbabilityTheory.covariance_sq_correlatedBivariateGaussian`,
  `ProbabilityTheory.covariance_sq_rademacher_ne`: positive bivariate Gaussian witness and
  non-Gaussian Rademacher sharpness counterexample.

## References

* L. Isserlis, *On a formula for the product-moment coefficient of any order of a normal
  frequency distribution in any number of variables*, Biometrika **12** (1918), 134–139,
  doi:10.1093/biomet/12.1-2.134.
* V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs **62**, American
  Mathematical Society, Providence, RI, 1998, doi:10.1090/surv/062, ISBN 978-0-8218-1054-5.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer Nature Switzerland, 2021, doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61871-1.

## Tags

Gaussian distribution, Wick formula, Isserlis identity, fractional moments, quadratic form, variance
-/

public section

noncomputable section

open MeasureTheory Filter Real Finset
open scoped BigOperators Nat NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Fractional Absolute Centered Moments and Univariate Square Variance -/

section FractionalMoments

/-- Dimensionless coefficient `2 ^ (q / 2) * Γ((q + 1) / 2) / √π` giving the ratio between the
`q`-th absolute centered moment of a Gaussian variable and `Var[X; P] ^ (q / 2)`. -/
@[expose]
def gaussianAbsMomentCoeff (q : ℝ) : ℝ :=
  (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi

/-- Definitional formula for `ProbabilityTheory.gaussianAbsMomentCoeff`. -/
theorem gaussianAbsMomentCoeff_def (q : ℝ) :
    gaussianAbsMomentCoeff q =
      (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi := rfl

/-- At `q = 0`, `gaussianAbsMomentCoeff 0 = 1`. -/
@[simp, grind =]
theorem gaussianAbsMomentCoeff_zero : gaussianAbsMomentCoeff 0 = 1 := by
  rw [gaussianAbsMomentCoeff_def, zero_div, Real.rpow_zero, one_mul, zero_add,
    Real.Gamma_one_half_eq, div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)]

/-- At `q = 2`, `gaussianAbsMomentCoeff 2 = 1`. -/
@[simp, grind =]
theorem gaussianAbsMomentCoeff_two : gaussianAbsMomentCoeff 2 = 1 := by
  rw [gaussianAbsMomentCoeff_def]
  have h1 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by ring
  rw [div_self two_ne_zero, Real.rpow_one, h1, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- For every `q ≥ 0`, `gaussianAbsMomentCoeff q` is strictly positive. -/
theorem gaussianAbsMomentCoeff_pos {q : ℝ} (hq : 0 ≤ q) : 0 < gaussianAbsMomentCoeff q := by
  rw [gaussianAbsMomentCoeff_def]
  have hgam : 0 < Real.Gamma ((q + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact div_pos (mul_pos (by positivity) hgam) (Real.sqrt_pos.mpr Real.pi_pos)

private lemma integrable_abs_rpow_gaussianReal_zero (v : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (gaussianReal 0 v) := by
  let m : ℕ := Nat.ceil q
  have hqm : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm_int : Integrable (fun x : ℝ ↦ x ^ (2 * m)) (gaussianReal 0 v) := by
    have hmem : MemLp (id : ℝ → ℝ) (2 * m : ℕ) (gaussianReal 0 v) :=
      memLp_id_gaussianReal' (μ := 0) (v := v) (2 * m : ℕ) (ENNReal.natCast_ne_top (2 * m))
    simpa [Real.norm_eq_abs, pow_mul, sq_abs] using hmem.integrable_norm_pow'
  refine ((integrable_const (1 : ℝ)).add hm_int).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q), Pi.add_apply]
  rcases le_or_gt |x| 1 with hx | hx
  · exact (Real.rpow_le_one (abs_nonneg x) hx hq).trans
      (le_add_of_nonneg_right (Even.pow_nonneg (even_two_mul m) x))
  · have hq2m : q ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith
    have hpow : |x| ^ ((2 * m : ℕ) : ℝ) = x ^ (2 * m) := by
      rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    calc |x| ^ q ≤ |x| ^ ((2 * m : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hq2m
      _ = x ^ (2 * m) := hpow
      _ ≤ 1 + x ^ (2 * m) := le_add_of_nonneg_left zero_le_one

private lemma integral_abs_rpow_mul_exp_neg_mul_sq {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    ∫ x : ℝ, |x| ^ q * Real.exp (-b * x ^ 2) =
      b ^ (-(q + 1) / 2) * Real.Gamma ((q + 1) / 2) := by
  calc
    _ = ∫ x : ℝ, (fun y : ℝ ↦ y ^ q * Real.exp (-b * y ^ 2)) |x| := by
      congr with x
      simp [sq_abs]
    _ = 2 * ∫ x : ℝ in Set.Ioi 0, x ^ q * Real.exp (-b * x ^ 2) :=
      integral_comp_abs (f := fun y : ℝ ↦ y ^ q * Real.exp (-b * y ^ 2))
    _ = _ := by
      have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := b) two_pos hq hb
      have h' : ∫ x : ℝ in Set.Ioi 0, x ^ q * Real.exp (-b * x ^ 2) =
          b ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2) := by
        rw [← h]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [Real.rpow_two]
      rw [h']
      ring

/-- Exact `q`-th absolute centered moment of `gaussianReal m v` for every real `q ≥ 0`. -/
theorem integral_abs_sub_rpow_gaussianReal (m : ℝ) (v : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    ∫ x, |x - m| ^ q ∂gaussianReal m v = (v : ℝ) ^ (q / 2) * gaussianAbsMomentCoeff q := by
  by_cases hv : v = 0
  · subst v
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      simp [Real.zero_rpow hq0, Real.zero_rpow (div_ne_zero hqpos.ne' two_ne_zero)]
  · have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    calc
      _ = ∫ x, |x| ^ q ∂(gaussianReal m v).map (fun x ↦ x - m) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ x, |x| ^ q ∂gaussianReal 0 v := by simp [gaussianReal_map_sub_const]
      _ = ∫ x, gaussianPDFReal 0 v x * |x| ^ q := integral_gaussianReal_eq_integral_smul hv
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          ∫ x : ℝ, |x| ^ q * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2) := by
        rw [← integral_const_mul]
        congr with x
        have hexp : -x ^ 2 / (2 * (v : ℝ)) = -(2 * (v : ℝ))⁻¹ * x ^ 2 := by ring
        simp only [gaussianPDFReal_def, sub_zero, hexp]
        ring
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          ((2 * (v : ℝ))⁻¹ ^ (-(q + 1) / 2) * Real.Gamma ((q + 1) / 2)) := by
        rw [integral_abs_rpow_mul_exp_neg_mul_sq (by linarith) (inv_pos.mpr (mul_pos two_pos hv'))]
      _ = (v : ℝ) ^ (q / 2) * gaussianAbsMomentCoeff q := by
        have h2v : 0 < 2 * (v : ℝ) := mul_pos two_pos hv'
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [gaussianAbsMomentCoeff_def, show 2 * Real.pi * (v : ℝ) = Real.pi * (2 * (v : ℝ)) by
          ring, Real.sqrt_mul hpi.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          show -((q : ℝ) + 1) / 2 = -((q + 1) / 2) by ring, Real.inv_rpow h2v.le,
          Real.rpow_neg h2v.le, inv_inv, show (q + 1) / 2 = q / 2 + 1 / 2 by ring,
          Real.rpow_add h2v]
        simp_rw [Real.mul_rpow zero_le_two hv'.le]
        have h2s : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        have hvs : (v : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv' _).ne'
        have hsp : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
        field_simp

/-- Under `HasGaussianLaw X P`, `|X - P[X]| ^ q` is integrable for every real `q ≥ 0`. -/
theorem HasGaussianLaw.integrable_abs_sub_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω ↦ |X ω - P[X]| ^ q) P := by
  have hcomp : Integrable (fun x : ℝ ↦ |x| ^ q) (gaussianReal 0 Var[X; P].toNNReal) :=
    integrable_abs_rpow_gaussianReal_zero Var[X; P].toNNReal hq
  have hmap : P.map (fun ω ↦ X ω - P[X]) = gaussianReal 0 Var[X; P].toNNReal := by
    have hsub : (fun ω ↦ X ω - P[X]) = (fun x ↦ x - P[X]) ∘ X := rfl
    rw [hsub, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable,
      hX.map_eq_gaussianReal, gaussianReal_map_sub_const]
    simp
  rw [← hmap] at hcomp
  exact hcomp.comp_aemeasurable (hX.aemeasurable.sub_const _)

/-- Exact `q`-th absolute centered moment under `HasGaussianLaw X P`:
`∫ ω, |X ω - P[X]| ^ q ∂P = Var[X; P] ^ (q / 2) * gaussianAbsMomentCoeff q`. -/
theorem HasGaussianLaw.integral_abs_sub_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) {q : ℝ} (hq : 0 ≤ q) :
    ∫ ω, |X ω - P[X]| ^ q ∂P = Var[X; P] ^ (q / 2) * gaussianAbsMomentCoeff q := by
  calc
    _ = ∫ x, |x - P[X]| ^ q ∂(P.map X) := by
      rw [integral_map hX.aemeasurable (by fun_prop)]
    _ = ∫ x, |x - P[X]| ^ q ∂gaussianReal P[X] Var[X; P].toNNReal := by
      rw [hX.map_eq_gaussianReal]
    _ = (Var[X; P].toNNReal : ℝ) ^ (q / 2) * gaussianAbsMomentCoeff q :=
      integral_abs_sub_rpow_gaussianReal P[X] Var[X; P].toNNReal hq
    _ = Var[X; P] ^ (q / 2) * gaussianAbsMomentCoeff q := by
      rw [Real.coe_toNNReal _ (variance_nonneg X P)]

/-- For centered Gaussian `X` (`∫ ω, X ω ∂P = 0`) and `q ≥ 0`,
`∫ ω, |X ω| ^ q ∂P = (∫ ω, X ω ^ 2 ∂P) ^ (q / 2) * gaussianAbsMomentCoeff q`. -/
theorem HasGaussianLaw.integral_abs_rpow_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hX0 : ∫ ω, X ω ∂P = 0)
    {q : ℝ} (hq : 0 ≤ q) :
    ∫ ω, |X ω| ^ q ∂P = (∫ ω, X ω ^ 2 ∂P) ^ (q / 2) * gaussianAbsMomentCoeff q := by
  have hvar : Var[X; P] = ∫ ω, X ω ^ 2 ∂P := variance_of_integral_eq_zero hX.aemeasurable hX0
  simpa [hX0, hvar] using hX.integral_abs_sub_rpow hq

/-- For centered Gaussian `X` (`∫ ω, X ω ∂P = 0`) and `n : ℕ`,
`∫ ω, X ω ^ (2 * n) ∂P = (∫ ω, X ω ^ 2 ∂P) ^ n * (2 * n - 1 : ℕ)‼`. -/
theorem HasGaussianLaw.integral_pow_two_mul_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hX0 : ∫ ω, X ω ∂P = 0) (n : ℕ) :
    ∫ ω, X ω ^ (2 * n) ∂P = (∫ ω, X ω ^ 2 ∂P) ^ n * (2 * n - 1 : ℕ)‼ := by
  have hvar : Var[X; P] = ∫ ω, X ω ^ 2 ∂P := variance_of_integral_eq_zero hX.aemeasurable hX0
  have hcomp : ∫ ω, X ω ^ (2 * n) ∂P =
      ∫ x, (x - P[X]) ^ (2 * n) ∂gaussianReal P[X] Var[X; P].toNNReal := by
    rw [← hX.map_eq_gaussianReal, integral_map hX.aemeasurable (by fun_prop), hX0]
    simp
  rw [hcomp, TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal,
    Real.coe_toNNReal _ (variance_nonneg X P), hvar]

private lemma integrable_pow_four_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ f ω ^ 4) P := by
  refine (hf.integrable_norm_pow' (p := 4)).congr (ae_of_all _ fun ω ↦ ?_)
  change |f ω| ^ (4 : ℕ) = f ω ^ 4
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

private lemma memLp_sq_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ f ω ^ 2) 2 P := by
  refine (memLp_two_iff_integrable_sq
    ((hf.aemeasurable.pow_const 2).aestronglyMeasurable)).2 ?_
  exact (integrable_pow_four_of_memLp hf).congr (ae_of_all _ fun ω ↦ by ring)

/-- Exact variance-shift formula for the square of a Gaussian random variable:
`∫ ω, ((X ω - P[X]) ^ 2 - c) ^ 2 ∂P = 2 * Var[X; P] ^ 2 + (Var[X; P] - c) ^ 2`. -/
theorem HasGaussianLaw.integral_sq_sub_const_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) (c : ℝ) :
    ∫ ω, ((X ω - P[X]) ^ 2 - c) ^ 2 ∂P = 2 * Var[X; P] ^ 2 + (Var[X; P] - c) ^ 2 := by
  have := hX.isProbabilityMeasure
  have h2 : Integrable (fun ω ↦ (X ω - P[X]) ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (hX.memLp_two.sub (memLp_const P[X])).integrable_norm_pow (by norm_num)
  have h4 : Integrable (fun ω ↦ (X ω - P[X]) ^ 4) P :=
    integrable_pow_four_of_memLp ((hX.memLp (p := 4) (by simp)).sub (memLp_const P[X]))
  have hI2 : ∫ ω, (X ω - P[X]) ^ 2 ∂P = Var[X; P] := by rw [variance_eq_integral hX.aemeasurable]
  have hI4 : ∫ ω, (X ω - P[X]) ^ 4 ∂P = 3 * Var[X; P] ^ 2 := by
    have hm : ∫ ω, (X ω - P[X]) ^ 4 ∂P = ∫ x, (x - P[X]) ^ 4 ∂(P.map X) :=
      (integral_map hX.aemeasurable (f := fun x : ℝ ↦ (x - P[X]) ^ 4) (by fun_prop)).symm
    rw [hm, hX.map_eq_gaussianReal, TauCeti.Probability.integral_sub_pow_four_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg X P)]
  have hexp : (fun ω ↦ ((X ω - P[X]) ^ 2 - c) ^ 2) =
      fun ω ↦ ((X ω - P[X]) ^ 4 - 2 * c * (X ω - P[X]) ^ 2) + c ^ 2 := by
    ext ω; ring
  have h2c : Integrable (fun ω ↦ 2 * c * (X ω - P[X]) ^ 2) P := h2.const_mul (2 * c)
  rw [hexp, integral_add (f := fun ω ↦ (X ω - P[X]) ^ 4 - 2 * c * (X ω - P[X]) ^ 2)
      (g := fun _ ↦ c ^ 2) (h4.sub h2c) (integrable_const _),
    integral_sub (f := fun ω ↦ (X ω - P[X]) ^ 4) (g := fun ω ↦ 2 * c * (X ω - P[X]) ^ 2) h4 h2c,
    integral_const_mul, integral_const, MeasureTheory.probReal_univ, one_smul, hI4, hI2]
  ring

end FractionalMoments

/-! ### 2. Jointly Gaussian Fourth-Moment Isserlis Identity & Squared Covariance -/

section JointlyGaussianWick

private abbrev projPair11 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))

private abbrev projPair12 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))

private abbrev projPair21 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

private abbrev projPair22 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

private lemma covarianceBilinDual_projPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → ((ℝ × ℝ) × (ℝ × ℝ))} (hΦ : HasGaussianLaw Φ P)
    (L₁ L₂ : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ) :
    covarianceBilinDual (P.map Φ) L₁ L₂ = cov[L₁ ∘ Φ, L₂ ∘ Φ; P] := by
  have hG : IsGaussian (P.map Φ) := hΦ.isGaussian_map
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id, covariance, covariance,
    integral_map hΦ.aemeasurable L₁.continuous.aestronglyMeasurable,
    integral_map hΦ.aemeasurable L₂.continuous.aestronglyMeasurable]
  rw [integral_map hΦ.aemeasurable]
  · rfl
  · exact ((L₁.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
      (L₂.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const))

/-- Any four-variable jointly Gaussian centered product is integrable. -/
theorem HasGaussianLaw.integrable_mul_sub_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ X₃ X₄ : Ω → ℝ}
    (hX : HasGaussianLaw (fun ω ↦ ((X₁ ω, X₂ ω), (X₃ ω, X₄ ω))) P) :
    Integrable
      (fun ω ↦ (X₁ ω - P[X₁]) * (X₂ ω - P[X₂]) * (X₃ ω - P[X₃]) * (X₄ ω - P[X₄])) P := by
  let Φ := fun ω ↦ ((X₁ ω, X₂ ω), (X₃ ω, X₄ ω))
  have hG : IsGaussian (P.map Φ) := hX.isGaussian_map
  let L : Fin 4 → ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    ![projPair11, projPair12, projPair21, projPair22]
  let c : Fin 4 → ℝ := ![-P[X₁], -P[X₂], -P[X₃], -P[X₄]]
  have hint := IsGaussian.integrable_prod_clm (P.map Φ) Finset.univ L c
  have hback : Integrable (fun ω ↦ ∏ i : Fin 4, (L i (Φ ω) + c i)) P :=
    hint.comp_aemeasurable hX.aemeasurable
  refine hback.congr (ae_of_all _ fun ω ↦ ?_)
  simp [L, c, Φ, projPair11, projPair12, projPair21, projPair22, Fin.prod_univ_four,
    sub_eq_add_neg, mul_assoc]

/-- **Fourth-moment Isserlis identity for any four jointly Gaussian real random variables**:
`∫ ω, ∏ k, (X_k ω - P[X_k]) ∂P` equals the sum over the three pair partitions of covariances. -/
theorem HasGaussianLaw.integral_mul_four_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ X₃ X₄ : Ω → ℝ}
    (hX : HasGaussianLaw (fun ω ↦ ((X₁ ω, X₂ ω), (X₃ ω, X₄ ω))) P) :
    ∫ ω, (X₁ ω - P[X₁]) * (X₂ ω - P[X₂]) * (X₃ ω - P[X₃]) * (X₄ ω - P[X₄]) ∂P =
      cov[X₁, X₂; P] * cov[X₃, X₄; P] + cov[X₁, X₃; P] * cov[X₂, X₄; P] +
        cov[X₁, X₄; P] * cov[X₂, X₃; P] := by
  let Φ := fun ω ↦ ((X₁ ω, X₂ ω), (X₃ ω, X₄ ω))
  have hG : IsGaussian (P.map Φ) := hX.isGaussian_map
  have hm (L : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ) :
      L ((P.map Φ)[id]) = P[L ∘ Φ] := by
    have hint := L.integral_comp_comm (IsGaussian.integrable_id (μ := P.map Φ))
    simpa [Φ, integral_map hX.aemeasurable L.continuous.aestronglyMeasurable] using hint.symm
  have hmap := IsGaussian.integral_mul_mul_mul_sub_dual (P.map Φ)
    projPair11 projPair12 projPair21 projPair22
  have hrew : (∫ x, projPair11 (x - (P.map Φ)[id]) * projPair12 (x - (P.map Φ)[id]) *
      projPair21 (x - (P.map Φ)[id]) * projPair22 (x - (P.map Φ)[id]) ∂(P.map Φ)) =
      ∫ ω, (X₁ ω - P[X₁]) * (X₂ ω - P[X₂]) * (X₃ ω - P[X₃]) * (X₄ ω - P[X₄]) ∂P := by
    rw [integral_map hX.aemeasurable]
    · congr with ω
      simp only [map_sub, hm projPair11, hm projPair12, hm projPair21, hm projPair22]
      rfl
    · exact (by fun_prop : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
        projPair11 (x - (P.map Φ)[id]) * projPair12 (x - (P.map Φ)[id]) *
          projPair21 (x - (P.map Φ)[id]) * projPair22 (x - (P.map Φ)[id])).aestronglyMeasurable
  rw [hrew] at hmap
  repeat rw [covarianceBilinDual_projPair hX] at hmap
  exact hmap

private lemma hasGaussianLaw_dupPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    HasGaussianLaw (fun ω ↦ ((X ω, X ω), (Y ω, Y ω))) P :=
  hXY.map
    { toFun := fun p : ℝ × ℝ ↦ ((p.1, p.1), (p.2, p.2))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by fun_prop }

/-- For jointly Gaussian `(X, Y)`, `(X - P[X]) ^ 2 * (Y - P[Y]) ^ 2` and `X ^ 2 * Y ^ 2` are
integrable. -/
theorem HasGaussianLaw.integrable_sq_mul_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    Integrable (fun ω ↦ X ω ^ 2 * Y ω ^ 2) P ∧
      Integrable (fun ω ↦ (X ω - P[X]) ^ 2 * (Y ω - P[Y]) ^ 2) P := by
  have := hXY.isProbabilityMeasure
  have hXsq2 := memLp_sq_two_of_memLp_four (hXY.fst.memLp (p := 4) (by simp))
  have hYsq2 := memLp_sq_two_of_memLp_four (hXY.snd.memLp (p := 4) (by simp))
  have h1 : Integrable (fun ω ↦ X ω ^ 2 * Y ω ^ 2) P := hXsq2.integrable_mul hYsq2
  have h2 : Integrable (fun ω ↦ (X ω - P[X]) ^ 2 * (Y ω - P[Y]) ^ 2) P := by
    simpa [pow_two, mul_assoc] using (hasGaussianLaw_dupPair hXY).integrable_mul_sub_four
  exact ⟨h1, h2⟩

/-- **Fourth-moment product formula for jointly Gaussian squares**:
`∫ ω, (X ω - P[X]) ^ 2 * (Y ω - P[Y]) ^ 2 ∂P = Var[X; P] * Var[Y; P] + 2 * cov[X, Y; P] ^ 2`. -/
theorem HasGaussianLaw.integral_sq_mul_sq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    ∫ ω, (X ω - P[X]) ^ 2 * (Y ω - P[Y]) ^ 2 ∂P =
      Var[X; P] * Var[Y; P] + 2 * cov[X, Y; P] ^ 2 := by
  have h4 := (hasGaussianLaw_dupPair hXY).integral_mul_four_sub
  rw [show (fun ω ↦ (X ω - P[X]) ^ 2 * (Y ω - P[Y]) ^ 2) =
      fun ω ↦ (X ω - P[X]) * (X ω - P[X]) * (Y ω - P[Y]) * (Y ω - P[Y]) by
    ext ω; ring, h4, covariance_self hXY.fst.aemeasurable, covariance_self hXY.snd.aemeasurable]
  ring

/-- **Bilinear covariance of squared Gaussian variables**:
`cov[fun ω ↦ (X ω - P[X]) ^ 2, fun ω ↦ (Y ω - P[Y]) ^ 2; P] = 2 * cov[X, Y; P] ^ 2`. -/
theorem HasGaussianLaw.covariance_sq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    cov[fun ω ↦ (X ω - P[X]) ^ 2, fun ω ↦ (Y ω - P[Y]) ^ 2; P] = 2 * cov[X, Y; P] ^ 2 := by
  have := hXY.isProbabilityMeasure
  have hX2 : MemLp (fun ω ↦ (X ω - P[X]) ^ 2) 2 P :=
    memLp_sq_two_of_memLp_four ((hXY.fst.memLp (p := 4) (by simp)).sub (memLp_const P[X]))
  have hY2 : MemLp (fun ω ↦ (Y ω - P[Y]) ^ 2) 2 P :=
    memLp_sq_two_of_memLp_four ((hXY.snd.memLp (p := 4) (by simp)).sub (memLp_const P[Y]))
  rw [covariance_eq_sub hX2 hY2, Pi.mul_def]
  rw [hXY.integral_sq_mul_sq_sub, ← variance_eq_integral hXY.fst.aemeasurable,
    ← variance_eq_integral hXY.snd.aemeasurable]
  ring

/-- Centered fourth-moment product formula: when `∫ ω, X ω ∂P = 0` and `∫ ω, Y ω ∂P = 0`,
`∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P =
  (∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) + 2 * (∫ ω, X ω * Y ω ∂P) ^ 2`. -/
theorem HasGaussianLaw.integral_sq_mul_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P =
      (∫ ω, X ω ^ 2 ∂P) * (∫ ω, Y ω ^ 2 ∂P) + 2 * (∫ ω, X ω * Y ω ∂P) ^ 2 := by
  have h := hXY.integral_sq_mul_sq_sub
  rw [variance_of_integral_eq_zero hXY.fst.aemeasurable hX0,
    variance_of_integral_eq_zero hXY.snd.aemeasurable hY0] at h
  simpa [covariance, hX0, hY0] using h

/-- Centered covariance of squares: `cov[fun ω ↦ X ω ^ 2, fun ω ↦ Y ω ^ 2; P] =
2 * (∫ ω, X ω * Y ω ∂P) ^ 2`. -/
theorem HasGaussianLaw.covariance_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    cov[fun ω ↦ X ω ^ 2, fun ω ↦ Y ω ^ 2; P] = 2 * (∫ ω, X ω * Y ω ∂P) ^ 2 := by
  simpa [covariance, hX0, hY0] using hXY.covariance_sq_sub

/-- Cross-expectation of deterministically shifted centered Gaussian squares:
`∫ ω, (X ω ^ 2 - c₁) * (Y ω ^ 2 - c₂) ∂P =
(∫ ω, X ω ^ 2 ∂P - c₁) * (∫ ω, Y ω ^ 2 ∂P - c₂) + 2 * (∫ ω, X ω * Y ω ∂P) ^ 2`. -/
theorem HasGaussianLaw.integral_sq_sub_mul_sq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) (c₁ c₂ : ℝ) :
    ∫ ω, (X ω ^ 2 - c₁) * (Y ω ^ 2 - c₂) ∂P =
      (∫ ω, X ω ^ 2 ∂P - c₁) * (∫ ω, Y ω ^ 2 ∂P - c₂) + 2 * (∫ ω, X ω * Y ω ∂P) ^ 2 := by
  have := hXY.isProbabilityMeasure
  have hsqXY := hXY.integrable_sq_mul_sq.1
  have hXsq : Integrable (fun ω ↦ X ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hXY.fst.memLp_two.integrable_norm_pow (by norm_num)
  have hYsq : Integrable (fun ω ↦ Y ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hXY.snd.memLp_two.integrable_norm_pow (by norm_num)
  have hexp : (fun ω ↦ (X ω ^ 2 - c₁) * (Y ω ^ 2 - c₂)) =
      fun ω ↦ ((X ω ^ 2 * Y ω ^ 2 - c₂ * X ω ^ 2) - c₁ * Y ω ^ 2) + c₁ * c₂ := by
    ext ω; ring
  have hc2X : Integrable (fun ω ↦ c₂ * X ω ^ 2) P := hXsq.const_mul c₂
  have hc1Y : Integrable (fun ω ↦ c₁ * Y ω ^ 2) P := hYsq.const_mul c₁
  rw [hexp,
    integral_add (f := fun ω ↦ (X ω ^ 2 * Y ω ^ 2 - c₂ * X ω ^ 2) - c₁ * Y ω ^ 2)
      (g := fun _ ↦ c₁ * c₂) ((hsqXY.sub hc2X).sub hc1Y) (integrable_const _),
    integral_sub (f := fun ω ↦ X ω ^ 2 * Y ω ^ 2 - c₂ * X ω ^ 2)
      (g := fun ω ↦ c₁ * Y ω ^ 2) (hsqXY.sub hc2X) hc1Y,
    integral_sub (f := fun ω ↦ X ω ^ 2 * Y ω ^ 2) (g := fun ω ↦ c₂ * X ω ^ 2) hsqXY hc2X,
    integral_const_mul, integral_const_mul, integral_const, MeasureTheory.probReal_univ,
    one_smul, hXY.integral_sq_mul_sq hX0 hY0]
  ring

end JointlyGaussianWick

/-! ### 3. Gaussian-Process Wick Identities and Quadratic-Form Variance -/

section GaussianProcessWick

private lemma hasGaussianLaw_four_of_isGaussianProcess {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P) (i₁ i₂ i₃ i₄ : ι) :
    HasGaussianLaw (fun ω ↦ ((Z i₁ ω, Z i₂ ω), (Z i₃ ω, Z i₄ ω))) P := by
  classical
  let I : Finset ι := {i₁, i₂, i₃, i₄}
  let L : (I → ℝ) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toFun := fun x ↦ ((x ⟨i₁, by simp [I]⟩, x ⟨i₂, by simp [I]⟩),
        (x ⟨i₃, by simp [I]⟩, x ⟨i₄, by simp [I]⟩))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (hZ.hasGaussianLaw I).map L

/-- Fourth-moment Isserlis identity for arbitrary four coordinates of a real `IsGaussianProcess`.
-/
theorem IsGaussianProcess.integral_mul_four_sub {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P) (i₁ i₂ i₃ i₄ : ι) :
    ∫ ω, (Z i₁ ω - P[Z i₁]) * (Z i₂ ω - P[Z i₂]) *
        (Z i₃ ω - P[Z i₃]) * (Z i₄ ω - P[Z i₄]) ∂P =
      cov[Z i₁, Z i₂; P] * cov[Z i₃, Z i₄; P] + cov[Z i₁, Z i₃; P] * cov[Z i₂, Z i₄; P] +
        cov[Z i₁, Z i₄; P] * cov[Z i₂, Z i₃; P] :=
  (hasGaussianLaw_four_of_isGaussianProcess hZ i₁ i₂ i₃ i₄).integral_mul_four_sub

/-- Fourth-moment product formula for squares of two coordinates of a real `IsGaussianProcess`. -/
theorem IsGaussianProcess.integral_sq_mul_sq_sub {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P) (i j : ι) :
    ∫ ω, (Z i ω - P[Z i]) ^ 2 * (Z j ω - P[Z j]) ^ 2 ∂P =
      Var[Z i; P] * Var[Z j; P] + 2 * cov[Z i, Z j; P] ^ 2 :=
  (hZ.hasGaussianLaw_prodMk (s := i) (t := j)).integral_sq_mul_sq_sub

/-- Bilinear covariance of squares of two coordinates of a real `IsGaussianProcess`:
`cov[fun ω ↦ (Z i ω - P[Z i]) ^ 2, fun ω ↦ (Z j ω - P[Z j]) ^ 2; P] = 2 * cov[Z i, Z j; P] ^ 2`.
-/
theorem IsGaussianProcess.covariance_sq_sub {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P) (i j : ι) :
    cov[fun ω ↦ (Z i ω - P[Z i]) ^ 2, fun ω ↦ (Z j ω - P[Z j]) ^ 2; P] =
      2 * cov[Z i, Z j; P] ^ 2 :=
  (hZ.hasGaussianLaw_prodMk (s := i) (t := j)).covariance_sq_sub

/-- Centered fourth-moment product formula for squares of two coordinates of an `IsGaussianProcess`.
-/
theorem IsGaussianProcess.integral_sq_mul_sq {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P) {i j : ι}
    (hi : ∫ ω, Z i ω ∂P = 0) (hj : ∫ ω, Z j ω ∂P = 0) :
    ∫ ω, Z i ω ^ 2 * Z j ω ^ 2 ∂P =
      (∫ ω, Z i ω ^ 2 ∂P) * (∫ ω, Z j ω ^ 2 ∂P) + 2 * (∫ ω, Z i ω * Z j ω ∂P) ^ 2 :=
  (hZ.hasGaussianLaw_prodMk (s := i) (t := j)).integral_sq_mul_sq hi hj

/-- Centered covariance of squares for two coordinates of a real `IsGaussianProcess`. -/
theorem IsGaussianProcess.covariance_sq {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P) {i j : ι}
    (hi : ∫ ω, Z i ω ∂P = 0) (hj : ∫ ω, Z j ω ∂P = 0) :
    cov[fun ω ↦ Z i ω ^ 2, fun ω ↦ Z j ω ^ 2; P] = 2 * (∫ ω, Z i ω * Z j ω ∂P) ^ 2 :=
  (hZ.hasGaussianLaw_prodMk (s := i) (t := j)).covariance_sq hi hj

/-- **Second moment of finite sums of shifted centered Gaussian squares**: for any centered
finite subfamily `(Z i)_{i ∈ s}` of a real Gaussian process and any shift sequence `c : ι → ℝ`,
`∫ ω, (∑ i ∈ s, (Z i ω ^ 2 - c i)) ^ 2 ∂P =
(∑ i ∈ s, (∫ ω, Z i ω ^ 2 ∂P - c i)) ^ 2 + 2 * ∑ i ∈ s, ∑ j ∈ s, (∫ ω, Z i ω * Z j ω ∂P) ^ 2`.
-/
theorem IsGaussianProcess.integral_sum_sq_sub_sq {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (s : Finset ι) (h0 : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0) (c : ι → ℝ) :
    ∫ ω, (∑ i ∈ s, (Z i ω ^ 2 - c i)) ^ 2 ∂P =
      (∑ i ∈ s, (∫ ω, Z i ω ^ 2 ∂P - c i)) ^ 2 +
        2 * ∑ i ∈ s, ∑ j ∈ s, (∫ ω, Z i ω * Z j ω ∂P) ^ 2 := by
  have := hZ.isProbabilityMeasure
  have hint_prod (i j : ι) : Integrable (fun ω ↦ (Z i ω ^ 2 - c i) * (Z j ω ^ 2 - c j)) P := by
    have hZ2 (k : ι) : Integrable (fun ω ↦ Z k ω ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (hZ.hasGaussianLaw_eval k).memLp_two.integrable_norm_pow (by norm_num)
    have hprod : Integrable (fun ω ↦ Z i ω ^ 2 * Z j ω ^ 2) P :=
      (hZ.hasGaussianLaw_prodMk (s := i) (t := j)).integrable_sq_mul_sq.1
    refine ((hprod.sub ((hZ2 i).const_mul (c j))).sub ((hZ2 j).const_mul (c i))).add
        (integrable_const (c i * c j)) |>.congr
          (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hsum : (fun ω ↦ (∑ i ∈ s, (Z i ω ^ 2 - c i)) ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, (Z i ω ^ 2 - c i) * (Z j ω ^ 2 - c j) := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [hsum, integral_finsetSum s (fun i _ ↦ integrable_finsetSum s fun j _ ↦ hint_prod i j)]
  simp_rw [integral_finsetSum s (fun j _ ↦ hint_prod _ j)]
  have hpair : ∑ i ∈ s, ∑ j ∈ s, ∫ ω, (Z i ω ^ 2 - c i) * (Z j ω ^ 2 - c j) ∂P =
      ∑ i ∈ s, ∑ j ∈ s, ((∫ ω, Z i ω ^ 2 ∂P - c i) * (∫ ω, Z j ω ^ 2 ∂P - c j) +
        2 * (∫ ω, Z i ω * Z j ω ∂P) ^ 2) := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    exact (hZ.hasGaussianLaw_prodMk (s := i) (t := j)).integral_sq_sub_mul_sq_sub
      (h0 i hi) (h0 j hj) (c i) (c j)
  rw [hpair]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← sq]

/-- Diagonal collapse of `IsGaussianProcess.integral_sum_sq_sub_sq` when distinct terms in `s`
are pairwise orthogonal (`∫ ω, Z i ω * Z j ω ∂P = 0` for `i ≠ j`). -/
theorem IsGaussianProcess.integral_sum_sq_sub_sq_of_pairwise_cov_zero {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (s : Finset ι) (h0 : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0) (c : ι → ℝ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, Z i ω * Z j ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, (Z i ω ^ 2 - c i)) ^ 2 ∂P =
      (∑ i ∈ s, (∫ ω, Z i ω ^ 2 ∂P - c i)) ^ 2 +
        2 * ∑ i ∈ s, (∫ ω, Z i ω ^ 2 ∂P) ^ 2 := by
  classical
  rw [hZ.integral_sum_sq_sub_sq s h0 c]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j hj hne ↦ by simp [horth i hi j hj hne.symm])
    (fun hni ↦ (hni hi).elim)]
  simp_rw [sq]

end GaussianProcessWick

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Symmetric correlated `2 × 2` covariance matrix `[[1, 1 / 2], [1 / 2, 1]]` constructed via
`Matrix.of`. -/
@[expose]
def correlatedBivariateCovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 1 / 2

/-- Definitional formula for `ProbabilityTheory.correlatedBivariateCovMatrix`. -/
theorem correlatedBivariateCovMatrix_def :
    correlatedBivariateCovMatrix = Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 1 / 2 := rfl

/-- `correlatedBivariateCovMatrix` is positive semidefinite. -/
theorem posSemidef_correlatedBivariateCovMatrix : correlatedBivariateCovMatrix.PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [correlatedBivariateCovMatrix]
  · have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * correlatedBivariateCovMatrix i j * xj) =
        (x 0 + x 1) ^ 2 / 2 + (x 0 ^ 2 + x 1 ^ 2) / 2 := by
      simp [Finsupp.sum_fintype, correlatedBivariateCovMatrix, Fin.sum_univ_two]
      ring
    rw [hquad]
    positivity

/-- Positive non-vacuity witness: under the centered bivariate Gaussian with covariance
`correlatedBivariateCovMatrix`, `cov[(x 0) ^ 2, (x 1) ^ 2] = 1 / 2` and
`∫ x, (x 0) ^ 2 * (x 1) ^ 2 = 3 / 2`. -/
theorem covariance_sq_correlatedBivariateGaussian :
    cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2,
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2;
        multivariateGaussian 0 correlatedBivariateCovMatrix] = 1 / 2 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), (x 0) ^ 2 * (x 1) ^ 2
          ∂multivariateGaussian 0 correlatedBivariateCovMatrix = 3 / 2 := by
  let μ := multivariateGaussian 0 correlatedBivariateCovMatrix
  have hLaw : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) μ := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
    exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map L
  have hS := posSemidef_correlatedBivariateCovMatrix
  have hm0 : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ∂μ = 0 := by
    simp [μ]
  have hm1 : ∫ x : EuclideanSpace ℝ (Fin 2), x 1 ∂μ = 0 := by
    simp [μ]
  have hcov (i j : Fin 2) : ∫ x : EuclideanSpace ℝ (Fin 2), x i * x j ∂μ =
      correlatedBivariateCovMatrix i j := by
    have hcv := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS i j
    have hmi := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) correlatedBivariateCovMatrix i
    have hmj := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) correlatedBivariateCovMatrix j
    rw [covariance, hmi, hmj] at hcv
    simpa [μ] using hcv
  have hsq (i : Fin 2) : ∫ x : EuclideanSpace ℝ (Fin 2), (x i) ^ 2 ∂μ =
      correlatedBivariateCovMatrix i i := by
    simpa [sq] using hcov i i
  refine ⟨?_, ?_⟩
  · rw [hLaw.covariance_sq hm0 hm1, hcov 0 1]
    norm_num [correlatedBivariateCovMatrix]
  · rw [hLaw.integral_sq_mul_sq hm0 hm1, hsq 0, hsq 1, hcov 0 1]
    norm_num [correlatedBivariateCovMatrix]

/-- Hypothesis-sharpness witness: under `TauCeti.Probability.rademacherMeasure`, the variable `id`
is centered with variance `1`, yet `cov[fun x ↦ x ^ 2, fun x ↦ x ^ 2] = 0 ≠ 2 * cov[id, id] ^ 2`,
demonstrating that joint Gaussianity is indispensable in Theorem
`HasGaussianLaw.covariance_sq_sub`. -/
theorem covariance_sq_rademacher_ne :
    cov[fun x : ℝ ↦ x ^ 2, fun x : ℝ ↦ x ^ 2; TauCeti.Probability.rademacherMeasure] ≠
      2 * cov[id, id; TauCeti.Probability.rademacherMeasure] ^ 2 := by
  have hcov_sq : cov[fun x : ℝ ↦ x ^ 2, fun x : ℝ ↦ x ^ 2;
      TauCeti.Probability.rademacherMeasure] = 0 := by
    simp [covariance, TauCeti.Probability.integral_rademacherMeasure]
    ring
  have hcov_id : cov[id, id; TauCeti.Probability.rademacherMeasure] = 1 := by
    simp [covariance, TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  rw [hcov_sq, hcov_id]
  norm_num

end Witnesses

end ProbabilityTheory
