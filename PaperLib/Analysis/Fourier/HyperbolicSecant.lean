/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.HyperbolicSecant.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier Transform and Characteristic Function of the Hyperbolic Secant

This module evaluates the Fourier integral of the hyperbolic secant kernel `x ↦ (cosh (π * x))⁻¹`
via Euler's Beta integral and reflection formula, proves that `x ↦ ((cosh (π * x))⁻¹ : ℂ)` is a
fixed point of the Euclidean Fourier transform `𝓕`, derives the rescaled hyperbolic secant Fourier
transform for arbitrary scale `β > 0`, and computes the closed-form characteristic function of the
standard hyperbolic secant probability measure `ProbabilityTheory.hyperbolicSecantMeasure`.

## Mathematical overview

1. **Integrability and normalization**: rescaling
   `ProbabilityTheory.integrable_hyperbolicSecantPDFReal` and
   `ProbabilityTheory.integral_hyperbolicSecantPDFReal` by `π` yields
   `∫ x : ℝ, (cosh (π * x))⁻¹ = 1` and dominated complex integrability against `exp (i * ω * x)`.
2. **Beta-function evaluation**: for any real frequency `ω`, setting
   `s = 1 / 2 + i * ω / (2 * π)` gives `s.re = (1 - s).re = 1 / 2 > 0` and
   `B(s, 1 - s) = Γ(s) * Γ(1 - s) = π / sin(π * s) = π / cosh(ω / 2)`.
   Pulling back `B(s, 1 - s) = ∫ u in (0, 1), u ^ (s - 1) * (1 - u) ^ (-s)` along the logistic
   diffeomorphism `φ(x) = (1 + exp (-2 * π * x))⁻¹` yields
   `∫ x : ℝ, exp (i * ω * x) * (cosh (π * x))⁻¹ = (cosh (ω / 2))⁻¹`.
3. **Cosine transform, Fourier self-duality, rescaled weights, and characteristic function**:
   taking real parts gives `∫ x : ℝ, cos (ω * x) * (cosh (π * x))⁻¹ = (cosh (ω / 2))⁻¹`;
   specializing `ω = -2 * π * w` proves `𝓕 (fun x ↦ ((cosh (π * x))⁻¹ : ℂ)) w = (cosh (π * w))⁻¹`;
   rescaling by `2 / β` (`β > 0`) evaluates the scale-`β` hyperbolic secant Fourier transform as
   `(cosh (β * ω / 4))⁻¹`; and integrating against `ProbabilityTheory.hyperbolicSecantMeasure`
   gives `charFun hyperbolicSecantMeasure t = (cosh (π * t / 2))⁻¹`.

## Main declarations

* `Real.integrable_inv_cosh_pi`, `Real.integral_inv_cosh_pi`,
  `Real.integrable_exp_mul_inv_cosh_pi`: `L¹(ℝ)` integrability and unit normalization of
  `x ↦ (cosh (π * x))⁻¹`.
* `Real.integral_exp_mul_inv_cosh_pi`, `Real.integral_cos_mul_inv_cosh_pi`,
  `Real.integral_cos_mul_inv_cosh_pi_lt_one`, `Real.fourierIntegral_inv_cosh_pi`: complex Fourier
  integral, real cosine transform, strict off-origin decay, and Euclidean Fourier self-duality of
  `x ↦ (cosh (π * x))⁻¹`.
* `Real.integrable_sech_weight`, `Real.integral_sech_weight`, `Real.integrable_sech_fourier`,
  `Real.integral_sech_fourier`, `Real.integral_sech_weight_zero`,
  `Real.integral_sech_weight_of_neg`: rescaled hyperbolic secant weight normalization, Fourier
  transform for `0 < β`, and boundary behavior at `β = 0` and `β < 0`.
* `ProbabilityTheory.charFun_hyperbolicSecantMeasure`,
  `ProbabilityTheory.norm_charFun_hyperbolicSecantMeasure_lt_one`: characteristic function of
  `ProbabilityTheory.hyperbolicSecantMeasure` and strict sub-unity modulus for `t ≠ 0`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

namespace Real

/-! ### 1. Integrability and unit normalization of `(cosh (π * x))⁻¹` -/

private lemma inv_cosh_pi_eq_mul_pdf (x : ℝ) :
    (Real.cosh (Real.pi * x))⁻¹ =
      Real.pi * ProbabilityTheory.hyperbolicSecantPDFReal (Real.pi * x) := by
  rw [ProbabilityTheory.hyperbolicSecantPDFReal_def, mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

/-- The scaled hyperbolic secant `x ↦ (cosh (π * x))⁻¹` is Lebesgue integrable on `ℝ`. -/
theorem integrable_inv_cosh_pi :
    Integrable (fun x : ℝ ↦ (Real.cosh (Real.pi * x))⁻¹) := by
  simp_rw [inv_cosh_pi_eq_mul_pdf]
  exact (ProbabilityTheory.integrable_hyperbolicSecantPDFReal.comp_mul_left'
    Real.pi_ne_zero).const_mul Real.pi

/-- The total integral of `x ↦ (cosh (π * x))⁻¹` over `ℝ` equals `1`. -/
theorem integral_inv_cosh_pi :
    ∫ x : ℝ, (Real.cosh (Real.pi * x))⁻¹ = 1 := by
  simp_rw [inv_cosh_pi_eq_mul_pdf]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left ProbabilityTheory.hyperbolicSecantPDFReal Real.pi,
    ProbabilityTheory.integral_hyperbolicSecantPDFReal, smul_eq_mul, mul_one,
    abs_of_pos (inv_pos.mpr Real.pi_pos), mul_inv_cancel₀ Real.pi_ne_zero]

/-- For every real frequency `ω`, the oscillatory hyperbolic secant integrand
`x ↦ exp (i * ω * x) * (cosh (π * x))⁻¹` is Lebesgue integrable on `ℝ`. -/
theorem integrable_exp_mul_inv_cosh_pi (ω : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * ω * x) * ((Real.cosh (Real.pi * x))⁻¹ : ℂ)) := by
  have hcont : Continuous (fun x : ℝ ↦
      Complex.exp (Complex.I * ω * x) * ((Real.cosh (Real.pi * x))⁻¹ : ℂ)) := by
    refine Continuous.mul (by fun_prop) ?_
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).inv₀
      fun x ↦ Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi * x)).ne'
  refine integrable_inv_cosh_pi.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hexp : Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos (Real.pi * x)).le]

/-! ### 2. Logistic diffeomorphism and Beta-function evaluation -/

private def logisticPi (x : ℝ) : ℝ :=
  (1 + Real.exp (-2 * Real.pi * x))⁻¹

private def logisticPiDeriv (x : ℝ) : ℝ :=
  2 * Real.pi * ((2 * Real.cosh (Real.pi * x))⁻¹) ^ 2

private lemma logisticPi_eq_inv_cosh_mul_exp (x : ℝ) :
    logisticPi x = (2 * Real.cosh (Real.pi * x))⁻¹ * Real.exp (Real.pi * x) := by
  unfold logisticPi
  rw [Real.cosh_eq]
  have h1 : 0 < 1 + Real.exp (-2 * Real.pi * x) := by positivity
  have h2 : 0 < Real.exp (Real.pi * x) + Real.exp (-(Real.pi * x)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hexp : Real.exp (-(2 * Real.pi * x)) * Real.exp (Real.pi * x) =
      Real.exp (-(Real.pi * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [h1.ne', h2.ne']
  linear_combination -hexp

private lemma one_sub_logisticPi_eq_inv_cosh_mul_exp_neg (x : ℝ) :
    1 - logisticPi x = (2 * Real.cosh (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * x)) := by
  rw [logisticPi_eq_inv_cosh_mul_exp]
  have h2cosh : 2 * Real.cosh (Real.pi * x) =
      Real.exp (Real.pi * x) + Real.exp (-(Real.pi * x)) := by
    rw [Real.cosh_eq]
    ring
  have hpos : 0 < 2 * Real.cosh (Real.pi * x) := mul_pos zero_lt_two (Real.cosh_pos _)
  field_simp [hpos.ne']
  linarith [h2cosh]

private lemma logisticPi_mul_one_sub (x : ℝ) :
    logisticPi x * (1 - logisticPi x) = ((2 * Real.cosh (Real.pi * x))⁻¹) ^ 2 := by
  rw [one_sub_logisticPi_eq_inv_cosh_mul_exp_neg, logisticPi_eq_inv_cosh_mul_exp]
  have hexp : Real.exp (Real.pi * x) * Real.exp (-(Real.pi * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (2 * Real.cosh (Real.pi * x))⁻¹ * Real.exp (Real.pi * x) *
        ((2 * Real.cosh (Real.pi * x))⁻¹ * Real.exp (-(Real.pi * x)))
      = ((2 * Real.cosh (Real.pi * x))⁻¹) ^ 2 *
          (Real.exp (Real.pi * x) * Real.exp (-(Real.pi * x))) := by ring
    _ = ((2 * Real.cosh (Real.pi * x))⁻¹) ^ 2 := by rw [hexp, mul_one]

private lemma logisticPi_mem_Ioo (x : ℝ) :
    logisticPi x ∈ Ioo (0 : ℝ) 1 := by
  unfold logisticPi
  have hexp : 0 < Real.exp (-2 * Real.pi * x) := Real.exp_pos _
  have hgt : 1 < 1 + Real.exp (-2 * Real.pi * x) := by linarith
  exact ⟨inv_pos.mpr (lt_trans zero_lt_one hgt), inv_lt_one_of_one_lt₀ hgt⟩

private lemma hasDerivAt_logisticPi (x : ℝ) :
    HasDerivAt logisticPi (logisticPiDeriv x) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * t) (-2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * Real.pi)
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-2 * Real.pi * t))
      (Real.exp (-2 * Real.pi * x) * (-2 * Real.pi)) x := by
    simpa using (Real.hasDerivAt_exp (-2 * Real.pi * x)).comp x hlin |>.const_add 1
  have hden : 1 + Real.exp (-2 * Real.pi * x) ≠ 0 := by positivity
  have hinv := hexp.inv hden
  change HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-2 * Real.pi * t))⁻¹) (logisticPiDeriv x) x
  refine hinv.congr_deriv ?_
  have hsub : 1 - logisticPi x =
      Real.exp (-2 * Real.pi * x) / (1 + Real.exp (-2 * Real.pi * x)) := by
    unfold logisticPi
    field_simp [hden]
    ring
  have hprod := logisticPi_mul_one_sub x
  rw [hsub] at hprod
  unfold logisticPiDeriv
  rw [← hprod]
  unfold logisticPi
  field_simp [hden]

private lemma logisticPiDeriv_pos (x : ℝ) :
    0 < logisticPiDeriv x := by
  unfold logisticPiDeriv
  have hpos : 0 < (2 * Real.cosh (Real.pi * x))⁻¹ :=
    inv_pos.mpr (mul_pos zero_lt_two (Real.cosh_pos _))
  exact mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_pos hpos)

private lemma strictMono_logisticPi :
    StrictMono logisticPi := by
  refine strictMono_of_deriv_pos ?_
  intro x
  rw [(hasDerivAt_logisticPi x).deriv]
  exact logisticPiDeriv_pos x

private lemma image_logisticPi_univ :
    logisticPi '' univ = Ioo (0 : ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨x, _, rfl⟩
    exact logisticPi_mem_Ioo x
  · intro hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hq : 0 < (1 - u) / u := div_pos hu1 hu0
    refine ⟨-(2 * Real.pi)⁻¹ * Real.log ((1 - u) / u), mem_univ _, ?_⟩
    unfold logisticPi
    have harg : -2 * Real.pi * (-(2 * Real.pi)⁻¹ * Real.log ((1 - u) / u)) =
        Real.log ((1 - u) / u) := by
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.exp_log hq]
    field_simp [hu0.ne']
    ring

private lemma ofReal_exp_cpow (y : ℝ) (z : ℂ) :
    ((Real.exp y : ℝ) : ℂ) ^ z = Complex.exp ((y : ℂ) * z) := by
  have hne : ((Real.exp y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]

private lemma beta_integrand_logisticPi (ω x : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + Complex.I * ((ω / (2 * Real.pi) : ℝ) : ℂ)
    (logisticPiDeriv x : ℂ) *
        ((logisticPi x : ℂ) ^ (s - 1) * (1 - (logisticPi x : ℂ)) ^ ((1 - s) - 1)) =
      (Real.pi : ℂ) *
        (Complex.exp (Complex.I * ω * x) * ((Real.cosh (Real.pi * x))⁻¹ : ℂ)) := by
  intro s
  set c : ℝ := (2 * Real.cosh (Real.pi * x))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos zero_lt_two (Real.cosh_pos _))
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have h1sub_cast : (1 : ℂ) - (logisticPi x : ℂ) = ((1 - logisticPi x : ℝ) : ℂ) := by
    push_cast
    ring
  have hphi_cpow : (logisticPi x : ℂ) ^ (s - 1) =
      (c : ℂ) ^ (s - 1) * Complex.exp (((Real.pi * x : ℝ) : ℂ) * (s - 1)) := by
    rw [logisticPi_eq_inv_cosh_mul_exp, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hc_pos.le (Real.exp_pos _).le, ofReal_exp_cpow]
  have h1sub_cpow : ((1 : ℂ) - (logisticPi x : ℂ)) ^ ((1 - s) - 1) =
      (c : ℂ) ^ (-s) * Complex.exp (((-(Real.pi * x) : ℝ) : ℂ) * (-s)) := by
    rw [h1sub_cast, show (1 - s) - 1 = -s by ring, one_sub_logisticPi_eq_inv_cosh_mul_exp_neg,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc_pos.le (Real.exp_pos _).le,
      ofReal_exp_cpow]
  have hc_prod : (c : ℂ) ^ (s - 1) * (c : ℂ) ^ (-s) = (c : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hc_ne, show s - 1 + -s = (-1 : ℂ) by ring, Complex.cpow_neg_one]
  have hexp_prod :
      Complex.exp (((Real.pi * x : ℝ) : ℂ) * (s - 1)) *
          Complex.exp (((-(Real.pi * x) : ℝ) : ℂ) * (-s)) =
        Complex.exp (Complex.I * ω * x) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [s]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi_ne]
    ring
  rw [hphi_cpow, h1sub_cpow]
  have hmul :
      ((c : ℂ) ^ (s - 1) * Complex.exp (((Real.pi * x : ℝ) : ℂ) * (s - 1))) *
          ((c : ℂ) ^ (-s) * Complex.exp (((-(Real.pi * x) : ℝ) : ℂ) * (-s))) =
        (c : ℂ)⁻¹ * Complex.exp (Complex.I * ω * x) := by
    calc
      ((c : ℂ) ^ (s - 1) * Complex.exp (((Real.pi * x : ℝ) : ℂ) * (s - 1))) *
          ((c : ℂ) ^ (-s) * Complex.exp (((-(Real.pi * x) : ℝ) : ℂ) * (-s)))
        = ((c : ℂ) ^ (s - 1) * (c : ℂ) ^ (-s)) *
            (Complex.exp (((Real.pi * x : ℝ) : ℂ) * (s - 1)) *
              Complex.exp (((-(Real.pi * x) : ℝ) : ℂ) * (-s))) := by ring
      _ = (c : ℂ)⁻¹ * Complex.exp (Complex.I * ω * x) := by rw [hc_prod, hexp_prod]
  rw [hmul]
  have hderiv : (logisticPiDeriv x : ℂ) = 2 * (Real.pi : ℂ) * (c : ℂ) ^ 2 := by
    unfold logisticPiDeriv
    dsimp only [c]
    push_cast
    ring
  have hcosh_ne : (Real.cosh (Real.pi * x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hc_def : (c : ℂ) = (2 * (Real.cosh (Real.pi * x) : ℂ))⁻¹ := by
    dsimp only [c]
    push_cast
    rfl
  rw [hderiv]
  field_simp [hc_ne, hcosh_ne]
  rw [hc_def]
  field_simp [hcosh_ne]

private lemma betaIntegral_half_add_I_eq (ω : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + Complex.I * ((ω / (2 * Real.pi) : ℝ) : ℂ)
    Complex.betaIntegral s (1 - s) =
      (Real.pi : ℂ) * ((Real.cosh (ω / 2))⁻¹ : ℂ) := by
  intro s
  have hs_re_eq : s.re = 1 / 2 := by
    dsimp only [s]
    rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    norm_num
  have hs_re : 0 < s.re := by linarith
  have h1s_re : 0 < (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re, hs_re_eq]
    norm_num
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hs_re h1s_re
  rw [add_sub_cancel, Complex.Gamma_one, one_mul] at hbeta
  rw [← hbeta, Complex.Gamma_mul_Gamma_one_sub]
  have hpis : (Real.pi : ℂ) * s = ((ω / 2 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by
    dsimp only [s]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi_ne]
    ring
  rw [hpis, Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh, div_eq_mul_inv]

/-- **Fourier integral of the hyperbolic secant**: for every `ω : ℝ`,
`∫ x : ℝ, exp (i * ω * x) * (cosh (π * x))⁻¹ = (cosh (ω / 2))⁻¹`. -/
theorem integral_exp_mul_inv_cosh_pi (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * ω * x) * ((Real.cosh (Real.pi * x))⁻¹ : ℂ) =
      ((Real.cosh (ω / 2))⁻¹ : ℂ) := by
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * ((ω / (2 * Real.pi) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (s - 1) * (1 - (u : ℂ)) ^ ((1 - s) - 1)
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (fun x _ ↦ (hasDerivAt_logisticPi x).hasDerivWithinAt)
    strictMono_logisticPi.injective.injOn g
  rw [image_logisticPi_univ, Measure.restrict_univ] at hcov
  have hbeta_Ioo : Complex.betaIntegral s (1 - s) = ∫ u in Ioo (0 : ℝ) 1, g u := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have hrhs :
      (∫ x : ℝ, |logisticPiDeriv x| • g (logisticPi x)) =
        (Real.pi : ℂ) *
          ∫ x : ℝ, Complex.exp (Complex.I * ω * x) * ((Real.cosh (Real.pi * x))⁻¹ : ℂ) := by
    have hcongr :
        (fun x : ℝ ↦ |logisticPiDeriv x| • g (logisticPi x)) =
          fun x : ℝ ↦ (Real.pi : ℂ) *
            (Complex.exp (Complex.I * ω * x) * ((Real.cosh (Real.pi * x))⁻¹ : ℂ)) := by
      ext x
      rw [abs_of_pos (logisticPiDeriv_pos x), Complex.real_smul]
      exact beta_integrand_logisticPi ω x
    rw [hcongr, integral_const_mul]
  have hpi_eq :
      (Real.pi : ℂ) *
          (∫ x : ℝ, Complex.exp (Complex.I * ω * x) * ((Real.cosh (Real.pi * x))⁻¹ : ℂ)) =
        (Real.pi : ℂ) * ((Real.cosh (ω / 2))⁻¹ : ℂ) := by
    rw [← hrhs, ← hcov, ← hbeta_Ioo]
    exact betaIntegral_half_add_I_eq ω
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hpi_eq

/-! ### 3. Cosine transform, off-origin decay, and Euclidean Fourier self-duality -/

/-- **Cosine transform of the hyperbolic secant**: for every `ω : ℝ`,
`∫ x : ℝ, cos (ω * x) * (cosh (π * x))⁻¹ = (cosh (ω / 2))⁻¹`. -/
theorem integral_cos_mul_inv_cosh_pi (ω : ℝ) :
    ∫ x : ℝ, Real.cos (ω * x) * (Real.cosh (Real.pi * x))⁻¹ =
      (Real.cosh (ω / 2))⁻¹ := by
  have hre := congrArg (fun z : ℂ ↦ Complex.reCLM z) (integral_exp_mul_inv_cosh_pi ω)
  rw [← Complex.reCLM.integral_comp_comm (integrable_exp_mul_inv_cosh_pi ω)] at hre
  have hrhs : Complex.reCLM (((Real.cosh (ω / 2))⁻¹ : ℂ)) = (Real.cosh (ω / 2))⁻¹ := by
    rw [Complex.reCLM_apply, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hrhs] at hre
  rw [← hre]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hexp : Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  change Real.cos (ω * x) * (Real.cosh (Real.pi * x))⁻¹ =
    (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * ((Real.cosh (Real.pi * x))⁻¹ : ℂ)).re
  rw [hexp, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- For every nonzero frequency `ω ≠ 0`, the cosine transform of `(cosh (π * x))⁻¹` is strictly
smaller than its zero-frequency value `1`. -/
theorem integral_cos_mul_inv_cosh_pi_lt_one {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x : ℝ, Real.cos (ω * x) * (Real.cosh (Real.pi * x))⁻¹ < 1 := by
  rw [integral_cos_mul_inv_cosh_pi]
  have hhalf : ω / 2 ≠ 0 := div_ne_zero hω two_ne_zero
  exact inv_lt_one_of_one_lt₀ (one_lt_cosh.mpr hhalf)

/-- **Self-duality of `(cosh (π * x))⁻¹` under the Euclidean Fourier transform `𝓕`**:
for every `w : ℝ`, `𝓕 (fun x ↦ ((cosh (π * x))⁻¹ : ℂ)) w = ((cosh (π * w))⁻¹ : ℂ)`. -/
theorem fourierIntegral_inv_cosh_pi (w : ℝ) :
    𝓕 (fun x : ℝ ↦ ((Real.cosh (Real.pi * x))⁻¹ : ℂ)) w =
      ((Real.cosh (Real.pi * w))⁻¹ : ℂ) := by
  rw [Real.fourier_eq']
  have hcongr :
      (fun v : ℝ ↦
          Complex.exp ((↑(-2 * Real.pi * ⟪v, w⟫) * Complex.I)) •
            ((Real.cosh (Real.pi * v))⁻¹ : ℂ)) =
        fun x : ℝ ↦
          Complex.exp (Complex.I * ((-2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)) *
            ((Real.cosh (Real.pi * x))⁻¹ : ℂ) := by
    ext x
    have hinner : ⟪x, w⟫ = w * x := by simp
    rw [hinner, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hcongr, integral_exp_mul_inv_cosh_pi (-2 * Real.pi * w)]
  have harg : -2 * Real.pi * w / 2 = -(Real.pi * w) := by ring
  rw [harg, Real.cosh_neg]

/-! ### 4. Rescaled hyperbolic secant weight and Fourier transform (`β > 0`) -/

/-- For any positive scale `0 < β`, the rescaled hyperbolic secant weight
`s ↦ (2 / β) * (cosh (2 * π * s / β))⁻¹` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sech_weight {β : ℝ} (hβ : 0 < β) :
    Integrable (fun s : ℝ ↦ (2 / β) * (Real.cosh (2 * Real.pi * s / β))⁻¹) := by
  have hscale : (2 / β : ℝ) ≠ 0 := div_ne_zero two_ne_zero hβ.ne'
  have hcomp := (integrable_inv_cosh_pi.comp_mul_left' hscale).const_mul (2 / β)
  refine hcomp.congr (ae_of_all _ fun s ↦ ?_)
  dsimp only
  congr 3
  ring

/-- For any positive scale `0 < β`, the rescaled hyperbolic secant weight integrates to `1` over
`ℝ`. -/
theorem integral_sech_weight {β : ℝ} (hβ : 0 < β) :
    ∫ s : ℝ, (2 / β) * (Real.cosh (2 * Real.pi * s / β))⁻¹ = 1 := by
  have hcongr :
      (fun s : ℝ ↦ (2 / β) * (Real.cosh (2 * Real.pi * s / β))⁻¹) =
        fun s : ℝ ↦ (2 / β) * (Real.cosh (Real.pi * ((2 / β) * s)))⁻¹ := by
    ext s
    congr 3
    ring
  rw [hcongr, integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ ↦ (Real.cosh (Real.pi * x))⁻¹) (2 / β),
    integral_inv_cosh_pi, smul_eq_mul, mul_one, inv_div,
    abs_of_pos (div_pos hβ zero_lt_two)]
  field_simp [hβ.ne']

/-- For any positive scale `0 < β` and frequency `ω : ℝ`, the oscillatory rescaled hyperbolic
secant integrand `s ↦ ((2 / β) * (cosh (2 * π * s / β))⁻¹ : ℂ) * exp (i * s * ω)` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_sech_fourier {β : ℝ} (hβ : 0 < β) (ω : ℝ) :
    Integrable (fun s : ℝ ↦
      ((2 / β) * (Real.cosh (2 * Real.pi * s / β))⁻¹ : ℂ) *
        Complex.exp (Complex.I * s * ω)) := by
  have hscale : (2 / β : ℝ) ≠ 0 := div_ne_zero two_ne_zero hβ.ne'
  have hcomp := ((integrable_exp_mul_inv_cosh_pi (β * ω / 2)).comp_mul_left' hscale).const_mul
    ((2 / β : ℝ) : ℂ)
  refine hcomp.congr (ae_of_all _ fun s ↦ ?_)
  dsimp only
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have harg1 : Real.pi * (2 / β * s) = 2 * Real.pi * s / β := by ring
  have harg2 : Complex.I * ((β * ω / 2 : ℝ) : ℂ) * ((2 / β * s : ℝ) : ℂ) =
      Complex.I * (s : ℂ) * (ω : ℂ) := by
    push_cast
    field_simp [hβc]
  rw [harg1, harg2]
  push_cast
  ring

/-- **Rescaled hyperbolic secant Fourier transform**: for `0 < β` and `ω : ℝ`,
`∫ s : ℝ, ((2 / β) * (cosh (2 * π * s / β))⁻¹ : ℂ) * exp (i * s * ω) = (cosh (β * ω / 4))⁻¹`. -/
theorem integral_sech_fourier {β : ℝ} (hβ : 0 < β) (ω : ℝ) :
    ∫ s : ℝ, ((2 / β) * (Real.cosh (2 * Real.pi * s / β))⁻¹ : ℂ) *
        Complex.exp (Complex.I * s * ω) =
      ((Real.cosh (β * ω / 4))⁻¹ : ℂ) := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hcongr :
      (fun s : ℝ ↦
          ((2 / β) * (Real.cosh (2 * Real.pi * s / β))⁻¹ : ℂ) *
            Complex.exp (Complex.I * s * ω)) =
        fun s : ℝ ↦
          ((2 / β : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((β * ω / 2 : ℝ) : ℂ) * ((2 / β * s : ℝ) : ℂ)) *
              ((Real.cosh (Real.pi * ((2 / β) * s)))⁻¹ : ℂ)) := by
    ext s
    have harg1 : 2 * Real.pi * s / β = Real.pi * ((2 / β) * s) := by ring
    have harg2 : Complex.I * (s : ℂ) * (ω : ℂ) =
        Complex.I * ((β * ω / 2 : ℝ) : ℂ) * ((2 / β * s : ℝ) : ℂ) := by
      push_cast
      field_simp [hβc]
    rw [harg1, harg2]
    push_cast
    ring
  rw [hcongr, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun x : ℝ ↦
        Complex.exp (Complex.I * ((β * ω / 2 : ℝ) : ℂ) * (x : ℂ)) *
          ((Real.cosh (Real.pi * x))⁻¹ : ℂ))
      (2 / β),
    integral_exp_mul_inv_cosh_pi (β * ω / 2), inv_div,
    abs_of_pos (div_pos hβ zero_lt_two), Complex.real_smul]
  have harg : β * ω / 2 / 2 = β * ω / 4 := by ring
  rw [harg]
  push_cast
  field_simp [hβc]

/-- Boundary check at `β = 0`: the positivity hypothesis `0 < β` in `Real.integral_sech_weight` is
necessary, since division by zero collapses `(2 / 0) * (cosh (2 * π * s / 0))⁻¹` identically to `0`.
-/
theorem integral_sech_weight_zero :
    ∫ s : ℝ, (2 / (0 : ℝ)) * (Real.cosh (2 * Real.pi * s / (0 : ℝ)))⁻¹ = 0 := by
  simp

/-- Sign-reversal boundary check for `β < 0`: when `β < 0`, the rescaled hyperbolic secant weight
integrates to `-1` rather than `1`. -/
theorem integral_sech_weight_of_neg {β : ℝ} (hβ : β < 0) :
    ∫ s : ℝ, (2 / β) * (Real.cosh (2 * Real.pi * s / β))⁻¹ = -1 := by
  have hpos : 0 < -β := neg_pos.mpr hβ
  have hcongr :
      (fun s : ℝ ↦ (2 / β) * (Real.cosh (2 * Real.pi * s / β))⁻¹) =
        fun s : ℝ ↦ -((2 / (-β)) * (Real.cosh (2 * Real.pi * s / (-β)))⁻¹) := by
    ext s
    have harg : 2 * Real.pi * s / β = -(2 * Real.pi * s / (-β)) := by
      field_simp [hβ.ne]
    rw [harg, Real.cosh_neg]
    field_simp [hβ.ne]
  rw [hcongr, integral_neg, integral_sech_weight hpos]

end Real

namespace ProbabilityTheory

/-! ### 5. Characteristic function of `hyperbolicSecantMeasure` -/

/-- **Closed-form characteristic function of the standard hyperbolic secant law**:
for every `t : ℝ`,
`MeasureTheory.charFun hyperbolicSecantMeasure t = ((cosh (π * t / 2))⁻¹ : ℂ)`. -/
@[simp, grind =]
theorem charFun_hyperbolicSecantMeasure (t : ℝ) :
    MeasureTheory.charFun ProbabilityTheory.hyperbolicSecantMeasure t =
      ((Real.cosh (Real.pi * t / 2))⁻¹ : ℂ) := by
  rw [MeasureTheory.charFun_apply_real, hyperbolicSecantMeasure_def]
  have hlt : ∀ᵐ x : ℝ ∂volume, hyperbolicSecantPDF x < ⊤ :=
    ae_of_all _ fun x ↦ by
      rw [hyperbolicSecantPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul measurable_hyperbolicSecantPDF hlt]
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcongr :
      (fun x : ℝ ↦ (hyperbolicSecantPDF x).toReal • Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        fun x : ℝ ↦
          ((Real.pi⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((Real.pi * t : ℝ) : ℂ) * ((Real.pi⁻¹ * x : ℝ) : ℂ)) *
              ((Real.cosh (Real.pi * (Real.pi⁻¹ * x)))⁻¹ : ℂ)) := by
    ext x
    rw [toReal_hyperbolicSecantPDF, hyperbolicSecantPDFReal_def, Complex.real_smul]
    have harg1 : Real.pi * (Real.pi⁻¹ * x) = x := mul_inv_cancel_left₀ Real.pi_ne_zero x
    have harg2 : (t : ℂ) * (x : ℂ) * Complex.I =
        Complex.I * ((Real.pi * t : ℝ) : ℂ) * ((Real.pi⁻¹ * x : ℝ) : ℂ) := by
      push_cast
      field_simp [hpi_c]
    rw [harg1, harg2]
    push_cast
    ring
  rw [hcongr, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun y : ℝ ↦
        Complex.exp (Complex.I * ((Real.pi * t : ℝ) : ℂ) * (y : ℂ)) *
          ((Real.cosh (Real.pi * y))⁻¹ : ℂ))
      Real.pi⁻¹,
    Real.integral_exp_mul_inv_cosh_pi (Real.pi * t), inv_inv,
    abs_of_pos Real.pi_pos, Complex.real_smul]
  push_cast
  field_simp [hpi_c]

/-- Non-lattice spectral decay of `hyperbolicSecantMeasure`: for every nonzero frequency `t ≠ 0`,
`‖MeasureTheory.charFun hyperbolicSecantMeasure t‖ < 1`. -/
theorem norm_charFun_hyperbolicSecantMeasure_lt_one {t : ℝ} (ht : t ≠ 0) :
    ‖MeasureTheory.charFun ProbabilityTheory.hyperbolicSecantMeasure t‖ < 1 := by
  rw [charFun_hyperbolicSecantMeasure, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  have harg : Real.pi * t / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero ht) two_ne_zero
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr harg)

end ProbabilityTheory
