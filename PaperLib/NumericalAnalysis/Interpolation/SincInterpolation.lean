module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Whittaker–Shannon Sinc Interpolation and Reproducing Convolution

This module develops the analytic, cardinal-interpolation, $L^2(\mathbb{R})$ reproducing-kernel,
and rectangular-window truncation theory of the normalized sinc kernel
$\mathrm{sinc}_\pi(t) = \mathrm{sinc}(\pi t)$, proved under standard Lean axioms.

## Main definitions

* `PaperLib.SincInterpolation.normalizedSinc`: the normalized cardinal sinc function
  `t ↦ Real.sinc (Real.pi * t)`, equal to `1` at `0` and `sin (π t) / (π t)` for `t ≠ 0`.
* `PaperLib.SincInterpolation.unitGainSincKernel`: the unit-DC-gain shifted continuous-time
  low-pass sinc kernel `r ↦ Ts⁻¹ * normalizedSinc (r / Ts - τ)` for sampling period `Ts`.
* `PaperLib.SincInterpolation.sincInterpolant`: finite Whittaker–Shannon sinc interpolant
  `t ↦ ∑ m ∈ S, x m * normalizedSinc (t / Ts - m)`.
* `PaperLib.SincInterpolation.rectWindowSinc`: rectangularly windowed normalized sinc
  `t ↦ if |t| ≤ W then normalizedSinc t else 0`.

## Main results

* `PaperLib.SincInterpolation.analyticAt_normalizedSinc`,
  `contDiff_normalizedSinc`, `differentiable_normalizedSinc`: real analyticity and $C^\infty$
  regularity of `normalizedSinc` on `ℝ`.
* `PaperLib.SincInterpolation.deriv_normalizedSinc_zero`,
  `deriv_normalizedSinc_of_ne_zero`, `deriv_normalizedSinc_intCast_of_ne_zero`: exact
  derivative formulas at `0`, away from `0`, and at nonzero integers `(-1)^k / k`.
* `PaperLib.SincInterpolation.normalizedSinc_intCast`: cardinal Kronecker-delta property on `ℤ`.
* `PaperLib.SincInterpolation.integral_normalizedSinc_mul_sub`: exact $L^2(\mathbb{R})$
  reproducing-kernel identity
  `∫ s : ℝ, normalizedSinc (s - a) * normalizedSinc (b - s) = normalizedSinc (b - a)`.
* `PaperLib.SincInterpolation.convolution_sincInterpolant_unitGainSincKernel`: continuous-time
  Lebesgue convolution of a finite sinc interpolant with `unitGainSincKernel Ts τ` equals the
  time-shifted interpolant `t ↦ sincInterpolant S x Ts (t - τ * Ts)`.
* `PaperLib.SincInterpolation.sum_rectWindowSinc_eq_Icc_floor`: exact reduction of rectangularly
  windowed sinc sums to the `(2W + 1)`-term floor window `[⌊τ⌋ - W, ⌊τ⌋ + W]`.

## References

* E. T. Whittaker, "On the functions which are represented by the expansions of the
  interpolation-theory", *Proceedings of the Royal Society of Edinburgh* 35 (1915), 181–194,
  `doi:10.1017/S0370164600017806`.
* C. E. Shannon, "Communication in the presence of noise", *Proceedings of the IRE* 37(1)
  (1949), 10–21, `doi:10.1109/JRPROC.1949.232969`.
* F. Stenger, *Numerical Methods Based on Sinc and Analytic Functions*, Springer Series in
  Computational Mathematics 20, Springer, 1993, ISBN 978-0-387-94008-3.
-/

public section

noncomputable section

namespace PaperLib.SincInterpolation

open Finset Filter MeasureTheory Real
open scoped ContDiff ENNReal FourierTransform Topology

section NormalizedSinc

/-- The normalized cardinal sinc function `sinc_π(t) = Real.sinc (π * t)`, taking value `1`
at `t = 0` and `sin (π * t) / (π * t)` for `t ≠ 0`. -/
def normalizedSinc (t : ℝ) : ℝ :=
  Real.sinc (Real.pi * t)

@[simp]
theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by
  simp only [normalizedSinc, mul_zero, Real.sinc_zero]

/-- Explicit quotient formula `sin (π t) / (π t)` for `normalizedSinc t` away from `0`. -/
theorem normalizedSinc_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    normalizedSinc t = Real.sin (Real.pi * t) / (Real.pi * t) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)

/-- Piecewise characterization matching `sin (π t) / (π t)` for `t ≠ 0` and `1` at `0`. -/
theorem normalizedSinc_eq_ite (t : ℝ) :
    normalizedSinc t = if t = 0 then 1 else Real.sin (Real.pi * t) / (Real.pi * t) := by
  by_cases ht : t = 0
  · simp [ht]
  · simp [ht, normalizedSinc_of_ne_zero ht]

@[simp]
theorem normalizedSinc_neg (t : ℝ) : normalizedSinc (-t) = normalizedSinc t := by
  simp only [normalizedSinc, mul_neg, Real.sinc_neg]

theorem normalizedSinc_sub_comm (a b : ℝ) :
    normalizedSinc (a - b) = normalizedSinc (b - a) := by
  rw [← normalizedSinc_neg (a - b), neg_sub]

/-- Uniform amplitude bound `|normalizedSinc t| ≤ 1` for all `t : ℝ`. -/
theorem abs_normalizedSinc_le_one (t : ℝ) : |normalizedSinc t| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * t)

/-- Decay bound `|normalizedSinc t| ≤ (π * |t|)⁻¹` for `t ≠ 0`. -/
theorem abs_normalizedSinc_le_inv_pi_mul_abs {t : ℝ} (ht : t ≠ 0) :
    |normalizedSinc t| ≤ (Real.pi * |t|)⁻¹ := by
  rw [normalizedSinc_of_ne_zero ht, abs_div, abs_mul, abs_of_pos Real.pi_pos,
    div_le_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr ht)),
    inv_mul_cancel₀ (mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr ht))]
  exact Real.abs_sin_le_one (Real.pi * t)

/-- Cardinal Kronecker-delta property of `normalizedSinc` at integer arguments:
`normalizedSinc k = 1` for `k = 0` and `0` for all `k ∈ ℤ \ {0}`. -/
theorem normalizedSinc_intCast (k : ℤ) :
    normalizedSinc (k : ℝ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    simp only [hk, ↓reduceIte, normalizedSinc_of_ne_zero hkne, mul_comm Real.pi (k : ℝ),
      Real.sin_int_mul_pi k, zero_div]

@[simp]
theorem normalizedSinc_intCast_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    normalizedSinc (k : ℝ) = 0 := by
  simp only [normalizedSinc_intCast, hk, ↓reduceIte]

private lemma analyticAt_real_sinc (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rw [Real.sinc_eq_dslope]
  exact Real.analyticAt_sin.dslope 0

/-- The normalized sinc function is real-analytic at every point `t : ℝ`. -/
@[fun_prop]
theorem analyticAt_normalizedSinc (t : ℝ) : AnalyticAt ℝ normalizedSinc t :=
  (analyticAt_real_sinc (Real.pi * t)).comp (analyticAt_const.mul analyticAt_id)

/-- The normalized sinc function is $C^n$ smooth on `ℝ` for every smoothness order `n`. -/
@[fun_prop]
theorem contDiff_normalizedSinc {n : ℕ∞ω} : ContDiff ℝ n normalizedSinc :=
  contDiff_iff_contDiffAt.mpr fun t ↦ (analyticAt_normalizedSinc t).contDiffAt

/-- The normalized sinc function is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_normalizedSinc : Differentiable ℝ normalizedSinc :=
  fun t ↦ (analyticAt_normalizedSinc t).differentiableAt

/-- The normalized sinc function is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_normalizedSinc : Continuous normalizedSinc :=
  differentiable_normalizedSinc.continuous

/-- At the origin `t = 0`, the derivative of `normalizedSinc` vanishes. -/
theorem deriv_normalizedSinc_zero : deriv normalizedSinc 0 = 0 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ normalizedSinc (-x)) (deriv normalizedSinc 0) 0 := by
    have heq : (fun x : ℝ ↦ normalizedSinc (-x)) = normalizedSinc :=
      funext normalizedSinc_neg
    rw [heq]
    exact (differentiable_normalizedSinc 0).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ ↦ normalizedSinc (-x)) (-deriv normalizedSinc 0) 0 := by
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) (0 : ℝ) := by
      simpa only [id_eq, neg_one_mul, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-1 : ℝ)
    have hcomp := (differentiable_normalizedSinc (-(0 : ℝ))).hasDerivAt.comp (0 : ℝ) hneg
    simpa only [Function.comp_def, mul_neg, mul_one, neg_zero] using hcomp
  linarith [h1.unique h2]

/-- Explicit derivative formula for `normalizedSinc` at any `t ≠ 0`. -/
theorem hasDerivAt_normalizedSinc_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt normalizedSinc
      (Real.cos (Real.pi * t) / t - Real.sin (Real.pi * t) / (Real.pi * t ^ 2)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul Real.pi
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
      (Real.cos (Real.pi * t) * Real.pi) t :=
    (Real.hasDerivAt_sin (Real.pi * t)).comp t hlin
  have hquot := hsin.div hlin (mul_ne_zero Real.pi_ne_zero ht)
  have hval : (Real.cos (Real.pi * t) * Real.pi * (Real.pi * t) -
      Real.sin (Real.pi * t) * Real.pi) / (Real.pi * t) ^ 2 =
      Real.cos (Real.pi * t) / t - Real.sin (Real.pi * t) / (Real.pi * t ^ 2) := by
    field_simp [Real.pi_ne_zero, ht]
  rw [hval] at hquot
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with x hx
  exact normalizedSinc_of_ne_zero hx

/-- Derivative of `normalizedSinc` away from `0`. -/
theorem deriv_normalizedSinc_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    deriv normalizedSinc t =
      Real.cos (Real.pi * t) / t - Real.sin (Real.pi * t) / (Real.pi * t ^ 2) :=
  (hasDerivAt_normalizedSinc_of_ne_zero ht).deriv

/-- At any nonzero integer `k ∈ ℤ \ {0}`, `deriv normalizedSinc k = (-1)^k / k`. -/
theorem deriv_normalizedSinc_intCast_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    deriv normalizedSinc (k : ℝ) = (-1 : ℝ) ^ k / (k : ℝ) := by
  have hkne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [deriv_normalizedSinc_of_ne_zero hkne, mul_comm Real.pi (k : ℝ),
    Real.cos_int_mul_pi k, Real.sin_int_mul_pi k, zero_div, sub_zero]

end NormalizedSinc

section ReproducingKernel

private def boxModulated (a : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (fun u ↦ Complex.exp (((2 * Real.pi * a * u : ℝ) : ℂ) * Complex.I))

private lemma continuous_exp_phase (a : ℝ) :
    Continuous (fun u : ℝ ↦ Complex.exp (((2 * Real.pi * a * u : ℝ) : ℂ) * Complex.I)) := by
  fun_prop

private lemma norm_boxModulated_le_one (a u : ℝ) : ‖boxModulated a u‖ ≤ 1 := by
  unfold boxModulated
  by_cases hu : u ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
  · rw [Set.indicator_of_mem hu, Complex.norm_exp_ofReal_mul_I]
  · rw [Set.indicator_of_notMem hu, norm_zero]
    exact zero_le_one

private lemma integrable_boxModulated (a : ℝ) : Integrable (boxModulated a) volume :=
  ((continuous_exp_phase a).integrableOn_Ioc).integrable_indicator measurableSet_Ioc

private lemma memLp_two_boxModulated (a : ℝ) : MemLp (boxModulated a) 2 volume := by
  have hmeas : AEStronglyMeasurable (boxModulated a) volume :=
    (continuous_exp_phase a).aestronglyMeasurable.indicator measurableSet_Ioc
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hind : (fun u : ℝ ↦ ‖boxModulated a u‖ ^ 2) =
      Set.indicator (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ ↦ (1 : ℝ)) := by
    ext u
    unfold boxModulated
    by_cases hu : u ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, norm_zero, zero_pow two_ne_zero]
  rw [hind]
  exact (integrableOn_const (hs := Real.volume_Ioc ▸ ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioc

private lemma intervalIntegral_exp_half_eq_normalizedSinc (w : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        Complex.exp (((2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I)) =
      (normalizedSinc w : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    simp
    norm_num
  · have hc_ne : Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hw))
    have hcongr : (fun u : ℝ ↦ Complex.exp (((2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I)) =
        (fun u : ℝ ↦ Complex.exp ((Complex.I * ((2 * Real.pi * w : ℝ) : ℂ)) * (u : ℂ))) := by
      ext u
      congr 1
      push_cast
      ring
    rw [hcongr, integral_exp_mul_complex hc_ne]
    have hdiff : Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
        2 * Complex.I * (Real.sin (Real.pi * w) : ℂ) := by
      rw [show Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
            ((Real.pi * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
            ((-(Real.pi * w) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hdiff, normalizedSinc_of_ne_zero hw]
    push_cast
    field_simp [Real.pi_ne_zero, hw, Complex.I_ne_zero]

private lemma fourier_boxModulated_eq (a ξ : ℝ) :
    𝓕 (boxModulated a) ξ = (normalizedSinc (ξ - a) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hind : (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) • boxModulated a u) =
      Set.indicator (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
        (fun u ↦ Complex.exp (((2 * Real.pi * (a - ξ) * u : ℝ) : ℂ) * Complex.I)) := by
    ext u
    unfold boxModulated
    by_cases hu : u ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [smul_eq_mul, Set.indicator_of_mem hu, Set.indicator_of_mem hu, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [smul_eq_mul, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    intervalIntegral_exp_half_eq_normalizedSinc (a - ξ), normalizedSinc_sub_comm]

private lemma lpNorm_two_sq_eq_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

/-- Every shifted normalized sinc function `s ↦ normalizedSinc (s - a)` belongs to
$L^2(\mathbb{R})$. -/
theorem memLp_two_normalizedSinc_sub (a : ℝ) :
    MemLp (fun s : ℝ ↦ normalizedSinc (s - a)) 2 volume := by
  have hF : MemLp (𝓕 (boxModulated a)) 2 volume :=
    (integrable_boxModulated a).memLp_fourier_two (memLp_two_boxModulated a)
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ normalizedSinc (s - a)) volume :=
    (continuous_normalizedSinc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq : Integrable (fun s : ℝ ↦ ‖𝓕 (boxModulated a) s‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  refine hsq.congr (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [fourier_boxModulated_eq, Complex.norm_real]

/-- Pairwise products of shifted normalized sinc kernels are Lebesgue integrable on `ℝ`. -/
theorem integrable_normalizedSinc_mul_sub (a b : ℝ) :
    Integrable (fun s : ℝ ↦ normalizedSinc (s - a) * normalizedSinc (b - s)) volume := by
  have ha : MemLp (fun s : ℝ ↦ normalizedSinc (s - a)) 2 volume := memLp_two_normalizedSinc_sub a
  have hb : MemLp (fun s : ℝ ↦ normalizedSinc (b - s)) 2 volume := by
    have hb' := memLp_two_normalizedSinc_sub b
    refine hb'.congr_norm ?_ (Eventually.of_forall fun s ↦ by rw [normalizedSinc_sub_comm])
    exact (continuous_normalizedSinc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact ha.integrable_mul hb

private lemma norm_exp_add_sub_norm_exp_sub (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) + Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ^ 2 -
      ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.cos (θ₁ - θ₂) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [Real.cos_sub]
  ring

private lemma intervalIntegral_cos_half_eq_normalizedSinc (w : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (2 * Real.pi * w * u)) =
      normalizedSinc w := by
  have hexp := congrArg Complex.re (intervalIntegral_exp_half_eq_normalizedSinc w)
  simp only [Complex.ofReal_re] at hexp
  rw [← hexp]
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (((2 * Real.pi * w * u : ℝ) : ℂ) * Complex.I))
      volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    (continuous_exp_phase w).intervalIntegrable _ _
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

/-- **Reproducing-kernel identity for `normalizedSinc` on $L^2(\mathbb{R})$**:
the Lebesgue convolution integral of two shifted normalized sinc kernels equals a single
shifted normalized sinc kernel. -/
theorem integral_normalizedSinc_mul_sub (a b : ℝ) :
    (∫ s : ℝ, normalizedSinc (s - a) * normalizedSinc (b - s)) = normalizedSinc (b - a) := by
  let Hplus : ℝ → ℂ := fun u ↦ boxModulated a u + boxModulated b u
  let Hminus : ℝ → ℂ := fun u ↦ boxModulated a u - boxModulated b u
  have hIp : Integrable Hplus volume := (integrable_boxModulated a).add (integrable_boxModulated b)
  have hIm : Integrable Hminus volume := (integrable_boxModulated a).sub (integrable_boxModulated b)
  have hL2p : MemLp Hplus 2 volume := (memLp_two_boxModulated a).add (memLp_two_boxModulated b)
  have hL2m : MemLp Hminus 2 volume := (memLp_two_boxModulated a).sub (memLp_two_boxModulated b)
  have hFp2 : MemLp (𝓕 Hplus) 2 volume := hIp.memLp_fourier_two hL2p
  have hFm2 : MemLp (𝓕 Hminus) 2 volume := hIm.memLp_fourier_two hL2m
  have hplanch_p : (∫ ξ : ℝ, ‖𝓕 Hplus ξ‖ ^ 2) = ∫ u : ℝ, ‖Hplus u‖ ^ 2 := by
    rw [← lpNorm_two_sq_eq_integral_norm_sq hFp2, ← lpNorm_two_sq_eq_integral_norm_sq hL2p,
      ← toReal_eLpNorm, ← toReal_eLpNorm, hIp.eLpNorm_fourier_two_eq hL2p]
  have hplanch_m : (∫ ξ : ℝ, ‖𝓕 Hminus ξ‖ ^ 2) = ∫ u : ℝ, ‖Hminus u‖ ^ 2 := by
    rw [← lpNorm_two_sq_eq_integral_norm_sq hFm2, ← lpNorm_two_sq_eq_integral_norm_sq hL2m,
      ← toReal_eLpNorm, ← toReal_eLpNorm, hIm.eLpNorm_fourier_two_eq hL2m]
  have hFp_eq : ∀ ξ : ℝ, 𝓕 Hplus ξ = (normalizedSinc (ξ - a) + normalizedSinc (ξ - b) : ℂ) := by
    intro ξ
    simp only [Hplus, Real.fourier_eq, smul_add]
    rw [integral_add
      (by rw [Real.fourierIntegral_convergent_iff]; exact integrable_boxModulated a)
      (by rw [Real.fourierIntegral_convergent_iff]; exact integrable_boxModulated b),
      ← Real.fourier_eq, ← Real.fourier_eq, fourier_boxModulated_eq, fourier_boxModulated_eq]
  have hFm_eq : ∀ ξ : ℝ, 𝓕 Hminus ξ = (normalizedSinc (ξ - a) - normalizedSinc (ξ - b) : ℂ) := by
    intro ξ
    simp only [Hminus, Real.fourier_eq, smul_sub]
    rw [integral_sub
      (by rw [Real.fourierIntegral_convergent_iff]; exact integrable_boxModulated a)
      (by rw [Real.fourierIntegral_convergent_iff]; exact integrable_boxModulated b),
      ← Real.fourier_eq, ← Real.fourier_eq, fourier_boxModulated_eq, fourier_boxModulated_eq]
  have hInt_p : Integrable (fun ξ : ℝ ↦ ‖𝓕 Hplus ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFp2.aestronglyMeasurable).mp hFp2
  have hInt_m : Integrable (fun ξ : ℝ ↦ ‖𝓕 Hminus ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFm2.aestronglyMeasurable).mp hFm2
  have hInt_up : Integrable (fun u : ℝ ↦ ‖Hplus u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hL2p.aestronglyMeasurable).mp hL2p
  have hInt_um : Integrable (fun u : ℝ ↦ ‖Hminus u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hL2m.aestronglyMeasurable).mp hL2m
  have hlhs : (∫ ξ : ℝ, ‖𝓕 Hplus ξ‖ ^ 2) - (∫ ξ : ℝ, ‖𝓕 Hminus ξ‖ ^ 2) =
      4 * ∫ ξ : ℝ, normalizedSinc (ξ - a) * normalizedSinc (b - ξ) := by
    rw [← integral_sub hInt_p hInt_m, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hFp_eq ξ, hFm_eq ξ, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, normalizedSinc_sub_comm b ξ]
    ring
  have hrhs : (∫ u : ℝ, ‖Hplus u‖ ^ 2) - (∫ u : ℝ, ‖Hminus u‖ ^ 2) =
      4 * normalizedSinc (b - a) := by
    rw [← integral_sub hInt_up hInt_um]
    have hind : (fun u : ℝ ↦ ‖Hplus u‖ ^ 2 - ‖Hminus u‖ ^ 2) =
        Set.indicator (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
          (fun u ↦ 4 * Real.cos (2 * Real.pi * (a - b) * u)) := by
      ext u
      dsimp only [Hplus, Hminus]
      unfold boxModulated
      by_cases hu : u ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.indicator_of_mem hu,
          norm_exp_add_sub_norm_exp_sub]
        congr 2
        ring
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
        norm_num
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_const_mul, intervalIntegral_cos_half_eq_normalizedSinc (a - b),
      normalizedSinc_sub_comm]
  linarith [hlhs, hrhs, hplanch_p, hplanch_m]

/-- Total $L^2(\mathbb{R})$ energy (power) of `normalizedSinc` equals `1`. -/
theorem integral_normalizedSinc_sq :
    (∫ t : ℝ, normalizedSinc t ^ 2) = 1 := by
  have h := integral_normalizedSinc_mul_sub 0 0
  simp only [sub_zero, zero_sub, normalizedSinc_neg, ← sq, normalizedSinc_zero] at h
  exact h

/-- Scaled continuous-time Lebesgue convolution (`MeasureTheory.convolution`) of two
sampling-rate-scaled normalized sinc kernels with sampling period `Ts > 0`:
convolving `r ↦ normalizedSinc (r / Ts - a)` and `r ↦ normalizedSinc (r / Ts - b)` multiplies
the shifted kernel `normalizedSinc (t / Ts - a - b)` by `Ts`. -/
theorem convolution_normalizedSinc_scaled {Ts : ℝ} (hTs : 0 < Ts) (a b t : ℝ) :
    MeasureTheory.convolution
      (fun r : ℝ ↦ normalizedSinc (r / Ts - a))
      (fun r : ℝ ↦ normalizedSinc (r / Ts - b))
      (ContinuousLinearMap.mul ℝ ℝ) volume t =
      Ts * normalizedSinc (t / Ts - a - b) := by
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  let g : ℝ → ℝ := fun s ↦ normalizedSinc (s - a) * normalizedSinc ((t / Ts - b) - s)
  have hcomp := MeasureTheory.Measure.integral_comp_div g Ts
  rw [abs_of_pos hTs, smul_eq_mul] at hcomp
  have hcongr : (∫ r : ℝ, normalizedSinc (r / Ts - a) * normalizedSinc ((t - r) / Ts - b)) =
      ∫ r : ℝ, g (r / Ts) := by
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    dsimp only [g]
    congr 2
    rw [sub_div]
    ring
  rw [hcongr, hcomp, integral_normalizedSinc_mul_sub a (t / Ts - b)]
  congr 2
  ring

end ReproducingKernel

section SincInterpolant

/-- Continuous-time unit-DC-gain shifted low-pass sinc kernel with sampling period `Ts`
and shift `τ` samples. -/
def unitGainSincKernel (Ts τ r : ℝ) : ℝ :=
  Ts⁻¹ * normalizedSinc (r / Ts - τ)

/-- Finite Whittaker–Shannon sinc interpolant reconstructing a continuous-time signal from
discrete samples `{x m | m ∈ S}` at sampling period `Ts`. -/
def sincInterpolant (S : Finset ℤ) (x : ℤ → ℝ) (Ts t : ℝ) : ℝ :=
  ∑ m ∈ S, x m * normalizedSinc (t / Ts - (m : ℝ))

/-- Explicit finite-sum expansion of `sincInterpolant S x Ts t`. -/
theorem sincInterpolant_eq_sum (S : Finset ℤ) (x : ℤ → ℝ) (Ts t : ℝ) :
    sincInterpolant S x Ts t = ∑ m ∈ S, x m * normalizedSinc (t / Ts - (m : ℝ)) := by
  rfl

@[fun_prop]
theorem differentiable_sincInterpolant (S : Finset ℤ) (x : ℤ → ℝ) (Ts : ℝ) :
    Differentiable ℝ (sincInterpolant S x Ts) := by
  unfold sincInterpolant
  fun_prop

@[fun_prop]
theorem continuous_sincInterpolant (S : Finset ℤ) (x : ℤ → ℝ) (Ts : ℝ) :
    Continuous (sincInterpolant S x Ts) :=
  (differentiable_sincInterpolant S x Ts).continuous

/-- **Exact sample reproduction**: evaluating `sincInterpolant S x Ts` at integer multiples
`k * Ts` (`Ts ≠ 0`) recovers `x k` for `k ∈ S` and `0` for `k ∉ S`. -/
theorem sincInterpolant_eval_int_mul (S : Finset ℤ) (x : ℤ → ℝ) {Ts : ℝ} (hTs : Ts ≠ 0)
    (k : ℤ) :
    sincInterpolant S x Ts ((k : ℝ) * Ts) = if k ∈ S then x k else 0 := by
  unfold sincInterpolant
  have hterm : ∀ m ∈ S,
      x m * normalizedSinc ((k : ℝ) * Ts / Ts - (m : ℝ)) = if m = k then x k else 0 := by
    intro m _
    rw [mul_div_cancel_right₀ (k : ℝ) hTs, ← Int.cast_sub, normalizedSinc_intCast (k - m)]
    by_cases hmk : m = k
    · subst hmk
      simp
    · have hsub : k - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmk)
      simp [hmk, hsub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Continuous-time shift of a sinc interpolant by `τ * Ts` seconds (`Ts ≠ 0`) shifts the
normalized sinc kernel index by `τ` samples. -/
theorem sincInterpolant_shift (S : Finset ℤ) (x : ℤ → ℝ) {Ts : ℝ} (hTs : Ts ≠ 0)
    (τ t : ℝ) :
    sincInterpolant S x Ts (t - τ * Ts) =
      ∑ m ∈ S, x m * normalizedSinc (t / Ts - τ - (m : ℝ)) := by
  unfold sincInterpolant
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  rw [sub_div, mul_div_cancel_right₀ τ hTs]

/-- Unnormalized Lebesgue convolution of `sincInterpolant S x Ts` with the shifted sinc
kernel `r ↦ normalizedSinc (r / Ts - τ)` scales the shifted interpolant by `Ts` (`Ts > 0`). -/
theorem convolution_sincInterpolant_raw (S : Finset ℤ) (x : ℤ → ℝ) {Ts : ℝ} (hTs : 0 < Ts)
    (τ t : ℝ) :
    MeasureTheory.convolution
      (sincInterpolant S x Ts)
      (fun r : ℝ ↦ normalizedSinc (r / Ts - τ))
      (ContinuousLinearMap.mul ℝ ℝ) volume t =
      Ts * sincInterpolant S x Ts (t - τ * Ts) := by
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', sincInterpolant]
  have hsum_eq : (fun r : ℝ ↦ (∑ m ∈ S, x m * normalizedSinc (r / Ts - (m : ℝ))) *
        normalizedSinc ((t - r) / Ts - τ)) =
      (fun r : ℝ ↦ ∑ m ∈ S, x m * (normalizedSinc (r / Ts - (m : ℝ)) *
        normalizedSinc ((t - r) / Ts - τ))) := by
    ext r
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _
  have hint : ∀ m ∈ S,
      Integrable (fun r : ℝ ↦ x m * (normalizedSinc (r / Ts - (m : ℝ)) *
        normalizedSinc ((t - r) / Ts - τ))) volume := by
    intro m _
    have hbase := integrable_normalizedSinc_mul_sub (m : ℝ) (t / Ts - τ)
    have hdiv : Integrable (fun r : ℝ ↦ normalizedSinc (r / Ts - (m : ℝ)) *
        normalizedSinc ((t / Ts - τ) - r / Ts)) volume :=
      hbase.comp_div hTs.ne'
    refine (hdiv.const_mul (x m)).congr (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    congr 3
    rw [sub_div]
    ring
  rw [hsum_eq, integral_finsetSum S hint]
  simp_rw [integral_const_mul]
  have hconv : ∀ m ∈ S,
      x m * (∫ r : ℝ, normalizedSinc (r / Ts - (m : ℝ)) *
        normalizedSinc ((t - r) / Ts - τ)) =
      Ts * (x m * normalizedSinc (t / Ts - τ - (m : ℝ))) := by
    intro m _
    have hc := convolution_normalizedSinc_scaled hTs (m : ℝ) τ t
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply'] at hc
    rw [hc, show t / Ts - (m : ℝ) - τ = t / Ts - τ - (m : ℝ) by ring]
    ring
  rw [Finset.sum_congr rfl hconv, ← Finset.mul_sum,
    ← sincInterpolant_shift S x hTs.ne' τ t, sincInterpolant]

/-- **Continuous-time shift-filter equivalence**: Lebesgue convolution of `sincInterpolant S x Ts`
with the unit-DC-gain shifted low-pass sinc filter `unitGainSincKernel Ts τ` equals the
continuous-time shifted signal `sincInterpolant S x Ts (t - τ * Ts)` for all `Ts > 0`. -/
theorem convolution_sincInterpolant_unitGainSincKernel (S : Finset ℤ) (x : ℤ → ℝ)
    {Ts : ℝ} (hTs : 0 < Ts) (τ t : ℝ) :
    MeasureTheory.convolution
      (sincInterpolant S x Ts)
      (unitGainSincKernel Ts τ)
      (ContinuousLinearMap.mul ℝ ℝ) volume t =
      sincInterpolant S x Ts (t - τ * Ts) := by
  have hraw := convolution_sincInterpolant_raw S x hTs τ t
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
    unitGainSincKernel] at hraw ⊢
  have hpull : (fun r : ℝ ↦ sincInterpolant S x Ts r * (Ts⁻¹ * normalizedSinc ((t - r) / Ts - τ))) =
      (fun r : ℝ ↦ Ts⁻¹ * (sincInterpolant S x Ts r * normalizedSinc ((t - r) / Ts - τ))) := by
    ext r
    ring
  rw [hpull, integral_const_mul, hraw, inv_mul_cancel_left₀ hTs.ne']

end SincInterpolant

section RectangularWindow

/-- Rectangularly windowed normalized sinc kernel vanishing outside `[-W, W]`. -/
def rectWindowSinc (W t : ℝ) : ℝ :=
  if |t| ≤ W then normalizedSinc t else 0

@[simp]
theorem rectWindowSinc_of_le {W t : ℝ} (h : |t| ≤ W) :
    rectWindowSinc W t = normalizedSinc t := by
  simp only [rectWindowSinc, h, ↓reduceIte]

@[simp]
theorem rectWindowSinc_of_gt {W t : ℝ} (h : W < |t|) :
    rectWindowSinc W t = 0 := by
  simp only [rectWindowSinc, not_le.mpr h, ↓reduceIte]

/-- Every integer `m` within distance `W : ℕ` of a real query `τ` lies inside the
`(2W + 1)`-element integer interval `[⌊τ⌋ - W, ⌊τ⌋ + W]`. -/
theorem mem_Icc_floor_of_abs_sub_le {W : ℕ} {τ : ℝ} {m : ℤ}
    (h : |τ - (m : ℝ)| ≤ (W : ℝ)) :
    m ∈ Finset.Icc (⌊τ⌋ - (W : ℤ)) (⌊τ⌋ + (W : ℤ)) := by
  rw [Finset.mem_Icc]
  rw [abs_le] at h
  have hfl_le : (⌊τ⌋ : ℝ) ≤ τ := Int.floor_le τ
  have hlt_fl : τ < (⌊τ⌋ : ℝ) + 1 := Int.lt_floor_add_one τ
  constructor
  · have h1 : (⌊τ⌋ : ℝ) - (W : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h1
  · have h2 : (m : ℝ) < (⌊τ⌋ : ℝ) + (W : ℝ) + 1 := by linarith
    have h2' : m < ⌊τ⌋ + (W : ℤ) + 1 := by exact_mod_cast h2
    omega

/-- **Exact support-window reduction**: for any finitely supported discrete signal `x : ℤ → ℝ`
vanishing outside `S : Finset ℤ` and any integer window radius `W : ℕ`, summing the
rectangularly windowed sinc kernel over `S` equals summing over `[⌊τ⌋ - W, ⌊τ⌋ + W]`. -/
theorem sum_rectWindowSinc_eq_Icc_floor {S : Finset ℤ} {x : ℤ → ℝ}
    (hx : ∀ m, m ∉ S → x m = 0) (W : ℕ) (τ : ℝ) :
    (∑ m ∈ S, x m * rectWindowSinc (W : ℝ) (τ - (m : ℝ))) =
      ∑ m ∈ Finset.Icc (⌊τ⌋ - (W : ℤ)) (⌊τ⌋ + (W : ℤ)),
        x m * rectWindowSinc (W : ℝ) (τ - (m : ℝ)) := by
  let I := Finset.Icc (⌊τ⌋ - (W : ℤ)) (⌊τ⌋ + (W : ℤ))
  have hS : (∑ m ∈ S, x m * rectWindowSinc (W : ℝ) (τ - (m : ℝ))) =
      ∑ m ∈ S ∪ I, x m * rectWindowSinc (W : ℝ) (τ - (m : ℝ)) := by
    refine Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ ?_
    rw [hx m hm, zero_mul]
  have hI : (∑ m ∈ I, x m * rectWindowSinc (W : ℝ) (τ - (m : ℝ))) =
      ∑ m ∈ S ∪ I, x m * rectWindowSinc (W : ℝ) (τ - (m : ℝ)) := by
    refine Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ ?_
    have hgt : (W : ℝ) < |τ - (m : ℝ)| := by
      by_contra hnot
      exact hm (mem_Icc_floor_of_abs_sub_le (not_lt.mp hnot))
    rw [rectWindowSinc_of_gt hgt, mul_zero]
  exact hS.trans hI.symm

end RectangularWindow

-- Non-vacuity and sharpness sanity check: `normalizedSinc (1/2) = 2 / π` is strictly
-- between `0` and `1`, while `normalizedSinc 1 = 0`.
example : normalizedSinc (1 / 2 : ℝ) = 2 / Real.pi ∧ normalizedSinc (1 : ℤ) = 0 := by
  constructor
  · rw [normalizedSinc_of_ne_zero (by norm_num)]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]
  · exact normalizedSinc_intCast_of_ne_zero one_ne_zero

end PaperLib.SincInterpolation

end
