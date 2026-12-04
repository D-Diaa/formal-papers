module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Symmetric Improper 1D Fresnel Quadratic Oscillatory Integrals

This module evaluates the symmetric improper Fresnel quadratic integrals
$\lim_{R \to +\infty} \int_{-R}^R e^{\pm i (b / 2) x^2}\,\mathrm{d}x =
\sqrt{2\pi / b}\,e^{\pm i \pi / 4}$ for $b > 0$ and their rescaled fixed-window limits
$\lim_{\lambda \to +\infty} \sqrt{\lambda} \int_{-\delta}^\delta
e^{\pm i \lambda (b / 2) x^2}\,\mathrm{d}x = \sqrt{2\pi / b}\,e^{\pm i \pi / 4}$ ($b, \delta > 0$).

## Main declarations

* `Asymptotics.tendsto_intervalIntegral_cexp_I_sq_symm_atTop`
* `Asymptotics.tendsto_intervalIntegral_cexp_I_mul_sq_atTop`
* `Asymptotics.tendsto_intervalIntegral_cexp_neg_I_mul_sq_atTop`
* `Asymptotics.tendsto_intervalIntegral_cexp_I_neg_mul_sq_atTop`
* `Asymptotics.tendsto_sqrt_mul_intervalIntegral_cexp_I_mul_sq_atTop`
* `Asymptotics.tendsto_sqrt_mul_intervalIntegral_cexp_neg_I_mul_sq_atTop`
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Asymptotics

private lemma cexp_I_pi_div_four :
    Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) =
      ((√2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  have harg : Complex.I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

private lemma star_cexp_I_mul_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- Symmetric unit improper Fresnel integral:
$\lim_{R \to +\infty} \int_{-R}^R e^{i y^2}\,\mathrm{d}y = \sqrt{\pi}\,e^{i \pi / 4}$. -/
theorem tendsto_intervalIntegral_cexp_I_sq_symm_atTop :
    Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)) atTop
      (𝓝 (((√Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)))) := by
  have hcont : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)) := by fun_prop
  have hsymm : ∀ R : ℝ, (∫ y in (-R)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2)) =
      2 * ∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2) := fun R ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
      (hcont.intervalIntegrable 0 R)]
    have hrefl : (∫ y in (-R)..(0 : ℝ), Complex.exp (Complex.I * (y : ℂ) ^ 2)) =
        ∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2) := by
      have h1 := intervalIntegral.integral_comp_neg (a := -R) (b := 0)
        (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2))
      simpa using h1
    rw [hrefl]; ring
  have hlim := (Real.tendsto_intervalIntegral_exp_I_sq_atTop 0).const_mul (2 : ℂ)
  have hval : (2 : ℂ) * ((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)) =
      ((√Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) := by
    rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero, cexp_I_pi_div_four]
    have hsqrt : √(Real.pi / 2) = √Real.pi * (√2 / 2) := by
      rw [Real.sqrt_div Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    rw [hsqrt]
    push_cast
    ring
  rw [hval] at hlim
  exact hlim.congr fun R ↦ (hsymm R).symm

/-- Improper symmetric Fresnel oscillatory integral for curvature $b > 0$:
$\lim_{R \to +\infty} \int_{-R}^R e^{i (b / 2) x^2}\,\mathrm{d}x =
\sqrt{2\pi / b}\,e^{i \pi / 4}$. -/
theorem tendsto_intervalIntegral_cexp_I_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, Complex.exp (Complex.I * ((b / 2 * x ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)))) := by
  set c : ℝ := √(b / 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let Φ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)
  have hcov : ∀ R : ℝ,
      (∫ x in (-R)..R, Complex.exp (Complex.I * ((b / 2 * x ^ 2 : ℝ) : ℂ))) =
        ((c⁻¹ : ℝ) : ℂ) * ∫ y in (-(c * R))..(c * R), Φ y := by
    intro R
    have hpt : (fun x : ℝ ↦ Complex.exp (Complex.I * ((b / 2 * x ^ 2 : ℝ) : ℂ))) =
        fun x : ℝ ↦ Φ (c * x) := by
      ext x
      dsimp only [Φ]
      congr 2
      have hsq : b / 2 = c ^ 2 := (Real.sq_sqrt (by positivity)).symm
      rw [hsq]
      push_cast
      ring
    rw [hpt, intervalIntegral.integral_comp_mul_left Φ hc.ne', mul_neg, Complex.real_smul]
  have hscale : Tendsto (fun R : ℝ ↦ c * R) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hlim := (tendsto_intervalIntegral_cexp_I_sq_symm_atTop.comp hscale).const_mul
    ((c⁻¹ : ℝ) : ℂ)
  have hval : ((c⁻¹ : ℝ) : ℂ) *
      (((√Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) =
      ((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) := by
    have hreal : c⁻¹ * √Real.pi = √(2 * Real.pi / b) := by
      dsimp only [c]
      rw [inv_mul_eq_div, ← Real.sqrt_div Real.pi_pos.le]
      congr 1
      field_simp [hb.ne']
    rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
  rw [hval] at hlim
  exact hlim.congr fun R ↦ (hcov R).symm

/-- Negative-sign improper symmetric Fresnel oscillatory integral for $b > 0$:
$\lim_{R \to +\infty} \int_{-R}^R e^{-i (b / 2) x^2}\,\mathrm{d}x =
\sqrt{2\pi / b}\,e^{-i \pi / 4}$. -/
theorem tendsto_intervalIntegral_cexp_neg_I_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, Complex.exp (-Complex.I * ((b / 2 * x ^ 2 : ℝ) : ℂ)))
      atTop
      (𝓝 (((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)))) := by
  have hlim := (continuous_star.tendsto _).comp (tendsto_intervalIntegral_cexp_I_mul_sq_atTop hb)
  have hval : star (((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) =
      ((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) := by
    have harg : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, harg,
      star_cexp_I_mul_ofReal]
  rw [hval] at hlim
  refine hlim.congr fun R ↦ ?_
  dsimp only [Function.comp_def]
  have hcomm : star (∫ x in (-R)..R, Complex.exp (Complex.I * ((b / 2 * x ^ 2 : ℝ) : ℂ))) =
      ∫ x in (-R)..R, star (Complex.exp (Complex.I * ((b / 2 * x ^ 2 : ℝ) : ℂ))) :=
    (intervalIntegral.intervalIntegral_conj).symm
  rw [hcomm]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  exact star_cexp_I_mul_ofReal (b / 2 * x ^ 2)

/-- Negative-curvature improper symmetric Fresnel integral written with phase $-(b / 2) x^2$. -/
theorem tendsto_intervalIntegral_cexp_I_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, Complex.exp (Complex.I * ((-(b / 2) * x ^ 2 : ℝ) : ℂ)))
      atTop
      (𝓝 (((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)))) := by
  refine (tendsto_intervalIntegral_cexp_neg_I_mul_sq_atTop hb).congr fun R ↦ ?_
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 1
  push_cast
  ring

/-- Rescaled fixed-window high-frequency Fresnel limit on $[-\delta, \delta]$ for $b > 0$ and
$\delta > 0$:
$\lim_{\lambda \to +\infty} \sqrt{\lambda} \int_{-\delta}^\delta e^{i \lambda (b / 2) x^2}\,
\mathrm{d}x = \sqrt{2\pi / b}\,e^{i \pi / 4}$. -/
theorem tendsto_sqrt_mul_intervalIntegral_cexp_I_mul_sq_atTop {b δ : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        ∫ x in (-δ)..δ, Complex.exp (Complex.I * ((lam * (b / 2) * x ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)))) := by
  have hscale : Tendsto (fun lam : ℝ ↦ √lam * δ) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hδ Real.tendsto_sqrt_atTop
  have hlim := (tendsto_intervalIntegral_cexp_I_mul_sq_atTop hb).comp hscale
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_def]
  let Φ : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))
  have hpt : (fun x : ℝ ↦ Complex.exp (Complex.I * ((lam * (b / 2) * x ^ 2 : ℝ) : ℂ))) =
      fun x : ℝ ↦ Φ (√lam * x) := by
    ext x
    dsimp only [Φ]
    congr 2
    have hsq : lam = (√lam) ^ 2 := (Real.sq_sqrt hlam.le).symm
    conv_lhs => rw [hsq]
    push_cast
    ring
  rw [hpt, ← Complex.real_smul, intervalIntegral.smul_integral_comp_mul_left Φ (√lam), mul_neg]

/-- Negative-sign rescaled fixed-window Fresnel limit on $[-\delta, \delta]$ for $b > 0$ and
$\delta > 0$. -/
theorem tendsto_sqrt_mul_intervalIntegral_cexp_neg_I_mul_sq_atTop {b δ : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        ∫ x in (-δ)..δ, Complex.exp (-Complex.I * ((lam * (b / 2) * x ^ 2 : ℝ) : ℂ)))
      atTop
      (𝓝 (((√(2 * Real.pi / b) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)))) := by
  have hscale : Tendsto (fun lam : ℝ ↦ √lam * δ) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hδ Real.tendsto_sqrt_atTop
  have hlim := (tendsto_intervalIntegral_cexp_neg_I_mul_sq_atTop hb).comp hscale
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [Function.comp_def]
  let Φ : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * ((b / 2 * u ^ 2 : ℝ) : ℂ))
  have hpt : (fun x : ℝ ↦ Complex.exp (-Complex.I * ((lam * (b / 2) * x ^ 2 : ℝ) : ℂ))) =
      fun x : ℝ ↦ Φ (√lam * x) := by
    ext x
    dsimp only [Φ]
    congr 2
    have hsq : lam = (√lam) ^ 2 := (Real.sq_sqrt hlam.le).symm
    conv_lhs => rw [hsq]
    push_cast
    ring
  rw [hpt, ← Complex.real_smul, intervalIntegral.smul_integral_comp_mul_left Φ (√lam), mul_neg]

end Asymptotics
