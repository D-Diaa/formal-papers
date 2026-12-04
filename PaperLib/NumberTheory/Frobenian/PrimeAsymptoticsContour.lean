module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Trapezoid Contour Weight and Bilateral Laplace Strip Bounds

This module defines the piecewise-linear trapezoid contour weight `NumberTheory.trapWeight` on
`[0, 1]` and establishes its closed-form bilateral Laplace transform, contour admissibility, and
vertical-strip bounds used in effective ray-class and Frobenian prime-number asymptotics.

## Main declarations

* `NumberTheory.trapWeight`, `NumberTheory.trapWeight_def`: piecewise-linear trapezoid weight on
  `[0, 1]` with slope `δ⁻¹` on `[0, δ]`, plateau `1` on `[δ, 1 - δ]`, and slope `-δ⁻¹` on
  `[1 - δ, 1]`.
* `NumberTheory.trapWeight_zero`, `NumberTheory.trapWeight_nonneg`,
  `NumberTheory.trapWeight_le_one`, `NumberTheory.trapWeight_eq_zero_of_notMem`,
  `NumberTheory.continuous_trapWeight`, `NumberTheory.trapWeight_eq_left`,
  `NumberTheory.trapWeight_eq_mid`, `NumberTheory.trapWeight_eq_right`: pointwise, support, and
  continuity properties.
* `NumberTheory.bilatLaplace_trapWeight`, `NumberTheory.isAdmissibleContourWeight_trapWeight`:
  explicit bilateral Laplace transform and contour admissibility for `0 < δ < 1 / 2`.
* `NumberTheory.norm_bilatLaplace_trapWeight_neg_le_exp`,
  `NumberTheory.norm_bilatLaplace_trapWeight_neg_le_div_norm_sq`,
  `NumberTheory.norm_bilatLaplace_trapWeight_half_line_le`,
  `NumberTheory.norm_bilatLaplace_trapWeight_zero_le`,
  `NumberTheory.norm_mul_bilatLaplace_trapWeight_sub_le`: strip, half-line, and main-term bounds.
* `NumberTheory.log_add_four_le_eight_rpow`,
  `NumberTheory.summable_succ_rpow_neg_three_halves`,
  `NumberTheory.integrable_one_add_abs_rpow_neg_three_halves`,
  `NumberTheory.inv_quarter_add_sq_le`,
  `NumberTheory.log_abs_add_three_div_quarter_add_sq_le`: strip-summation and vertical-integral
  dominating bounds.
-/

public noncomputable section

open Complex MeasureTheory Set
open TauCeti.LFunctions

namespace NumberTheory

/-- Piecewise-linear trapezoid contour weight on `[0, 1]` rising linearly from `0` to `1` on
`[0, δ]`, constant `1` on `[δ, 1 - δ]`, and falling linearly from `1` to `0` on `[1 - δ, 1]`. -/
def trapWeight (δ u : ℝ) : ℝ := max 0 (min 1 (min (u / δ) ((1 - u) / δ)))

/-- Definitional expansion of `NumberTheory.trapWeight`. -/
theorem trapWeight_def (δ u : ℝ) :
    trapWeight δ u = max 0 (min 1 (min (u / δ) ((1 - u) / δ))) := (rfl)

/-- `trapWeight δ u` vanishes at `u = 0` for `0 < δ`. -/
@[simp]
theorem trapWeight_zero (δ : ℝ) : trapWeight δ 0 = 0 := by
  rw [trapWeight_def, zero_div, max_eq_left_iff]
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- `trapWeight δ u` is everywhere nonnegative. -/
theorem trapWeight_nonneg (δ u : ℝ) : 0 ≤ trapWeight δ u :=
  le_max_left _ _

/-- `trapWeight δ u` is bounded above by `1`. -/
theorem trapWeight_le_one (δ u : ℝ) : trapWeight δ u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- `trapWeight δ u` vanishes outside `[0, 1]` for `0 < δ`. -/
theorem trapWeight_eq_zero_of_notMem {δ u : ℝ} (hδ : 0 < δ) (hu : u ∉ Set.Icc 0 1) :
    trapWeight δ u = 0 := by
  rw [trapWeight_def, max_eq_left_iff]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  refine (min_le_right _ _).trans ?_
  rcases hu with h0 | h1
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg h0.le hδ.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

/-- `trapWeight δ` is continuous on `ℝ`. -/
theorem continuous_trapWeight (δ : ℝ) : Continuous (trapWeight δ) := by
  refine continuous_const.max (continuous_const.min ?_)
  exact (continuous_id.div_const δ).min ((continuous_const.sub continuous_id).div_const δ)

/-- On the left ramp `[0, δ]`, `trapWeight δ u = u / δ`. -/
theorem trapWeight_eq_left {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hu : u ∈ Set.Icc 0 δ) : trapWeight δ u = u / δ := by
  have hu0 : 0 ≤ u / δ := div_nonneg hu.1 hδ.le
  have hu1 : u / δ ≤ 1 := (div_le_one hδ).mpr hu.2
  have hr : u / δ ≤ (1 - u) / δ := div_le_div_of_nonneg_right (by linarith [hu.2]) hδ.le
  rw [trapWeight_def, min_eq_left hr, min_eq_right hu1, max_eq_right hu0]

/-- On the plateau `[δ, 1 - δ]`, `trapWeight δ u = 1`. -/
theorem trapWeight_eq_mid {δ u : ℝ} (hδ : 0 < δ) (hu : u ∈ Set.Icc δ (1 - δ)) :
    trapWeight δ u = 1 := by
  have hl : 1 ≤ u / δ := (one_le_div hδ).mpr hu.1
  have hr : 1 ≤ (1 - u) / δ := (one_le_div hδ).mpr (by linarith [hu.2])
  rw [trapWeight_def, min_eq_left (le_min hl hr), max_eq_right zero_le_one]

/-- On the right ramp `[1 - δ, 1]`, `trapWeight δ u = (1 - u) / δ`. -/
theorem trapWeight_eq_right {δ u : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hu : u ∈ Set.Icc (1 - δ) 1) : trapWeight δ u = (1 - u) / δ := by
  have hr0 : 0 ≤ (1 - u) / δ := div_nonneg (by linarith [hu.2]) hδ.le
  have hr1 : (1 - u) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [hu.1])
  have hl : (1 - u) / δ ≤ u / δ := div_le_div_of_nonneg_right (by linarith [hu.1]) hδ.le
  rw [trapWeight_def, min_eq_right hl, min_eq_right hr1, max_eq_right hr0]

/-- Closed-form bilateral Laplace transform of `trapWeight δ` for `0 < δ < 1 / 2` and `s ≠ 0`. -/
theorem bilatLaplace_trapWeight {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {s : ℂ} (hs : s ≠ 0) :
    bilatLaplace (trapWeight δ) s =
      (1 - Complex.exp (-s * (δ : ℂ)) - Complex.exp (-s * ((1 - δ : ℝ) : ℂ)) +
        Complex.exp (-s)) / ((δ : ℂ) * s ^ 2) := by
  let g : ℝ → ℂ := fun u ↦ (trapWeight δ u : ℂ) * Complex.exp (-s * (u : ℂ))
  have hint : Integrable g :=
    ((Complex.continuous_ofReal.comp (continuous_trapWeight δ)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        fun u hu ↦ by by_contra hnot; exact hu (by simp [trapWeight_eq_zero_of_notMem hδ0 hnot]))
  have hlin (a b c d : ℝ) (hab : a ≤ b)
      (hfg : ∀ u ∈ Set.Icc a b, trapWeight δ u = c * u + d) :
      ∫ u in a..b, g u =
        (-((c * (b : ℂ) + d) / s + c / s ^ 2) * Complex.exp (-s * (b : ℂ))) -
        (-((c * (a : ℂ) + d) / s + c / s ^ 2) * Complex.exp (-s * (a : ℂ))) := by
    rw [intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ ((c : ℂ) * (x : ℂ) + (d : ℂ)) * Complex.exp (-s * (x : ℂ)))
      fun u hu ↦ by rw [Set.uIcc_of_le hab] at hu; dsimp only [g]; rw [hfg u hu]; push_cast; rfl]
    have hint_ab : IntervalIntegrable
        (fun x : ℝ ↦ ((c : ℂ) * (x : ℂ) + (d : ℂ)) * Complex.exp (-s * (x : ℂ))) volume a b :=
      (((Complex.continuous_ofReal.const_mul (c : ℂ)).add continuous_const).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable a b
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦
        -((c * (x : ℂ) + d) / s + c / s ^ 2) * Complex.exp (-s * (x : ℂ)))
      (fun u _ ↦ ?_) hint_ab
    have h1 : HasDerivAt (fun x : ℝ ↦ -((c * (x : ℂ) + d) / s + c / s ^ 2)) (-(c / s)) u :=
      ((((((Complex.ofRealCLM.hasDerivAt).const_mul (c : ℂ)).add_const (d : ℂ)).div_const
        s).add_const ((c : ℂ) / s ^ 2)).fun_neg).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
        ((-s) * Complex.exp (-s * (u : ℂ))) u := by
      simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt).const_mul (-s)).cexp
    refine (h1.mul h2).congr_deriv ?_
    have hcoeff :
        -(↑c / s) + -((↑c * ↑u + ↑d) / s + ↑c / s ^ 2) * (-s) = ↑c * ↑u + ↑d := by
      field_simp [hs]
      ring
    calc
      -(↑c / s) * Complex.exp (-s * ↑u) +
          -((↑c * ↑u + ↑d) / s + ↑c / s ^ 2) * (-s * Complex.exp (-s * ↑u))
        = (-(↑c / s) + -((↑c * ↑u + ↑d) / s + ↑c / s ^ 2) * (-s)) *
            Complex.exp (-s * ↑u) := by ring
      _ = (↑c * ↑u + ↑d) * Complex.exp (-s * ↑u) := by rw [hcoeff]
  rw [bilatLaplace_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ by simp [trapWeight_eq_zero_of_notMem hδ0 hu]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := δ)
      hint.intervalIntegrable hint.intervalIntegrable,
    ← intervalIntegral.integral_add_adjacent_intervals (a := δ) (b := 1 - δ) (c := 1)
      hint.intervalIntegrable hint.intervalIntegrable,
    hlin 0 δ δ⁻¹ 0 hδ0.le (fun u hu ↦ by rw [trapWeight_eq_left hδ0 hδ1.le hu]; ring),
    hlin δ (1 - δ) 0 1 (by linarith) (fun u hu ↦ by rw [trapWeight_eq_mid hδ0 hu]; ring),
    hlin (1 - δ) 1 (-δ⁻¹) δ⁻¹ (by linarith)
      (fun u hu ↦ by rw [trapWeight_eq_right hδ0 hδ1.le hu]; ring)]
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  push_cast
  simp only [mul_zero, zero_add, Complex.exp_zero, mul_one]
  field_simp [hs, hδc]
  ring

/-- For `0 < δ < 1 / 2`, `trapWeight δ` is an admissible contour weight. -/
theorem isAdmissibleContourWeight_trapWeight {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    IsAdmissibleContourWeight (trapWeight δ) := by
  rw [isAdmissibleContourWeight_iff]
  refine ⟨continuous_trapWeight δ, fun _ hu ↦ trapWeight_eq_zero_of_notMem hδ0 hu,
    16 * Real.exp 2 / δ, by positivity, fun s hs ↦ ?_⟩
  have hre := abs_le.mp hs
  by_cases hnorm : 1 ≤ ‖s‖
  · rw [bilatLaplace_trapWeight hδ0 hδ1 (fun h ↦ by subst h; norm_num at hnorm),
      norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    have he1 : ‖Complex.exp (-s * (δ : ℂ))‖ ≤ Real.exp 2 := by
      rw [Complex.norm_exp, show (-s * (δ : ℂ)).re = -s.re * δ by simp]
      exact Real.exp_le_exp.mpr (by nlinarith [hre.1, hre.2])
    have he2 : ‖Complex.exp (-s * ((1 - δ : ℝ) : ℂ))‖ ≤ Real.exp 2 := by
      rw [Complex.norm_exp, show (-s * ((1 - δ : ℝ) : ℂ)).re = -s.re * (1 - δ) by simp]
      exact Real.exp_le_exp.mpr (by nlinarith [hre.1, hre.2])
    have he3 : ‖Complex.exp (-s)‖ ≤ Real.exp 2 := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by simp; linarith)
    have h1e : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hnum : ‖1 - Complex.exp (-s * (δ : ℂ)) - Complex.exp (-s * ((1 - δ : ℝ) : ℂ)) +
        Complex.exp (-s)‖ ≤ 4 * Real.exp 2 := by
      have h1 := norm_add_le
        (1 - Complex.exp (-s * (δ : ℂ)) - Complex.exp (-s * ((1 - δ : ℝ) : ℂ)))
        (Complex.exp (-s))
      have h2 := norm_sub_le (1 - Complex.exp (-s * (δ : ℂ)))
        (Complex.exp (-s * ((1 - δ : ℝ) : ℂ)))
      have h3 := norm_sub_le (1 : ℂ) (Complex.exp (-s * (δ : ℂ)))
      simp only [norm_one] at h3; linarith
    have hden : (1 + ‖s‖) ^ 2 / 4 ≤ ‖s‖ ^ 2 := by nlinarith
    calc _ ≤ (4 * Real.exp 2) / (δ * ‖s‖ ^ 2) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4 * Real.exp 2) / (δ * ((1 + ‖s‖) ^ 2 / 4)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hden hδ0.le)
      _ = (16 * Real.exp 2 / δ) / (1 + ‖s‖) ^ 2 := by field_simp [hδ0.ne']; ring
  · push Not at hnorm
    have hbd (u : ℝ) : ‖(trapWeight δ u : ℂ) * Complex.exp (-s * (u : ℂ))‖ ≤
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ Real.exp 2) u := by
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (trapWeight_nonneg δ u), Complex.norm_exp]
        exact (mul_le_mul (trapWeight_le_one δ u)
          (Real.exp_le_exp.mpr (by simp; nlinarith [hu.1, hu.2, hre.1, hre.2]))
          (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [Set.indicator_of_notMem hu, trapWeight_eq_zero_of_notMem hδ0 hu]; simp
    have hint : ‖bilatLaplace (trapWeight δ) s‖ ≤ Real.exp 2 := by
      rw [bilatLaplace_def]
      exact (norm_integral_le_of_norm_le
        ((integrableOn_const (μ := volume) (s := Icc (0 : ℝ) 1) (C := Real.exp 2)
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
        (Filter.Eventually.of_forall hbd)).trans_eq
        (by
          rw [integral_indicator measurableSet_Icc, setIntegral_const]
          simp [measureReal_def, Real.volume_Icc])
    have h4 : (1 + ‖s‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg s]
    have hC4 : Real.exp 2 ≤ (16 * Real.exp 2 / δ) / 4 := by
      have hle : Real.exp 2 * δ ≤ 4 * Real.exp 2 := by nlinarith [Real.exp_pos 2]
      rw [le_div_iff₀ (by positivity), le_div_iff₀ hδ0]; linarith
    exact (hint.trans hC4).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h4)

/-- Exponential strip bound on `bilatLaplace (trapWeight δ) (-z)` for `0 ≤ z.re`. -/
theorem norm_bilatLaplace_trapWeight_neg_le_exp {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : 0 ≤ z.re) :
    ‖bilatLaplace (trapWeight δ) (-z)‖ ≤ Real.exp z.re := by
  rw [bilatLaplace_def]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_const (μ := volume) (s := Icc (0 : ℝ) 1) (C := Real.exp z.re)
        (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq
    (by
      rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp [measureReal_def, Real.volume_Icc])
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu, neg_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (trapWeight_nonneg δ u), Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul (trapWeight_le_one δ u)
      (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])) (Real.exp_pos _).le zero_le_one).trans_eq
      (one_mul _)
  · rw [Set.indicator_of_notMem hu, trapWeight_eq_zero_of_notMem hδ hu]; simp

/-- Inverse-quadratic decay of `bilatLaplace (trapWeight δ) (-z)` for `0 < z.re`. -/
theorem norm_bilatLaplace_trapWeight_neg_le_div_norm_sq {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) {z : ℂ} (hz : 0 < z.re) :
    ‖bilatLaplace (trapWeight δ) (-z)‖ ≤ 4 * Real.exp z.re / (δ * ‖z‖ ^ 2) := by
  have hz0 : -z ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  rw [bilatLaplace_trapWeight hδ0 hδ1 hz0, norm_div, norm_mul, norm_pow, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  have he1 : ‖Complex.exp (z * (δ : ℂ))‖ ≤ Real.exp z.re := by
    rw [Complex.norm_exp, show (z * (δ : ℂ)).re = z.re * δ by simp]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have he2 : ‖Complex.exp (z * ((1 - δ : ℝ) : ℂ))‖ ≤ Real.exp z.re := by
    rw [Complex.norm_exp, show (z * ((1 - δ : ℝ) : ℂ)).re = z.re * (1 - δ) by simp]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have he3 : ‖Complex.exp z‖ ≤ Real.exp z.re := by rw [Complex.norm_exp]
  have h1e : (1 : ℝ) ≤ Real.exp z.re := Real.one_le_exp hz.le
  have hnum : ‖1 - Complex.exp (-(-z) * (δ : ℂ)) -
      Complex.exp (-(-z) * ((1 - δ : ℝ) : ℂ)) + Complex.exp (-(-z))‖ ≤ 4 * Real.exp z.re := by
    simp only [neg_neg] at he1 he2 ⊢
    have h1 := norm_add_le (1 - Complex.exp (z * (δ : ℂ)) -
      Complex.exp (z * ((1 - δ : ℝ) : ℂ))) (Complex.exp z)
    have h2 := norm_sub_le (1 - Complex.exp (z * (δ : ℂ)))
      (Complex.exp (z * ((1 - δ : ℝ) : ℂ)))
    have h3 := norm_sub_le (1 : ℂ) (Complex.exp (z * (δ : ℂ)))
    simp only [norm_one] at h3; linarith
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Decay bound for `bilatLaplace (trapWeight δ)` along the line `Re(s) = -1 / 2`. -/
theorem norm_bilatLaplace_trapWeight_half_line_le {δ a : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (ha : 0 < a) (t : ℝ) :
    ‖bilatLaplace (trapWeight δ) (-(-1 / 2 + (t : ℂ) * Complex.I) * (a : ℂ))‖ ≤
      4 / (δ * a ^ 2 * (1 / 4 + t ^ 2)) := by
  set s : ℂ := -(-1 / 2 + (t : ℂ) * Complex.I) * (a : ℂ)
  have hs_re : s.re = a / 2 := by dsimp only [s]; simp; ring
  have hs_sq : ‖s‖ ^ 2 = a ^ 2 * (1 / 4 + t ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hs_re,
      show s.im = -(t * a) by dsimp only [s]; simp]; ring
  have hs0 : s ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; rw [hs_re] at hre; simp at hre; linarith
  rw [bilatLaplace_trapWeight hδ0 hδ1 hs0, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hδ0.le, hs_sq]
  have he1 : ‖Complex.exp (-s * (δ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, show (-s * (δ : ℂ)).re = -(s.re * δ) by simp]
    exact Real.exp_le_one_iff.mpr (by rw [hs_re]; nlinarith)
  have he2 : ‖Complex.exp (-s * ((1 - δ : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, show (-s * ((1 - δ : ℝ) : ℂ)).re = -(s.re * (1 - δ)) by simp]
    exact Real.exp_le_one_iff.mpr (by rw [hs_re]; nlinarith)
  have he3 : ‖Complex.exp (-s)‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by simp [hs_re]; linarith)
  have hnum : ‖1 - Complex.exp (-s * (δ : ℂ)) - Complex.exp (-s * ((1 - δ : ℝ) : ℂ)) +
      Complex.exp (-s)‖ ≤ 4 := by
    have h1 := norm_add_le (1 - Complex.exp (-s * (δ : ℂ)) -
      Complex.exp (-s * ((1 - δ : ℝ) : ℂ))) (Complex.exp (-s))
    have h2 := norm_sub_le (1 - Complex.exp (-s * (δ : ℂ)))
      (Complex.exp (-s * ((1 - δ : ℝ) : ℂ)))
    have h3 := norm_sub_le (1 : ℂ) (Complex.exp (-s * (δ : ℂ)))
    simp only [norm_one] at h3; linarith
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)

/-- Bound on `bilatLaplace (trapWeight δ) 0`. -/
theorem norm_bilatLaplace_trapWeight_zero_le {δ : ℝ} (hδ : 0 < δ) :
    ‖bilatLaplace (trapWeight δ) 0‖ ≤ 1 := by
  simpa using norm_bilatLaplace_trapWeight_neg_le_exp hδ (z := 0) (by simp)

/-- Main-term comparison `‖(log x + η) * bilatLaplace (trapWeight (η / (log x + η))) (-(log x + η))
- x‖ ≤ 2 * x * η + exp η`. -/
theorem norm_mul_bilatLaplace_trapWeight_sub_le {x η : ℝ} (hx : 2 ≤ x)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 6) :
    let a : ℝ := Real.log x + η
    let δ : ℝ := η / a
    ‖(a : ℂ) * bilatLaplace (trapWeight δ) (-(a : ℂ)) - (x : ℂ)‖ ≤
      2 * x * η + Real.exp η := by
  intro a δ
  have ha_pos : 0 < a := by positivity [Real.log_pos (by linarith : 1 < x)]
  have hlog2 : (1 / 2 : ℝ) < Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hx)
  have hδ0 : 0 < δ := div_pos hη0 ha_pos
  have hδ1 : δ < 1 / 2 := (div_lt_iff₀ ha_pos).mpr (by dsimp only [a]; linarith)
  have hcont : Continuous (fun u : ℝ ↦ trapWeight δ u * Real.exp (a * u)) :=
    (continuous_trapWeight δ).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hofReal : bilatLaplace (trapWeight δ) (-(a : ℂ)) =
      Complex.ofReal (∫ u in (0 : ℝ)..1, trapWeight δ u * Real.exp (a * u)) := by
    rw [bilatLaplace_def]
    have hfun : (fun u : ℝ ↦
        (trapWeight δ u : ℂ) * Complex.exp (-(-(a : ℂ)) * (u : ℂ))) =
        fun u : ℝ ↦ ((trapWeight δ u * Real.exp (a * u) : ℝ) : ℂ) := by
      funext u; simp [Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hfun]
    refine (integral_ofReal (𝕜 := ℂ)
      (f := fun u : ℝ ↦ trapWeight δ u * Real.exp (a * u))).trans ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0 : ℝ) 1)
        fun u hu ↦ by simp [trapWeight_eq_zero_of_notMem hδ0 hu],
      integral_Icc_eq_integral_Ioc]
  have hexp_int (u₁ u₂ : ℝ) :
      a * ∫ u in u₁..u₂, Real.exp (a * u) = Real.exp (a * u₂) - Real.exp (a * u₁) := by
    have hd : ∀ u ∈ Set.uIcc u₁ u₂,
        HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * u)) u := fun u _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul a).exp
    have hint' : IntervalIntegrable (fun u : ℝ ↦ a * Real.exp (a * u)) volume u₁ u₂ :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable u₁ u₂
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint'
  have hup : a * ∫ u in (0 : ℝ)..1, trapWeight δ u * Real.exp (a * u) ≤ x * Real.exp η := by
    have hmono : ∫ u in (0 : ℝ)..1, trapWeight δ u * Real.exp (a * u) ≤
        ∫ u in (0 : ℝ)..1, Real.exp (a * u) :=
      intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).intervalIntegrable 0 1) fun u _ ↦
          mul_le_of_le_one_left (Real.exp_pos _).le (trapWeight_le_one δ u)
    have hle := (mul_le_mul_of_nonneg_left hmono ha_pos.le).trans_eq (hexp_int 0 1)
    have hexp_a : Real.exp (a * 1) = x * Real.exp η := by
      dsimp only [a]; rw [mul_one, Real.exp_add, Real.exp_log (by linarith)]
    linarith [Real.exp_pos (a * 0)]
  have hlo : x - Real.exp η ≤ a * ∫ u in (0 : ℝ)..1, trapWeight δ u * Real.exp (a * u) := by
    have hnn (u₁ u₂ : ℝ) (hu : u₁ ≤ u₂) :
        0 ≤ ∫ u in u₁..u₂, trapWeight δ u * Real.exp (a * u) :=
      intervalIntegral.integral_nonneg hu fun u _ ↦
        mul_nonneg (trapWeight_nonneg δ u) (Real.exp_pos _).le
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ)
        (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (a := δ) (b := 1 - δ) (c := 1)
        (hcont.intervalIntegrable δ (1 - δ)) (hcont.intervalIntegrable (1 - δ) 1)]
    have hmid : ∫ u in δ..(1 - δ), trapWeight δ u * Real.exp (a * u) =
        ∫ u in δ..(1 - δ), Real.exp (a * u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu; rw [trapWeight_eq_mid hδ0 hu, one_mul]
    have h1 : x - Real.exp η = a * ∫ u in δ..(1 - δ), Real.exp (a * u) := by
      rw [hexp_int]
      have haδ : a * δ = η := mul_div_cancel₀ η ha_pos.ne'
      have ha1δ : a * (1 - δ) = Real.log x := by dsimp only [a] at *; linarith
      rw [ha1δ, haδ, Real.exp_log (by linarith)]
    nlinarith [hnn 0 δ hδ0.le, hnn (1 - δ) 1 (by linarith),
      mul_nonneg ha_pos.le (hnn 0 δ hδ0.le), mul_nonneg ha_pos.le (hnn (1 - δ) 1 (by linarith))]
  have hexpη : Real.exp η - 1 ≤ 2 * η := by
    have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have h2 : Real.exp η ≤ (1 - η)⁻¹ := by
      rw [← inv_inv (Real.exp η), ← Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    have h3 : (1 - η)⁻¹ ≤ 1 + 2 * η := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  rw [hofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_le]
  constructor <;> nlinarith [Real.exp_pos η]

/-- Quarter-root logarithmic bound `log (u + 4) ≤ 8 * u ^ (1 / 4)` for `1 ≤ u`. -/
theorem log_add_four_le_eight_rpow {u : ℝ} (hu : 1 ≤ u) :
    Real.log (u + 4) ≤ 8 * u ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos (by linarith : 0 < u + 4) (1 / 4 : ℝ))
  rw [Real.log_rpow (by linarith)] at h1
  have h2 : (u + 4) ^ (1 / 4 : ℝ) ≤ 2 * u ^ (1 / 4 : ℝ) := by
    calc (u + 4) ^ (1 / 4 : ℝ)
        ≤ (16 * u) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (16 : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ = 2 * u ^ (1 / 4 : ℝ) := by
          congr 1; rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

/-- Summability of `((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))` over `k : ℕ`. -/
theorem summable_succ_rpow_neg_three_halves :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
  ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
    Nat.succ_injective).congr fun k ↦ by
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _), Nat.succ_eq_add_one]

/-- Integrability of `(1 + |t|) ^ (-(3 / 2 : ℝ))` on `ℝ`. -/
theorem integrable_one_add_abs_rpow_neg_three_halves :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
  have hIoc : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(3 / 2 : ℝ))) (Ioc 0 1) :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (show (1 : ℝ) + x ≠ 0 by linarith [hx.1])).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hIoi1 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(3 / 2 : ℝ))) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (c := 1) (by norm_num)
      (by norm_num)).mono' (((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (show (1 : ℝ) + x ≠ 0 by linarith [Set.mem_Ioi.mp hx])).aestronglyMeasurable
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hIoi : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi1
  have hpos : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) (Ioi 0) :=
    hIoi.congr_fun (fun t ht ↦ by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) (Iic 0) := by
    refine ((by simpa using hIoi.comp_neg : IntegrableOn (fun t : ℝ ↦ (1 + (-t)) ^ (-(3 / 2 : ℝ)))
      (Iio 0)).congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    dsimp only; rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hneg.union hpos

/-- Dominating bound `1 / (1 / 4 + t ^ 2) ≤ 8 * (1 + |t|) ^ (-(3 / 2 : ℝ))`. -/
theorem inv_quarter_add_sq_le (t : ℝ) :
    1 / (1 / 4 + t ^ 2) ≤ 8 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have ht := abs_nonneg t
  have hden : (1 / 8 : ℝ) * (1 + |t|) ^ 2 ≤ 1 / 4 + t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
  calc _ ≤ 1 / ((1 / 8 : ℝ) * (1 + |t|) ^ 2) := div_le_div₀ zero_le_one le_rfl (by positivity) hden
    _ = 8 * (1 + |t|) ^ (-(2 : ℝ)) := by rw [Real.rpow_neg (by linarith), Real.rpow_two]; field_simp
    _ ≤ 8 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)

/-- Dominating bound `log (|t| + 3) / (1 / 4 + t ^ 2) ≤ 32 * (1 + |t|) ^ (-(3 / 2 : ℝ))`. -/
theorem log_abs_add_three_div_quarter_add_sq_le (t : ℝ) :
    Real.log (|t| + 3) / (1 / 4 + t ^ 2) ≤ 32 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have ht := abs_nonneg t; have h1t : 0 < 1 + |t| := by linarith
  have hden : (1 / 8 : ℝ) * (1 + |t|) ^ 2 ≤ 1 / 4 + t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
  have hlog : Real.log (|t| + 3) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < |t| + 3))
    rw [Real.log_sqrt (by linarith)] at h1
    have hsq : Real.sqrt (|t| + 3) ≤ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (|t| + 3) ≤ Real.sqrt (4 * (1 + |t|)) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt (1 + |t|) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hrpow : (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_sub h1t]; norm_num
  calc _ ≤ (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / ((1 / 8 : ℝ) * (1 + |t|) ^ 2) :=
        div_le_div₀ (by positivity) hlog (by positivity) hden
    _ = 32 * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) := by field_simp [h1t.ne']; ring
    _ = _ := by rw [hrpow]

end NumberTheory
