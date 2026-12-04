module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.PDE.KleinGordonKernel
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Fourier Transform, Spectral ODE, and Energy Bounds for the Damped Klein–Gordon Kernel

This module develops the spatial Fourier and Plancherel analysis of the one-dimensional retarded
damped Klein–Gordon Green kernel `MeasureTheory.dampedKleinGordonKernel` associated with the linear
operator `∂_t^2 + a ∂_t - ∂_x^2 + m^2` on `ℝ × ℝ`.

Across oscillatory (`ξ^2 + m^2 - a^2 / 4 > 0`), critical (`= 0`), and hyperbolic (`< 0`) wave
numbers, we establish the unified analytic `PaperLib.Complex.sinc` representation, prove
smoothness and the exact second-order damped harmonic oscillator equation in time, identify the
spatial Fourier, Mathlib `𝓕`, and unitary `MeasureTheory.bochnerFourier` transforms of
`dampedKleinGordonKernel` via the Volterra–Duhamel convolution structure, derive the Plancherel
`L^2(ℝ)` identity, and prove sharp compact-horizon spectral `L^2(ℝ)` and space-time
`L^2((0, T) × ℝ)` energy estimates together with explicit sharpness counterexamples in the
negatively damped regime `a < 0`.

## Main declarations

* `MeasureTheory.dampedKleinGordonFourier`: closed-form spatial Fourier transform `Ĝ_{a,m}(t, ξ)`
  across all parameter and frequency regimes.
* `MeasureTheory.ofReal_dampedKleinGordonFourier_eq_sinc`,
  `MeasureTheory.ofReal_dampedKleinGordonFourier_eq_sinc_cpow`,
  `MeasureTheory.dampedKleinGordonFourier_eq_sinc_of_nonneg`: unified `PaperLib.Complex.sinc` and
  `Real.sinc` representations independent of square-root branch choice.
* `MeasureTheory.contDiff_dampedKleinGordonFourier`,
  `MeasureTheory.dampedKleinGordonFourier_zero_time`,
  `MeasureTheory.deriv_dampedKleinGordonFourier_zero_time`,
  `MeasureTheory.dampedKleinGordonFourier_ode`,
  `MeasureTheory.dampedKleinGordonFourier_eq_add_volterra`: temporal `C^∞` regularity, Cauchy data
  `Ĝ(0, ξ) = 0`, `∂_t Ĝ(0, ξ) = 1`, spectral second-order ODE, and spectral Volterra identity.
* `MeasureTheory.integral_cos_mul_dampedKleinGordonKernel`,
  `MeasureTheory.integral_exp_neg_I_mul_dampedKleinGordonKernel`,
  `MeasureTheory.fourier_dampedKleinGordonKernel`,
  `MeasureTheory.bochnerFourier_dampedKleinGordonKernel`: exact spatial Fourier integral identities
  for `t ≥ 0`.
* `MeasureTheory.integral_dampedKleinGordonFourier_sq_eq`: Plancherel identity
  `∫ ξ, Ĝ_{a,m}(t, ξ)^2 = 2π ∫ x, G_{a,m}(t, x)^2` for `t ≥ 0`.
* `MeasureTheory.dampedKleinGordonGrowthRate`, `MeasureTheory.dampedKleinGordonEnergyConst`,
  `MeasureTheory.integral_dampedKleinGordonFourier_sq_le_growthRate`,
  `MeasureTheory.exists_integral_dampedKleinGordonFourier_sq_le_exp`,
  `MeasureTheory.exists_integral_dampedKleinGordonFourier_sq_le_of_nonneg`,
  `MeasureTheory.integral_dampedKleinGordonKernel_sq_spaceTime_le`: quantitative spectral and
  space-time `L^2` energy estimates with polynomial growth `c (1 + T^2)` when `a ≥ 0` and sharp
  exponential rate `max (-a + √(a^2 - 4 m^2)) 0 ≤ 2 max (-a) 0` for general `a ∈ ℝ`.
* `MeasureTheory.integral_dampedKleinGordonFourier_sq_neg_two_one`,
  `MeasureTheory.four_div_nine_pi_mul_exp_le_integral_dampedKleinGordonFourier_sq`,
  `MeasureTheory.not_exists_poly_bound_dampedKleinGordonFourier_neg_two_one`,
  `MeasureTheory.not_exists_single_exp_bound_dampedKleinGordonFourier_neg_two_zero`: exact `a < 0`
  Plancherel evaluation and refutations of polynomial and sub-sharp exponential bounds.
-/

public section

open scoped ENNReal ContDiff FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### Spatial Fourier multiplier and unified `PaperLib.Complex.sinc` representation -/

/-- Closed-form spatial Fourier transform `Ĝ_{a,m}(t, ξ)` of the one-dimensional damped
Klein–Gordon Green kernel across oscillatory (`ξ^2 + m^2 - a^2 / 4 > 0`), critical (`= 0`), and
hyperbolic (`< 0`) frequency regimes. -/
noncomputable def dampedKleinGordonFourier (a m t ξ : ℝ) : ℝ :=
  if 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 then
    Real.exp (-a * t / 2) * Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) /
      √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)
  else if ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0 then Real.exp (-a * t / 2) * t
  else
    Real.exp (-a * t / 2) * Real.sinh (t * √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)) /
      √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)

theorem dampedKleinGordonFourier_def :
    dampedKleinGordonFourier = fun a m t ξ : ℝ ↦
      if 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 then
        Real.exp (-a * t / 2) * Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) /
          √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)
      else if ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0 then Real.exp (-a * t / 2) * t
      else
        Real.exp (-a * t / 2) * Real.sinh (t * √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)) /
          √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2) := by rfl

theorem dampedKleinGordonFourier_apply (a m t ξ : ℝ) :
    dampedKleinGordonFourier a m t ξ =
      if 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 then
        Real.exp (-a * t / 2) * Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) /
          √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)
      else if ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0 then Real.exp (-a * t / 2) * t
      else
        Real.exp (-a * t / 2) * Real.sinh (t * √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)) /
          √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2) := by rfl

/-- Three-regime piecewise characterization of `dampedKleinGordonFourier`. -/
theorem dampedKleinGordonFourier_eq_cases (a m t ξ : ℝ) :
    dampedKleinGordonFourier a m t ξ =
      if 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 then
        Real.exp (-a * t / 2) * Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) /
          √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)
      else if ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0 then Real.exp (-a * t / 2) * t
      else
        Real.exp (-a * t / 2) * Real.sinh (t * √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)) /
          √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2) := by rfl

/-- Oscillatory regime formula for `dampedKleinGordonFourier` when `0 < ξ^2 + m^2 - a^2 / 4`. -/
theorem dampedKleinGordonFourier_of_pos {a m : ℝ} (t : ℝ) {ξ : ℝ}
    (h : 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4) :
    dampedKleinGordonFourier a m t ξ =
      Real.exp (-a * t / 2) * Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) /
        √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Critical regime formula for `dampedKleinGordonFourier` when `ξ^2 + m^2 - a^2 / 4 = 0`. -/
theorem dampedKleinGordonFourier_of_eq_zero {a m : ℝ} (t : ℝ) {ξ : ℝ}
    (h : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0) :
    dampedKleinGordonFourier a m t ξ = Real.exp (-a * t / 2) * t := by
  simp [dampedKleinGordonFourier, h]

/-- Hyperbolic regime formula for `dampedKleinGordonFourier` when `ξ^2 + m^2 - a^2 / 4 < 0`. -/
theorem dampedKleinGordonFourier_of_neg {a m : ℝ} (t : ℝ) {ξ : ℝ}
    (h : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 < 0) :
    dampedKleinGordonFourier a m t ξ =
      Real.exp (-a * t / 2) * Real.sinh (t * √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)) /
        √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2) := by
  simp [dampedKleinGordonFourier, not_lt.mpr h.le, h.ne]

@[simp, grind =]
theorem dampedKleinGordonFourier_neg_freq (a m t ξ : ℝ) :
    dampedKleinGordonFourier a m t (-ξ) = dampedKleinGordonFourier a m t ξ := by
  simp only [dampedKleinGordonFourier, neg_sq]

@[simp, grind =]
theorem dampedKleinGordonFourier_neg_time (a m t ξ : ℝ) :
    dampedKleinGordonFourier a m (-t) ξ = -dampedKleinGordonFourier (-a) m t ξ := by
  simp only [dampedKleinGordonFourier, neg_sq, neg_mul, mul_neg, neg_neg, Real.sin_neg,
    Real.sinh_neg, neg_div]
  split_ifs <;> rfl

/-- At critical damping `m^2 = a^2 / 4`, `dampedKleinGordonFourier a m t ξ` equals
`exp(-a * t / 2) * t * Real.sinc (t * ξ)`. -/
theorem dampedKleinGordonFourier_eq_critical_of_sq_eq {a m : ℝ} (h : m ^ 2 = a ^ 2 / 4)
    (t ξ : ℝ) :
    dampedKleinGordonFourier a m t ξ = Real.exp (-a * t / 2) * t * Real.sinc (t * ξ) := by
  have hd : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = ξ ^ 2 := by linarith
  by_cases hξ : ξ = 0
  · subst hξ; simp [dampedKleinGordonFourier, h]
  · have hpos : 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 := by rw [hd]; exact sq_pos_of_ne_zero hξ
    rw [dampedKleinGordonFourier_of_pos t hpos, hd, Real.sqrt_sq_eq_abs]
    by_cases ht : t = 0
    · subst ht; simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hξ)]
      rcases lt_or_gt_of_ne hξ with hlt | hgt
      · rw [abs_of_neg hlt, mul_neg, Real.sin_neg]; field_simp [hξ, ht]
      · rw [abs_of_pos hgt]; field_simp [hξ, ht]

private lemma sinc_eq_of_sq_eq {z₁ z₂ : ℂ} (h : z₁ ^ 2 = z₂ ^ 2) :
    PaperLib.Complex.sinc z₁ = PaperLib.Complex.sinc z₂ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · rfl
  · exact PaperLib.Complex.sinc_neg z₂

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

/-- Unified analytic `PaperLib.Complex.sinc` representation of `dampedKleinGordonFourier`: for
every complex square root `w` of `ξ^2 + m^2 - a^2 / 4`, `(dampedKleinGordonFourier a m t ξ : ℂ)`
equals `exp(-a * t / 2) * t * PaperLib.Complex.sinc (t * w)`. -/
theorem ofReal_dampedKleinGordonFourier_eq_sinc (a m t ξ : ℝ) (w : ℂ)
    (hw : w ^ 2 = ((ξ ^ 2 + m ^ 2 - a ^ 2 / 4 : ℝ) : ℂ)) :
    (dampedKleinGordonFourier a m t ξ : ℂ) =
      ((Real.exp (-a * t / 2) * t : ℝ) : ℂ) * PaperLib.Complex.sinc ((t : ℂ) * w) := by
  let d : ℝ := ξ ^ 2 + m ^ 2 - a ^ 2 / 4
  rcases lt_trichotomy 0 d with hdpos | hd0 | hdneg
  · have hroot_sq : (((√d : ℝ) : ℂ)) ^ 2 = ((d : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hdpos.le
    have hsinc : PaperLib.Complex.sinc ((t : ℂ) * w) =
        PaperLib.Complex.sinc (((t * √d : ℝ) : ℂ)) :=
      sinc_eq_of_sq_eq (by push_cast; rw [mul_pow, hw, ← hroot_sq]; ring)
    rw [dampedKleinGordonFourier_of_pos t hdpos, hsinc, PaperLib.Complex.sinc_ofReal]
    by_cases ht : t = 0
    · subst ht; simp
    · have hsqrt_ne : √d ≠ 0 := Real.sqrt_ne_zero'.mpr hdpos
      rw [Real.sinc_of_ne_zero (mul_ne_zero ht hsqrt_ne)]
      change ((Real.exp (-a * t / 2) * Real.sin (t * √d) / √d : ℝ) : ℂ) = _
      push_cast; field_simp [ht, show (√d : ℂ) ≠ 0 by exact_mod_cast hsqrt_ne]
  · have hd_eq : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0 := hd0.symm
    have hw0 : w = 0 := sq_eq_zero_iff.mp (by simpa [hd_eq] using hw)
    rw [dampedKleinGordonFourier_of_eq_zero t hd_eq, hw0, mul_zero,
      PaperLib.Complex.sinc_zero, mul_one]
  · have hnd_pos : 0 < a ^ 2 / 4 - m ^ 2 - ξ ^ 2 := by dsimp [d] at hdneg; linarith
    let κ : ℝ := √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hnd_pos
    have hroot_sq : ((κ : ℂ) * Complex.I) ^ 2 = ((d : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, mul_neg_one]
      have hcast : ((κ : ℂ) ^ 2) = ((a ^ 2 / 4 - m ^ 2 - ξ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt hnd_pos.le
      rw [hcast]; dsimp [d]; push_cast; ring
    have hsinc : PaperLib.Complex.sinc ((t : ℂ) * w) =
        PaperLib.Complex.sinc (((t * κ : ℝ) : ℂ) * Complex.I) :=
      sinc_eq_of_sq_eq (by rw [mul_pow, hw, ← hroot_sq]; push_cast; ring)
    rw [dampedKleinGordonFourier_of_neg t hdneg, hsinc]
    by_cases ht : t = 0
    · subst ht; simp
    · have htκ_ne : (((t * κ : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero ht hκ_pos.ne')) Complex.I_ne_zero
      rw [PaperLib.Complex.sinc_of_ne_zero htκ_ne, Complex.sin_mul_I, ← Complex.ofReal_sinh]
      change ((Real.exp (-a * t / 2) * Real.sinh (t * κ) / κ : ℝ) : ℂ) = _
      push_cast; field_simp [ht, show (κ : ℂ) ≠ 0 by exact_mod_cast hκ_pos.ne', Complex.I_ne_zero]

/-- Principal-branch specialization of `ofReal_dampedKleinGordonFourier_eq_sinc` using
`((ξ^2 + m^2 - a^2 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ)`. -/
theorem ofReal_dampedKleinGordonFourier_eq_sinc_cpow (a m t ξ : ℝ) :
    (dampedKleinGordonFourier a m t ξ : ℂ) =
      ((Real.exp (-a * t / 2) * t : ℝ) : ℂ) *
        PaperLib.Complex.sinc ((t : ℂ) * ((ξ ^ 2 + m ^ 2 - a ^ 2 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) :=
  ofReal_dampedKleinGordonFourier_eq_sinc a m t ξ _ (cpow_half_sq _)

/-- Real `sinc` representation in the non-hyperbolic regime `0 ≤ ξ^2 + m^2 - a^2 / 4`. -/
theorem dampedKleinGordonFourier_eq_sinc_of_nonneg {a m : ℝ} (t : ℝ) {ξ : ℝ}
    (h : 0 ≤ ξ ^ 2 + m ^ 2 - a ^ 2 / 4) :
    dampedKleinGordonFourier a m t ξ =
      Real.exp (-a * t / 2) * t * Real.sinc (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) := by
  have hC := ofReal_dampedKleinGordonFourier_eq_sinc a m t ξ
    ((√(ξ ^ 2 + m ^ 2 - a ^ 2 / 4) : ℝ) : ℂ) (by exact_mod_cast Real.sq_sqrt h)
  simpa [← Complex.ofReal_mul, PaperLib.Complex.sinc_ofReal] using congrArg Complex.re hC

/-! ### Temporal smoothness, initial conditions, spectral ODE, and Volterra identity -/

private noncomputable def dampedKleinGordonFourierDeriv (a m t ξ : ℝ) : ℝ :=
  if 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 then
    Real.exp (-a * t / 2) * (Real.cos (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) -
      (a / 2) * Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) / √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4))
  else if ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0 then Real.exp (-a * t / 2) * (1 - a * t / 2)
  else
    Real.exp (-a * t / 2) * (Real.cosh (t * √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)) -
      (a / 2) * Real.sinh (t * √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)) / √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2))

private lemma hasDerivAt_exp_neg_half (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s / 2)) (Real.exp (-a * t / 2) * (-a / 2)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -a * s / 2) (-a / 2) t := by
    convert (hasDerivAt_id' t).const_mul (-a / 2) using 1 <;> [ext s; skip] <;> ring
  exact hlin.exp

private lemma hasDerivAt_dampedKleinGordonFourier (a m t ξ : ℝ) :
    HasDerivAt (fun s ↦ dampedKleinGordonFourier a m s ξ)
      (dampedKleinGordonFourierDeriv a m t ξ) t := by
  let d : ℝ := ξ ^ 2 + m ^ 2 - a ^ 2 / 4
  have hexp := hasDerivAt_exp_neg_half a t
  rcases lt_trichotomy 0 d with hdpos | hd0 | hdneg
  · have hω : √d ≠ 0 := Real.sqrt_ne_zero'.mpr hdpos
    have hd_val : dampedKleinGordonFourierDeriv a m t ξ =
        Real.exp (-a * t / 2) * (Real.cos (t * √d) - (a / 2) * Real.sin (t * √d) / √d) :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hdpos hnot
    rw [show (fun s ↦ dampedKleinGordonFourier a m s ξ) =
        fun s ↦ Real.exp (-a * s / 2) * Real.sin (s * √d) / √d from
      funext fun s ↦ dampedKleinGordonFourier_of_pos s hdpos, hd_val]
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * √d)) (Real.cos (t * √d) * √d) t := by
      simpa using ((hasDerivAt_id t).mul_const √d).sin
    refine ((hexp.mul hsin).div_const √d).congr_deriv ?_; field_simp [hω]; ring
  · have hd_eq : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0 := hd0.symm
    have hd_val : dampedKleinGordonFourierDeriv a m t ξ =
        Real.exp (-a * t / 2) * (1 - a * t / 2) := by
      simp [dampedKleinGordonFourierDeriv, hd_eq]
    rw [show (fun s ↦ dampedKleinGordonFourier a m s ξ) = fun s ↦ Real.exp (-a * s / 2) * s from
      funext fun s ↦ dampedKleinGordonFourier_of_eq_zero s hd_eq, hd_val]
    refine (hexp.mul (hasDerivAt_id t)).congr_deriv ?_; dsimp; ring
  · have hnd_pos : 0 < a ^ 2 / 4 - m ^ 2 - ξ ^ 2 := by dsimp [d] at hdneg; linarith
    have hd1 : ¬ 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 := not_lt.mpr hdneg.le
    have hd2 : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 ≠ 0 := hdneg.ne
    let κ : ℝ := √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)
    have hκ : κ ≠ 0 := (Real.sqrt_pos.mpr hnd_pos).ne'
    have hd_val : dampedKleinGordonFourierDeriv a m t ξ =
        Real.exp (-a * t / 2) * (Real.cosh (t * κ) - (a / 2) * Real.sinh (t * κ) / κ) := by
      simp only [dampedKleinGordonFourierDeriv, hd1, hd2, ↓reduceIte, κ]
    rw [show (fun s ↦ dampedKleinGordonFourier a m s ξ) =
        fun s ↦ Real.exp (-a * s / 2) * Real.sinh (s * κ) / κ from
      funext fun s ↦ dampedKleinGordonFourier_of_neg s hdneg, hd_val]
    have hsinh : HasDerivAt (fun s : ℝ ↦ Real.sinh (s * κ)) (Real.cosh (t * κ) * κ) t := by
      simpa using ((hasDerivAt_id t).mul_const κ).sinh
    refine ((hexp.mul hsinh).div_const κ).congr_deriv ?_; field_simp [hκ]; ring

private lemma hasDerivAt_dampedKleinGordonFourierDeriv (a m t ξ : ℝ) :
    HasDerivAt (fun s ↦ dampedKleinGordonFourierDeriv a m s ξ)
      (-a * dampedKleinGordonFourierDeriv a m t ξ -
        (ξ ^ 2 + m ^ 2) * dampedKleinGordonFourier a m t ξ) t := by
  let d : ℝ := ξ ^ 2 + m ^ 2 - a ^ 2 / 4
  have hexp := hasDerivAt_exp_neg_half a t
  rcases lt_trichotomy 0 d with hdpos | hd0 | hdneg
  · let w₀ : ℝ := √d
    have hw₀ : w₀ ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
    have hw₀_sq : w₀ ^ 2 = ξ ^ 2 + m ^ 2 - a ^ 2 / 4 := Real.sq_sqrt hdpos.le
    have hfun : (fun s ↦ dampedKleinGordonFourierDeriv a m s ξ) =
        fun s ↦ Real.exp (-a * s / 2) * (Real.cos (s * w₀) - (a / 2) * Real.sin (s * w₀) / w₀) :=
      funext fun s ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hdpos hnot
    rw [hfun, congrFun hfun t, dampedKleinGordonFourier_of_pos t hdpos]
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * w₀)) (-Real.sin (t * w₀) * w₀) t := by
      simpa using ((hasDerivAt_id t).mul_const w₀).cos
    have hsin : HasDerivAt (fun s : ℝ ↦ (a / 2) * Real.sin (s * w₀) / w₀)
        ((a / 2) * (Real.cos (t * w₀) * w₀) / w₀) t := by
      simpa [mul_div_assoc] using
        (((hasDerivAt_id t).mul_const w₀).sin.const_mul (a / 2)).div_const w₀
    refine (hexp.mul (hcos.sub hsin)).congr_deriv ?_
    change _ = -a * (Real.exp (-a * t / 2) * (Real.cos (t * w₀) - a / 2 * Real.sin (t * w₀) / w₀)) -
      (ξ ^ 2 + m ^ 2) * (Real.exp (-a * t / 2) * Real.sin (t * w₀) / w₀)
    rw [show ξ ^ 2 + m ^ 2 = w₀ ^ 2 + a ^ 2 / 4 by linarith]; dsimp; field_simp [hw₀]; ring
  · have hd_eq : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0 := hd0.symm
    have hfun : (fun s ↦ dampedKleinGordonFourierDeriv a m s ξ) =
        fun s ↦ Real.exp (-a * s / 2) * (1 - a * s / 2) := by
      ext s; simp [dampedKleinGordonFourierDeriv, hd_eq]
    rw [hfun, congrFun hfun t, dampedKleinGordonFourier_of_eq_zero t hd_eq]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - a * s / 2) (-a / 2) t := by
      convert ((hasDerivAt_id' t).const_mul (-a / 2)).const_add 1 using 1 <;> [ext s; skip] <;> ring
    refine (hexp.mul hlin).congr_deriv ?_
    rw [show ξ ^ 2 + m ^ 2 = a ^ 2 / 4 by linarith]; ring
  · have hnd_pos : 0 < a ^ 2 / 4 - m ^ 2 - ξ ^ 2 := by dsimp [d] at hdneg; linarith
    have hd1 : ¬ 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 := not_lt.mpr hdneg.le
    have hd2 : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 ≠ 0 := hdneg.ne
    let κ : ℝ := √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)
    have hκ : κ ≠ 0 := (Real.sqrt_pos.mpr hnd_pos).ne'
    have hκ_sq : κ ^ 2 = a ^ 2 / 4 - m ^ 2 - ξ ^ 2 := Real.sq_sqrt hnd_pos.le
    have hfun : (fun s ↦ dampedKleinGordonFourierDeriv a m s ξ) =
        fun s ↦ Real.exp (-a * s / 2) * (Real.cosh (s * κ) - (a / 2) * Real.sinh (s * κ) / κ) := by
      ext s; simp only [dampedKleinGordonFourierDeriv, hd1, hd2, ↓reduceIte, κ]
    rw [hfun, congrFun hfun t, dampedKleinGordonFourier_of_neg t hdneg]
    have hcosh : HasDerivAt (fun s : ℝ ↦ Real.cosh (s * κ)) (Real.sinh (t * κ) * κ) t := by
      simpa using ((hasDerivAt_id t).mul_const κ).cosh
    have hsinh : HasDerivAt (fun s : ℝ ↦ (a / 2) * Real.sinh (s * κ) / κ)
        ((a / 2) * (Real.cosh (t * κ) * κ) / κ) t := by
      simpa [mul_div_assoc] using
        (((hasDerivAt_id t).mul_const κ).sinh.const_mul (a / 2)).div_const κ
    refine (hexp.mul (hcosh.sub hsinh)).congr_deriv ?_
    change _ = -a * (Real.exp (-a * t / 2) * (Real.cosh (t * κ) - a / 2 * Real.sinh (t * κ) / κ)) -
      (ξ ^ 2 + m ^ 2) * (Real.exp (-a * t / 2) * Real.sinh (t * κ) / κ)
    rw [show ξ ^ 2 + m ^ 2 = a ^ 2 / 4 - κ ^ 2 by linarith]; dsimp; field_simp [hκ]; ring

/-- Temporal `C^∞` smoothness of `t ↦ dampedKleinGordonFourier a m t ξ` on `ℝ`. -/
theorem contDiff_dampedKleinGordonFourier (a m ξ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ dampedKleinGordonFourier a m t ξ) := by
  by_cases h1 : 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4
  · rw [show (fun t ↦ dampedKleinGordonFourier a m t ξ) =
        fun t ↦ Real.exp (-a * t / 2) * Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4)) /
          √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4) from funext fun t ↦ dampedKleinGordonFourier_of_pos t h1]
    fun_prop
  · by_cases h2 : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 = 0
    · rw [show (fun t ↦ dampedKleinGordonFourier a m t ξ) = fun t ↦ Real.exp (-a * t / 2) * t from
        funext fun t ↦ dampedKleinGordonFourier_of_eq_zero t h2]
      fun_prop
    · have hneg : ξ ^ 2 + m ^ 2 - a ^ 2 / 4 < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
      rw [show (fun t ↦ dampedKleinGordonFourier a m t ξ) =
          fun t ↦ Real.exp (-a * t / 2) * Real.sinh (t * √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)) /
            √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2) from
        funext fun t ↦ dampedKleinGordonFourier_of_neg t hneg]
      fun_prop

/-- Continuity of `t ↦ dampedKleinGordonFourier a m t ξ` on `ℝ`. -/
theorem continuous_dampedKleinGordonFourier (a m ξ : ℝ) :
    Continuous (fun t ↦ dampedKleinGordonFourier a m t ξ) :=
  (contDiff_dampedKleinGordonFourier a m ξ).continuous

/-- Differentiability of `t ↦ dampedKleinGordonFourier a m t ξ` on `ℝ`. -/
theorem differentiable_dampedKleinGordonFourier (a m ξ : ℝ) :
    Differentiable ℝ (fun t ↦ dampedKleinGordonFourier a m t ξ) :=
  fun t ↦ (hasDerivAt_dampedKleinGordonFourier a m t ξ).differentiableAt

/-- Initial displacement condition `Ĝ_{a,m}(0, ξ) = 0`. -/
@[simp, grind =]
theorem dampedKleinGordonFourier_zero_time (a m ξ : ℝ) :
    dampedKleinGordonFourier a m 0 ξ = 0 := by simp [dampedKleinGordonFourier]

/-- Initial velocity condition `(∂_t Ĝ_{a,m})(0, ξ) = 1`. -/
@[simp]
theorem deriv_dampedKleinGordonFourier_zero_time (a m ξ : ℝ) :
    deriv (fun t ↦ dampedKleinGordonFourier a m t ξ) 0 = 1 := by
  rw [(hasDerivAt_dampedKleinGordonFourier a m 0 ξ).deriv]; simp [dampedKleinGordonFourierDeriv]

/-- Spectral second-order ordinary differential equation
`∂_t^2 Ĝ_{a,m}(t, ξ) + a ∂_t Ĝ_{a,m}(t, ξ) + (ξ^2 + m^2) Ĝ_{a,m}(t, ξ) = 0`. -/
theorem dampedKleinGordonFourier_ode (a m t ξ : ℝ) :
    deriv (deriv (fun s ↦ dampedKleinGordonFourier a m s ξ)) t +
      a * deriv (fun s ↦ dampedKleinGordonFourier a m s ξ) t +
      (ξ ^ 2 + m ^ 2) * dampedKleinGordonFourier a m t ξ = 0 := by
  rw [show deriv (fun s ↦ dampedKleinGordonFourier a m s ξ) =
      fun s ↦ dampedKleinGordonFourierDeriv a m s ξ from
    funext fun s ↦ (hasDerivAt_dampedKleinGordonFourier a m s ξ).deriv,
    (hasDerivAt_dampedKleinGordonFourierDeriv a m t ξ).deriv]
  ring

/-- Spectral Volterra–Duhamel identity relating `dampedKleinGordonFourier a m` to the critical
damped wave Fourier multiplier `dampedKleinGordonFourier a (a / 2)` for `t ≥ 0`. -/
theorem dampedKleinGordonFourier_eq_add_volterra (a m : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    dampedKleinGordonFourier a m t ξ =
      dampedKleinGordonFourier a (a / 2) t ξ +
        (a ^ 2 / 4 - m ^ 2) * ∫ s in Set.Ioo (0 : ℝ) t,
          dampedKleinGordonFourier a (a / 2) (t - s) ξ * dampedKleinGordonFourier a m s ξ := by
  let F : ℝ → ℝ := fun s ↦ dampedKleinGordonFourier a m s ξ
  let F' : ℝ → ℝ := fun s ↦ dampedKleinGordonFourierDeriv a m s ξ
  let F₀ : ℝ → ℝ := fun s ↦ dampedKleinGordonFourier a (a / 2) s ξ
  let F₀' : ℝ → ℝ := fun s ↦ dampedKleinGordonFourierDeriv a (a / 2) s ξ
  let W : ℝ → ℝ := fun s ↦ F₀ (t - s) * F' s + (F₀' (t - s) + a * F₀ (t - s)) * F s
  have hW_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt W ((a ^ 2 / 4 - m ^ 2) * (F₀ (t - s) * F s)) s := fun s _ ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hdF₀ : HasDerivAt (fun r ↦ F₀ (t - r)) (-F₀' (t - s)) s := by
      convert (hasDerivAt_dampedKleinGordonFourier a (a / 2) (t - s) ξ).comp s hsub using 1
        <;> [rfl; (dsimp [F₀']; ring)]
    have hdF₀' : HasDerivAt (fun r ↦ F₀' (t - r))
        (-(-a * F₀' (t - s) - (ξ ^ 2 + (a / 2) ^ 2) * F₀ (t - s))) s := by
      convert (hasDerivAt_dampedKleinGordonFourierDeriv a (a / 2) (t - s) ξ).comp s hsub using 1
        <;> [rfl; (dsimp [F₀, F₀']; ring)]
    have hdF : HasDerivAt F (F' s) s := hasDerivAt_dampedKleinGordonFourier a m s ξ
    have hdF' : HasDerivAt F' (-a * F' s - (ξ ^ 2 + m ^ 2) * F s) s :=
      hasDerivAt_dampedKleinGordonFourierDeriv a m s ξ
    refine ((hdF₀.mul hdF').add ((hdF₀'.add (hdF₀.const_mul a)).mul hdF)).congr_deriv ?_
    dsimp; ring
  have hcont : Continuous (fun s : ℝ ↦ (a ^ 2 / 4 - m ^ 2) * (F₀ (t - s) * F s)) :=
    continuous_const.mul (((continuous_dampedKleinGordonFourier a (a / 2) ξ).comp
      (continuous_const.sub continuous_id)).mul (continuous_dampedKleinGordonFourier a m ξ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
    (hcont.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo] at hftc
  have hW_t : W t = F t := by
    have hF₀'0 : F₀' 0 = 1 := by
      have h := deriv_dampedKleinGordonFourier_zero_time a (a / 2) ξ
      rwa [(hasDerivAt_dampedKleinGordonFourier a (a / 2) 0 ξ).deriv] at h
    simp [W, F₀, sub_self, hF₀'0]
  have hW_0 : W 0 = F₀ t := by
    have hF'0 : F' 0 = 1 := by
      have h := deriv_dampedKleinGordonFourier_zero_time a m ξ
      rwa [(hasDerivAt_dampedKleinGordonFourier a m 0 ξ).deriv] at h
    simp [W, F, hF'0]
  rw [hW_t, hW_0] at hftc; dsimp [F, F₀] at hftc; linarith

/-! ### Exact spatial Fourier integral identities -/

private lemma integral_exp_neg_I_mul_dampedWaveCriticalKernel (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I) *
        (dampedWaveCriticalKernel a t x : ℂ)) =
      (dampedKleinGordonFourier a (a / 2) t ξ : ℂ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [dampedWaveCriticalKernel_of_nonpos a le_rfl]
  · have hrew : (fun x : ℝ ↦ Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I) *
          (dampedWaveCriticalKernel a t x : ℂ)) =
        (Set.Ioo (-t) t).indicator (fun x : ℝ ↦
          (((1 / 2 : ℝ) * Real.exp (-a * t / 2) : ℝ) : ℂ) *
            Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I)) := by
      ext x
      by_cases hx : |x| < t
      · rw [dampedWaveCriticalKernel_of_abs_lt a hx, Set.indicator_of_mem (abs_lt.mp hx), mul_comm]
      · rw [dampedWaveCriticalKernel_of_le_abs a (not_lt.mp hx),
          Set.indicator_of_notMem (fun hm ↦ hx (abs_lt.mpr hm)), Complex.ofReal_zero, mul_zero]
    rw [hrew, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -t ≤ t),
      intervalIntegral.integral_const_mul,
      dampedKleinGordonFourier_eq_critical_of_sq_eq (by ring) t ξ]
    by_cases hξ : ξ = 0
    · subst hξ; simp [intervalIntegral.integral_const]; ring
    · have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have hc_ne : (-(ξ : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hξC) Complex.I_ne_zero
      let P : ℝ → ℂ := fun x ↦ Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I) / (-(ξ : ℂ) * Complex.I)
      have hderiv : ∀ x ∈ Set.uIcc (-t) t,
          HasDerivAt P (Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I)) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ -(ξ : ℂ) * (y : ℂ) * Complex.I)
            (-(ξ : ℂ) * Complex.I) x := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(ξ : ℂ) * Complex.I)
        refine (hlin.cexp.div_const (-(ξ : ℂ) * Complex.I)).congr_deriv ?_
        field_simp [hξC, Complex.I_ne_zero]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) (-t) t),
        Real.sinc_of_ne_zero (mul_ne_zero ht_pos.ne' hξ)]
      dsimp only [P]
      have hsin_eq : Complex.exp (-(ξ : ℂ) * (t : ℂ) * Complex.I) -
            Complex.exp (-(ξ : ℂ) * ((-t : ℝ) : ℂ) * Complex.I) =
          -2 * Complex.I * (Real.sin (t * ξ) : ℂ) := by
        rw [Complex.ofReal_sin, Complex.sin,
          show -(ξ : ℂ) * (t : ℂ) * Complex.I = -(((t * ξ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          show -(ξ : ℂ) * ((-t : ℝ) : ℂ) * Complex.I = ((t * ξ : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [← sub_div, hsin_eq]; push_cast; field_simp [hc_ne, Complex.I_ne_zero, hξC, htC]

private lemma ofReal_integral_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (φ : α → ℝ) :
    ((∫ u, φ u ∂μ : ℝ) : ℂ) = ∫ u, (φ u : ℂ) ∂μ :=
  (Complex.ofRealLI.integral_comp_comm φ).symm

private lemma integrable_exp_mul_dampedKleinGordonKernel (a m t ξ : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I) *
      (dampedKleinGordonKernel a m t x : ℂ)) volume := by
  refine (integrable_dampedKleinGordonKernel_space a m t).norm.mono' ?_
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I)).measurable).mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_dampedKleinGordonKernel a m).comp
        (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  · rw [norm_mul, show -(ξ : ℂ) * (x : ℂ) * Complex.I = ((-ξ * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma abs_dampedKleinGordonFourier_crit_le (a : ℝ) {t τ : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (ξ : ℝ) :
    |dampedKleinGordonFourier a (a / 2) τ ξ| ≤ Real.exp (|a| * t / 2) * t := by
  rw [dampedKleinGordonFourier_eq_critical_of_sq_eq (by ring) τ ξ, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg hτ0]
  have hexp_le : Real.exp (-a * τ / 2) ≤ Real.exp (|a| * t / 2) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (neg_le_abs a) hτ0,
      mul_le_mul_of_nonneg_left hτt (abs_nonneg a)])
  calc Real.exp (-a * τ / 2) * τ * |Real.sinc (τ * ξ)|
      ≤ Real.exp (-a * τ / 2) * τ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (mul_nonneg (Real.exp_pos _).le hτ0)
    _ ≤ Real.exp (|a| * t / 2) * t := by
        rw [mul_one]; exact mul_le_mul hexp_le hτt hτ0 (by positivity)

private lemma integrable_exp_mul_volterra_triple (a m t ξ : ℝ) :
    Integrable (fun q : ℝ × (ℝ × ℝ) ↦
        (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)).indicator (fun w : ℝ × ℝ ↦
          Complex.exp (-(ξ : ℂ) * (q.1 : ℂ) * Complex.I) *
            ((dampedWaveCriticalKernel a (t - w.1) (q.1 - w.2) *
              dampedKleinGordonKernel a m w.1 w.2 : ℝ) : ℂ)) q.2)
      (volume : Measure (ℝ × (ℝ × ℝ))) := by
  let T₀ : ℝ := max t 0
  let M₁ : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T₀ / 2)
  let M₂ : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T₀ / 2 + |m ^ 2 - a ^ 2 / 4| * T₀ ^ 2 / 4)
  let B : Set (ℝ × (ℝ × ℝ)) := Set.Ioo (-T₀) T₀ ×ˢ (Set.Ioo (0 : ℝ) T₀ ×ˢ Set.Ioo (-T₀) T₀)
  have hB_fin : (volume : Measure (ℝ × (ℝ × ℝ))) B ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne
      (ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne)
  have hind : Integrable (B.indicator fun _ : ℝ × (ℝ × ℝ) ↦ M₁ * M₂) volume :=
    (integrable_indicator_iff (measurableSet_Ioo.prod (measurableSet_Ioo.prod
      measurableSet_Ioo))).mpr (integrableOn_const hB_fin)
  have hmeas_inner : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
      Complex.exp (-(ξ : ℂ) * (q.1 : ℂ) * Complex.I) *
        ((dampedWaveCriticalKernel a (t - q.2.1) (q.1 - q.2.2) *
          dampedKleinGordonKernel a m q.2.1 q.2.2 : ℝ) : ℂ)) := by
    have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        Complex.exp (-(ξ : ℂ) * (q.1 : ℂ) * Complex.I)) := (by fun_prop : Continuous _).measurable
    have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        dampedWaveCriticalKernel a (t - q.2.1) (q.1 - q.2.2)) :=
      (measurable_dampedWaveCriticalKernel a).comp
        ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.sub (measurable_snd.comp measurable_snd)))
    exact hm1.mul (Complex.continuous_ofReal.measurable.comp
      (hm2.mul ((measurable_dampedKleinGordonKernel a m).comp measurable_snd)))
  have hmeas : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
      (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)).indicator (fun w : ℝ × ℝ ↦
        Complex.exp (-(ξ : ℂ) * (q.1 : ℂ) * Complex.I) *
          ((dampedWaveCriticalKernel a (t - w.1) (q.1 - w.2) *
            dampedKleinGordonKernel a m w.1 w.2 : ℝ) : ℂ)) q.2) := by
    rw [show (fun q : ℝ × (ℝ × ℝ) ↦
        (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)).indicator (fun w : ℝ × ℝ ↦
          Complex.exp (-(ξ : ℂ) * (q.1 : ℂ) * Complex.I) *
            ((dampedWaveCriticalKernel a (t - w.1) (q.1 - w.2) *
              dampedKleinGordonKernel a m w.1 w.2 : ℝ) : ℂ)) q.2) =
        ((Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) ⁻¹' (Set.Ioo (0 : ℝ) t ×ˢ Set.univ)).indicator
          (fun q : ℝ × (ℝ × ℝ) ↦ Complex.exp (-(ξ : ℂ) * (q.1 : ℂ) * Complex.I) *
            ((dampedWaveCriticalKernel a (t - q.2.1) (q.1 - q.2.2) *
              dampedKleinGordonKernel a m q.2.1 q.2.2 : ℝ) : ℂ)) from
      funext fun q ↦ by by_cases hq : q.2 ∈ Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ) <;> simp [hq]]
    exact hmeas_inner.indicator
      ((measurableSet_Ioo.prod MeasurableSet.univ).preimage measurable_snd)
  refine hind.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
  by_cases hq : 0 < q.2.1 ∧ q.2.1 < t ∧ |q.1 - q.2.2| < t - q.2.1 ∧ |q.2.2| < q.2.1
  · rcases hq with ⟨hs0, hst, hxy, hy⟩
    have htT₀ : t ≤ T₀ := le_max_left t 0
    have hx_lt : |q.1| < T₀ := by
      linarith [show |q.1| ≤ |q.1 - q.2.2| + |q.2.2| by
        simpa [sub_add_cancel] using abs_add_le (q.1 - q.2.2) q.2.2]
    rw [Set.indicator_of_mem (⟨⟨hs0, hst⟩, trivial⟩ : q.2 ∈ Set.Ioo 0 t ×ˢ Set.univ),
      Set.indicator_of_mem (⟨abs_lt.mp hx_lt, ⟨hs0, hst.trans_le htT₀⟩,
        abs_lt.mp (hy.trans (hst.trans_le htT₀))⟩ : q ∈ B), norm_mul,
      show -(ξ : ℂ) * (q.1 : ℂ) * Complex.I = ((-ξ * q.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_dampedWaveCriticalKernel_le a (by linarith) (by linarith) (q.1 - q.2.2))
      (abs_dampedKleinGordonKernel_le a m hs0.le (hst.le.trans htT₀) q.2.2)
      (abs_nonneg _) (by positivity)
  · have hzero : (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)).indicator (fun w : ℝ × ℝ ↦
        Complex.exp (-(ξ : ℂ) * (q.1 : ℂ) * Complex.I) *
          ((dampedWaveCriticalKernel a (t - w.1) (q.1 - w.2) *
            dampedKleinGordonKernel a m w.1 w.2 : ℝ) : ℂ)) q.2 = 0 := by
      by_cases hS : q.2 ∈ Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)
      · rw [Set.indicator_of_mem hS]
        by_cases hxy : |q.1 - q.2.2| < t - q.2.1
        · rw [dampedKleinGordonKernel_of_le_abs a m (not_lt.mp fun hlt ↦
            hq ⟨hS.1.1, hS.1.2, hxy, hlt⟩), mul_zero, Complex.ofReal_zero, mul_zero]
        · rw [dampedWaveCriticalKernel_of_le_abs a (not_lt.mp hxy), zero_mul,
            Complex.ofReal_zero, mul_zero]
      · exact Set.indicator_of_notMem hS _
    rw [hzero, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) q

private lemma spatialFourier_volterra_eq (a m : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I) *
        (dampedKleinGordonKernel a m t x : ℂ)) =
      (dampedKleinGordonFourier a (a / 2) t ξ : ℂ) +
        ((a ^ 2 / 4 - m ^ 2 : ℝ) : ℂ) *
          ∫ s in Set.Ioo (0 : ℝ) t,
            (dampedKleinGordonFourier a (a / 2) (t - s) ξ : ℂ) *
              (∫ y : ℝ, Complex.exp (-(ξ : ℂ) * (y : ℂ) * Complex.I) *
                (dampedKleinGordonKernel a m s y : ℂ)) := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I)
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x ↦ by
    dsimp [e]
    rw [show -(ξ : ℂ) * (x : ℂ) * Complex.I = ((-ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-ξ * x)
  have he_add : ∀ z y : ℝ, e (z + y) = e z * e y := fun z y ↦ by
    dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hint_crit : Integrable (fun x : ℝ ↦ e x * (dampedWaveCriticalKernel a t x : ℂ)) volume := by
    refine (integrable_dampedWaveCriticalKernel_space a t).norm.mono' ?_
      (Filter.Eventually.of_forall fun x ↦ by simp [he_norm])
    exact (((by fun_prop : Continuous e).measurable).mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_dampedWaveCriticalKernel a).comp
        (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  have htriple := integrable_exp_mul_volterra_triple a m t ξ
  rw [Measure.volume_eq_prod] at htriple
  have hvol_eq : ∀ x : ℝ, e x * (dampedKleinGordonKernel a m t x : ℂ) =
      e x * (dampedWaveCriticalKernel a t x : ℂ) + ((a ^ 2 / 4 - m ^ 2 : ℝ) : ℂ) *
        (e x * ((∫ s in Set.Ioo (0 : ℝ) t, ∫ y : ℝ,
          dampedWaveCriticalKernel a (t - s) (x - y) *
            dampedKleinGordonKernel a m s y : ℝ) : ℂ)) := fun x ↦ by
    rw [dampedKleinGordonKernel_eq_add_volterra a m ht x]; push_cast; ring
  have dinner : ∀ x : ℝ,
      e x * ((∫ s in Set.Ioo (0 : ℝ) t, ∫ y : ℝ,
          dampedWaveCriticalKernel a (t - s) (x - y) *
            dampedKleinGordonKernel a m s y : ℝ) : ℂ) =
        ∫ w : ℝ × ℝ, S.indicator (fun p : ℝ × ℝ ↦
          e x * ((dampedWaveCriticalKernel a (t - p.1) (x - p.2) *
            dampedKleinGordonKernel a m p.1 p.2 : ℝ) : ℂ)) w := fun x ↦ by
    have hp := integrableOn_dampedWaveCritical_mul_dampedKleinGordon a m t x
    rw [show ∫ s in Set.Ioo (0 : ℝ) t, ∫ y : ℝ,
          dampedWaveCriticalKernel a (t - s) (x - y) * dampedKleinGordonKernel a m s y =
        ∫ w in S, dampedWaveCriticalKernel a (t - w.1) (x - w.2) *
          dampedKleinGordonKernel a m w.1 w.2 by
      dsimp [S]; rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod]),
        Measure.restrict_univ],
      ← integral_indicator hS_meas, ofReal_integral_eq, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      by_cases hw : w ∈ S <;> simp [hw])
  have hint_vol : Integrable (fun x : ℝ ↦ ((a ^ 2 / 4 - m ^ 2 : ℝ) : ℂ) *
      (e x * ((∫ s in Set.Ioo (0 : ℝ) t, ∫ y : ℝ, dampedWaveCriticalKernel a (t - s) (x - y) *
        dampedKleinGordonKernel a m s y : ℝ) : ℂ))) volume := by
    simp_rw [dinner]; exact htriple.integral_prod_left.const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall hvol_eq), integral_add hint_crit hint_vol,
    integral_const_mul, integral_exp_neg_I_mul_dampedWaveCriticalKernel a ht ξ]
  simp_rw [dinner]; rw [integral_integral_swap htriple]; congr 2
  have hinner_w : ∀ w : ℝ × ℝ,
      (∫ x : ℝ, S.indicator (fun p : ℝ × ℝ ↦ e x *
          ((dampedWaveCriticalKernel a (t - p.1) (x - p.2) *
            dampedKleinGordonKernel a m p.1 p.2 : ℝ) : ℂ)) w) =
        S.indicator (fun p : ℝ × ℝ ↦ (dampedKleinGordonFourier a (a / 2) (t - p.1) ξ : ℂ) *
          (e p.2 * (dampedKleinGordonKernel a m p.1 p.2 : ℂ))) w := fun w ↦ by
    by_cases hw : w ∈ S
    · simp only [Set.indicator_of_mem hw]
      rw [← integral_add_right_eq_self (fun z : ℝ ↦
        e z * ((dampedWaveCriticalKernel a (t - w.1) (z - w.2) *
          dampedKleinGordonKernel a m w.1 w.2 : ℝ) : ℂ)) w.2]
      have hfact : (fun z : ℝ ↦ e (z + w.2) *
          ((dampedWaveCriticalKernel a (t - w.1) ((z + w.2) - w.2) *
            dampedKleinGordonKernel a m w.1 w.2 : ℝ) : ℂ)) =
          fun z : ℝ ↦ (e z * (dampedWaveCriticalKernel a (t - w.1) z : ℂ)) *
            (e w.2 * (dampedKleinGordonKernel a m w.1 w.2 : ℂ)) := by
        ext z; rw [add_sub_cancel_right, he_add, Complex.ofReal_mul]; ring
      rw [hfact, integral_mul_const,
        integral_exp_neg_I_mul_dampedWaveCriticalKernel a (by linarith [hw.1.2] : 0 ≤ t - w.1) ξ]
    · simp [Set.indicator_of_notMem hw]
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦
      (dampedKleinGordonFourier a (a / 2) (t - p.1) ξ : ℂ) *
        (e p.2 * (dampedKleinGordonKernel a m p.1 p.2 : ℂ))) S volume := by
    rw [← integrable_indicator_iff hS_meas]
    have hi := htriple.integral_prod_right
    rwa [funext hinner_w] at hi
  simp_rw [hinner_w]; rw [integral_indicator hS_meas]; dsimp [S] at hprod_int ⊢
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod]),
    Measure.restrict_univ]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    dsimp only; exact integral_const_mul _ _

/-- Exact unnormalized spatial Fourier integral of `dampedKleinGordonKernel a m t` for `t ≥ 0`. -/
theorem integral_exp_neg_I_mul_dampedKleinGordonKernel (a m : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I) *
        (dampedKleinGordonKernel a m t x : ℂ)) =
      (dampedKleinGordonFourier a m t ξ : ℂ) := by
  let J : ℝ → ℂ := fun s ↦ ∫ x : ℝ,
    Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I) * (dampedKleinGordonKernel a m s x : ℂ)
  let D : ℝ → ℂ := fun s ↦ J s - (dampedKleinGordonFourier a m s ξ : ℂ)
  have hJ_meas : Measurable J := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (-(ξ : ℂ) * (p.2 : ℂ) * Complex.I)) :=
      (by fun_prop : Continuous _).measurable
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ (dampedKleinGordonKernel a m p.1 p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_dampedKleinGordonKernel a m)
    exact (hm1.mul hm2).stronglyMeasurable.integral_prod_right'.measurable
  have hD_meas : Measurable D :=
    hJ_meas.sub
      (Complex.continuous_ofReal.comp (continuous_dampedKleinGordonFourier a m ξ)).measurable
  let M_G : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * t / 2 + |m ^ 2 - a ^ 2 / 4| * t ^ 2 / 4)
  have hJ_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖J s‖ ≤ 2 * t * M_G := fun s hs ↦ by
    have hnorm_le : ‖J s‖ ≤ ∫ x : ℝ, |dampedKleinGordonKernel a m s x| := by
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (Filter.Eventually.of_forall fun x ↦ ?_))
      dsimp only
      rw [norm_mul, show -(ξ : ℂ) * (x : ℂ) * Complex.I = ((-ξ * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmaj : Integrable ((Set.Ioo (-t) t).indicator fun _ : ℝ ↦ M_G) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
    refine hnorm_le.trans ((integral_mono (integrable_dampedKleinGordonKernel_space a m s).abs hmaj
      fun x ↦ ?_).trans ?_)
    · by_cases hx : |x| < s
      · rw [Set.indicator_of_mem (abs_lt.mp (hx.trans_le hs.2))]
        exact abs_dampedKleinGordonKernel_le a m hs.1 hs.2 x
      · rw [dampedKleinGordonKernel_of_le_abs a m (not_lt.mp hx), abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
    · rw [integral_indicator measurableSet_Ioo, setIntegral_const,
        Real.volume_real_Ioo_of_le (by linarith : -t ≤ t), smul_eq_mul]; linarith
  let M_F : ℝ := ⨆ s : Set.Icc (0 : ℝ) t, |dampedKleinGordonFourier a m s.1 ξ|
  let B₀ : ℝ := 2 * t * M_G + max M_F 0
  have hD_bound0 : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖D s‖ ≤ B₀ := fun s hs ↦ by
    have hcontF : ContinuousOn (fun r ↦ |dampedKleinGordonFourier a m r ξ|) (Set.Icc 0 t) :=
      (continuous_abs.comp (continuous_dampedKleinGordonFourier a m ξ)).continuousOn
    have hbdd : BddAbove (Set.range fun r : Set.Icc (0 : ℝ) t ↦
        |dampedKleinGordonFourier a m r.1 ξ|) := by
      rw [show (Set.range fun r : Set.Icc (0 : ℝ) t ↦ |dampedKleinGordonFourier a m r.1 ξ|) =
          (fun r : ℝ ↦ |dampedKleinGordonFourier a m r ξ|) '' Set.Icc 0 t by ext y; simp]
      exact (isCompact_Icc.image_of_continuousOn hcontF).bddAbove
    have hF_le : |dampedKleinGordonFourier a m s ξ| ≤ max M_F 0 :=
      (le_ciSup hbdd ⟨s, hs⟩).trans (le_max_left _ _)
    refine (norm_sub_le (J s) _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hJ_bound s hs]
  let K₀ : ℝ := |a ^ 2 / 4 - m ^ 2| * (Real.exp (|a| * t / 2) * t)
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  have hcrit_le : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      |a ^ 2 / 4 - m ^ 2| * |dampedKleinGordonFourier a (a / 2) τ ξ| ≤ K₀ := fun τ hτ ↦
    mul_le_mul_of_nonneg_left (abs_dampedKleinGordonFourier_crit_le a hτ.1 hτ.2 ξ) (abs_nonneg _)
  have hD_vol : ∀ r ∈ Set.Icc (0 : ℝ) t, D r = ((a ^ 2 / 4 - m ^ 2 : ℝ) : ℂ) *
      ∫ s in Set.Ioo (0 : ℝ) r, (dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) * D s := by
    intro r hr
    have h1 : J r = (dampedKleinGordonFourier a (a / 2) r ξ : ℂ) + ((a ^ 2 / 4 - m ^ 2 : ℝ) : ℂ) *
        ∫ s in Set.Ioo (0 : ℝ) r, (dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) * J s :=
      spatialFourier_volterra_eq a m hr.1 ξ
    have h2 : (dampedKleinGordonFourier a m r ξ : ℂ) =
        (dampedKleinGordonFourier a (a / 2) r ξ : ℂ) + ((a ^ 2 / 4 - m ^ 2 : ℝ) : ℂ) *
          ∫ s in Set.Ioo (0 : ℝ) r, ((dampedKleinGordonFourier a (a / 2) (r - s) ξ *
            dampedKleinGordonFourier a m s ξ : ℝ) : ℂ) := by
      rw [dampedKleinGordonFourier_eq_add_volterra a m hr.1 ξ, Complex.ofReal_add,
        Complex.ofReal_mul, ofReal_integral_eq]
    have h1_int : IntegrableOn (fun s : ℝ ↦
        (dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) * J s) (Set.Ioo 0 r) volume := by
      refine (integrableOn_const (C := Real.exp (|a| * t / 2) * t * (2 * t * M_G))
        measure_Ioo_lt_top.ne).mono' (((Complex.continuous_ofReal.comp
          ((continuous_dampedKleinGordonFourier a (a / 2) ξ).comp
            (continuous_const.sub continuous_id))).measurable.mul hJ_meas).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul
        (abs_dampedKleinGordonFourier_crit_le a (by linarith [hs.2]) (by linarith [hs.1, hr.2]) ξ)
        (hJ_bound s ⟨hs.1.le, hs.2.le.trans hr.2⟩) (norm_nonneg _) (by positivity)
    have h2_int : IntegrableOn (fun s : ℝ ↦
        (dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) *
          (dampedKleinGordonFourier a m s ξ : ℂ)) (Set.Ioo 0 r) volume :=
      (Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp
        ((continuous_dampedKleinGordonFourier a (a / 2) ξ).comp
          (continuous_const.sub continuous_id))).mul
        (Complex.continuous_ofReal.comp (continuous_dampedKleinGordonFourier a m ξ)))).mono_set
        Set.Ioo_subset_Icc_self
    have hsub_eq : (∫ s in Set.Ioo (0 : ℝ) r,
          (dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) * J s) -
        (∫ s in Set.Ioo (0 : ℝ) r, ((dampedKleinGordonFourier a (a / 2) (r - s) ξ *
          dampedKleinGordonFourier a m s ξ : ℝ) : ℂ)) =
        ∫ s in Set.Ioo (0 : ℝ) r, (dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) * D s := by
      simp_rw [Complex.ofReal_mul]; rw [← integral_sub h1_int h2_int]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp [D]; ring
    change J r - (dampedKleinGordonFourier a m r ξ : ℂ) = _; rw [h1, h2, ← hsub_eq]; ring
  have hind_n : ∀ n : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) t,
      ‖D r‖ ≤ B₀ * (K₀ * r) ^ n / (Nat.factorial n : ℝ) := by
    intro n; induction n with
    | zero => intro r hr; simpa using hD_bound0 r hr
    | succ n ih =>
      intro r hr; rw [hD_vol r hr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hpull : |a ^ 2 / 4 - m ^ 2| *
          ‖∫ s in Set.Ioo (0 : ℝ) r, (dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) * D s‖ ≤
          ∫ s in Set.Ioo (0 : ℝ) r, K₀ * (B₀ * (K₀ * s) ^ n / (Nat.factorial n : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (abs_nonneg _)).trans ?_
        rw [← integral_const_mul]
        have hmaj_int : IntegrableOn (fun s : ℝ ↦
            K₀ * (B₀ * (K₀ * s) ^ n / (Nat.factorial n : ℝ))) (Set.Ioo 0 r) volume :=
          (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
        have hpt_s : ∀ s ∈ Set.Ioo (0 : ℝ) r,
            |a ^ 2 / 4 - m ^ 2| * ‖(dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) * D s‖ ≤
              K₀ * (B₀ * (K₀ * s) ^ n / (Nat.factorial n : ℝ)) := fun s hs ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul (hcrit_le (r - s) ⟨by linarith [hs.2], by linarith [hs.1, hr.2]⟩)
            (ih s ⟨hs.1.le, hs.2.le.trans hr.2⟩) (norm_nonneg _) hK₀_nonneg
        have hint_lhs : IntegrableOn (fun s : ℝ ↦
            |a ^ 2 / 4 - m ^ 2| * ‖(dampedKleinGordonFourier a (a / 2) (r - s) ξ : ℂ) * D s‖)
            (Set.Ioo 0 r) volume :=
          hmaj_int.mono' ((measurable_const.mul (((Complex.continuous_ofReal.comp
            ((continuous_dampedKleinGordonFourier a (a / 2) ξ).comp
              (continuous_const.sub continuous_id))).measurable.mul
              hD_meas).norm)).aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt_s s hs)
        exact setIntegral_mono_on hint_lhs hmaj_int measurableSet_Ioo hpt_s
      refine hpull.trans_eq ?_
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1]
      let P : ℝ → ℝ := fun s ↦ B₀ * (K₀ * s) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
      have hdP : ∀ s ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt P (K₀ * (B₀ * (K₀ * s) ^ n / (Nat.factorial n : ℝ))) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ K₀ * u) K₀ s := by
          simpa using (hasDerivAt_id s).const_mul K₀
        have hpow : HasDerivAt (fun u : ℝ ↦ (K₀ * u) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (K₀ * s) ^ n * K₀) s := by
          convert hlin.pow (n + 1) using 1; rfl
        refine ((hpow.const_mul B₀).div_const (Nat.factorial (n + 1) : ℝ)).congr_deriv ?_
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hnf : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [hn1, hnf]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdP
        (Continuous.intervalIntegrable (by fun_prop) 0 r)]; simp [P]
  have htend : Filter.Tendsto (fun n : ℕ ↦ B₀ * (K₀ * t) ^ n / (Nat.factorial n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial (K₀ * t)).tendsto_atTop_zero.const_mul B₀
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto' htend fun n ↦ hind_n n t ⟨ht, le_rfl⟩))

/-- Real cosine spatial Fourier integral of `dampedKleinGordonKernel a m t` for `t ≥ 0`. -/
theorem integral_cos_mul_dampedKleinGordonKernel (a m : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    (∫ x : ℝ, Real.cos (ξ * x) * dampedKleinGordonKernel a m t x) =
      dampedKleinGordonFourier a m t ξ := by
  have hC := congrArg Complex.re (integral_exp_neg_I_mul_dampedKleinGordonKernel a m ht ξ)
  rw [Complex.ofReal_re] at hC
  have hint := integrable_exp_mul_dampedKleinGordonKernel a m t ξ
  have hre_int : (∫ x : ℝ, Complex.exp (-(ξ : ℂ) * (x : ℂ) * Complex.I) *
        (dampedKleinGordonKernel a m t x : ℂ)).re =
      ∫ x : ℝ, Real.cos (ξ * x) * dampedKleinGordonKernel a m t x := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show -(ξ : ℂ) * (x : ℂ) * Complex.I = ((-(ξ * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rwa [hre_int] at hC

/-- Mathlib `𝓕` (`Real.fourierIntegral`) of `x ↦ (dampedKleinGordonKernel a m t x : ℂ)` evaluated
at `ξ / (2π)` for `t ≥ 0`. -/
theorem fourier_dampedKleinGordonKernel (a m : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (dampedKleinGordonKernel a m t x : ℂ)) (ξ / (2 * Real.pi)) =
      (dampedKleinGordonFourier a m t ξ : ℂ) := by
  rw [Real.fourier_eq', ← integral_exp_neg_I_mul_dampedKleinGordonKernel a m ht ξ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 2
  rw [RCLike.inner_apply, conj_trivial]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi]

/-- Unitary angular-frequency Bochner–Fourier transform `MeasureTheory.bochnerFourier` of
`x ↦ (dampedKleinGordonKernel a m t x : ℂ)` for `t ≥ 0`. -/
theorem bochnerFourier_dampedKleinGordonKernel (a m : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ (dampedKleinGordonKernel a m t x : ℂ)) ξ =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) • (dampedKleinGordonFourier a m t ξ : ℂ) := by
  rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ, Nat.cast_one,
    show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    show (2 * Real.pi)⁻¹ • ξ = ξ / (2 * Real.pi) by rw [smul_eq_mul, inv_mul_eq_div],
    fourier_dampedKleinGordonKernel a m ht ξ]

/-! ### Plancherel identity, spectral energy bounds, and sharpness counterexamples -/

/-- For every `t : ℝ`, `ξ ↦ dampedKleinGordonFourier a m t ξ` belongs to `L^2(ℝ)`. -/
theorem memLp_dampedKleinGordonFourier_two (a m t : ℝ) :
    MemLp (fun ξ : ℝ ↦ dampedKleinGordonFourier a m t ξ) 2 volume := by
  wlog ht : 0 ≤ t generalizing a t
  · have hneg := this (-a) (-t) (by linarith)
    rw [show (fun ξ : ℝ ↦ dampedKleinGordonFourier a m t ξ) =
        fun ξ : ℝ ↦ -dampedKleinGordonFourier (-a) m (-t) ξ from
      funext fun ξ ↦ by rw [dampedKleinGordonFourier_neg_time (-a) m t ξ, neg_neg, neg_neg]]
    exact hneg.neg
  let f : ℝ → ℂ := fun x ↦ (dampedKleinGordonKernel a m t x : ℂ)
  have hf_int : Integrable f volume :=
    Complex.ofRealCLM.integrable_comp (integrable_dampedKleinGordonKernel_space a m t)
  have hf_l2 : MemLp f 2 volume :=
    Complex.ofRealCLM.comp_memLp' (memLp_dampedKleinGordonKernel_space a m t 2)
  have hre : MemLp (fun ξ : ℝ ↦
      Complex.reCLM (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) • bochnerFourier f ξ)) 2 volume :=
    Complex.reCLM.comp_memLp'
      ((hf_int.memLp_bochnerFourier_two hf_l2).const_smul ((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ))
  refine hre.congr_norm ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · exact (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
      (Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
        (by fun_prop))).aestronglyMeasurable
  · dsimp only [Complex.reCLM_apply]
    rw [bochnerFourier_dampedKleinGordonKernel a m ht ξ, smul_smul,
      ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; simp

/-- Integrability of `ξ ↦ (dampedKleinGordonFourier a m t ξ)^2` on `ℝ` for every `t : ℝ`. -/
theorem integrable_dampedKleinGordonFourier_sq (a m t : ℝ) :
    Integrable (fun ξ : ℝ ↦ (dampedKleinGordonFourier a m t ξ) ^ 2) volume :=
  (memLp_dampedKleinGordonFourier_two a m t).integrable_sq

/-- Plancherel identity connecting the spectral `L^2(ℝ)` norm squared of
`dampedKleinGordonFourier a m t` to `2π` times the physical `L^2(ℝ)` norm squared of
`dampedKleinGordonKernel a m t` for `t ≥ 0`. -/
theorem integral_dampedKleinGordonFourier_sq_eq (a m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 =
      2 * Real.pi * ∫ x : ℝ, (dampedKleinGordonKernel a m t x) ^ 2 := by
  let f : ℝ → ℂ := fun x ↦ (dampedKleinGordonKernel a m t x : ℂ)
  have hf_int : Integrable f volume :=
    Complex.ofRealCLM.integrable_comp (integrable_dampedKleinGordonKernel_space a m t)
  have hf_l2 : MemLp f 2 volume :=
    Complex.ofRealCLM.comp_memLp' (memLp_dampedKleinGordonKernel_space a m t 2)
  have hplan := hf_int.integral_norm_sq_bochnerFourier_eq hf_l2
  have hlhs : (∫ ξ : ℝ, ‖bochnerFourier f ξ‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 := by
    have hpt : (fun ξ : ℝ ↦ ‖bochnerFourier f ξ‖ ^ 2) =
        fun ξ : ℝ ↦ (2 * Real.pi)⁻¹ * (dampedKleinGordonFourier a m t ξ) ^ 2 := by
      ext ξ
      rw [bochnerFourier_dampedKleinGordonKernel a m ht ξ, norm_smul, mul_pow, Complex.norm_real]
      simp only [Real.norm_eq_abs, sq_abs]; congr 1
      rw [sq, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi),
        show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    rw [hpt, integral_const_mul]
  have hrhs : (∫ x : ℝ, ‖f x‖ ^ 2) = ∫ x : ℝ, (dampedKleinGordonKernel a m t x) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp [f]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
  rw [hlhs, hrhs] at hplan
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2
      = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2) := by
        field_simp [hpi]
    _ = 2 * Real.pi * ∫ x : ℝ, (dampedKleinGordonKernel a m t x) ^ 2 := by rw [hplan]

/-- Sharp exponential energy growth rate `max (-a + √(a^2 - 4 * m^2)) 0` governing the compact
horizon `L^2(ℝ)` norm squared of `dampedKleinGordonFourier a m t`. Note that `√(a^2 - 4 * m^2) = 0`
whenever `a^2 ≤ 4 * m^2`, and `dampedKleinGordonGrowthRate a m = 0` whenever `0 ≤ a`. -/
noncomputable def dampedKleinGordonGrowthRate (a m : ℝ) : ℝ :=
  max (-a + √(a ^ 2 - 4 * m ^ 2)) 0

theorem dampedKleinGordonGrowthRate_def :
    dampedKleinGordonGrowthRate = fun a m : ℝ ↦ max (-a + √(a ^ 2 - 4 * m ^ 2)) 0 := by rfl

@[simp, grind =]
theorem dampedKleinGordonGrowthRate_apply (a m : ℝ) :
    dampedKleinGordonGrowthRate a m = max (-a + √(a ^ 2 - 4 * m ^ 2)) 0 := by rfl

/-- Nonnegativity of `dampedKleinGordonGrowthRate a m`. -/
theorem dampedKleinGordonGrowthRate_nonneg (a m : ℝ) :
    0 ≤ dampedKleinGordonGrowthRate a m := le_max_right _ _

/-- In the damped or undamped regime `0 ≤ a`, `dampedKleinGordonGrowthRate a m = 0` for all `m`. -/
theorem dampedKleinGordonGrowthRate_eq_zero_of_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℝ) :
    dampedKleinGordonGrowthRate a m = 0 := by
  rw [dampedKleinGordonGrowthRate_apply, max_eq_right_iff]
  have hsq : √(a ^ 2 - 4 * m ^ 2) ≤ a :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m])).trans_eq
      ((Real.sqrt_sq_eq_abs a).trans (abs_of_nonneg ha))
  linarith

/-- When `a^2 ≤ 4 * m^2`, `dampedKleinGordonGrowthRate a m = max (-a) 0`. -/
theorem dampedKleinGordonGrowthRate_eq_max_of_sq_le {a m : ℝ} (h : a ^ 2 ≤ 4 * m ^ 2) :
    dampedKleinGordonGrowthRate a m = max (-a) 0 := by
  rw [dampedKleinGordonGrowthRate_apply, Real.sqrt_eq_zero_of_nonpos (by linarith), add_zero]

/-- Universal upper bound `dampedKleinGordonGrowthRate a m ≤ 2 * max (-a) 0` for all `a, m : ℝ`. -/
theorem dampedKleinGordonGrowthRate_le_two_mul_max (a m : ℝ) :
    dampedKleinGordonGrowthRate a m ≤ 2 * max (-a) 0 := by
  rcases le_or_gt 0 a with ha | ha
  · rw [dampedKleinGordonGrowthRate_eq_zero_of_nonneg ha m,
      max_eq_right (by linarith : -a ≤ 0), mul_zero]
  · rw [dampedKleinGordonGrowthRate_apply, max_eq_left (by linarith : 0 ≤ -a)]
    refine max_le ?_ (by linarith)
    have hsq : √(a ^ 2 - 4 * m ^ 2) ≤ -a :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m])).trans_eq
        ((Real.sqrt_sq_eq_abs a).trans (abs_of_neg ha))
    linarith

/-- Explicit positive prefactor `4 + 2 * √(a^2 - 4 * m^2)` for the compact-horizon spectral `L^2`
energy estimate of `dampedKleinGordonFourier`. -/
noncomputable def dampedKleinGordonEnergyConst (a m : ℝ) : ℝ :=
  4 + 2 * √(a ^ 2 - 4 * m ^ 2)

theorem dampedKleinGordonEnergyConst_def :
    dampedKleinGordonEnergyConst = fun a m : ℝ ↦ 4 + 2 * √(a ^ 2 - 4 * m ^ 2) := by rfl

@[simp, grind =]
theorem dampedKleinGordonEnergyConst_apply (a m : ℝ) :
    dampedKleinGordonEnergyConst a m = 4 + 2 * √(a ^ 2 - 4 * m ^ 2) := by rfl

/-- Strict positivity of `dampedKleinGordonEnergyConst a m` for all `a, m : ℝ`. -/
theorem dampedKleinGordonEnergyConst_pos (a m : ℝ) :
    0 < dampedKleinGordonEnergyConst a m := by
  rw [dampedKleinGordonEnergyConst_apply]; positivity

private lemma sinh_le_mul_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.exp x := by
  have hderiv : ∀ y ∈ Set.Icc (-x) x, ‖deriv Real.exp y‖ ≤ Real.exp x := fun y hy ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
    exact Real.exp_le_exp.mpr hy.2
  have hmvt := (convex_Icc (-x) x).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ Real.differentiableAt_exp) hderiv
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - -x),
    sub_neg_eq_add, show x + x = 2 * x by ring] at hmvt
  rw [Real.sinh_eq]; linarith [le_abs_self (Real.exp x - Real.exp (-x))]

private lemma dampedKleinGordonFourier_sq_le_exp_mul_sq (a m : ℝ) {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (ξ : ℝ) :
    (dampedKleinGordonFourier a m t ξ) ^ 2 ≤
      Real.exp (dampedKleinGordonGrowthRate a m * T) * T ^ 2 := by
  have hT0 : 0 ≤ T := ht0.trans htT
  let K : ℝ := √(a ^ 2 - 4 * m ^ 2) / 2
  have hK0 : 0 ≤ K := by positivity
  let γ : ℝ := dampedKleinGordonGrowthRate a m
  have hγ0 : 0 ≤ γ := dampedKleinGordonGrowthRate_nonneg a m
  have hγ_ge1 : -a + 2 * K ≤ γ := by
    have h2K : 2 * K = √(a ^ 2 - 4 * m ^ 2) := by dsimp [K]; ring
    rw [h2K]; exact le_max_left _ _
  have hγ_ge0 : -a ≤ γ := by linarith [hK0]
  let E : ℝ := Real.exp (γ * T)
  have hexp_a : Real.exp (-a * t / 2) ^ 2 ≤ E := by
    rw [sq, ← Real.exp_add, show -a * t / 2 + -a * t / 2 = -a * t by ring]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hγ_ge0 ht0).trans
      (mul_le_mul_of_nonneg_left htT hγ0))
  let d : ℝ := ξ ^ 2 + m ^ 2 - a ^ 2 / 4
  rcases le_or_gt 0 d with hd_nn | hd_neg
  · rw [dampedKleinGordonFourier_eq_sinc_of_nonneg t hd_nn]
    have hsinc : (Real.sinc (t * √d)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [Real.abs_sinc_le_one (t * √d), abs_nonneg (Real.sinc (t * √d))]
    have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith) htT
    calc (Real.exp (-a * t / 2) * t * Real.sinc (t * √d)) ^ 2
        = Real.exp (-a * t / 2) ^ 2 * t ^ 2 * (Real.sinc (t * √d)) ^ 2 := by ring
      _ ≤ E * T ^ 2 * 1 := mul_le_mul (mul_le_mul hexp_a ht2 (sq_nonneg _) (Real.exp_pos _).le)
          hsinc (sq_nonneg _) (by positivity)
      _ = E * T ^ 2 := mul_one _
  · rw [dampedKleinGordonFourier_of_neg t hd_neg]
    have hnd_pos : 0 < a ^ 2 / 4 - m ^ 2 - ξ ^ 2 := by dsimp [d] at hd_neg; linarith
    let κ : ℝ := √(a ^ 2 / 4 - m ^ 2 - ξ ^ 2)
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hnd_pos
    have hκ_le : κ ≤ K := by
      have hpos : 0 ≤ a ^ 2 - 4 * m ^ 2 := by nlinarith [sq_nonneg ξ]
      have hκ2 : κ ^ 2 ≤ K ^ 2 := by
        dsimp [K]; rw [Real.sq_sqrt hnd_pos.le]; nlinarith [Real.sq_sqrt hpos, sq_nonneg ξ]
      nlinarith [sq_nonneg (K - κ), hK0]
    have h1 : Real.sinh (t * κ) ≤ (t * κ) * Real.exp (t * κ) :=
      sinh_le_mul_exp_of_nonneg (mul_nonneg ht0 hκ_pos.le)
    have hsinh_le : Real.sinh (t * κ) / κ ≤ T * Real.exp (t * K) :=
      ((div_le_iff₀ hκ_pos).mpr (by linarith)).trans (mul_le_mul htT
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hκ_le ht0)) (Real.exp_pos _).le hT0)
    have hsinh_nn : 0 ≤ Real.sinh (t * κ) / κ :=
      div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht0 hκ_pos.le)) hκ_pos.le
    have hbase_le : Real.exp (-a * t / 2) * Real.sinh (t * κ) / κ ≤
        Real.exp (-a * t / 2) * (T * Real.exp (t * K)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsinh_le (Real.exp_pos _).le
    have hbase_nn : 0 ≤ Real.exp (-a * t / 2) * Real.sinh (t * κ) / κ := by
      rw [mul_div_assoc]; exact mul_nonneg (Real.exp_pos _).le hsinh_nn
    refine (pow_le_pow_left₀ hbase_nn hbase_le 2).trans ?_
    have heq : Real.exp (-a * t / 2) ^ 2 * Real.exp (t * K) ^ 2 = Real.exp ((-a + 2 * K) * t) := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show (Real.exp (-a * t / 2) * (T * Real.exp (t * K))) ^ 2 =
      (Real.exp (-a * t / 2) ^ 2 * Real.exp (t * K) ^ 2) * T ^ 2 by ring, heq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hγ_ge1 ht0).trans (mul_le_mul_of_nonneg_left htT hγ0)))
      (sq_nonneg T)

/-- Explicit compact-horizon spectral `L^2(ℝ)` energy bound for `dampedKleinGordonFourier` with
sharp growth rate `dampedKleinGordonGrowthRate a m`. -/
theorem integral_dampedKleinGordonFourier_sq_le_growthRate (a m : ℝ) {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 ≤
      dampedKleinGordonEnergyConst a m *
        Real.exp (dampedKleinGordonGrowthRate a m * T) * (1 + T ^ 2) := by
  let K : ℝ := √(a ^ 2 - 4 * m ^ 2) / 2
  have hK0 : 0 ≤ K := by positivity
  let γ : ℝ := dampedKleinGordonGrowthRate a m
  have hγ0 : 0 ≤ γ := dampedKleinGordonGrowthRate_nonneg a m
  have hγ_ge0 : -a ≤ γ := by
    have h2K : 2 * K = √(a ^ 2 - 4 * m ^ 2) := by dsimp [K]; ring
    linarith [show -a + 2 * K ≤ γ by rw [h2K]; exact le_max_left _ _]
  let E : ℝ := Real.exp (γ * T)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hexp_a : Real.exp (-a * t / 2) ^ 2 ≤ E := by
    rw [sq, ← Real.exp_add, show -a * t / 2 + -a * t / 2 = -a * t by ring]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hγ_ge0 ht0).trans
      (mul_le_mul_of_nonneg_left htT hγ0))
  have hK_sq : a ^ 2 / 4 - m ^ 2 ≤ K ^ 2 := by
    dsimp [K]
    rcases le_or_gt 0 (a ^ 2 - 4 * m ^ 2) with hpos | hneg
    · nlinarith [Real.sq_sqrt hpos]
    · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]; linarith
  let g : ℝ → ℝ := (Set.Ioi (1 : ℝ)).indicator (fun η : ℝ ↦ η ^ (-2 : ℝ))
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
  have hg_nonneg : ∀ η : ℝ, 0 ≤ g η := fun η ↦
    Set.indicator_nonneg (fun u (hu : 1 < u) ↦ Real.rpow_nonneg (by linarith) _) η
  have hg_val : ∫ η : ℝ, g η = 1 := by
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  let M1 : ℝ → ℝ := (Set.Icc (-(K + 1)) (K + 1)).indicator fun _ : ℝ ↦ E * T ^ 2
  let M2 : ℝ → ℝ := fun ξ ↦ E * g (ξ + -K)
  let M3 : ℝ → ℝ := fun ξ ↦ E * g (-ξ + -K)
  let M : ℝ → ℝ := fun ξ ↦ M1 ξ + M2 ξ + M3 ξ
  have hM1_int : Integrable M1 volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hM2_int : Integrable M2 volume := (hg_int.comp_add_right (-K)).const_mul E
  have hM3_int : Integrable M3 volume := ((hg_int.comp_add_right (-K)).comp_neg).const_mul E
  have hM12_int : Integrable (fun ξ ↦ M1 ξ + M2 ξ) volume := hM1_int.add hM2_int
  have hM_int : Integrable M volume := hM12_int.add hM3_int
  have hpt : ∀ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 ≤ M ξ := by
    intro ξ
    wlog hξ0 : 0 ≤ ξ generalizing ξ
    · have h := this (-ξ) (by linarith)
      have hM_even : M (-ξ) = M ξ := by
        dsimp [M, M1, M2, M3]
        have hIcc : (-ξ ∈ Set.Icc (-(K + 1)) (K + 1)) ↔ (ξ ∈ Set.Icc (-(K + 1)) (K + 1)) := by
          simp only [Set.mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        by_cases hm : ξ ∈ Set.Icc (-(K + 1)) (K + 1)
        · rw [Set.indicator_of_mem (hIcc.mpr hm), Set.indicator_of_mem hm, neg_neg]; ring
        · rw [Set.indicator_of_notMem (mt hIcc.mp hm), Set.indicator_of_notMem hm, neg_neg]; ring
      rwa [dampedKleinGordonFourier_neg_freq, hM_even] at h
    by_cases hle : ξ ≤ K + 1
    · dsimp [M, M1, M2, M3]
      rw [Set.indicator_of_mem (⟨by linarith, hle⟩ : ξ ∈ Set.Icc (-(K + 1)) (K + 1))]
      linarith [dampedKleinGordonFourier_sq_le_exp_mul_sq a m ht0 htT ξ,
        mul_nonneg hE0 (hg_nonneg (ξ + -K)), mul_nonneg hE0 (hg_nonneg (-ξ + -K))]
    · push Not at hle
      have hsub1 : 1 < ξ - K := by linarith
      have hd_ge : (ξ - K) ^ 2 ≤ ξ ^ 2 + m ^ 2 - a ^ 2 / 4 := by nlinarith [hK_sq]
      have hd_pos : 0 < ξ ^ 2 + m ^ 2 - a ^ 2 / 4 := by nlinarith
      rw [dampedKleinGordonFourier_of_pos t hd_pos, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
      have hnum : Real.exp (-a * t / 2) ^ 2 *
          (Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4))) ^ 2 ≤ E := by
        simpa using mul_le_mul hexp_a (Real.sin_sq_le_one _) (sq_nonneg _) hE0
      have hrpow : (ξ - K) ^ (-2 : ℝ) = ((ξ - K) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, ← sq]
      have hdiv_le : Real.exp (-a * t / 2) ^ 2 *
          (Real.sin (t * √(ξ ^ 2 + m ^ 2 - a ^ 2 / 4))) ^ 2 /
            (ξ ^ 2 + m ^ 2 - a ^ 2 / 4) ≤ E * (ξ - K) ^ (-2 : ℝ) := by
        rw [hrpow, ← div_eq_mul_inv]
        exact (div_le_div_of_nonneg_right hnum hd_pos.le).trans
          (div_le_div_of_nonneg_left hE0 (by positivity) hd_ge)
      dsimp [M, M1, M2, M3, g]
      have hmem : ξ + -K ∈ Set.Ioi (1 : ℝ) := by simp only [Set.mem_Ioi]; linarith
      rw [Set.indicator_of_mem hmem, show ξ + -K = ξ - K by ring]
      linarith [Set.indicator_nonneg (s := Set.Icc (-(K + 1)) (K + 1))
        (fun _ _ ↦ mul_nonneg hE0 (sq_nonneg T)) ξ, mul_nonneg hE0 (hg_nonneg (-ξ + -K))]
  refine (integral_mono (integrable_dampedKleinGordonFourier_sq a m t) hM_int hpt).trans ?_
  have hM_val : ∫ ξ : ℝ, M ξ = (2 * K + 2) * (E * T ^ 2) + 2 * E := by
    change ∫ ξ : ℝ, (M1 ξ + M2 ξ) + M3 ξ = _
    rw [integral_add hM12_int hM3_int, integral_add hM1_int hM2_int]
    dsimp [M1, M2, M3]
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith : -(K + 1) ≤ K + 1), smul_eq_mul,
      integral_const_mul, integral_add_right_eq_self g (-K),
      integral_const_mul, integral_neg_eq_self (fun u ↦ g (u + -K)),
      integral_add_right_eq_self g (-K), hg_val]; ring
  have h4K : 2 * √(a ^ 2 - 4 * m ^ 2) = 4 * K := by dsimp [K]; ring
  dsimp only [E, γ] at hM_val hE0
  rw [hM_val, dampedKleinGordonEnergyConst_apply, h4K]
  nlinarith [hK0, hE0, sq_nonneg T, mul_nonneg hK0 (sq_nonneg T)]

/-- Existential compact-horizon spectral `L^2(ℝ)` bound with sharp growth rate
`dampedKleinGordonGrowthRate a m`. -/
theorem exists_integral_dampedKleinGordonFourier_sq_le_growthRate (a m : ℝ) :
    ∃ c > 0, ∀ {T t : ℝ}, 0 < T → t ∈ Set.Icc 0 T →
      ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 ≤
        c * Real.exp (dampedKleinGordonGrowthRate a m * T) * (1 + T ^ 2) :=
  ⟨dampedKleinGordonEnergyConst a m, dampedKleinGordonEnergyConst_pos a m,
    fun _ ht ↦ integral_dampedKleinGordonFourier_sq_le_growthRate a m ht.1 ht.2⟩

/-- Explicit compact-horizon spectral `L^2(ℝ)` bound valid for all `a, m : ℝ` with damping-only
exponent `2 * max (-a) 0 * T`. -/
theorem integral_dampedKleinGordonFourier_sq_le_exp (a m : ℝ) {T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 ≤
      dampedKleinGordonEnergyConst a m *
        Real.exp (2 * max (-a) 0 * T) * (1 + T ^ 2) := by
  refine (integral_dampedKleinGordonFourier_sq_le_growthRate a m ht0 htT).trans ?_
  have hexp : Real.exp (dampedKleinGordonGrowthRate a m * T) ≤ Real.exp (2 * max (-a) 0 * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (dampedKleinGordonGrowthRate_le_two_mul_max a m) (ht0.trans htT))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (dampedKleinGordonEnergyConst_pos a m).le) (by positivity)

/-- Existential compact-horizon spectral `L^2(ℝ)` bound valid for all `a, m : ℝ` with exponent
`2 * max (-a) 0 * T`. -/
theorem exists_integral_dampedKleinGordonFourier_sq_le_exp (a m : ℝ) :
    ∃ c > 0, ∀ {T t : ℝ}, 0 < T → t ∈ Set.Icc 0 T →
      ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 ≤
        c * Real.exp (2 * max (-a) 0 * T) * (1 + T ^ 2) :=
  ⟨dampedKleinGordonEnergyConst a m, dampedKleinGordonEnergyConst_pos a m,
    fun _ ht ↦ integral_dampedKleinGordonFourier_sq_le_exp a m ht.1 ht.2⟩

/-- When `a^2 ≤ 4 * m^2`, the spectral `L^2(ℝ)` norm squared satisfies the single-exponent bound
`c * exp(max (-a) 0 * T) * (1 + T^2)`. -/
theorem exists_integral_dampedKleinGordonFourier_sq_le_exp_of_sq_le {a m : ℝ}
    (h : a ^ 2 ≤ 4 * m ^ 2) :
    ∃ c > 0, ∀ {T t : ℝ}, 0 < T → t ∈ Set.Icc 0 T →
      ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 ≤
        c * Real.exp (max (-a) 0 * T) * (1 + T ^ 2) := by
  refine ⟨dampedKleinGordonEnergyConst a m, dampedKleinGordonEnergyConst_pos a m, fun _ ht ↦ ?_⟩
  have hb := integral_dampedKleinGordonFourier_sq_le_growthRate a m ht.1 ht.2
  rwa [dampedKleinGordonGrowthRate_eq_max_of_sq_le h] at hb

/-- Explicit uniform polynomial bound `dampedKleinGordonEnergyConst a m * (1 + T^2)` on the
spectral `L^2(ℝ)` norm squared in the damped/undamped regime `0 ≤ a`. -/
theorem integral_dampedKleinGordonFourier_sq_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℝ)
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 ≤
      dampedKleinGordonEnergyConst a m * (1 + T ^ 2) := by
  have hb := integral_dampedKleinGordonFourier_sq_le_growthRate a m ht0 htT
  rwa [dampedKleinGordonGrowthRate_eq_zero_of_nonneg ha m, zero_mul, Real.exp_zero, mul_one] at hb

/-- Uniform polynomial spectral `L^2(ℝ)` bound `c * (1 + T^2)` in the damped/undamped regime
`0 ≤ a` for arbitrary mass parameter `m : ℝ`. -/
theorem exists_integral_dampedKleinGordonFourier_sq_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℝ) :
    ∃ c > 0, ∀ {T t : ℝ}, 0 < T → t ∈ Set.Icc 0 T →
      ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 ≤ c * (1 + T ^ 2) :=
  ⟨dampedKleinGordonEnergyConst a m, dampedKleinGordonEnergyConst_pos a m,
    fun _ ht ↦ integral_dampedKleinGordonFourier_sq_le_of_nonneg ha m ht.1 ht.2⟩

/-- Space-time `L^2((0, T) × ℝ)` bound on `dampedKleinGordonKernel a m` derived via Plancherel. -/
theorem integral_dampedKleinGordonKernel_sq_spaceTime_le (a m : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ), (dampedKleinGordonKernel a m z.1 z.2) ^ 2 ≤
      (2 * Real.pi)⁻¹ * dampedKleinGordonEnergyConst a m * T *
        Real.exp (dampedKleinGordonGrowthRate a m * T) * (1 + T ^ 2) := by
  let M_G : ℝ := (1 / 2 : ℝ) * Real.exp (|a| * T / 2 + |m ^ 2 - a ^ 2 / 4| * T ^ 2 / 4)
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)
  let box : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (-T) T
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hind_prod : Integrable
      (S.indicator fun z : ℝ × ℝ ↦ (dampedKleinGordonKernel a m z.1 z.2) ^ 2) volume := by
    have hbox_fin : (volume : Measure (ℝ × ℝ)) box ≠ ⊤ := by
      dsimp [box]; rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
    have hmaj : Integrable (box.indicator fun _ : ℝ × ℝ ↦ M_G ^ 2) volume :=
      (integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (integrableOn_const hbox_fin)
    refine hmaj.mono' (((measurable_dampedKleinGordonKernel a m).pow_const 2).indicator
      hS_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z.1 ∈ Set.Ioo (0 : ℝ) T ∧ |z.2| < z.1
    · rw [Set.indicator_of_mem (⟨hz.1, trivial⟩ : z ∈ S),
        Set.indicator_of_mem (⟨hz.1, abs_lt.mp (hz.2.trans hz.1.2)⟩ : z ∈ box),
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_dampedKleinGordonKernel_le a m hz.1.1.le hz.1.2.le z.2) 2
    · have hzero : S.indicator (fun p : ℝ × ℝ ↦
          (dampedKleinGordonKernel a m p.1 p.2) ^ 2) z = 0 := by
        by_cases hm : z ∈ S
        · simp [Set.indicator_of_mem hm, dampedKleinGordonKernel_of_le_abs a m
            (not_lt.mp fun hlt ↦ hz ⟨hm.1, hlt⟩)]
        · exact Set.indicator_of_notMem hm _
      rw [hzero, norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) z
  have hprod_int : IntegrableOn (fun z : ℝ × ℝ ↦ (dampedKleinGordonKernel a m z.1 z.2) ^ 2)
      S volume := (integrable_indicator_iff hS_meas).mp hind_prod
  change ∫ z in S, (dampedKleinGordonKernel a m z.1 z.2) ^ 2 ≤ _
  rw [show ∫ z in S, (dampedKleinGordonKernel a m z.1 z.2) ^ 2 =
      ∫ t in Set.Ioo (0 : ℝ) T, ∫ x : ℝ, (dampedKleinGordonKernel a m t x) ^ 2 by
    dsimp [S]; rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod]),
      Measure.restrict_univ]]
  have hslice_int : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, (dampedKleinGordonKernel a m t x) ^ 2)
      (Set.Ioo (0 : ℝ) T) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioo]
    have hp := hind_prod; rw [Measure.volume_eq_prod] at hp
    refine hp.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) T <;> simp [S, ht]
  let B : ℝ := (2 * Real.pi)⁻¹ * (dampedKleinGordonEnergyConst a m *
    Real.exp (dampedKleinGordonGrowthRate a m * T) * (1 + T ^ 2))
  refine (setIntegral_mono_on hslice_int (integrableOn_const (C := B) measure_Ioo_lt_top.ne)
    measurableSet_Ioo (fun t ht ↦ ?_)).trans_eq ?_
  · have hplan := integral_dampedKleinGordonFourier_sq_eq a m ht.1.le
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show ∫ x : ℝ, (dampedKleinGordonKernel a m t x) ^ 2 =
        (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, (dampedKleinGordonFourier a m t ξ) ^ 2 by
      rw [hplan]; field_simp [hpi.ne']]
    exact mul_le_mul_of_nonneg_left
      (integral_dampedKleinGordonFourier_sq_le_growthRate a m ht.1.le ht.2.le) (by positivity)
  · rw [setIntegral_const, Real.volume_real_Ioo_of_le hT, sub_zero, smul_eq_mul]; ring

/-- Polynomial space-time `L^2((0, T) × ℝ)` bound on `dampedKleinGordonKernel a m` when `0 ≤ a`. -/
theorem integral_dampedKleinGordonKernel_sq_spaceTime_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set ℝ), (dampedKleinGordonKernel a m z.1 z.2) ^ 2 ≤
      (2 * Real.pi)⁻¹ * dampedKleinGordonEnergyConst a m * T * (1 + T ^ 2) := by
  have hb := integral_dampedKleinGordonKernel_sq_spaceTime_le a m hT
  rwa [dampedKleinGordonGrowthRate_eq_zero_of_nonneg ha m, zero_mul, Real.exp_zero, mul_one] at hb

/-- Exact spectral `L^2(ℝ)` norm squared at `a = -2, m = 1`: for all `T ≥ 0`,
`∫ ξ, (dampedKleinGordonFourier (-2) 1 T ξ)^2 = π * T * exp(2 * T)`. -/
theorem integral_dampedKleinGordonFourier_sq_neg_two_one {T : ℝ} (hT : 0 ≤ T) :
    ∫ ξ : ℝ, (dampedKleinGordonFourier (-2) 1 T ξ) ^ 2 = Real.pi * T * Real.exp (2 * T) := by
  rw [integral_dampedKleinGordonFourier_sq_eq (-2) 1 hT]
  have hcrit : ∀ x : ℝ, dampedKleinGordonKernel (-2) 1 T x = dampedWaveCriticalKernel (-2) T x :=
    dampedKleinGordonKernel_eq_critical_of_sq_eq (by norm_num) T
  simp_rw [hcrit]
  have hrew : (fun x : ℝ ↦ (dampedWaveCriticalKernel (-2) T x) ^ 2) =
      (Set.Ioo (-T) T).indicator fun _ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (2 * T) := by
    ext x; by_cases hx : |x| < T
    · rw [dampedWaveCriticalKernel_of_abs_lt (-2) hx, Set.indicator_of_mem (abs_lt.mp hx),
        mul_pow, sq, sq, ← Real.exp_add,
        show -(-2 : ℝ) * T / 2 + -(-2 : ℝ) * T / 2 = 2 * T by ring]; ring
    · rw [dampedWaveCriticalKernel_of_le_abs (-2) (not_lt.mp hx),
        Set.indicator_of_notMem (fun hm ↦ hx (abs_lt.mpr hm))]; ring
  rw [hrew, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith : -T ≤ T), smul_eq_mul]; ring

/-- Explicit exponential lower bound `(4 / (9π)) * T * exp(2 * T)` for `a = -2, m = 1`
and `T ≥ 1`. -/
theorem four_div_nine_pi_mul_exp_le_integral_dampedKleinGordonFourier_sq {T : ℝ} (hT : 1 ≤ T) :
    (4 / (9 * Real.pi)) * T * Real.exp (2 * T) ≤
      ∫ ξ : ℝ, (dampedKleinGordonFourier (-2) 1 T ξ) ^ 2 := by
  rw [integral_dampedKleinGordonFourier_sq_neg_two_one (by linarith)]
  have hc : 4 / (9 * Real.pi) ≤ Real.pi :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by linarith)) (Real.exp_pos _).le

/-- Refutation of any uniform polynomial bound `c * (1 + T^2)` in the negatively damped regime
(`a = -2, m = 1`). -/
theorem not_exists_poly_bound_dampedKleinGordonFourier_neg_two_one :
    ¬ ∃ c > 0, ∀ T > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ ξ : ℝ, (dampedKleinGordonFourier (-2) 1 t ξ) ^ 2 ≤ c * (1 + T ^ 2) := by
  rintro ⟨c, hc_pos, hbound⟩
  let T : ℝ := max 1 (c + 1)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTc : c + 1 ≤ T := le_max_right _ _
  have hT_pos : 0 < T := by linarith
  have hle := hbound T hT_pos T ⟨hT_pos.le, le_rfl⟩
  rw [integral_dampedKleinGordonFourier_sq_neg_two_one hT_pos.le] at hle
  have hexp : (2 * T) ^ 3 / 6 ≤ Real.exp (2 * T) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * T) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    push_cast at h; linarith [sq_nonneg (2 * T)]
  have hlow : 4 * T ^ 4 ≤ Real.pi * T * Real.exp (2 * T) :=
    (show 4 * T ^ 4 = 3 * T * ((2 * T) ^ 3 / 6) by ring).trans_le
      (mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hT_pos.le) hexp
        (by positivity) (by positivity))
  have hup : c * (1 + T ^ 2) ≤ 2 * T ^ 3 :=
    (mul_le_mul (by linarith) (show 1 + T ^ 2 ≤ 2 * T ^ 2 by nlinarith)
      (by positivity) hT_pos.le).trans_eq (by ring)
  have hT3 : 0 < T ^ 3 := by positivity
  have h34 : T ^ 3 ≤ T ^ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT1) hT3.le]
  linarith

/-- Refutation of the single-exponent bound `c * exp(max (-a) 0 * T) * (1 + T^2)` when
`4 * m^2 < a^2` and `a < 0` (`a = -2, m = 0`, where
`dampedKleinGordonGrowthRate (-2) 0 = 4 > 2`). -/
theorem not_exists_single_exp_bound_dampedKleinGordonFourier_neg_two_zero :
    ¬ ∃ c > 0, ∀ T > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ ξ : ℝ, (dampedKleinGordonFourier (-2) 0 t ξ) ^ 2 ≤
        c * Real.exp (max (-(-2 : ℝ)) 0 * T) * (1 + T ^ 2) := by
  rintro ⟨c, hc_pos, hbound⟩
  let T : ℝ := max 2 (60 * c + 1)
  have hT2 : 2 ≤ T := le_max_left _ _
  have hTc : 60 * c + 1 ≤ T := le_max_right _ _
  have hT_pos : 0 < T := by linarith
  have hle := hbound T hT_pos T ⟨hT_pos.le, le_rfl⟩
  rw [show max (-(-2 : ℝ)) 0 = 2 by norm_num] at hle
  let minorant : ℝ → ℝ :=
    (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator fun _ : ℝ ↦ Real.exp (7 / 2 * T) / 16
  have hmin_int : Integrable minorant volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hpt : ∀ ξ : ℝ, minorant ξ ≤ (dampedKleinGordonFourier (-2) 0 T ξ) ^ 2 := fun ξ ↦ by
    by_cases hξ : ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · dsimp [minorant]; rw [Set.indicator_of_mem hξ]
      have hξ2 : ξ ^ 2 ≤ 1 / 4 := by nlinarith [hξ.1, hξ.2]
      have hd_neg : ξ ^ 2 + (0 : ℝ) ^ 2 - (-2 : ℝ) ^ 2 / 4 < 0 := by linarith
      rw [dampedKleinGordonFourier_of_neg T hd_neg]
      let κ : ℝ := √((-2 : ℝ) ^ 2 / 4 - 0 ^ 2 - ξ ^ 2)
      have hκ_eq : (-2 : ℝ) ^ 2 / 4 - 0 ^ 2 - ξ ^ 2 = 1 - ξ ^ 2 := by ring
      have hκ_low : 3 / 4 ≤ κ := by
        dsimp [κ]; rw [hκ_eq, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 4)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hκ_up : κ ≤ 1 := by
        dsimp [κ]; rw [hκ_eq]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ξ])
      have hsinh_low : Real.exp (3 / 4 * T) / 4 ≤ Real.sinh (T * κ) := by
        have htκ1 : 1 ≤ T * κ := by nlinarith
        have h1 : Real.exp (T * κ) / 4 ≤ Real.sinh (T * κ) := by
          rw [Real.sinh_eq]; linarith [Real.add_one_le_exp (T * κ),
            Real.exp_le_one_iff.mpr (by linarith : -(T * κ) ≤ 0)]
        exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
          (by positivity)).trans h1
      have hdiv_low : Real.exp (3 / 4 * T) / 4 ≤ Real.sinh (T * κ) / κ :=
        hsinh_low.trans (le_div_self (by positivity) (by linarith) hκ_up)
      have hval_low : Real.exp (7 / 4 * T) / 4 ≤
          Real.exp (-(-2 : ℝ) * T / 2) * Real.sinh (T * κ) / κ := by
        rw [show Real.exp (-(-2 : ℝ) * T / 2) = Real.exp T by congr 1; ring,
          show Real.exp (7 / 4 * T) = Real.exp T * Real.exp (3 / 4 * T) by
            rw [← Real.exp_add]; congr 1; ring, mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hdiv_low (Real.exp_pos T).le
      have hsq := pow_le_pow_left₀ (by positivity) hval_low 2
      rwa [div_pow, sq, ← Real.exp_add, show 7 / 4 * T + 7 / 4 * T = 7 / 2 * T by ring,
        show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
    · dsimp [minorant]; rw [Set.indicator_of_notMem hξ]; exact sq_nonneg _
  have hm := integral_mono hmin_int (integrable_dampedKleinGordonFourier_sq (-2) 0 T) hpt
  dsimp [minorant] at hm
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), smul_eq_mul] at hm
  have hsplit : Real.exp (7 / 2 * T) / 16 = Real.exp (2 * T) * (Real.exp (3 / 2 * T) / 16) := by
    rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have hcancel : Real.exp (3 / 2 * T) / 16 ≤ c * (1 + T ^ 2) :=
    le_of_mul_le_mul_left (by linarith [hm, hle]) (Real.exp_pos (2 * T))
  have hexp3 : (3 / 2 * T) ^ 3 / 6 ≤ Real.exp (3 / 2 * T) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3 / 2 * T) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    push_cast at h; linarith [sq_nonneg (3 / 2 * T)]
  have hlow3 : 9 / 256 * T ^ 3 ≤ Real.exp (3 / 2 * T) / 16 := by
    linarith [show 9 / 256 * T ^ 3 = ((3 / 2 * T) ^ 3 / 6) / 16 by ring]
  have hup3 : c * (1 + T ^ 2) ≤ 1 / 30 * T ^ 3 :=
    (mul_le_mul (show c ≤ T / 60 by linarith) (show 1 + T ^ 2 ≤ 2 * T ^ 2 by nlinarith)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hT3 : 0 < T ^ 3 := by positivity
  linarith

end MeasureTheory
