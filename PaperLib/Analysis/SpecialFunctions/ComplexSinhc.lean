/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral

import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Complex Hyperbolic Sinc Function

This module defines the complex cardinal hyperbolic sine function `Complex.sinhc` extending
`Real.sinhc` to an entire function on `ℂ`, relates `Complex.sinhc` and `PaperLib.Complex.sinc` via
multiplication by `Complex.I`, establishes its global Maclaurin power series, analyticity,
differentiability, continuity, and exact iterated derivatives at `0`, and records concrete
off-origin growth and imaginary-axis zero evaluations.

## Main definitions

* `Complex.sinhc`: the complex cardinal hyperbolic sine function `z ↦ sinh z / z` for `z ≠ 0`
  with value `1` at `0`.

## Main results

* `Complex.sinhc_zero`, `Complex.sinhc_of_ne_zero`, `Complex.sinhc_neg`, `Complex.sinhc_ofReal`:
  origin value, nonzero formula, evenness, and compatibility with `Real.sinhc`.
* `Complex.sinhc_eq_sinc_mul_I`, `Complex.sinc_eq_sinhc_mul_I`: Wick-rotation identities linking
  `Complex.sinhc` and `PaperLib.Complex.sinc`.
* `Complex.hasSum_sinhc`, `Complex.analyticAt_sinhc`, `Complex.differentiable_sinhc`,
  `Complex.continuous_sinhc`: global Maclaurin power series and entireness on `ℂ`.
* `Complex.iteratedDeriv_even_sinhc_zero`, `Complex.iteratedDeriv_odd_sinhc_zero`: exact
  even- and odd-order Maclaurin derivatives of `Complex.sinhc` at `0`.
* `Complex.one_lt_norm_sinhc_one`, `Complex.sinhc_pi_mul_I_eq_zero`: off-origin lower bound
  `1 < ‖Complex.sinhc 1‖` and imaginary-axis zero `Complex.sinhc (π * I) = 0`.

## References

* F. Stenger, *Numerical Methods Based on Whittaker Cardinal, or Sinc Functions*,
  SIAM Review (1981), doi:10.1137/1023037.
* P. L. Butzer and R. L. Stens, *Sampling Theory for not Necessarily Band-Limited Functions:
  A Historical Overview*, SIAM Review (1992), doi:10.1137/1034002.
* F. Stenger, *Numerical Methods Based on Sinc and Analytic Functions*, Springer-Verlag,
  New York, 1993, doi:10.1007/978-1-4612-2706-9.
* K. B. Oldham, J. Myland, and J. Spanier, *An Atlas of Functions*, Springer, New York, 2008,
  doi:10.1007/978-0-387-48807-3.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, Cambridge University Press,
  Cambridge, 1996, doi:10.1017/9781009004091.
-/

public section

namespace Complex

/-! ### Definition, symmetry, real compatibility, and relation to `PaperLib.Complex.sinc` -/

/-- The complex cardinal hyperbolic sine function, defined as `Complex.sinh z / z` for `z ≠ 0`
and `1` at `0`. -/
@[expose, pp_nodot]
noncomputable def sinhc (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.sinh z / z

/-- Definitional unfolding of `Complex.sinhc`. -/
theorem sinhc_def (z : ℂ) : sinhc z = if z = 0 then 1 else Complex.sinh z / z :=
  rfl

/-- Value of `Complex.sinhc` at `0`. -/
@[simp, grind =]
theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc]

/-- Away from `0`, `Complex.sinhc z` equals `Complex.sinh z / z`. -/
@[grind =]
theorem sinhc_of_ne_zero {z : ℂ} (hz : z ≠ 0) : sinhc z = Complex.sinh z / z := by
  simp [sinhc, hz]

/-- `Complex.sinhc` is an even function on `ℂ`. -/
@[simp]
theorem sinhc_neg (z : ℂ) : sinhc (-z) = sinhc z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [sinhc_of_ne_zero hz, sinhc_of_ne_zero (neg_ne_zero.mpr hz)]

/-- On the real axis, `Complex.sinhc` agrees with `Real.sinhc`. -/
@[simp]
theorem sinhc_ofReal (x : ℝ) : sinhc (x : ℂ) = (Real.sinhc x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinhc_of_ne_zero (ofReal_ne_zero.mpr hx), Real.sinhc_of_ne_zero hx]
    push_cast
    rfl

/-- Wick-rotation identity `Complex.sinhc z = PaperLib.Complex.sinc (z * Complex.I)`. -/
theorem sinhc_eq_sinc_mul_I (z : ℂ) : sinhc z = PaperLib.Complex.sinc (z * Complex.I) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hzI : z * I ≠ 0 := mul_ne_zero hz I_ne_zero
    rw [sinhc_of_ne_zero hz, PaperLib.Complex.sinc_of_ne_zero hzI, sin_mul_I,
      mul_div_mul_right _ _ I_ne_zero]

/-- Wick-rotation identity `PaperLib.Complex.sinc z = Complex.sinhc (z * Complex.I)`. -/
theorem sinc_eq_sinhc_mul_I (z : ℂ) : PaperLib.Complex.sinc z = sinhc (z * Complex.I) := by
  rw [sinhc_eq_sinc_mul_I, mul_assoc, I_mul_I, mul_neg_one, PaperLib.Complex.sinc_neg]

/-! ### Global Maclaurin series and entireness -/

/-- Global Maclaurin series expansion of `Complex.sinhc`:
`∑' n, z ^ (2 * n) / (2 * n + 1)! = Complex.sinhc z`. -/
theorem hasSum_sinhc (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ)) (sinhc z) := by
  rw [sinhc_eq_sinc_mul_I]
  refine (PaperLib.Complex.hasSum_sinc (z * I)).congr_fun fun n ↦ ?_
  rw [mul_pow, pow_mul I 2 n, I_sq, ← mul_assoc, mul_comm ((-1 : ℂ) ^ n) (z ^ (2 * n)),
    mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]

private noncomputable def sinhcCoeff : ℕ → ℂ :=
  fun m ↦ if Even m then 1 / (Nat.factorial (m + 1) : ℂ) else 0

private lemma hasFPowerSeriesOnBall_sinhc :
    HasFPowerSeriesOnBall sinhc (FormalMultilinearSeries.ofScalars ℂ sinhcCoeff) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ sinhcCoeff
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (Real.summable_pow_div_factorial r).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, sinhcCoeff]
    split_ifs
    · have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ m)
      rw [norm_div, norm_one, Complex.norm_natCast, one_div]
      calc (Nat.factorial (m + 1) : ℝ)⁻¹ * (r : ℝ) ^ m
          ≤ (Nat.factorial m : ℝ)⁻¹ * (r : ℝ) ^ m := by gcongr
        _ = (r : ℝ) ^ m / Nat.factorial m := by ring
    · simp only [norm_zero, zero_mul]
      positivity
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := mul_right_injective₀ two_ne_zero
  have hsum_coeff : HasSum (fun m : ℕ ↦ sinhcCoeff m * y ^ m) (sinhc y) := by
    refine (hinj.hasSum_iff (f := fun m : ℕ ↦ sinhcCoeff m * y ^ m)
      fun m hm ↦ ?_).mp ?_
    · have hodd : ¬ Even m := by
        rintro ⟨k, rfl⟩
        exact hm ⟨k, by ring⟩
      simp [sinhcCoeff, hodd]
    · refine (hasSum_sinhc y).congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, sinhcCoeff, even_two.mul_right, ↓reduceIte]
      ring
  refine hsum_coeff.congr_fun fun m ↦ ?_
  simp [mul_comm]

/-- `Complex.sinhc` is complex analytic at every point of `ℂ`. -/
@[fun_prop]
theorem analyticAt_sinhc (z : ℂ) : AnalyticAt ℂ sinhc z :=
  hasFPowerSeriesOnBall_sinhc.analyticAt_of_mem (by simp)

/-- `Complex.sinhc` is complex differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_sinhc : Differentiable ℂ sinhc :=
  fun z ↦ (analyticAt_sinhc z).differentiableAt

/-- `Complex.sinhc` is continuous on all of `ℂ`. -/
@[fun_prop]
theorem continuous_sinhc : Continuous sinhc :=
  differentiable_sinhc.continuous

/-! ### Exact Maclaurin derivatives at zero -/

private lemma iteratedDeriv_sinhc_zero (n : ℕ) :
    iteratedDeriv n sinhc 0 = (Nat.factorial n : ℂ) * sinhcCoeff n := by
  have h := hasFPowerSeriesOnBall_sinhc.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := 0) (by simp) n
  rw [h, tsum_eq_single n fun k hk ↦ ?_]
  · simp [Nat.descFactorial_self]
  · rcases hk.lt_or_gt with hk | hk
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hk)]

/-- Exact even-order Maclaurin derivatives of `Complex.sinhc` at `0`:
`iteratedDeriv (2 * k) Complex.sinhc 0 = 1 / (2 * k + 1)`. -/
theorem iteratedDeriv_even_sinhc_zero (k : ℕ) :
    iteratedDeriv (2 * k) sinhc 0 = 1 / (2 * k + 1 : ℂ) := by
  rw [iteratedDeriv_sinhc_zero]
  simp only [sinhcCoeff, even_two.mul_right, ↓reduceIte, Nat.factorial_succ]
  have hpos : (Nat.factorial (2 * k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hpos]

/-- Exact odd-order Maclaurin derivatives of `Complex.sinhc` at `0` vanish. -/
theorem iteratedDeriv_odd_sinhc_zero (k : ℕ) :
    iteratedDeriv (2 * k + 1) sinhc 0 = 0 := by
  rw [iteratedDeriv_sinhc_zero]
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  simp [sinhcCoeff, hodd]

/-! ### Concrete values and zeros -/

/-- Off-origin growth bound: `1 < ‖Complex.sinhc 1‖`. -/
theorem one_lt_norm_sinhc_one : 1 < ‖sinhc 1‖ := by
  rw [sinhc_eq_sinc_mul_I, one_mul]
  exact PaperLib.Complex.one_lt_norm_sinc_I

/-- Imaginary-axis zero evaluation: `Complex.sinhc (π * I) = 0`. -/
theorem sinhc_pi_mul_I_eq_zero : sinhc ((Real.pi : ℂ) * Complex.I) = 0 := by
  rw [sinhc_eq_sinc_mul_I, mul_assoc, I_mul_I, mul_neg_one, PaperLib.Complex.sinc_neg,
    PaperLib.Complex.sinc_ofReal, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div,
    Complex.ofReal_zero]

end Complex
