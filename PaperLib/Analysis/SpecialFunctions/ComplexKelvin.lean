module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Complex Kelvin Functions `ber` and `bei`

This module defines the complex-order Kelvin functions `Complex.kelvinBer` and `Complex.kelvinBei`
via the modified Bessel function `Complex.besselI` along the rays `z * exp (±π i / 4)`,
establishes their Euler-style combining formulas with `Complex.besselI` and (for positive real
arguments) `Complex.besselJ`, evaluates them at the origin, proves real-axis reality,
entireness, symmetry, and explicit derivatives for integer orders, and derives the coupled
Kelvin differential equations.

## Main declarations

* `Complex.kelvinBer`, `Complex.kelvinBer_def`, `Complex.kelvinBei`, `Complex.kelvinBei_def`.
* `Complex.kelvinBer_add_I_mul_kelvinBei`, `Complex.kelvinBer_sub_I_mul_kelvinBei`,
  `Complex.kelvinBer_zero_arg`, `Complex.kelvinBei_zero_arg`,
  `Complex.kelvinBer_add_I_mul_kelvinBei_eq_besselJ_of_pos`.
* `Complex.analyticAt_kelvinBer_int`, `Complex.analyticAt_kelvinBei_int`,
  `Complex.differentiable_kelvinBer_int`, `Complex.differentiable_kelvinBei_int`,
  `Complex.kelvinBer_int_neg_arg`, `Complex.kelvinBei_int_neg_arg`,
  `Complex.kelvinBer_int_conj_ofReal`, `Complex.kelvinBei_int_conj_ofReal`,
  `Complex.kelvinBer_int_ofReal_im`, `Complex.kelvinBei_int_ofReal_im`.
* `Complex.hasDerivAt_kelvinBer_int`, `Complex.hasDerivAt_kelvinBei_int`,
  `Complex.hasDerivAt_kelvinBer`, `Complex.hasDerivAt_kelvinBei`,
  `Complex.kelvinBer_ode_int`, `Complex.kelvinBei_ode_int`,
  `Complex.kelvinBer_ode`, `Complex.kelvinBei_ode`.
-/

public section

noncomputable section

namespace Complex

private def kelvinRayPos : ℂ := exp (Real.pi * I / 4)

private def kelvinRayNeg : ℂ := exp (-Real.pi * I / 4)

private lemma kelvinRayPos_sq : kelvinRayPos ^ 2 = I := by
  rw [kelvinRayPos, ← exp_nat_mul,
    show (2 : ℕ) * (Real.pi * I / 4) = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I]
  simp

private lemma kelvinRayNeg_sq : kelvinRayNeg ^ 2 = -I := by
  rw [kelvinRayNeg, ← exp_nat_mul,
    show (2 : ℕ) * (-Real.pi * I / 4) = (-(Real.pi / 2 : ℂ)) * I by push_cast; ring,
    exp_mul_I]
  simp [Complex.cos_neg, Complex.sin_neg]

private lemma star_kelvinRayPos : star kelvinRayPos = kelvinRayNeg := by
  rw [kelvinRayPos, kelvinRayNeg, star_def, ← exp_conj]
  congr 1
  simp [mul_comm, neg_div, map_ofNat]

private lemma star_kelvinRayNeg : star kelvinRayNeg = kelvinRayPos := by
  rw [← star_kelvinRayPos, star_star]

/-- Complex-order Kelvin function `ber_ν(z)`, defined analytically by
`(exp (ν π i / 2) I_ν(z exp (π i / 4)) + exp (-ν π i / 2) I_ν(z exp (-π i / 4))) / 2`. -/
@[pp_nodot]
def kelvinBer (ν z : ℂ) : ℂ :=
  (exp (ν * Real.pi * I / 2) * besselI ν (z * exp (Real.pi * I / 4)) +
    exp (-ν * Real.pi * I / 2) * besselI ν (z * exp (-Real.pi * I / 4))) / 2

/-- Unfolding formula for `Complex.kelvinBer`. -/
theorem kelvinBer_def (ν z : ℂ) :
    kelvinBer ν z =
      (exp (ν * Real.pi * I / 2) * besselI ν (z * exp (Real.pi * I / 4)) +
        exp (-ν * Real.pi * I / 2) * besselI ν (z * exp (-Real.pi * I / 4))) / 2 := by
  rfl

/-- Complex-order Kelvin function `bei_ν(z)`, defined analytically by
`(exp (ν π i / 2) I_ν(z exp (π i / 4)) - exp (-ν π i / 2) I_ν(z exp (-π i / 4))) / (2i)`. -/
@[pp_nodot]
def kelvinBei (ν z : ℂ) : ℂ :=
  (exp (ν * Real.pi * I / 2) * besselI ν (z * exp (Real.pi * I / 4)) -
    exp (-ν * Real.pi * I / 2) * besselI ν (z * exp (-Real.pi * I / 4))) / (2 * I)

/-- Unfolding formula for `Complex.kelvinBei`. -/
theorem kelvinBei_def (ν z : ℂ) :
    kelvinBei ν z =
      (exp (ν * Real.pi * I / 2) * besselI ν (z * exp (Real.pi * I / 4)) -
        exp (-ν * Real.pi * I / 2) * besselI ν (z * exp (-Real.pi * I / 4))) / (2 * I) := by
  rfl

/-- Combining identity `ber_ν(z) + i bei_ν(z) = exp (ν π i / 2) I_ν(z exp (π i / 4))`. -/
theorem kelvinBer_add_I_mul_kelvinBei (ν z : ℂ) :
    kelvinBer ν z + I * kelvinBei ν z =
      exp (ν * Real.pi * I / 2) * besselI ν (z * exp (Real.pi * I / 4)) := by
  rw [kelvinBer_def, kelvinBei_def]
  field_simp [I_ne_zero]
  ring

/-- Conjugate combining identity `ber_ν(z) - i bei_ν(z) = exp (-ν π i / 2) I_ν(z exp (-π i / 4))`.
-/
theorem kelvinBer_sub_I_mul_kelvinBei (ν z : ℂ) :
    kelvinBer ν z - I * kelvinBei ν z =
      exp (-ν * Real.pi * I / 2) * besselI ν (z * exp (-Real.pi * I / 4)) := by
  rw [kelvinBer_def, kelvinBei_def]
  field_simp [I_ne_zero]
  ring

/-- Origin value `Complex.kelvinBer ν 0 = if ν = 0 then 1 else 0`. -/
@[simp, grind =]
theorem kelvinBer_zero_arg (ν : ℂ) : kelvinBer ν 0 = if ν = 0 then 1 else 0 := by
  rw [kelvinBer_def, zero_mul, zero_mul, besselI_zero]
  split_ifs with h
  · simp [h]
  · ring

/-- Origin value `Complex.kelvinBei ν 0 = 0`. -/
@[simp, grind =]
theorem kelvinBei_zero_arg (ν : ℂ) : kelvinBei ν 0 = 0 := by
  rw [kelvinBei_def, zero_mul, zero_mul, besselI_zero]
  split_ifs with h
  · simp [h]
  · simp

private lemma cpow_of_exp_mul_I {a : ℝ} (ha : 0 < a) {θ : ℝ}
    (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (ν : ℂ) :
    ((a : ℂ) * exp ((θ : ℂ) * I)) ^ ν = (a : ℂ) ^ ν * exp (ν * (θ : ℂ) * I) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hprod0 : (a : ℂ) * exp ((θ : ℂ) * I) ≠ 0 := mul_ne_zero ha0 (exp_ne_zero _)
  have hhexp : (a : ℂ) * exp ((θ : ℂ) * I) = exp ((Real.log a : ℂ) + (θ : ℂ) * I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log ha]
  have him : ((Real.log a : ℂ) + (θ : ℂ) * I).im = θ := by simp
  have hlog : log ((a : ℂ) * exp ((θ : ℂ) * I)) = (Real.log a : ℂ) + (θ : ℂ) * I := by
    rw [hhexp, log_exp (by rwa [him]) (by rwa [him])]
  rw [cpow_def_of_ne_zero hprod0, cpow_def_of_ne_zero ha0, hlog, ← ofReal_log ha.le, ← exp_add]
  congr 1; ring

/-- For positive real `r`, `ber_ν(r) + i bei_ν(r) = J_ν(r exp (3 π i / 4))`. -/
theorem kelvinBer_add_I_mul_kelvinBei_eq_besselJ_of_pos (ν : ℂ) {r : ℝ} (hr : 0 < r) :
    kelvinBer ν (r : ℂ) + I * kelvinBei ν (r : ℂ) =
      besselJ ν ((r : ℂ) * exp (3 * Real.pi * I / 4)) := by
  rw [kelvinBer_add_I_mul_kelvinBei, besselI_def, besselJ_def]
  dsimp only
  have hr2 : 0 < r / 2 := half_pos hr
  have hmul_c : (r : ℂ) * exp (Real.pi * I / 4) / 2 =
      ((r / 2 : ℝ) : ℂ) * exp (((Real.pi / 4 : ℝ) : ℂ) * I) := by
    rw [show ((Real.pi / 4 : ℝ) : ℂ) * I = Real.pi * I / 4 by push_cast; ring]
    push_cast; ring
  have hmul_j : (r : ℂ) * exp (3 * Real.pi * I / 4) / 2 =
      ((r / 2 : ℝ) : ℂ) * exp (((3 * Real.pi / 4 : ℝ) : ℂ) * I) := by
    rw [show ((3 * Real.pi / 4 : ℝ) : ℂ) * I = 3 * Real.pi * I / 4 by push_cast; ring]
    push_cast; ring
  have hcp1 : (((r : ℂ) * exp (Real.pi * I / 4)) / 2) ^ ν =
      ((r / 2 : ℝ) : ℂ) ^ ν * exp (ν * ((Real.pi / 4 : ℝ) : ℂ) * I) := by
    rw [hmul_c]
    exact cpow_of_exp_mul_I hr2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ν
  have hcp2 : (((r : ℂ) * exp (3 * Real.pi * I / 4)) / 2) ^ ν =
      ((r / 2 : ℝ) : ℂ) ^ ν * exp (ν * ((3 * Real.pi / 4 : ℝ) : ℂ) * I) := by
    rw [hmul_j]
    exact cpow_of_exp_mul_I hr2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ν
  have hsq : (((r : ℂ) * exp (Real.pi * I / 4)) / 2) ^ 2 =
      -(((r : ℂ) * exp (3 * Real.pi * I / 4)) / 2) ^ 2 := by
    have hpi : exp (3 * Real.pi * I / 4) ^ 2 = -exp (Real.pi * I / 4) ^ 2 := by
      rw [← exp_nat_mul, ← exp_nat_mul,
        show (2 : ℕ) * (3 * Real.pi * I / 4) =
          (2 : ℕ) * (Real.pi * I / 4) + Real.pi * I by push_cast; ring,
        exp_add, exp_pi_mul_I]
      ring
    calc (((r : ℂ) * exp (Real.pi * I / 4)) / 2) ^ 2
        = ((r : ℂ) / 2) ^ 2 * exp (Real.pi * I / 4) ^ 2 := by ring
      _ = -(((r : ℂ) / 2) ^ 2 * exp (3 * Real.pi * I / 4) ^ 2) := by rw [hpi]; ring
      _ = -(((r : ℂ) * exp (3 * Real.pi * I / 4)) / 2) ^ 2 := by ring
  rw [hcp1, hcp2, hsq, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_comm (exp (ν * Real.pi * I / 2)) _, mul_assoc]
  congr 1
  rw [← exp_add]
  congr 1; push_cast; ring

/-- For integer order `n : ℤ`, `Complex.kelvinBer n` is complex analytic at every `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_kelvinBer_int (n : ℤ) (z : ℂ) : AnalyticAt ℂ (kelvinBer n) z := by
  have hfun : kelvinBer n = fun w : ℂ ↦
      (exp ((n : ℂ) * Real.pi * I / 2) * besselI n (w * exp (Real.pi * I / 4)) +
        exp (-(n : ℂ) * Real.pi * I / 2) * besselI n (w * exp (-Real.pi * I / 4))) / 2 :=
    funext fun w ↦ kelvinBer_def n w
  rw [hfun]
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ besselI n (w * exp (Real.pi * I / 4))) z :=
    (analyticAt_besselI_int n _).comp (analyticAt_id.mul analyticAt_const)
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ besselI n (w * exp (-Real.pi * I / 4))) z :=
    (analyticAt_besselI_int n _).comp (analyticAt_id.mul analyticAt_const)
  exact ((analyticAt_const.mul h1).add (analyticAt_const.mul h2)).div analyticAt_const
    two_ne_zero

/-- For integer order `n : ℤ`, `Complex.kelvinBei n` is complex analytic at every `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_kelvinBei_int (n : ℤ) (z : ℂ) : AnalyticAt ℂ (kelvinBei n) z := by
  have hfun : kelvinBei n = fun w : ℂ ↦
      (exp ((n : ℂ) * Real.pi * I / 2) * besselI n (w * exp (Real.pi * I / 4)) -
        exp (-(n : ℂ) * Real.pi * I / 2) * besselI n (w * exp (-Real.pi * I / 4))) /
        (2 * I) :=
    funext fun w ↦ kelvinBei_def n w
  rw [hfun]
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ besselI n (w * exp (Real.pi * I / 4))) z :=
    (analyticAt_besselI_int n _).comp (analyticAt_id.mul analyticAt_const)
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ besselI n (w * exp (-Real.pi * I / 4))) z :=
    (analyticAt_besselI_int n _).comp (analyticAt_id.mul analyticAt_const)
  exact ((analyticAt_const.mul h1).sub (analyticAt_const.mul h2)).div analyticAt_const
    (mul_ne_zero two_ne_zero I_ne_zero)

/-- For integer order `n : ℤ`, `Complex.kelvinBer n` is complex-differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_kelvinBer_int (n : ℤ) : Differentiable ℂ (kelvinBer n) :=
  fun z ↦ (analyticAt_kelvinBer_int n z).differentiableAt

/-- For integer order `n : ℤ`, `Complex.kelvinBei n` is complex-differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_kelvinBei_int (n : ℤ) : Differentiable ℂ (kelvinBei n) :=
  fun z ↦ (analyticAt_kelvinBei_int n z).differentiableAt

/-- Integer-order parity `ber_n(-z) = (-1)^n ber_n(z)`. -/
theorem kelvinBer_int_neg_arg (n : ℤ) (z : ℂ) :
    kelvinBer n (-z) = (-1 : ℂ) ^ n * kelvinBer n z := by
  rw [kelvinBer_def, kelvinBer_def,
    show (-z) * exp (Real.pi * I / 4) = -(z * exp (Real.pi * I / 4)) by ring,
    show (-z) * exp (-Real.pi * I / 4) = -(z * exp (-Real.pi * I / 4)) by ring,
    besselI_int_neg, besselI_int_neg]
  ring

/-- Integer-order parity `bei_n(-z) = (-1)^n bei_n(z)`. -/
theorem kelvinBei_int_neg_arg (n : ℤ) (z : ℂ) :
    kelvinBei n (-z) = (-1 : ℂ) ^ n * kelvinBei n z := by
  rw [kelvinBei_def, kelvinBei_def,
    show (-z) * exp (Real.pi * I / 4) = -(z * exp (Real.pi * I / 4)) by ring,
    show (-z) * exp (-Real.pi * I / 4) = -(z * exp (-Real.pi * I / 4)) by ring,
    besselI_int_neg, besselI_int_neg]
  ring

private lemma star_besselI_int (n : ℤ) (z : ℂ) : star (besselI n z) = besselI n (star z) := by
  wlog! hn : 0 ≤ n
  · rw [← besselI_neg_int n z, ← besselI_neg_int n (star z), ← Int.cast_neg]
    exact this (-n) z (by omega)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h1 := (hasSum_besselI_natCast m z).star
  have h2 := hasSum_besselI_natCast m (star z)
  have heq : (fun j : ℕ ↦
        star ((z / 2) ^ (2 * j + m) / (↑j.factorial * ↑(j + m).factorial))) =
      fun j : ℕ ↦ (star z / 2) ^ (2 * j + m) / (↑j.factorial * ↑(j + m).factorial) := by
    ext j
    simp [star_div₀, star_mul']
  rw [heq] at h1
  rw [Int.cast_natCast]
  exact h1.unique h2

private lemma star_kelvinExp (n : ℤ) :
    star (exp ((n : ℂ) * Real.pi * I / 2)) = exp (-(n : ℂ) * Real.pi * I / 2) := by
  rw [star_def, ← exp_conj]
  congr 1
  simp [mul_comm, neg_div, map_ofNat]

private lemma star_kelvinExp_neg (n : ℤ) :
    star (exp (-(n : ℂ) * Real.pi * I / 2)) = exp ((n : ℂ) * Real.pi * I / 2) := by
  rw [← star_kelvinExp, star_star]

/-- Schwarz reflection along the real axis for integer-order `Complex.kelvinBer n`:
`conj (ber_n x) = ber_n x`. -/
theorem kelvinBer_int_conj_ofReal (n : ℤ) (x : ℝ) :
    star (kelvinBer n (x : ℂ)) = kelvinBer n (x : ℂ) := by
  rw [kelvinBer_def]
  simp only [star_div₀, star_add, star_mul', star_kelvinExp, star_kelvinExp_neg,
    star_besselI_int, star_ofNat]
  have hstar_x : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  have he1 : star (exp (Real.pi * I / 4)) = exp (-Real.pi * I / 4) := star_kelvinRayPos
  have he2 : star (exp (-Real.pi * I / 4)) = exp (Real.pi * I / 4) := star_kelvinRayNeg
  rw [hstar_x, he1, he2, add_comm]

/-- Schwarz reflection along the real axis for integer-order `Complex.kelvinBei n`:
`conj (bei_n x) = bei_n x`. -/
theorem kelvinBei_int_conj_ofReal (n : ℤ) (x : ℝ) :
    star (kelvinBei n (x : ℂ)) = kelvinBei n (x : ℂ) := by
  rw [kelvinBei_def]
  simp only [star_div₀, star_sub, star_mul', star_kelvinExp, star_kelvinExp_neg,
    star_besselI_int, star_ofNat]
  have hstar_x : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  have he1 : star (exp (Real.pi * I / 4)) = exp (-Real.pi * I / 4) := star_kelvinRayPos
  have he2 : star (exp (-Real.pi * I / 4)) = exp (Real.pi * I / 4) := star_kelvinRayNeg
  have hstar_I : star I = -I := Complex.conj_I
  rw [hstar_x, he1, he2, hstar_I, show (2 : ℂ) * -I = -(2 * I) by ring, div_neg]
  ring

/-- Along the real axis, `Complex.kelvinBer n x` is real (`im = 0`) for every integer `n : ℤ`. -/
@[simp, grind =]
theorem kelvinBer_int_ofReal_im (n : ℤ) (x : ℝ) : (kelvinBer n (x : ℂ)).im = 0 := by
  have h := congrArg Complex.im (kelvinBer_int_conj_ofReal n x)
  simp only [star_def, conj_im] at h
  linarith

/-- Along the real axis, `Complex.kelvinBei n x` is real (`im = 0`) for every integer `n : ℤ`. -/
@[simp, grind =]
theorem kelvinBei_int_ofReal_im (n : ℤ) (x : ℝ) : (kelvinBei n (x : ℂ)).im = 0 := by
  have h := congrArg Complex.im (kelvinBei_int_conj_ofReal n x)
  simp only [star_def, conj_im] at h
  linarith

/-- Derivative of `Complex.kelvinBer n` for integer order `n : ℤ` on all of `ℂ`. -/
theorem hasDerivAt_kelvinBer_int (n : ℤ) (z : ℂ) :
    HasDerivAt (kelvinBer n)
      ((exp ((n : ℂ) * Real.pi * I / 2) * exp (Real.pi * I / 4) *
          ((besselI ((n : ℂ) - 1) (z * exp (Real.pi * I / 4)) +
            besselI ((n : ℂ) + 1) (z * exp (Real.pi * I / 4))) / 2) +
        exp (-(n : ℂ) * Real.pi * I / 2) * exp (-Real.pi * I / 4) *
          ((besselI ((n : ℂ) - 1) (z * exp (-Real.pi * I / 4)) +
            besselI ((n : ℂ) + 1) (z * exp (-Real.pi * I / 4))) / 2)) / 2) z := by
  have hfun : kelvinBer n = fun w : ℂ ↦
      (exp ((n : ℂ) * Real.pi * I / 2) * besselI n (w * exp (Real.pi * I / 4)) +
        exp (-(n : ℂ) * Real.pi * I / 2) * besselI n (w * exp (-Real.pi * I / 4))) / 2 :=
    funext fun w ↦ kelvinBer_def n w
  rw [hfun]
  have h1 := ((hasDerivAt_besselI_int n (z * exp (Real.pi * I / 4))).comp z
    ((hasDerivAt_id' z).mul_const (exp (Real.pi * I / 4)))).const_mul
    (exp ((n : ℂ) * Real.pi * I / 2))
  have h2 := ((hasDerivAt_besselI_int n (z * exp (-Real.pi * I / 4))).comp z
    ((hasDerivAt_id' z).mul_const (exp (-Real.pi * I / 4)))).const_mul
    (exp (-(n : ℂ) * Real.pi * I / 2))
  refine ((h1.add h2).div_const 2).congr_deriv ?_
  ring

/-- Derivative of `Complex.kelvinBei n` for integer order `n : ℤ` on all of `ℂ`. -/
theorem hasDerivAt_kelvinBei_int (n : ℤ) (z : ℂ) :
    HasDerivAt (kelvinBei n)
      ((exp ((n : ℂ) * Real.pi * I / 2) * exp (Real.pi * I / 4) *
          ((besselI ((n : ℂ) - 1) (z * exp (Real.pi * I / 4)) +
            besselI ((n : ℂ) + 1) (z * exp (Real.pi * I / 4))) / 2) -
        exp (-(n : ℂ) * Real.pi * I / 2) * exp (-Real.pi * I / 4) *
          ((besselI ((n : ℂ) - 1) (z * exp (-Real.pi * I / 4)) +
            besselI ((n : ℂ) + 1) (z * exp (-Real.pi * I / 4))) / 2)) / (2 * I)) z := by
  have hfun : kelvinBei n = fun w : ℂ ↦
      (exp ((n : ℂ) * Real.pi * I / 2) * besselI n (w * exp (Real.pi * I / 4)) -
        exp (-(n : ℂ) * Real.pi * I / 2) * besselI n (w * exp (-Real.pi * I / 4))) /
        (2 * I) :=
    funext fun w ↦ kelvinBei_def n w
  rw [hfun]
  have h1 := ((hasDerivAt_besselI_int n (z * exp (Real.pi * I / 4))).comp z
    ((hasDerivAt_id' z).mul_const (exp (Real.pi * I / 4)))).const_mul
    (exp ((n : ℂ) * Real.pi * I / 2))
  have h2 := ((hasDerivAt_besselI_int n (z * exp (-Real.pi * I / 4))).comp z
    ((hasDerivAt_id' z).mul_const (exp (-Real.pi * I / 4)))).const_mul
    (exp (-(n : ℂ) * Real.pi * I / 2))
  refine ((h1.sub h2).div_const (2 * I)).congr_deriv ?_
  ring

/-- Derivative of `Complex.kelvinBer ν` whenever `z * exp (±π i / 4) ∈ Complex.slitPlane`. -/
theorem hasDerivAt_kelvinBer (ν : ℂ) {z : ℂ}
    (hp : z * exp (Real.pi * I / 4) ∈ slitPlane)
    (hm : z * exp (-Real.pi * I / 4) ∈ slitPlane) :
    HasDerivAt (kelvinBer ν)
      ((exp (ν * Real.pi * I / 2) * exp (Real.pi * I / 4) *
          ((besselI (ν - 1) (z * exp (Real.pi * I / 4)) +
            besselI (ν + 1) (z * exp (Real.pi * I / 4))) / 2) +
        exp (-ν * Real.pi * I / 2) * exp (-Real.pi * I / 4) *
          ((besselI (ν - 1) (z * exp (-Real.pi * I / 4)) +
            besselI (ν + 1) (z * exp (-Real.pi * I / 4))) / 2)) / 2) z := by
  have hfun : kelvinBer ν = fun w : ℂ ↦
      (exp (ν * Real.pi * I / 2) * besselI ν (w * exp (Real.pi * I / 4)) +
        exp (-ν * Real.pi * I / 2) * besselI ν (w * exp (-Real.pi * I / 4))) / 2 :=
    funext fun w ↦ kelvinBer_def ν w
  rw [hfun]
  have h1 := ((hasDerivAt_besselI_div ν hp).comp z
    ((hasDerivAt_id' z).mul_const (exp (Real.pi * I / 4)))).const_mul
    (exp (ν * Real.pi * I / 2))
  have h2 := ((hasDerivAt_besselI_div ν hm).comp z
    ((hasDerivAt_id' z).mul_const (exp (-Real.pi * I / 4)))).const_mul
    (exp (-ν * Real.pi * I / 2))
  refine ((h1.add h2).div_const 2).congr_deriv ?_
  ring

/-- Derivative of `Complex.kelvinBei ν` whenever `z * exp (±π i / 4) ∈ Complex.slitPlane`. -/
theorem hasDerivAt_kelvinBei (ν : ℂ) {z : ℂ}
    (hp : z * exp (Real.pi * I / 4) ∈ slitPlane)
    (hm : z * exp (-Real.pi * I / 4) ∈ slitPlane) :
    HasDerivAt (kelvinBei ν)
      ((exp (ν * Real.pi * I / 2) * exp (Real.pi * I / 4) *
          ((besselI (ν - 1) (z * exp (Real.pi * I / 4)) +
            besselI (ν + 1) (z * exp (Real.pi * I / 4))) / 2) -
        exp (-ν * Real.pi * I / 2) * exp (-Real.pi * I / 4) *
          ((besselI (ν - 1) (z * exp (-Real.pi * I / 4)) +
            besselI (ν + 1) (z * exp (-Real.pi * I / 4))) / 2)) / (2 * I)) z := by
  have hfun : kelvinBei ν = fun w : ℂ ↦
      (exp (ν * Real.pi * I / 2) * besselI ν (w * exp (Real.pi * I / 4)) -
        exp (-ν * Real.pi * I / 2) * besselI ν (w * exp (-Real.pi * I / 4))) / (2 * I) :=
    funext fun w ↦ kelvinBei_def ν w
  rw [hfun]
  have h1 := ((hasDerivAt_besselI_div ν hp).comp z
    ((hasDerivAt_id' z).mul_const (exp (Real.pi * I / 4)))).const_mul
    (exp (ν * Real.pi * I / 2))
  have h2 := ((hasDerivAt_besselI_div ν hm).comp z
    ((hasDerivAt_id' z).mul_const (exp (-Real.pi * I / 4)))).const_mul
    (exp (-ν * Real.pi * I / 2))
  refine ((h1.sub h2).div_const (2 * I)).congr_deriv ?_
  ring

private lemma ray_besselI_int_ode (n : ℤ) (C r c z : ℂ) (hr : r ^ 2 = c)
    (f : ℂ → ℂ) (hf : f = fun w ↦ C * besselI n (w * r)) :
    z ^ 2 * deriv (deriv f) z + z * deriv f z - (c * z ^ 2 + (n : ℂ) ^ 2) * f z = 0 := by
  subst hf
  have hdiff : Differentiable ℂ (besselI n) := differentiable_besselI_int n
  have hdiff' : Differentiable ℂ (deriv (besselI n)) :=
    fun w ↦ (analyticAt_besselI_int n w).deriv.differentiableAt
  have hd1 : ∀ w, deriv (fun u ↦ C * besselI n (u * r)) w =
      C * (r * deriv (besselI n) (w * r)) := fun w ↦ by
    have h := ((hdiff (w * r)).hasDerivAt.comp w ((hasDerivAt_id' w).mul_const r)).const_mul C
    have hd : deriv (fun u ↦ C * besselI n (u * r)) w =
        C * (deriv (besselI n) (w * r) * (1 * r)) := h.deriv
    rw [hd]
    ring
  have hd2 : deriv (deriv (fun u ↦ C * besselI n (u * r))) z =
      C * (r ^ 2 * deriv (deriv (besselI n)) (z * r)) := by
    rw [show deriv (fun u ↦ C * besselI n (u * r)) =
        fun w ↦ C * (r * deriv (besselI n) (w * r)) from funext hd1]
    have h := (((hdiff' (z * r)).hasDerivAt.comp z
      ((hasDerivAt_id' z).mul_const r)).const_mul r).const_mul C
    have hd : deriv (fun w ↦ C * (r * deriv (besselI n) (w * r))) z =
        C * (r * (deriv (deriv (besselI n)) (z * r) * (1 * r))) := h.deriv
    rw [hd]
    ring
  have hb := sq_mul_deriv_deriv_besselI_int_sub n (z * r)
  have hsq : (z * r) ^ 2 = c * z ^ 2 := by rw [mul_pow, hr]; ring
  rw [hd1 z, hd2]
  dsimp only
  rw [← hsq]
  linear_combination C * hb

private lemma ray_besselI_ode (ν C r c z : ℂ) (hr : r ^ 2 = c) (hz : z * r ∈ slitPlane)
    (f : ℂ → ℂ) (hf : f = fun w ↦ C * besselI ν (w * r)) :
    z ^ 2 * deriv (deriv f) z + z * deriv f z - (c * z ^ 2 + ν ^ 2) * f z = 0 := by
  subst hf
  have hopen : ∀ᶠ w in nhds z, w * r ∈ slitPlane :=
    (isOpen_slitPlane.preimage (continuous_id.mul continuous_const)).eventually_mem hz
  have hd1 : deriv (fun u ↦ C * besselI ν (u * r)) =ᶠ[nhds z]
      fun w ↦ C * (r * deriv (besselI ν) (w * r)) :=
    hopen.mono fun w hw ↦ by
      have hdw : DifferentiableAt ℂ (besselI ν) (w * r) :=
        (analyticAt_besselI ν hw).differentiableAt
      have h := (hdw.hasDerivAt.comp w ((hasDerivAt_id' w).mul_const r)).const_mul C
      have hd : deriv (fun u ↦ C * besselI ν (u * r)) w =
          C * (deriv (besselI ν) (w * r) * (1 * r)) := h.deriv
      rw [hd]
      ring
  have hd2 : deriv (deriv (fun u ↦ C * besselI ν (u * r))) z =
      C * (r ^ 2 * deriv (deriv (besselI ν)) (z * r)) := by
    rw [hd1.deriv_eq]
    have hdw' : DifferentiableAt ℂ (deriv (besselI ν)) (z * r) :=
      (analyticAt_besselI ν hz).deriv.differentiableAt
    have h := (((hdw'.hasDerivAt.comp z
      ((hasDerivAt_id' z).mul_const r)).const_mul r).const_mul C)
    have hd : deriv (fun w ↦ C * (r * deriv (besselI ν) (w * r))) z =
        C * (r * (deriv (deriv (besselI ν)) (z * r) * (1 * r))) := h.deriv
    rw [hd]
    ring
  have hb := sq_mul_deriv_deriv_besselI_sub ν hz
  have hsq : (z * r) ^ 2 = c * z ^ 2 := by rw [mul_pow, hr]; ring
  rw [hd2, hd1.eq_of_nhds]
  dsimp only
  rw [← hsq]
  linear_combination C * hb

/-- Coupled Kelvin differential equation for `ber_n` (`n : ℤ`) on all of `ℂ`:
`z^2 ber_n''(z) + z ber_n'(z) - n^2 ber_n(z) + z^2 bei_n(z) = 0`. -/
theorem kelvinBer_ode_int (n : ℤ) (z : ℂ) :
    z ^ 2 * deriv (deriv (kelvinBer n)) z + z * deriv (kelvinBer n) z -
      (n : ℂ) ^ 2 * kelvinBer n z + z ^ 2 * kelvinBei n z = 0 := by
  let f : ℂ → ℂ := fun w ↦ exp ((n : ℂ) * Real.pi * I / 2) * besselI n (w * kelvinRayPos)
  let g : ℂ → ℂ := fun w ↦ exp (-(n : ℂ) * Real.pi * I / 2) * besselI n (w * kelvinRayNeg)
  have hf_ode := ray_besselI_int_ode n (exp ((n : ℂ) * Real.pi * I / 2))
    kelvinRayPos I z kelvinRayPos_sq f rfl
  have hg_ode := ray_besselI_int_ode n (exp (-(n : ℂ) * Real.pi * I / 2))
    kelvinRayNeg (-I) z kelvinRayNeg_sq g rfl
  have hmp : ∀ w, AnalyticAt ℂ (fun u : ℂ ↦ u * kelvinRayPos) w :=
    fun _ ↦ analyticAt_id.mul analyticAt_const
  have hmm : ∀ w, AnalyticAt ℂ (fun u : ℂ ↦ u * kelvinRayNeg) w :=
    fun _ ↦ analyticAt_id.mul analyticAt_const
  have hf_an : ∀ w, AnalyticAt ℂ f w := fun w ↦ analyticAt_const.mul
    ((analyticAt_besselI_int n (w * kelvinRayPos)).comp (f := fun u : ℂ ↦ u * kelvinRayPos)
      (hmp w))
  have hg_an : ∀ w, AnalyticAt ℂ g w := fun w ↦ analyticAt_const.mul
    ((analyticAt_besselI_int n (w * kelvinRayNeg)).comp (f := fun u : ℂ ↦ u * kelvinRayNeg)
      (hmm w))
  have hber : kelvinBer n = fun w ↦ (f w + g w) / 2 := funext fun w ↦ kelvinBer_def n w
  have hbei0 : kelvinBei n z = (f z - g z) / (2 * I) := kelvinBei_def n z
  have hbei : kelvinBei n z = -I * (f z - g z) / 2 := by
    rw [hbei0, div_eq_mul_inv, mul_inv, inv_I]
    ring
  have hfun1 : deriv (kelvinBer n) = fun w ↦ (deriv f w + deriv g w) / 2 := by
    ext w
    rw [hber]
    exact (((hf_an w).differentiableAt.hasDerivAt.add
      (hg_an w).differentiableAt.hasDerivAt).div_const 2).deriv
  have hd1 : deriv (kelvinBer n) z = (deriv f z + deriv g z) / 2 := congrFun hfun1 z
  have hd2 : deriv (deriv (kelvinBer n)) z = (deriv (deriv f) z + deriv (deriv g) z) / 2 := by
    rw [hfun1]
    exact (((hf_an z).deriv.differentiableAt.hasDerivAt.add
      (hg_an z).deriv.differentiableAt.hasDerivAt).div_const 2).deriv
  rw [hd1, hd2, hber, hbei]
  dsimp only
  linear_combination (1 / 2 : ℂ) * hf_ode + (1 / 2 : ℂ) * hg_ode

/-- Coupled Kelvin differential equation for `bei_n` (`n : ℤ`) on all of `ℂ`:
`z^2 bei_n''(z) + z bei_n'(z) - n^2 bei_n(z) - z^2 ber_n(z) = 0`. -/
theorem kelvinBei_ode_int (n : ℤ) (z : ℂ) :
    z ^ 2 * deriv (deriv (kelvinBei n)) z + z * deriv (kelvinBei n) z -
      (n : ℂ) ^ 2 * kelvinBei n z - z ^ 2 * kelvinBer n z = 0 := by
  let f : ℂ → ℂ := fun w ↦ exp ((n : ℂ) * Real.pi * I / 2) * besselI n (w * kelvinRayPos)
  have hcomb_ode := ray_besselI_int_ode n (exp ((n : ℂ) * Real.pi * I / 2))
    kelvinRayPos I z kelvinRayPos_sq f rfl
  have hf_rel : f z = kelvinBer n z + I * kelvinBei n z :=
    (kelvinBer_add_I_mul_kelvinBei (n : ℂ) z).symm
  have hf_fun : f = fun w ↦ kelvinBer n w + I * kelvinBei n w :=
    funext fun w ↦ (kelvinBer_add_I_mul_kelvinBei (n : ℂ) w).symm
  have hfun1 : deriv f = fun w ↦ deriv (kelvinBer n) w + I * deriv (kelvinBei n) w := by
    ext w
    rw [hf_fun]
    exact ((differentiable_kelvinBer_int n w).hasDerivAt.add
      ((differentiable_kelvinBei_int n w).hasDerivAt.const_mul I)).deriv
  have hd1f : deriv f z = deriv (kelvinBer n) z + I * deriv (kelvinBei n) z := congrFun hfun1 z
  have hd2f : deriv (deriv f) z =
      deriv (deriv (kelvinBer n)) z + I * deriv (deriv (kelvinBei n)) z := by
    rw [hfun1]
    exact ((analyticAt_kelvinBer_int n z).deriv.differentiableAt.hasDerivAt.add
      ((analyticAt_kelvinBei_int n z).deriv.differentiableAt.hasDerivAt.const_mul I)).deriv
  rw [hd1f, hd2f, hf_rel] at hcomb_ode
  have h0 := kelvinBer_ode_int n z
  apply mul_left_cancel₀ I_ne_zero
  have h1 : (1 : ℂ) + I ^ 2 = 0 := by rw [I_sq]; ring
  rw [mul_zero]
  linear_combination hcomb_ode - h0 + (z ^ 2 * kelvinBei n z) * h1

/-- Coupled Kelvin differential equation for `ber_ν` when `z * exp (±π i / 4) ∈ slitPlane`:
`z^2 ber_ν''(z) + z ber_ν'(z) - ν^2 ber_ν(z) + z^2 bei_ν(z) = 0`. -/
theorem kelvinBer_ode (ν : ℂ) {z : ℂ}
    (hp : z * exp (Real.pi * I / 4) ∈ slitPlane)
    (hm : z * exp (-Real.pi * I / 4) ∈ slitPlane) :
    z ^ 2 * deriv (deriv (kelvinBer ν)) z + z * deriv (kelvinBer ν) z -
      ν ^ 2 * kelvinBer ν z + z ^ 2 * kelvinBei ν z = 0 := by
  let f : ℂ → ℂ := fun w ↦ exp (ν * Real.pi * I / 2) * besselI ν (w * kelvinRayPos)
  let g : ℂ → ℂ := fun w ↦ exp (-ν * Real.pi * I / 2) * besselI ν (w * kelvinRayNeg)
  have hf_ode := ray_besselI_ode ν (exp (ν * Real.pi * I / 2))
    kelvinRayPos I z kelvinRayPos_sq hp f rfl
  have hg_ode := ray_besselI_ode ν (exp (-ν * Real.pi * I / 2))
    kelvinRayNeg (-I) z kelvinRayNeg_sq hm g rfl
  have hmp : AnalyticAt ℂ (fun u : ℂ ↦ u * kelvinRayPos) z := analyticAt_id.mul analyticAt_const
  have hmm : AnalyticAt ℂ (fun u : ℂ ↦ u * kelvinRayNeg) z := analyticAt_id.mul analyticAt_const
  have hf_an : AnalyticAt ℂ f z := analyticAt_const.mul
    ((analyticAt_besselI ν hp).comp (f := fun u : ℂ ↦ u * kelvinRayPos) hmp)
  have hg_an : AnalyticAt ℂ g z := analyticAt_const.mul
    ((analyticAt_besselI ν hm).comp (f := fun u : ℂ ↦ u * kelvinRayNeg) hmm)
  have hber : kelvinBer ν = fun w ↦ (f w + g w) / 2 := funext fun w ↦ kelvinBer_def ν w
  have hbei0 : kelvinBei ν z = (f z - g z) / (2 * I) := kelvinBei_def ν z
  have hbei : kelvinBei ν z = -I * (f z - g z) / 2 := by
    rw [hbei0, div_eq_mul_inv, mul_inv, inv_I]
    ring
  have h1ev : deriv (kelvinBer ν) =ᶠ[nhds z] fun w ↦ (deriv f w + deriv g w) / 2 := by
    have hfa : ∀ᶠ w in nhds z, DifferentiableAt ℂ f w :=
      hf_an.eventually_analyticAt.mono fun w hw ↦ hw.differentiableAt
    have hga : ∀ᶠ w in nhds z, DifferentiableAt ℂ g w :=
      hg_an.eventually_analyticAt.mono fun w hw ↦ hw.differentiableAt
    exact (hfa.and hga).mono fun w ⟨hw1, hw2⟩ ↦ by
      rw [hber]
      exact ((hw1.hasDerivAt.add hw2.hasDerivAt).div_const 2).deriv
  have hd1 : deriv (kelvinBer ν) z = (deriv f z + deriv g z) / 2 := h1ev.eq_of_nhds
  have hd2 : deriv (deriv (kelvinBer ν)) z = (deriv (deriv f) z + deriv (deriv g) z) / 2 := by
    rw [h1ev.deriv_eq]
    exact ((hf_an.deriv.differentiableAt.hasDerivAt.add
      hg_an.deriv.differentiableAt.hasDerivAt).div_const 2).deriv
  rw [hd1, hd2, hber, hbei]
  dsimp only
  linear_combination (1 / 2 : ℂ) * hf_ode + (1 / 2 : ℂ) * hg_ode

/-- Coupled Kelvin differential equation for `bei_ν` when `z * exp (±π i / 4) ∈ slitPlane`:
`z^2 bei_ν''(z) + z bei_ν'(z) - ν^2 bei_ν(z) - z^2 ber_ν(z) = 0`. -/
theorem kelvinBei_ode (ν : ℂ) {z : ℂ}
    (hp : z * exp (Real.pi * I / 4) ∈ slitPlane)
    (hm : z * exp (-Real.pi * I / 4) ∈ slitPlane) :
    z ^ 2 * deriv (deriv (kelvinBei ν)) z + z * deriv (kelvinBei ν) z -
      ν ^ 2 * kelvinBei ν z - z ^ 2 * kelvinBer ν z = 0 := by
  let f : ℂ → ℂ := fun w ↦ exp (ν * Real.pi * I / 2) * besselI ν (w * kelvinRayPos)
  have hf_ode := ray_besselI_ode ν (exp (ν * Real.pi * I / 2))
    kelvinRayPos I z kelvinRayPos_sq hp f rfl
  have hmp : AnalyticAt ℂ (fun u : ℂ ↦ u * kelvinRayPos) z := analyticAt_id.mul analyticAt_const
  have hmm : AnalyticAt ℂ (fun u : ℂ ↦ u * kelvinRayNeg) z := analyticAt_id.mul analyticAt_const
  have hp_an : AnalyticAt ℂ
      (fun w ↦ exp (ν * Real.pi * I / 2) * besselI ν (w * kelvinRayPos)) z :=
    analyticAt_const.mul ((analyticAt_besselI ν hp).comp (f := fun u : ℂ ↦ u * kelvinRayPos) hmp)
  have hm_an : AnalyticAt ℂ
      (fun w ↦ exp (-ν * Real.pi * I / 2) * besselI ν (w * kelvinRayNeg)) z :=
    analyticAt_const.mul ((analyticAt_besselI ν hm).comp (f := fun u : ℂ ↦ u * kelvinRayNeg) hmm)
  have hber_an : AnalyticAt ℂ (kelvinBer ν) z := by
    have hfun : kelvinBer ν = fun w ↦
        (exp (ν * Real.pi * I / 2) * besselI ν (w * kelvinRayPos) +
          exp (-ν * Real.pi * I / 2) * besselI ν (w * kelvinRayNeg)) / 2 :=
      funext fun w ↦ kelvinBer_def ν w
    rw [hfun]
    exact (hp_an.add hm_an).div_const
  have hbei_an : AnalyticAt ℂ (kelvinBei ν) z := by
    have hfun : kelvinBei ν = fun w ↦
        (exp (ν * Real.pi * I / 2) * besselI ν (w * kelvinRayPos) -
          exp (-ν * Real.pi * I / 2) * besselI ν (w * kelvinRayNeg)) / (2 * I) :=
      funext fun w ↦ kelvinBei_def ν w
    rw [hfun]
    exact (hp_an.sub hm_an).div_const
  have hf_fun : f = fun w ↦ kelvinBer ν w + I * kelvinBei ν w :=
    funext fun w ↦ (kelvinBer_add_I_mul_kelvinBei ν w).symm
  have h1ev : deriv f =ᶠ[nhds z] fun w ↦ deriv (kelvinBer ν) w + I * deriv (kelvinBei ν) w :=
    (hber_an.eventually_analyticAt.and hbei_an.eventually_analyticAt).mono fun w ⟨hb1, hb2⟩ ↦ by
      rw [hf_fun]
      exact (hb1.differentiableAt.hasDerivAt.add
        (hb2.differentiableAt.hasDerivAt.const_mul I)).deriv
  have hd1 : deriv f z = deriv (kelvinBer ν) z + I * deriv (kelvinBei ν) z := h1ev.eq_of_nhds
  have hd2 : deriv (deriv f) z =
      deriv (deriv (kelvinBer ν)) z + I * deriv (deriv (kelvinBei ν)) z := by
    rw [h1ev.deriv_eq]
    exact (hber_an.deriv.differentiableAt.hasDerivAt.add
      (hbei_an.deriv.differentiableAt.hasDerivAt.const_mul I)).deriv
  have hrel : f z = kelvinBer ν z + I * kelvinBei ν z :=
    (kelvinBer_add_I_mul_kelvinBei ν z).symm
  rw [hd1, hd2, hrel] at hf_ode
  have h0 := kelvinBer_ode ν hp hm
  apply mul_left_cancel₀ I_ne_zero
  have h1 : (1 : ℂ) + I ^ 2 = 0 := by rw [I_sq]; ring
  rw [mul_zero]
  linear_combination hf_ode - h0 + (z ^ 2 * kelvinBei ν z) * h1

end Complex

end
