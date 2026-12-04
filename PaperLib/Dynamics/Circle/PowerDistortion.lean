/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Piecewise Power-Law Distortion, Rational Cross-Ratio Optimization, and Recurrence Weights

This module develops rational cross-ratio optimization identities, symmetric hyperbolic-addition
and quadratic root bounds, the radical cross-ratio contraction map `h_s(z)`, and two-exponent
recurrence weights `W'(x, y, ℓ₁, ℓ₂)` with their exponent monotonicity and explicit numerical
contraction bounds at `ℓ₁ = ℓ₂ = 2`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.Circle.radicalContraction`: the radical cross-ratio contraction function
  `h_s(z) = √(s * z) / (1 + √(1 - s * z))`.
- `PaperLib.Dynamics.Circle.recurrenceWeight`: the two-exponent recurrence weight
  `W'(x, y, ℓ₁, ℓ₂)` for piecewise power-law distortion estimates.
- `PaperLib.Dynamics.Circle.recurrenceWeightAtTwo`: the specialized recurrence weight
  `W'_2(x, y) = (1 / (1 + √(1 - x))) * (1 / (1 - y))` at `ℓ₁ = ℓ₂ = 2`.

## Main results

- `PaperLib.Dynamics.Circle.cross_ratio_factor_sub_sq_eq`,
  `PaperLib.Dynamics.Circle.sq_sqrt_add_div_one_add_sqrt_mul_le_cross_ratio_factor`,
  `PaperLib.Dynamics.Circle.sq_sqrt_add_div_one_add_sqrt_mul_eq_cross_ratio_factor`,
  `PaperLib.Dynamics.Circle.left_le_add_div_one_add_mul`,
  `PaperLib.Dynamics.Circle.right_le_add_div_one_add_mul`,
  `PaperLib.Dynamics.Circle.two_mul_min_div_one_add_sq_le`,
  `PaperLib.Dynamics.Circle.le_sqrt_div_one_add_sqrt_one_sub_of_sq_two_mul_div_le`: rational
  cross-ratio optimization in a scale parameter `γ > 0`, symmetric hyperbolic-addition bounds, and
  quadratic root bounds.
- `PaperLib.Dynamics.Circle.radicalContraction_lt_self_of_mul_sq_lt`,
  `PaperLib.Dynamics.Circle.one_add_sq_sq_lt_four_mul`,
  `PaperLib.Dynamics.Circle.radicalContraction_lt_self`,
  `PaperLib.Dynamics.Circle.radicalContraction_one_lt_self`,
  `PaperLib.Dynamics.Circle.lt_44_of_add_div_one_add_mul_le_sqrt_three_tenths`: strict contraction
  of `h_s(z)` on `[3 / 10, 1)` and the hyperbolic-addition dichotomy bound.
- `PaperLib.Dynamics.Circle.recurrenceWeight_two_two`,
  `PaperLib.Dynamics.Circle.recurrenceWeight_eq_prod_three_factors`,
  `PaperLib.Dynamics.Circle.recurrenceWeight_pos`,
  `PaperLib.Dynamics.Circle.mul_rpow_two_mul_antitone_on_Ici_one`,
  `PaperLib.Dynamics.Circle.recurrenceWeight_mono_ell1`,
  `PaperLib.Dynamics.Circle.recurrenceWeight_mono_ell2`,
  `PaperLib.Dynamics.Circle.recurrenceWeight_le_recurrenceWeightAtTwo`,
  `PaperLib.Dynamics.Circle.recurrenceWeightAtTwo_mono`,
  `PaperLib.Dynamics.Circle.recurrenceWeightAtTwo_55_16_lt`,
  `PaperLib.Dynamics.Circle.recurrenceWeightAtTwo_30_44_lt`,
  `PaperLib.Dynamics.Circle.recurrenceWeightAtTwo_prod_55_16_lt`: positivity, three-factor
  decomposition, exponent monotonicity, and explicit numerical contraction bounds for the
  recurrence weight.

## References

- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) **25**, Springer-Verlag, Berlin, 1993, ISBN 978-3-540-56412-6,
  doi:10.1007/978-3-642-78043-1, Chapters I and IV.
- G. Świątek, *Rational rotation numbers for maps of the circle*, Comm. Math. Phys. **119**
  (1988), no. 1, 109–128.
-/

public section

namespace PaperLib.Dynamics.Circle

section RationalCrossRatioOptimization

/-- Exact algebraic factorization underlying rational cross-ratio optimization in `γ`:
`(u ^ 2 + v ^ 2 * γ) * (1 + γ) * (1 + u * v) ^ 2 - (1 + v ^ 2 * γ) * (u ^ 2 + γ) * (u + v) ^ 2
  = (1 - u ^ 2) * (1 - v ^ 2) * (u - v * γ) ^ 2`. -/
theorem cross_ratio_factor_sub_sq_eq (u v γ : ℝ) :
    (u ^ 2 + v ^ 2 * γ) * (1 + γ) * (1 + u * v) ^ 2 -
      (1 + v ^ 2 * γ) * (u ^ 2 + γ) * (u + v) ^ 2 =
      (1 - u ^ 2) * (1 - v ^ 2) * (u - v * γ) ^ 2 := by
  ring

/-- Rational cross-ratio optimization lower bound: for `a, b ∈ [0, 1]` and `0 < γ`,
`((√a + √b) / (1 + √(a * b))) ^ 2 ≤ ((a + b * γ) * (1 + γ)) / ((1 + b * γ) * (a + γ))`. -/
theorem sq_sqrt_add_div_one_add_sqrt_mul_le_cross_ratio_factor {a b γ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hγ : 0 < γ) :
    ((Real.sqrt a + Real.sqrt b) / (1 + Real.sqrt (a * b))) ^ 2 ≤
      ((a + b * γ) * (1 + γ)) / ((1 + b * γ) * (a + γ)) := by
  set u := Real.sqrt a
  set v := Real.sqrt b
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha0
  have hv2 : v ^ 2 = b := Real.sq_sqrt hb0
  have huv : Real.sqrt (a * b) = u * v := Real.sqrt_mul ha0 b
  have hden1 : 0 < 1 + u * v := by positivity
  have hden2 : 0 < (1 + b * γ) * (a + γ) := by positivity
  rw [huv, div_pow, div_le_div_iff₀ (pow_pos hden1 2) hden2]
  have hid := cross_ratio_factor_sub_sq_eq u v γ
  rw [hu2, hv2] at hid
  have hnonneg : 0 ≤ (1 - a) * (1 - b) * (u - v * γ) ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)) (sq_nonneg _)
  linarith

/-- At the critical parameter `γ = √(a / b)` (`0 < a`, `0 < b`), the rational cross-ratio
expression attains `((√a + √b) / (1 + √(a * b))) ^ 2` with equality. -/
theorem sq_sqrt_add_div_one_add_sqrt_mul_eq_cross_ratio_factor {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ((a + b * Real.sqrt (a / b)) * (1 + Real.sqrt (a / b))) /
      ((1 + b * Real.sqrt (a / b)) * (a + Real.sqrt (a / b))) =
      ((Real.sqrt a + Real.sqrt b) / (1 + Real.sqrt (a * b))) ^ 2 := by
  set u := Real.sqrt a
  set v := Real.sqrt b
  set γ := Real.sqrt (a / b)
  have hu2 : u ^ 2 = a := Real.sq_sqrt ha.le
  have hv2 : v ^ 2 = b := Real.sq_sqrt hb.le
  have huv : Real.sqrt (a * b) = u * v := Real.sqrt_mul ha.le b
  have hγ_eq : v * γ = u := by
    dsimp only [v, γ, u]
    rw [← Real.sqrt_mul hb.le, mul_div_cancel₀ _ hb.ne']
  have hden1 : (1 + u * v) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  have hden2 : (1 + b * γ) * (a + γ) ≠ 0 := by positivity
  rw [huv, div_pow, div_eq_div_iff hden2 hden1]
  have hid := cross_ratio_factor_sub_sq_eq u v γ
  rw [hu2, hv2, hγ_eq, sub_self, zero_pow two_ne_zero, mul_zero] at hid
  linarith

/-- For `s ∈ [0, 1]` and `0 ≤ t`, `s ≤ (s + t) / (1 + s * t)`. -/
theorem left_le_add_div_one_add_mul {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    s ≤ (s + t) / (1 + s * t) := by
  have hden : 0 < 1 + s * t := by positivity
  rw [le_div_iff₀ hden]
  have hnonneg : 0 ≤ t * (1 - s) * (1 + s) :=
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hs1)) (by linarith)
  linarith

/-- For `0 ≤ s` and `t ∈ [0, 1]`, `t ≤ (s + t) / (1 + s * t)`. -/
theorem right_le_add_div_one_add_mul {s t : ℝ} (hs : 0 ≤ s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ (s + t) / (1 + s * t) := by
  rw [add_comm s t, mul_comm s t]
  exact left_le_add_div_one_add_mul ht0 ht1 hs

/-- For `s, t ∈ [0, 1]`, `2 * min s t / (1 + (min s t) ^ 2) ≤ (s + t) / (1 + s * t)`. -/
theorem two_mul_min_div_one_add_sq_le {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 * min s t) / (1 + (min s t) ^ 2) ≤ (s + t) / (1 + s * t) := by
  set m := min s t
  have hms : m ≤ s := min_le_left s t
  have hmt : m ≤ t := min_le_right s t
  have hden1 : 0 < 1 + m ^ 2 := by positivity
  have hden2 : 0 < 1 + s * t := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : 0 ≤ 1 - m * t := by nlinarith
  have h2 : 0 ≤ 1 - m * s := by nlinarith
  have h3 : 0 ≤ (s - m) * (1 - m * t) + (t - m) * (1 - m * s) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hms) h1) (mul_nonneg (sub_nonneg.mpr hmt) h2)
  linarith

/-- Quadratic root bound: for `y ∈ [0, 1]` and `w ≤ 1`, if `(2 * y / (1 + y ^ 2)) ^ 2 ≤ w`, then
`y ≤ √w / (1 + √(1 - w))`. -/
theorem le_sqrt_div_one_add_sqrt_one_sub_of_sq_two_mul_div_le {y w : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hw1 : w ≤ 1)
    (h : (2 * y / (1 + y ^ 2)) ^ 2 ≤ w) :
    y ≤ Real.sqrt w / (1 + Real.sqrt (1 - w)) := by
  have hden_y : 0 < 1 + y ^ 2 := by positivity
  have h_nonneg : 0 ≤ 2 * y / (1 + y ^ 2) := div_nonneg (by linarith) hden_y.le
  have hsqrt : 2 * y / (1 + y ^ 2) ≤ Real.sqrt w := by
    have h1 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq h_nonneg] at h1
  have hmul : 2 * y ≤ Real.sqrt w * (1 + y ^ 2) := (div_le_iff₀ hden_y).mp hsqrt
  have h1y_sq : (1 - y ^ 2) ^ 2 = (1 + y ^ 2) ^ 2 - (2 * y) ^ 2 := by ring
  have h_sub_sq : ((1 + y ^ 2) * Real.sqrt (1 - w)) ^ 2 ≤ (1 - y ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hw1), h1y_sq]
    have h3 : (2 * y) ^ 2 / (1 + y ^ 2) ^ 2 ≤ w := by rwa [div_pow] at h
    have h2 : (2 * y) ^ 2 ≤ w * (1 + y ^ 2) ^ 2 := (div_le_iff₀ (pow_pos hden_y 2)).mp h3
    linarith
  have h1y_nonneg : 0 ≤ 1 - y ^ 2 := by nlinarith
  have h_sub_sqrt : (1 + y ^ 2) * Real.sqrt (1 - w) ≤ 1 - y ^ 2 := by
    have h1 := Real.sqrt_le_sqrt h_sub_sq
    rwa [Real.sqrt_sq (mul_nonneg hden_y.le (Real.sqrt_nonneg _)), Real.sqrt_sq h1y_nonneg] at h1
  have hden_w : 0 < 1 + Real.sqrt (1 - w) := by positivity
  rw [le_div_iff₀ hden_w]
  nlinarith

/-- The radical cross-ratio contraction function `h_s(z) = √(s * z) / (1 + √(1 - s * z))` on `ℝ`,
well-defined with nonnegative radicands whenever `0 ≤ s * z ≤ 1`. -/
noncomputable def radicalContraction (s z : ℝ) : ℝ :=
  Real.sqrt (s * z) / (1 + Real.sqrt (1 - s * z))

/-- Pointwise formula for the radical cross-ratio contraction `radicalContraction s z`. -/
@[grind =]
theorem radicalContraction_apply (s z : ℝ) :
    radicalContraction s z = Real.sqrt (s * z) / (1 + Real.sqrt (1 - s * z)) := by
  rfl

/-- For `0 ≤ s * z ≤ 1`, the radical contraction value `radicalContraction s z` is nonnegative. -/
theorem radicalContraction_nonneg {s z : ℝ} (hsz0 : 0 ≤ s * z) (hsz1 : s * z ≤ 1) :
    0 ≤ radicalContraction s z := by
  rw [radicalContraction_apply, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact div_nonneg (Real.rpow_nonneg hsz0 _)
    (add_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hsz1) _))

/-- Evaluation of `radicalContraction s z` at `s = 0`. -/
@[simp, grind =]
theorem radicalContraction_zero_left (z : ℝ) : radicalContraction 0 z = 0 := by
  simp [radicalContraction_apply]

/-- Evaluation of `radicalContraction s z` at `z = 0`. -/
@[simp, grind =]
theorem radicalContraction_zero_right (s : ℝ) : radicalContraction s 0 = 0 := by
  simp [radicalContraction_apply]

/-- Exact criterion for `h_s(z) < z`: for `0 ≤ s`, `0 < z`, and `s * z ≤ 1`, if
`s * (1 + z ^ 2) ^ 2 < 4 * z`, then `radicalContraction s z < z`. -/
theorem radicalContraction_lt_self_of_mul_sq_lt {s z : ℝ}
    (hs0 : 0 ≤ s) (hz : 0 < z) (hsz : s * z ≤ 1) (hcond : s * (1 + z ^ 2) ^ 2 < 4 * z) :
    radicalContraction s z < z := by
  rw [radicalContraction_apply, div_lt_iff₀ (by positivity)]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - s * z) := Real.sqrt_nonneg _
  by_cases hcmp : Real.sqrt (s * z) < z
  · nlinarith
  · push Not at hcmp
    have hsub_nonneg : 0 ≤ Real.sqrt (s * z) - z := sub_nonneg.mpr hcmp
    have hsz_pos : 0 < s * z := Real.sqrt_pos.mp (lt_of_lt_of_le hz hcmp)
    have hs_pos : 0 < s := pos_of_mul_pos_left hsz_pos hz.le
    have h_poly : (s * z + s * z ^ 3) ^ 2 < (2 * z * Real.sqrt (s * z)) ^ 2 := by
      have h_lhs : (s * z + s * z ^ 3) ^ 2 = s * z ^ 2 * (s * (1 + z ^ 2) ^ 2) := by ring
      have h_rhs : (2 * z * Real.sqrt (s * z)) ^ 2 = s * z ^ 2 * (4 * z) := by
        calc (2 * z * Real.sqrt (s * z)) ^ 2
          _ = 4 * z ^ 2 * (Real.sqrt (s * z)) ^ 2 := by ring
          _ = 4 * z ^ 2 * (s * z) := by rw [Real.sq_sqrt (mul_nonneg hs0 hz.le)]
          _ = s * z ^ 2 * (4 * z) := by ring
      rw [h_lhs, h_rhs]
      exact mul_lt_mul_of_pos_left hcond (by positivity)
    have h_lt : s * z + s * z ^ 3 < 2 * z * Real.sqrt (s * z) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) h_poly
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    have h_sq_lt : (Real.sqrt (s * z) - z) ^ 2 < (z * Real.sqrt (1 - s * z)) ^ 2 := by
      have h_lhs_sq : (Real.sqrt (s * z) - z) ^ 2 =
          s * z - 2 * z * Real.sqrt (s * z) + z ^ 2 := by
        calc (Real.sqrt (s * z) - z) ^ 2
          _ = (Real.sqrt (s * z)) ^ 2 - 2 * z * Real.sqrt (s * z) + z ^ 2 := by ring
          _ = s * z - 2 * z * Real.sqrt (s * z) + z ^ 2 := by
            rw [Real.sq_sqrt (mul_nonneg hs0 hz.le)]
      have h_rhs_sq : (z * Real.sqrt (1 - s * z)) ^ 2 = z ^ 2 - s * z ^ 3 := by
        calc (z * Real.sqrt (1 - s * z)) ^ 2
          _ = z ^ 2 * (Real.sqrt (1 - s * z)) ^ 2 := by ring
          _ = z ^ 2 * (1 - s * z) := by rw [Real.sq_sqrt (sub_nonneg.mpr hsz)]
          _ = z ^ 2 - s * z ^ 3 := by ring
      linarith
    have h_sqrt_lt : Real.sqrt (s * z) - z < z * Real.sqrt (1 - s * z) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) h_sq_lt
      have hz_rhs : 0 ≤ z * Real.sqrt (1 - s * z) := mul_nonneg hz.le hsqrt_nonneg
      rwa [Real.sqrt_sq hsub_nonneg, Real.sqrt_sq hz_rhs] at h1
    linarith

/-- Strict quartic inequality `(1 + z ^ 2) ^ 2 < 4 * z` for `z ∈ [3 / 10, 1)`. -/
theorem one_add_sq_sq_lt_four_mul {z : ℝ} (hz_low : 3 / 10 ≤ z) (hz_top : z < 1) :
    (1 + z ^ 2) ^ 2 < 4 * z := by
  have hfact : 4 * z - (1 + z ^ 2) ^ 2 =
      (1 - z) * ((z - 3 / 10) * (z ^ 2 + 13 / 10 * z + 339 / 100) + 17 / 1000) := by ring
  have h1 : 0 < 1 - z := sub_pos.mpr hz_top
  have h4 : 0 < (z - 3 / 10) * (z ^ 2 + 13 / 10 * z + 339 / 100) + 17 / 1000 := by positivity
  have h5 : 0 < 4 * z - (1 + z ^ 2) ^ 2 := by
    rw [hfact]
    exact mul_pos h1 h4
  linarith

/-- Strict contraction of `radicalContraction s z`: for `s ∈ [0, 1]` and `z ∈ [3 / 10, 1)`,
`radicalContraction s z < z`. -/
theorem radicalContraction_lt_self {s z : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hz_low : 3 / 10 ≤ z) (hz_top : z < 1) :
    radicalContraction s z < z := by
  have hz_pos : 0 < z := by linarith
  have hsz : s * z ≤ 1 := by nlinarith
  have hpoly : (1 + z ^ 2) ^ 2 < 4 * z := one_add_sq_sq_lt_four_mul hz_low hz_top
  have hcond : s * (1 + z ^ 2) ^ 2 < 4 * z := by
    calc s * (1 + z ^ 2) ^ 2 ≤ 1 * (1 + z ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hs1 (by positivity)
      _ < 4 * z := by linarith
  exact radicalContraction_lt_self_of_mul_sq_lt hs0 hz_pos hsz hcond

/-- Strict contraction at `s = 1`: for `z ∈ [3 / 10, 1)`, `radicalContraction 1 z < z`. -/
theorem radicalContraction_one_lt_self {z : ℝ} (hz_low : 3 / 10 ≤ z) (hz_top : z < 1) :
    radicalContraction 1 z < z :=
  radicalContraction_lt_self zero_le_one le_rfl hz_low hz_top

/-- Non-vacuity witness on `ℝ` for `radicalContraction`: `radicalContraction` attains both strictly
positive strictly contractive values and zero on `0 ≤ s * z ≤ 1`. -/
theorem exists_radicalContraction_pos_and_eq_zero :
    (∃ s z : ℝ, 0 ≤ s * z ∧ s * z ≤ 1 ∧ 0 < radicalContraction s z ∧ radicalContraction s z < z) ∧
      ∃ s z : ℝ, 0 ≤ s * z ∧ s * z ≤ 1 ∧ radicalContraction s z = 0 := by
  refine ⟨⟨1, 1 / 2, by norm_num, by norm_num, ?_,
    radicalContraction_one_lt_self (by norm_num) (by norm_num)⟩,
    ⟨0, 1 / 2, by norm_num, by norm_num, radicalContraction_zero_left (1 / 2)⟩⟩
  rw [radicalContraction_apply]
  positivity

/-- Numerical upper bound `√(3 / 10) < 548 / 1000`. -/
theorem sqrt_three_tenths_lt_548_thousandths : Real.sqrt (3 / 10) < 548 / 1000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Dichotomy bound from `(x + y) / (1 + x * y) ≤ w`: if `y ∈ [0, 1]`, `16 / 100 ≤ x`, and
`w ≤ 548 / 1000`, then `y < 44 / 100`. -/
theorem lt_44_of_add_div_one_add_mul_le {x y w : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx_low : 16 / 100 ≤ x) (hw : w ≤ 548 / 1000)
    (h : (x + y) / (1 + x * y) ≤ w) :
    y < 44 / 100 := by
  have hden : 0 < 1 + x * y := by positivity
  have hmul : x + y ≤ w * (1 + x * y) := (div_le_iff₀ hden).mp h
  have hmul2 : x + y ≤ (548 / 1000) * (1 + x * y) :=
    hmul.trans (mul_le_mul_of_nonneg_right hw hden.le)
  have hprod : 0 ≤ (x - 16 / 100) * (1 - 548 / 1000 * y) :=
    mul_nonneg (sub_nonneg.mpr hx_low) (by linarith)
  linarith

/-- Hyperbolic-addition dichotomy bound at `w = √(3 / 10)`: if `y ∈ [0, 1]`, `16 / 100 ≤ x`, and
`(x + y) / (1 + x * y) ≤ √(3 / 10)`, then `y < 44 / 100`. -/
theorem lt_44_of_add_div_one_add_mul_le_sqrt_three_tenths {x y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx_low : 16 / 100 ≤ x)
    (h : (x + y) / (1 + x * y) ≤ Real.sqrt (3 / 10)) :
    y < 44 / 100 :=
  lt_44_of_add_div_one_add_mul_le hy0 hy1 hx_low sqrt_three_tenths_lt_548_thousandths.le h

end RationalCrossRatioOptimization

section RecurrenceWeightBounds

/-- The two-exponent recurrence weight function
`W'(x, y, ℓ₁, ℓ₂) = (1 / (ℓ₁ / 2 + (ℓ₁ / 2) * √(1 - (2 * (ℓ₁ - 1) / ℓ₁) * x ^ (2 / ℓ₂)))) *
  (y ^ (4 / ℓ₁ - 2) / (1 - y ^ (2 / ℓ₁)))`, defined on `x ∈ [0, 1]`, `y ∈ (0, 1)`,
`ℓ₁ ∈ [1, 2]`, and `0 < ℓ₂`. -/
noncomputable def recurrenceWeight (x y ℓ₁ ℓ₂ : ℝ) : ℝ :=
  (1 / (ℓ₁ / 2 + (ℓ₁ / 2) * Real.sqrt (1 - (2 * (ℓ₁ - 1) / ℓ₁) * x ^ (2 / ℓ₂)))) *
    (y ^ (4 / ℓ₁ - 2) / (1 - y ^ (2 / ℓ₁)))

/-- Pointwise formula for the two-exponent recurrence weight `recurrenceWeight x y ℓ₁ ℓ₂`. -/
@[grind =]
theorem recurrenceWeight_apply (x y ℓ₁ ℓ₂ : ℝ) :
    recurrenceWeight x y ℓ₁ ℓ₂ =
      (1 / (ℓ₁ / 2 + (ℓ₁ / 2) * Real.sqrt (1 - (2 * (ℓ₁ - 1) / ℓ₁) * x ^ (2 / ℓ₂)))) *
        (y ^ (4 / ℓ₁ - 2) / (1 - y ^ (2 / ℓ₁))) := by
  rfl

/-- The specialized recurrence weight function at `ℓ₁ = ℓ₂ = 2`:
`W'_2(x, y) = (1 / (1 + √(1 - x))) * (1 / (1 - y))` for `x ≤ 1` and `y < 1`. -/
noncomputable def recurrenceWeightAtTwo (x y : ℝ) : ℝ :=
  (1 / (1 + Real.sqrt (1 - x))) * (1 / (1 - y))

/-- Pointwise formula for the specialized recurrence weight `recurrenceWeightAtTwo x y`. -/
@[grind =]
theorem recurrenceWeightAtTwo_apply (x y : ℝ) :
    recurrenceWeightAtTwo x y = (1 / (1 + Real.sqrt (1 - x))) * (1 / (1 - y)) := by
  rfl

/-- For `x ≤ 1` and `y ∈ (0, 1)`, `recurrenceWeight x y 2 2 = recurrenceWeightAtTwo x y`. -/
theorem recurrenceWeight_two_two {x y : ℝ} (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y < 1) :
    recurrenceWeight x y 2 2 = recurrenceWeightAtTwo x y := by
  rw [recurrenceWeight_apply, recurrenceWeightAtTwo_apply]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h2 : (2 * ((2 : ℝ) - 1) / 2) = 1 := by norm_num
  have h3 : (4 : ℝ) / 2 - 2 = 0 := by norm_num
  have hy_zero : y ^ ((4 : ℝ) / 2 - 2) = 1 := by
    rw [Real.rpow_def_of_pos hy0, h3, mul_zero, Real.exp_zero]
  rw [h1, h2, hy_zero, Real.rpow_one, Real.rpow_one, one_mul x]
  have hrad : 0 ≤ (1 - x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hx1) _
  have hden2 : (1 + Real.sqrt (1 - x)) * (1 - y) ≠ 0 := by
    rw [Real.sqrt_eq_rpow]
    exact mul_ne_zero (by linarith) (sub_pos.mpr hy1).ne'
  have hden1 : (1 + 1 * Real.sqrt (1 - x)) * (1 - y) ≠ 0 := by
    simpa only [one_mul] using hden2
  calc
    (1 / (1 + 1 * Real.sqrt (1 - x))) * (1 / (1 - y)) =
        (1 * 1) / ((1 + 1 * Real.sqrt (1 - x)) * (1 - y)) := div_mul_div_comm _ _ _ _
    _ = (1 * 1) / ((1 + Real.sqrt (1 - x)) * (1 - y)) :=
        (div_eq_div_iff hden1 hden2).mpr (by ring)
    _ = (1 / (1 + Real.sqrt (1 - x))) * (1 / (1 - y)) := (div_mul_div_comm _ _ _ _).symm

/-- Three-factor decomposition of `recurrenceWeight x y ℓ₁ ℓ₂` into strictly positive terms for
`x ∈ [0, 1]`, `y ∈ (0, 1)`, `ℓ₁ ∈ [1, 2]`, and `0 < ℓ₂`. -/
theorem recurrenceWeight_eq_prod_three_factors {x y ℓ₁ ℓ₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hℓ₁_low : 1 ≤ ℓ₁) (hℓ₁_top : ℓ₁ ≤ 2) (hℓ₂ : 0 < ℓ₂) :
    recurrenceWeight x y ℓ₁ ℓ₂ =
      (1 / (1 + Real.sqrt (1 - 2 * (1 - 1 / ℓ₁) * x ^ (2 / ℓ₂)))) *
        ((2 / ℓ₁) * y ^ (2 * (2 / ℓ₁))) *
        (y ^ (-2 : ℝ) / (1 - y ^ (2 / ℓ₁))) := by
  rw [recurrenceWeight_apply]
  have hℓ₁_pos : 0 < ℓ₁ := by linarith
  have hsub : 2 * (ℓ₁ - 1) / ℓ₁ = 2 * (1 - 1 / ℓ₁) := by
    rw [mul_div_assoc, sub_div, div_self hℓ₁_pos.ne']
  have hy_pow : y ^ (4 / ℓ₁ - 2) = y ^ (2 * (2 / ℓ₁)) * y ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  have hx_le_one : x ^ (2 / ℓ₂) ≤ 1 :=
    Real.rpow_le_one hx0 hx1 (div_nonneg zero_le_two hℓ₂.le)
  have hcoeff_le_one : 2 * (1 - 1 / ℓ₁) ≤ 1 := by
    have hinv : 1 / 2 ≤ 1 / ℓ₁ := one_div_le_one_div_of_le hℓ₁_pos hℓ₁_top
    linarith
  have hrad_nonneg : 0 ≤ 1 - 2 * (1 - 1 / ℓ₁) * x ^ (2 / ℓ₂) := by
    nlinarith [Real.rpow_nonneg hx0 (2 / ℓ₂)]
  have hsqrt_pos : 0 < 1 + Real.sqrt (1 - 2 * (1 - 1 / ℓ₁) * x ^ (2 / ℓ₂)) := by
    rw [Real.sqrt_eq_rpow]
    linarith [Real.rpow_nonneg hrad_nonneg (1 / 2 : ℝ)]
  have hy_sub_pos : 0 < 1 - y ^ (2 / ℓ₁) :=
    sub_pos.mpr (Real.rpow_lt_one hy0.le hy1 (div_pos zero_lt_two hℓ₁_pos))
  set s := Real.sqrt (1 - 2 * (1 - 1 / ℓ₁) * x ^ (2 / ℓ₂))
  rw [hsub, hy_pow]
  have hlhs_den : (ℓ₁ / 2 + ℓ₁ / 2 * s) * (1 - y ^ (2 / ℓ₁)) ≠ 0 := by
    have hden1 : 0 < ℓ₁ / 2 + ℓ₁ / 2 * s := by nlinarith
    exact mul_ne_zero hden1.ne' hy_sub_pos.ne'
  have hrhs_den : ((1 + s) * ℓ₁) * (1 - y ^ (2 / ℓ₁)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsqrt_pos.ne' hℓ₁_pos.ne') hy_sub_pos.ne'
  calc
    (1 / (ℓ₁ / 2 + ℓ₁ / 2 * s)) * ((y ^ (2 * (2 / ℓ₁)) * y ^ (-2 : ℝ)) / (1 - y ^ (2 / ℓ₁))) =
        (1 * (y ^ (2 * (2 / ℓ₁)) * y ^ (-2 : ℝ))) /
          ((ℓ₁ / 2 + ℓ₁ / 2 * s) * (1 - y ^ (2 / ℓ₁))) := div_mul_div_comm _ _ _ _
    _ = ((1 * (2 * y ^ (2 * (2 / ℓ₁)))) * y ^ (-2 : ℝ)) /
          (((1 + s) * ℓ₁) * (1 - y ^ (2 / ℓ₁))) :=
        (div_eq_div_iff hlhs_den hrhs_den).mpr (by ring)
    _ = ((1 * (2 * y ^ (2 * (2 / ℓ₁)))) / ((1 + s) * ℓ₁)) *
          (y ^ (-2 : ℝ) / (1 - y ^ (2 / ℓ₁))) := (div_mul_div_comm _ _ _ _).symm
    _ = (1 / (1 + s)) * ((2 / ℓ₁) * y ^ (2 * (2 / ℓ₁))) *
          (y ^ (-2 : ℝ) / (1 - y ^ (2 / ℓ₁))) := by
        congr 1
        rw [← div_mul_div_comm, ← div_mul_eq_mul_div]

/-- For `x ∈ [0, 1]`, `y ∈ (0, 1)`, `ℓ₁ ∈ [1, 2]`, and `0 < ℓ₂`, we have
`recurrenceWeight x y ℓ₁ ℓ₂ > 0`. -/
theorem recurrenceWeight_pos {x y ℓ₁ ℓ₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hℓ₁_low : 1 ≤ ℓ₁) (hℓ₁_top : ℓ₁ ≤ 2) (hℓ₂ : 0 < ℓ₂) :
    0 < recurrenceWeight x y ℓ₁ ℓ₂ := by
  rw [recurrenceWeight_eq_prod_three_factors hx0 hx1 hy0 hy1 hℓ₁_low hℓ₁_top hℓ₂]
  have hℓ₁_pos : 0 < ℓ₁ := by linarith
  have hy_sub_pos : 0 < 1 - y ^ (2 / ℓ₁) :=
    sub_pos.mpr (Real.rpow_lt_one hy0.le hy1 (div_pos zero_lt_two hℓ₁_pos))
  exact mul_pos (mul_pos (by positivity)
    (mul_pos (div_pos zero_lt_two hℓ₁_pos) (Real.rpow_pos_of_pos hy0 _)))
    (div_pos (Real.rpow_pos_of_pos hy0 _) hy_sub_pos)

/-- For `0 < y ≤ Real.exp (-1 / 2)`, the map `u ↦ u * y ^ (2 * u)` is antitone on `[1, ∞)`. -/
theorem mul_rpow_two_mul_antitone_on_Ici_one {y u v : ℝ}
    (hy0 : 0 < y) (hy_top : y ≤ Real.exp (-1 / 2)) (hu : 1 ≤ u) (huv : u ≤ v) :
    v * y ^ (2 * v) ≤ u * y ^ (2 * u) := by
  have hu_pos : 0 < u := by linarith
  have hlog : Real.log y ≤ -1 / 2 := by
    rw [← Real.log_exp (-1 / 2)]
    exact Real.log_le_log hy0 hy_top
  have hquot : v / u ≤ Real.exp (v - u) := by
    have h1 : v / u ≤ 1 + (v - u) := by
      rw [div_le_iff₀ hu_pos]
      nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (v - u)])
  have hexp_le : Real.exp ((v - u) + Real.log y * (2 * v)) ≤
      Real.exp (Real.log y * (2 * u)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc v * y ^ (2 * v)
    _ = u * (v / u) * Real.exp (Real.log y * (2 * v)) := by
      rw [mul_div_cancel₀ v hu_pos.ne', Real.rpow_def_of_pos hy0]
    _ ≤ u * Real.exp (v - u) * Real.exp (Real.log y * (2 * v)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquot hu_pos.le) (Real.exp_pos _).le
    _ = u * Real.exp ((v - u) + Real.log y * (2 * v)) := by
      rw [mul_assoc, ← Real.exp_add]
    _ ≤ u * Real.exp (Real.log y * (2 * u)) :=
      mul_le_mul_of_nonneg_left hexp_le hu_pos.le
    _ = u * y ^ (2 * u) := by rw [Real.rpow_def_of_pos hy0]

/-- Monotonicity of `recurrenceWeight x y ℓ₁ ℓ₂` in the first exponent `ℓ₁ ∈ [1, 2]` when
`x ∈ [0, 1]`, `0 < y ≤ Real.exp (-1 / 2)`, `1 ≤ a ≤ b ≤ 2`, and `0 < ℓ₂`. -/
@[gcongr]
theorem recurrenceWeight_mono_ell1 {x y a b ℓ₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy_top : y ≤ Real.exp (-1 / 2))
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2) (hℓ₂ : 0 < ℓ₂) :
    recurrenceWeight x y a ℓ₂ ≤ recurrenceWeight x y b ℓ₂ := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have ha2 : a ≤ 2 := hab.trans hb2
  have hb1 : 1 ≤ b := ha1.trans hab
  have hy_lt_one : y < 1 := lt_of_le_of_lt hy_top (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [recurrenceWeight_eq_prod_three_factors hx0 hx1 hy0 hy_lt_one ha1 ha2 hℓ₂,
    recurrenceWeight_eq_prod_three_factors hx0 hx1 hy0 hy_lt_one hb1 hb2 hℓ₂]
  have hx_pow : 0 ≤ x ^ (2 / ℓ₂) := Real.rpow_nonneg hx0 _
  have h_inv : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha_pos hab
  have h_rad : 1 - 2 * (1 - 1 / b) * x ^ (2 / ℓ₂) ≤ 1 - 2 * (1 - 1 / a) * x ^ (2 / ℓ₂) := by
    nlinarith
  have h_sqrt : Real.sqrt (1 - 2 * (1 - 1 / b) * x ^ (2 / ℓ₂)) ≤
      Real.sqrt (1 - 2 * (1 - 1 / a) * x ^ (2 / ℓ₂)) :=
    Real.sqrt_le_sqrt h_rad
  have hF1 : 1 / (1 + Real.sqrt (1 - 2 * (1 - 1 / a) * x ^ (2 / ℓ₂))) ≤
      1 / (1 + Real.sqrt (1 - 2 * (1 - 1 / b) * x ^ (2 / ℓ₂))) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hub1 : 1 ≤ 2 / b := (le_div_iff₀ hb_pos).mpr (by linarith)
  have hub_ua : 2 / b ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha_pos hab
  have hF2 : (2 / a) * y ^ (2 * (2 / a)) ≤ (2 / b) * y ^ (2 * (2 / b)) :=
    mul_rpow_two_mul_antitone_on_Ici_one hy0 hy_top hub1 hub_ua
  have hy_pow_le : y ^ (2 / a) ≤ y ^ (2 / b) :=
    Real.rpow_le_rpow_of_exponent_ge hy0 hy_lt_one.le hub_ua
  have hy_pow_lt_one : y ^ (2 / b) < 1 :=
    Real.rpow_lt_one hy0.le hy_lt_one (by positivity)
  have hF3 : y ^ (-2 : ℝ) / (1 - y ^ (2 / a)) ≤ y ^ (-2 : ℝ) / (1 - y ^ (2 / b)) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _) (by linarith) (by linarith)
  have hF12 : (1 / (1 + Real.sqrt (1 - 2 * (1 - 1 / a) * x ^ (2 / ℓ₂)))) *
      ((2 / a) * y ^ (2 * (2 / a))) ≤
      (1 / (1 + Real.sqrt (1 - 2 * (1 - 1 / b) * x ^ (2 / ℓ₂)))) *
      ((2 / b) * y ^ (2 * (2 / b))) :=
    mul_le_mul hF1 hF2 (by positivity) (by positivity)
  exact mul_le_mul hF12 hF3 (div_nonneg (by positivity) (by linarith)) (by positivity)

/-- Monotonicity of `recurrenceWeight x y ℓ₁ ℓ₂` in the second exponent `0 < ℓ₂` when
`x ∈ [0, 1]`, `y ∈ (0, 1)`, and `ℓ₁ ∈ [1, 2]`. -/
@[gcongr]
theorem recurrenceWeight_mono_ell2 {x y ℓ₁ a b : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hℓ₁_low : 1 ≤ ℓ₁) (hℓ₁_top : ℓ₁ ≤ 2) (ha : 0 < a) (hab : a ≤ b) :
    recurrenceWeight x y ℓ₁ a ≤ recurrenceWeight x y ℓ₁ b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hℓ₁_pos : 0 < ℓ₁ := by linarith
  rw [recurrenceWeight_eq_prod_three_factors hx0 hx1 hy0 hy1 hℓ₁_low hℓ₁_top ha,
    recurrenceWeight_eq_prod_three_factors hx0 hx1 hy0 hy1 hℓ₁_low hℓ₁_top hb]
  have hexp : 2 / b ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha hab
  have hx_pow : x ^ (2 / a) ≤ x ^ (2 / b) := by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hexp
  have hcoeff : 0 ≤ 2 * (1 - 1 / ℓ₁) := by
    have hinv : 1 / ℓ₁ ≤ 1 := (div_le_one hℓ₁_pos).mpr hℓ₁_low
    linarith
  have hsqrt : Real.sqrt (1 - 2 * (1 - 1 / ℓ₁) * x ^ (2 / b)) ≤
      Real.sqrt (1 - 2 * (1 - 1 / ℓ₁) * x ^ (2 / a)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h1 : 1 / (1 + Real.sqrt (1 - 2 * (1 - 1 / ℓ₁) * x ^ (2 / a))) ≤
      1 / (1 + Real.sqrt (1 - 2 * (1 - 1 / ℓ₁) * x ^ (2 / b))) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hy_pow_lt : y ^ (2 / ℓ₁) < 1 := Real.rpow_lt_one hy0.le hy1 (by positivity)
  have hF2 : 0 ≤ (2 / ℓ₁) * y ^ (2 * (2 / ℓ₁)) :=
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos hy0 _).le
  have hF3 : 0 ≤ y ^ (-2 : ℝ) / (1 - y ^ (2 / ℓ₁)) :=
    div_nonneg (Real.rpow_pos_of_pos hy0 _).le (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hF2) hF3

/-- Upper bound reducing `recurrenceWeight x y ℓ₁ ℓ₂` to `recurrenceWeightAtTwo x y` for
`x ∈ [0, 1]`, `0 < y ≤ Real.exp (-1 / 2)`, `ℓ₁ ∈ [1, 2]`, and `ℓ₂ ∈ (0, 2]`. -/
theorem recurrenceWeight_le_recurrenceWeightAtTwo {x y ℓ₁ ℓ₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy_top : y ≤ Real.exp (-1 / 2))
    (hℓ₁_low : 1 ≤ ℓ₁) (hℓ₁_top : ℓ₁ ≤ 2) (hℓ₂_pos : 0 < ℓ₂) (hℓ₂_top : ℓ₂ ≤ 2) :
    recurrenceWeight x y ℓ₁ ℓ₂ ≤ recurrenceWeightAtTwo x y := by
  have hy_lt_one : y < 1 := lt_of_le_of_lt hy_top (Real.exp_lt_one_iff.mpr (by norm_num))
  calc recurrenceWeight x y ℓ₁ ℓ₂
    _ ≤ recurrenceWeight x y 2 ℓ₂ :=
      recurrenceWeight_mono_ell1 hx0 hx1 hy0 hy_top hℓ₁_low hℓ₁_top le_rfl hℓ₂_pos
    _ ≤ recurrenceWeight x y 2 2 :=
      recurrenceWeight_mono_ell2 hx0 hx1 hy0 hy_lt_one (by norm_num) le_rfl hℓ₂_pos hℓ₂_top
    _ = recurrenceWeightAtTwo x y := recurrenceWeight_two_two hx1 hy0 hy_lt_one

/-- Numerical bound `55 / 100 < Real.exp (-1 / 2)`. -/
theorem fifty_five_hundredths_lt_exp_neg_half : (55 / 100 : ℝ) < Real.exp (-1 / 2) := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
    linarith [Real.add_one_le_exp (-1 / 4)]
  have h2 : Real.exp (-1 / 2) = Real.exp (-1 / 4) * Real.exp (-1 / 4) := by
    rw [← Real.exp_add]
    norm_num
  nlinarith

/-- Monotonicity of `recurrenceWeightAtTwo x y` in both arguments on `x₁ ≤ x₂ ≤ 1` and
`y₁ ≤ y₂ < 1`. -/
@[gcongr]
theorem recurrenceWeightAtTwo_mono {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hx2 : x₂ ≤ 1) (hy : y₁ ≤ y₂) (hy2 : y₂ < 1) :
    recurrenceWeightAtTwo x₁ y₁ ≤ recurrenceWeightAtTwo x₂ y₂ := by
  rw [recurrenceWeightAtTwo_apply, recurrenceWeightAtTwo_apply]
  have hsqrt : Real.sqrt (1 - x₂) ≤ Real.sqrt (1 - x₁) := by
    rw [Real.le_sqrt (Real.sqrt_nonneg _) (by linarith)]
    linarith [Real.sq_sqrt (sub_nonneg.mpr hx2)]
  have h1 : 1 / (1 + Real.sqrt (1 - x₁)) ≤ 1 / (1 + Real.sqrt (1 - x₂)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1 / (1 - y₁) ≤ 1 / (1 - y₂) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  exact mul_le_mul h1 h2 (div_nonneg zero_le_one (by linarith)) (by positivity)

private lemma recurrenceWeightAtTwo_lt_of_sq_lt {x y c : ℝ} (hc : 0 ≤ c)
    (hsq : c ^ 2 < 1 - x) (hy : y < 1) :
    recurrenceWeightAtTwo x y < 1 / ((1 + c) * (1 - y)) := by
  have hsqrt : c < Real.sqrt (1 - x) := (Real.lt_sqrt hc).mpr hsq
  rw [recurrenceWeightAtTwo_apply, one_div_mul_one_div]
  exact one_div_lt_one_div_of_lt (mul_pos (by linarith) (sub_pos.mpr hy))
    (mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hy))

/-- Explicit numerical contraction bound `W'_2(55 / 100, 16 / 100) < 9 / 10`. -/
theorem recurrenceWeightAtTwo_55_16_lt :
    recurrenceWeightAtTwo (55 / 100) (16 / 100) < 9 / 10 :=
  (recurrenceWeightAtTwo_lt_of_sq_lt (c := 67 / 100)
    (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- Explicit numerical contraction bound `W'_2(3 / 10, 44 / 100) < 98 / 100`. -/
theorem recurrenceWeightAtTwo_30_44_lt :
    recurrenceWeightAtTwo (3 / 10) (44 / 100) < 98 / 100 :=
  (recurrenceWeightAtTwo_lt_of_sq_lt (c := 83 / 100)
    (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- Explicit two-step numerical contraction bound
`W'_2(55 / 100, 16 / 100) * W'_2(16 / 100, 55 / 100) < 85 / 100`. -/
theorem recurrenceWeightAtTwo_prod_55_16_lt :
    recurrenceWeightAtTwo (55 / 100) (16 / 100) * recurrenceWeightAtTwo (16 / 100) (55 / 100) <
      85 / 100 := by
  refine (mul_lt_mul''
    (recurrenceWeightAtTwo_lt_of_sq_lt (c := 67 / 100)
      (by norm_num) (by norm_num) (by norm_num))
    (recurrenceWeightAtTwo_lt_of_sq_lt (c := 91 / 100)
      (by norm_num) (by norm_num) (by norm_num))
    ?_ ?_).trans (by norm_num) <;>
  · rw [recurrenceWeightAtTwo_apply]
    positivity

/-- Non-vacuity witness on `ℝ` for `recurrenceWeight`: on its valid domain `x ∈ [0, 1]`,
`y ∈ (0, 1)`, `ℓ₁ ∈ [1, 2]`, `0 < ℓ₂`, `recurrenceWeight` attains both contractive (`< 1`) and
expanding (`> 1`) values. -/
theorem exists_recurrenceWeight_lt_one_and_gt_one :
    (∃ x y ℓ₁ ℓ₂ : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 < y ∧ y < 1 ∧ 1 ≤ ℓ₁ ∧ ℓ₁ ≤ 2 ∧ 0 < ℓ₂ ∧
      recurrenceWeight x y ℓ₁ ℓ₂ < 1) ∧
    ∃ x y ℓ₁ ℓ₂ : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 < y ∧ y < 1 ∧ 1 ≤ ℓ₁ ∧ ℓ₁ ≤ 2 ∧ 0 < ℓ₂ ∧
      1 < recurrenceWeight x y ℓ₁ ℓ₂ := by
  refine ⟨⟨55 / 100, 16 / 100, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, le_rfl, by norm_num, ?_⟩,
    ⟨1, 1 / 2, 2, 2, zero_le_one, le_rfl, by norm_num, by norm_num,
      by norm_num, le_rfl, by norm_num, ?_⟩⟩
  · rw [recurrenceWeight_two_two (by norm_num) (by norm_num) (by norm_num)]
    exact recurrenceWeightAtTwo_55_16_lt.trans (by norm_num)
  · rw [recurrenceWeight_two_two le_rfl (by norm_num) (by norm_num), recurrenceWeightAtTwo_apply]
    norm_num

end RecurrenceWeightBounds

end PaperLib.Dynamics.Circle
