/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Closed-Form Moments of Quadratic Rational Functions on Symmetric Intervals

Reusable real-analysis infrastructure for the symmetric-interval rational moments
$$I_k(T, b, h) = \int_{-h/2}^{h/2} \frac{\zeta^k}{1 - T\zeta + b\zeta^2}\,d\zeta$$
across all three discriminant regimes of `Real.quadDenom T b ζ = 1 - T * ζ + b * ζ ^ 2`.

## Main declarations

* `Real.quadDenom`, `Real.quadDenom_def`, `Real.quadDenom_apply`, `Real.quadDenom_zero`,
  `Real.quadDenom_half`, `Real.quadDenom_neg_half`, `Real.quadDenom_neg`,
  `Real.continuous_quadDenom`, `Real.hasDerivAt_quadDenom`,
  `Real.quadDenom_pos_of_disc_neg`, `Real.quadDenom_ge_of_disc_neg`,
  `Real.quadDenom_ge_one_sub_of_mem_uIcc`, `Real.quadDenom_pos_of_abs_bound`,
  `Real.quadDenom_pos_of_abs_lt_one`, `Real.quadDenom_pos_of_ne_zero_on_uIcc`,
  `Real.quadDenom_pos_on_uIcc_iff_ne_zero`: denominator algebra and positivity criteria.
* `Real.quadMoment`, `Real.quadMoment_def`, `Real.quadMoment_zero_h`, `Real.quadMoment_neg_h`,
  `Real.quadMoment_neg_T`, `Real.intervalIntegrable_pow_div_quadDenom`,
  `Real.quadMoment_nonneg_of_even`: symmetric moment definition and symmetries.
* `Real.mul_quadMoment_add_two_sub`, `Real.mul_quadMoment_add_two_sub_even`,
  `Real.mul_quadMoment_add_two_sub_odd`, `Real.two_mul_b_quadMoment_one_sub`,
  `Real.quadMoment_one_eq_of_b_ne_zero`, `Real.quadMoment_two_eq_of_b_ne_zero`,
  `Real.quadMoment_three_eq_of_b_ne_zero`, `Real.quadMoment_four_eq_of_b_ne_zero`:
  universal polynomial-division recurrence, logarithmic-derivative identity, and `b ≠ 0`
  moment reductions.
* `Real.quadMoment_zero_of_disc_neg`, `Real.quadMoment_one_of_disc_neg`,
  `Real.quadMoment_two_of_disc_neg`, `Real.quadMoment_two_of_disc_neg_log`,
  `Real.quadMoment_three_of_disc_neg`, `Real.quadMoment_four_of_disc_neg`:
  Regime A (elliptic `4 * b - T ^ 2 > 0`) closed-form formulas for `k = 0, 1, 2, 3, 4`.
* `Real.quadMoment_zero_of_disc_pos`, `Real.quadMoment_zero_of_disc_pos_log`,
  `Real.quadMoment_zero_of_disc_pos_artanh`, `Real.quadMoment_one_of_disc_pos`,
  `Real.quadMoment_two_of_disc_pos`, `Real.quadMoment_three_of_disc_pos`,
  `Real.quadMoment_four_of_disc_pos`, `Real.quadMoment_zero_of_b_zero`,
  `Real.quadMoment_succ_of_b_zero`, `Real.quadMoment_one_of_b_zero`,
  `Real.quadMoment_two_of_b_zero`, `Real.quadMoment_three_of_b_zero`,
  `Real.quadMoment_four_of_b_zero`:
  Regime B (hyperbolic `T ^ 2 - 4 * b > 0`, both `b ≠ 0` and `b = 0`) closed-form formulas.
* `Real.quadMoment_even_of_zero`, `Real.quadMoment_odd_of_zero`,
  `Real.quadMoment_zero_zero_zero`, `Real.quadMoment_one_zero_zero`,
  `Real.quadMoment_two_zero_zero`, `Real.quadMoment_three_zero_zero`,
  `Real.quadMoment_four_zero_zero`, `Real.quadMoment_zero_of_disc_zero`,
  `Real.quadMoment_one_of_disc_zero`, `Real.quadMoment_two_of_disc_zero`,
  `Real.quadMoment_three_of_disc_zero`, `Real.quadMoment_four_of_disc_zero`:
  Regime C (parabolic `T ^ 2 - 4 * b = 0`, both flat `T = b = 0` and nonzero umbilic `T ≠ 0`).
* `Real.abs_quadMoment_sub_integral_pow_le`, `Real.abs_quadMoment_sub_even_le`,
  `Real.abs_quadMoment_of_odd_le`, `Real.abs_quadMoment_sub_integral_linear_le`,
  `Real.abs_quadMoment_sub_linear_even_le`, `Real.abs_quadMoment_sub_linear_odd_le`,
  `Real.abs_quadMoment_zero_sub_le`, `Real.abs_quadMoment_two_sub_le`,
  `Real.arctan_lt_id_lt_artanh`, `Real.quadMoment_two_witness_lt_arctan`,
  `Real.quadMoment_two_witness_ne_arctan`, `Real.quadMoment_four_witness_eq`,
  `Real.quadMoment_four_witness_pos`, `Real.quadMoment_four_witness_lt_inv_twentyFour`,
  `Real.quadMoment_four_witness_ne_h_cube`, `Real.quadMoment_four_witness_ne_h_cube_div_24`,
  `Real.quadMoment_four_witness_ne_truncated_closed_form`:
  Taylor remainder bounds, `arctan x < x < artanh x`, and sharpness counterexamples.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Real

/-! ### 1. Core Definitions and Denominator Criteria -/

section Core

/-- Quadratic denominator `1 - T * ζ + b * ζ ^ 2`. -/
def quadDenom (T b ζ : ℝ) : ℝ :=
  1 - T * ζ + b * ζ ^ 2

/-- Definitional unfolding of `quadDenom`. -/
theorem quadDenom_def (T b ζ : ℝ) : quadDenom T b ζ = 1 - T * ζ + b * ζ ^ 2 := by
  rw [quadDenom]

@[simp, grind =]
theorem quadDenom_apply (T b ζ : ℝ) : quadDenom T b ζ = 1 - T * ζ + b * ζ ^ 2 := by
  rw [quadDenom]

/-- Evaluation of `quadDenom` at `ζ = 0`. -/
theorem quadDenom_zero (T b : ℝ) : quadDenom T b 0 = 1 := by
  simp

/-- Evaluation of `quadDenom` at the right midpoint endpoint `h / 2`. -/
theorem quadDenom_half (T b h : ℝ) :
    quadDenom T b (h / 2) = (4 + b * h ^ 2 - 2 * h * T) / 4 := by
  simp only [quadDenom_apply]; ring

/-- Evaluation of `quadDenom` at the left midpoint endpoint `-h / 2`. -/
theorem quadDenom_neg_half (T b h : ℝ) :
    quadDenom T b (-h / 2) = (4 + b * h ^ 2 + 2 * h * T) / 4 := by
  simp only [quadDenom_apply]; ring

/-- Negating `ζ` flips the sign of `T` in `quadDenom`. -/
theorem quadDenom_neg (T b ζ : ℝ) : quadDenom T b (-ζ) = quadDenom (-T) b ζ := by
  simp only [quadDenom_apply]; ring

/-- `quadDenom T b` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_quadDenom (T b : ℝ) : Continuous (quadDenom T b) := by
  change Continuous (fun ζ ↦ 1 - T * ζ + b * ζ ^ 2)
  fun_prop

/-- Derivative of `ζ ↦ quadDenom T b ζ`. -/
theorem hasDerivAt_quadDenom (T b ζ : ℝ) : HasDerivAt (quadDenom T b) (2 * b * ζ - T) ζ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - T * x) (-T) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul T).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ ↦ b * x ^ 2) (2 * b * ζ) ζ := by
    convert ((hasDerivAt_pow 2 ζ).const_mul b) using 1; ring
  have heq : quadDenom T b = (fun x ↦ 1 - T * x) + fun x ↦ b * x ^ 2 := by
    ext x; simp [quadDenom_apply]
  rw [heq]
  convert h1.add h2 using 1; ring

/-- Completing the square for `4 * b * quadDenom T b ζ`. -/
theorem mul_quadDenom_eq_sq_add (T b ζ : ℝ) :
    4 * b * quadDenom T b ζ = (2 * b * ζ - T) ^ 2 + (4 * b - T ^ 2) := by
  simp only [quadDenom_apply]; ring

/-- In the elliptic regime `4 * b - T ^ 2 > 0`, `quadDenom T b ζ` is positive everywhere on `ℝ`. -/
theorem quadDenom_pos_of_disc_neg {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) (ζ : ℝ) :
    0 < quadDenom T b ζ := by
  have hb4 : 0 < 4 * b := by nlinarith [sq_nonneg T]
  have hmul : 0 < 4 * b * quadDenom T b ζ := by
    rw [mul_quadDenom_eq_sq_add]; nlinarith [sq_nonneg (2 * b * ζ - T)]
  exact pos_of_mul_pos_right hmul hb4.le

/-- Quantitative lower bound `(4 * b - T ^ 2) / (4 * b) ≤ quadDenom T b ζ` for `0 < b`. -/
theorem quadDenom_ge_of_disc_neg {T b : ℝ} (hb : 0 < b) (ζ : ℝ) :
    (4 * b - T ^ 2) / (4 * b) ≤ quadDenom T b ζ := by
  have hmul : 4 * b - T ^ 2 ≤ 4 * b * quadDenom T b ζ := by
    rw [mul_quadDenom_eq_sq_add]; linarith [sq_nonneg (2 * b * ζ - T)]
  exact (div_le_iff₀' (by positivity)).2 hmul

private lemma zero_mem_uIcc_half (h : ℝ) : (0 : ℝ) ∈ Set.uIcc (-h / 2) (h / 2) := by
  rcases le_total 0 h with hh | hh
  · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩

private lemma abs_le_half_abs_of_mem_uIcc {h ζ : ℝ} (hζ : ζ ∈ Set.uIcc (-h / 2) (h / 2)) :
    |ζ| ≤ |h| / 2 := by
  rw [abs_le]
  rcases le_total 0 h with hh | hh
  · rw [Set.uIcc_of_le (by linarith)] at hζ
    rw [abs_of_nonneg hh]; exact ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  · rw [Set.uIcc_of_ge (by linarith)] at hζ
    rw [abs_of_nonpos hh]; exact ⟨by linarith [hζ.1], by linarith [hζ.2]⟩

/-- Uniform lower bound on `quadDenom T b ζ` over `Set.uIcc (-h / 2) (h / 2)` from coefficient
magnitudes. -/
theorem quadDenom_ge_one_sub_of_mem_uIcc {T b h ζ : ℝ}
    (hζ : ζ ∈ Set.uIcc (-h / 2) (h / 2)) :
    1 - (|T| * (|h| / 2) + |b| * (|h| / 2) ^ 2) ≤ quadDenom T b ζ := by
  have habs : |ζ| ≤ |h| / 2 := abs_le_half_abs_of_mem_uIcc hζ
  have hT : T * ζ ≤ |T| * (|h| / 2) := (le_abs_self (T * ζ)).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg T)
  have hb : -(b * ζ ^ 2) ≤ |b| * (|h| / 2) ^ 2 := (neg_le_abs (b * ζ ^ 2)).trans <| by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [abs_nonneg ζ]) habs) (abs_nonneg b)
  rw [quadDenom_apply]; linarith

/-- Positivity of `quadDenom T b ζ` on `Set.uIcc (-h / 2) (h / 2)` under
`|T| * (|h| / 2) + |b| * (|h| / 2) ^ 2 < 1`. -/
theorem quadDenom_pos_of_abs_bound {T b h ζ : ℝ} (hζ : ζ ∈ Set.uIcc (-h / 2) (h / 2))
    (hbd : |T| * (|h| / 2) + |b| * (|h| / 2) ^ 2 < 1) : 0 < quadDenom T b ζ :=
  (sub_pos.mpr hbd).trans_le (quadDenom_ge_one_sub_of_mem_uIcc hζ)

/-- Positivity of `quadDenom T b` on `[-h / 2, h / 2]` when `0 ≤ h` and
`|T| * (h / 2) + |b| * (h / 2) ^ 2 < 1`. -/
theorem quadDenom_pos_of_abs_lt_one {T b h : ℝ} (hh : 0 ≤ h)
    (hbd : |T| * (h / 2) + |b| * (h / 2) ^ 2 < 1) :
    ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ := by
  intro ζ hζ
  rw [← abs_of_nonneg hh] at hbd
  exact quadDenom_pos_of_abs_bound hζ hbd

/-- Nonvanishing of `quadDenom T b` on `Set.uIcc (-h / 2) (h / 2)` implies strict positivity
there. -/
theorem quadDenom_pos_of_ne_zero_on_uIcc {T b h : ℝ}
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), quadDenom T b ζ ≠ 0) :
    ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ := by
  intro ζ hζ
  by_contra! hle
  have hmem : (0 : ℝ) ∈ Set.uIcc (quadDenom T b ζ) (quadDenom T b 0) := by
    rw [quadDenom_zero]; exact Set.mem_uIcc.mpr (Or.inl ⟨hle, zero_le_one⟩)
  have hsub : Set.uIcc ζ 0 ⊆ Set.uIcc (-h / 2) (h / 2) :=
    Set.ordConnected_uIcc.uIcc_subset hζ (zero_mem_uIcc_half h)
  obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc (continuous_quadDenom T b).continuousOn hmem
  exact hne ξ (hsub hξ) hξ0

/-- On `Set.uIcc (-h / 2) (h / 2)`, positivity of `quadDenom T b` is equivalent to nonvanishing. -/
theorem quadDenom_pos_on_uIcc_iff_ne_zero {T b h : ℝ} :
    (∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) ↔
      ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), quadDenom T b ζ ≠ 0 :=
  ⟨fun hpos ζ hζ ↦ (hpos ζ hζ).ne', quadDenom_pos_of_ne_zero_on_uIcc⟩

/-- The `k`-th symmetric-interval rational moment
`∫ ζ in (-h / 2)..(h / 2), ζ ^ k / quadDenom T b ζ`. -/
def quadMoment (k : ℕ) (T b h : ℝ) : ℝ :=
  ∫ ζ in (-h / 2)..(h / 2), ζ ^ k / quadDenom T b ζ

/-- Definitional unfolding of `quadMoment`. -/
theorem quadMoment_def (k : ℕ) (T b h : ℝ) :
    quadMoment k T b h = ∫ ζ in (-h / 2)..(h / 2), ζ ^ k / quadDenom T b ζ := by
  rw [quadMoment]

@[simp, grind =]
theorem quadMoment_zero_h (k : ℕ) (T b : ℝ) : quadMoment k T b 0 = 0 := by
  simp [quadMoment_def]

/-- Reversing the width `h ↦ -h` negates `quadMoment`. -/
theorem quadMoment_neg_h (k : ℕ) (T b h : ℝ) :
    quadMoment k T b (-h) = -quadMoment k T b h := by
  rw [quadMoment_def, quadMoment_def, show -(-h) / 2 = h / 2 by ring,
    intervalIntegral.integral_symm]

/-- Flipping `T ↦ -T` scales `quadMoment k` by `(-1) ^ k`. -/
theorem quadMoment_neg_T (k : ℕ) (T b h : ℝ) :
    quadMoment k (-T) b h = (-1 : ℝ) ^ k * quadMoment k T b h := by
  have hcomp := intervalIntegral.integral_comp_neg
    (fun ζ : ℝ ↦ ζ ^ k / quadDenom T b ζ) (a := -h / 2) (b := h / 2)
  rw [show -(-h / 2) = h / 2 by ring, show -(h / 2) = -h / 2 by ring] at hcomp
  rw [quadMoment_def, quadMoment_def, ← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
  have hneg : (-ζ) ^ k = (-1 : ℝ) ^ k * ζ ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [quadDenom_neg, hneg, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

/-- Interval integrability of `ζ ↦ ζ ^ k / quadDenom T b ζ` on `(-h / 2)..(h / 2)` whenever
`quadDenom T b` does not vanish on `Set.uIcc (-h / 2) (h / 2)`. -/
theorem intervalIntegrable_pow_div_quadDenom (k : ℕ) {T b h : ℝ}
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), quadDenom T b ζ ≠ 0) :
    IntervalIntegrable (fun ζ ↦ ζ ^ k / quadDenom T b ζ) volume (-h / 2) (h / 2) :=
  ((continuous_pow k).continuousOn.div
    (continuous_quadDenom T b).continuousOn hne).intervalIntegrable

/-- Even-order moments are nonnegative when `0 ≤ h` and `quadDenom T b` is positive on
`Set.uIcc (-h / 2) (h / 2)`. -/
theorem quadMoment_nonneg_of_even {k : ℕ} (hk : Even k) {T b h : ℝ} (hh : 0 ≤ h)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    0 ≤ quadMoment k T b h := by
  rw [quadMoment_def]
  refine intervalIntegral.integral_nonneg (by linarith) fun ζ hζ ↦ ?_
  exact div_nonneg (hk.pow_nonneg ζ) (hpos ζ (Set.Icc_subset_uIcc hζ)).le

end Core

/-! ### 2. Universal Polynomial-Division and Logarithmic-Derivative Identities -/

section UniversalIdentities

/-- Universal polynomial-division recurrence:
`b * I_{k+2} - T * I_{k+1} + I_k = ∫_{-h/2}^{h/2} ζ^k dζ`. -/
theorem mul_quadMoment_add_two_sub (k : ℕ) {T b h : ℝ}
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), quadDenom T b ζ ≠ 0) :
    b * quadMoment (k + 2) T b h - T * quadMoment (k + 1) T b h + quadMoment k T b h =
      ∫ ζ in (-h / 2)..(h / 2), ζ ^ k := by
  have hint2 := intervalIntegrable_pow_div_quadDenom (k + 2) hne
  have hint1 := intervalIntegrable_pow_div_quadDenom (k + 1) hne
  have hint0 := intervalIntegrable_pow_div_quadDenom k hne
  simp only [quadMoment_def]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint2.const_mul b) (hint1.const_mul T),
    ← intervalIntegral.integral_add ((hint2.const_mul b).sub (hint1.const_mul T)) hint0]
  refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
  have hP : quadDenom T b ζ ≠ 0 := hne ζ hζ
  field_simp [hP]
  simp only [quadDenom_apply]; ring

/-- Closed evaluation of `mul_quadMoment_add_two_sub` for even `k`. -/
theorem mul_quadMoment_add_two_sub_even {k : ℕ} (hk : Even k) {T b h : ℝ}
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), quadDenom T b ζ ≠ 0) :
    b * quadMoment (k + 2) T b h - T * quadMoment (k + 1) T b h + quadMoment k T b h =
      2 * (h / 2) ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [mul_quadMoment_add_two_sub k hne, integral_pow, neg_div, (hk.add_odd odd_one).neg_pow]
  ring

/-- Vanishing of `mul_quadMoment_add_two_sub` for odd `k`. -/
theorem mul_quadMoment_add_two_sub_odd {k : ℕ} (hk : Odd k) {T b h : ℝ}
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), quadDenom T b ζ ≠ 0) :
    b * quadMoment (k + 2) T b h - T * quadMoment (k + 1) T b h + quadMoment k T b h = 0 := by
  rw [mul_quadMoment_add_two_sub k hne, integral_pow, neg_div, (hk.add_odd odd_one).neg_pow]
  ring

private lemma quadDenom_endpoints_pos {T b h : ℝ}
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    0 < 4 + b * h ^ 2 - 2 * h * T ∧ 0 < 4 + b * h ^ 2 + 2 * h * T := by
  have hs : 0 < quadDenom T b (h / 2) := hpos (h / 2) Set.right_mem_uIcc
  have hr : 0 < quadDenom T b (-h / 2) := hpos (-h / 2) Set.left_mem_uIcc
  rw [quadDenom_half] at hs; rw [quadDenom_neg_half] at hr
  exact ⟨by linarith, by linarith⟩

/-- Universal logarithmic-derivative identity:
`2 * b * I₁ - T * I₀ = log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))`. -/
theorem two_mul_b_quadMoment_one_sub {T b h : ℝ}
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    2 * b * quadMoment 1 T b h - T * quadMoment 0 T b h =
      log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T)) := by
  have hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), quadDenom T b ζ ≠ 0 :=
    fun ζ hζ ↦ (hpos ζ hζ).ne'
  have hint1 := intervalIntegrable_pow_div_quadDenom 1 hne
  have hint0 := intervalIntegrable_pow_div_quadDenom 0 hne
  have hderiv : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2),
      HasDerivAt (fun x ↦ log (quadDenom T b x))
        (2 * b * (ζ ^ 1 / quadDenom T b ζ) - T * (ζ ^ 0 / quadDenom T b ζ)) ζ := by
    intro ζ hζ
    have hP : quadDenom T b ζ ≠ 0 := hne ζ hζ
    convert (hasDerivAt_quadDenom T b ζ).log hP using 1
    simp only [pow_one, pow_zero]
    field_simp [hP]
  have hint_deriv : IntervalIntegrable
      (fun ζ ↦ 2 * b * (ζ ^ 1 / quadDenom T b ζ) - T * (ζ ^ 0 / quadDenom T b ζ))
      volume (-h / 2) (h / 2) := (hint1.const_mul (2 * b)).sub (hint0.const_mul T)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
  rw [intervalIntegral.integral_sub (hint1.const_mul (2 * b)) (hint0.const_mul T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← quadMoment_def 1 T b h, ← quadMoment_def 0 T b h] at hftc
  rw [hftc, quadDenom_half, quadDenom_neg_half]
  obtain ⟨hs, hr⟩ := quadDenom_endpoints_pos hpos
  rw [← log_div (by positivity) (by positivity)]
  congr 1; field_simp

/-- Universal reduction of `I₁` to `I₀` and the endpoint logarithm when `b ≠ 0`. -/
theorem quadMoment_one_eq_of_b_ne_zero {T b h : ℝ} (hb : b ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 1 T b h =
      (T * quadMoment 0 T b h +
        log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) / (2 * b) := by
  have hlog := two_mul_b_quadMoment_one_sub hpos
  rw [eq_div_iff (mul_ne_zero two_ne_zero hb)]
  linear_combination hlog

/-- Universal reduction of `I₂` to `I₀` and the endpoint logarithm when `b ≠ 0`. -/
theorem quadMoment_two_eq_of_b_ne_zero {T b h : ℝ} (hb : b ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 2 T b h =
      (2 * b * h + (T ^ 2 - 2 * b) * quadMoment 0 T b h +
        T * log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) / (2 * b ^ 2) := by
  have hrec := mul_quadMoment_add_two_sub_even (T := T) (b := b) (h := h) (by decide : Even 0)
    (fun ζ hζ ↦ (hpos ζ hζ).ne')
  norm_num at hrec
  have hlog := two_mul_b_quadMoment_one_sub hpos
  rw [eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hb))]
  linear_combination 2 * b * hrec + T * hlog

/-- Universal reduction of `I₃` to `I₀` and the endpoint logarithm when `b ≠ 0`. -/
theorem quadMoment_three_eq_of_b_ne_zero {T b h : ℝ} (hb : b ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 3 T b h =
      (2 * b * h * T + (T ^ 3 - 3 * b * T) * quadMoment 0 T b h +
        (T ^ 2 - b) * log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) /
          (2 * b ^ 3) := by
  have hrec1 := mul_quadMoment_add_two_sub_odd (T := T) (b := b) (h := h) odd_one
    (fun ζ hζ ↦ (hpos ζ hζ).ne')
  have hrec0 := mul_quadMoment_add_two_sub_even (T := T) (b := b) (h := h) (by decide : Even 0)
    (fun ζ hζ ↦ (hpos ζ hζ).ne')
  norm_num at hrec0
  have hlog := two_mul_b_quadMoment_one_sub hpos
  rw [eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 3 hb))]
  linear_combination 2 * b ^ 2 * hrec1 + 2 * b * T * hrec0 + (T ^ 2 - b) * hlog

/-- Universal reduction of `I₄` to `I₀` and the endpoint logarithm when `b ≠ 0`. -/
theorem quadMoment_four_eq_of_b_ne_zero {T b h : ℝ} (hb : b ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 4 T b h =
      (b * h * (-12 * b + b ^ 2 * h ^ 2 + 12 * T ^ 2) +
        6 * (T ^ 4 - 4 * b * T ^ 2 + 2 * b ^ 2) * quadMoment 0 T b h +
        6 * T * (T ^ 2 - 2 * b) *
          log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) / (12 * b ^ 4) := by
  have hrec2 := mul_quadMoment_add_two_sub_even (T := T) (b := b) (h := h) (by decide : Even 2)
    (fun ζ hζ ↦ (hpos ζ hζ).ne')
  have hrec1 := mul_quadMoment_add_two_sub_odd (T := T) (b := b) (h := h) odd_one
    (fun ζ hζ ↦ (hpos ζ hζ).ne')
  have hrec0 := mul_quadMoment_add_two_sub_even (T := T) (b := b) (h := h) (by decide : Even 0)
    (fun ζ hζ ↦ (hpos ζ hζ).ne')
  norm_num at hrec0
  have hrhs : 2 * (h / 2) ^ (2 + 1) / (((2 : ℕ) : ℝ) + 1) = h ^ 3 / 12 := by norm_num; ring
  rw [hrhs] at hrec2
  have hlog := two_mul_b_quadMoment_one_sub hpos
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 4 hb))]
  linear_combination 12 * b ^ 3 * hrec2 + 12 * b ^ 2 * T * hrec1 +
    12 * b * (T ^ 2 - b) * hrec0 + 6 * T * (T ^ 2 - 2 * b) * hlog

end UniversalIdentities

/-! ### 3. Regime A: Elliptic Quadratic (`4 * b - T ^ 2 > 0`) -/

section RegimeA

private lemma b_pos_of_disc_neg {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) : 0 < b := by
  nlinarith [sq_nonneg T]

private lemma disc_neg_setup {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) (h : ℝ) :
    0 < b ∧ √(4 * b - T ^ 2) ≠ 0 ∧ (∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) ∧
      0 < 4 + b * h ^ 2 - 2 * h * T ∧ 0 < 4 + b * h ^ 2 + 2 * h * T := by
  have hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ :=
    fun ζ _ ↦ quadDenom_pos_of_disc_neg hdisc ζ
  obtain ⟨hs, hr⟩ := quadDenom_endpoints_pos hpos
  exact ⟨b_pos_of_disc_neg hdisc, (Real.sqrt_pos.mpr hdisc).ne', hpos, hs, hr⟩

/-- Regime A (`4 * b - T ^ 2 > 0`) closed form for `quadMoment 0 T b h`. -/
theorem quadMoment_zero_of_disc_neg {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) (h : ℝ) :
    quadMoment 0 T b h =
      (2 / √(4 * b - T ^ 2)) *
        (arctan ((b * h - T) / √(4 * b - T ^ 2)) +
          arctan ((b * h + T) / √(4 * b - T ^ 2))) := by
  set p : ℝ := √(4 * b - T ^ 2)
  have hp : 0 < p := Real.sqrt_pos.mpr hdisc
  have hpsq : p ^ 2 = 4 * b - T ^ 2 := Real.sq_sqrt hdisc.le
  obtain ⟨hb, _, hpos, _, _⟩ := disc_neg_setup hdisc h
  have hint := intervalIntegrable_pow_div_quadDenom 0 (fun ζ hζ ↦ (hpos ζ hζ).ne')
  have hderiv : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2),
      HasDerivAt (fun x ↦ (2 / p) * arctan ((2 * b * x - T) / p))
        (ζ ^ 0 / quadDenom T b ζ) ζ := by
    intro ζ hζ
    have hP : quadDenom T b ζ ≠ 0 := (hpos ζ hζ).ne'
    have hinner : HasDerivAt (fun x : ℝ ↦ (2 * b * x - T) / p) (2 * b / p) ζ := by
      simpa using ((((hasDerivAt_id' ζ).const_mul (2 * b)).sub_const T).div_const p)
    convert ((hinner.arctan).const_mul (2 / p)) using 1
    rw [pow_zero, one_div]
    have hsq : 1 + ((2 * b * ζ - T) / p) ^ 2 = 4 * b * quadDenom T b ζ / p ^ 2 := by
      rw [mul_quadDenom_eq_sq_add, ← hpsq]; field_simp [hp.ne']; ring
    rw [hsq]; field_simp [hp.ne', hb.ne', hP]; norm_num
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← quadMoment_def] at hftc
  rw [hftc, show (2 * b * (h / 2) - T) / p = (b * h - T) / p by ring,
    show (2 * b * (-h / 2) - T) / p = -((b * h + T) / p) by ring, arctan_neg]
  ring

/-- Regime A (`4 * b - T ^ 2 > 0`) closed form for `quadMoment 1 T b h`. -/
theorem quadMoment_one_of_disc_neg {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) (h : ℝ) :
    quadMoment 1 T b h =
      (1 / (2 * b * √(4 * b - T ^ 2))) *
        (2 * T *
            (arctan ((b * h - T) / √(4 * b - T ^ 2)) +
              arctan ((b * h + T) / √(4 * b - T ^ 2))) +
          √(4 * b - T ^ 2) *
            log ((8 + 2 * b * h ^ 2) / (4 + b * h ^ 2 + 2 * h * T) - 1)) := by
  obtain ⟨hb, hp, hpos, _, hr⟩ := disc_neg_setup hdisc h
  have hfrac : (8 + 2 * b * h ^ 2) / (4 + b * h ^ 2 + 2 * h * T) - 1 =
      (4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T) := by
    field_simp [hr.ne']; ring
  rw [quadMoment_one_eq_of_b_ne_zero hb.ne' hpos, quadMoment_zero_of_disc_neg hdisc, hfrac]
  generalize √(4 * b - T ^ 2) = p at hp ⊢
  field_simp [hb.ne', hp]

/-- Regime A (`4 * b - T ^ 2 > 0`) logarithmic form for `quadMoment 2 T b h`. -/
theorem quadMoment_two_of_disc_neg_log {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) (h : ℝ) :
    quadMoment 2 T b h =
      (1 / (b ^ 2 * √(4 * b - T ^ 2))) *
        (b * h * √(4 * b - T ^ 2) -
          (2 * b - T ^ 2) *
            (arctan ((b * h - T) / √(4 * b - T ^ 2)) +
              arctan ((b * h + T) / √(4 * b - T ^ 2))) +
          T * √(4 * b - T ^ 2) / 2 *
            log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) := by
  obtain ⟨hb, hp, hpos, _, _⟩ := disc_neg_setup hdisc h
  rw [quadMoment_two_eq_of_b_ne_zero hb.ne' hpos, quadMoment_zero_of_disc_neg hdisc]
  generalize √(4 * b - T ^ 2) = p at hp ⊢
  field_simp [hb.ne', hp]; ring

/-- Regime A (`4 * b - T ^ 2 > 0`) inverse-hyperbolic-tangent form for `quadMoment 2 T b h`. -/
theorem quadMoment_two_of_disc_neg {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) (h : ℝ) :
    quadMoment 2 T b h =
      (1 / (b ^ 2 * √(4 * b - T ^ 2))) *
        (b * h * √(4 * b - T ^ 2) -
          (2 * b - T ^ 2) *
            (arctan ((b * h - T) / √(4 * b - T ^ 2)) +
              arctan ((b * h + T) / √(4 * b - T ^ 2))) -
          T * √(4 * b - T ^ 2) * artanh (2 * h * T / (4 + b * h ^ 2))) := by
  obtain ⟨hb, _, _, hs, hr⟩ := disc_neg_setup hdisc h
  have hden : 0 < 4 + b * h ^ 2 := by positivity
  have hu : 2 * h * T / (4 + b * h ^ 2) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hden).2 (by linarith), (div_le_iff₀ hden).2 (by linarith)⟩
  have hq1 : (1 + 2 * h * T / (4 + b * h ^ 2)) / (1 - 2 * h * T / (4 + b * h ^ 2)) =
      ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))⁻¹ := by
    field_simp [hden.ne', hs.ne', hr.ne']
  have hart : artanh (2 * h * T / (4 + b * h ^ 2)) =
      -(1 / 2) * log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T)) := by
    rw [artanh_eq_half_log hu, hq1, log_inv]; ring
  rw [quadMoment_two_of_disc_neg_log hdisc, hart]
  generalize √(4 * b - T ^ 2) = p
  ring

/-- Regime A (`4 * b - T ^ 2 > 0`) closed form for `quadMoment 3 T b h`. -/
theorem quadMoment_three_of_disc_neg {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) (h : ℝ) :
    quadMoment 3 T b h =
      (1 / (2 * b ^ 3 * √(4 * b - T ^ 2))) *
        ((6 * b * T - 2 * T ^ 3) * arctan (-((b * h + T) / √(4 * b - T ^ 2))) +
          (2 * T ^ 3 - 6 * b * T) * arctan ((b * h - T) / √(4 * b - T ^ 2)) +
          √(4 * b - T ^ 2) *
            (2 * b * h * T + (T ^ 2 - b) * log (4 + b * h ^ 2 - 2 * h * T) +
              (b - T ^ 2) * log (4 + b * h ^ 2 + 2 * h * T))) := by
  obtain ⟨hb, hp, hpos, hs, hr⟩ := disc_neg_setup hdisc h
  rw [quadMoment_three_eq_of_b_ne_zero hb.ne' hpos, quadMoment_zero_of_disc_neg hdisc,
    log_div hs.ne' hr.ne', arctan_neg]
  generalize √(4 * b - T ^ 2) = p at hp ⊢
  field_simp [hb.ne', hp]; ring

/-- Regime A (`4 * b - T ^ 2 > 0`) closed form for `quadMoment 4 T b h`. -/
theorem quadMoment_four_of_disc_neg {T b : ℝ} (hdisc : 0 < 4 * b - T ^ 2) (h : ℝ) :
    quadMoment 4 T b h =
      (1 / (12 * b ^ 4 * √(4 * b - T ^ 2))) *
        (-12 * (2 * b ^ 2 - 4 * b * T ^ 2 + T ^ 4) *
            arctan (-((b * h + T) / √(4 * b - T ^ 2))) +
          12 * (2 * b ^ 2 - 4 * b * T ^ 2 + T ^ 4) *
            arctan ((b * h - T) / √(4 * b - T ^ 2)) +
          √(4 * b - T ^ 2) *
            (b * h * (-12 * b + b ^ 2 * h ^ 2 + 12 * T ^ 2) +
              6 * T * (T ^ 2 - 2 * b) * log (4 + b * h ^ 2 - 2 * h * T) +
              6 * (2 * b * T - T ^ 3) * log (4 + b * h ^ 2 + 2 * h * T))) := by
  obtain ⟨hb, hp, hpos, hs, hr⟩ := disc_neg_setup hdisc h
  rw [quadMoment_four_eq_of_b_ne_zero hb.ne' hpos, quadMoment_zero_of_disc_neg hdisc,
    log_div hs.ne' hr.ne', arctan_neg]
  generalize √(4 * b - T ^ 2) = p at hp ⊢
  field_simp [hb.ne', hp]; ring

end RegimeA

/-! ### 4. Regime B: Hyperbolic / Real-Root Case (`T ^ 2 - 4 * b > 0`) -/

section RegimeB

private lemma neg_mem_uIcc_half {h t : ℝ} (ht : t ∈ Set.uIcc (-h / 2) (h / 2)) :
    -t ∈ Set.uIcc (-h / 2) (h / 2) := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)

private lemma disc_pos_factors_pos {T b h : ℝ} (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    0 < 4 - b * h ^ 2 + 2 * h * √(T ^ 2 - 4 * b) ∧
      0 < 4 - b * h ^ 2 - 2 * h * √(T ^ 2 - 4 * b) := by
  set q : ℝ := √(T ^ 2 - 4 * b)
  have hqsq : q ^ 2 = T ^ 2 - 4 * b := Real.sq_sqrt hdisc.le
  let f : ℝ → ℝ := fun t ↦ 1 - b * t ^ 2 + q * t
  let g : ℝ → ℝ := fun t ↦ 1 - b * t ^ 2 - q * t
  have hfg : ∀ t : ℝ, f t * g t = quadDenom T b t * quadDenom T b (-t) := by
    intro t; dsimp only [f, g]; rw [quadDenom_apply, quadDenom_apply]
    linear_combination -(t ^ 2) * hqsq
  have hsub : Set.uIcc (0 : ℝ) (h / 2) ⊆ Set.uIcc (-h / 2) (h / 2) :=
    Set.ordConnected_uIcc.uIcc_subset (zero_mem_uIcc_half h) Set.right_mem_uIcc
  have hpos_of_ne : ∀ {φ : ℝ → ℝ}, Continuous φ → φ 0 = 1 →
      (∀ t ∈ Set.uIcc (0 : ℝ) (h / 2), φ t ≠ 0) → 0 < φ (h / 2) := by
    intro φ hcont h0 hne
    by_contra! hle
    have hmem : (0 : ℝ) ∈ Set.uIcc (φ (h / 2)) (φ 0) := by
      rw [h0]; exact Set.mem_uIcc.mpr (Or.inl ⟨hle, zero_le_one⟩)
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc hcont.continuousOn hmem
    have hξ' : ξ ∈ Set.uIcc (0 : ℝ) (h / 2) :=
      Set.ordConnected_uIcc.uIcc_subset Set.left_mem_uIcc Set.right_mem_uIcc
        (by rwa [Set.uIcc_comm])
    exact hne ξ hξ' hξ0
  have hf_pos : 0 < f (h / 2) := hpos_of_ne (by dsimp only [f]; fun_prop) (by simp [f])
    fun t ht hf0 ↦ by
      have hprod := hfg t; rw [hf0, zero_mul] at hprod
      linarith [mul_pos (hpos t (hsub ht)) (hpos (-t) (neg_mem_uIcc_half (hsub ht)))]
  have hg_pos : 0 < g (h / 2) := hpos_of_ne (by dsimp only [g]; fun_prop) (by simp [g])
    fun t ht hg0 ↦ by
      have hprod := hfg t; rw [hg0, mul_zero] at hprod
      linarith [mul_pos (hpos t (hsub ht)) (hpos (-t) (neg_mem_uIcc_half (hsub ht)))]
  dsimp only [f, g] at hf_pos hg_pos
  exact ⟨by linarith, by linarith⟩

private lemma disc_pos_factors_ne_zero {T b h : ℝ} (hb : b ≠ 0) (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2),
      2 * b * ζ - T - √(T ^ 2 - 4 * b) ≠ 0 ∧ 2 * b * ζ - T + √(T ^ 2 - 4 * b) ≠ 0 := by
  set q : ℝ := √(T ^ 2 - 4 * b)
  have hqsq : q ^ 2 = T ^ 2 - 4 * b := Real.sq_sqrt hdisc.le
  intro ζ hζ
  have hfac : 4 * b * quadDenom T b ζ = (2 * b * ζ - T - q) * (2 * b * ζ - T + q) := by
    rw [quadDenom_apply]; linear_combination hqsq
  have hmul : (2 * b * ζ - T - q) * (2 * b * ζ - T + q) ≠ 0 := by
    rw [← hfac]; exact mul_ne_zero (mul_ne_zero four_ne_zero hb) (hpos ζ hζ).ne'
  exact mul_ne_zero_iff.mp hmul

/-- Regime B (`T ^ 2 - 4 * b > 0`, `b ≠ 0`) partial-fractions closed form for
`quadMoment 0 T b h`. -/
theorem quadMoment_zero_of_disc_pos {T b h : ℝ} (hb : b ≠ 0) (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 0 T b h =
      (√(T ^ 2 - 4 * b))⁻¹ *
        (log |(b * h - T - √(T ^ 2 - 4 * b)) / (b * h - T + √(T ^ 2 - 4 * b))| -
          log |(-b * h - T - √(T ^ 2 - 4 * b)) / (-b * h - T + √(T ^ 2 - 4 * b))|) := by
  have hq : 0 < √(T ^ 2 - 4 * b) := Real.sqrt_pos.mpr hdisc
  have hqsq : √(T ^ 2 - 4 * b) ^ 2 = T ^ 2 - 4 * b := Real.sq_sqrt hdisc.le
  have hfac_ne := disc_pos_factors_ne_zero hb hdisc hpos
  generalize √(T ^ 2 - 4 * b) = q at hq hqsq hfac_ne ⊢
  have hint := intervalIntegrable_pow_div_quadDenom 0 (fun ζ hζ ↦ (hpos ζ hζ).ne')
  have hderiv : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2),
      HasDerivAt (fun x ↦ q⁻¹ * (log (2 * b * x - T - q) - log (2 * b * x - T + q)))
        (ζ ^ 0 / quadDenom T b ζ) ζ := by
    intro ζ hζ
    obtain ⟨hm, hp⟩ := hfac_ne ζ hζ
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * b * x - T - q) (2 * b) ζ := by
      simpa using (((hasDerivAt_id' ζ).const_mul (2 * b)).sub_const T).sub_const q
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * b * x - T + q) (2 * b) ζ := by
      simpa using (((hasDerivAt_id' ζ).const_mul (2 * b)).sub_const T).add_const q
    convert ((hd1.log hm).sub (hd2.log hp)).const_mul q⁻¹ using 1
    rw [pow_zero, one_div]
    have hfac : 4 * b * quadDenom T b ζ = (2 * b * ζ - T - q) * (2 * b * ζ - T + q) := by
      rw [quadDenom_apply]; linear_combination hqsq
    rw [show q⁻¹ * (2 * b / (2 * b * ζ - T - q) - 2 * b / (2 * b * ζ - T + q)) =
      (4 * b) / ((2 * b * ζ - T - q) * (2 * b * ζ - T + q)) by field_simp [hq.ne', hm, hp]; ring]
    rw [← hfac]; field_simp [hb, (hpos ζ hζ).ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← quadMoment_def] at hftc
  obtain ⟨hm_r, hp_r⟩ := hfac_ne (h / 2) Set.right_mem_uIcc
  obtain ⟨hm_l, hp_l⟩ := hfac_ne (-h / 2) Set.left_mem_uIcc
  simp only [show 2 * b * (h / 2) = b * h by ring, show 2 * b * (-h / 2) = -b * h by ring]
    at hftc hm_r hp_r hm_l hp_l
  rw [hftc, log_abs, log_abs, ← log_div hm_r hp_r, ← log_div hm_l hp_l]; ring

/-- Regime B (`b = 0`, `T ≠ 0`) closed form for `quadMoment 0 T 0 h`. -/
theorem quadMoment_zero_of_b_zero {T h : ℝ} (hT : T ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < 1 - T * ζ) :
    quadMoment 0 T 0 h = T⁻¹ * log ((2 + T * h) / (2 - T * h)) := by
  have hpos' : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T 0 ζ := by
    intro ζ hζ; simpa [quadDenom_apply] using hpos ζ hζ
  have hint := intervalIntegrable_pow_div_quadDenom 0 (fun ζ hζ ↦ (hpos' ζ hζ).ne')
  have hderiv : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2),
      HasDerivAt (fun x ↦ -(T⁻¹ * log (1 - T * x))) (ζ ^ 0 / quadDenom T 0 ζ) ζ := by
    intro ζ hζ
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - T * x) (-T) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul T).const_sub 1
    convert ((hd.log (hpos ζ hζ).ne').const_mul T⁻¹).neg using 1
    rw [pow_zero, one_div, quadDenom_apply]
    field_simp [hT, (hpos ζ hζ).ne']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← quadMoment_def] at hftc
  have hs : 0 < 1 - T * (h / 2) := hpos (h / 2) Set.right_mem_uIcc
  have hr : 0 < 1 - T * (-h / 2) := hpos (-h / 2) Set.left_mem_uIcc
  have hlog : log (1 - T * (-h / 2)) - log (1 - T * (h / 2)) =
      log ((2 + T * h) / (2 - T * h)) := by
    rw [← log_div hr.ne' hs.ne']; congr 1; field_simp; ring
  rw [hftc, ← hlog]; ring

/-- Regime B (`T ^ 2 - 4 * b > 0`) simplified logarithmic form for `quadMoment 0 T b h`, valid
for all `b : ℝ` (including `b = 0`). -/
theorem quadMoment_zero_of_disc_pos_log {T b h : ℝ} (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 0 T b h =
      (√(T ^ 2 - 4 * b))⁻¹ *
        log ((4 - b * h ^ 2 + 2 * h * √(T ^ 2 - 4 * b)) /
          (4 - b * h ^ 2 - 2 * h * √(T ^ 2 - 4 * b))) := by
  by_cases hb : b = 0
  · subst hb
    have hT : T ≠ 0 := by nlinarith
    have hpos0 : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < 1 - T * ζ := by
      intro ζ hζ; simpa [quadDenom_apply] using hpos ζ hζ
    have hs : 2 - T * h ≠ 0 := by linarith [hpos0 (h / 2) Set.right_mem_uIcc]
    have hr : 2 + T * h ≠ 0 := by linarith [hpos0 (-h / 2) Set.left_mem_uIcc]
    have hsqrt0 : √(T ^ 2 - 4 * 0) = |T| := by simp [Real.sqrt_sq_eq_abs]
    rw [quadMoment_zero_of_b_zero hT hpos0, hsqrt0]
    simp only [zero_mul, sub_zero]
    rcases lt_or_gt_of_ne hT with hTn | hTp
    · rw [abs_of_neg hTn]
      have hdiv : (4 + 2 * h * -T) / (4 - 2 * h * -T) = ((2 + T * h) / (2 - T * h))⁻¹ := by
        rw [show 4 + 2 * h * -T = 2 * (2 - T * h) by ring,
          show 4 - 2 * h * -T = 2 * (2 + T * h) by ring]
        field_simp [hs, hr]
      rw [hdiv, log_inv]; ring
    · rw [abs_of_pos hTp]
      have hdiv : (4 + 2 * h * T) / (4 - 2 * h * T) = (2 + T * h) / (2 - T * h) := by
        rw [show 4 + 2 * h * T = 2 * (2 + T * h) by ring,
          show 4 - 2 * h * T = 2 * (2 - T * h) by ring]
        exact mul_div_mul_left _ _ two_ne_zero
      rw [hdiv]
  · have hqsq : √(T ^ 2 - 4 * b) ^ 2 = T ^ 2 - 4 * b := Real.sq_sqrt hdisc.le
    have hne_end := disc_pos_factors_ne_zero hb hdisc hpos
    rw [quadMoment_zero_of_disc_pos hb hdisc hpos]
    generalize √(T ^ 2 - 4 * b) = q at hqsq hne_end ⊢
    obtain ⟨hm_r, hp_r⟩ := hne_end (h / 2) Set.right_mem_uIcc
    obtain ⟨hm_l, hp_l⟩ := hne_end (-h / 2) Set.left_mem_uIcc
    simp only [show 2 * b * (h / 2) = b * h by ring, show 2 * b * (-h / 2) = -b * h by ring]
      at hm_r hp_r hm_l hp_l
    rw [log_abs, log_abs, ← log_div (div_ne_zero hm_r hp_r) (div_ne_zero hm_l hp_l)]
    have hid1 : (b * h - T - q) * (-b * h - T + q) = b * (4 - b * h ^ 2 + 2 * h * q) := by
      linear_combination -hqsq
    have hid2 : (b * h - T + q) * (-b * h - T - q) = b * (4 - b * h ^ 2 - 2 * h * q) := by
      linear_combination -hqsq
    have hquot : (b * h - T - q) / (b * h - T + q) / ((-b * h - T - q) / (-b * h - T + q)) =
        (4 - b * h ^ 2 + 2 * h * q) / (4 - b * h ^ 2 - 2 * h * q) := by
      calc
        _ = ((b * h - T - q) * (-b * h - T + q)) / ((b * h - T + q) * (-b * h - T - q)) := by
          field_simp [hp_r, hm_l, hp_l]
        _ = _ := by rw [hid1, hid2, mul_div_mul_left _ _ hb]
    rw [hquot]

/-- Regime B (`T ^ 2 - 4 * b > 0`) `artanh` form for `quadMoment 0 T b h`. -/
theorem quadMoment_zero_of_disc_pos_artanh {T b h : ℝ} (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 0 T b h =
      (2 / √(T ^ 2 - 4 * b)) *
        artanh (2 * h * √(T ^ 2 - 4 * b) / (4 - b * h ^ 2)) := by
  obtain ⟨hfp, hfm⟩ := disc_pos_factors_pos hdisc hpos
  rw [quadMoment_zero_of_disc_pos_log hdisc hpos]
  generalize √(T ^ 2 - 4 * b) = q at hfp hfm ⊢
  have hden : 0 < 4 - b * h ^ 2 := by linarith
  have hu : 2 * h * q / (4 - b * h ^ 2) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hden).2 (by linarith), (div_le_iff₀ hden).2 (by linarith)⟩
  generalize 4 - b * h ^ 2 = D at hfp hfm hden hu ⊢
  have hsub_eq : 1 - 2 * h * q / D = (D - 2 * h * q) / D := by field_simp [hden.ne']
  have hsub : 1 - 2 * h * q / D ≠ 0 := by
    rw [hsub_eq]
    exact div_ne_zero hfm.ne' hden.ne'
  have hq : (1 + 2 * h * q / D) / (1 - 2 * h * q / D) = (D + 2 * h * q) / (D - 2 * h * q) := by
    field_simp [hden.ne', hsub]
  rw [artanh_eq_half_log hu, hq]; ring

/-- Regime B (`T ^ 2 - 4 * b > 0`, `b ≠ 0`) closed form for `quadMoment 1 T b h`. -/
theorem quadMoment_one_of_disc_pos {T b h : ℝ} (hb : b ≠ 0) (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 1 T b h =
      (1 / (2 * b)) *
        (T / √(T ^ 2 - 4 * b) *
            log ((4 - b * h ^ 2 + 2 * h * √(T ^ 2 - 4 * b)) /
              (4 - b * h ^ 2 - 2 * h * √(T ^ 2 - 4 * b))) +
          log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) := by
  rw [quadMoment_one_eq_of_b_ne_zero hb hpos, quadMoment_zero_of_disc_pos_log hdisc hpos]; ring

/-- Regime B (`T ^ 2 - 4 * b > 0`, `b ≠ 0`) closed form for `quadMoment 2 T b h`. -/
theorem quadMoment_two_of_disc_pos {T b h : ℝ} (hb : b ≠ 0) (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 2 T b h =
      (1 / (2 * b ^ 2)) *
        (2 * b * h +
          (T ^ 2 - 2 * b) / √(T ^ 2 - 4 * b) *
            log ((4 - b * h ^ 2 + 2 * h * √(T ^ 2 - 4 * b)) /
              (4 - b * h ^ 2 - 2 * h * √(T ^ 2 - 4 * b))) +
          T * log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) := by
  rw [quadMoment_two_eq_of_b_ne_zero hb hpos, quadMoment_zero_of_disc_pos_log hdisc hpos]; ring

/-- Regime B (`T ^ 2 - 4 * b > 0`, `b ≠ 0`) closed form for `quadMoment 3 T b h`. -/
theorem quadMoment_three_of_disc_pos {T b h : ℝ} (hb : b ≠ 0) (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 3 T b h =
      (1 / (2 * b ^ 3)) *
        (2 * b * h * T +
          (T ^ 3 - 3 * b * T) / √(T ^ 2 - 4 * b) *
            log ((4 - b * h ^ 2 + 2 * h * √(T ^ 2 - 4 * b)) /
              (4 - b * h ^ 2 - 2 * h * √(T ^ 2 - 4 * b))) +
          (T ^ 2 - b) * log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) := by
  rw [quadMoment_three_eq_of_b_ne_zero hb hpos, quadMoment_zero_of_disc_pos_log hdisc hpos]; ring

/-- Regime B (`T ^ 2 - 4 * b > 0`, `b ≠ 0`) closed form for `quadMoment 4 T b h`. -/
theorem quadMoment_four_of_disc_pos {T b h : ℝ} (hb : b ≠ 0) (hdisc : 0 < T ^ 2 - 4 * b)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) :
    quadMoment 4 T b h =
      (1 / (12 * b ^ 4)) *
        (b * h * (-12 * b + b ^ 2 * h ^ 2 + 12 * T ^ 2) +
          6 * (T ^ 4 - 4 * b * T ^ 2 + 2 * b ^ 2) / √(T ^ 2 - 4 * b) *
            log ((4 - b * h ^ 2 + 2 * h * √(T ^ 2 - 4 * b)) /
              (4 - b * h ^ 2 - 2 * h * √(T ^ 2 - 4 * b))) +
          6 * T * (T ^ 2 - 2 * b) *
            log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T))) := by
  rw [quadMoment_four_eq_of_b_ne_zero hb hpos, quadMoment_zero_of_disc_pos_log hdisc hpos]; ring

/-- Recurrence step for `b = 0` and `T ≠ 0`. -/
theorem quadMoment_succ_of_b_zero (k : ℕ) {T h : ℝ} (hT : T ≠ 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - T * ζ ≠ 0) :
    quadMoment (k + 1) T 0 h =
      T⁻¹ * (quadMoment k T 0 h - ∫ ζ in (-h / 2)..(h / 2), ζ ^ k) := by
  have hne' : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), quadDenom T 0 ζ ≠ 0 := by
    intro ζ hζ; simpa [quadDenom_apply] using hne ζ hζ
  have hrec := mul_quadMoment_add_two_sub k hne'
  rw [zero_mul, zero_sub] at hrec
  rw [eq_inv_mul_iff_mul_eq₀ hT]
  linear_combination -hrec

/-- Regime B (`b = 0`, `T ≠ 0`) closed form for `quadMoment 1 T 0 h`. -/
theorem quadMoment_one_of_b_zero {T h : ℝ} (hT : T ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < 1 - T * ζ) :
    quadMoment 1 T 0 h = (log ((2 + T * h) / (2 - T * h)) - T * h) / T ^ 2 := by
  rw [quadMoment_succ_of_b_zero 0 hT (fun ζ hζ ↦ (hpos ζ hζ).ne'),
    quadMoment_zero_of_b_zero hT hpos]
  have hint0 : ∫ ζ in (-h / 2)..(h / 2), ζ ^ 0 = h := by simp; ring
  rw [hint0]; field_simp [hT]

/-- Regime B (`b = 0`, `T ≠ 0`) closed form for `quadMoment 2 T 0 h`. -/
theorem quadMoment_two_of_b_zero {T h : ℝ} (hT : T ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < 1 - T * ζ) :
    quadMoment 2 T 0 h = (log ((2 + T * h) / (2 - T * h)) - T * h) / T ^ 3 := by
  rw [quadMoment_succ_of_b_zero 1 hT (fun ζ hζ ↦ (hpos ζ hζ).ne'),
    quadMoment_one_of_b_zero hT hpos]
  have hint1 : ∫ ζ in (-h / 2)..(h / 2), ζ ^ 1 = 0 := by simp; ring
  rw [hint1, sub_zero]; field_simp [hT]

/-- Regime B (`b = 0`, `T ≠ 0`) closed form for `quadMoment 3 T 0 h`. -/
theorem quadMoment_three_of_b_zero {T h : ℝ} (hT : T ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < 1 - T * ζ) :
    quadMoment 3 T 0 h =
      (log ((2 + T * h) / (2 - T * h)) - T * h - T ^ 3 * h ^ 3 / 12) / T ^ 4 := by
  rw [quadMoment_succ_of_b_zero 2 hT (fun ζ hζ ↦ (hpos ζ hζ).ne'),
    quadMoment_two_of_b_zero hT hpos]
  have hint2 : ∫ ζ in (-h / 2)..(h / 2), ζ ^ 2 = h ^ 3 / 12 := by rw [integral_pow]; ring
  rw [hint2]; field_simp [hT]

/-- Regime B (`b = 0`, `T ≠ 0`) closed form for `quadMoment 4 T 0 h`. -/
theorem quadMoment_four_of_b_zero {T h : ℝ} (hT : T ≠ 0)
    (hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < 1 - T * ζ) :
    quadMoment 4 T 0 h =
      (log ((2 + T * h) / (2 - T * h)) - T * h - T ^ 3 * h ^ 3 / 12) / T ^ 5 := by
  rw [quadMoment_succ_of_b_zero 3 hT (fun ζ hζ ↦ (hpos ζ hζ).ne'),
    quadMoment_three_of_b_zero hT hpos]
  have hint3 : ∫ ζ in (-h / 2)..(h / 2), ζ ^ 3 = 0 := by rw [integral_pow]; ring
  rw [hint3, sub_zero]; field_simp [hT]

end RegimeB

/-! ### 5. Regime C: Parabolic / Double-Root Case (`T ^ 2 - 4 * b = 0`) -/

section RegimeC

/-- Flat case (`T = 0, b = 0`) for even `k`. -/
theorem quadMoment_even_of_zero {k : ℕ} (hk : Even k) (h : ℝ) :
    quadMoment k 0 0 h = 2 * (h / 2) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hrec := mul_quadMoment_add_two_sub_even (T := 0) (b := 0) (h := h) hk (fun ζ _ ↦ by simp)
  simpa using hrec

/-- Flat case (`T = 0, b = 0`) for odd `k`. -/
theorem quadMoment_odd_of_zero {k : ℕ} (hk : Odd k) (h : ℝ) :
    quadMoment k 0 0 h = 0 := by
  have hrec := mul_quadMoment_add_two_sub_odd (T := 0) (b := 0) (h := h) hk (fun ζ _ ↦ by simp)
  simpa using hrec

/-- Flat case (`T = 0, b = 0`) evaluation of `quadMoment 0 0 0 h`. -/
theorem quadMoment_zero_zero_zero (h : ℝ) : quadMoment 0 0 0 h = h := by
  rw [quadMoment_even_of_zero (by decide : Even 0) h]; ring

/-- Flat case (`T = 0, b = 0`) evaluation of `quadMoment 1 0 0 h`. -/
theorem quadMoment_one_zero_zero (h : ℝ) : quadMoment 1 0 0 h = 0 :=
  quadMoment_odd_of_zero odd_one h

/-- Flat case (`T = 0, b = 0`) evaluation of `quadMoment 2 0 0 h`. -/
theorem quadMoment_two_zero_zero (h : ℝ) : quadMoment 2 0 0 h = h ^ 3 / 12 := by
  rw [quadMoment_even_of_zero (by decide : Even 2)]; ring

/-- Flat case (`T = 0, b = 0`) evaluation of `quadMoment 3 0 0 h`. -/
theorem quadMoment_three_zero_zero (h : ℝ) : quadMoment 3 0 0 h = 0 :=
  quadMoment_odd_of_zero (by decide : Odd 3) h

/-- Flat case (`T = 0, b = 0`) evaluation of `quadMoment 4 0 0 h`. -/
theorem quadMoment_four_zero_zero (h : ℝ) : quadMoment 4 0 0 h = h ^ 5 / 80 := by
  rw [quadMoment_even_of_zero (by decide : Even 4)]; ring

private lemma quadDenom_eq_sq_of_disc_zero {T b : ℝ} (hdisc : T ^ 2 - 4 * b = 0) (ζ : ℝ) :
    quadDenom T b ζ = (1 - (T / 2) * ζ) ^ 2 := by
  have hb : b = T ^ 2 / 4 := by linarith
  rw [quadDenom_apply, hb]; ring

private lemma quadDenom_pos_of_disc_zero {T b h : ℝ} (hdisc : T ^ 2 - 4 * b = 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ := fun ζ hζ ↦ by
  rw [quadDenom_eq_sq_of_disc_zero hdisc]; exact sq_pos_of_ne_zero (hne ζ hζ)

private lemma disc_zero_endpoints_ne {T h : ℝ}
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    4 - T * h ≠ 0 ∧ 4 + T * h ≠ 0 ∧ 1 - (T * h / 4) ^ 2 ≠ 0 := by
  have h1 := hne (h / 2) Set.right_mem_uIcc
  have h2 := hne (-h / 2) Set.left_mem_uIcc
  have hs : 4 - T * h ≠ 0 := fun h0 ↦ h1 (by linarith)
  have hr : 4 + T * h ≠ 0 := fun h0 ↦ h2 (by linarith)
  refine ⟨hs, hr, ?_⟩
  rw [show 1 - (T * h / 4) ^ 2 = (4 - T * h) * (4 + T * h) / 16 by ring]
  exact div_ne_zero (mul_ne_zero hs hr) (by norm_num)

private lemma log_ratio_of_disc_zero {T b h : ℝ} (hdisc : T ^ 2 - 4 * b = 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    log ((4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T)) =
      2 * log ((4 - T * h) / (4 + T * h)) := by
  have hb : b = T ^ 2 / 4 := by linarith
  obtain ⟨hs, hr, _⟩ := disc_zero_endpoints_ne hne
  have hsq : (4 + b * h ^ 2 - 2 * h * T) / (4 + b * h ^ 2 + 2 * h * T) =
      ((4 - T * h) / (4 + T * h)) ^ 2 := by
    rw [hb, show 4 + T ^ 2 / 4 * h ^ 2 - 2 * h * T = (4 - T * h) ^ 2 / 4 by ring,
      show 4 + T ^ 2 / 4 * h ^ 2 + 2 * h * T = (4 + T * h) ^ 2 / 4 by ring]
    field_simp [hs, hr]
  rw [hsq, log_pow]; norm_num

/-- Parabolic / umbilic (`T ^ 2 - 4 * b = 0`) closed form for `quadMoment 0 T b h`. -/
theorem quadMoment_zero_of_disc_zero {T b h : ℝ} (hdisc : T ^ 2 - 4 * b = 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    quadMoment 0 T b h = h / (1 - (T * h / 4) ^ 2) := by
  by_cases hT : T = 0
  · subst hT
    have hb : b = 0 := by linarith
    subst hb; simp [quadMoment_zero_zero_zero]
  · have hpos := quadDenom_pos_of_disc_zero hdisc hne
    have hint := intervalIntegrable_pow_div_quadDenom 0 (fun ζ hζ ↦ (hpos ζ hζ).ne')
    have hderiv : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2),
        HasDerivAt (fun x ↦ (2 / T) * (1 - (T / 2) * x)⁻¹)
          (ζ ^ 0 / quadDenom T b ζ) ζ := by
      intro ζ hζ
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - (T / 2) * x) (-(T / 2)) ζ := by
        simpa using ((hasDerivAt_id ζ).const_mul (T / 2)).const_sub 1
      convert (hlin.inv (hne ζ hζ)).const_mul (2 / T) using 1
      rw [pow_zero, one_div, quadDenom_eq_sq_of_disc_zero hdisc]
      field_simp [hT, hne ζ hζ]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [← quadMoment_def] at hftc
    obtain ⟨hs, hr, hden⟩ := disc_zero_endpoints_ne hne
    rw [hftc, show 1 - T / 2 * (h / 2) = (4 - T * h) / 4 by ring,
      show 1 - T / 2 * (-h / 2) = (4 + T * h) / 4 by ring,
      show 1 - (T * h / 4) ^ 2 = (4 - T * h) * (4 + T * h) / 16 by ring]
    field_simp [hT, hs, hr]; ring

private lemma disc_zero_reduce_setup {T b h : ℝ} (hT : T ≠ 0) (hdisc : T ^ 2 - 4 * b = 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    b = T ^ 2 / 4 ∧ b ≠ 0 ∧ (∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ) ∧
      1 - (T * h / 4) ^ 2 ≠ 0 := by
  have hb : b = T ^ 2 / 4 := by linarith
  exact ⟨hb, by rw [hb]; positivity, quadDenom_pos_of_disc_zero hdisc hne,
    (disc_zero_endpoints_ne hne).2.2⟩

/-- Parabolic / nonzero umbilic (`T ≠ 0`, `T ^ 2 - 4 * b = 0`) closed form for
`quadMoment 1 T b h`. -/
theorem quadMoment_one_of_disc_zero {T b h : ℝ} (hT : T ≠ 0) (hdisc : T ^ 2 - 4 * b = 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    quadMoment 1 T b h =
      2 * h / (T * (1 - (T * h / 4) ^ 2)) + 4 / T ^ 2 * log ((4 - T * h) / (4 + T * h)) := by
  obtain ⟨hb, hb0, hpos, hden⟩ := disc_zero_reduce_setup hT hdisc hne
  rw [quadMoment_one_eq_of_b_ne_zero hb0 hpos, quadMoment_zero_of_disc_zero hdisc hne,
    log_ratio_of_disc_zero hdisc hne, hb]
  field_simp [hT, hden]; ring

/-- Parabolic / nonzero umbilic (`T ≠ 0`, `T ^ 2 - 4 * b = 0`) closed form for
`quadMoment 2 T b h`. -/
theorem quadMoment_two_of_disc_zero {T b h : ℝ} (hT : T ≠ 0) (hdisc : T ^ 2 - 4 * b = 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    quadMoment 2 T b h =
      4 * h / T ^ 2 * (1 + (1 - (T * h / 4) ^ 2)⁻¹) +
        16 / T ^ 3 * log ((4 - T * h) / (4 + T * h)) := by
  obtain ⟨hb, hb0, hpos, hden⟩ := disc_zero_reduce_setup hT hdisc hne
  rw [quadMoment_two_eq_of_b_ne_zero hb0 hpos, quadMoment_zero_of_disc_zero hdisc hne,
    log_ratio_of_disc_zero hdisc hne, hb]
  field_simp [hT, hden]; ring

/-- Parabolic / nonzero umbilic (`T ≠ 0`, `T ^ 2 - 4 * b = 0`) closed form for
`quadMoment 3 T b h`. -/
theorem quadMoment_three_of_disc_zero {T b h : ℝ} (hT : T ≠ 0) (hdisc : T ^ 2 - 4 * b = 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    quadMoment 3 T b h =
      8 * h / T ^ 3 * (2 + (1 - (T * h / 4) ^ 2)⁻¹) +
        48 / T ^ 4 * log ((4 - T * h) / (4 + T * h)) := by
  obtain ⟨hb, hb0, hpos, hden⟩ := disc_zero_reduce_setup hT hdisc hne
  rw [quadMoment_three_eq_of_b_ne_zero hb0 hpos, quadMoment_zero_of_disc_zero hdisc hne,
    log_ratio_of_disc_zero hdisc hne, hb]
  field_simp [hT, hden]; ring

/-- Parabolic / nonzero umbilic (`T ≠ 0`, `T ^ 2 - 4 * b = 0`) closed form for
`quadMoment 4 T b h`. -/
theorem quadMoment_four_of_disc_zero {T b h : ℝ} (hT : T ≠ 0) (hdisc : T ^ 2 - 4 * b = 0)
    (hne : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 1 - (T / 2) * ζ ≠ 0) :
    quadMoment 4 T b h =
      h ^ 3 / (3 * T ^ 2) + 16 * h / T ^ 4 * (3 + (1 - (T * h / 4) ^ 2)⁻¹) +
        128 / T ^ 5 * log ((4 - T * h) / (4 + T * h)) := by
  obtain ⟨hb, hb0, hpos, hden⟩ := disc_zero_reduce_setup hT hdisc hne
  rw [quadMoment_four_eq_of_b_ne_zero hb0 hpos, quadMoment_zero_of_disc_zero hdisc hne,
    log_ratio_of_disc_zero hdisc hne, hb]
  field_simp [hT, hden]; ring

end RegimeC

/-! ### 6. Taylor Approximation Bounds and Sharpness Witnesses -/

section TaylorAndWitnesses

private lemma integral_abs_pow_half (m : ℕ) (h : ℝ) :
    ∫ ζ in (-|h| / 2)..(|h| / 2), |ζ| ^ m = 2 * ((|h| / 2) ^ (m + 1) / ((m : ℝ) + 1)) := by
  have hr : 0 ≤ |h| / 2 := by positivity
  have hi1 : IntervalIntegrable (fun ζ : ℝ ↦ |ζ| ^ m) volume (-|h| / 2) 0 :=
    (continuous_abs.pow m).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ζ : ℝ ↦ |ζ| ^ m) volume 0 (|h| / 2) :=
    (continuous_abs.pow m).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ ζ in (-|h| / 2)..(0 : ℝ), |ζ| ^ m = (|h| / 2) ^ (m + 1) / ((m : ℝ) + 1) := by
    have hcongr : ∫ ζ in (-|h| / 2)..(0 : ℝ), |ζ| ^ m =
        ∫ ζ in (-|h| / 2)..(0 : ℝ), (-ζ) ^ m := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hζ; rw [abs_of_nonpos hζ.2]
    have hcomp := intervalIntegral.integral_comp_neg (fun ζ : ℝ ↦ ζ ^ m) (a := -|h| / 2) (b := 0)
    rw [neg_zero, show -(-|h| / 2) = |h| / 2 by ring] at hcomp
    rw [hcongr, hcomp, integral_pow]; ring
  have hright : ∫ ζ in (0 : ℝ)..(|h| / 2), |ζ| ^ m = (|h| / 2) ^ (m + 1) / ((m : ℝ) + 1) := by
    have hcongr : ∫ ζ in (0 : ℝ)..(|h| / 2), |ζ| ^ m = ∫ ζ in (0 : ℝ)..(|h| / 2), ζ ^ m := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le hr] at hζ; rw [abs_of_nonneg hζ.1]
    rw [hcongr, integral_pow]; ring
  rw [hleft, hright]; ring

private lemma quadMoment_sub_integral_bound {k m n : ℕ} {T b h c A B : ℝ}
    {g q : ℝ → ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ)
    (hg_cont : Continuous g) (hq_cont : Continuous q)
    (hdiff : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2),
      ζ ^ k / quadDenom T b ζ - g ζ = q ζ / quadDenom T b ζ)
    (hq_bound : ∀ ζ, |q ζ| ≤ A * |ζ| ^ m + B * |ζ| ^ n) :
    |quadMoment k T b h - ∫ ζ in (-h / 2)..(h / 2), g ζ| ≤
      2 / c * (A * ((|h| / 2) ^ (m + 1) / ((m : ℝ) + 1)) +
        B * ((|h| / 2) ^ (n + 1) / ((n : ℝ) + 1))) := by
  have hpos : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), 0 < quadDenom T b ζ :=
    fun ζ hζ ↦ hc.trans_le (hbd ζ hζ)
  have hint_f := intervalIntegrable_pow_div_quadDenom k (fun ζ hζ ↦ (hpos ζ hζ).ne')
  have hint_g : IntervalIntegrable g volume (-h / 2) (h / 2) := hg_cont.intervalIntegrable _ _
  have hcongr : quadMoment k T b h - ∫ ζ in (-h / 2)..(h / 2), g ζ =
      ∫ ζ in (-h / 2)..(h / 2), q ζ / quadDenom T b ζ := by
    rw [quadMoment_def, ← intervalIntegral.integral_sub hint_f hint_g]
    exact intervalIntegral.integral_congr hdiff
  rw [hcongr]
  have habs_int : |∫ ζ in (-h / 2)..(h / 2), q ζ / quadDenom T b ζ| ≤
      ∫ ζ in (-|h| / 2)..(|h| / 2), |q ζ / quadDenom T b ζ| := by
    rcases le_total 0 h with hh | hh
    · rw [abs_of_nonneg hh]
      exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
    · rw [show -|h| / 2 = h / 2 by rw [abs_of_nonpos hh]; ring,
        show |h| / 2 = -h / 2 by rw [abs_of_nonpos hh],
        ← abs_neg, ← intervalIntegral.integral_symm]
      exact intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hle_uIcc : Set.uIcc (-|h| / 2) (|h| / 2) = Set.uIcc (-h / 2) (h / 2) := by
    rcases le_total 0 h with hh | hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_nonpos hh, show - -h / 2 = h / 2 by ring, Set.uIcc_comm]
  have hint_lhs : IntervalIntegrable (fun ζ ↦ |q ζ / quadDenom T b ζ|) volume
      (-|h| / 2) (|h| / 2) :=
    ((hq_cont.continuousOn.div (continuous_quadDenom T b).continuousOn (fun ζ hζ ↦ by
      rw [hle_uIcc] at hζ; exact (hpos ζ hζ).ne')).abs).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun ζ ↦ c⁻¹ * (A * |ζ| ^ m + B * |ζ| ^ n)) volume
      (-|h| / 2) (|h| / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmono : ∫ ζ in (-|h| / 2)..(|h| / 2), |q ζ / quadDenom T b ζ| ≤
      ∫ ζ in (-|h| / 2)..(|h| / 2), c⁻¹ * (A * |ζ| ^ m + B * |ζ| ^ n) := by
    refine intervalIntegral.integral_mono_on (by linarith [abs_nonneg h]) hint_lhs hint_rhs
      fun ζ hζ ↦ ?_
    rw [← Set.uIcc_of_le (by linarith [abs_nonneg h] : -|h| / 2 ≤ |h| / 2), hle_uIcc] at hζ
    have hcζ : c ≤ quadDenom T b ζ := hbd ζ hζ
    rw [abs_div, abs_of_pos (hc.trans_le hcζ), div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hc hcζ) (hq_bound ζ) (abs_nonneg _) (by positivity)
  have hrhs_eval : ∫ ζ in (-|h| / 2)..(|h| / 2), c⁻¹ * (A * |ζ| ^ m + B * |ζ| ^ n) =
      2 / c * (A * ((|h| / 2) ^ (m + 1) / ((m : ℝ) + 1)) +
        B * ((|h| / 2) ^ (n + 1) / ((n : ℝ) + 1))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((continuous_const.mul (continuous_abs.pow m)).intervalIntegrable _ _)
        ((continuous_const.mul (continuous_abs.pow n)).intervalIntegrable _ _)
        (f := fun ζ ↦ A * |ζ| ^ m) (g := fun ζ ↦ B * |ζ| ^ n),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_abs_pow_half m h, integral_abs_pow_half n h]
    ring
  exact (habs_int.trans hmono).trans_eq hrhs_eval

/-- Zeroth-order Taylor remainder bound comparing `quadMoment k T b h` to
`∫ ζ in (-h / 2)..(h / 2), ζ ^ k` under `0 < c ≤ quadDenom T b ζ`. -/
theorem abs_quadMoment_sub_integral_pow_le (k : ℕ) {T b h c : ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ) :
    |quadMoment k T b h - ∫ ζ in (-h / 2)..(h / 2), ζ ^ k| ≤
      2 / c * (|T| * ((|h| / 2) ^ (k + 2) / ((k : ℝ) + 2)) +
        |b| * ((|h| / 2) ^ (k + 3) / ((k : ℝ) + 3))) := by
  have h1 := quadMoment_sub_integral_bound (k := k) (m := k + 1) (n := k + 2)
    (T := T) (b := b) (h := h) (c := c) (A := |T|) (B := |b|)
    (g := fun ζ ↦ ζ ^ k) (q := fun ζ ↦ T * ζ ^ (k + 1) - b * ζ ^ (k + 2))
    hc hbd (by fun_prop) (by fun_prop)
    (fun ζ hζ ↦ by
      set D := quadDenom T b ζ
      have hP : D ≠ 0 := (hc.trans_le (hbd ζ hζ)).ne'
      field_simp [hP]; simp only [D, quadDenom_apply]; ring)
    (fun ζ ↦ (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_pow, abs_pow]))
  convert h1 using 4 <;> push_cast <;> ring

/-- Zeroth-order Taylor remainder bound for even `k`. -/
theorem abs_quadMoment_sub_even_le {k : ℕ} (hk : Even k) {T b h c : ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ) :
    |quadMoment k T b h - 2 * (h / 2) ^ (k + 1) / ((k : ℝ) + 1)| ≤
      2 / c * (|T| * ((|h| / 2) ^ (k + 2) / ((k : ℝ) + 2)) +
        |b| * ((|h| / 2) ^ (k + 3) / ((k : ℝ) + 3))) := by
  have hpow : ∫ ζ in (-h / 2)..(h / 2), ζ ^ k = 2 * (h / 2) ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [integral_pow, neg_div, (hk.add_odd odd_one).neg_pow]; ring
  rw [← hpow]; exact abs_quadMoment_sub_integral_pow_le k hc hbd

/-- Zeroth-order Taylor remainder bound for odd `k`. -/
theorem abs_quadMoment_of_odd_le {k : ℕ} (hk : Odd k) {T b h c : ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ) :
    |quadMoment k T b h| ≤
      2 / c * (|T| * ((|h| / 2) ^ (k + 2) / ((k : ℝ) + 2)) +
        |b| * ((|h| / 2) ^ (k + 3) / ((k : ℝ) + 3))) := by
  have hpow : ∫ ζ in (-h / 2)..(h / 2), ζ ^ k = 0 := by
    rw [integral_pow, neg_div, (hk.add_odd odd_one).neg_pow]; ring
  simpa [hpow] using abs_quadMoment_sub_integral_pow_le k hc hbd

/-- First-order Taylor remainder bound comparing `quadMoment k T b h` to
`∫ ζ in (-h / 2)..(h / 2), ζ ^ k * (1 + T * ζ)` under `0 < c ≤ quadDenom T b ζ`. -/
theorem abs_quadMoment_sub_integral_linear_le (k : ℕ) {T b h c : ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ) :
    |quadMoment k T b h - ∫ ζ in (-h / 2)..(h / 2), ζ ^ k * (1 + T * ζ)| ≤
      2 / c * (|T ^ 2 - b| * ((|h| / 2) ^ (k + 3) / ((k : ℝ) + 3)) +
        |b * T| * ((|h| / 2) ^ (k + 4) / ((k : ℝ) + 4))) := by
  have h1 := quadMoment_sub_integral_bound (k := k) (m := k + 2) (n := k + 3)
    (T := T) (b := b) (h := h) (c := c) (A := |T ^ 2 - b|) (B := |b * T|)
    (g := fun ζ ↦ ζ ^ k * (1 + T * ζ))
    (q := fun ζ ↦ (T ^ 2 - b) * ζ ^ (k + 2) - (b * T) * ζ ^ (k + 3))
    hc hbd (by fun_prop) (by fun_prop)
    (fun ζ hζ ↦ by
      set D := quadDenom T b ζ
      have hP : D ≠ 0 := (hc.trans_le (hbd ζ hζ)).ne'
      field_simp [hP]; simp only [D, quadDenom_apply]; ring)
    (fun ζ ↦ (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_pow, abs_pow]))
  convert h1 using 4 <;> push_cast <;> ring

private lemma integral_pow_mul_one_add (k : ℕ) (T h : ℝ) :
    ∫ ζ in (-h / 2)..(h / 2), ζ ^ k * (1 + T * ζ) =
      ((h / 2) ^ (k + 1) - (-h / 2) ^ (k + 1)) / ((k : ℝ) + 1) +
        T * (((h / 2) ^ (k + 2) - (-h / 2) ^ (k + 2)) / ((k : ℝ) + 2)) := by
  have hsplit : ∀ ζ : ℝ, ζ ^ k * (1 + T * ζ) = ζ ^ k + T * ζ ^ (k + 1) := fun ζ ↦ by ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add (f := fun ζ : ℝ ↦ ζ ^ k) (g := fun ζ : ℝ ↦ T * ζ ^ (k + 1))
    ((continuous_pow k).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_pow (k + 1))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_cast

/-- First-order Taylor remainder bound for even `k`. -/
theorem abs_quadMoment_sub_linear_even_le {k : ℕ} (hk : Even k) {T b h c : ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ) :
    |quadMoment k T b h - 2 * (h / 2) ^ (k + 1) / ((k : ℝ) + 1)| ≤
      2 / c * (|T ^ 2 - b| * ((|h| / 2) ^ (k + 3) / ((k : ℝ) + 3)) +
        |b * T| * ((|h| / 2) ^ (k + 4) / ((k : ℝ) + 4))) := by
  have hint : ∫ ζ in (-h / 2)..(h / 2), ζ ^ k * (1 + T * ζ) =
      2 * (h / 2) ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [integral_pow_mul_one_add, neg_div, (hk.add_odd odd_one).neg_pow,
      show k + 2 = (k + 1) + 1 from rfl, ((hk.add_odd odd_one).add_odd odd_one).neg_pow]
    ring
  rw [← hint]; exact abs_quadMoment_sub_integral_linear_le k hc hbd

/-- First-order Taylor remainder bound for odd `k`. -/
theorem abs_quadMoment_sub_linear_odd_le {k : ℕ} (hk : Odd k) {T b h c : ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ) :
    |quadMoment k T b h - 2 * T * (h / 2) ^ (k + 2) / ((k : ℝ) + 2)| ≤
      2 / c * (|T ^ 2 - b| * ((|h| / 2) ^ (k + 3) / ((k : ℝ) + 3)) +
        |b * T| * ((|h| / 2) ^ (k + 4) / ((k : ℝ) + 4))) := by
  have hint : ∫ ζ in (-h / 2)..(h / 2), ζ ^ k * (1 + T * ζ) =
      2 * T * (h / 2) ^ (k + 2) / ((k : ℝ) + 2) := by
    rw [integral_pow_mul_one_add, neg_div, (hk.add_odd odd_one).neg_pow,
      show k + 2 = (k + 1) + 1 from rfl, ((hk.add_odd odd_one).add_odd odd_one).neg_pow]
    ring
  rw [← hint]; exact abs_quadMoment_sub_integral_linear_le k hc hbd

/-- Cubic `O(h^3)` error bound `|quadMoment 0 T b h - h|`. -/
theorem abs_quadMoment_zero_sub_le {T b h c : ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ) :
    |quadMoment 0 T b h - h| ≤
      |T ^ 2 - b| * |h| ^ 3 / (12 * c) + |b * T| * |h| ^ 4 / (32 * c) := by
  have h0 := abs_quadMoment_sub_linear_even_le (by decide : Even 0) hc hbd
  norm_num at h0
  calc
    |quadMoment 0 T b h - h| ≤
        2 / c * (|T ^ 2 - b| * ((|h| / 2) ^ 3 / 3) + |b| * |T| * ((|h| / 2) ^ 4 / 4)) := by
      simpa [show 2 * (h / 2) = h by ring] using h0
    _ = |T ^ 2 - b| * |h| ^ 3 / (12 * c) + |b * T| * |h| ^ 4 / (32 * c) := by
      rw [abs_mul]; ring

/-- Fifth-order `O(h^5)` error bound `|quadMoment 2 T b h - h ^ 3 / 12|`. -/
theorem abs_quadMoment_two_sub_le {T b h c : ℝ} (hc : 0 < c)
    (hbd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), c ≤ quadDenom T b ζ) :
    |quadMoment 2 T b h - h ^ 3 / 12| ≤
      |T ^ 2 - b| * |h| ^ 5 / (80 * c) + |b * T| * |h| ^ 6 / (192 * c) := by
  have h2 := abs_quadMoment_sub_linear_even_le (by decide : Even 2) hc hbd
  norm_num at h2
  rw [show 2 * (h / 2) ^ 3 / 3 = h ^ 3 / 12 by ring] at h2
  exact h2.trans_eq (by rw [abs_mul]; ring)

/-- Strict inequality chain `arctan x < x < artanh x` on `(0, 1)`. -/
theorem arctan_lt_id_lt_artanh {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    arctan x < x ∧ x < artanh x := by
  refine ⟨arctan_lt_self hx0, ?_⟩
  have hcont : ContinuousOn artanh (Set.Icc 0 x) :=
    continuousOn_artanh.mono (fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt hx1⟩)
  have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt artanh (1 - t ^ 2)⁻¹ t :=
    fun t ht ↦ hasDerivAt_artanh ⟨by linarith [ht.1], ht.2.trans hx1⟩
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope artanh (fun t ↦ (1 - t ^ 2)⁻¹) hx0 hcont hderiv
  rw [artanh_zero, sub_zero, sub_zero] at hslope
  have h1 : 1 < (1 - c ^ 2)⁻¹ :=
    (one_lt_inv₀ (by nlinarith [hc.1, hc.2, hx1])).mpr (by nlinarith [hc.1, hc.2])
  rw [hslope, lt_div_iff₀ hx0, one_mul] at h1
  exact h1

/-- Sharpness witness for `k = 2` (`T = 1, b = 1, h = 1`): `quadMoment 2 1 1 1` is strictly less
than the formula obtained by replacing `artanh` with `arctan`. -/
theorem quadMoment_two_witness_lt_arctan :
    quadMoment 2 1 1 1 <
      (1 / (1 ^ 2 * √(4 * 1 - 1 ^ 2))) *
        (1 * 1 * √(4 * 1 - 1 ^ 2) -
          (2 * 1 - 1 ^ 2) *
            (arctan ((1 * 1 - 1) / √(4 * 1 - 1 ^ 2)) +
              arctan ((1 * 1 + 1) / √(4 * 1 - 1 ^ 2))) -
          1 * √(4 * 1 - 1 ^ 2) * arctan (2 * 1 * 1 / (4 + 1 * 1 ^ 2))) := by
  rw [quadMoment_two_of_disc_neg (T := 1) (b := 1) (by norm_num) 1]
  have hcmp := arctan_lt_id_lt_artanh (x := 2 * 1 * 1 / (4 + 1 * 1 ^ 2)) (by norm_num) (by norm_num)
  have hart : arctan (2 * 1 * 1 / (4 + 1 * 1 ^ 2)) < artanh (2 * 1 * 1 / (4 + 1 * 1 ^ 2)) :=
    hcmp.1.trans hcmp.2
  have hp : 0 < √(4 * 1 - 1 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_left (mul_lt_mul_of_pos_left hart (by linarith)) _) (by positivity)

/-- Sharpness counterexample: `quadMoment 2 1 1 1` differs from the `arctan`-substituted formula. -/
theorem quadMoment_two_witness_ne_arctan :
    quadMoment 2 1 1 1 ≠
      (1 / (1 ^ 2 * √(4 * 1 - 1 ^ 2))) *
        (1 * 1 * √(4 * 1 - 1 ^ 2) -
          (2 * 1 - 1 ^ 2) *
            (arctan ((1 * 1 - 1) / √(4 * 1 - 1 ^ 2)) +
              arctan ((1 * 1 + 1) / √(4 * 1 - 1 ^ 2))) -
          1 * √(4 * 1 - 1 ^ 2) * arctan (2 * 1 * 1 / (4 + 1 * 1 ^ 2))) :=
  quadMoment_two_witness_lt_arctan.ne

private lemma sqrt_witness_eq_two : √(4 * 2 - 2 ^ 2) = 2 := by
  rw [show (4 * 2 - 2 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma one_lt_arctan_two : 1 < arctan 2 := by
  have hsqrt3 : √3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have harctan : π / 3 < arctan 2 := by
    rw [← arctan_sqrt_three]; exact arctan_lt_arctan_iff.mpr hsqrt3
  linarith [Real.pi_gt_three]

/-- Exact evaluation `quadMoment 4 2 2 1 = (7 - 6 * arctan 2) / 24`. -/
theorem quadMoment_four_witness_eq : quadMoment 4 2 2 1 = (7 - 6 * arctan 2) / 24 := by
  rw [quadMoment_four_of_disc_neg (T := 2) (b := 2) (by norm_num) 1, sqrt_witness_eq_two]
  norm_num; ring

/-- Positivity `0 < quadMoment 4 2 2 1` via direct lower bound on `[1 / 4, 1 / 2]`. -/
theorem quadMoment_four_witness_pos : 0 < quadMoment 4 2 2 1 := by
  have hpos : ∀ ζ : ℝ, 0 < quadDenom 2 2 ζ := quadDenom_pos_of_disc_neg (by norm_num)
  have hint := intervalIntegrable_pow_div_quadDenom 4 (T := 2) (b := 2) (h := 1)
    (fun ζ _ ↦ (hpos ζ).ne')
  have hint1 : IntervalIntegrable (fun ζ ↦ ζ ^ 4 / quadDenom 2 2 ζ) volume (-1 / 2) (1 / 4) :=
    hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hint2 : IntervalIntegrable (fun ζ ↦ ζ ^ 4 / quadDenom 2 2 ζ) volume (1 / 4) (1 / 2) :=
    hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  rw [quadMoment_def, show (-1 : ℝ) / 2 = -(1 : ℝ) / 2 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnn1 : 0 ≤ ∫ ζ in (-1 / 2 : ℝ)..(1 / 4), ζ ^ 4 / quadDenom 2 2 ζ :=
    intervalIntegral.integral_nonneg (by norm_num) fun ζ _ ↦
      div_nonneg (by positivity) (hpos ζ).le
  have hpos2 : (1 / 2560 : ℝ) ≤ ∫ ζ in (1 / 4 : ℝ)..(1 / 2), ζ ^ 4 / quadDenom 2 2 ζ := by
    rw [show (1 / 2560 : ℝ) = ∫ _ζ in (1 / 4 : ℝ)..(1 / 2), (1 / 640 : ℝ) by simp; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint2
      fun ζ hζ ↦ ?_
    have hnum : (1 / 256 : ℝ) ≤ ζ ^ 4 :=
      (pow_le_pow_left₀ (by norm_num) hζ.1 4).trans_eq' (by norm_num)
    have hden_le : quadDenom 2 2 ζ ≤ 5 / 2 := by
      rw [quadDenom_apply]; nlinarith [hζ.1, hζ.2]
    calc
      (1 / 640 : ℝ) = (1 / 256) / (5 / 2) := by norm_num
      _ ≤ ζ ^ 4 / (5 / 2) := by linarith
      _ ≤ ζ ^ 4 / quadDenom 2 2 ζ :=
        div_le_div_of_nonneg_left (by positivity) (hpos ζ) hden_le
  linarith

/-- Strict upper bound `quadMoment 4 2 2 1 < 1 / 24`. -/
theorem quadMoment_four_witness_lt_inv_twentyFour : quadMoment 4 2 2 1 < 1 / 24 := by
  rw [quadMoment_four_witness_eq]; linarith [one_lt_arctan_two]

/-- Sharpness counterexample: `quadMoment 4 2 2 1` differs from `1 ^ 3 / 12`. -/
theorem quadMoment_four_witness_ne_h_cube : quadMoment 4 2 2 1 ≠ 1 ^ 3 / 12 := by
  linarith [quadMoment_four_witness_lt_inv_twentyFour]

/-- Sharpness counterexample: `quadMoment 4 2 2 1` differs from `1 ^ 3 / (12 * 2)`. -/
theorem quadMoment_four_witness_ne_h_cube_div_24 : quadMoment 4 2 2 1 ≠ 1 ^ 3 / (12 * 2) := by
  linarith [quadMoment_four_witness_lt_inv_twentyFour]

/-- Sharpness counterexample: `quadMoment 4 2 2 1` differs from the `b ^ 3 * h ^ 3`-only closed
form omitting the `-12 * b + 12 * T ^ 2` terms. -/
theorem quadMoment_four_witness_ne_truncated_closed_form :
    quadMoment 4 2 2 1 ≠
      (1 / (12 * 2 ^ 4 * √(4 * 2 - 2 ^ 2))) *
        (-12 * (2 * 2 ^ 2 - 4 * 2 * 2 ^ 2 + 2 ^ 4) *
            arctan (-((2 * 1 + 2) / √(4 * 2 - 2 ^ 2))) +
          12 * (2 * 2 ^ 2 - 4 * 2 * 2 ^ 2 + 2 ^ 4) *
            arctan ((2 * 1 - 2) / √(4 * 2 - 2 ^ 2)) +
          √(4 * 2 - 2 ^ 2) *
            (2 ^ 3 * 1 ^ 3 +
              6 * 2 * (2 ^ 2 - 2 * 2) * log (4 + 2 * 1 ^ 2 - 2 * 1 * 2) +
              6 * (2 * 2 * 2 - 2 ^ 3) * log (4 + 2 * 1 ^ 2 + 2 * 1 * 2))) := by
  have hneg :
      (1 / (12 * 2 ^ 4 * √(4 * 2 - 2 ^ 2))) *
        (-12 * (2 * 2 ^ 2 - 4 * 2 * 2 ^ 2 + 2 ^ 4) *
            arctan (-((2 * 1 + 2) / √(4 * 2 - 2 ^ 2))) +
          12 * (2 * 2 ^ 2 - 4 * 2 * 2 ^ 2 + 2 ^ 4) *
            arctan ((2 * 1 - 2) / √(4 * 2 - 2 ^ 2)) +
          √(4 * 2 - 2 ^ 2) *
            (2 ^ 3 * 1 ^ 3 +
              6 * 2 * (2 ^ 2 - 2 * 2) * log (4 + 2 * 1 ^ 2 - 2 * 1 * 2) +
              6 * (2 * 2 * 2 - 2 ^ 3) * log (4 + 2 * 1 ^ 2 + 2 * 1 * 2))) < 0 := by
    rw [sqrt_witness_eq_two]; norm_num; linarith [one_lt_arctan_two]
  linarith [quadMoment_four_witness_pos]

end TaylorAndWitnesses

end Real
