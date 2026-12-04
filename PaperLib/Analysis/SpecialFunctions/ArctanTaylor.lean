/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Maclaurin Partial Sums, Integral Remainder, and Alternating Bounds for `Real.arctan`

This module develops the alternating Maclaurin partial sums `Real.arctanTaylorSum` of
`Real.arctan` together with their exact rational evaluator `Real.arctanTaylorSumRat`, the
exact integral remainder formula, strict alternating two-sided enclosures and sharp explicit
remainder bounds for positive arguments, global magnitude bounds and convergence on `[-1, 1]`,
rational-cast approximation bounds, and positive/negative non-vacuity and sharpness witnesses.

## Main declarations

* `Real.arctanTaylorSum`, `Real.arctanTaylorSum_def`, `Real.arctanTaylorSum_zero`,
  `Real.arctanTaylorSum_zero_arg`, `Real.arctanTaylorSum_one`, `Real.arctanTaylorSum_succ`,
  `Real.arctanTaylorSum_neg`: the `N`-th Maclaurin partial sum of `Real.arctan` and its basic API.
* `Real.arctanTaylorSumRat`, `Real.arctanTaylorSumRat_def`, `Real.arctanTaylorSumRat_zero`,
  `Real.arctanTaylorSumRat_zero_arg`, `Real.arctanTaylorSumRat_one`,
  `Real.arctanTaylorSumRat_succ`, `Real.arctanTaylorSumRat_neg`,
  `Real.ratCast_arctanTaylorSumRat`: exact rational partial-sum evaluator and real coercion law.
* `Real.arctan_sub_arctanTaylorSum`, `Real.intervalIntegral_pow_div_one_add_sq_pos`,
  `Real.intervalIntegral_pow_div_one_add_sq_lt`: exact integral remainder representation for all
  real `x` and strict positivity and sharp upper estimate for the remainder integral on `(0, x)`.
* `Real.arctanTaylorSum_even_lt_arctan`, `Real.arctan_lt_arctanTaylorSum_odd`,
  `Real.arctan_sub_arctanTaylorSum_even_lt`, `Real.arctanTaylorSum_odd_sub_arctan_lt`,
  `Real.abs_arctan_sub_arctanTaylorSum_lt`: strict alternating two-sided bounds and sharp
  explicit remainder bounds for `0 < x`.
* `Real.arctanTaylorSum_even_le_arctan`, `Real.arctan_le_arctanTaylorSum_odd`,
  `Real.arctan_sub_arctanTaylorSum_even_le`, `Real.arctanTaylorSum_odd_sub_arctan_le`,
  `Real.abs_arctan_sub_arctanTaylorSum_le`, `Real.abs_arctan_sub_arctanTaylorSum_lt_of_ne_zero`,
  `Real.arctanTaylorSum_odd_lt_arctan_of_neg`, `Real.arctan_lt_arctanTaylorSum_even_of_neg`,
  `Real.tendsto_arctanTaylorSum`, `Real.tendsto_arctanTaylorSum_one`: nonstrict variants,
  reversed alternating bounds for `x < 0`, and convergence on `[-1, 1]`.
* `Real.ratCast_arctanTaylorSumRat_even_lt_arctan`,
  `Real.arctan_lt_ratCast_arctanTaylorSumRat_odd`,
  `Real.arctan_lt_ratCast_arctanTaylorSumRat_even_add`,
  `Real.ratCast_arctanTaylorSumRat_odd_sub_lt_arctan`: rational-cast enclosures for `0 < x`.
* `Real.arctanTaylorSum_two_inv_five_lt_arctan`, `Real.arctan_lt_arctanTaylorSum_one_inv_five`,
  `Real.arctanTaylorSum_two_lt_arctan_lt_one_at_inv_five`,
  `Real.arctanTaylorSumRat_two_inv_five`, `Real.not_arctanTaylorSum_even_lt_arctan_neg_one`,
  `Real.not_arctan_lt_arctanTaylorSum_odd_neg_one`,
  `Real.not_arctan_sub_arctanTaylorSum_even_lt_neg_one`,
  `Real.not_arctanTaylorSum_odd_sub_arctan_lt_neg_one`,
  `Real.not_abs_arctan_sub_arctanTaylorSum_lt_neg_one`: positive rational/real enclosure
  witnesses at `1 / 5` and sharpness witnesses showing failure at `x = -1`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Maclaurin partial sums and exact rational evaluator -/

/-- The `N`-th alternating Maclaurin partial sum of `Real.arctan`:
`∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)`. -/
noncomputable def arctanTaylorSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)

/-- Definitional unfolding of `Real.arctanTaylorSum`. -/
theorem arctanTaylorSum_def (N : ℕ) (x : ℝ) :
    arctanTaylorSum N x =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1) :=
  rfl

/-- At `N = 0`, the Maclaurin partial sum `Real.arctanTaylorSum` vanishes. -/
@[simp, grind =]
theorem arctanTaylorSum_zero (x : ℝ) : arctanTaylorSum 0 x = 0 := by
  simp [arctanTaylorSum_def]

/-- At `x = 0`, every Maclaurin partial sum `Real.arctanTaylorSum` vanishes. -/
@[simp, grind =]
theorem arctanTaylorSum_zero_arg (N : ℕ) : arctanTaylorSum N 0 = 0 := by
  simp [arctanTaylorSum_def]

/-- First Maclaurin partial sum `Real.arctanTaylorSum 1 x` equals `x`. -/
@[simp, grind =]
theorem arctanTaylorSum_one (x : ℝ) : arctanTaylorSum 1 x = x := by
  simp [arctanTaylorSum_def]

/-- Successor recurrence for `Real.arctanTaylorSum`. -/
theorem arctanTaylorSum_succ (N : ℕ) (x : ℝ) :
    arctanTaylorSum (N + 1) x =
      arctanTaylorSum N x + (-1 : ℝ) ^ N * x ^ (2 * N + 1) / (2 * N + 1) := by
  rw [arctanTaylorSum_def, arctanTaylorSum_def, Finset.sum_range_succ]

/-- Oddness of the Maclaurin partial sum `Real.arctanTaylorSum`. -/
@[simp, grind =]
theorem arctanTaylorSum_neg (N : ℕ) (x : ℝ) :
    arctanTaylorSum N (-x) = -arctanTaylorSum N x := by
  rw [arctanTaylorSum_def, arctanTaylorSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Odd.neg_pow ⟨k, rfl⟩]
  ring

/-- The `N`-th alternating Maclaurin partial sum of `arctan` evaluated in exact rational
arithmetic: `∑ k ∈ Finset.range N, (-1 : ℚ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)`. -/
def arctanTaylorSumRat (N : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range N, (-1 : ℚ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)

/-- Definitional unfolding of `Real.arctanTaylorSumRat`. -/
theorem arctanTaylorSumRat_def (N : ℕ) (x : ℚ) :
    arctanTaylorSumRat N x =
      ∑ k ∈ Finset.range N, (-1 : ℚ) ^ k * x ^ (2 * k + 1) / (2 * k + 1) :=
  rfl

/-- At `N = 0`, the rational Maclaurin partial sum `Real.arctanTaylorSumRat` vanishes. -/
@[simp, grind =]
theorem arctanTaylorSumRat_zero (x : ℚ) : arctanTaylorSumRat 0 x = 0 := by
  simp [arctanTaylorSumRat_def]

/-- At `x = 0`, every rational Maclaurin partial sum `Real.arctanTaylorSumRat` vanishes. -/
@[simp, grind =]
theorem arctanTaylorSumRat_zero_arg (N : ℕ) : arctanTaylorSumRat N 0 = 0 := by
  simp [arctanTaylorSumRat_def]

/-- First rational Maclaurin partial sum `Real.arctanTaylorSumRat 1 x` equals `x`. -/
@[simp, grind =]
theorem arctanTaylorSumRat_one (x : ℚ) : arctanTaylorSumRat 1 x = x := by
  simp [arctanTaylorSumRat_def]

/-- Successor recurrence for `Real.arctanTaylorSumRat`. -/
theorem arctanTaylorSumRat_succ (N : ℕ) (x : ℚ) :
    arctanTaylorSumRat (N + 1) x =
      arctanTaylorSumRat N x + (-1 : ℚ) ^ N * x ^ (2 * N + 1) / (2 * N + 1) := by
  rw [arctanTaylorSumRat_def, arctanTaylorSumRat_def, Finset.sum_range_succ]

/-- Oddness of the rational Maclaurin partial sum `Real.arctanTaylorSumRat`. -/
@[simp, grind =]
theorem arctanTaylorSumRat_neg (N : ℕ) (x : ℚ) :
    arctanTaylorSumRat N (-x) = -arctanTaylorSumRat N x := by
  rw [arctanTaylorSumRat_def, arctanTaylorSumRat_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Odd.neg_pow ⟨k, rfl⟩]
  ring

/-- Coercing the exact rational partial sum `Real.arctanTaylorSumRat` to `ℝ` recovers
`Real.arctanTaylorSum`. -/
@[simp, grind =, norm_cast]
theorem ratCast_arctanTaylorSumRat (N : ℕ) (x : ℚ) :
    (arctanTaylorSumRat N x : ℝ) = arctanTaylorSum N x := by
  rw [arctanTaylorSumRat_def, arctanTaylorSum_def]
  push_cast
  rfl

/-! ### Exact integral remainder formula -/

private lemma inv_one_add_sq_eq_sum_add_rem (N : ℕ) (t : ℝ) :
    (1 : ℝ) / (1 + t ^ 2) =
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) +
        (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hgeom := geom_sum_mul_neg (-t ^ 2) N
  have hpow (k : ℕ) : (-t ^ 2) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_mul]
  simp_rw [hpow, sub_neg_eq_add] at hgeom
  field_simp [hden]
  linarith [hgeom]

/-- Exact integral remainder formula for `Real.arctan` valid for every `N : ℕ` and `x : ℝ`:
`arctan x - arctanTaylorSum N x = (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..x, t ^ (2 * N) / (1 + t ^ 2)`. -/
theorem arctan_sub_arctanTaylorSum (N : ℕ) (x : ℝ) :
    arctan x - arctanTaylorSum N x =
      (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..x, t ^ (2 * N) / (1 + t ^ 2) := by
  have hsum_int :
      (∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) =
        arctanTaylorSum N x := by
    rw [intervalIntegral.integral_finsetSum]
    · rw [arctanTaylorSum_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast
      ring
    · intro k _
      exact (Continuous.mul continuous_const (continuous_pow (2 * k))).intervalIntegrable 0 x
  have hrem_int :
      (∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)) =
        (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..x, t ^ (2 * N) / (1 + t ^ 2) := by
    simp_rw [mul_div_assoc]
    exact intervalIntegral.integral_const_mul _ _
  have hcont_sum :
      Continuous (fun t : ℝ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) :=
    continuous_finsetSum _ fun _ _ ↦ Continuous.mul continuous_const (continuous_pow _)
  have hcont_rem : Continuous (fun t : ℝ ↦ (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)) :=
    (Continuous.mul continuous_const (continuous_pow _)).div (by fun_prop) fun t ↦ by positivity
  have htot :
      arctan x =
        (∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) +
          ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
    calc
      arctan x = arctan x - arctan 0 := by simp
      _ = ∫ t in (0 : ℝ)..x, (1 : ℝ) / (1 + t ^ 2) := by simp
      _ = ∫ t in (0 : ℝ)..x,
            ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) +
              (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)) := by
          refine intervalIntegral.integral_congr fun t _ ↦ inv_one_add_sq_eq_sum_add_rem N t
      _ = (∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k)) +
            ∫ t in (0 : ℝ)..x, (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) :=
          intervalIntegral.integral_add
            (hcont_sum.intervalIntegrable 0 x) (hcont_rem.intervalIntegrable 0 x)
  rw [hsum_int, hrem_int] at htot
  linarith

/-- For `0 < x` and every `N : ℕ`, the arctangent remainder integral
`∫ t in (0 : ℝ)..x, t ^ (2 * N) / (1 + t ^ 2)` is strictly positive. -/
theorem intervalIntegral_pow_div_one_add_sq_pos (N : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < ∫ t in (0 : ℝ)..x, t ^ (2 * N) / (1 + t ^ 2) := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ (2 * N) / (1 + t ^ 2)) :=
    (continuous_pow (2 * N)).div (by fun_prop) fun t ↦ by positivity
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 x) ?_ hx
  intro t ht
  exact div_pos (pow_pos ht.1 _) (by positivity)

/-- For `0 < x` and every `N : ℕ`, the arctangent remainder integral satisfies the strict sharp
upper bound `∫ t in (0 : ℝ)..x, t ^ (2 * N) / (1 + t ^ 2) < x ^ (2 * N + 1) / (2 * N + 1)`. -/
theorem intervalIntegral_pow_div_one_add_sq_lt (N : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..x, t ^ (2 * N) / (1 + t ^ 2)) < x ^ (2 * N + 1) / (2 * N + 1) := by
  have hpow_eq : (∫ t in (0 : ℝ)..x, t ^ (2 * N)) = x ^ (2 * N + 1) / (2 * N + 1) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    rfl
  rw [← hpow_eq]
  have hf : ContinuousOn (fun t : ℝ ↦ t ^ (2 * N) / (1 + t ^ 2)) (Set.Icc 0 x) :=
    ((continuous_pow (2 * N)).div (by fun_prop) fun t ↦ by positivity).continuousOn
  have hg : ContinuousOn (fun t : ℝ ↦ t ^ (2 * N)) (Set.Icc 0 x) :=
    (continuous_pow (2 * N)).continuousOn
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx hf hg ?_ ?_
  · intro t ht
    exact div_le_self (pow_nonneg ht.1.le _) (by linarith [sq_nonneg t])
  · refine ⟨x, ⟨hx.le, le_rfl⟩, ?_⟩
    exact div_lt_self (pow_pos hx _) (by linarith [sq_pos_of_pos hx])

/-! ### Strict alternating and remainder bounds for `0 < x` -/

/-- Even Maclaurin partial sums strictly underestimate `Real.arctan x` for `0 < x`:
`arctanTaylorSum (2 * r) x < arctan x`. -/
theorem arctanTaylorSum_even_lt_arctan (r : ℕ) {x : ℝ} (hx : 0 < x) :
    arctanTaylorSum (2 * r) x < arctan x := by
  have hrem := arctan_sub_arctanTaylorSum (2 * r) x
  have hsign : (-1 : ℝ) ^ (2 * r) = 1 := Even.neg_one_pow ⟨r, by ring⟩
  rw [hsign, one_mul] at hrem
  linarith [intervalIntegral_pow_div_one_add_sq_pos (2 * r) hx]

/-- Odd Maclaurin partial sums strictly overestimate `Real.arctan x` for `0 < x`:
`arctan x < arctanTaylorSum (2 * r + 1) x`. -/
theorem arctan_lt_arctanTaylorSum_odd (r : ℕ) {x : ℝ} (hx : 0 < x) :
    arctan x < arctanTaylorSum (2 * r + 1) x := by
  have hrem := arctan_sub_arctanTaylorSum (2 * r + 1) x
  have hsign : (-1 : ℝ) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
  rw [hsign, neg_one_mul] at hrem
  linarith [intervalIntegral_pow_div_one_add_sq_pos (2 * r + 1) hx]

/-- Sharp explicit remainder bound at even truncation order `2 * r` for `0 < x`:
`arctan x - arctanTaylorSum (2 * r) x < x ^ (4 * r + 1) / (4 * r + 1)`. -/
theorem arctan_sub_arctanTaylorSum_even_lt (r : ℕ) {x : ℝ} (hx : 0 < x) :
    arctan x - arctanTaylorSum (2 * r) x < x ^ (4 * r + 1) / (4 * r + 1) := by
  have hrem := arctan_sub_arctanTaylorSum (2 * r) x
  have hsign : (-1 : ℝ) ^ (2 * r) = 1 := Even.neg_one_pow ⟨r, by ring⟩
  rw [hsign, one_mul] at hrem
  have hlt := intervalIntegral_pow_div_one_add_sq_lt (2 * r) hx
  rw [hrem]
  convert hlt using 2
  · ring
  · push_cast; ring

/-- Sharp explicit remainder bound at odd truncation order `2 * r + 1` for `0 < x`:
`arctanTaylorSum (2 * r + 1) x - arctan x < x ^ (4 * r + 3) / (4 * r + 3)`. -/
theorem arctanTaylorSum_odd_sub_arctan_lt (r : ℕ) {x : ℝ} (hx : 0 < x) :
    arctanTaylorSum (2 * r + 1) x - arctan x < x ^ (4 * r + 3) / (4 * r + 3) := by
  have hrem := arctan_sub_arctanTaylorSum (2 * r + 1) x
  have hsign : (-1 : ℝ) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
  rw [hsign, neg_one_mul] at hrem
  have hlt := intervalIntegral_pow_div_one_add_sq_lt (2 * r + 1) hx
  rw [show arctanTaylorSum (2 * r + 1) x - arctan x = -(arctan x - arctanTaylorSum (2 * r + 1) x)
    by ring, hrem, neg_neg]
  convert hlt using 2
  · ring
  · push_cast; ring

/-- Sharp uniform remainder bound for `0 < x` at arbitrary truncation order `N : ℕ`:
`|arctan x - arctanTaylorSum N x| < x ^ (2 * N + 1) / (2 * N + 1)`. -/
theorem abs_arctan_sub_arctanTaylorSum_lt (N : ℕ) {x : ℝ} (hx : 0 < x) :
    |arctan x - arctanTaylorSum N x| < x ^ (2 * N + 1) / (2 * N + 1) := by
  rw [arctan_sub_arctanTaylorSum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (intervalIntegral_pow_div_one_add_sq_pos N hx)]
  exact intervalIntegral_pow_div_one_add_sq_lt N hx

/-! ### Nonstrict, negative-argument, and convergence extensions -/

/-- Even Maclaurin partial sums bound `Real.arctan x` from below for `0 ≤ x`. -/
theorem arctanTaylorSum_even_le_arctan (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctanTaylorSum (2 * r) x ≤ arctan x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (arctanTaylorSum_even_lt_arctan r hx).le

/-- Odd Maclaurin partial sums bound `Real.arctan x` from above for `0 ≤ x`. -/
theorem arctan_le_arctanTaylorSum_odd (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctan x ≤ arctanTaylorSum (2 * r + 1) x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (arctan_lt_arctanTaylorSum_odd r hx).le

/-- Remainder bound at even truncation order `2 * r` for `0 ≤ x`. -/
theorem arctan_sub_arctanTaylorSum_even_le (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctan x - arctanTaylorSum (2 * r) x ≤ x ^ (4 * r + 1) / (4 * r + 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (arctan_sub_arctanTaylorSum_even_lt r hx).le

/-- Remainder bound at odd truncation order `2 * r + 1` for `0 ≤ x`. -/
theorem arctanTaylorSum_odd_sub_arctan_le (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctanTaylorSum (2 * r + 1) x - arctan x ≤ x ^ (4 * r + 3) / (4 * r + 3) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (arctanTaylorSum_odd_sub_arctan_lt r hx).le

/-- Strict magnitude remainder bound for any nonzero `x : ℝ`:
`|arctan x - arctanTaylorSum N x| < |x| ^ (2 * N + 1) / (2 * N + 1)`. -/
theorem abs_arctan_sub_arctanTaylorSum_lt_of_ne_zero (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    |arctan x - arctanTaylorSum N x| < |x| ^ (2 * N + 1) / (2 * N + 1) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hpos : 0 < -x := neg_pos.mpr hx_neg
    have hlt := abs_arctan_sub_arctanTaylorSum_lt N hpos
    rw [arctan_neg, arctanTaylorSum_neg,
      show -arctan x - -arctanTaylorSum N x = -(arctan x - arctanTaylorSum N x) by ring,
      abs_neg] at hlt
    simpa [abs_of_neg hx_neg] using hlt
  · simpa [abs_of_pos hx_pos] using abs_arctan_sub_arctanTaylorSum_lt N hx_pos

/-- Global magnitude remainder bound for every `x : ℝ`:
`|arctan x - arctanTaylorSum N x| ≤ |x| ^ (2 * N + 1) / (2 * N + 1)`. -/
theorem abs_arctan_sub_arctanTaylorSum_le (N : ℕ) (x : ℝ) :
    |arctan x - arctanTaylorSum N x| ≤ |x| ^ (2 * N + 1) / (2 * N + 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (abs_arctan_sub_arctanTaylorSum_lt_of_ne_zero N hx).le

/-- For `x < 0`, odd Maclaurin partial sums lie strictly below `Real.arctan x`. -/
theorem arctanTaylorSum_odd_lt_arctan_of_neg (r : ℕ) {x : ℝ} (hx : x < 0) :
    arctanTaylorSum (2 * r + 1) x < arctan x := by
  have h := arctan_lt_arctanTaylorSum_odd r (neg_pos.mpr hx)
  rw [arctan_neg, arctanTaylorSum_neg] at h
  linarith

/-- For `x < 0`, `Real.arctan x` lies strictly below even Maclaurin partial sums. -/
theorem arctan_lt_arctanTaylorSum_even_of_neg (r : ℕ) {x : ℝ} (hx : x < 0) :
    arctan x < arctanTaylorSum (2 * r) x := by
  have h := arctanTaylorSum_even_lt_arctan r (neg_pos.mpr hx)
  rw [arctan_neg, arctanTaylorSum_neg] at h
  linarith

/-- The Maclaurin partial sums `Real.arctanTaylorSum N x` converge to `Real.arctan x` for every
`x` with `|x| ≤ 1`. -/
theorem tendsto_arctanTaylorSum {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun N ↦ arctanTaylorSum N x) atTop (𝓝 (arctan x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N : ℕ ↦ 1 / (2 * (N : ℝ) + 1))
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_comm]
    calc
      |arctan x - arctanTaylorSum N x| ≤ |x| ^ (2 * N + 1) / (2 * N + 1) :=
        abs_arctan_sub_arctanTaylorSum_le N x
      _ ≤ 1 / (2 * (N : ℝ) + 1) := by
        have hpow : |x| ^ (2 * N + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
          div_le_div_of_nonneg_right hpow hden.le
  · have hlin : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hlin

/-- Evaluating `Real.arctanTaylorSum N 1` yields the Madhava--Leibniz limit `π / 4`. -/
theorem tendsto_arctanTaylorSum_one :
    Tendsto (fun N ↦ arctanTaylorSum N 1) atTop (𝓝 (π / 4)) := by
  simpa [arctan_one] using tendsto_arctanTaylorSum (x := 1) (by norm_num)

/-! ### Rational-cast enclosure corollaries for `0 < x` -/

/-- Exact rational lower bound at even truncation order `2 * r` for `0 < x : ℚ`. -/
theorem ratCast_arctanTaylorSumRat_even_lt_arctan (r : ℕ) {x : ℚ} (hx : 0 < x) :
    (arctanTaylorSumRat (2 * r) x : ℝ) < arctan x := by
  simpa using arctanTaylorSum_even_lt_arctan r (Rat.cast_pos.mpr hx)

/-- Exact rational upper bound at odd truncation order `2 * r + 1` for `0 < x : ℚ`. -/
theorem arctan_lt_ratCast_arctanTaylorSumRat_odd (r : ℕ) {x : ℚ} (hx : 0 < x) :
    arctan x < (arctanTaylorSumRat (2 * r + 1) x : ℝ) := by
  simpa using arctan_lt_arctanTaylorSum_odd r (Rat.cast_pos.mpr hx)

/-- Exact rational upper bound at even truncation order `2 * r` plus remainder term
`x ^ (4 * r + 1) / (4 * r + 1)` for `0 < x : ℚ`. -/
theorem arctan_lt_ratCast_arctanTaylorSumRat_even_add (r : ℕ) {x : ℚ} (hx : 0 < x) :
    arctan x < ((arctanTaylorSumRat (2 * r) x + x ^ (4 * r + 1) / (4 * r + 1) : ℚ) : ℝ) := by
  have h := arctan_sub_arctanTaylorSum_even_lt r (Rat.cast_pos.mpr hx)
  push_cast
  linarith

/-- Exact rational lower bound at odd truncation order `2 * r + 1` minus remainder term
`x ^ (4 * r + 3) / (4 * r + 3)` for `0 < x : ℚ`. -/
theorem ratCast_arctanTaylorSumRat_odd_sub_lt_arctan (r : ℕ) {x : ℚ} (hx : 0 < x) :
    ((arctanTaylorSumRat (2 * r + 1) x - x ^ (4 * r + 3) / (4 * r + 3) : ℚ) : ℝ) < arctan x := by
  have h := arctanTaylorSum_odd_sub_arctan_lt r (Rat.cast_pos.mpr hx)
  push_cast
  linarith

/-! ### Positive enclosure and negative sharpness witnesses -/

/-- Exact rational evaluation witness: `arctanTaylorSumRat 2 (1 / 5) = 74 / 375`. -/
theorem arctanTaylorSumRat_two_inv_five : arctanTaylorSumRat 2 (1 / 5) = 74 / 375 := by
  norm_num [arctanTaylorSumRat_def, Finset.sum_range_succ]

/-- Positive witness: `arctanTaylorSum 2 (1 / 5) < arctan (1 / 5)`. -/
theorem arctanTaylorSum_two_inv_five_lt_arctan :
    arctanTaylorSum 2 (1 / 5) < arctan (1 / 5) :=
  arctanTaylorSum_even_lt_arctan 1 (by norm_num)

/-- Positive witness: `arctan (1 / 5) < arctanTaylorSum 1 (1 / 5)`. -/
theorem arctan_lt_arctanTaylorSum_one_inv_five :
    arctan (1 / 5) < arctanTaylorSum 1 (1 / 5) :=
  arctan_lt_arctanTaylorSum_odd 0 (by norm_num)

/-- Positive two-sided witness at `x = 1 / 5`:
`arctanTaylorSum 2 (1 / 5) < arctan (1 / 5) < arctanTaylorSum 1 (1 / 5)`. -/
theorem arctanTaylorSum_two_lt_arctan_lt_one_at_inv_five :
    arctanTaylorSum 2 (1 / 5) < arctan (1 / 5) ∧
      arctan (1 / 5) < arctanTaylorSum 1 (1 / 5) :=
  ⟨arctanTaylorSum_two_inv_five_lt_arctan, arctan_lt_arctanTaylorSum_one_inv_five⟩

/-- Sharpness witness at `x = -1`: the even-order lower bound `arctanTaylorSum (2 * r) x < arctan x`
fails at `x = -1` for every `r : ℕ`. -/
theorem not_arctanTaylorSum_even_lt_arctan_neg_one (r : ℕ) :
    ¬ arctanTaylorSum (2 * r) (-1) < arctan (-1) :=
  not_lt.mpr (arctan_lt_arctanTaylorSum_even_of_neg r (by norm_num)).le

/-- Sharpness witness at `x = -1`: the odd-order upper bound
`arctan x < arctanTaylorSum (2 * r + 1) x` fails at `x = -1` for every `r : ℕ`. -/
theorem not_arctan_lt_arctanTaylorSum_odd_neg_one (r : ℕ) :
    ¬ arctan (-1) < arctanTaylorSum (2 * r + 1) (-1) :=
  not_lt.mpr (arctanTaylorSum_odd_lt_arctan_of_neg r (by norm_num)).le

/-- Sharpness witness at `x = -1`: the even-order remainder bound fails at `x = -1` for every
`r : ℕ`. -/
theorem not_arctan_sub_arctanTaylorSum_even_lt_neg_one (r : ℕ) :
    ¬ arctan (-1) - arctanTaylorSum (2 * r) (-1) < (-1 : ℝ) ^ (4 * r + 1) / (4 * r + 1) := by
  have hlt := arctan_sub_arctanTaylorSum_even_lt r (x := 1) zero_lt_one
  have hneg_pow : (-1 : ℝ) ^ (4 * r + 1) = -1 := Odd.neg_one_pow ⟨2 * r, by ring⟩
  rw [arctan_neg, arctanTaylorSum_neg, hneg_pow, one_pow, neg_div] at *
  linarith

/-- Sharpness witness at `x = -1`: the odd-order remainder bound fails at `x = -1` for every
`r : ℕ`. -/
theorem not_arctanTaylorSum_odd_sub_arctan_lt_neg_one (r : ℕ) :
    ¬ arctanTaylorSum (2 * r + 1) (-1) - arctan (-1) < (-1 : ℝ) ^ (4 * r + 3) / (4 * r + 3) := by
  have hlt := arctanTaylorSum_odd_sub_arctan_lt r (x := 1) zero_lt_one
  have hneg_pow : (-1 : ℝ) ^ (4 * r + 3) = -1 := Odd.neg_one_pow ⟨2 * r + 1, by ring⟩
  rw [arctan_neg, arctanTaylorSum_neg, hneg_pow, one_pow, neg_div] at *
  linarith

/-- Sharpness witness at `x = -1`: the absolute remainder bound with `x ^ (2 * N + 1)` (rather than
`|x| ^ (2 * N + 1)`) fails at `x = -1` for every `N : ℕ`. -/
theorem not_abs_arctan_sub_arctanTaylorSum_lt_neg_one (N : ℕ) :
    ¬ |arctan (-1) - arctanTaylorSum N (-1)| < (-1 : ℝ) ^ (2 * N + 1) / (2 * N + 1) := by
  have hneg_pow : (-1 : ℝ) ^ (2 * N + 1) = -1 := Odd.neg_one_pow ⟨N, rfl⟩
  have hrhs : (-1 : ℝ) ^ (2 * N + 1) / (2 * N + 1) < 0 := by
    rw [hneg_pow]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact not_lt.mpr (hrhs.le.trans (abs_nonneg _))

end Real
