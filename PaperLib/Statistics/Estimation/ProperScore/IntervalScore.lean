/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Gneiting–Raftery Interval Score and Empirical Mean Interval Score

Foundational theory of the Gneiting–Raftery interval scoring rule for predictive intervals
`[l, u] ⊆ ℝ` at nominal miscoverage level `αLevel : ℝ`, together with its empirical finite-sample
average over `s : Finset ι`. All results are proved unconditionally under standard Lean axioms.

1. **Pointwise interval score (`PaperLib.Statistics.intervalScore`)**:
   `(u - l) + (2 / αLevel) * max (l - y) 0 + (2 / αLevel) * max (y - u) 0`
   (totalized via `2 / 0 = 0` when `αLevel = 0`), piecewise conditional expansion, nonnegativity
   under `0 ≤ αLevel` and `l ≤ u`, reduction to interval width `u - l` on `Set.Icc l u`, and
   strict miscoverage penalties for `0 < αLevel` when `y < l` or `u < y`.
2. **Empirical mean interval score (`PaperLib.Statistics.meanIntervalScore`)**:
   `(∑ i ∈ s, intervalScore αLevel (l i) (u i) (y i)) / (s.card : ℝ)`
   (totalized to `0` when `s = ∅`), empty-sample evaluation, nonnegativity, mean-width lower bound,
   and exact equality with the empirical mean width when every observation lies in `[l i, u i]`.

## Main definitions

- `PaperLib.Statistics.intervalScore`: pointwise Gneiting–Raftery interval score.
- `PaperLib.Statistics.meanIntervalScore`: empirical mean interval score over a finite sample `s`.

## Main results

- `PaperLib.Statistics.intervalScore_def`, `PaperLib.Statistics.intervalScore_eq_ite`:
  definitional unfolding and piecewise conditional form.
- `PaperLib.Statistics.intervalScore_nonneg`: nonnegativity for `0 ≤ αLevel` and `l ≤ u`.
- `PaperLib.Statistics.intervalScore_eq_width_of_mem_Icc`: reduction to `u - l` when
  `y ∈ Set.Icc l u`.
- `PaperLib.Statistics.intervalScore_gt_width_of_lt`,
  `PaperLib.Statistics.intervalScore_gt_width_of_gt`: strict penalty above `u - l` for
  `0 < αLevel` on lower and upper tail misses.
- `PaperLib.Statistics.meanIntervalScore_def`, `PaperLib.Statistics.meanIntervalScore_empty`:
  definitional unfolding and empty-sample value.
- `PaperLib.Statistics.meanIntervalScore_nonneg`,
  `PaperLib.Statistics.meanIntervalScore_ge_meanWidth`,
  `PaperLib.Statistics.meanIntervalScore_eq_meanWidth_of_forall_mem_Icc`: finite-sample
  nonnegativity, empirical mean-width lower bound, and exact coverage mean-width identity.

## References

- T. Gneiting and A. E. Raftery, *Strictly Proper Scoring Rules, Prediction, and Estimation*,
  J. Amer. Statist. Assoc. 102 (2007), no. 477, 359–378, doi:10.1198/016214506000001437.

## Tags

interval score, proper scoring rule, prediction interval, empirical mean interval score
-/

public section

namespace PaperLib.Statistics

section IntervalScore

/-- The Gneiting–Raftery interval score at nominal miscoverage level `αLevel` for a predictive
interval `[l, u] ⊆ ℝ` evaluated at observation `y : ℝ` (totalized via `2 / 0 = 0` when
`αLevel = 0`). -/
noncomputable def intervalScore (αLevel l u y : ℝ) : ℝ :=
  (u - l) + (2 / αLevel) * max (l - y) 0 + (2 / αLevel) * max (y - u) 0

/-- Definitional unfolding of `PaperLib.Statistics.intervalScore`. -/
lemma intervalScore_def (αLevel l u y : ℝ) :
    intervalScore αLevel l u y =
      (u - l) + (2 / αLevel) * max (l - y) 0 + (2 / αLevel) * max (y - u) 0 := by
  rfl

/-- Piecewise conditional form of `PaperLib.Statistics.intervalScore`, separating lower-tail
(`y < l`) and upper-tail (`u < y`) overshoot penalties. -/
lemma intervalScore_eq_ite (αLevel l u y : ℝ) :
    intervalScore αLevel l u y =
      (u - l) + (if y < l then (2 / αLevel) * (l - y) else 0) +
        (if u < y then (2 / αLevel) * (y - u) else 0) := by
  rw [intervalScore_def]
  have hlo :
      (2 / αLevel) * max (l - y) 0 = if y < l then (2 / αLevel) * (l - y) else 0 := by
    by_cases h : y < l
    · rw [ite_eq_left h, max_eq_left (by linarith)]
    · rw [ite_eq_right h, max_eq_right (by linarith), mul_zero]
  have hhi :
      (2 / αLevel) * max (y - u) 0 = if u < y then (2 / αLevel) * (y - u) else 0 := by
    by_cases h : u < y
    · rw [ite_eq_left h, max_eq_left (by linarith)]
    · rw [ite_eq_right h, max_eq_right (by linarith), mul_zero]
  rw [hlo, hhi]

/-- Nonnegativity of `PaperLib.Statistics.intervalScore` whenever `0 ≤ αLevel` and `l ≤ u`
(holding at the totalized boundary `αLevel = 0`, where `2 / 0 = 0`). -/
theorem intervalScore_nonneg {αLevel l u y : ℝ} (hα : 0 ≤ αLevel) (hlu : l ≤ u) :
    0 ≤ intervalScore αLevel l u y := by
  rw [intervalScore_def]
  have hdiv : 0 ≤ 2 / αLevel := div_nonneg (by norm_num) hα
  have h1 : 0 ≤ (2 / αLevel) * max (l - y) 0 := mul_nonneg hdiv (le_max_right _ _)
  have h2 : 0 ≤ (2 / αLevel) * max (y - u) 0 := mul_nonneg hdiv (le_max_right _ _)
  linarith

/-- Whenever `y ∈ Set.Icc l u`, both tail penalties vanish and
`PaperLib.Statistics.intervalScore αLevel l u y` equals the interval width `u - l`. -/
theorem intervalScore_eq_width_of_mem_Icc (αLevel : ℝ) {l u y : ℝ} (hy : y ∈ Set.Icc l u) :
    intervalScore αLevel l u y = u - l := by
  rw [intervalScore_def]
  have hly : l ≤ y := hy.left
  have hyu : y ≤ u := hy.right
  have h1 : max (l - y) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (y - u) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h2]
  ring

/-- Strict lower-tail miscoverage penalty: for `0 < αLevel` and `y < l`,
`u - l < PaperLib.Statistics.intervalScore αLevel l u y`. -/
theorem intervalScore_gt_width_of_lt {αLevel l u y : ℝ} (hα : 0 < αLevel) (hy : y < l) :
    u - l < intervalScore αLevel l u y := by
  rw [intervalScore_def]
  have hdiv : 0 < 2 / αLevel := div_pos (by norm_num) hα
  have h1 : 0 < (2 / αLevel) * max (l - y) 0 :=
    mul_pos hdiv (lt_of_lt_of_le (sub_pos.mpr hy) (le_max_left _ _))
  have h2 : 0 ≤ (2 / αLevel) * max (y - u) 0 := mul_nonneg hdiv.le (le_max_right _ _)
  linarith

/-- Strict upper-tail miscoverage penalty: for `0 < αLevel` and `u < y`,
`u - l < PaperLib.Statistics.intervalScore αLevel l u y`. -/
theorem intervalScore_gt_width_of_gt {αLevel l u y : ℝ} (hα : 0 < αLevel) (hy : u < y) :
    u - l < intervalScore αLevel l u y := by
  rw [intervalScore_def]
  have hdiv : 0 < 2 / αLevel := div_pos (by norm_num) hα
  have h1 : 0 ≤ (2 / αLevel) * max (l - y) 0 := mul_nonneg hdiv.le (le_max_right _ _)
  have h2 : 0 < (2 / αLevel) * max (y - u) 0 :=
    mul_pos hdiv (lt_of_lt_of_le (sub_pos.mpr hy) (le_max_left _ _))
  linarith

end IntervalScore

section MeanIntervalScore

/-- Empirical mean interval score over a finite sample `s : Finset ι`
(totalized to `0` when `s = ∅` via division by `0`, and via `2 / 0 = 0` when `αLevel = 0`). -/
noncomputable def meanIntervalScore {ι : Type*} (s : Finset ι) (αLevel : ℝ) (l u y : ι → ℝ) :
    ℝ :=
  (∑ i ∈ s, intervalScore αLevel (l i) (u i) (y i)) / (s.card : ℝ)

/-- Definitional unfolding of `PaperLib.Statistics.meanIntervalScore`. -/
lemma meanIntervalScore_def {ι : Type*} (s : Finset ι) (αLevel : ℝ) (l u y : ι → ℝ) :
    meanIntervalScore s αLevel l u y =
      (∑ i ∈ s, intervalScore αLevel (l i) (u i) (y i)) / (s.card : ℝ) := by
  rfl

/-- Empty-sample value: `PaperLib.Statistics.meanIntervalScore` on `∅` evaluates to `0` by
totalized division. -/
@[simp]
lemma meanIntervalScore_empty {ι : Type*} (αLevel : ℝ) (l u y : ι → ℝ) :
    meanIntervalScore (∅ : Finset ι) αLevel l u y = 0 := by
  rw [meanIntervalScore_def, Finset.sum_empty, zero_div]

/-- Nonnegativity of `PaperLib.Statistics.meanIntervalScore` when `0 ≤ αLevel` and
`l i ≤ u i` for every `i ∈ s` (including `s = ∅` and `αLevel = 0` under totalized division). -/
theorem meanIntervalScore_nonneg {ι : Type*} (s : Finset ι) {αLevel : ℝ} (hα : 0 ≤ αLevel)
    {l u : ι → ℝ} (hlu : ∀ i ∈ s, l i ≤ u i) (y : ι → ℝ) :
    0 ≤ meanIntervalScore s αLevel l u y := by
  rw [meanIntervalScore_def]
  exact div_nonneg (Finset.sum_nonneg fun i hi ↦ intervalScore_nonneg hα (hlu i hi))
    (Nat.cast_nonneg _)

/-- Lower bound on `PaperLib.Statistics.meanIntervalScore` by the empirical mean interval width
when `0 ≤ αLevel` (including `s = ∅` and `αLevel = 0` under totalized division). -/
theorem meanIntervalScore_ge_meanWidth {ι : Type*} (s : Finset ι) {αLevel : ℝ} (hα : 0 ≤ αLevel)
    (l u y : ι → ℝ) :
    (∑ i ∈ s, (u i - l i)) / (s.card : ℝ) ≤ meanIntervalScore s αLevel l u y := by
  rw [meanIntervalScore_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  rw [intervalScore_def]
  have hdiv : 0 ≤ 2 / αLevel := div_nonneg (by norm_num) hα
  have h1 : 0 ≤ (2 / αLevel) * max (l i - y i) 0 := mul_nonneg hdiv (le_max_right _ _)
  have h2 : 0 ≤ (2 / αLevel) * max (y i - u i) 0 := mul_nonneg hdiv (le_max_right _ _)
  linarith

/-- Exact empirical mean width equality when every observation `y i` for `i ∈ s` lies inside
`[l i, u i]`. -/
theorem meanIntervalScore_eq_meanWidth_of_forall_mem_Icc {ι : Type*} (s : Finset ι)
    (αLevel : ℝ) {l u y : ι → ℝ} (hy : ∀ i ∈ s, y i ∈ Set.Icc (l i) (u i)) :
    meanIntervalScore s αLevel l u y = (∑ i ∈ s, (u i - l i)) / (s.card : ℝ) := by
  rw [meanIntervalScore_def]
  exact congrArg (· / (s.card : ℝ))
    (Finset.sum_congr rfl fun i hi ↦ intervalScore_eq_width_of_mem_Icc αLevel (hy i hi))

end MeanIntervalScore

private theorem exists_intervalScore_strict_penalty_witness :
    intervalScore (1 / 2) 1 3 2 = 2 ∧
      2 < intervalScore (1 / 2) 1 3 0 ∧ 2 < intervalScore (1 / 2) 1 3 4 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := intervalScore_eq_width_of_mem_Icc (1 / 2 : ℝ) (l := 1) (u := 3) (y := 2)
      ⟨by norm_num, by norm_num⟩
    linarith
  · have h := intervalScore_gt_width_of_lt (αLevel := 1 / 2) (l := 1) (u := 3) (y := 0)
      (by norm_num) (by norm_num)
    linarith
  · have h := intervalScore_gt_width_of_gt (αLevel := 1 / 2) (l := 1) (u := 3) (y := 4)
      (by norm_num) (by norm_num)
    linarith

end PaperLib.Statistics
