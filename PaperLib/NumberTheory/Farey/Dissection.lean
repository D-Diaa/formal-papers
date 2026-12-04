module

public import PaperLib.NumberTheory.Farey.Neighbors
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Farey Mediant Dissection of the Unit Interval and Sharp Rational Approximation

This module formalizes the Farey mediant dissection of `[0, 1]` attached to the Farey finite set
`Rat.fareyFinset N` and derives Dirichlet's sharp rational approximation theorem constructively
from sub-arc radius bounds:

- **Farey predecessors, mediant cutpoints, and arcs**: `Rat.fareyPred N r` selects the greatest
  element of `Rat.fareyFinset N` strictly below `r` (defaulting to `0` when empty), complementing
  `Rat.fareySucc` from `PaperLib.NumberTheory.Farey.Neighbors`, `Rat.fareyLeftCut N r` and
  `Rat.fareyRightCut N r` form the clamped mediant cutpoints in `ℚ`, and `Rat.fareyArc N r` forms
  the closed real interval `[fareyLeftCut N r, fareyRightCut N r] ⊆ ℝ`, with reflection symmetries
  under `r ↦ 1 - r` on `Rat.fareyFinset N` and concrete witnesses at order `N = 3`.
- **Boundary cutpoints and sharp sub-arc radius bounds**: explicit evaluations at `r = 0` and
  `r = 1` for `1 ≤ N`, consecutive-pair membership `(fareyPred N r, r) ∈ fareyConsecutivePairs N`
  and `(r, fareySucc N r) ∈ fareyConsecutivePairs N`, exact rational one-sided widths
  `1 / (r.den * ((fareyPred N r).den + r.den))` and `1 / (r.den * (r.den + (fareySucc N r).den))`,
  sharp two-sided bounds between `1 / (r.den * (r.den + N))` and `1 / (r.den * (N + 1))`, and the
  uniform radius estimate `|x - r| ≤ 1 / (r.den * (N + 1))` on `Rat.fareyArc N r`.
- **Exhaustive covering, interior disjointness, and Bochner integral partition**: for `1 ≤ N`,
  the closed Farey arcs cover `Set.Icc (0 : ℝ) 1`, satisfy `fareyRightCut N r ≤ fareyLeftCut N r'`
  for `r < r'` in `fareyFinset N` with equality iff `IsConsecutiveFarey N r r'`, have pairwise
  disjoint open interiors, have lengths summing to `1`, and partition Bochner interval integrals
  `∫ x in (0 : ℝ)..1, f x ∂μ` into sums over `r ∈ fareyFinset N`.
- **Dirichlet's sharp rational approximation via Farey dissection**: unit-interval Farey
  approximation on `[0, 1]`, integer-part shift witnesses `r₀ + ⌊x⌋` for arbitrary `x : ℝ`, and the
  sharp global approximation `|x - r| ≤ 1 / (r.den * (N + 1)) < 1 / r.den ^ 2` with `r.den ≤ N`
  (constructively recovering and sharpening `Real.exists_rat_abs_sub_le_and_den_le`).

## Main declarations

- `Rat.fareyPred`, `Rat.fareyLeftCut`, `Rat.fareyRightCut`, `Rat.fareyArc`:
  Farey predecessors, rational mediant cutpoints, and closed real Farey arcs.
- `Rat.fareyPred_one_sub`, `Rat.fareySucc_one_sub`, `Rat.fareyLeftCut_one_sub`,
  `Rat.fareyRightCut_one_sub`: reflection identities under `r ↦ 1 - r` on `Rat.fareyFinset N`.
- `Rat.fareyRightCut_zero_right`, `Rat.fareyPred_one_right`, `Rat.fareyLeftCut_one_right`:
  boundary predecessors and cutpoints at `0` and `1`.
- `Rat.isConsecutiveFarey_fareyPred`, `Rat.sub_fareyLeftCut_eq`, `Rat.le_sub_fareyLeftCut`,
  `Rat.sub_fareyLeftCut_le`, `Rat.fareySucc_mem_fareyConsecutivePairs`, `Rat.fareyRightCut_sub_eq`,
  `Rat.le_fareyRightCut_sub`, `Rat.fareyRightCut_sub_le`, `Rat.abs_sub_le_of_mem_fareyArc`:
  consecutive adjacency, exact one-sided widths, and sharp two-sided and uniform radius bounds.
- `Rat.biUnion_fareyArc`, `Rat.fareyRightCut_le_fareyLeftCut`,
  `Rat.fareyRightCut_eq_fareyLeftCut_iff`, `Rat.pairwiseDisjoint_Ioo_fareyCut`,
  `Rat.pairwiseDisjoint_interior_fareyArc`, `Rat.sum_fareyRightCut_sub_fareyLeftCut`,
  `Rat.intervalIntegral_zero_one_eq_sum_fareyCut`,
  `Rat.intervalIntegral_volume_zero_one_eq_sum_fareyCut`: unit-interval covering, cutpoint ordering
  and adjacency equality criterion, interior disjointness, length sum, and Bochner integral
  decomposition.
- `Rat.exists_mem_fareyFinset_abs_sub_le`, `Rat.exists_mem_fareyFinset_add_floor_abs_sub_le`,
  `Rat.exists_rat_den_le_and_abs_sub_le_and_lt_one_div_den_sq`: Dirichlet's sharp rational
  approximation on `[0, 1]` and on `ℝ`.
-/

public section

open scoped Finset

namespace Rat

/-! ### Farey Predecessors, Successors, Mediant Cutpoints, and Dissection Arcs -/

/-- The Farey predecessor `r_-` of `r : ℚ` at order `N : ℕ`: the greatest element of
`(fareyFinset N).filter (· < r)` when nonempty, and `0` otherwise. -/
def fareyPred (N : ℕ) (r : ℚ) : ℚ :=
  if h : ((fareyFinset N).filter (· < r)).Nonempty then
    ((fareyFinset N).filter (· < r)).max' h
  else
    0

/-- Explicit conditional `Finset.max'` formula for `Rat.fareyPred`. -/
lemma fareyPred_def (N : ℕ) (r : ℚ) :
    fareyPred N r =
      if h : ((fareyFinset N).filter (· < r)).Nonempty then
        ((fareyFinset N).filter (· < r)).max' h
      else
        0 := by
  rfl

/-- At order `0`, `Rat.fareyPred 0 r = 0` for every rational `r`. -/
@[simp, grind =]
lemma fareyPred_zero_left (r : ℚ) : fareyPred 0 r = 0 := by
  simp [fareyPred_def]

/-- When `r ≤ 0`, no element of `Rat.fareyFinset N` is strictly less than `r`, so
`fareyPred N r = 0`. -/
lemma fareyPred_of_nonpos {N : ℕ} {r : ℚ} (hr : r ≤ 0) : fareyPred N r = 0 := by
  rw [fareyPred_def, dite_eq_right]
  rintro ⟨p, hp⟩
  rw [Finset.mem_filter, mem_fareyFinset] at hp
  linarith [hp.1.1.1, hp.2]

/-- At `r = 0`, `Rat.fareyPred N 0 = 0` for every order `N`. -/
@[simp, grind =]
lemma fareyPred_zero (N : ℕ) : fareyPred N 0 = 0 :=
  fareyPred_of_nonpos le_rfl

/-- For `r ∈ fareyFinset N` with `0 < r`, `(fareyPred N r, r)` is consecutive in
`Rat.fareyFinset N`. -/
theorem isConsecutiveFarey_fareyPred {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr0 : 0 < r) :
    IsConsecutiveFarey N (fareyPred N r) r := by
  have hN : 1 ≤ N := r.den_pos.trans_le (mem_fareyFinset.mp hr).2
  have hne : ((fareyFinset N).filter (· < r)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨zero_mem_fareyFinset hN, hr0⟩⟩
  rw [fareyPred_def, dite_eq_left hne]
  rcases Finset.mem_filter.mp (((fareyFinset N).filter (· < r)).max'_mem hne) with ⟨hpN, hpr⟩
  refine isConsecutiveFarey_iff.mpr ⟨hpN, hr, hpr, fun s hs ⟨hps, hsr⟩ ↦ ?_⟩
  exact not_le_of_gt hps (Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, hsr⟩))

/-- Reflection identity relating `Rat.fareyPred` and `Rat.fareySucc` under `r ↦ 1 - r` for
`r ∈ fareyFinset N` with `r < 1`. -/
theorem fareyPred_one_sub {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr1 : r < 1) :
    fareyPred N (1 - r) = 1 - fareySucc N r := by
  have hr_ho : r ∈ fareyHalfOpenFinset N := by
    rw [mem_fareyHalfOpenFinset]
    exact ⟨⟨(mem_fareyFinset.mp hr).1.1, hr1⟩, (mem_fareyFinset.mp hr).2⟩
  have hpred := isConsecutiveFarey_fareyPred (one_sub_mem_fareyFinset_iff.mpr hr) (sub_pos.mpr hr1)
  have hsucc := isConsecutiveFarey_one_sub_iff.mpr (isConsecutiveFarey_fareySucc hr_ho)
  exact left_eq_of_isConsecutiveFarey hpred hsucc

/-- Reflection identity for `Rat.fareySucc` under `r ↦ 1 - r` for `r ∈ fareyFinset N` with
`0 < r`. -/
theorem fareySucc_one_sub {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr0 : 0 < r) :
    fareySucc N (1 - r) = 1 - fareyPred N r := by
  have h := fareyPred_one_sub (one_sub_mem_fareyFinset_iff.mpr hr) (by linarith)
  rw [sub_sub_cancel] at h
  linarith

/-- The left rational Farey mediant cutpoint `α_N^-(r)`: `0` for `r ≤ 0`, and
`mediant (fareyPred N r) r` for `0 < r`. -/
def fareyLeftCut (N : ℕ) (r : ℚ) : ℚ :=
  if r ≤ 0 then 0 else mediant (fareyPred N r) r

/-- Explicit conditional formula for `Rat.fareyLeftCut`. -/
lemma fareyLeftCut_def (N : ℕ) (r : ℚ) :
    fareyLeftCut N r = if r ≤ 0 then 0 else mediant (fareyPred N r) r := by
  rfl

/-- The right rational Farey mediant cutpoint `α_N^+(r)`: `1` for `1 ≤ r`, and
`mediant r (fareySucc N r)` for `r < 1`. -/
def fareyRightCut (N : ℕ) (r : ℚ) : ℚ :=
  if 1 ≤ r then 1 else mediant r (fareySucc N r)

/-- Explicit conditional formula for `Rat.fareyRightCut`. -/
lemma fareyRightCut_def (N : ℕ) (r : ℚ) :
    fareyRightCut N r = if 1 ≤ r then 1 else mediant r (fareySucc N r) := by
  rfl

/-- For `r ≤ 0`, the left Farey mediant cutpoint `Rat.fareyLeftCut N r` equals `0`. -/
lemma fareyLeftCut_of_nonpos {N : ℕ} {r : ℚ} (hr : r ≤ 0) : fareyLeftCut N r = 0 :=
  ite_eq_left hr

/-- At `r = 0`, the left Farey mediant cutpoint `Rat.fareyLeftCut N 0` equals `0`. -/
@[simp, grind =]
lemma fareyLeftCut_zero (N : ℕ) : fareyLeftCut N 0 = 0 :=
  fareyLeftCut_of_nonpos le_rfl

/-- For `0 < r`, `Rat.fareyLeftCut N r` equals the mediant `mediant (fareyPred N r) r`. -/
lemma fareyLeftCut_of_pos {N : ℕ} {r : ℚ} (hr : 0 < r) :
    fareyLeftCut N r = mediant (fareyPred N r) r :=
  ite_eq_right hr.not_ge

/-- For `1 ≤ r`, the right Farey mediant cutpoint `Rat.fareyRightCut N r` equals `1`. -/
lemma fareyRightCut_of_one_le {N : ℕ} {r : ℚ} (hr : 1 ≤ r) : fareyRightCut N r = 1 :=
  ite_eq_left hr

/-- At `r = 1`, the right Farey mediant cutpoint `Rat.fareyRightCut N 1` equals `1`. -/
@[simp, grind =]
lemma fareyRightCut_one (N : ℕ) : fareyRightCut N 1 = 1 :=
  fareyRightCut_of_one_le le_rfl

/-- For `r < 1`, `Rat.fareyRightCut N r` equals the mediant `mediant r (fareySucc N r)`. -/
lemma fareyRightCut_of_lt_one {N : ℕ} {r : ℚ} (hr : r < 1) :
    fareyRightCut N r = mediant r (fareySucc N r) :=
  ite_eq_right hr.not_ge

/-- Reflection identity relating `Rat.fareyLeftCut` and `Rat.fareyRightCut` under `r ↦ 1 - r` on
`Rat.fareyFinset N`. -/
theorem fareyLeftCut_one_sub {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    fareyLeftCut N (1 - r) = 1 - fareyRightCut N r := by
  by_cases hr1 : 1 ≤ r
  · rw [fareyLeftCut_of_nonpos (sub_nonpos.mpr hr1), fareyRightCut_of_one_le hr1, sub_self]
  · have hr_lt : r < 1 := not_le.mp hr1
    rw [fareyLeftCut_of_pos (sub_pos.mpr hr_lt), fareyRightCut_of_lt_one hr_lt,
      fareyPred_one_sub hr hr_lt, mediant_one_sub]

/-- Reflection identity for `Rat.fareyRightCut` under `r ↦ 1 - r` on `Rat.fareyFinset N`. -/
theorem fareyRightCut_one_sub {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    fareyRightCut N (1 - r) = 1 - fareyLeftCut N r := by
  have h := fareyLeftCut_one_sub (one_sub_mem_fareyFinset_iff.mpr hr)
  rw [sub_sub_cancel] at h
  linarith

/-- The closed Farey mediant dissection arc `[fareyLeftCut N r, fareyRightCut N r] ⊆ ℝ`. -/
def fareyArc (N : ℕ) (r : ℚ) : Set ℝ :=
  Set.Icc (fareyLeftCut N r : ℝ) (fareyRightCut N r : ℝ)

/-- Explicit `Set.Icc` definition of `Rat.fareyArc`. -/
lemma fareyArc_def (N : ℕ) (r : ℚ) :
    fareyArc N r = Set.Icc (fareyLeftCut N r : ℝ) (fareyRightCut N r : ℝ) := by
  rfl

/-- Membership characterization for `Rat.fareyArc N r`. -/
@[simp, grind =]
lemma mem_fareyArc {N : ℕ} {r : ℚ} {x : ℝ} :
    x ∈ fareyArc N r ↔ (fareyLeftCut N r : ℝ) ≤ x ∧ x ≤ (fareyRightCut N r : ℝ) :=
  Set.mem_Icc

/-- Concrete evaluation at order `3` and `r = 1 / 2`: `fareyPred 3 (1 / 2) = 1 / 3`. -/
lemma fareyPred_three_one_half : fareyPred 3 (1 / 2) = 1 / 3 := by
  have hne : ((fareyFinset 3).filter (· < (1 / 2 : ℚ))).Nonempty :=
    ⟨1 / 3, Finset.mem_filter.mpr ⟨by rw [fareyFinset_three]; simp, by norm_num⟩⟩
  rw [fareyPred_def, dite_eq_left hne]
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun p hp ↦ ?_
    rw [Finset.mem_filter, fareyFinset_three] at hp
    rcases hp with ⟨hp1, hp2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
    rcases hp1 with rfl | rfl | rfl | rfl | rfl <;> linarith
  · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨by rw [fareyFinset_three]; simp, by norm_num⟩)

/-- Concrete evaluation at order `3` and `r = 1 / 2`: `fareySucc 3 (1 / 2) = 2 / 3`. -/
lemma fareySucc_three_one_half : fareySucc 3 (1 / 2) = 2 / 3 := by
  have hmem : (1 / 2 : ℚ) ∈ fareyFinset 3 := by rw [fareyFinset_three]; simp
  have h : (1 / 2 : ℚ) = 1 - 1 / 2 := by norm_num
  rw [h, fareySucc_one_sub hmem (by norm_num), fareyPred_three_one_half]
  norm_num

/-- Concrete evaluation at order `3` and `r = 1 / 2`: `fareyLeftCut 3 (1 / 2) = 2 / 5`. -/
lemma fareyLeftCut_three_one_half : fareyLeftCut 3 (1 / 2) = 2 / 5 := by
  rw [fareyLeftCut_of_pos (by norm_num), fareyPred_three_one_half, mediant_one_third_one_half]

/-- Concrete evaluation at order `3` and `r = 1 / 2`: `fareyRightCut 3 (1 / 2) = 3 / 5`. -/
lemma fareyRightCut_three_one_half : fareyRightCut 3 (1 / 2) = 3 / 5 := by
  have hmem : (1 / 2 : ℚ) ∈ fareyFinset 3 := by rw [fareyFinset_three]; simp
  have h : (1 / 2 : ℚ) = 1 - 1 / 2 := by norm_num
  rw [h, fareyRightCut_one_sub hmem, fareyLeftCut_three_one_half]
  norm_num

/-- Concrete positive witness: `(1 / 2 : ℝ) ∈ fareyArc 3 (1 / 2)`. -/
lemma one_half_mem_fareyArc_three_one_half : (1 / 2 : ℝ) ∈ fareyArc 3 (1 / 2) := by
  rw [mem_fareyArc, fareyLeftCut_three_one_half, fareyRightCut_three_one_half]
  norm_num

/-- Concrete negative witness: `(0 : ℝ) ∉ fareyArc 3 (1 / 2)`. -/
lemma zero_notMem_fareyArc_three_one_half : (0 : ℝ) ∉ fareyArc 3 (1 / 2) := by
  rw [mem_fareyArc, fareyLeftCut_three_one_half]
  norm_num

/-- Non-vacuity witness for membership in `Rat.fareyArc`. -/
lemma exists_mem_fareyArc : ∃ N : ℕ, ∃ r : ℚ, ∃ x : ℝ, x ∈ fareyArc N r :=
  ⟨3, 1 / 2, 1 / 2, one_half_mem_fareyArc_three_one_half⟩

/-- Non-tautology witness for non-membership in `Rat.fareyArc`. -/
lemma exists_notMem_fareyArc : ∃ N : ℕ, ∃ r : ℚ, ∃ x : ℝ, x ∉ fareyArc N r :=
  ⟨3, 1 / 2, 0, zero_notMem_fareyArc_three_one_half⟩

/-! ### Boundary Cutpoints and Sharp Sub-Arc Radius Bounds -/

/-- For `1 ≤ N`, the right Farey cutpoint at `0` is `1 / (N + 1)`. -/
theorem fareyRightCut_zero_right {N : ℕ} (hN : 1 ≤ N) :
    fareyRightCut N 0 = 1 / ((N : ℚ) + 1) := by
  have hN_posZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hnum : (1 / (N : ℚ)).num = 1 := by
    simpa using num_div_eq_of_isCoprime hN_posZ isCoprime_one_left
  have hden : (1 / (N : ℚ)).den = N := by
    apply Int.ofNat_inj.mp
    simpa using den_div_eq_of_isCoprime hN_posZ isCoprime_one_left
  rw [fareyRightCut_of_lt_one zero_lt_one, fareySucc_zero hN, mediant_def, hnum, hden]
  simp [add_comm]

/-- For `1 ≤ N`, the Farey predecessor of `1` in `Rat.fareyFinset N` is `(N - 1) / N`. -/
theorem fareyPred_one_right {N : ℕ} (hN : 1 ≤ N) :
    fareyPred N 1 = ((N : ℚ) - 1) / (N : ℚ) := by
  have hN_ne : (N : ℚ) ≠ 0 := by positivity
  have h := fareyPred_one_sub (zero_mem_fareyFinset hN) zero_lt_one
  rw [sub_zero, fareySucc_zero hN] at h
  rw [h]
  field_simp [hN_ne]

/-- For `1 ≤ N`, the left Farey cutpoint at `1` is `N / (N + 1)`. -/
theorem fareyLeftCut_one_right {N : ℕ} (hN : 1 ≤ N) :
    fareyLeftCut N 1 = (N : ℚ) / ((N : ℚ) + 1) := by
  have hN1_ne : (N : ℚ) + 1 ≠ 0 := by positivity
  have h1 : (1 : ℚ) = 1 - 0 := by ring
  rw [h1, fareyLeftCut_one_sub (zero_mem_fareyFinset hN), fareyRightCut_zero_right hN]
  field_simp [hN1_ne]
  ring

/-- For `r ∈ fareyFinset N` with `0 < r`, `(fareyPred N r, r) ∈ fareyConsecutivePairs N`. -/
theorem fareyPred_mem_fareyConsecutivePairs {N : ℕ} {r : ℚ}
    (hr : r ∈ fareyFinset N) (hr0 : 0 < r) :
    (fareyPred N r, r) ∈ fareyConsecutivePairs N :=
  mem_fareyConsecutivePairs.mpr (isConsecutiveFarey_fareyPred hr hr0)

/-- Exact left sub-arc width in `ℚ`: for `r ∈ fareyFinset N` with `0 < r`,
`r - fareyLeftCut N r = 1 / (r.den * ((fareyPred N r).den + r.den))`. -/
theorem sub_fareyLeftCut_eq {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr0 : 0 < r) :
    r - fareyLeftCut N r = 1 / ((r.den : ℚ) * (((fareyPred N r).den : ℚ) + (r.den : ℚ))) := by
  rw [fareyLeftCut_of_pos hr0]
  exact (isConsecutiveFarey_fareyPred hr hr0).areFareyNeighbors.right_sub_mediant

/-- Sharp lower bound on `r - fareyLeftCut N r`: for `r ∈ fareyFinset N` with `0 < r`,
`1 / (r.den * (r.den + N)) ≤ r - fareyLeftCut N r`. -/
theorem le_sub_fareyLeftCut {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr0 : 0 < r) :
    1 / ((r.den : ℚ) * ((r.den : ℚ) + (N : ℚ))) ≤ r - fareyLeftCut N r := by
  have hcon := isConsecutiveFarey_fareyPred hr hr0
  have hp_den : (fareyPred N r).den ≤ N := (mem_fareyFinset.mp hcon.left_mem).2
  have hden_pos : (0 : ℚ) < (r.den : ℚ) * (((fareyPred N r).den : ℚ) + (r.den : ℚ)) :=
    mul_pos (Nat.cast_pos.mpr r.den_pos)
      (add_pos (Nat.cast_pos.mpr (fareyPred N r).den_pos) (Nat.cast_pos.mpr r.den_pos))
  rw [sub_fareyLeftCut_eq hr hr0]
  refine one_div_le_one_div_of_le hden_pos ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r.den)
  linarith [(Nat.cast_le (α := ℚ)).mpr hp_den]

/-- Sharp upper bound on `r - fareyLeftCut N r`: for `r ∈ fareyFinset N` with `0 < r`,
`r - fareyLeftCut N r ≤ 1 / (r.den * (N + 1))`. -/
theorem sub_fareyLeftCut_le {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr0 : 0 < r) :
    r - fareyLeftCut N r ≤ 1 / ((r.den : ℚ) * ((N : ℚ) + 1)) := by
  have hcon := isConsecutiveFarey_fareyPred hr hr0
  have hsum : N + 1 ≤ (fareyPred N r).den + r.den := hcon.lt_add_den
  have hN1_pos : (0 : ℚ) < (r.den : ℚ) * ((N : ℚ) + 1) :=
    mul_pos (Nat.cast_pos.mpr r.den_pos) (by positivity)
  rw [sub_fareyLeftCut_eq hr hr0]
  refine one_div_le_one_div_of_le hN1_pos ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r.den)
  exact_mod_cast hsum

private lemma mem_fareyHalfOpenFinset_of_lt_one {N : ℕ} {r : ℚ}
    (hr : r ∈ fareyFinset N) (hr1 : r < 1) : r ∈ fareyHalfOpenFinset N := by
  rw [mem_fareyHalfOpenFinset]
  exact ⟨⟨(mem_fareyFinset.mp hr).1.1, hr1⟩, (mem_fareyFinset.mp hr).2⟩

/-- For `r ∈ fareyFinset N` with `r < 1`, `(r, fareySucc N r) ∈ fareyConsecutivePairs N`. -/
theorem fareySucc_mem_fareyConsecutivePairs {N : ℕ} {r : ℚ}
    (hr : r ∈ fareyFinset N) (hr1 : r < 1) :
    (r, fareySucc N r) ∈ fareyConsecutivePairs N :=
  mem_fareyConsecutivePairs.mpr
    (isConsecutiveFarey_fareySucc (mem_fareyHalfOpenFinset_of_lt_one hr hr1))

/-- Exact right sub-arc width in `ℚ`: for `r ∈ fareyFinset N` with `r < 1`,
`fareyRightCut N r - r = 1 / (r.den * (r.den + (fareySucc N r).den))`. -/
theorem fareyRightCut_sub_eq {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr1 : r < 1) :
    fareyRightCut N r - r = 1 / ((r.den : ℚ) * ((r.den : ℚ) + ((fareySucc N r).den : ℚ))) := by
  rw [fareyRightCut_of_lt_one hr1]
  exact (isConsecutiveFarey_fareySucc (mem_fareyHalfOpenFinset_of_lt_one hr hr1)).areFareyNeighbors
    |>.mediant_sub_left

/-- Sharp lower bound on `fareyRightCut N r - r`: for `r ∈ fareyFinset N` with `r < 1`,
`1 / (r.den * (r.den + N)) ≤ fareyRightCut N r - r`. -/
theorem le_fareyRightCut_sub {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr1 : r < 1) :
    1 / ((r.den : ℚ) * ((r.den : ℚ) + (N : ℚ))) ≤ fareyRightCut N r - r := by
  have h1r_den : (1 - r).den = r.den := by
    have heq : (1 : ℚ) - r = -r + (1 : ℤ) := by push_cast; ring
    rw [heq, Rat.add_intCast_den, Rat.neg_den]
  have h := le_sub_fareyLeftCut (one_sub_mem_fareyFinset_iff.mpr hr) (sub_pos.mpr hr1)
  rw [h1r_den, fareyLeftCut_one_sub hr] at h
  linarith

/-- Sharp upper bound on `fareyRightCut N r - r`: for `r ∈ fareyFinset N` with `r < 1`,
`fareyRightCut N r - r ≤ 1 / (r.den * (N + 1))`. -/
theorem fareyRightCut_sub_le {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) (hr1 : r < 1) :
    fareyRightCut N r - r ≤ 1 / ((r.den : ℚ) * ((N : ℚ) + 1)) := by
  have h1r_den : (1 - r).den = r.den := by
    have heq : (1 : ℚ) - r = -r + (1 : ℤ) := by push_cast; ring
    rw [heq, Rat.add_intCast_den, Rat.neg_den]
  have h := sub_fareyLeftCut_le (one_sub_mem_fareyFinset_iff.mpr hr) (sub_pos.mpr hr1)
  rw [h1r_den, fareyLeftCut_one_sub hr] at h
  linarith

/-- Every `r ∈ fareyFinset N` satisfies `fareyLeftCut N r ≤ r`. -/
theorem fareyLeftCut_le_self {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    fareyLeftCut N r ≤ r := by
  rcases (mem_fareyFinset.mp hr).1.1.eq_or_lt with rfl | hr0
  · rw [fareyLeftCut_zero]
  · exact (mediant_lt (isConsecutiveFarey_fareyPred hr hr0).lt).le.trans_eq'
      (fareyLeftCut_of_pos hr0).symm

/-- Every `r ∈ fareyFinset N` satisfies `r ≤ fareyRightCut N r`. -/
theorem self_le_fareyRightCut {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    r ≤ fareyRightCut N r := by
  rcases (mem_fareyFinset.mp hr).1.2.lt_or_eq with hr1 | rfl
  · rw [fareyRightCut_of_lt_one hr1]
    exact (lt_mediant
      (isConsecutiveFarey_fareySucc (mem_fareyHalfOpenFinset_of_lt_one hr hr1)).lt).le
  · rw [fareyRightCut_one]

/-- Every `r ∈ fareyFinset N` lies inside its own closed Farey arc `fareyArc N r`. -/
theorem cast_mem_fareyArc {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    (r : ℝ) ∈ fareyArc N r :=
  mem_fareyArc.mpr ⟨Rat.cast_le.mpr (fareyLeftCut_le_self hr),
    Rat.cast_le.mpr (self_le_fareyRightCut hr)⟩

private lemma fareyLeftCut_nonneg {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    0 ≤ fareyLeftCut N r := by
  rcases (mem_fareyFinset.mp hr).1.1.eq_or_lt with rfl | hr0
  · rw [fareyLeftCut_zero]
  · rw [fareyLeftCut_of_pos hr0]
    have hcon := isConsecutiveFarey_fareyPred hr hr0
    exact (mem_fareyFinset.mp hcon.left_mem).1.1.trans (lt_mediant hcon.lt).le

private lemma fareyRightCut_le_one {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    fareyRightCut N r ≤ 1 := by
  rcases (mem_fareyFinset.mp hr).1.2.lt_or_eq with hr1 | rfl
  · rw [fareyRightCut_of_lt_one hr1]
    have hcon := isConsecutiveFarey_fareySucc (mem_fareyHalfOpenFinset_of_lt_one hr hr1)
    exact (mediant_lt hcon.lt).le.trans (mem_fareyFinset.mp hcon.right_mem).1.2
  · rw [fareyRightCut_one]

/-- For `r ∈ fareyFinset N`, `fareyArc N r ⊆ Set.Icc (0 : ℝ) 1`. -/
theorem fareyArc_subset_Icc {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    fareyArc N r ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  rw [mem_fareyArc] at hx
  exact ⟨(Rat.cast_nonneg.mpr (fareyLeftCut_nonneg hr)).trans hx.1,
    hx.2.trans (by exact_mod_cast fareyRightCut_le_one hr)⟩

/-- Uniform sub-arc radius bound: for `r ∈ fareyFinset N` and `x ∈ fareyArc N r`,
`|x - r| ≤ 1 / (r.den * (N + 1))`. -/
theorem abs_sub_le_of_mem_fareyArc {N : ℕ} {r : ℚ} {x : ℝ}
    (hr : r ∈ fareyFinset N) (hx : x ∈ fareyArc N r) :
    |x - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * ((N : ℝ) + 1)) := by
  rw [mem_fareyArc] at hx
  have hleftQ : r - fareyLeftCut N r ≤ 1 / ((r.den : ℚ) * ((N : ℚ) + 1)) := by
    rcases (mem_fareyFinset.mp hr).1.1.eq_or_lt with rfl | hr0
    · rw [fareyLeftCut_zero, sub_zero]
      positivity
    · exact sub_fareyLeftCut_le hr hr0
  have hrightQ : fareyRightCut N r - r ≤ 1 / ((r.den : ℚ) * ((N : ℚ) + 1)) := by
    rcases (mem_fareyFinset.mp hr).1.2.lt_or_eq with hr1 | rfl
    · exact fareyRightCut_sub_le hr hr1
    · rw [fareyRightCut_one, sub_self]
      positivity
  have hleftR : (r : ℝ) - (fareyLeftCut N r : ℝ) ≤ 1 / ((r.den : ℝ) * ((N : ℝ) + 1)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hleftQ
    push_cast at h
    exact h
  have hrightR : (fareyRightCut N r : ℝ) - (r : ℝ) ≤ 1 / ((r.den : ℝ) * ((N : ℝ) + 1)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hrightQ
    push_cast at h
    exact h
  rw [abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-! ### Exhaustive Covering, Interior Disjointness, and Integral Partition -/

/-- Monotonicity of Farey cutpoints across ordered Farey fractions: for `r, r' ∈ fareyFinset N`
with `r < r'`, `fareyRightCut N r ≤ fareyLeftCut N r'`. -/
theorem fareyRightCut_le_fareyLeftCut {N : ℕ} {r r' : ℚ}
    (hr : r ∈ fareyFinset N) (hr' : r' ∈ fareyFinset N) (hlt : r < r') :
    fareyRightCut N r ≤ fareyLeftCut N r' := by
  have hr1 : r < 1 := hlt.trans_le (mem_fareyFinset.mp hr').1.2
  have hr'0 : 0 < r' := (mem_fareyFinset.mp hr).1.1.trans_lt hlt
  have hsucc := isConsecutiveFarey_fareySucc (mem_fareyHalfOpenFinset_of_lt_one hr hr1)
  have hpred := isConsecutiveFarey_fareyPred hr' hr'0
  rw [fareyRightCut_of_lt_one hr1, fareyLeftCut_of_pos hr'0]
  by_cases hcon : IsConsecutiveFarey N r r'
  · have h1 : fareySucc N r = r' := IsConsecutiveFarey.right_eq_of_isConsecutiveFarey hsucc hcon
    have h2 : fareyPred N r' = r := left_eq_of_isConsecutiveFarey hpred hcon
    rw [h1, h2]
  · simp only [isConsecutiveFarey_iff, hr, hr', hlt, true_and, not_forall, not_not] at hcon
    rcases hcon with ⟨s, hs, hrs, hsr'⟩
    have hsucc_le : fareySucc N r ≤ s := by
      by_contra! hgt
      exact hsucc.not_between hs ⟨hrs, hgt⟩
    have hle_pred : s ≤ fareyPred N r' := by
      by_contra! hlt'
      exact hpred.not_between hs ⟨hlt', hsr'⟩
    exact ((mediant_lt hsucc.lt).le.trans (hsucc_le.trans hle_pred)).trans (lt_mediant hpred.lt).le

/-- Adjacency equality criterion for Farey cutpoints: for `r, r' ∈ fareyFinset N` with `r < r'`,
`fareyRightCut N r = fareyLeftCut N r'` if and only if `IsConsecutiveFarey N r r'`. -/
theorem fareyRightCut_eq_fareyLeftCut_iff {N : ℕ} {r r' : ℚ}
    (hr : r ∈ fareyFinset N) (hr' : r' ∈ fareyFinset N) (hlt : r < r') :
    fareyRightCut N r = fareyLeftCut N r' ↔ IsConsecutiveFarey N r r' := by
  have hr1 : r < 1 := hlt.trans_le (mem_fareyFinset.mp hr').1.2
  have hr'0 : 0 < r' := (mem_fareyFinset.mp hr).1.1.trans_lt hlt
  have hsucc := isConsecutiveFarey_fareySucc (mem_fareyHalfOpenFinset_of_lt_one hr hr1)
  have hpred := isConsecutiveFarey_fareyPred hr' hr'0
  constructor
  · intro heq
    by_contra hcon
    simp only [isConsecutiveFarey_iff, hr, hr', hlt, true_and, not_forall, not_not] at hcon
    rcases hcon with ⟨s, hs, hrs, hsr'⟩
    have hsucc_le : fareySucc N r ≤ s := by
      by_contra! hgt
      exact hsucc.not_between hs ⟨hrs, hgt⟩
    have hle_pred : s ≤ fareyPred N r' := by
      by_contra! hlt'
      exact hpred.not_between hs ⟨hlt', hsr'⟩
    rw [fareyRightCut_of_lt_one hr1, fareyLeftCut_of_pos hr'0] at heq
    linarith [mediant_lt hsucc.lt, lt_mediant hpred.lt]
  · intro hcon
    rw [fareyRightCut_of_lt_one hr1, fareyLeftCut_of_pos hr'0,
      IsConsecutiveFarey.right_eq_of_isConsecutiveFarey hsucc hcon,
      left_eq_of_isConsecutiveFarey hpred hcon]

/-- Finset-membership form of the Farey cutpoint adjacency equality criterion. -/
theorem fareyRightCut_eq_fareyLeftCut_iff_mem_fareyConsecutivePairs {N : ℕ} {r r' : ℚ}
    (hr : r ∈ fareyFinset N) (hr' : r' ∈ fareyFinset N) (hlt : r < r') :
    fareyRightCut N r = fareyLeftCut N r' ↔ (r, r') ∈ fareyConsecutivePairs N := by
  rw [mem_fareyConsecutivePairs, fareyRightCut_eq_fareyLeftCut_iff hr hr' hlt]

/-- Pairwise disjointness of the open Farey intervals `(fareyLeftCut N r, fareyRightCut N r)` for
distinct `r ∈ fareyFinset N`. -/
theorem pairwiseDisjoint_Ioo_fareyCut (N : ℕ) :
    (fareyFinset N : Set ℚ).PairwiseDisjoint
      (fun r ↦ Set.Ioo (fareyLeftCut N r : ℝ) (fareyRightCut N r : ℝ)) := by
  intro r hr r' hr' hne
  refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
  rcases hne.lt_or_gt with hlt | hgt
  · linarith [hx.2, hx'.1,
      (Rat.cast_le (K := ℝ)).mpr (fareyRightCut_le_fareyLeftCut hr hr' hlt)]
  · linarith [hx'.2, hx.1,
      (Rat.cast_le (K := ℝ)).mpr (fareyRightCut_le_fareyLeftCut hr' hr hgt)]

/-- Pairwise disjointness of the topological interiors `interior (fareyArc N r)` for distinct
`r ∈ fareyFinset N`. -/
theorem pairwiseDisjoint_interior_fareyArc (N : ℕ) :
    (fareyFinset N : Set ℚ).PairwiseDisjoint (fun r ↦ interior (fareyArc N r)) := by
  simpa only [fareyArc_def, interior_Icc] using pairwiseDisjoint_Ioo_fareyCut N

private def fareyCutSeq (N k : ℕ) : ℚ :=
  if hk : k < (fareyList N).length then
    fareyLeftCut N (fareyList N)[k]
  else
    1

private lemma fareyList_length_pos {N : ℕ} (hN : 1 ≤ N) : 0 < (fareyList N).length := by
  rw [length_fareyList_eq_add_one hN]; omega

private lemma fareyList_getElem_zero {N : ℕ} (hN : 1 ≤ N) :
    (fareyList N)[0]'(fareyList_length_pos hN) = 0 := by
  have h := fareyList_getElem?_zero hN
  rw [List.getElem?_eq_getElem (fareyList_length_pos hN)] at h
  exact Option.some.inj h

private lemma fareyList_getElem_last {N : ℕ} (hN : 1 ≤ N) :
    (fareyList N)[(fareyList N).length - 1]'(Nat.sub_lt (fareyList_length_pos hN) Nat.zero_lt_one) =
      1 := by
  have hne : fareyList N ≠ [] := List.ne_nil_of_length_pos (fareyList_length_pos hN)
  have h := fareyList_getLast? hN
  rw [List.getLast?_eq_some_getLast hne] at h
  simpa only [List.getLast_eq_getElem] using Option.some.inj h

private lemma fareyCutSeq_zero {N : ℕ} (hN : 1 ≤ N) : fareyCutSeq N 0 = 0 := by
  have hpos : 0 < (fareyList N).length := fareyList_length_pos hN
  rw [fareyCutSeq, dite_eq_left hpos, fareyList_getElem_zero hN, fareyLeftCut_zero]

private lemma fareyCutSeq_length (N : ℕ) : fareyCutSeq N (fareyList N).length = 1 := by
  simp [fareyCutSeq]

private lemma fareyCutSeq_succ_eq_rightCut {N k : ℕ} (hN : 1 ≤ N)
    (hk : k < (fareyList N).length) :
    fareyCutSeq N (k + 1) = fareyRightCut N (fareyList N)[k] := by
  by_cases hk1 : k + 1 < (fareyList N).length
  · rw [fareyCutSeq, dite_eq_left hk1]
    have hcon := isConsecutiveFarey_fareyList_getElem hk1
    exact ((fareyRightCut_eq_fareyLeftCut_iff hcon.left_mem hcon.right_mem hcon.lt).mpr hcon).symm
  · have hkeq : k = (fareyList N).length - 1 := by omega
    rw [fareyCutSeq, dite_eq_right hk1]
    subst hkeq
    rw [fareyList_getElem_last hN, fareyRightCut_one]

private lemma sum_fareyFinset_eq_sum_range_fareyList {M : Type*} [AddCommMonoid M]
    (N : ℕ) (g : ℚ → M) :
    ∑ r ∈ fareyFinset N, g r =
      ∑ k ∈ Finset.range (fareyList N).length,
        g (if hk : k < (fareyList N).length then (fareyList N)[k] else 0) := by
  symm
  have hinj := List.nodup_iff_injective_getElem.mp (sortedLT_fareyList N).nodup
  refine Finset.sum_bij (fun k hk ↦ (fareyList N)[k]'(Finset.mem_range.mp hk))
    (fun k hk ↦ mem_fareyList.mp (List.getElem_mem (Finset.mem_range.mp hk)))
    (fun i hi j hj hij ↦
      congrArg Fin.val (hinj (a₁ := ⟨i, Finset.mem_range.mp hi⟩)
        (a₂ := ⟨j, Finset.mem_range.mp hj⟩) hij))
    (fun r hr ↦ ?_)
    (fun k hk ↦ congrArg g (dite_eq_left (Finset.mem_range.mp hk)))
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_fareyList.mpr hr)
  exact ⟨k, Finset.mem_range.mpr hk, rfl⟩

/-- Exhaustive covering of the unit interval `[0, 1]` by the closed Farey arcs of order `N ≥ 1`. -/
theorem biUnion_fareyArc {N : ℕ} (hN : 1 ≤ N) :
    (⋃ r ∈ fareyFinset N, fareyArc N r) = Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun r hr ↦ fareyArc_subset_Icc hr
  · intro x hx
    rw [Set.mem_Icc] at hx
    set m := (fareyList N).length
    have hm_pos : 0 < m := fareyList_length_pos hN
    rcases hx.2.lt_or_eq with hx1 | rfl
    · set S := (Finset.range m).filter fun k ↦ (fareyCutSeq N k : ℝ) ≤ x
      have h0S : 0 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range, fareyCutSeq_zero hN, Rat.cast_zero]
        exact ⟨hm_pos, hx.1⟩
      set j := S.max' ⟨0, h0S⟩
      have hj_mem := Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)
      have hj_lt : j < m := Finset.mem_range.mp hj_mem.1
      have hx_upper : x ≤ (fareyCutSeq N (j + 1) : ℝ) := by
        by_cases hj1 : j + 1 < m
        · by_contra! hlt
          have hj1_mem : j + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hlt.le⟩
          exact Nat.not_succ_le_self j (S.le_max' (j + 1) hj1_mem)
        · have hjeq : j + 1 = m := by omega
          rw [hjeq, fareyCutSeq_length, Rat.cast_one]
          exact hx1.le
      refine Set.mem_iUnion₂.mpr ⟨(fareyList N)[j], mem_fareyList.mp (List.getElem_mem hj_lt), ?_⟩
      rw [mem_fareyArc]
      have hleft : fareyCutSeq N j = fareyLeftCut N (fareyList N)[j] := dite_eq_left hj_lt
      have hright := fareyCutSeq_succ_eq_rightCut hN hj_lt
      exact ⟨hleft ▸ hj_mem.2, hright ▸ hx_upper⟩
    · exact Set.mem_iUnion₂.mpr
        ⟨1, one_mem_fareyFinset hN, by simpa using cast_mem_fareyArc (one_mem_fareyFinset hN)⟩

/-- Exact length-partition sum in `ℚ`: for `1 ≤ N`, the rational widths of the Farey arcs of order
`N` sum to `1`. -/
theorem sum_fareyRightCut_sub_fareyLeftCut {N : ℕ} (hN : 1 ≤ N) :
    ∑ r ∈ fareyFinset N, (fareyRightCut N r - fareyLeftCut N r) = 1 := by
  rw [sum_fareyFinset_eq_sum_range_fareyList N (fun r ↦ fareyRightCut N r - fareyLeftCut N r)]
  have hcongr :
      ∑ k ∈ Finset.range (fareyList N).length,
          (fareyRightCut N (if hk : k < (fareyList N).length then (fareyList N)[k] else 0) -
            fareyLeftCut N (if hk : k < (fareyList N).length then (fareyList N)[k] else 0)) =
        ∑ k ∈ Finset.range (fareyList N).length, (fareyCutSeq N (k + 1) - fareyCutSeq N k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < (fareyList N).length := Finset.mem_range.mp hk
    rw [dite_eq_left hk', fareyCutSeq_succ_eq_rightCut hN hk']
    have hleft : fareyCutSeq N k = fareyLeftCut N (fareyList N)[k] := dite_eq_left hk'
    rw [hleft]
  rw [hcongr, Finset.sum_range_sub (fun k ↦ fareyCutSeq N k),
    fareyCutSeq_length, fareyCutSeq_zero hN, sub_zero]

/-- Exact length-partition sum in `ℝ`: for `1 ≤ N`, the real lengths of the Farey arcs of order `N`
sum to `1`. -/
theorem sum_cast_fareyRightCut_sub_fareyLeftCut {N : ℕ} (hN : 1 ≤ N) :
    ∑ r ∈ fareyFinset N, ((fareyRightCut N r : ℝ) - (fareyLeftCut N r : ℝ)) = 1 := by
  have hQ := congrArg (fun q : ℚ ↦ (q : ℝ)) (sum_fareyRightCut_sub_fareyLeftCut hN)
  simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_one] using hQ

/-- **Farey Mediant Dissection Integral Formula**: for `1 ≤ N`, every real normed space `E`, every
measure `μ` on `ℝ`, and every `f : ℝ → E` with `IntervalIntegrable f μ 0 1`, the interval integral
of `f` over `0..1` decomposes into the sum of interval integrals over the Farey arcs of order
`N`. -/
theorem intervalIntegral_zero_one_eq_sum_fareyCut {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 1 ≤ N) {μ : MeasureTheory.Measure ℝ} {f : ℝ → E}
    (hf : IntervalIntegrable f μ 0 1) :
    ∫ x in (0 : ℝ)..1, f x ∂μ =
      ∑ r ∈ fareyFinset N,
        ∫ x in (fareyLeftCut N r : ℝ)..(fareyRightCut N r : ℝ), f x ∂μ := by
  rw [sum_fareyFinset_eq_sum_range_fareyList N
    (fun r ↦ ∫ x in (fareyLeftCut N r : ℝ)..(fareyRightCut N r : ℝ), f x ∂μ)]
  have hcongr :
      ∑ k ∈ Finset.range (fareyList N).length,
          (∫ x in (fareyLeftCut N
              (if hk : k < (fareyList N).length then (fareyList N)[k] else 0) : ℝ)..
            (fareyRightCut N
              (if hk : k < (fareyList N).length then (fareyList N)[k] else 0) : ℝ), f x ∂μ) =
        ∑ k ∈ Finset.range (fareyList N).length,
          ∫ x in (fareyCutSeq N k : ℝ)..(fareyCutSeq N (k + 1) : ℝ), f x ∂μ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < (fareyList N).length := Finset.mem_range.mp hk
    have hleft : fareyCutSeq N k = fareyLeftCut N (fareyList N)[k] := dite_eq_left hk'
    rw [dite_eq_left hk', hleft, fareyCutSeq_succ_eq_rightCut hN hk']
  rw [hcongr]
  have hint : ∀ k < (fareyList N).length,
      IntervalIntegrable f μ (fareyCutSeq N k : ℝ) (fareyCutSeq N (k + 1) : ℝ) := by
    intro k hk
    have hmem : (fareyList N)[k] ∈ fareyFinset N := mem_fareyList.mp (List.getElem_mem hk)
    have hleft : fareyCutSeq N k = fareyLeftCut N (fareyList N)[k] := dite_eq_left hk
    rw [hleft, fareyCutSeq_succ_eq_rightCut hN hk]
    have hle : (fareyLeftCut N (fareyList N)[k] : ℝ) ≤ (fareyRightCut N (fareyList N)[k] : ℝ) :=
      Rat.cast_le.mpr ((fareyLeftCut_le_self hmem).trans (self_le_fareyRightCut hmem))
    refine hf.mono ?_ le_rfl
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
    exact fareyArc_subset_Icc hmem
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k ↦ (fareyCutSeq N k : ℝ)) (f := f) (μ := μ) hint
  rw [hadj, fareyCutSeq_zero hN, fareyCutSeq_length, Rat.cast_zero, Rat.cast_one]

/-- Lebesgue specialization of `Rat.intervalIntegral_zero_one_eq_sum_fareyCut` on `[0, 1]`. -/
theorem intervalIntegral_volume_zero_one_eq_sum_fareyCut {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 1 ≤ N) {f : ℝ → E}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1) :
    ∫ x in (0 : ℝ)..1, f x =
      ∑ r ∈ fareyFinset N, ∫ x in (fareyLeftCut N r : ℝ)..(fareyRightCut N r : ℝ), f x :=
  intervalIntegral_zero_one_eq_sum_fareyCut hN hf

/-! ### Dirichlet's Sharp Rational Approximation via Farey Dissection -/

/-- Unit-interval Dirichlet approximation via Farey dissection: for `1 ≤ N` and `x ∈ [0, 1]`,
there exists `r ∈ fareyFinset N` with `|x - r| ≤ 1 / (r.den * (N + 1))`. -/
theorem exists_mem_fareyFinset_abs_sub_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ r ∈ fareyFinset N, |x - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * ((N : ℝ) + 1)) := by
  have hx_mem : x ∈ ⋃ r ∈ fareyFinset N, fareyArc N r := by
    rw [biUnion_fareyArc hN]
    exact ⟨hx0, hx1⟩
  rcases Set.mem_iUnion₂.mp hx_mem with ⟨r, hr, hxr⟩
  exact ⟨r, hr, abs_sub_le_of_mem_fareyArc hr hxr⟩

/-- Integer-part shift witness for Dirichlet's sharp rational approximation via Farey dissection:
for `1 ≤ N` and every `x : ℝ`, shifting a Farey approximant `r₀ ∈ fareyFinset N` of `Int.fract x`
by `⌊x⌋` satisfies `(r₀ + ⌊x⌋).den ≤ N` and
`|x - (r₀ + ⌊x⌋)| ≤ 1 / ((r₀ + ⌊x⌋).den * (N + 1))`. -/
theorem exists_mem_fareyFinset_add_floor_abs_sub_le {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    ∃ r₀ ∈ fareyFinset N,
      (r₀ + ⌊x⌋).den ≤ N ∧
        |x - ((r₀ + ⌊x⌋ : ℚ) : ℝ)| ≤ 1 / (((r₀ + ⌊x⌋).den : ℝ) * ((N : ℝ) + 1)) := by
  rcases exists_mem_fareyFinset_abs_sub_le hN (Int.fract_nonneg x) (Int.fract_lt_one x).le with
    ⟨r₀, hr₀, happrox⟩
  have hden : (r₀ + ⌊x⌋).den = r₀.den := Rat.add_intCast_den r₀ ⌊x⌋
  have hsub : x - ((r₀ + ⌊x⌋ : ℚ) : ℝ) = Int.fract x - (r₀ : ℝ) := by
    rw [Int.fract, Rat.cast_add, Rat.cast_intCast]
    ring
  refine ⟨r₀, hr₀, hden.trans_le (mem_fareyFinset.mp hr₀).2, ?_⟩
  rwa [hsub, hden]

/-- **Dirichlet's Sharp Rational Approximation Theorem via Farey Dissection**: for `1 ≤ N` and
every `x : ℝ`, there exists `r : ℚ` with `r.den ≤ N` such that
`|x - r| ≤ 1 / (r.den * (N + 1)) < 1 / r.den ^ 2`. This constructively recovers and sharpens
`Real.exists_rat_abs_sub_le_and_den_le` via the Farey mediant dissection of `[0, 1]`. -/
theorem exists_rat_den_le_and_abs_sub_le_and_lt_one_div_den_sq {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    ∃ r : ℚ,
      r.den ≤ N ∧
        |x - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * ((N : ℝ) + 1)) ∧
        1 / ((r.den : ℝ) * ((N : ℝ) + 1)) < 1 / (r.den : ℝ) ^ 2 := by
  rcases exists_mem_fareyFinset_add_floor_abs_sub_le hN x with ⟨r₀, -, hden, habs⟩
  set r : ℚ := r₀ + ⌊x⌋
  have hr_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have hr_lt : (r.den : ℝ) < (N : ℝ) + 1 := by
    have hle : (r.den : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hden
    linarith
  have hsq_lt : (r.den : ℝ) ^ 2 < (r.den : ℝ) * ((N : ℝ) + 1) := by
    rw [sq]
    exact mul_lt_mul_of_pos_left hr_lt hr_pos
  exact ⟨r, hden, habs, one_div_lt_one_div_of_lt (sq_pos_of_pos hr_pos) hsq_lt⟩

end Rat
