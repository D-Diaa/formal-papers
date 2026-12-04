/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.BalancedPath

import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Integer-Slope Lattice Paths and Huq's Generalized Chung–Feller Theorem

Counting `(0, 1)`-step flaws with respect to the integer-slope boundary `y = b * x` on East–North
lattice paths from `(0, 0)` to `(g, g * b)` (`b g : ℕ`), together with the cyclic-shift bijection
proving Huq's generalized Chung–Feller equidistribution theorem: for every `k ≤ g * b`, the slice
of paths with `k` step flaws has cardinality `(g * (b + 1)).choose g / (g * b + 1)`.

## Main declarations

- `Combinatorics.isIntegerSlopeStepFlaw`, `Combinatorics.integerSlopeStepFlaws`,
  `Combinatorics.integerSlopeStepFlaws_nil`, `Combinatorics.integerSlopeStepFlaws_head_succ`,
  `Combinatorics.integerSlopeStepFlaws_append_singleton`,
  `Combinatorics.integerSlopeStepFlaws_le`, `Combinatorics.integerSlopeStepFlaws_le_mul`,
  `Combinatorics.integerSlopeStepFlaws_one_eq_staircaseFlaws`,
  `Combinatorics.IntegerSlopeFlawSlice`,
  `Combinatorics.integerSlopeFlawSliceOneEquivFlawSlice`.
- `Combinatorics.slopeElev`, `Combinatorics.shiftDropSteps`, `Combinatorics.shiftDrop`,
  `Combinatorics.insertTrueAt`, `Combinatorics.cyclicShiftEquiv`, `Combinatorics.ltSlope`,
  `Combinatorics.integerSlopeStepFlaws_shiftDrop`, `Combinatorics.rankShift`.
- `Combinatorics.mul_card_integerSlopeFlawSlice`, `Combinatorics.dvd_choose_of_integerSlope`,
  `Combinatorics.card_integerSlopeFlawSlice`,
  `Combinatorics.isEmpty_integerSlopeFlawSlice_of_lt`.
- `Combinatorics.exists_integerSlopeStepFlaws_eq_two_pointFlaws_ne`,
  `Combinatorics.card_integerSlopeFlawSlice_two_two_one`,
  `Combinatorics.isEmpty_integerSlopeFlawSlice_two_two_five`.
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

/-! ### `(0, 1)`-Step Flaws for Slope `b` -/

/-- Boolean indicator testing whether step `i` of an East–North lattice path `P` from `(0, 0)` is
a `(0, 1)`-step flaw with respect to `y = b * x`: `i < P.steps.length`, step `i` is North (`true`),
and its starting vertex `(x, y)` satisfies `b * x ≤ y`. -/
def isIntegerSlopeStepFlaw (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (i : ℕ) : Bool :=
  if hi : i < P.steps.length then
    P.steps[i] && decide ((b : ℤ) * (P.vertex i).1 ≤ (P.vertex i).2)
  else false

/-- Definitional characterization of `isIntegerSlopeStepFlaw`. -/
theorem isIntegerSlopeStepFlaw_def (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (i : ℕ) :
    isIntegerSlopeStepFlaw b P i =
      if hi : i < P.steps.length then
        P.steps[i] && decide ((b : ℤ) * (P.vertex i).1 ≤ (P.vertex i).2)
      else false := rfl

/-- Characterization of `isIntegerSlopeStepFlaw b P i = true`. -/
@[simp, grind =] theorem isIntegerSlopeStepFlaw_eq_true (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (i : ℕ) :
    isIntegerSlopeStepFlaw b P i = true ↔
      ∃ hi : i < P.steps.length,
        P.steps[i] = true ∧ (b : ℤ) * (P.vertex i).1 ≤ (P.vertex i).2 := by
  rw [isIntegerSlopeStepFlaw_def]
  split_ifs with hi
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨hi, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨hlt, _⟩ ↦ False.elim (hi hlt)⟩

/-- `isIntegerSlopeStepFlaw` vanishes for indices at or beyond `P.steps.length`. -/
@[simp, grind =] theorem isIntegerSlopeStepFlaw_of_length_le (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) {i : ℕ} (hi : P.steps.length ≤ i) :
    isIntegerSlopeStepFlaw b P i = false := by
  rw [isIntegerSlopeStepFlaw_def, dite_eq_right_iff.mpr fun hlt ↦ False.elim (by omega)]

/-- Number of `(0, 1)`-step flaws of an East–North path `P` from `(0, 0)` with respect to the
line `y = b * x`. -/
def integerSlopeStepFlaws (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : ℕ :=
  #{i ∈ Finset.range P.steps.length | isIntegerSlopeStepFlaw b P i = true}

/-- Definitional characterization of `integerSlopeStepFlaws`. -/
theorem integerSlopeStepFlaws_def (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    integerSlopeStepFlaws b P =
      #{i ∈ Finset.range P.steps.length | isIntegerSlopeStepFlaw b P i = true} := rfl

/-- `Fin`-indexed filter characterization of `integerSlopeStepFlaws`. -/
theorem integerSlopeStepFlaws_eq_card_fin (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    integerSlopeStepFlaws b P = #{i : Fin P.steps.length |
      P.steps[i.1] = true ∧ (b : ℤ) * (P.vertex i.1).1 ≤ (P.vertex i.1).2} := by
  rw [integerSlopeStepFlaws_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.val_eq_of_eq h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, isIntegerSlopeStepFlaw_eq_true] at hi
    rcases hi with ⟨_, _, h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ?_⟩, rfl⟩
    exact (isIntegerSlopeStepFlaw_eq_true b P j.1).mpr ⟨j.2, hj⟩

/-- Any path with empty step list has `0` step flaws. -/
theorem integerSlopeStepFlaws_eq_zero_of_steps_nil (b : ℕ) {E : ℤ × ℤ}
    {P : PaperLib.CylindricPartition.LatticePath (0, 0) E} (h : P.steps = []) :
    integerSlopeStepFlaws b P = 0 := by
  simp [integerSlopeStepFlaws_def, h]

/-- The empty path `nilPath (0, 0)` has `0` step flaws. -/
@[simp, grind =] theorem integerSlopeStepFlaws_nil (b : ℕ) :
    integerSlopeStepFlaws b (PaperLib.CylindricPartition.LatticePath.nilPath (0, 0)) = 0 :=
  integerSlopeStepFlaws_eq_zero_of_steps_nil b rfl

/-- Prefix step recurrence for `integerSlopeStepFlaws` along `P.head`. -/
theorem integerSlopeStepFlaws_head_succ (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) {k : ℕ} (hk : k < P.steps.length) :
    integerSlopeStepFlaws b (P.head (k + 1)) =
      integerSlopeStepFlaws b (P.head k) + if isIntegerSlopeStepFlaw b P k then 1 else 0 := by
  have hlen1 : (P.head (k + 1)).steps.length = k + 1 := P.head_length (by omega)
  have hlen0 : (P.head k).steps.length = k := P.head_length (by omega)
  have hlen1' : (P.steps.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hlen0' : (P.steps.take k).length = k := List.length_take_of_le (by omega)
  have hflaw_iff : ∀ j : ℕ, j < k →
      isIntegerSlopeStepFlaw b (P.head (k + 1)) j = isIntegerSlopeStepFlaw b (P.head k) j := by
    intro j hj
    apply Bool.eq_iff_iff.mpr
    simp only [isIntegerSlopeStepFlaw_eq_true, P.head_steps]
    constructor
    · rintro ⟨_, hs, hv⟩
      refine ⟨hlen0'.symm ▸ hj, by simpa [List.getElem_take] using hs, ?_⟩
      rwa [P.vertex_head (Nat.le_of_lt hj), ← P.vertex_head (show j ≤ k + 1 by omega)]
    · rintro ⟨_, hs, hv⟩
      refine ⟨hlen1'.symm ▸ (by omega), by simpa [List.getElem_take] using hs, ?_⟩
      rwa [P.vertex_head (show j ≤ k + 1 by omega), ← P.vertex_head (Nat.le_of_lt hj)]
  have hflaw_k : isIntegerSlopeStepFlaw b (P.head (k + 1)) k = isIntegerSlopeStepFlaw b P k := by
    apply Bool.eq_iff_iff.mpr
    simp only [isIntegerSlopeStepFlaw_eq_true, P.head_steps]
    constructor
    · rintro ⟨_, hs, hv⟩
      refine ⟨hk, by simpa [List.getElem_take] using hs, ?_⟩
      rwa [← P.vertex_head (Nat.le_succ k)]
    · rintro ⟨_, hs, hv⟩
      refine ⟨hlen1'.symm ▸ Nat.lt_succ_self k, by simpa [List.getElem_take] using hs, ?_⟩
      rwa [P.vertex_head (Nat.le_succ k)]
  simp only [integerSlopeStepFlaws_def, hlen1, hlen0, Finset.card_filter, Finset.sum_range_succ,
    hflaw_k]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hflaw_iff j (Finset.mem_range.mp hj)]

/-- Step-append recurrence for `integerSlopeStepFlaws` when appending a single step `s`. -/
theorem integerSlopeStepFlaws_append_singleton (b : ℕ) {B E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) B) (s : Bool)
    (hs : PaperLib.CylindricPartition.endPoint B [s] = E) :
    integerSlopeStepFlaws b (P.append (⟨[s], hs⟩ : PaperLib.CylindricPartition.LatticePath B E)) =
      integerSlopeStepFlaws b P +
        if s = true ∧ (b : ℤ) * B.1 ≤ B.2 then 1 else 0 := by
  let Q : PaperLib.CylindricPartition.LatticePath B E := ⟨[s], hs⟩
  have hlen : (P.append Q).steps.length = P.steps.length + 1 := by
    simp [PaperLib.CylindricPartition.LatticePath.append_steps, Q]
  have hk : P.steps.length < (P.append Q).steps.length := by omega
  have hflaw_lt : ∀ j : ℕ, j < P.steps.length →
      isIntegerSlopeStepFlaw b (P.append Q) j = isIntegerSlopeStepFlaw b P j := by
    intro j hj
    apply Bool.eq_iff_iff.mpr
    simp only [isIntegerSlopeStepFlaw_eq_true, PaperLib.CylindricPartition.LatticePath.append_steps]
    constructor
    · rintro ⟨_, hst, hv⟩
      refine ⟨hj, by simpa [List.getElem_append_left hj] using hst, ?_⟩
      rwa [← P.vertex_append_left Q (Nat.le_of_lt hj)]
    · rintro ⟨_, hst, hv⟩
      refine ⟨by rw [List.length_append]; omega, by simpa [List.getElem_append_left hj] using hst,
        ?_⟩
      rwa [P.vertex_append_left Q (Nat.le_of_lt hj)]
  have hflaw_last : isIntegerSlopeStepFlaw b (P.append Q) P.steps.length =
      decide (s = true ∧ (b : ℤ) * B.1 ≤ B.2) := by
    apply Bool.eq_iff_iff.mpr
    rw [isIntegerSlopeStepFlaw_eq_true, decide_eq_true_eq]
    have hstep : (P.append Q).steps[P.steps.length]'hk = s := by
      simp [PaperLib.CylindricPartition.LatticePath.append_steps, Q]
    have hv : (P.append Q).vertex P.steps.length = B := by
      rw [P.vertex_append_left Q le_rfl, P.vertex_length]
    exact ⟨fun ⟨_, hs', hv'⟩ ↦ ⟨hstep ▸ hs', hv ▸ hv'⟩,
      fun ⟨hs', hv'⟩ ↦ ⟨hk, hstep.symm ▸ hs', hv.symm ▸ hv'⟩⟩
  rw [integerSlopeStepFlaws_def, integerSlopeStepFlaws_def, hlen, Finset.card_filter,
    Finset.card_filter, Finset.sum_range_succ, hflaw_last]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hflaw_lt j (Finset.mem_range.mp hj)]
  · simp only [decide_eq_true_eq]

private theorem count_true_eq_card_fin {l : List Bool} :
    l.count true = #{i : Fin l.length | l[i.1] = true} := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [Finset.card_filter]
    change (b :: t).count true =
      ∑ i : Fin (t.length + 1), if (b :: t)[i.1] = true then 1 else 0
    rw [Fin.sum_univ_succ, show (∑ i : Fin t.length, _) = #{i : Fin t.length | t[i.1] = true}
      from by rw [Finset.card_filter]; rfl, ← ih]
    cases b <;> simp [Nat.add_comm]

/-- `integerSlopeStepFlaws b P` is at most the total number of North (`true`) steps of `P`. -/
theorem integerSlopeStepFlaws_le (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    integerSlopeStepFlaws b P ≤ P.steps.count true := by
  rw [integerSlopeStepFlaws_eq_card_fin, count_true_eq_card_fin]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1

/-- For `P : LatticePath (0, 0) (g, g * b)`, `integerSlopeStepFlaws b P ≤ g * b`. -/
theorem integerSlopeStepFlaws_le_mul (b g : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b)) :
    integerSlopeStepFlaws b P ≤ g * b := by
  have hc := P.count_true
  have hle := integerSlopeStepFlaws_le b P
  omega

private theorem step_eq_true_iff_vertex_succ_nat {m n : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (m, n)) {k : ℕ} (hk : k < P.steps.length) :
    P.steps[k]'hk = true ↔ P.vertex (k + 1) = ((P.vertex k).1, (P.vertex k).2 + 1) := by
  have hv := P.vertex_succ hk
  cases hb : P.steps[k]'hk
  · rw [hb, PaperLib.CylindricPartition.stepDelta_false] at hv
    rw [hv]
    exact ⟨Bool.noConfusion, fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega⟩
  · rw [hb, PaperLib.CylindricPartition.stepDelta_true] at hv
    exact ⟨fun _ ↦ hv, fun _ ↦ rfl⟩

/-- At slope `b = 1`, `integerSlopeStepFlaws 1 P` agrees with `staircaseFlaws P`. -/
theorem integerSlopeStepFlaws_one_eq_staircaseFlaws {g : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g)) :
    integerSlopeStepFlaws 1 P = staircaseFlaws P := by
  rw [integerSlopeStepFlaws_eq_card_fin, staircaseFlaws_eq_card_filter]
  have hlen : P.steps.length = 2 * g := by have := P.length_eq; omega
  refine Finset.card_bij (fun i _ ↦ Fin.cast hlen i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (Fin.cast_inj hlen).mp h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast, Nat.cast_one,
      one_mul] at hi ⊢
    exact ⟨(step_eq_true_iff_vertex_succ_nat P i.2).mp hi.1, hi.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨Fin.cast hlen.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simp only [Fin.val_cast, Nat.cast_one, one_mul]
    exact ⟨(step_eq_true_iff_vertex_succ_nat P (by omega)).mpr hj.1, hj.2⟩

/-- Slice of East–North lattice paths from `(0, 0)` to `(g, g * b)` having `k` `(0, 1)`-step
flaws with respect to `y = b * x`. -/
abbrev IntegerSlopeFlawSlice (b g k : ℕ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b) // integerSlopeStepFlaws b P = k}

/-- Equivalence between `IntegerSlopeFlawSlice 1 g k` and `FlawSlice g k`. -/
def integerSlopeFlawSliceOneEquivFlawSlice (g k : ℕ) :
    IntegerSlopeFlawSlice 1 g k ≃ FlawSlice g k where
  toFun P := ⟨⟨P.1.steps, by simpa using P.1.endPoint_eq⟩, by
    have hP := integerSlopeStepFlaws_one_eq_staircaseFlaws (⟨P.1.steps, by
      simpa using P.1.endPoint_eq⟩ : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g))
    have heq : integerSlopeStepFlaws 1
        (⟨P.1.steps, by simpa using P.1.endPoint_eq⟩ :
          PaperLib.CylindricPartition.LatticePath (0, 0) (g, g)) = integerSlopeStepFlaws 1 P.1 := by
      simp only [integerSlopeStepFlaws_def]
      congr 2
    rw [← hP, heq, P.2]⟩
  invFun P := ⟨⟨P.1.steps, by simpa using P.1.endPoint_eq⟩, by
    have hP := integerSlopeStepFlaws_one_eq_staircaseFlaws P.1
    have heq : integerSlopeStepFlaws 1
        (⟨P.1.steps, by simpa using P.1.endPoint_eq⟩ :
          PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * 1)) =
            integerSlopeStepFlaws 1 P.1 := by
      simp only [integerSlopeStepFlaws_def]
      congr 2
    rw [heq, hP, P.2]⟩
  left_inv _ := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext rfl)
  right_inv _ := Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext rfl)

/-- Step-list preservation for `integerSlopeFlawSliceOneEquivFlawSlice`. -/
@[simp, grind =] theorem integerSlopeFlawSliceOneEquivFlawSlice_apply_steps (g k : ℕ)
    (P : IntegerSlopeFlawSlice 1 g k) :
    (integerSlopeFlawSliceOneEquivFlawSlice g k P).1.steps = P.1.steps := rfl

/-- Step-list preservation for `(integerSlopeFlawSliceOneEquivFlawSlice g k).symm`. -/
@[simp, grind =] theorem integerSlopeFlawSliceOneEquivFlawSlice_symm_apply_steps (g k : ℕ)
    (P : FlawSlice g k) :
    ((integerSlopeFlawSliceOneEquivFlawSlice g k).symm P).1.steps = P.1.steps := rfl

/-! ### Cyclic-Shift Infrastructure and Elevation Order -/

/-- Total step count of a path in `LatticePath (0, 0) (g, g * b)` equals `g * (b + 1)`. -/
theorem length_eq_mul_succ (b g : ℕ) (P : PaperLib.CylindricPartition.LatticePath (0, 0) (g,
    g * b)) :
    P.steps.length = g * (b + 1) := by
  have := P.length_eq
  have : g + g * b = g * (b + 1) := by ring
  omega

/-- Total step count of a path in `LatticePath (0, 0) (g, g * b + 1)` equals `g * (b + 1) + 1`. -/
theorem length_succ_eq_mul_succ_add_one (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1)) :
    Q.steps.length = g * (b + 1) + 1 := by
  have := Q.length_eq
  have : g + (g * b + 1) = g * (b + 1) + 1 := by ring
  omega

/-- Elevation `y - b * x` of vertex `t` of `P` above the line `y = b * x`. -/
def slopeElev (b : ℕ) {E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath (0,
    0) E) (t : ℕ) : ℤ :=
  (P.vertex t).2 - (b : ℤ) * (P.vertex t).1

/-- Definitional characterization of `slopeElev`. -/
theorem slopeElev_def (b : ℕ) {E : ℤ × ℤ} (P : PaperLib.CylindricPartition.LatticePath (0,
    0) E) (t : ℕ) :
    slopeElev b P t = (P.vertex t).2 - (b : ℤ) * (P.vertex t).1 := rfl

/-- Initial elevation at `t = 0` is `0`. -/
@[simp, grind =] theorem slopeElev_zero (b : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) : slopeElev b P 0 = 0 := by
  simp [slopeElev_def]

/-- Cyclic shift deleting step `i`: `s.drop (i + 1) ++ s.take i`. -/
def shiftDropSteps (s : List Bool) (i : ℕ) : List Bool :=
  s.drop (i + 1) ++ s.take i

/-- Definitional characterization of `shiftDropSteps`. -/
theorem shiftDropSteps_def (s : List Bool) (i : ℕ) :
    shiftDropSteps s i = s.drop (i + 1) ++ s.take i := rfl

/-- Length of `shiftDropSteps s i` when `i < s.length`. -/
@[simp, grind =] theorem shiftDropSteps_length {s : List Bool} {i : ℕ} (hi : i < s.length) :
    (shiftDropSteps s i).length = s.length - 1 := by
  rw [shiftDropSteps_def, List.length_append, List.length_drop, List.length_take]
  omega

private theorem list_split_at_getElem {α : Type*} (s : List α) {i : ℕ} (hi : i < s.length) :
    s.take i ++ [s[i]] ++ s.drop (i + 1) = s := by
  rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop]

private theorem count_shiftDropSteps {s : List Bool} {i : ℕ} (hi : i < s.length) (x : Bool) :
    (shiftDropSteps s i).count x + (if s[i] == x then 1 else 0) = s.count x := by
  have hsplit := list_split_at_getElem s hi
  have hc := congrArg (List.count x) hsplit
  simp only [List.count_append, List.count_cons, List.count_nil, zero_add] at hc
  rw [shiftDropSteps_def, List.count_append]
  omega

private theorem shiftDrop_endPoint (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1))
    (hi : Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true) :
    PaperLib.CylindricPartition.endPoint (0, 0) (shiftDropSteps Q.steps i.1) =
      ((g : ℤ), ((g * b : ℕ) : ℤ)) := by
  have hlen := length_succ_eq_mul_succ_add_one b g Q
  have hi_lt : i.1 < Q.steps.length := by omega
  have hcf := count_shiftDropSteps hi_lt false
  have hct := count_shiftDropSteps hi_lt true
  rw [hi] at hcf hct
  simp only [beq_true, ↓reduceIte, Bool.false_eq_true, beq_false, Bool.not_true] at hcf hct
  have hQf := Q.count_false
  have hQt := Q.count_true
  rw [PaperLib.CylindricPartition.endPoint_def, zero_add, zero_add]
  ext <;> dsimp <;> omega

/-- Cyclic shift of `Q : LatticePath (0, 0) (g, g * b + 1)` starting right after the North step
`i`, yielding a path in `LatticePath (0, 0) (g, g * b)`. -/
def shiftDrop (b g : ℕ) (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1))
    (hi : Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true) :
    PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b) where
  steps := shiftDropSteps Q.steps i.1
  endPoint_eq := by exact shiftDrop_endPoint b g Q i hi

/-- Step-list formula for `shiftDrop`. -/
@[simp, grind =] theorem shiftDrop_steps (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1))
    (hi : Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true) :
    (shiftDrop b g Q i hi).steps = shiftDropSteps Q.steps i.1 := rfl

private theorem insertTrueAt_endPoint (b g : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b)) (r : Fin (g * (b + 1) + 1)) :
    PaperLib.CylindricPartition.endPoint (0, 0) (P.steps.drop r.1 ++ [true] ++ P.steps.take r.1) =
      ((g : ℤ), ((g * b + 1 : ℕ) : ℤ)) := by
  have hcf := congrArg (List.count false) (List.take_append_drop r.1 P.steps)
  have hct := congrArg (List.count true) (List.take_append_drop r.1 P.steps)
  simp only [List.count_append] at hcf hct
  have hPf := P.count_false
  have hPt := P.count_true
  simp only [PaperLib.CylindricPartition.endPoint_def, zero_add, List.count_append]
  have hc1 : ([true] : List Bool).count false = 0 := rfl
  have hc2 : ([true] : List Bool).count true = 1 := rfl
  rw [hc1, hc2]
  ext <;> dsimp <;> omega

/-- Inverse to `shiftDrop`: given `P : LatticePath (0, 0) (g, g * b)` and
`r : Fin (g * (b + 1) + 1)`, returns `P.steps.drop r ++ [true] ++ P.steps.take r` in
`LatticePath (0, 0) (g, g * b + 1)`. -/
def insertTrueAt (b g : ℕ) (P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b))
    (r : Fin (g * (b + 1) + 1)) : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b +
      1) where
  steps := P.steps.drop r.1 ++ [true] ++ P.steps.take r.1
  endPoint_eq := by exact insertTrueAt_endPoint b g P r

/-- Step-list formula for `insertTrueAt`. -/
@[simp, grind =] theorem insertTrueAt_steps (b g : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b)) (r : Fin (g * (b + 1) + 1)) :
    (insertTrueAt b g P r).steps = P.steps.drop r.1 ++ [true] ++ P.steps.take r.1 := rfl

private theorem list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by
  cases h; rfl

private theorem list_getElem_of_index_eq {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem path_steps_getElem_eq {E : ℤ × ℤ}
    {P Q : PaperLib.CylindricPartition.LatticePath (0, 0) E} (h : P = Q) {i : ℕ}
    (h1 : i < P.steps.length) (h2 : i < Q.steps.length) :
    P.steps[i]'h1 = Q.steps[i]'h2 := by
  cases h; rfl

private theorem insertTrueAt_getElem_true (b g : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b)) (r : Fin (g * (b + 1) + 1)) :
    (insertTrueAt b g P r).steps[g * (b + 1) - r.1]'(by
      rw [length_succ_eq_mul_succ_add_one]; omega) = true := by
  have hlenP := length_eq_mul_succ b g P
  have hdlen : (P.steps.drop r.1).length = g * (b + 1) - r.1 := by
    rw [List.length_drop, hlenP]
  have hsteps : (insertTrueAt b g P r).steps = P.steps.drop r.1 ++ (true :: P.steps.take r.1) := by
    rw [insertTrueAt_steps, List.append_assoc, List.singleton_append]
  have hlt : g * (b + 1) - r.1 < (P.steps.drop r.1 ++ (true :: P.steps.take r.1)).length := by
    rw [← hsteps, length_succ_eq_mul_succ_add_one]; omega
  rw [list_getElem_of_eq hsteps _ hlt, List.getElem_append_right (by omega)]
  simp only [hdlen, Nat.sub_self, List.getElem_cons_zero]

/-- Canonical bijection between marked-North-step paths
`Σ Q : LatticePath (0, 0) (g, g * b + 1), {i // Q.steps[i] = true}` and
`LatticePath (0, 0) (g, g * b) × Fin (g * (b + 1) + 1)`. -/
def cyclicShiftEquiv (b g : ℕ) :
    (Σ Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1),
      {i : Fin (g * (b + 1) + 1) //
        Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true}) ≃
      PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b) × Fin (g * (b + 1) + 1) where
  toFun p := (shiftDrop b g p.1 p.2.1 p.2.2, ⟨g * (b + 1) - p.2.1.1, by omega⟩)
  invFun p :=
    ⟨insertTrueAt b g p.1 p.2, ⟨⟨g * (b + 1) - p.2.1, by omega⟩, by
      exact insertTrueAt_getElem_true b g p.1 p.2⟩⟩
  left_inv p := by
    rcases p with ⟨Q, i, hi⟩
    have hlenQ := length_succ_eq_mul_succ_add_one b g Q
    have hdrop_len : (Q.steps.drop (i.1 + 1)).length = g * (b + 1) - i.1 := by
      rw [List.length_drop, hlenQ]; omega
    have hQ : insertTrueAt b g (shiftDrop b g Q i hi) ⟨g * (b + 1) - i.1, by omega⟩ = Q := by
      apply PaperLib.CylindricPartition.LatticePath.ext
      simp only [insertTrueAt_steps, shiftDrop_steps, shiftDropSteps_def]
      rw [List.drop_append, hdrop_len, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le hdrop_len.le, List.nil_append, List.take_append, hdrop_len,
        Nat.sub_self, List.take_zero, List.append_nil, List.take_of_length_le hdrop_len.le]
      have htrue : Q.steps[i.1]'(by omega) = true := hi
      have hsplit := list_split_at_getElem Q.steps (by omega : i.1 < Q.steps.length)
      rw [htrue] at hsplit
      exact hsplit
    refine Sigma.ext hQ ?_
    refine (Subtype.heq_iff_coe_eq fun x ↦ by
      rw [path_steps_getElem_eq hQ]).mpr ?_
    exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    rcases p with ⟨P, r⟩
    have hlenP := length_eq_mul_succ b g P
    have hdrop_len : (P.steps.drop r.1).length = g * (b + 1) - r.1 := by
      rw [List.length_drop, hlenP]
    have hP : shiftDrop b g (insertTrueAt b g P r) ⟨g * (b + 1) - r.1, by omega⟩
        (insertTrueAt_getElem_true b g P r) = P := by
      apply PaperLib.CylindricPartition.LatticePath.ext
      simp only [shiftDrop_steps, shiftDropSteps_def, insertTrueAt_steps, List.append_assoc,
        List.singleton_append]
      rw [List.drop_append, hdrop_len,
        show g * (b + 1) - r.1 + 1 - (g * (b + 1) - r.1) = 1 by omega,
        List.drop_of_length_le (by rw [hdrop_len]; omega), List.nil_append, List.drop_succ_cons,
        List.drop_zero, List.take_append, hdrop_len, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le hdrop_len.le, List.take_append_drop]
    exact Prod.ext hP (Fin.ext (by dsimp only; omega))

/-- Forward first component of `cyclicShiftEquiv` is `shiftDrop`. -/
@[simp] theorem cyclicShiftEquiv_apply_fst (b g : ℕ)
    (p : Σ Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1),
      {i : Fin (g * (b + 1) + 1) //
        Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true}) :
    (cyclicShiftEquiv b g p).1 = shiftDrop b g p.1 p.2.1 p.2.2 := rfl

/-- Inverse first component of `cyclicShiftEquiv` is `insertTrueAt`. -/
@[simp] theorem cyclicShiftEquiv_symm_apply_fst (b g : ℕ)
    (p : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b) × Fin (g * (b + 1) + 1)) :
    ((cyclicShiftEquiv b g).symm p).1 = insertTrueAt b g p.1 p.2 := rfl

/-- Strict linear order on `Fin (g * (b + 1) + 1)` ordering indices by increasing `slopeElev b Q`
and breaking ties in reverse index order (`j < i`). -/
def ltSlope (b g : ℕ) (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i j : Fin (g * (b + 1) + 1)) : Prop :=
  slopeElev b Q i.1 < slopeElev b Q j.1 ∨
    (slopeElev b Q i.1 = slopeElev b Q j.1 ∧ j.1 < i.1)

/-- Definitional characterization of `ltSlope`. -/
theorem ltSlope_def (b g : ℕ) (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i j : Fin (g * (b + 1) + 1)) :
    ltSlope b g Q i j ↔
      slopeElev b Q i.1 < slopeElev b Q j.1 ∨
        (slopeElev b Q i.1 = slopeElev b Q j.1 ∧ j.1 < i.1) := Iff.rfl

instance instDecidableRelLtSlope (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1)) :
    DecidableRel (ltSlope b g Q) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- `ltSlope` is irreflexive. -/
theorem ltSlope_irrefl (b g : ℕ) (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1)) : ¬ ltSlope b g Q i i := by
  rw [ltSlope_def]; omega

/-- `ltSlope` is transitive. -/
theorem ltSlope_trans (b g : ℕ) (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    {i j k : Fin (g * (b + 1) + 1)} (hij : ltSlope b g Q i j) (hjk : ltSlope b g Q j k) :
    ltSlope b g Q i k := by
  rw [ltSlope_def] at hij hjk ⊢; omega

/-- `ltSlope` is trichotomous on distinct indices. -/
theorem ltSlope_trichotomous (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    {i j : Fin (g * (b + 1) + 1)} (hne : i ≠ j) :
    ltSlope b g Q i j ∨ ltSlope b g Q j i := by
  rw [ltSlope_def, ltSlope_def]
  have hval : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  omega

private theorem shiftDrop_vertex_lt (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1))
    (hi : Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true)
    {m : ℕ} (hm : m < g * (b + 1) - i.1) :
    ((shiftDrop b g Q i hi).vertex m).1 =
        (Q.vertex (i.1 + 1 + m)).1 - (Q.vertex i.1).1 ∧
      ((shiftDrop b g Q i hi).vertex m).2 =
        (Q.vertex (i.1 + 1 + m)).2 - (Q.vertex i.1).2 - 1 := by
  have hlenQ := length_succ_eq_mul_succ_add_one b g Q
  have hsucc := Q.vertex_succ (by omega : i.1 < Q.steps.length)
  rw [hi, PaperLib.CylindricPartition.stepDelta_true] at hsucc
  have htake : (shiftDrop b g Q i hi).steps.take m = (Q.steps.drop (i.1 + 1)).take m := by
    simp only [shiftDrop_steps, shiftDropSteps_def]
    exact List.take_append_of_le_length (by rw [List.length_drop, hlenQ]; omega)
  have hQ : Q.vertex (i.1 + 1 + m) =
      PaperLib.CylindricPartition.endPoint (Q.vertex (i.1 + 1)) ((Q.steps.drop (i.1 +
        1)).take m) := by
    rw [PaperLib.CylindricPartition.LatticePath.vertex_def, List.take_add,
      PaperLib.CylindricPartition.endPoint_append,
        ← PaperLib.CylindricPartition.LatticePath.vertex_def]
  rw [PaperLib.CylindricPartition.LatticePath.vertex_def, htake,
    PaperLib.CylindricPartition.endPoint_def, zero_add,
    zero_add]
  rw [PaperLib.CylindricPartition.endPoint_def] at hQ
  have h1 := congrArg Prod.fst hQ
  have h2 := congrArg Prod.snd hQ
  have hs1 := congrArg Prod.fst hsucc
  have hs2 := congrArg Prod.snd hsucc
  dsimp at h1 h2 hs1 hs2
  exact ⟨by omega, by omega⟩

private theorem shiftDrop_vertex_ge (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1))
    (hi : Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true)
    {j : ℕ} (hj : j < i.1) :
    ((shiftDrop b g Q i hi).vertex (g * (b + 1) - i.1 + j)).1 =
        (g : ℤ) - (Q.vertex i.1).1 + (Q.vertex j).1 ∧
      ((shiftDrop b g Q i hi).vertex (g * (b + 1) - i.1 + j)).2 =
        ((g * b : ℕ) : ℤ) - (Q.vertex i.1).2 + (Q.vertex j).2 := by
  have hlenQ := length_succ_eq_mul_succ_add_one b g Q
  have hdrop_len : (Q.steps.drop (i.1 + 1)).length = g * (b + 1) - i.1 := by
    rw [List.length_drop, hlenQ]; omega
  have hsucc := Q.vertex_succ (by omega : i.1 < Q.steps.length)
  rw [hi, PaperLib.CylindricPartition.stepDelta_true] at hsucc
  have htake : (shiftDrop b g Q i hi).steps.take (g * (b + 1) - i.1 + j) =
      Q.steps.drop (i.1 + 1) ++ Q.steps.take j := by
    simp only [shiftDrop_steps, shiftDropSteps_def]
    rw [List.take_append, List.take_of_length_le (by rw [hdrop_len]; omega), hdrop_len,
      Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hsplit : PaperLib.CylindricPartition.endPoint (Q.vertex (i.1 + 1)) (Q.steps.drop (i.1 + 1)) =
      ((g : ℤ), (g : ℤ) * (b : ℤ) + 1) := by
    rw [PaperLib.CylindricPartition.LatticePath.vertex_def,
      ← PaperLib.CylindricPartition.endPoint_append,
      List.take_append_drop, Q.endPoint_eq]
  rw [PaperLib.CylindricPartition.LatticePath.vertex_def, htake,
    PaperLib.CylindricPartition.endPoint_append]
  rw [PaperLib.CylindricPartition.endPoint_def] at hsplit
  have h1 := congrArg Prod.fst hsplit
  have h2 := congrArg Prod.snd hsplit
  have hs1 := congrArg Prod.fst hsucc
  have hs2 := congrArg Prod.snd hsucc
  dsimp at h1 h2 hs1 hs2
  simp only [PaperLib.CylindricPartition.endPoint_def, zero_add,
    PaperLib.CylindricPartition.LatticePath.vertex_def]
    at *
  exact ⟨by omega, by omega⟩

private theorem shiftDrop_getElem_lt (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1))
    (hi : Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true)
    {m : ℕ} (hm : m < (shiftDrop b g Q i hi).steps.length)
    (hlt : m < g * (b + 1) - i.1) :
    (shiftDrop b g Q i hi).steps[m]'hm =
      Q.steps[i.1 + 1 + m]'(by have := length_succ_eq_mul_succ_add_one b g Q; omega) := by
  have hlenQ := length_succ_eq_mul_succ_add_one b g Q
  have hdrop_len : (Q.steps.drop (i.1 + 1)).length = g * (b + 1) - i.1 := by
    rw [List.length_drop, hlenQ]; omega
  have hlt'' : m < (Q.steps.drop (i.1 + 1) ++ Q.steps.take i.1).length := by
    rw [List.length_append, hdrop_len, List.length_take, hlenQ]; omega
  calc
    (shiftDrop b g Q i hi).steps[m]'hm =
        (Q.steps.drop (i.1 + 1) ++ Q.steps.take i.1)[m]'hlt'' := rfl
    _ = (Q.steps.drop (i.1 + 1))[m]'(by rw [hdrop_len]; exact hlt) := by
      rw [List.getElem_append_left (by rw [hdrop_len]; exact hlt)]
    _ = Q.steps[i.1 + 1 + m]'(by omega) := List.getElem_drop

private theorem shiftDrop_getElem_ge (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1))
    (hi : Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true)
    {m : ℕ} (hm : m < (shiftDrop b g Q i hi).steps.length)
    (hge : g * (b + 1) - i.1 ≤ m) :
    (shiftDrop b g Q i hi).steps[m]'hm =
      Q.steps[m - (g * (b + 1) - i.1)]'(by
        have hlenQ := length_succ_eq_mul_succ_add_one b g Q
        have hlenP := length_eq_mul_succ b g (shiftDrop b g Q i hi)
        omega) := by
  have hlenQ := length_succ_eq_mul_succ_add_one b g Q
  have hlenP := length_eq_mul_succ b g (shiftDrop b g Q i hi)
  have hdrop_len : (Q.steps.drop (i.1 + 1)).length = g * (b + 1) - i.1 := by
    rw [List.length_drop, hlenQ]; omega
  have hlt'' : m < (Q.steps.drop (i.1 + 1) ++ Q.steps.take i.1).length := by
    rw [List.length_append, hdrop_len, List.length_take, hlenQ]; omega
  have htake_lt : m - (Q.steps.drop (i.1 + 1)).length < (Q.steps.take i.1).length := by
    rw [hdrop_len, List.length_take, hlenQ]; omega
  calc
    (shiftDrop b g Q i hi).steps[m]'hm =
        (Q.steps.drop (i.1 + 1) ++ Q.steps.take i.1)[m]'hlt'' := rfl
    _ = (Q.steps.take i.1)[m - (Q.steps.drop (i.1 + 1)).length]'htake_lt := by
      rw [List.getElem_append_right (by rw [hdrop_len]; exact hge)]
    _ = Q.steps[m - (Q.steps.drop (i.1 + 1)).length]'(by rw [hdrop_len]; omega) :=
      List.getElem_take
    _ = Q.steps[m - (g * (b + 1) - i.1)]'(by omega) :=
      list_getElem_of_index_eq Q.steps (by rw [hdrop_len]) _ _

/-- Exact step-flaw count of `shiftDrop b g Q i hi` as the number of North steps `j` of `Q` with
`ltSlope b g Q i j`. -/
theorem integerSlopeStepFlaws_shiftDrop (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : Fin (g * (b + 1) + 1))
    (hi : Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true) :
    integerSlopeStepFlaws b (shiftDrop b g Q i hi) =
      #{j : Fin (g * (b + 1) + 1) |
        Q.steps[j.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact j.2) = true ∧
          ltSlope b g Q i j} := by
  have hlenQ := length_succ_eq_mul_succ_add_one b g Q
  have hlenP := length_eq_mul_succ b g (shiftDrop b g Q i hi)
  rw [integerSlopeStepFlaws_eq_card_fin]
  let toJ (m : Fin (shiftDrop b g Q i hi).steps.length) : Fin (g * (b + 1) + 1) :=
    if hm : m.1 < g * (b + 1) - i.1 then ⟨i.1 + 1 + m.1, by omega⟩
    else ⟨m.1 - (g * (b + 1) - i.1), by omega⟩
  refine Finset.card_bij (fun m _ ↦ toJ m) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_)
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    by_cases hlt : m.1 < g * (b + 1) - i.1
    · simp only [toJ, hlt, ↓reduceDIte]
      have hstep : Q.steps[i.1 + 1 + m.1]'(by omega) = true := by
        rw [← shiftDrop_getElem_lt b g Q i hi m.2 hlt]
        exact hm.1
      have hv := shiftDrop_vertex_lt b g Q i hi hlt
      refine ⟨hstep, ?_⟩
      rw [ltSlope_def, slopeElev_def, slopeElev_def]
      left
      have hfl := hm.2
      rw [hv.1, hv.2] at hfl
      nlinarith
    · simp only [toJ, hlt, ↓reduceDIte]
      set j0 : ℕ := m.1 - (g * (b + 1) - i.1)
      have hj0 : j0 < i.1 := by omega
      have hstep : Q.steps[j0]'(by omega) = true := by
        rw [← shiftDrop_getElem_ge b g Q i hi m.2 (by omega)]
        exact hm.1
      have hv := shiftDrop_vertex_ge b g Q i hi hj0
      have hm_eq : g * (b + 1) - i.1 + j0 = m.1 := by omega
      have hfl := hm.2
      rw [← hm_eq, hv.1, hv.2] at hfl
      have hbg : (b : ℤ) * (g : ℤ) = ((g * b : ℕ) : ℤ) := by push_cast; ring
      rw [ltSlope_def, slopeElev_def, slopeElev_def]
      have hineq : (Q.vertex i.1).2 - (b : ℤ) * (Q.vertex i.1).1 ≤
          (Q.vertex j0).2 - (b : ℤ) * (Q.vertex j0).1 := by
        nlinarith
      rcases lt_or_eq_of_le hineq with hlt' | heq'
      · exact ⟨hstep, Or.inl hlt'⟩
      · exact ⟨hstep, Or.inr ⟨heq', hj0⟩⟩
  · by_cases h1 : m₁.1 < g * (b + 1) - i.1 <;> by_cases h2 : m₂.1 < g * (b + 1) - i.1
    · simp only [toJ, h1, h2, ↓reduceDIte, Fin.ext_iff] at h
      exact Fin.ext (by omega)
    · simp only [toJ, h1, h2, ↓reduceDIte, Fin.ext_iff] at h; omega
    · simp only [toJ, h1, h2, ↓reduceDIte, Fin.ext_iff] at h; omega
    · simp only [toJ, h1, h2, ↓reduceDIte, Fin.ext_iff] at h
      exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨hstep, hlt⟩
    have hne : j ≠ i := fun heq ↦ ltSlope_irrefl b g Q i (heq ▸ hlt)
    have hne_val : j.1 ≠ i.1 := fun heq ↦ hne (Fin.ext heq)
    rcases lt_or_gt_of_ne hne_val with hjlt | hilt
    · refine ⟨⟨g * (b + 1) - i.1 + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ?_⟩
      · have hstepP : (shiftDrop b g Q i hi).steps[g * (b + 1) - i.1 + j.1]'(by omega) = true := by
          rw [shiftDrop_getElem_ge b g Q i hi (by omega) (by omega)]
          exact (list_getElem_of_index_eq Q.steps (by omega) _ (by rw [hlenQ]; exact j.2)).trans
            hstep
        have hv := shiftDrop_vertex_ge b g Q i hi hjlt
        rw [ltSlope_def, slopeElev_def, slopeElev_def] at hlt
        have hbg : (b : ℤ) * (g : ℤ) = ((g * b : ℕ) : ℤ) := by push_cast; ring
        refine ⟨hstepP, ?_⟩
        rw [hv.1, hv.2]
        rcases hlt with h1 | ⟨h1, _⟩ <;> nlinarith
      · simp only [toJ, show ¬ g * (b + 1) - i.1 + j.1 < g * (b + 1) - i.1 by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, Fin.eta]
    · refine ⟨⟨j.1 - (i.1 + 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hm_lt : j.1 - (i.1 + 1) < g * (b + 1) - i.1 := by omega
        have hstepP : (shiftDrop b g Q i hi).steps[j.1 - (i.1 + 1)]'(by omega) = true := by
          rw [shiftDrop_getElem_lt b g Q i hi (by omega) hm_lt]
          exact (list_getElem_of_index_eq Q.steps (by omega) _ (by rw [hlenQ]; exact j.2)).trans
            hstep
        have hv := shiftDrop_vertex_lt b g Q i hi hm_lt
        rw [show i.1 + 1 + (j.1 - (i.1 + 1)) = j.1 by omega] at hv
        rw [ltSlope_def, slopeElev_def, slopeElev_def] at hlt
        have hlt' : (Q.vertex i.1).2 - (b : ℤ) * (Q.vertex i.1).1 <
            (Q.vertex j.1).2 - (b : ℤ) * (Q.vertex j.1).1 := by omega
        refine ⟨hstepP, ?_⟩
        rw [hv.1, hv.2]
        nlinarith
      · simp only [toJ, show j.1 - (i.1 + 1) < g * (b + 1) - i.1 by omega, ↓reduceDIte,
          show i.1 + 1 + (j.1 - (i.1 + 1)) = j.1 by omega, Fin.eta]

/-- Rank map sending each North step `i` of `Q` to the step-flaw count of `shiftDrop b g Q i`
inside `Fin (g * b + 1)`. -/
def rankShift (b g : ℕ) (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : {i : Fin (g * (b + 1) + 1) //
      Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true}) :
    Fin (g * b + 1) :=
  ⟨integerSlopeStepFlaws b (shiftDrop b g Q i.1 i.2), by
    have hle := integerSlopeStepFlaws_le b (shiftDrop b g Q i.1 i.2)
    have hct := (shiftDrop b g Q i.1 i.2).count_true
    omega⟩

/-- Definitional characterization of `rankShift`. -/
theorem rankShift_def (b g : ℕ) (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1))
    (i : {i : Fin (g * (b + 1) + 1) //
      Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true}) :
    (rankShift b g Q i).1 = integerSlopeStepFlaws b (shiftDrop b g Q i.1 i.2) := rfl

private theorem card_northSteps (b g : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1)) :
    Fintype.card {i : Fin (g * (b + 1) + 1) //
      Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true} = g * b + 1 := by
  have hlenQ := length_succ_eq_mul_succ_add_one b g Q
  have hct : Q.steps.count true = g * b + 1 := by have := Q.count_true; omega
  rw [← hct, count_true_eq_card_fin, Fintype.card_subtype]
  refine Finset.card_bij (fun i _ ↦ Fin.cast hlenQ.symm i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (Fin.cast_inj hlenQ.symm).mp h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] at hi ⊢; exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨Fin.cast hlenQ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩,
      by simp⟩

/-- For every `Q : LatticePath (0, 0) (g, g * b + 1)`, `rankShift b g Q` is bijective onto
`Fin (g * b + 1)`. -/
theorem rankShift_bijective (b g : ℕ) (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g,
    g * b + 1)) :
    Function.Bijective (rankShift b g Q) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i₁ i₂ heq ↦ ?_, by rw [card_northSteps, Fintype.card_fin]⟩
  by_contra hne
  have hne_val : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
  have hrank : ∀ a₁ a₂ : {i : Fin (g * (b + 1) + 1) //
        Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true},
      ltSlope b g Q a₁.1 a₂.1 → (rankShift b g Q a₂).1 < (rankShift b g Q a₁).1 := by
    intro a₁ a₂ hlt
    rw [rankShift_def, rankShift_def, integerSlopeStepFlaws_shiftDrop,
      integerSlopeStepFlaws_shiftDrop]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun hset ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1, ltSlope_trans b g Q hlt hj.2⟩
    · have hmem : a₂.1 ∈ Finset.univ.filter fun j : Fin (g * (b + 1) + 1) ↦
          Q.steps[j.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact j.2) = true ∧
            ltSlope b g Q a₁.1 j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₂.2, hlt⟩
      rw [← hset] at hmem
      exact ltSlope_irrefl b g Q a₂.1 (Finset.mem_filter.mp hmem).2.2
  rcases ltSlope_trichotomous b g Q hne_val with h | h
  · have hlt := hrank i₁ i₂ h
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  · have hlt := hrank i₂ i₁ h
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

/-! ### Huq's Generalized Chung–Feller Theorem -/

private def sliceShiftEquiv (b g k : ℕ) :
    IntegerSlopeFlawSlice b g k × Fin (g * (b + 1) + 1) ≃
      {p : Σ Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1),
          {i : Fin (g * (b + 1) + 1) //
            Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true} //
        integerSlopeStepFlaws b (shiftDrop b g p.1 p.2.1 p.2.2) = k} where
  toFun p := ⟨(cyclicShiftEquiv b g).symm (p.1.1, p.2), by
    have hright := (cyclicShiftEquiv b g).apply_symm_apply (p.1.1, p.2)
    change integerSlopeStepFlaws b
        (cyclicShiftEquiv b g ((cyclicShiftEquiv b g).symm (p.1.1, p.2))).1 = k
    rw [hright]
    exact p.1.2⟩
  invFun p :=
    ⟨⟨shiftDrop b g p.1.1 p.1.2.1 p.1.2.2, p.2⟩, ((cyclicShiftEquiv b g) p.1).2⟩
  left_inv p := by
    rcases p with ⟨⟨P, hP⟩, r⟩
    have hright := (cyclicShiftEquiv b g).apply_symm_apply (P, r)
    apply Prod.ext
    · apply Subtype.ext
      exact (cyclicShiftEquiv_apply_fst b g _).symm.trans (congrArg Prod.fst hright)
    · exact (congrArg Prod.snd hright :
        ((cyclicShiftEquiv b g) ((cyclicShiftEquiv b g).symm (P, r))).2 = r)
  right_inv p := Subtype.ext ((cyclicShiftEquiv b g).symm_apply_apply p.1)

private noncomputable def sliceRankEquiv (b g k : ℕ) (hk : k ≤ g * b) :
    {p : Σ Q : PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1),
        {i : Fin (g * (b + 1) + 1) //
          Q.steps[i.1]'(by rw [length_succ_eq_mul_succ_add_one]; exact i.2) = true} //
      integerSlopeStepFlaws b (shiftDrop b g p.1 p.2.1 p.2.2) = k} ≃
      PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1) where
  toFun p := p.1.1
  invFun Q :=
    let i := (Equiv.ofBijective (rankShift b g Q) (rankShift_bijective b g Q)).symm
      ⟨k, Nat.lt_succ_of_le hk⟩
    ⟨⟨Q, i⟩, by
      have hr : rankShift b g Q i = ⟨k, Nat.lt_succ_of_le hk⟩ :=
        (Equiv.ofBijective (rankShift b g Q) (rankShift_bijective b g Q)).apply_symm_apply _
      exact congrArg Fin.val hr⟩
  left_inv p := by
    rcases p with ⟨⟨Q, i⟩, hi⟩
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    dsimp only
    have hr : (Equiv.ofBijective (rankShift b g Q) (rankShift_bijective b g Q)) i =
        ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext hi
    have hsym := (Equiv.ofBijective (rankShift b g Q)
      (rankShift_bijective b g Q)).symm_apply_apply i
    rw [hr] at hsym
    exact congrArg Subtype.val hsym
  right_inv _ := rfl

/-- Multiplicative form of Huq's theorem: for all `b g k : ℕ` with `k ≤ g * b`,
`(g * b + 1) * Fintype.card (IntegerSlopeFlawSlice b g k) = (g * (b + 1)).choose g`. -/
theorem mul_card_integerSlopeFlawSlice (b g k : ℕ) (hk : k ≤ g * b) :
    (g * b + 1) * Fintype.card (IntegerSlopeFlawSlice b g k) = (g * (b + 1)).choose g := by
  have hcard : Fintype.card (IntegerSlopeFlawSlice b g k) * (g * (b + 1) + 1) =
      (g * (b + 1) + 1).choose g := by
    have h1 := Fintype.card_congr ((sliceShiftEquiv b g k).trans (sliceRankEquiv b g k hk))
    rw [Fintype.card_prod, Fintype.card_fin] at h1
    have hlat : Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 0) ((g : ℤ), (g * b +
      1 : ℕ))) =
        (g + (g * b + 1)).choose g := card_latticePath_eq_choose g (g * b + 1)
    have hlat' : Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 0) (g, g * b + 1)) =
        (g * (b + 1) + 1).choose g := by
      simpa [show g + (g * b + 1) = g * (b + 1) + 1 by ring] using hlat
    exact h1.trans hlat'
  have habs := Nat.choose_mul_succ_eq (g * (b + 1)) g
  have hsub : g * (b + 1) + 1 - g = g * b + 1 := by
    rw [show g * (b + 1) + 1 = g + (g * b + 1) by ring, Nat.add_sub_cancel_left]
  rw [hsub] at habs
  have hmul : Fintype.card (IntegerSlopeFlawSlice b g k) * (g * b + 1) * (g * (b + 1) + 1) =
      (g * (b + 1)).choose g * (g * (b + 1) + 1) := by
    calc Fintype.card (IntegerSlopeFlawSlice b g k) * (g * b + 1) * (g * (b + 1) + 1)
        = (Fintype.card (IntegerSlopeFlawSlice b g k) * (g * (b + 1) + 1)) * (g * b + 1) := by ring
      _ = (g * (b + 1) + 1).choose g * (g * b + 1) := by rw [hcard]
      _ = (g * (b + 1)).choose g * (g * (b + 1) + 1) := habs.symm
  rw [Nat.mul_comm (g * b + 1)]
  exact Nat.mul_right_cancel (Nat.succ_pos _) hmul

/-- Divisibility form of Huq's theorem: `g * b + 1 ∣ (g * (b + 1)).choose g`. -/
theorem dvd_choose_of_integerSlope (b g : ℕ) :
    g * b + 1 ∣ (g * (b + 1)).choose g :=
  ⟨Fintype.card (IntegerSlopeFlawSlice b g 0),
    (mul_card_integerSlopeFlawSlice b g 0 (Nat.zero_le _)).symm⟩

/-- **Huq's generalized Chung–Feller theorem**: for all `b g k : ℕ` with `k ≤ g * b`, the slice
of East–North lattice paths from `(0, 0)` to `(g, g * b)` having `k` `(0, 1)`-step flaws with
respect to `y = b * x` has cardinality `(g * (b + 1)).choose g / (g * b + 1)`. -/
theorem card_integerSlopeFlawSlice (b g k : ℕ) (hk : k ≤ g * b) :
    Fintype.card (IntegerSlopeFlawSlice b g k) = (g * (b + 1)).choose g / (g * b + 1) := by
  rw [← mul_card_integerSlopeFlawSlice b g k hk, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

/-- Sharpness of `k ≤ g * b`: `IntegerSlopeFlawSlice b g k` is empty when `g * b < k`. -/
theorem isEmpty_integerSlopeFlawSlice_of_lt {b g k : ℕ} (hk : g * b < k) :
    IsEmpty (IntegerSlopeFlawSlice b g k) :=
  ⟨fun P ↦ by have := integerSlopeStepFlaws_le_mul b g P.1; omega⟩

/-! ### Non-Vacuity and Separation Witnesses -/

/-- Separation witness between `(0, 1)`-step flaws and strict point flaws for `b = 1, g = 4`:
`P₁ = N N E E E E N N` and `P₂ = N E N E E E N N` both have `2` step flaws, whereas `P₁` has `3`
vertices strictly above `y = x` and `P₂` has `2`. -/
theorem exists_integerSlopeStepFlaws_eq_two_pointFlaws_ne :
    ∃ P₁ P₂ : PaperLib.CylindricPartition.LatticePath (0, 0) (4, 4),
      integerSlopeStepFlaws 1 P₁ = 2 ∧
      integerSlopeStepFlaws 1 P₂ = 2 ∧
      #{k : Fin 9 | (P₁.vertex k.1).1 < (P₁.vertex k.1).2} = 3 ∧
      #{k : Fin 9 | (P₂.vertex k.1).1 < (P₂.vertex k.1).2} = 2 := by
  let P₁ : PaperLib.CylindricPartition.LatticePath (0, 0) (4, 4) :=
    ⟨[true, true, false, false, false, false, true, true], by decide⟩
  let P₂ : PaperLib.CylindricPartition.LatticePath (0, 0) (4, 4) :=
    ⟨[true, false, true, false, false, false, true, true], by decide⟩
  refine ⟨P₁, P₂, ?_, ?_, ?_, ?_⟩
  · rw [integerSlopeStepFlaws_def]; decide
  · rw [integerSlopeStepFlaws_def]; decide
  · decide
  · decide

/-- Concrete evaluation for `b = 2, g = 2, k = 1`: `Fintype.card (IntegerSlopeFlawSlice 2 2 1) = 3`.
-/
theorem card_integerSlopeFlawSlice_two_two_one :
    Fintype.card (IntegerSlopeFlawSlice 2 2 1) = 3 := by
  rw [card_integerSlopeFlawSlice 2 2 1 (by omega)]
  decide

/-- Sharpness witness for `b = 2, g = 2, k = 5`: `IntegerSlopeFlawSlice 2 2 5` is empty. -/
theorem isEmpty_integerSlopeFlawSlice_two_two_five :
    IsEmpty (IntegerSlopeFlawSlice 2 2 5) :=
  isEmpty_integerSlopeFlawSlice_of_lt (by omega)

end Combinatorics
