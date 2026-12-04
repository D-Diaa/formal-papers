module

public import PaperLib.Computability.Complexity.RealRAM.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith

/-!
# Slice Combinatorics and Two-Pointer Merge Subroutines on the Real RAM

This module provides the array-slice and block-sortedness API together with the core reusable
subroutines needed for bottom-up iterative merge sort on the two-bank Real RAM:

- `PaperLib.Computability.RealRAM.arrSlice`, `PaperLib.Computability.RealRAM.BlockSorted`: list
  slices extracted from `rmem`, append/permutation/monotonicity characterizations, and
  single-element step invariants `mergeStep_left` and `mergeStep_right`.
- `PaperLib.Computability.RealRAM.minRegProg`,
  `PaperLib.Computability.RealRAM.minRegProg_exitsAt`: reusable integer-register `min` gadget
  executing in at most `4` steps.
- `PaperLib.Computability.RealRAM.mergeCondUpdate`, `PaperLib.Computability.RealRAM.mainMergeStep`,
  `PaperLib.Computability.RealRAM.mainMergeBody`, `PaperLib.Computability.RealRAM.mergeBlockInit`:
  setup and two-pointer comparison-and-emit loop for merging two sorted runs via `rLtInd`,
  together with `mergeBlockInit_exitsAt` and `mainMerge_exitsAt`.

## Main declarations

- `PaperLib.Computability.RealRAM.arrSlice`, `PaperLib.Computability.RealRAM.BlockSorted`
- `PaperLib.Computability.RealRAM.mergeStep_left`, `PaperLib.Computability.RealRAM.mergeStep_right`
- `PaperLib.Computability.RealRAM.minRegProg`, `PaperLib.Computability.RealRAM.minRegProg_exitsAt`
- `PaperLib.Computability.RealRAM.mergeBlockInit`,
  `PaperLib.Computability.RealRAM.mergeBlockInit_exitsAt`
- `PaperLib.Computability.RealRAM.mainMergeBody`, `PaperLib.Computability.RealRAM.mainMerge_exitsAt`
-/

public section

namespace PaperLib.Computability.RealRAM

section SlicePerm

/-- List slice `rmem[base + l .. base + r - 1]` extracted from real memory `rm`. -/
@[expose] def arrSlice (rm : ℕ → ℝ) (base l r : ℕ) : List ℝ :=
  (List.range (r - l)).map fun t => rm (base + (l + t))

/-- Definitional unfolding of `arrSlice`. -/
lemma arrSlice_def (rm : ℕ → ℝ) (base l r : ℕ) :
    arrSlice rm base l r = (List.range (r - l)).map fun t => rm (base + (l + t)) := rfl

@[simp] lemma arrSlice_self (rm : ℕ → ℝ) (base l : ℕ) : arrSlice rm base l l = [] := by
  simp [arrSlice]

lemma arrSlice_of_le (rm : ℕ → ℝ) (base : ℕ) {l r : ℕ} (h : r ≤ l) :
    arrSlice rm base l r = [] := by
  simp [arrSlice, Nat.sub_eq_zero_of_le h]

@[simp] lemma arrSlice_length (rm : ℕ → ℝ) (base l r : ℕ) :
    (arrSlice rm base l r).length = r - l := by
  simp [arrSlice]

lemma arrSlice_append (rm : ℕ → ℝ) (base : ℕ) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    arrSlice rm base l r = arrSlice rm base l m ++ arrSlice rm base m r := by
  have hsub : r - l = (m - l) + (r - m) := by omega
  rw [arrSlice, hsub, List.range_add, List.map_append]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  have hidx : l + (m - l + t) = m + t := by omega
  simp [hidx]

lemma arrSlice_succ_right (rm : ℕ → ℝ) (base : ℕ) {l r : ℕ} (hlr : l ≤ r) :
    arrSlice rm base l (r + 1) = arrSlice rm base l r ++ [rm (base + r)] := by
  rw [arrSlice_append rm base hlr (Nat.le_succ r)]
  congr 1
  rw [arrSlice_def, show r + 1 - r = 1 by omega]
  simp

lemma arrSlice_eq_of_eq {rm₁ rm₂ : ℕ → ℝ} (base l r : ℕ)
    (heq : ∀ p, l ≤ p → p < r → rm₁ (base + p) = rm₂ (base + p)) :
    arrSlice rm₁ base l r = arrSlice rm₂ base l r := by
  rw [arrSlice_def, arrSlice_def]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  exact heq (l + t) (by omega) (by omega)

lemma arrSlice_pairwise_iff_monotone {rm : ℕ → ℝ} {base l r : ℕ} :
    (arrSlice rm base l r).Pairwise (· ≤ ·) ↔
      ∀ i j, l ≤ i → i ≤ j → j < r → rm (base + i) ≤ rm (base + j) := by
  simp only [arrSlice, List.pairwise_map]
  constructor
  · intro h i j hli hij hjr
    have hij_t : i - l ≤ j - l := by omega
    rcases eq_or_lt_of_le hij_t with heq | hlt
    · have : i = j := by omega
      subst this; exact le_rfl
    · have hpair := List.pairwise_iff_getElem.mp h (i - l) (j - l)
        (by rw [List.length_range]; omega) (by rw [List.length_range]; omega) hlt
      simp only [List.getElem_range] at hpair
      have hi_eq : l + (i - l) = i := by omega
      have hj_eq : l + (j - l) = j := by omega
      simpa [hi_eq, hj_eq] using hpair
  · intro h
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_range] at ha hb
    simp only [List.getElem_range]
    exact h (l + a) (l + b) (by omega) (by omega) (by omega)

lemma arrSlice_pairwise_of_le_one {rm : ℕ → ℝ} {base l r : ℕ} (h : r ≤ l + 1) :
    (arrSlice rm base l r).Pairwise (· ≤ ·) := by
  rw [arrSlice_pairwise_iff_monotone]
  intro i j _ _ _
  have : i = j := by omega
  subst this; exact le_rfl

/-- `BlockSorted rm base n blockSize` holds when every chunk
`[q * blockSize, min ((q + 1) * blockSize) n)` of `rm` starting at `base` is nondecreasing. -/
@[expose] def BlockSorted (rm : ℕ → ℝ) (base n blockSize : ℕ) : Prop :=
  ∀ q : ℕ, q * blockSize < n →
    (arrSlice rm base (q * blockSize) (min ((q + 1) * blockSize) n)).Pairwise (· ≤ ·)

/-- Definitional unfolding of `BlockSorted`. -/
lemma blockSorted_def (rm : ℕ → ℝ) (base n blockSize : ℕ) :
    BlockSorted rm base n blockSize =
      ∀ q : ℕ, q * blockSize < n →
        (arrSlice rm base (q * blockSize) (min ((q + 1) * blockSize) n)).Pairwise (· ≤ ·) := rfl

lemma blockSorted_one (rm : ℕ → ℝ) (base n : ℕ) : BlockSorted rm base n 1 := by
  intro q _
  apply arrSlice_pairwise_of_le_one
  omega

lemma blockSorted_eq_of_eq {rm₁ rm₂ : ℕ → ℝ} {base n blockSize : ℕ}
    (heq : ∀ p < n, rm₁ (base + p) = rm₂ (base + p))
    (hs : BlockSorted rm₁ base n blockSize) : BlockSorted rm₂ base n blockSize := by
  intro q hq
  rw [← arrSlice_eq_of_eq base (q * blockSize) (min ((q + 1) * blockSize) n)
    (fun p _ hp => heq p (lt_of_lt_of_le hp (min_le_right _ _)))]
  exact hs q hq

lemma arrSlice_pairwise_of_blockSorted {rm : ℕ → ℝ} {base n blockSize : ℕ}
    (hge : n ≤ blockSize) (hs : BlockSorted rm base n blockSize) :
    (arrSlice rm base 0 n).Pairwise (· ≤ ·) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hq0 : 0 * blockSize < n := by omega
    have h := hs 0 hq0
    have hmin : min ((0 + 1) * blockSize) n = n := min_eq_right (by omega)
    rw [Nat.zero_mul, hmin] at h
    exact h

/-- Single left-branch emission invariant step shared by `mainMerge` and `leftTail`. -/
lemma mergeStep_left {rm0 : ℕ → ℝ} {arrBase tmpBase left mid right : ℕ}
    {rm rm' : ℕ → ℝ} {i j k : ℕ}
    (hSortL : (arrSlice rm0 arrBase left mid).Pairwise (· ≤ ·))
    (hSortT : (arrSlice rm tmpBase left k).Pairwise (· ≤ ·))
    (hPerm : (arrSlice rm tmpBase left k).Perm
      (arrSlice rm0 arrBase left i ++ arrSlice rm0 arrBase mid j))
    (hFront : ∀ x ∈ arrSlice rm tmpBase left k,
      (i < mid → x ≤ rm0 (arrBase + i)) ∧ (j < right → x ≤ rm0 (arrBase + j)))
    (hli : left ≤ i) (him : i < mid) (hlk : left ≤ k)
    (hcmp : j < right → rm0 (arrBase + i) ≤ rm0 (arrBase + j))
    (hrm' : ∀ x ≥ 1, rm' x = Function.update rm (tmpBase + k) (rm0 (arrBase + i)) x)
    (htmp1 : 1 ≤ tmpBase) :
    (arrSlice rm' tmpBase left (k + 1)).Pairwise (· ≤ ·) ∧
    (arrSlice rm' tmpBase left (k + 1)).Perm
      (arrSlice rm0 arrBase left (i + 1) ++ arrSlice rm0 arrBase mid j) ∧
    (∀ x ∈ arrSlice rm' tmpBase left (k + 1),
      (i + 1 < mid → x ≤ rm0 (arrBase + (i + 1))) ∧
      (j < right → x ≤ rm0 (arrBase + j))) := by
  have hkeep : arrSlice rm' tmpBase left k = arrSlice rm tmpBase left k := by
    apply arrSlice_eq_of_eq
    intro p _ hp
    rw [hrm' (tmpBase + p) (by omega), Function.update_of_ne (by omega)]
  have hnew : rm' (tmpBase + k) = rm0 (arrBase + i) := by
    rw [hrm' (tmpBase + k) (by omega), Function.update_self]
  have hsucc : arrSlice rm' tmpBase left (k + 1) =
      arrSlice rm tmpBase left k ++ [rm0 (arrBase + i)] := by
    rw [arrSlice_succ_right rm' tmpBase hlk, hkeep, hnew]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsucc, List.pairwise_append]
    refine ⟨hSortT, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact (hFront a ha).1 him
  · rw [hsucc, arrSlice_succ_right rm0 arrBase hli]
    refine (hPerm.append_right [rm0 (arrBase + i)]).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · intro x hx
    rw [hsucc, List.mem_append, List.mem_singleton] at hx
    have hmonoL : i + 1 < mid → rm0 (arrBase + i) ≤ rm0 (arrBase + (i + 1)) := fun hi1 =>
      (arrSlice_pairwise_iff_monotone.mp hSortL) i (i + 1) hli (by omega) hi1
    rcases hx with hx | rfl
    · exact ⟨fun hi1 => le_trans ((hFront x hx).1 him) (hmonoL hi1), (hFront x hx).2⟩
    · exact ⟨hmonoL, hcmp⟩

/-- Single right-branch emission invariant step shared by `mainMerge` and `rightTail`. -/
lemma mergeStep_right {rm0 : ℕ → ℝ} {arrBase tmpBase left mid right : ℕ}
    {rm rm' : ℕ → ℝ} {i j k : ℕ}
    (hSortR : (arrSlice rm0 arrBase mid right).Pairwise (· ≤ ·))
    (hSortT : (arrSlice rm tmpBase left k).Pairwise (· ≤ ·))
    (hPerm : (arrSlice rm tmpBase left k).Perm
      (arrSlice rm0 arrBase left i ++ arrSlice rm0 arrBase mid j))
    (hFront : ∀ x ∈ arrSlice rm tmpBase left k,
      (i < mid → x ≤ rm0 (arrBase + i)) ∧ (j < right → x ≤ rm0 (arrBase + j)))
    (hmj : mid ≤ j) (hjr : j < right) (hlk : left ≤ k)
    (hcmp : i < mid → rm0 (arrBase + j) ≤ rm0 (arrBase + i))
    (hrm' : ∀ x ≥ 1, rm' x = Function.update rm (tmpBase + k) (rm0 (arrBase + j)) x)
    (htmp1 : 1 ≤ tmpBase) :
    (arrSlice rm' tmpBase left (k + 1)).Pairwise (· ≤ ·) ∧
    (arrSlice rm' tmpBase left (k + 1)).Perm
      (arrSlice rm0 arrBase left i ++ arrSlice rm0 arrBase mid (j + 1)) ∧
    (∀ x ∈ arrSlice rm' tmpBase left (k + 1),
      (i < mid → x ≤ rm0 (arrBase + i)) ∧
      (j + 1 < right → x ≤ rm0 (arrBase + (j + 1)))) := by
  have hkeep : arrSlice rm' tmpBase left k = arrSlice rm tmpBase left k := by
    apply arrSlice_eq_of_eq
    intro p _ hp
    rw [hrm' (tmpBase + p) (by omega), Function.update_of_ne (by omega)]
  have hnew : rm' (tmpBase + k) = rm0 (arrBase + j) := by
    rw [hrm' (tmpBase + k) (by omega), Function.update_self]
  have hsucc : arrSlice rm' tmpBase left (k + 1) =
      arrSlice rm tmpBase left k ++ [rm0 (arrBase + j)] := by
    rw [arrSlice_succ_right rm' tmpBase hlk, hkeep, hnew]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsucc, List.pairwise_append]
    refine ⟨hSortT, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact (hFront a ha).2 hjr
  · rw [hsucc, arrSlice_succ_right rm0 arrBase hmj]
    refine (hPerm.append_right [rm0 (arrBase + j)]).trans ?_
    rw [List.append_assoc]
  · intro x hx
    rw [hsucc, List.mem_append, List.mem_singleton] at hx
    have hmonoR : j + 1 < right → rm0 (arrBase + j) ≤ rm0 (arrBase + (j + 1)) := fun hj1 =>
      (arrSlice_pairwise_iff_monotone.mp hSortR) j (j + 1) hmj (by omega) hj1
    rcases hx with hx | rfl
    · exact ⟨(hFront x hx).1, fun hj1 => le_trans ((hFront x hx).2 hjr) (hmonoR hj1)⟩
    · exact ⟨hcmp, hmonoR⟩

end SlicePerm

section Subroutines

/-- Reusable two-bank Real RAM gadget storing `min (imem a) (imem b)` in `imem dst` using
condition flag `flag` (assuming `flag ≠ a`, `flag ≠ b`). -/
@[expose] def minRegProg (dst a b flag : ℕ) : List Instr :=
  seq [.iLt flag a b] (ifZero flag [.iMov dst b] [.iMov dst a])

/-- Definitional unfolding of `minRegProg`. -/
lemma minRegProg_def (dst a b flag : ℕ) :
    minRegProg dst a b flag =
      seq [.iLt flag a b] (ifZero flag [.iMov dst b] [.iMov dst a]) := rfl

/-- Updates `imem 14 := 1` iff `imem 11 < imem 9 ∧ imem 12 < imem 10`. -/
@[expose] def mergeCondUpdate : List Instr :=
  [.iLt 14 11 9, .iLt 15 12 10, .iMul 14 14 15]

/-- Single comparison-and-emit step of the two-pointer merge loop. -/
@[expose] def mainMergeStep : List Instr :=
  seq [.iAdd 15 1 11, .iAdd 16 1 12, .rLtInd 17 16 15]
    (ifZero 17
      [.rLoad 0 15, .iAdd 15 2 13, .rStore 15 0, .iAdd 11 11 3, .iAdd 13 13 3]
      [.rLoad 0 16, .iAdd 16 2 13, .rStore 16 0, .iAdd 12 12 3, .iAdd 13 13 3])

/-- Loop body for the joint two-pointer merge loop (`while i < mid ∧ j < right`). -/
@[expose] def mainMergeBody : List Instr :=
  seq mainMergeStep mergeCondUpdate

/-- Computes `mid = min (left + width) n`, `right = min (left + 2 * width) n`, initializes
`(i, j, k) = (left, mid, left)`, and sets `mergeCond`. -/
@[expose] def mergeBlockInit : List Instr :=
  seq
    (seq [.iAdd 15 7 5] (minRegProg 9 15 0 14))
    (seq
      (seq [.iMul 15 4 5, .iAdd 15 7 15] (minRegProg 10 15 0 14))
      (seq [.iMov 11 7, .iMov 12 9, .iMov 13 7] mergeCondUpdate))

/-- Left-tail drain body (`while i < mid`). -/
@[expose] def leftTailBody : List Instr :=
  [.iAdd 15 1 11, .rLoad 0 15, .iAdd 16 2 13, .rStore 16 0, .iAdd 11 11 3, .iAdd 13 13 3,
    .iLt 14 11 9]

/-- Definitional unfolding of `leftTailBody`. -/
lemma leftTailBody_def :
    leftTailBody =
      [.iAdd 15 1 11, .rLoad 0 15, .iAdd 16 2 13, .rStore 16 0, .iAdd 11 11 3, .iAdd 13 13 3,
        .iLt 14 11 9] := rfl

/-- Right-tail drain body (`while j < right`). -/
@[expose] def rightTailBody : List Instr :=
  [.iAdd 15 1 12, .rLoad 0 15, .iAdd 16 2 13, .rStore 16 0, .iAdd 12 12 3, .iAdd 13 13 3,
    .iLt 14 12 10]

/-- Definitional unfolding of `rightTailBody`. -/
lemma rightTailBody_def :
    rightTailBody =
      [.iAdd 15 1 12, .rLoad 0 15, .iAdd 16 2 13, .rStore 16 0, .iAdd 12 12 3, .iAdd 13 13 3,
        .iLt 14 12 10] := rfl

/-- Advances `left := right` and updates `innerCond := (left < n)`. -/
@[expose] def mergeBlockEnd : List Instr :=
  [.iMov 7 10, .iLt 8 7 0]

/-- Definitional unfolding of `mergeBlockEnd`. -/
lemma mergeBlockEnd_def :
    mergeBlockEnd = [.iMov 7 10, .iLt 8 7 0] := rfl

/-- Body of the inner `left`-loop merging `[left, mid)` and `[mid, right)` from `arr` into `tmp`.
-/
@[expose] def mergeBlockBody : List Instr :=
  seq
    (seq mergeBlockInit
      (seq (whileNZ 14 mainMergeBody)
        (seq (seq [.iLt 14 11 9] (whileNZ 14 leftTailBody))
             (seq [.iLt 14 12 10] (whileNZ 14 rightTailBody)))))
    mergeBlockEnd

/-- Initialization fragment for `copyBackProg`. -/
@[expose] def copyBackInit : List Instr :=
  [.iConst 11 0, .iLt 14 11 0]

/-- Definitional unfolding of `copyBackInit`. -/
lemma copyBackInit_def :
    copyBackInit = [.iConst 11 0, .iLt 14 11 0] := rfl

/-- Loop body copying `tmp[c]` into `arr[c]` and advancing `c := c + 1`. -/
@[expose] def copyBackBody : List Instr :=
  [.iAdd 16 2 11, .rLoad 0 16, .iAdd 15 1 11, .rStore 15 0, .iAdd 11 11 3, .iLt 14 11 0]

/-- Definitional unfolding of `copyBackBody`. -/
lemma copyBackBody_def :
    copyBackBody =
      [.iAdd 16 2 11, .rLoad 0 16, .iAdd 15 1 11, .rStore 15 0, .iAdd 11 11 3, .iLt 14 11 0] :=
  rfl

/-- Linear pass copying `rmem[tmpBase .. tmpBase + n - 1]` into
`rmem[arrBase .. arrBase + n - 1]`. -/
@[expose] def copyBackProg : List Instr :=
  seq copyBackInit (whileNZ 14 copyBackBody)

/-- Body of the outer merge-sort pass of width `width` (`imem 5`). -/
@[expose] def mergeSortOuterBody : List Instr :=
  seq
    (seq [.iConst 7 0, .iLt 8 7 0] (whileNZ 8 mergeBlockBody))
    (seq copyBackProg [.iMul 5 5 4, .iLt 6 5 0])

/-- Initialization fragment for `mergeSortProg`. -/
@[expose] def mergeSortInit : List Instr :=
  [.iConst 3 1, .iConst 4 2, .iConst 5 1, .iLt 6 5 0]

/-- Definitional unfolding of `mergeSortInit`. -/
lemma mergeSortInit_def :
    mergeSortInit = [.iConst 3 1, .iConst 4 2, .iConst 5 1, .iLt 6 5 0] := rfl

/-- Fixed zero-parameter two-bank Real RAM program performing iterative bottom-up merge sort on
`rmem[arrBase .. arrBase + n - 1]` using scratch buffer `rmem[tmpBase .. tmpBase + n - 1]`,
reading `(n, arrBase, tmpBase)` from integer registers `0..2` and using integer scratch registers
`3..17` and real scratch register `0`. -/
@[expose] noncomputable def mergeSortProg : List Instr :=
  seq (seq mergeSortInit (whileNZ 6 mergeSortOuterBody)) [.halt]

/-- Definitional unfolding of `mergeSortProg`. -/
lemma mergeSortProg_def :
    mergeSortProg = seq (seq mergeSortInit (whileNZ 6 mergeSortOuterBody)) [.halt] := rfl

/-- Execution specification for `minRegProg`. -/
lemma minRegProg_exitsAt (dst a b flag : ℕ)
    (hfa : flag ≠ a) (hfb : flag ≠ b) {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ t s',
      ExitsAt (minRegProg dst a b flag) s t s' ∧
      t ≤ 4 ∧
      s'.imem dst = min (s.imem a) (s.imem b) ∧
      (∀ r, r ≠ flag → r ≠ dst → s'.imem r = s.imem r) ∧
      s'.rmem = s.rmem ∧
      s'.writtenR = s.writtenR ∧
      s'.writtenI ⊆ s.writtenI ∪ {flag, dst} := by
  have h1 : ExitsAt [.iLt flag a b] s 1 (execList [.iLt flag a b] s) :=
    exitsAt_of_isStraightLine (by trivial) hs hh
  let s1 := execList [.iLt flag a b] s
  have hs1_eq : s1 = s.writeI flag (if s.imem a < s.imem b then 1 else 0) := by simp [s1]
  have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := by simp [hs1_eq, hh]
  let pThen : List Instr := [.iMov dst b]
  let pElse : List Instr := [.iMov dst a]
  obtain ⟨t2, s2, hIf, hT, hE⟩ :=
    ifZero_exitsAt (cond := flag) (pThen := pThen) (pElse := pElse)
      (s := { s1 with pc := 0 }) rfl hs1_hh
      (fun _ => exitsAt_of_isStraightLine (by trivial) rfl hs1_hh)
      (fun _ => exitsAt_of_isStraightLine (by trivial) rfl hs1_hh)
  refine ⟨1 + t2, { s2 with pc := (minRegProg dst a b flag).length },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [minRegProg_def]; exact seq_exitsAt hs h1 hIf
  · by_cases hf : s1.imem flag = 0
    · obtain ⟨rfl, _⟩ := hT hf; dsimp [pThen]; omega
    · obtain ⟨rfl, _⟩ := hE hf; dsimp [pElse]; omega
  · by_cases hlt : s.imem a < s.imem b
    · have hf : s1.imem flag ≠ 0 := by simp [hs1_eq, hlt]
      obtain ⟨_, rfl⟩ := hE hf
      dsimp [pElse]; simp [hs1_eq, hfa.symm, min_eq_left (le_of_lt hlt)]
    · have hle : s.imem b ≤ s.imem a := not_lt.mp hlt
      have hf : s1.imem flag = 0 := by simp [hs1_eq, hlt]
      obtain ⟨_, rfl⟩ := hT hf
      dsimp [pThen]; simp [hs1_eq, hfb.symm, min_eq_right hle]
  · intro r hrf hrd
    by_cases hf : s1.imem flag = 0
    · obtain ⟨_, rfl⟩ := hT hf; dsimp [pThen]; simp [hs1_eq, hrf, hrd]
    · obtain ⟨_, rfl⟩ := hE hf; dsimp [pElse]; simp [hs1_eq, hrf, hrd]
  · by_cases hf : s1.imem flag = 0
    · obtain ⟨_, rfl⟩ := hT hf; dsimp [pThen]; simp [hs1_eq]
    · obtain ⟨_, rfl⟩ := hE hf; dsimp [pElse]; simp [hs1_eq]
  · by_cases hf : s1.imem flag = 0
    · obtain ⟨_, rfl⟩ := hT hf; dsimp [pThen]; simp [hs1_eq]
    · obtain ⟨_, rfl⟩ := hE hf; dsimp [pElse]; simp [hs1_eq]
  · intro x hx
    by_cases hf : s1.imem flag = 0
    · obtain ⟨_, rfl⟩ := hT hf
      simp only [pThen, hs1_eq, execList_cons, execList_nil, execInstr_iMov,
        State.writeI_writtenI, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto
    · obtain ⟨_, rfl⟩ := hE hf
      simp only [pElse, hs1_eq, execList_cons, execList_nil, execInstr_iMov,
        State.writeI_writtenI, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto

private lemma mergeCondUpdate_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s',
      ExitsAt mergeCondUpdate s 3 s' ∧
      s'.imem 14 = (if s.imem 11 < s.imem 9 ∧ s.imem 12 < s.imem 10 then 1 else 0) ∧
      (∀ r, r ≠ 14 → r ≠ 15 → s'.imem r = s.imem r) ∧
      s'.rmem = s.rmem ∧
      s'.writtenR = s.writtenR ∧
      s'.writtenI ⊆ s.writtenI ∪ {14, 15} := by
  refine ⟨execList mergeCondUpdate s, exitsAt_of_isStraightLine (by trivial) hs hh,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mergeCondUpdate, execList_cons, execList_nil, execInstr_iLt, execInstr_iMul,
      State.writeI_imem, Function.update_self,
      Function.update_of_ne (by decide : (14 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (12 : ℕ) ≠ 14),
      Function.update_of_ne (by decide : (10 : ℕ) ≠ 14)]
    split_ifs <;> simp_all
  · intro r h14 h15; simp [mergeCondUpdate, h14, h15]
  · simp [mergeCondUpdate]
  · simp [mergeCondUpdate]
  · intro x hx
    simp only [mergeCondUpdate, execList_cons, execList_nil, execInstr_iLt, execInstr_iMul,
      State.writeI_writtenI, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma mainMergeStep_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    let aVal := s.rmem (s.imem 1 + s.imem 11).natAbs
    let bVal := s.rmem (s.imem 1 + s.imem 12).natAbs
    let dstAddr := (s.imem 2 + s.imem 13).natAbs
    ∃ t s',
      ExitsAt mainMergeStep s t s' ∧
      t ≤ 10 ∧
      ((aVal ≤ bVal →
        (∀ x ≥ 1, s'.rmem x = Function.update s.rmem dstAddr aVal x) ∧
        s'.imem 11 = s.imem 11 + s.imem 3 ∧
        s'.imem 12 = s.imem 12) ∧
       (bVal < aVal →
        (∀ x ≥ 1, s'.rmem x = Function.update s.rmem dstAddr bVal x) ∧
        s'.imem 11 = s.imem 11 ∧
        s'.imem 12 = s.imem 12 + s.imem 3)) ∧
      s'.imem 13 = s.imem 13 + s.imem 3 ∧
      (∀ r, r < 11 → s'.imem r = s.imem r) ∧
      (∀ r, 17 < r → s'.imem r = s.imem r) ∧
      s'.writtenR ⊆ s.writtenR ∪ {0, dstAddr} ∧
      s'.writtenI ⊆ s.writtenI ∪ {11, 12, 13, 15, 16, 17} := by
  let pPre : List Instr := [.iAdd 15 1 11, .iAdd 16 1 12, .rLtInd 17 16 15]
  let pThen : List Instr :=
    [.rLoad 0 15, .iAdd 15 2 13, .rStore 15 0, .iAdd 11 11 3, .iAdd 13 13 3]
  let pElse : List Instr :=
    [.rLoad 0 16, .iAdd 16 2 13, .rStore 16 0, .iAdd 12 12 3, .iAdd 13 13 3]
  have hPre : ExitsAt pPre s 3 (execList pPre s) :=
    exitsAt_of_isStraightLine (by trivial) hs hh
  let s1 := execList pPre s
  have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := by simp [s1, pPre, hh]
  have hs1_17 : s1.imem 17 =
      if s.rmem (s.imem 1 + s.imem 12).natAbs < s.rmem (s.imem 1 + s.imem 11).natAbs
      then 1 else 0 := by simp [s1, pPre]
  obtain ⟨t2, s2, hIf, hT, hE⟩ :=
    ifZero_exitsAt (cond := 17) (pThen := pThen) (pElse := pElse)
      (s := { s1 with pc := 0 }) rfl hs1_hh
      (fun _ => exitsAt_of_isStraightLine (by trivial) rfl hs1_hh)
      (fun _ => exitsAt_of_isStraightLine (by trivial) rfl hs1_hh)
  refine ⟨3 + t2, { s2 with pc := mainMergeStep.length },
    seq_exitsAt hs hPre hIf, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hf : s1.imem 17 = 0
    · obtain ⟨rfl, _⟩ := hT hf; dsimp [pThen]; omega
    · obtain ⟨rfl, _⟩ := hE hf; dsimp [pElse]; omega
  · intro hle
    have hf : s1.imem 17 = 0 := by
      rw [hs1_17]; exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hle)
    obtain ⟨_, rfl⟩ := hT hf
    refine ⟨?_, by dsimp [pThen]; simp [s1, pPre], by dsimp [pThen]; simp [s1, pPre]⟩
    intro x hx
    dsimp [pThen]
    simp only [s1, pPre, execList_cons, execList_nil, execInstr_iAdd,
      execInstr_rLtInd, State.writeI_rmem, State.writeI_imem, Function.update_self,
      Function.update_of_ne (by decide : (15 : ℕ) ≠ 17),
      Function.update_of_ne (by decide : (15 : ℕ) ≠ 16),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 17),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 16),
      Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (13 : ℕ) ≠ 17),
      Function.update_of_ne (by decide : (13 : ℕ) ≠ 16),
      Function.update_apply]
    split_ifs with h1 h2
    · rfl
    · omega
    · rfl
  · intro hlt
    have hf : s1.imem 17 ≠ 0 := by
      rw [hs1_17, ite_eq_left_iff.mpr fun h => absurd hlt h]; decide
    obtain ⟨_, rfl⟩ := hE hf
    refine ⟨?_, by dsimp [pElse]; simp [s1, pPre], by dsimp [pElse]; simp [s1, pPre]⟩
    have hs1_16 : s1.imem 16 = s.imem 1 + s.imem 12 := by simp [s1, pPre]
    have hs1_2 : s1.imem 2 = s.imem 2 := by simp [s1, pPre]
    have hs1_13 : s1.imem 13 = s.imem 13 := by simp [s1, pPre]
    intro x hx
    dsimp [pElse]
    simp only [hs1_16, hs1_2, hs1_13, Function.update_self, Function.update_apply]
    have hs1_rmem : s1.rmem = s.rmem := rfl
    rw [hs1_rmem]
    split_ifs with h1 h2
    · rfl
    · omega
    · rfl
  · by_cases hf : s1.imem 17 = 0
    · obtain ⟨_, rfl⟩ := hT hf; dsimp [pThen]; simp [s1, pPre]
    · obtain ⟨_, rfl⟩ := hE hf; dsimp [pElse]; simp [s1, pPre]
  · intro r hr
    have hne11 : r ≠ 11 := by omega
    have hne12 : r ≠ 12 := by omega
    have hne13 : r ≠ 13 := by omega
    have hne15 : r ≠ 15 := by omega
    have hne16 : r ≠ 16 := by omega
    have hne17 : r ≠ 17 := by omega
    by_cases hf : s1.imem 17 = 0
    · obtain ⟨_, rfl⟩ := hT hf; dsimp [pThen]; simp [s1, pPre, hne11, hne13, hne15, hne16, hne17]
    · obtain ⟨_, rfl⟩ := hE hf; dsimp [pElse]; simp [s1, pPre, hne12, hne13, hne15, hne16, hne17]
  · intro r hr
    have hne11 : r ≠ 11 := by omega
    have hne12 : r ≠ 12 := by omega
    have hne13 : r ≠ 13 := by omega
    have hne15 : r ≠ 15 := by omega
    have hne16 : r ≠ 16 := by omega
    have hne17 : r ≠ 17 := by omega
    by_cases hf : s1.imem 17 = 0
    · obtain ⟨_, rfl⟩ := hT hf; dsimp [pThen]; simp [s1, pPre, hne11, hne13, hne15, hne16, hne17]
    · obtain ⟨_, rfl⟩ := hE hf; dsimp [pElse]; simp [s1, pPre, hne12, hne13, hne15, hne16, hne17]
  · intro x hx
    by_cases hf : s1.imem 17 = 0
    · obtain ⟨_, rfl⟩ := hT hf
      dsimp [pThen] at hx
      simp only [s1, pPre, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLtInd,
        State.writeI_writtenR, State.writeI_imem,
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 17),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 16),
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 17),
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 16),
        Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto
    · obtain ⟨_, rfl⟩ := hE hf
      dsimp [pElse] at hx
      simp only [s1, pPre, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLtInd,
        State.writeI_writtenR, State.writeI_imem,
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 16),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 17),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 16),
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 17),
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
        Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto
  · intro x hx
    by_cases hf : s1.imem 17 = 0
    · obtain ⟨_, rfl⟩ := hT hf
      dsimp [pThen] at hx
      simp only [s1, pPre, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLtInd,
        State.writeI_writtenI, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto
    · obtain ⟨_, rfl⟩ := hE hf
      dsimp [pElse] at hx
      simp only [s1, pPre, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLtInd,
        State.writeI_writtenI, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto

/-- Execution specification for `mergeBlockInit`. -/
lemma mergeBlockInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    {n width left : ℕ} (hn : s.imem 0 = n) (h2 : s.imem 4 = 2)
    (hw : s.imem 5 = width) (hl : s.imem 7 = left) :
    let mid := min (left + width) n
    let right := min (left + 2 * width) n
    ∃ t s',
      ExitsAt mergeBlockInit s t s' ∧
      t ≤ 17 ∧
      s'.imem 9 = mid ∧
      s'.imem 10 = right ∧
      s'.imem 11 = left ∧
      s'.imem 12 = mid ∧
      s'.imem 13 = left ∧
      s'.imem 14 = (if left < mid ∧ mid < right then 1 else 0) ∧
      (∀ r ≤ 8, s'.imem r = s.imem r) ∧
      (∀ r, 15 < r → s'.imem r = s.imem r) ∧
      s'.rmem = s.rmem ∧
      s'.writtenR = s.writtenR ∧
      s'.writtenI ⊆ s.writtenI ∪ Finset.Icc 9 15 := by
  have h_add1 : ExitsAt [.iAdd 15 7 5] s 1 (execList [.iAdd 15 7 5] s) :=
    exitsAt_of_isStraightLine (by trivial) hs hh
  let s1 := execList [.iAdd 15 7 5] s
  have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := by simp [s1, hh]
  have hs1_15 : s1.imem 15 = ((left + width : ℕ) : ℤ) := by simp [s1, hl, hw]
  have hs1_0 : s1.imem 0 = n := by simp [s1, hn]
  obtain ⟨t2, s2, hMin1, ht2, hs2_9, hs2_keep, hs2_rm, hs2_wR, hs2_wI⟩ :=
    minRegProg_exitsAt 9 15 0 14 (by decide) (by decide) (s := { s1 with pc := 0 }) rfl hs1_hh
  have h12 : ExitsAt (seq [.iAdd 15 7 5] (minRegProg 9 15 0 14)) s (1 + t2)
      { s2 with pc := (seq [.iAdd 15 7 5] (minRegProg 9 15 0 14)).length } :=
    seq_exitsAt hs h_add1 hMin1
  have hs2_9' : s2.imem 9 = ((min (left + width) n : ℕ) : ℤ) := by
    rw [hs2_9]; dsimp only; rw [hs1_15, hs1_0]; norm_cast
  have hs2_keep8 : ∀ r ≤ 8, s2.imem r = s.imem r := fun r hr => by
    rw [hs2_keep r (by omega) (by omega)]; simp [s1, show r ≠ 15 by omega]
  have hs2_keep15 : ∀ r, 15 < r → s2.imem r = s.imem r := fun r hr => by
    rw [hs2_keep r (by omega) (by omega)]; simp [s1, show r ≠ 15 by omega]
  let s2p : State := { s2 with pc := 0 }
  have hs2p_hh : s2p.halted = false := hMin1.2.2.2
  let pMulAdd : List Instr := [.iMul 15 4 5, .iAdd 15 7 15]
  have h_mulAdd : ExitsAt pMulAdd s2p 2 (execList pMulAdd s2p) :=
    exitsAt_of_isStraightLine (by trivial) rfl hs2p_hh
  let s3 := execList pMulAdd s2p
  have hs3_hh : ({ s3 with pc := 0 } : State).halted = false := by simp [s3, pMulAdd, hs2p_hh]
  have hs3_15 : s3.imem 15 = ((left + 2 * width : ℕ) : ℤ) := by
    simp only [s3, pMulAdd, s2p, execList_cons, execList_nil, execInstr_iMul, execInstr_iAdd,
      State.writeI_imem, Function.update_self, Function.update_of_ne (by decide : (7 : ℕ) ≠ 15)]
    rw [hs2_keep8 4 (by decide), hs2_keep8 5 (by decide), hs2_keep8 7 (by decide), h2, hw, hl]
    push_cast; ring
  have hs3_0 : s3.imem 0 = n := by simp [s3, pMulAdd, s2p, hs2_keep8 0 (by decide), hn]
  have hs3_9 : s3.imem 9 = ((min (left + width) n : ℕ) : ℤ) := by simp [s3, pMulAdd, s2p, hs2_9']
  obtain ⟨t4, s4, hMin2, ht4, hs4_10, hs4_keep, hs4_rm, hs4_wR, hs4_wI⟩ :=
    minRegProg_exitsAt 10 15 0 14 (by decide) (by decide) (s := { s3 with pc := 0 }) rfl hs3_hh
  have hs4_10' : s4.imem 10 = ((min (left + 2 * width) n : ℕ) : ℤ) := by
    rw [hs4_10]; dsimp only; rw [hs3_15, hs3_0]; norm_cast
  have hs4_9 : s4.imem 9 = ((min (left + width) n : ℕ) : ℤ) := by
    rw [hs4_keep 9 (by decide) (by decide)]; exact hs3_9
  have hs4_keep8 : ∀ r ≤ 8, s4.imem r = s.imem r := fun r hr => by
    rw [hs4_keep r (by omega) (by omega)]
    simp [s3, pMulAdd, s2p, show r ≠ 15 by omega, hs2_keep8 r hr]
  have hs4_keep15 : ∀ r, 15 < r → s4.imem r = s.imem r := fun r hr => by
    rw [hs4_keep r (by omega) (by omega)]
    simp [s3, pMulAdd, s2p, show r ≠ 15 by omega, hs2_keep15 r hr]
  have h34 : ExitsAt (seq pMulAdd (minRegProg 10 15 0 14)) s2p (2 + t4)
      { s4 with pc := (seq pMulAdd (minRegProg 10 15 0 14)).length } :=
    seq_exitsAt rfl h_mulAdd hMin2
  let s4p : State := { s4 with pc := 0 }
  have hs4p_hh : s4p.halted = false := hMin2.2.2.2
  let pMovs : List Instr := [.iMov 11 7, .iMov 12 9, .iMov 13 7]
  have hMovs : ExitsAt pMovs s4p 3 (execList pMovs s4p) :=
    exitsAt_of_isStraightLine (by trivial) rfl hs4p_hh
  let s5 := execList pMovs s4p
  have hs5_hh : ({ s5 with pc := 0 } : State).halted = false := by simp [s5, pMovs, hs4p_hh]
  obtain ⟨s6, hCond, hs6_14, hs6_keep, hs6_rm, hs6_wR, hs6_wI⟩ :=
    mergeCondUpdate_exitsAt (s := { s5 with pc := 0 }) rfl hs5_hh
  have hfull := seq_exitsAt hs h12
    (seq_exitsAt (by rfl : s2p.pc = 0) h34 (seq_exitsAt rfl hMovs hCond))
  have hs5_11 : s5.imem 11 = left := by
    simp [s5, pMovs, s4p, hs4_keep8 7 (by decide), hl]
  have hs5_12 : s5.imem 12 = ((min (left + width) n : ℕ) : ℤ) := by
    simp [s5, pMovs, s4p, hs4_9]
  have hs5_13 : s5.imem 13 = left := by
    simp [s5, pMovs, s4p, hs4_keep8 7 (by decide), hl]
  refine ⟨(1 + t2) + ((2 + t4) + (3 + 3)), _, hfull, by omega,
    (hs6_keep 9 (by decide) (by decide)).trans (by simp [s5, pMovs, s4p, hs4_9]),
    (hs6_keep 10 (by decide) (by decide)).trans (by simp [s5, pMovs, s4p, hs4_10']),
    (hs6_keep 11 (by decide) (by decide)).trans hs5_11,
    (hs6_keep 12 (by decide) (by decide)).trans hs5_12,
    (hs6_keep 13 (by decide) (by decide)).trans hs5_13,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs6_14]; dsimp; rw [hs5_11, hs5_12, show s5.imem 9 = min (left + width) n from
      by simp [s5, pMovs, s4p, hs4_9], show s5.imem 10 = min (left + 2 * width) n from
      by simp [s5, pMovs, s4p, hs4_10']]; norm_cast
  · intro r hr
    exact (hs6_keep r (by omega) (by omega)).trans
      (by simp [s5, pMovs, s4p, show r ≠ 11 by omega, show r ≠ 12 by omega,
        show r ≠ 13 by omega, hs4_keep8 r hr])
  · intro r hr
    exact (hs6_keep r (by omega) (by omega)).trans
      (by simp [s5, pMovs, s4p, show r ≠ 11 by omega, show r ≠ 12 by omega,
        show r ≠ 13 by omega, hs4_keep15 r hr])
  · rw [hs6_rm]
    have h54 : s5.rmem = s4.rmem := by simp [s5, pMovs, s4p]
    have h32 : s3.rmem = s2.rmem := by simp [s3, pMulAdd, s2p]
    have h10 : s1.rmem = s.rmem := by simp [s1]
    exact h54.trans (hs4_rm.trans (h32.trans (hs2_rm.trans h10)))
  · rw [hs6_wR]
    have h54 : s5.writtenR = s4.writtenR := by simp [s5, pMovs, s4p]
    have h32 : s3.writtenR = s2.writtenR := by simp [s3, pMulAdd, s2p]
    have h10 : s1.writtenR = s.writtenR := by simp [s1]
    exact h54.trans (hs4_wR.trans (h32.trans (hs2_wR.trans h10)))
  · intro x hx
    rcases Finset.mem_union.mp (hs6_wI hx) with hx5 | hxC
    · have hx4 : x ∈ s4.writtenI ∪ {11, 12, 13} := by
        simp only [s5, pMovs, s4p, execList_cons, execList_nil, execInstr_iMov,
          State.writeI_writtenI, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton] at hx5 ⊢
        tauto
      rw [Finset.mem_union] at hx4
      rcases hx4 with hx4 | hxM
      · rcases Finset.mem_union.mp (hs4_wI hx4) with hx3 | hxM2
        · have hx2 : x ∈ s2.writtenI ∪ {15} := by
            simp only [s3, pMulAdd, s2p, execList_cons, execList_nil, execInstr_iMul,
              execInstr_iAdd, State.writeI_writtenI, Finset.mem_insert, Finset.mem_union,
              Finset.mem_singleton] at hx3 ⊢
            tauto
          rw [Finset.mem_union] at hx2
          rcases hx2 with hx2 | hx15
          · rcases Finset.mem_union.mp (hs2_wI hx2) with hx1 | hxM1
            · have hx0 : x ∈ s.writtenI ∪ {15} := by
                simp only [s1, execList_cons, execList_nil, execInstr_iAdd,
                  State.writeI_writtenI, Finset.mem_insert, Finset.mem_union,
                  Finset.mem_singleton] at hx1 ⊢
                tauto
              rw [Finset.mem_union] at hx0
              rcases hx0 with hxs | h15
              · exact Finset.mem_union_left _ hxs
              · simp only [Finset.mem_singleton] at h15
                subst h15
                exact Finset.mem_union_right _ (by simp)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hxM1
              rcases hxM1 with rfl | rfl <;> exact Finset.mem_union_right _ (by simp)
          · simp only [Finset.mem_singleton] at hx15
            subst hx15
            exact Finset.mem_union_right _ (by simp)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxM2
          rcases hxM2 with rfl | rfl <;> exact Finset.mem_union_right _ (by simp)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
        rcases hxM with rfl | rfl | rfl <;> exact Finset.mem_union_right _ (by simp)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
      rcases hxC with rfl | rfl <;> exact Finset.mem_union_right _ (by simp)

/-- Execution specification for the joint two-pointer merge loop `whileNZ 14 mainMergeBody`. -/
lemma mainMerge_exitsAt {rm0 : ℕ → ℝ} {arrBase tmpBase left mid right : ℕ}
    (harr1 : 1 ≤ arrBase) (htmp1 : 1 ≤ tmpBase)
    (hdisj : arrBase + right ≤ tmpBase ∨ tmpBase + right ≤ arrBase)
    (hlm : left ≤ mid) (hmr : mid ≤ right)
    (hSortL : (arrSlice rm0 arrBase left mid).Pairwise (· ≤ ·))
    (hSortR : (arrSlice rm0 arrBase mid right).Pairwise (· ≤ ·))
    {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (h1 : s.imem 1 = arrBase) (h2 : s.imem 2 = tmpBase) (h3 : s.imem 3 = 1)
    (h9 : s.imem 9 = mid) (h10 : s.imem 10 = right)
    (h11 : s.imem 11 = left) (h12 : s.imem 12 = mid) (h13 : s.imem 13 = left)
    (h14 : s.imem 14 = (if left < mid ∧ mid < right then 1 else 0))
    (harr : ∀ p, left ≤ p → p < right → s.rmem (arrBase + p) = rm0 (arrBase + p)) :
    let W_R : Finset ℕ := {0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right)
    let W_I : Finset ℕ := Finset.Icc 11 17
    ∃ t s',
      ExitsAt (whileNZ 14 mainMergeBody) s t s' ∧
      t ≤ 15 * (right - left) + 1 ∧
      s'.imem 1 = arrBase ∧ s'.imem 2 = tmpBase ∧ s'.imem 3 = 1 ∧
      s'.imem 9 = mid ∧ s'.imem 10 = right ∧
      (∀ r ≤ 10, s'.imem r = s.imem r) ∧
      (∀ r, 17 < r → s'.imem r = s.imem r) ∧
      (∃ i j k,
        left ≤ i ∧ i ≤ mid ∧ mid ≤ j ∧ j ≤ right ∧
        (i = mid ∨ j = right) ∧
        left ≤ k ∧ k ≤ right ∧ k - left = (i - left) + (j - mid) ∧
        s'.imem 11 = i ∧ s'.imem 12 = j ∧ s'.imem 13 = k ∧
        (arrSlice s'.rmem tmpBase left k).Pairwise (· ≤ ·) ∧
        (arrSlice s'.rmem tmpBase left k).Perm
          (arrSlice rm0 arrBase left i ++ arrSlice rm0 arrBase mid j) ∧
        (∀ x ∈ arrSlice s'.rmem tmpBase left k,
          (i < mid → x ≤ rm0 (arrBase + i)) ∧ (j < right → x ≤ rm0 (arrBase + j)))) ∧
      (∀ x ∉ W_R, s'.rmem x = s.rmem x) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  let W_R : Finset ℕ := {0} ∪ Finset.Ico (tmpBase + left) (tmpBase + right)
  let W_I : Finset ℕ := Finset.Icc 11 17
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im =>
    im 1 = arrBase ∧ im 2 = tmpBase ∧ im 3 = 1 ∧ im 9 = mid ∧ im 10 = right ∧
    (∀ r ≤ 10, im r = s.imem r) ∧
    (∀ r, 17 < r → im r = s.imem r) ∧
    (∀ x ∉ W_R, rm x = s.rmem x) ∧
    (∃ i j k,
      left ≤ i ∧ i ≤ mid ∧ mid ≤ j ∧ j ≤ right ∧
      left ≤ k ∧ k ≤ right ∧ k - left = (i - left) + (j - mid) ∧
      im 11 = i ∧ im 12 = j ∧ im 13 = k ∧
      im 14 = (if i < mid ∧ j < right then 1 else 0) ∧
      (arrSlice rm tmpBase left k).Pairwise (· ≤ ·) ∧
      (arrSlice rm tmpBase left k).Perm
        (arrSlice rm0 arrBase left i ++ arrSlice rm0 arrBase mid j) ∧
      (∀ x ∈ arrSlice rm tmpBase left k,
        (i < mid → x ≤ rm0 (arrBase + i)) ∧ (j < right → x ≤ rm0 (arrBase + j))))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im =>
    (mid - (im 11).natAbs) + (right - (im 12).natAbs)
  have hInv0 : Inv s.rmem s.imem :=
    ⟨h1, h2, h3, h9, h10, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      left, mid, left, le_rfl, hlm, le_rfl, hmr, le_rfl, hlm.trans hmr, by omega,
      h11, h12, h13, h14, by simp, by simp, fun x hx => by simp at hx⟩
  obtain ⟨t, s', hExit, ht, hInv', hcond, hwR, hwI⟩ :=
    whileNZ_exitsAt_of_variant 14 mainMergeBody Inv variant 13 W_R W_I
      (fun st _ hsh hInvS hne => by
        rcases hInvS with ⟨si1, si2, si3, si9, si10, sikeep, sikeep17, st_frame, i, j, k, hli,
          him, hmj, hjr, hlk, hkr, hk_eq, si11, si12, si13, si14, hSortT, hPerm, hFront⟩
        have hij_lt : i < mid ∧ j < right := by
          by_contra hnot
          rw [ite_eq_right_iff.mpr fun h => absurd h hnot] at si14
          exact hne si14
        have him_lt : i < mid := hij_lt.1
        have hjr_lt : j < right := hij_lt.2
        have hkr_lt : k < right := by omega
        obtain ⟨t1, s1, hStep, ht1, ⟨hL, hR⟩, hs1_13, hs1_keep, hs1_keep17, hs1_wR, hs1_wI⟩ :=
          mainMergeStep_exitsAt (s := { st with pc := 0, steps := st.steps + 1 }) rfl hsh
        dsimp only at hL hR
        have harrA : (st.imem 1 + st.imem 11).natAbs = arrBase + i := by
          rw [si1, si11]; exact Int.natAbs_natCast _
        have harrB : (st.imem 1 + st.imem 12).natAbs = arrBase + j := by
          rw [si1, si12]; exact Int.natAbs_natCast _
        have hdst : (st.imem 2 + st.imem 13).natAbs = tmpBase + k := by
          rw [si2, si13]; exact Int.natAbs_natCast _
        have hdst_mem : tmpBase + k ∈ W_R := by
          simp only [W_R, Finset.mem_union, Finset.mem_Ico]; right; omega
        have harrA_not : arrBase + i ∉ W_R := by
          simp only [W_R, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
          rcases hdisj with h | h <;> omega
        have harrB_not : arrBase + j ∉ W_R := by
          simp only [W_R, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
          rcases hdisj with h | h <;> omega
        have ha_eq : st.rmem (st.imem 1 + st.imem 11).natAbs = rm0 (arrBase + i) := by
          rw [harrA, st_frame _ harrA_not]; exact harr i hli (lt_of_lt_of_le him_lt hmr)
        have hb_eq : st.rmem (st.imem 1 + st.imem 12).natAbs = rm0 (arrBase + j) := by
          rw [harrB, st_frame _ harrB_not]; exact harr j (hlm.trans hmj) hjr_lt
        have hs1_hh : ({ s1 with pc := 0 } : State).halted = false := hStep.2.2.2
        obtain ⟨s2, hCond, hs2_14, hs2_keep, hs2_rm, hs2_wR, hs2_wI⟩ :=
          mergeCondUpdate_exitsAt (s := { s1 with pc := 0 }) rfl hs1_hh
        have hs2_keep10 : ∀ r ≤ 10, s2.imem r = s.imem r := fun r hr =>
          (hs2_keep r (by omega) (by omega)).trans ((hs1_keep r (by omega)).trans (sikeep r hr))
        have hs2_keep17 : ∀ r, 17 < r → s2.imem r = s.imem r := fun r hr =>
          (hs2_keep r (by omega) (by omega)).trans ((hs1_keep17 r hr).trans (sikeep17 r hr))
        have hs2_13 : s2.imem 13 = ((k + 1 : ℕ) : ℤ) := by
          rw [hs2_keep 13 (by decide) (by decide), hs1_13, si13, si3]; norm_cast
        refine ⟨t1 + 3, { s2 with pc := mainMergeBody.length },
          seq_exitsAt rfl hStep hCond, by omega, ?_, ?_, ?_, ?_⟩
        · refine ⟨hs2_keep10 1 (by decide) |>.trans h1, hs2_keep10 2 (by decide) |>.trans h2,
            hs2_keep10 3 (by decide) |>.trans h3, hs2_keep10 9 (by decide) |>.trans h9,
            hs2_keep10 10 (by decide) |>.trans h10, hs2_keep10, hs2_keep17, ?_, ?_⟩
          · intro x hx
            have hx0 : x ≠ 0 := fun h => hx (by simp [W_R, h])
            have hxk : x ≠ tmpBase + k := fun h => hx (by subst h; exact hdst_mem)
            have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
            rw [hs2_rm]
            by_cases hle : st.rmem (st.imem 1 + st.imem 11).natAbs ≤
                st.rmem (st.imem 1 + st.imem 12).natAbs
            · rw [(hL hle).1 x hx1, hdst, Function.update_of_ne hxk, st_frame x hx]
            · rw [(hR (lt_of_not_ge hle)).1 x hx1, hdst, Function.update_of_ne hxk, st_frame x hx]
          · by_cases hle : rm0 (arrBase + i) ≤ rm0 (arrBase + j)
            · obtain ⟨hs1_rm, hs1_11, hs1_12⟩ := hL (by rw [ha_eq, hb_eq]; exact hle)
              have hrm_s2 : ∀ x ≥ 1, s2.rmem x =
                  Function.update st.rmem (tmpBase + k) (rm0 (arrBase + i)) x := fun x hx => by
                rw [hs2_rm]; simpa [hdst, ha_eq] using hs1_rm x hx
              obtain ⟨mSort, mPerm, mFront⟩ :=
                mergeStep_left hSortL hSortT hPerm hFront hli him_lt hlk (fun _ => hle) hrm_s2 htmp1
              refine ⟨i + 1, j, k + 1, by omega, him_lt, hmj, hjr, by omega, hkr_lt, by omega,
                ?_, ?_, hs2_13, ?_, mSort, mPerm, mFront⟩
              · rw [hs2_keep 11 (by decide) (by decide), hs1_11, si11, si3]; norm_cast
              · rw [hs2_keep 12 (by decide) (by decide), hs1_12, si12]
              · rw [hs2_14]; dsimp; rw [hs1_11, hs1_12, hs1_keep 9 (by decide),
                  hs1_keep 10 (by decide), si9, si10, si11, si12, si3]; norm_cast
            · have hlt : rm0 (arrBase + j) < rm0 (arrBase + i) := lt_of_not_ge hle
              obtain ⟨hs1_rm, hs1_11, hs1_12⟩ := hR (by rw [ha_eq, hb_eq]; exact hlt)
              have hrm_s2 : ∀ x ≥ 1, s2.rmem x =
                  Function.update st.rmem (tmpBase + k) (rm0 (arrBase + j)) x := fun x hx => by
                rw [hs2_rm]; simpa [hdst, hb_eq] using hs1_rm x hx
              obtain ⟨mSort, mPerm, mFront⟩ :=
                mergeStep_right hSortR hSortT hPerm hFront hmj hjr_lt hlk
                  (fun _ => le_of_lt hlt) hrm_s2 htmp1
              refine ⟨i, j + 1, k + 1, hli, him, by omega, hjr_lt, by omega, hkr_lt, by omega,
                ?_, ?_, hs2_13, ?_, mSort, mPerm, mFront⟩
              · rw [hs2_keep 11 (by decide) (by decide), hs1_11, si11]
              · rw [hs2_keep 12 (by decide) (by decide), hs1_12, si12, si3]; norm_cast
              · rw [hs2_14]; dsimp; rw [hs1_11, hs1_12, hs1_keep 9 (by decide),
                  hs1_keep 10 (by decide), si9, si10, si11, si12, si3]; norm_cast
        · dsimp [variant]
          by_cases hle : st.rmem (st.imem 1 + st.imem 11).natAbs ≤
              st.rmem (st.imem 1 + st.imem 12).natAbs
          · obtain ⟨_, hs1_11, hs1_12⟩ := hL hle
            have hn11 : (s2.imem 11).natAbs = i + 1 := by
              rw [hs2_keep 11 (by decide) (by decide), hs1_11, si11, si3]
              exact_mod_cast Int.natAbs_natCast (i + 1)
            have hn12 : (s2.imem 12).natAbs = j := by
              rw [hs2_keep 12 (by decide) (by decide), hs1_12, si12]
              exact Int.natAbs_natCast j
            rw [hn11, hn12, si11, si12, Int.natAbs_natCast, Int.natAbs_natCast]; omega
          · obtain ⟨_, hs1_11, hs1_12⟩ := hR (lt_of_not_ge hle)
            have hn11 : (s2.imem 11).natAbs = i := by
              rw [hs2_keep 11 (by decide) (by decide), hs1_11, si11]
              exact Int.natAbs_natCast i
            have hn12 : (s2.imem 12).natAbs = j + 1 := by
              rw [hs2_keep 12 (by decide) (by decide), hs1_12, si12, si3]
              exact_mod_cast Int.natAbs_natCast (j + 1)
            rw [hn11, hn12, si11, si12, Int.natAbs_natCast, Int.natAbs_natCast]; omega
        · intro x hx
          have hx1 := hs1_wR (by simpa [hs2_wR] using hx)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with hxs | rfl | rfl
          · exact Finset.mem_union_left _ hxs
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
          · exact Finset.mem_union_right _ (by rw [hdst]; exact hdst_mem)
        · intro x hx
          rcases Finset.mem_union.mp (hs2_wI hx) with hx1 | hxC
          · rcases Finset.mem_union.mp (hs1_wI hx1) with hxs | hxM
            · exact Finset.mem_union_left _ hxs
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
              rcases hxM with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact Finset.mem_union_right _ (by simp [W_I])
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
            rcases hxC with rfl | rfl <;> exact Finset.mem_union_right _ (by simp [W_I]))
      hs hh hInv0
  rcases hInv' with ⟨s'1, s'2, s'3, s'9, s'10, s'keep, s'keep17, s'frame, i, j, k, hli, him, hmj,
    hjr, hlk, hkr, hk_eq, s'11, s'12, s'13, s'14, hSortT, hPerm, hFront⟩
  have hdone : i = mid ∨ j = right := by
    by_contra hnot
    have hlt : i < mid ∧ j < right := ⟨lt_of_le_of_ne him fun h => hnot (Or.inl h),
      lt_of_le_of_ne hjr fun h => hnot (Or.inr h)⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at s'14
    omega
  have hvar0 : variant s.rmem s.imem = right - left := by
    dsimp [variant]; rw [h11, h12, Int.natAbs_natCast, Int.natAbs_natCast]; omega
  refine ⟨t, s', hExit, by rw [hvar0] at ht; linarith, s'1, s'2, s'3, s'9, s'10, s'keep,
    s'keep17, ⟨i, j, k, hli, him, hmj, hjr, hdone, hlk, hkr, hk_eq, s'11, s'12, s'13, hSortT,
      hPerm, hFront⟩, s'frame, hwR, hwI⟩

end Subroutines

end PaperLib.Computability.RealRAM
