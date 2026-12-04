/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import TauCeti.Combinatorics.Young.HookLength.Basic

/-!
# Principal Hook Bounds and Bounding-Box Uniqueness of Integer Partitions

This module develops the principal hook statistic on integer partitions `Nat.Partition n`,
establishes sharp additive and multiplicative bounding-box inequalities together with their
structural equality characterizations, and proves the exact `n ≤ 6` threshold for a partition to be
uniquely determined by its bounding box `(p.parts.card, p.largestPart)`:

- **Principal hook size and Young-diagram bridge (`PaperLib.Nat.Partition`)**:
  Defines `PaperLib.Nat.Partition.principalHookSize` as `p.parts.card + p.largestPart - 1` (equal
  to `0` at `n = 0`). Connects `principalHookSize p` to the `(0, 0)`-cell hook length of
  `YoungDiagram.ofPartition p` for `0 < n`
  (`PaperLib.Nat.Partition.principalHookSize_eq_hookLength_zero`),
  proves that it dominates the hook length of every cell in the Young diagram
  (`PaperLib.Nat.Partition.hookLength_le_principalHookSize`), and records conjugation invariance and
  evaluations on `Nat.Partition.indiscrete` and `TauCeti.Nat.Partition.ones`.
- **Principal hook and bounding-box inequalities (`PaperLib.Nat.Partition`)**:
  Proves `principalHookSize p ≤ n` (`PaperLib.Nat.Partition.principalHookSize_le`) and
  `n ≤ p.parts.card * p.largestPart` (`PaperLib.Nat.Partition.le_card_parts_mul_largestPart`), and
  characterizes equality for hook partitions (`PaperLib.Nat.Partition.principalHookSize_eq_iff`,
  `PaperLib.Nat.Partition.principalHookSize_eq_iff_parts`), near-hook partitions with `n = k + m`
  (`PaperLib.Nat.Partition.eq_card_parts_add_largestPart_iff`), and rectangular partitions
  (`PaperLib.Nat.Partition.eq_card_parts_mul_largestPart_iff`).
- **Bounding-box uniqueness and the sharp `n ≤ 6` threshold (`PaperLib.Nat.Partition`)**:
  Proves that `(p.parts.card, p.largestPart)` uniquely determines `p : n.Partition` whenever
  `p.parts.card ≤ 2`, `p.largestPart ≤ 2`, or `n ≤ p.parts.card + p.largestPart`
  (`PaperLib.Nat.Partition.eq_of_card_parts_eq_of_largestPart_eq_of_or`), deduces unconditional
  uniqueness for `n ≤ 6` (`PaperLib.Nat.Partition.eq_of_card_parts_eq_of_largestPart_eq`),
  constructs explicit counterexamples `{n - 4, 3, 1} ≠ {n - 4, 2, 2}` for every `n ≥ 7`
  (`PaperLib.Nat.Partition.exists_ne_partition_of_seven_le`), and establishes the universal
  equivalence `PaperLib.Nat.Partition.forall_eq_of_card_parts_eq_of_largestPart_eq_iff`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Nat.Partition.principalHookSize`: principal hook size `p.parts.card + p.largestPart - 1`
  of an integer partition `p : n.Partition`.

## Main results

- `PaperLib.Nat.Partition.principalHookSize_eq_hookLength_zero`,
  `PaperLib.Nat.Partition.hookLength_le_principalHookSize`,
  `PaperLib.Nat.Partition.principalHookSize_conjugate`,
  `PaperLib.Nat.Partition.principalHookSize_indiscrete`,
  `PaperLib.Nat.Partition.principalHookSize_ones`:
  Young-diagram hook-length identification, domination over all cell hook lengths, conjugation
  symmetry, and extremal-partition evaluations.
- `PaperLib.Nat.Partition.principalHookSize_le`,
  `PaperLib.Nat.Partition.le_card_parts_mul_largestPart`,
  `PaperLib.Nat.Partition.principalHookSize_eq_iff`,
  `PaperLib.Nat.Partition.principalHookSize_eq_iff_parts`,
  `PaperLib.Nat.Partition.eq_card_parts_add_largestPart_iff`,
  `PaperLib.Nat.Partition.eq_card_parts_mul_largestPart_iff`:
  sharp additive and multiplicative bounding-box bounds and structural equality characterizations.
- `PaperLib.Nat.Partition.eq_of_card_parts_eq_of_largestPart_eq_of_card_le_two`,
  `PaperLib.Nat.Partition.eq_of_card_parts_eq_of_largestPart_eq_of_largestPart_le_two`,
  `PaperLib.Nat.Partition.eq_of_card_parts_eq_of_largestPart_eq_of_le_add`,
  `PaperLib.Nat.Partition.eq_of_card_parts_eq_of_largestPart_eq_of_or`,
  `PaperLib.Nat.Partition.eq_of_card_parts_eq_of_largestPart_eq`,
  `PaperLib.Nat.Partition.exists_ne_partition_of_seven_le`,
  `PaperLib.Nat.Partition.exists_ne_partition_seven_card_three_largestPart_three`,
  `PaperLib.Nat.Partition.forall_eq_of_card_parts_eq_of_largestPart_eq_iff`:
  bounding-box uniqueness regimes, explicit `n ≥ 7` counterexamples, and the sharp `n ≤ 6`
  equivalence.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge Studies in
  Advanced Mathematics 49, Ch. 1, ISBN 978-1-107-60262-5.

## Tags

integer partition, Young diagram, hook length, bounding box, enumerative combinatorics
-/

public section

namespace PaperLib

open _root_.Nat.Partition

namespace Nat.Partition

/-! ### Section 1: Principal Hook Size and Bounding-Box Inequalities -/

private theorem card_parts_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < p.parts.card :=
  Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, largestPart_mem_parts hn p⟩

private theorem card_erase_largestPart_add_one {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (p.parts.erase p.largestPart).card + 1 = p.parts.card := by
  simpa using congrArg Multiset.card (Multiset.cons_erase (largestPart_mem_parts hn p))

private theorem largestPart_add_sum_erase_largestPart {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    p.largestPart + (p.parts.erase p.largestPart).sum = n := by
  simpa [p.parts_sum] using
    congrArg Multiset.sum (Multiset.cons_erase (largestPart_mem_parts hn p))

private theorem eq_replicate_of_forall_le_of_sum_eq {s : Multiset ℕ} {m : ℕ}
    (hle : ∀ a ∈ s, a ≤ m) (hsum : s.sum = s.card * m) :
    s = Multiset.replicate s.card m := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, Multiset.sum_cons,
      Multiset.card_cons] at hle hsum ⊢
    have ht_le : t.sum ≤ t.card * m := by
      simpa using Multiset.sum_le_card_nsmul t m hle.2
    rw [Nat.succ_mul] at hsum
    have ha_eq : a = m := by omega
    have ht_eq : t.sum = t.card * m := by omega
    conv_lhs => rw [ha_eq, ih hle.2 ht_eq]
    rw [Multiset.replicate_succ]

private theorem eq_replicate_of_forall_ge_of_sum_eq {s : Multiset ℕ} {m : ℕ}
    (hge : ∀ a ∈ s, m ≤ a) (hsum : s.sum = s.card * m) :
    s = Multiset.replicate s.card m := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, Multiset.sum_cons,
      Multiset.card_cons] at hge hsum ⊢
    have ht_ge : t.card * m ≤ t.sum := by
      simpa using Multiset.card_nsmul_le_sum hge.2
    rw [Nat.succ_mul] at hsum
    have ha_eq : a = m := by omega
    have ht_eq : t.sum = t.card * m := by omega
    conv_lhs => rw [ha_eq, ih hge.2 ht_eq]
    rw [Multiset.replicate_succ]

private theorem eq_two_cons_replicate_of_forall_ge_of_sum_eq {s : Multiset ℕ}
    (hge : ∀ a ∈ s, 1 ≤ a) (hsum : s.sum = s.card + 1) :
    s = 2 ::ₘ Multiset.replicate (s.card - 1) 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at hsum
  | cons a t ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, Multiset.sum_cons,
      Multiset.card_cons, Nat.add_sub_cancel] at hge hsum ⊢
    have ht_ge : t.card ≤ t.sum := by
      simpa using Multiset.card_nsmul_le_sum hge.2
    rcases (by omega : a = 2 ∧ t.sum = t.card ∨ a = 1 ∧ t.sum = t.card + 1) with
      ⟨rfl, ht_eq⟩ | ⟨rfl, ht_eq⟩
    · have ht_rep : t = Multiset.replicate t.card 1 :=
        eq_replicate_of_forall_ge_of_sum_eq hge.2 (by omega)
      conv_lhs => rw [ht_rep]
    · have ht_pos : 1 ≤ t.card := by
        rcases eq_or_ne t 0 with rfl | hne
        · simp at ht_eq
        · exact Multiset.card_pos.mpr hne
      conv_lhs => rw [ih hge.2 ht_eq]
      rw [Multiset.cons_swap, ← Multiset.replicate_succ, Nat.sub_add_cancel ht_pos]

/-- The principal hook size of an integer partition `p`, defined as
`p.parts.card + p.largestPart - 1` (equal to `0` when `p` is the empty partition of `0`, and
counting the cells in row `0` and column `0` of the Young diagram of `p` when `0 < n`). -/
@[expose]
def principalHookSize {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.card + p.largestPart - 1

/-- Definitional unfolding of `PaperLib.Nat.Partition.principalHookSize`. -/
theorem principalHookSize_def {n : ℕ} (p : n.Partition) :
    principalHookSize p = p.parts.card + p.largestPart - 1 :=
  rfl

/-- The principal hook size of the unique partition of `0` is `0`. -/
@[simp]
theorem principalHookSize_zero (p : (0 : ℕ).Partition) : principalHookSize p = 0 := by
  simp [principalHookSize_def]

/-- Every partition of a positive integer `n > 0` has positive principal hook size. -/
theorem principalHookSize_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    0 < principalHookSize p := by
  have hc := card_parts_pos hn p
  have hm := largestPart_pos hn p
  rw [principalHookSize_def]
  omega

/-- The principal hook size of a partition of `n` vanishes if and only if `n = 0`. -/
theorem principalHookSize_eq_zero_iff {n : ℕ} {p : n.Partition} :
    principalHookSize p = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact (principalHookSize_pos (Nat.pos_of_ne_zero hn) p).ne' h
  · rintro rfl
    exact principalHookSize_zero p

/-- For `0 < n`, the principal hook size of `p` equals the hook length of the top-left cell
`(0, 0)` in its Young diagram `YoungDiagram.ofPartition p`. -/
theorem principalHookSize_eq_hookLength_zero {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    principalHookSize p = (YoungDiagram.ofPartition p).hookLength (0, 0) := by
  have hc := card_parts_pos hn p
  have hm := largestPart_pos hn p
  rw [principalHookSize_def, YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
    YoungDiagram.legLength_def, ← largestPart_eq_rowLen_zero p,
    YoungDiagram.colLen_zero_ofPartition p]
  omega

/-- Every cell `c` in the Young diagram of `p` has hook length at most `principalHookSize p`. -/
theorem hookLength_le_principalHookSize {n : ℕ} {p : n.Partition} {c : ℕ × ℕ}
    (hc : c ∈ YoungDiagram.ofPartition p) :
    (YoungDiagram.ofPartition p).hookLength c ≤ principalHookSize p := by
  obtain ⟨i, j⟩ := c
  set μ := YoungDiagram.ofPartition p
  have hn : 0 < n := by
    rw [← YoungDiagram.card_ofPartition p]
    exact Finset.card_pos.mpr ⟨(i, j), (μ.mem_cells (i, j)).mpr hc⟩
  rw [principalHookSize_eq_hookLength_zero hn p]
  have hi0 : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le j) hc
  have hcol : μ.hookLength (i, j) ≤ μ.hookLength (i, 0) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact le_rfl
    · exact (μ.hookLength_lt_hookLength_of_col_lt hc hj).le
  have hrow : μ.hookLength (i, 0) ≤ μ.hookLength (0, 0) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact le_rfl
    · exact (μ.hookLength_lt_hookLength_of_row_lt hi0 hi).le
  exact hcol.trans hrow

/-- Conjugation preserves the principal hook size of a partition. -/
@[simp]
theorem principalHookSize_conjugate {n : ℕ} (p : n.Partition) :
    principalHookSize p.conjugate = principalHookSize p := by
  rw [principalHookSize_def, principalHookSize_def, card_conjugate_parts,
    largestPart_conjugate, add_comm]

/-- The single-part partition `indiscrete n` has principal hook size `n`. -/
@[simp]
theorem principalHookSize_indiscrete (n : ℕ) : principalHookSize (indiscrete n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [principalHookSize_def, indiscrete_parts hn.ne', largestPart_indiscrete]
    simp

/-- The all-ones partition `TauCeti.Nat.Partition.ones n` has principal hook size `n`. -/
@[simp]
theorem principalHookSize_ones (n : ℕ) :
    principalHookSize (TauCeti.Nat.Partition.ones n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [principalHookSize_def, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate,
      largestPart_ones hn]
    omega

/-- The principal hook size of any partition of `n` is at most `n`. -/
theorem principalHookSize_le {n : ℕ} (p : n.Partition) : principalHookSize p ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard := card_erase_largestPart_add_one hn p
    have hsum := largestPart_add_sum_erase_largestPart hn p
    have hge : (p.parts.erase p.largestPart).card ≤ (p.parts.erase p.largestPart).sum := by
      simpa using (p.parts.erase p.largestPart).card_nsmul_le_sum (a := 1) fun _ ha ↦
        p.parts_pos (Multiset.mem_of_mem_erase ha)
    rw [principalHookSize_def]
    omega

/-- Every partition `p` of `n` fits inside a `p.parts.card × p.largestPart` bounding box, so
`n ≤ p.parts.card * p.largestPart`. -/
theorem le_card_parts_mul_largestPart {n : ℕ} (p : n.Partition) :
    n ≤ p.parts.card * p.largestPart := by
  simpa [p.parts_sum] using
    Multiset.sum_le_card_nsmul p.parts p.largestPart fun _ ha ↦ le_largestPart_of_mem ha

/-- The principal hook size of `p` equals `n` if and only if erasing one copy of `p.largestPart`
from `p.parts` leaves `p.parts.card - 1` copies of `1`. -/
theorem principalHookSize_eq_iff {n : ℕ} {p : n.Partition} :
    principalHookSize p = n ↔
      p.parts.erase p.largestPart = Multiset.replicate (p.parts.card - 1) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard_add := card_erase_largestPart_add_one hn p
    have hcard : (p.parts.erase p.largestPart).card = p.parts.card - 1 := by omega
    have hsum := largestPart_add_sum_erase_largestPart hn p
    constructor
    · intro h
      rw [principalHookSize_def] at h
      rw [← hcard]
      refine eq_replicate_of_forall_ge_of_sum_eq
        (fun _ ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha)) ?_
      omega
    · intro h
      have herase_sum : (p.parts.erase p.largestPart).sum = p.parts.card - 1 := by
        rw [h, Multiset.sum_replicate, smul_eq_mul, mul_one]
      rw [principalHookSize_def]
      omega

/-- For `0 < n`, `principalHookSize p = n` holds if and only if `p` is the hook partition
consisting of `p.largestPart` together with `p.parts.card - 1` copies of `1`. -/
theorem principalHookSize_eq_iff_parts {n : ℕ} (hn : 0 < n) {p : n.Partition} :
    principalHookSize p = n ↔
      p.parts = p.largestPart ::ₘ Multiset.replicate (p.parts.card - 1) 1 := by
  rw [principalHookSize_eq_iff]
  have hmem : p.largestPart ∈ p.parts := largestPart_mem_parts hn p
  constructor
  · intro h
    conv_lhs => rw [← Multiset.cons_erase hmem, h]
  · intro h
    conv_lhs => rw [h]
    exact Multiset.erase_cons_head _ _

/-- For `0 < n`, `n = p.parts.card + p.largestPart` (equivalently `principalHookSize p = n - 1`)
holds if and only if erasing one copy of `p.largestPart` from `p.parts` leaves one `2` and
`p.parts.card - 2` copies of `1`. -/
theorem eq_card_parts_add_largestPart_iff {n : ℕ} (hn : 0 < n) {p : n.Partition} :
    n = p.parts.card + p.largestPart ↔
      p.parts.erase p.largestPart = 2 ::ₘ Multiset.replicate (p.parts.card - 2) 1 := by
  have hcard := card_erase_largestPart_add_one hn p
  have hsum := largestPart_add_sum_erase_largestPart hn p
  constructor
  · intro h
    have herase : p.parts.erase p.largestPart =
        2 ::ₘ Multiset.replicate ((p.parts.erase p.largestPart).card - 1) 1 :=
      eq_two_cons_replicate_of_forall_ge_of_sum_eq
        (fun _ ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha)) (by omega)
    have hsub : (p.parts.erase p.largestPart).card - 1 = p.parts.card - 2 := by omega
    rwa [hsub] at herase
  · intro h
    have hc2 : (p.parts.erase p.largestPart).card = p.parts.card - 2 + 1 := by
      simpa using congrArg Multiset.card h
    have herase_sum : (p.parts.erase p.largestPart).sum = 2 + (p.parts.card - 2) := by
      rw [h, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

/-- A partition `p` of `n` achieves the bounding-box upper bound `n = p.parts.card * p.largestPart`
if and only if `p` is rectangular, consisting of `p.parts.card` copies of `p.largestPart`. -/
theorem eq_card_parts_mul_largestPart_iff {n : ℕ} {p : n.Partition} :
    n = p.parts.card * p.largestPart ↔
      p.parts = Multiset.replicate p.parts.card p.largestPart := by
  constructor
  · intro h
    exact eq_replicate_of_forall_le_of_sum_eq (fun _ ha ↦ le_largestPart_of_mem ha)
      (p.parts_sum.trans h)
  · intro h
    have hsum := congrArg Multiset.sum h
    rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hsum
    exact hsum

/-! ### Section 2: Bounding-Box Uniqueness and the Sharp `n ≤ 6` Threshold -/

private theorem parts_eq_of_card_le_two {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hcard_le : p.parts.card ≤ 2) :
    p.parts = p.largestPart ::ₘ Multiset.replicate (p.parts.card - 1) (n - p.largestPart) := by
  have hcons := Multiset.cons_erase (largestPart_mem_parts hn p)
  have hcard := card_erase_largestPart_add_one hn p
  have hsum := largestPart_add_sum_erase_largestPart hn p
  rcases (by omega : (p.parts.erase p.largestPart).card = 0 ∨
      (p.parts.erase p.largestPart).card = 1) with hc0 | hc1
  · have herase : p.parts.erase p.largestPart = 0 := Multiset.card_eq_zero.mp hc0
    have hsub : p.parts.card - 1 = 0 := by omega
    conv_lhs => rw [← hcons, herase]
    rw [hsub, Multiset.replicate_zero]
  · obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hc1
    rw [hb, Multiset.sum_singleton] at hsum
    have hb_eq : b = n - p.largestPart := by omega
    have hsub : p.parts.card - 1 = 1 := by omega
    conv_lhs => rw [← hcons, hb, hb_eq]
    rw [hsub, Multiset.replicate_one]

private theorem conjugate_injective {n : ℕ} : Function.Injective (conjugate (n := n)) :=
  Function.Involutive.injective conjugate_conjugate

/-- Two partitions of `n` with at most `2` parts having the same number of parts and the same
largest part are equal. -/
theorem eq_of_card_parts_eq_of_largestPart_eq_of_card_le_two {n : ℕ} {p q : n.Partition}
    (hcard_le : p.parts.card ≤ 2) (hcard : p.parts.card = q.parts.card)
    (hmax : p.largestPart = q.largestPart) : p = q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim p q
  · apply Nat.Partition.ext
    have hp := parts_eq_of_card_le_two hn hcard_le
    have hq := parts_eq_of_card_le_two hn (hcard ▸ hcard_le)
    rw [hp, hq, hcard, hmax]

/-- Two partitions of `n` with largest part at most `2` having the same number of parts and the
same largest part are equal. -/
theorem eq_of_card_parts_eq_of_largestPart_eq_of_largestPart_le_two {n : ℕ} {p q : n.Partition}
    (hmax_le : p.largestPart ≤ 2) (hcard : p.parts.card = q.parts.card)
    (hmax : p.largestPart = q.largestPart) : p = q := by
  apply conjugate_injective
  refine eq_of_card_parts_eq_of_largestPart_eq_of_card_le_two ?_ ?_ ?_
  · rwa [card_conjugate_parts]
  · rwa [card_conjugate_parts, card_conjugate_parts]
  · rwa [largestPart_conjugate, largestPart_conjugate]

/-- Two partitions `p, q` of `n` satisfying `n ≤ p.parts.card + p.largestPart`,
`p.parts.card = q.parts.card`, and `p.largestPart = q.largestPart` are equal. -/
theorem eq_of_card_parts_eq_of_largestPart_eq_of_le_add {n : ℕ} {p q : n.Partition}
    (hn : n ≤ p.parts.card + p.largestPart) (hcard : p.parts.card = q.parts.card)
    (hmax : p.largestPart = q.largestPart) : p = q := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Subsingleton.elim p q
  · have hle_p := principalHookSize_le p
    rw [principalHookSize_def] at hle_p
    rcases (by omega : p.parts.card + p.largestPart - 1 = n ∨
        n = p.parts.card + p.largestPart) with hhook | hnear
    · have hp_hook : principalHookSize p = n := by rwa [principalHookSize_def]
      have hq_hook : principalHookSize q = n := by
        rw [principalHookSize_def, ← hcard, ← hmax]
        exact hhook
      apply Nat.Partition.ext
      rw [(principalHookSize_eq_iff_parts hpos).mp hp_hook,
        (principalHookSize_eq_iff_parts hpos).mp hq_hook, hcard, hmax]
    · have hp_erase := (eq_card_parts_add_largestPart_iff hpos).mp hnear
      have hq_erase : q.parts.erase q.largestPart =
          2 ::ₘ Multiset.replicate (q.parts.card - 2) 1 :=
        (eq_card_parts_add_largestPart_iff hpos).mp (by omega)
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase (largestPart_mem_parts hpos p),
        ← Multiset.cons_erase (largestPart_mem_parts hpos q), hp_erase, hq_erase, hcard, hmax]

/-- Combined bounding-box uniqueness theorem: if `p, q : n.Partition` share both `parts.card` and
`largestPart`, and `p.parts.card ≤ 2`, `p.largestPart ≤ 2`, or `n ≤ p.parts.card + p.largestPart`,
then `p = q`. -/
theorem eq_of_card_parts_eq_of_largestPart_eq_of_or {n : ℕ} {p q : n.Partition}
    (h : p.parts.card ≤ 2 ∨ p.largestPart ≤ 2 ∨ n ≤ p.parts.card + p.largestPart)
    (hcard : p.parts.card = q.parts.card) (hmax : p.largestPart = q.largestPart) : p = q := by
  rcases h with h1 | h2 | h3
  · exact eq_of_card_parts_eq_of_largestPart_eq_of_card_le_two h1 hcard hmax
  · exact eq_of_card_parts_eq_of_largestPart_eq_of_largestPart_le_two h2 hcard hmax
  · exact eq_of_card_parts_eq_of_largestPart_eq_of_le_add h3 hcard hmax

/-- For `n ≤ 6`, every partition of `n` is uniquely determined by its number of parts and its
largest part. -/
theorem eq_of_card_parts_eq_of_largestPart_eq {n : ℕ} (hn : n ≤ 6) {p q : n.Partition}
    (hcard : p.parts.card = q.parts.card) (hmax : p.largestPart = q.largestPart) : p = q :=
  eq_of_card_parts_eq_of_largestPart_eq_of_or (by omega) hcard hmax

/-- For every `n ≥ 7`, there exist two distinct partitions `{n - 4, 3, 1}` and `{n - 4, 2, 2}` of
`n` both having `3` parts and largest part `n - 4`. -/
theorem exists_ne_partition_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    ∃ p q : n.Partition, p ≠ q ∧
      p.parts.card = 3 ∧ q.parts.card = 3 ∧
      p.largestPart = n - 4 ∧ q.largestPart = n - 4 := by
  let p : n.Partition :=
    { parts := (n - 4) ::ₘ 3 ::ₘ {1}
      parts_pos := by
        intro a ha
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> omega
      parts_sum := by
        simp only [Multiset.sum_cons, Multiset.sum_singleton]
        omega }
  let q : n.Partition :=
    { parts := (n - 4) ::ₘ 2 ::ₘ {2}
      parts_pos := by
        intro a ha
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> omega
      parts_sum := by
        simp only [Multiset.sum_cons, Multiset.sum_singleton]
        omega }
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hmem1 : 1 ∈ p.parts := by simp [p]
    rw [heq] at hmem1
    simp only [q, Multiset.mem_cons, Multiset.mem_singleton] at hmem1
    omega
  · simp [p]
  · simp [q]
  · rw [largestPart_eq_iff (by omega)]
    refine ⟨by simp [p], fun a ha ↦ ?_⟩
    simp only [p, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  · rw [largestPart_eq_iff (by omega)]
    refine ⟨by simp [q], fun a ha ↦ ?_⟩
    simp only [q, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega

/-- At the minimal failure size `n = 7`, the partitions `{3, 3, 1}` and `{3, 2, 2}` are distinct
while sharing `parts.card = 3` and `largestPart = 3`. -/
theorem exists_ne_partition_seven_card_three_largestPart_three :
    ∃ p q : (7 : ℕ).Partition, p ≠ q ∧
      p.parts.card = 3 ∧ q.parts.card = 3 ∧
      p.largestPart = 3 ∧ q.largestPart = 3 :=
  exists_ne_partition_of_seven_le (le_refl 7)

/-- Universal characterization of bounding-box uniqueness: `(p.parts.card, p.largestPart)` uniquely
determines every partition `p : n.Partition` if and only if `n ≤ 6`. -/
theorem forall_eq_of_card_parts_eq_of_largestPart_eq_iff {n : ℕ} :
    (∀ p q : n.Partition,
      p.parts.card = q.parts.card → p.largestPart = q.largestPart → p = q) ↔
    n ≤ 6 := by
  constructor
  · intro h
    by_contra hgt
    obtain ⟨p, q, hne, hc1, hc2, hm1, hm2⟩ :=
      exists_ne_partition_of_seven_le (n := n) (by omega)
    exact hne (h p q (hc1.trans hc2.symm) (hm1.trans hm2.symm))
  · intro hn p q hcard hmax
    exact eq_of_card_parts_eq_of_largestPart_eq hn hcard hmax

/- Concrete witnesses separating hook, rectangular, and near-hook regimes on nontrivial partition
carriers (`n = 4` and `n = 8`), including an `n = 8 > 6` witness with `parts.card = 4 > 2` and
`largestPart = 4 > 2` uniquely determined by
`eq_of_card_parts_eq_of_largestPart_eq_of_le_add`. -/
example :
    (∃ p : (4 : ℕ).Partition,
      principalHookSize p = 4 ∧ 4 < p.parts.card * p.largestPart) ∧
    (∃ p : (4 : ℕ).Partition,
      principalHookSize p < 4 ∧ 4 = p.parts.card * p.largestPart) ∧
    (∃ p : (8 : ℕ).Partition,
      2 < p.parts.card ∧ 2 < p.largestPart ∧ 8 = p.parts.card + p.largestPart ∧
      ∀ q : (8 : ℕ).Partition,
        q.parts.card = p.parts.card → q.largestPart = p.largestPart → q = p) := by
  have hs_max : (TauCeti.Nat.Partition.singletonSecondRow 2).largestPart = 3 := by
    rw [largestPart_eq_iff (by omega), TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp
  refine ⟨⟨TauCeti.Nat.Partition.singletonSecondRow 2, ?_, ?_⟩, ?_, ?_⟩
  · rw [principalHookSize_def, TauCeti.Nat.Partition.singletonSecondRow_parts, hs_max]
    decide
  · rw [TauCeti.Nat.Partition.singletonSecondRow_parts, hs_max]
    decide
  · let r : (4 : ℕ).Partition :=
      { parts := 2 ::ₘ {2}
        parts_pos := by
          intro a ha
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> omega
        parts_sum := by decide }
    have hr_max : r.largestPart = 2 := by
      rw [largestPart_eq_iff (by omega)]
      simp [r]
    refine ⟨r, ?_, ?_⟩
    · rw [principalHookSize_def, hr_max]
      simp [r]
    · rw [hr_max]
      simp [r]
  · let w : (8 : ℕ).Partition :=
      { parts := 4 ::ₘ 2 ::ₘ 1 ::ₘ {1}
        parts_pos := by
          intro a ha
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> omega
        parts_sum := by decide }
    have hw_card : w.parts.card = 4 := by simp [w]
    have hw_max : w.largestPart = 4 := by
      rw [largestPart_eq_iff (by omega)]
      refine ⟨by simp [w], fun a ha ↦ ?_⟩
      simp only [w, Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> omega
    refine ⟨w, by omega, by omega, by omega, fun q hqc hqm ↦ ?_⟩
    exact (eq_of_card_parts_eq_of_largestPart_eq_of_le_add (p := w) (q := q)
      (by omega) hqc.symm hqm.symm).symm

end Nat.Partition

end PaperLib
