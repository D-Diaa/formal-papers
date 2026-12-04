/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# Greedy Merging of Finite Closed-Interval Families

Closed-interval descriptors `Order.ClosedInterval α` over a preorder or linear order, greedy
coalescing `Order.mergeIntervals` after sorting by lower endpoint via `List.mergeSort`, strict
chain separation and pairwise disjointness of merged intervals, exact union preservation,
hitting-set cardinality bounds, and convex interval splitting in linearly ordered fields.

## Main definitions

- `Order.ClosedInterval`: closed-interval endpoint descriptor `(lo, hi)` over `α`.
- `Order.ClosedInterval.toSet`, `Order.ClosedInterval.IsNonempty`: underlying `Set.Icc` set and
  nonemptiness predicate `I.lo ≤ I.hi`.
- `Order.mergeSortedAux`, `Order.mergeIntervals`: greedy sweep-line merging of finite lists of
  closed intervals sorted by nondecreasing lower endpoint.

## Main results

- `Order.ClosedInterval.nonempty_toSet_iff`, `Order.ClosedInterval.disjoint_of_hi_lt_lo`:
  nonemptiness equivalence and strict-separation disjointness for closed-interval descriptors.
- `Order.isNonempty_of_mem_mergeIntervals`, `Order.chain_hi_lt_lo_mergeIntervals`,
  `Order.getElem_hi_lt_lo_mergeIntervals`, `Order.pairwise_disjoint_mergeIntervals`,
  `Order.length_mergeIntervals_le`: nonemptiness preservation, strict separation chain, pairwise
  disjointness, and cardinality reduction under greedy merging.
- `Order.mem_mergeIntervals_iff_mem_input`, `Order.biUnion_toSet_mergeIntervals`,
  `Order.exists_subset_of_mem_mergeIntervals`, `Order.length_mergeIntervals_le_of_hittingSet`:
  exact union preservation, input-interval containment, and hitting-set cardinality bound.
- `Order.exists_mem_Icc_sum_eq`, `Order.exists_uniform_subset_sum_eq`: convex interval splitting
  and uniform subset realization in linearly ordered fields.

## References

- Peter C. Fishburn, *Interval graphs and interval orders*, Discrete Mathematics (1985),
  `doi:10.1016/0012-365x(85)90042-1`.
- Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`,
  `MR1902334`.

## Tags

closed interval, interval merging, sweep line, hitting set, convex splitting
-/

public section

namespace Order

/-- A closed interval descriptor over `α`, specified by its lower endpoint `lo` and upper
endpoint `hi`. -/
@[ext]
structure ClosedInterval (α : Type*) where
  /-- The lower endpoint of the closed interval. -/
  lo : α
  /-- The upper endpoint of the closed interval. -/
  hi : α
  deriving DecidableEq

namespace ClosedInterval

/-- Lower endpoint projection of `ClosedInterval.mk lo hi`. -/
@[simp]
theorem lo_mk {α : Type*} (lo hi : α) : (ClosedInterval.mk lo hi).lo = lo := rfl

/-- Upper endpoint projection of `ClosedInterval.mk lo hi`. -/
@[simp]
theorem hi_mk {α : Type*} (lo hi : α) : (ClosedInterval.mk lo hi).hi = hi := rfl

/-- The underlying closed interval `Set.Icc I.lo I.hi` in a preorder `α`. -/
def toSet {α : Type*} [Preorder α] (I : ClosedInterval α) : Set α :=
  Set.Icc I.lo I.hi

/-- Definitional expansion of `ClosedInterval.toSet`. -/
theorem toSet_def {α : Type*} [Preorder α] (I : ClosedInterval α) :
    I.toSet = Set.Icc I.lo I.hi := by
  rfl

/-- Membership in `I.toSet` is equivalent to lying between `I.lo` and `I.hi`. -/
@[simp, grind =]
theorem mem_toSet_iff {α : Type*} [Preorder α] {I : ClosedInterval α} {x : α} :
    x ∈ I.toSet ↔ I.lo ≤ x ∧ x ≤ I.hi := by
  rfl

/-- Nonemptiness predicate `I.lo ≤ I.hi` on a closed interval descriptor. -/
def IsNonempty {α : Type*} [LE α] (I : ClosedInterval α) : Prop :=
  I.lo ≤ I.hi

/-- Definitional expansion of `ClosedInterval.IsNonempty`. -/
theorem isNonempty_def {α : Type*} [LE α] (I : ClosedInterval α) :
    I.IsNonempty = (I.lo ≤ I.hi) := by
  rfl

/-- Characterization of `ClosedInterval.IsNonempty` as `I.lo ≤ I.hi`. -/
@[simp, grind =]
theorem isNonempty_iff {α : Type*} [LE α] {I : ClosedInterval α} :
    I.IsNonempty ↔ I.lo ≤ I.hi := by
  rfl

/-- The underlying set `I.toSet` of a closed interval descriptor is nonempty if and only if
`I.IsNonempty` holds. -/
theorem nonempty_toSet_iff {α : Type*} [Preorder α] {I : ClosedInterval α} :
    I.toSet.Nonempty ↔ I.IsNonempty := by
  rw [toSet_def, Set.nonempty_Icc, isNonempty_iff]

/-- Two closed intervals `A` and `B` with `A.hi < B.lo` have disjoint underlying sets. -/
theorem disjoint_of_hi_lt_lo {α : Type*} [Preorder α] {A B : ClosedInterval α}
    (h : A.hi < B.lo) :
    Disjoint A.toSet B.toSet :=
  Set.disjoint_left.2 fun _ hxA hxB ↦ h.not_ge (hxB.1.trans hxA.2)

end ClosedInterval

section Merge

variable {α : Type*} [LinearOrder α]

/-- Auxiliary greedy sweep that merges a list of closed intervals (assumed sorted by
nondecreasing lower endpoint) into a current active closed interval `cur`. -/
@[expose]
def mergeSortedAux (cur : ClosedInterval α) :
    List (ClosedInterval α) → List (ClosedInterval α)
  | [] => [cur]
  | I :: rest =>
    if I.lo ≤ cur.hi then
      mergeSortedAux ⟨cur.lo, max cur.hi I.hi⟩ rest
    else
      cur :: mergeSortedAux I rest

/-- Base case of `mergeSortedAux` on the empty tail list. -/
@[simp]
theorem mergeSortedAux_nil (cur : ClosedInterval α) :
    mergeSortedAux cur [] = [cur] := rfl

/-- Step case of `mergeSortedAux` when the next interval overlaps or touches `cur`
(`I.lo ≤ cur.hi`). -/
theorem mergeSortedAux_cons_le {cur I : ClosedInterval α} {rest : List (ClosedInterval α)}
    (h : I.lo ≤ cur.hi) :
    mergeSortedAux cur (I :: rest) = mergeSortedAux ⟨cur.lo, max cur.hi I.hi⟩ rest :=
  ite_eq_left h

/-- Step case of `mergeSortedAux` when the next interval is strictly separated above `cur`
(`cur.hi < I.lo`). -/
theorem mergeSortedAux_cons_gt {cur I : ClosedInterval α} {rest : List (ClosedInterval α)}
    (h : cur.hi < I.lo) :
    mergeSortedAux cur (I :: rest) = cur :: mergeSortedAux I rest :=
  ite_eq_right (not_le.mpr h)

/-- Greedily merges a finite list of closed intervals by sorting them by nondecreasing lower
endpoint via `List.mergeSort` and coalescing overlapping or touching intervals. -/
@[expose]
def mergeIntervals (L : List (ClosedInterval α)) : List (ClosedInterval α) :=
  match L.mergeSort (fun a b ↦ decide (a.lo ≤ b.lo)) with
  | [] => []
  | I :: rest => mergeSortedAux I rest

/-- Merging the empty list of closed intervals produces the empty list. -/
@[simp]
theorem mergeIntervals_nil :
    mergeIntervals ([] : List (ClosedInterval α)) = [] := by
  simp [mergeIntervals]

private lemma mergeSort_lo_pairwise (L : List (ClosedInterval α)) :
    (L.mergeSort (fun a b ↦ decide (a.lo ≤ b.lo))).Pairwise (fun a b ↦ a.lo ≤ b.lo) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : ClosedInterval α ↦ decide (a.lo ≤ b.lo))
    (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (fun a b ↦ decide_eq_true (le_total a.lo b.lo))
    L
  exact h.imp fun hab ↦ of_decide_eq_true hab

private lemma isNonempty_of_mem_mergeSortedAux {cur : ClosedInterval α}
    {rest : List (ClosedInterval α)} (hcur : cur.IsNonempty)
    (hrest : ∀ I ∈ rest, I.IsNonempty) {J : ClosedInterval α}
    (hJ : J ∈ mergeSortedAux cur rest) :
    J.IsNonempty := by
  induction rest generalizing cur with
  | nil =>
    rw [mergeSortedAux_nil, List.mem_singleton] at hJ
    exact hJ ▸ hcur
  | cons I tail ih =>
    have hI : I.IsNonempty := hrest I List.mem_cons_self
    have htail : ∀ B ∈ tail, B.IsNonempty := fun B hB ↦ hrest B (List.mem_cons_of_mem I hB)
    rcases le_or_gt I.lo cur.hi with hle | hgt
    · rw [mergeSortedAux_cons_le hle] at hJ
      exact ih (le_max_of_le_left hcur) htail hJ
    · rw [mergeSortedAux_cons_gt hgt, List.mem_cons] at hJ
      rcases hJ with rfl | hJ
      · exact hcur
      · exact ih hI htail hJ

private lemma pairwise_lt_of_mergeSortedAux {cur : ClosedInterval α}
    {rest : List (ClosedInterval α)} (hcur : ∀ I ∈ rest, cur.lo ≤ I.lo)
    (hrest : rest.Pairwise (fun a b ↦ a.lo ≤ b.lo)) :
    (∀ J ∈ mergeSortedAux cur rest, cur.lo ≤ J.lo) ∧
      (mergeSortedAux cur rest).Pairwise (fun A B ↦ A.hi < B.lo) := by
  induction rest generalizing cur with
  | nil =>
    simp only [mergeSortedAux_nil, List.mem_singleton, forall_eq, le_refl,
      List.pairwise_singleton, and_self]
  | cons I tail ih =>
    have hcurI : cur.lo ≤ I.lo := hcur I List.mem_cons_self
    have hcur_tail : ∀ B ∈ tail, cur.lo ≤ B.lo := fun B hB ↦ hcur B (List.mem_cons_of_mem I hB)
    rw [List.pairwise_cons] at hrest
    rcases hrest with ⟨hItail, htail⟩
    rcases le_or_gt I.lo cur.hi with hle | hgt
    · rw [mergeSortedAux_cons_le hle]
      exact ih hcur_tail htail
    · rw [mergeSortedAux_cons_gt hgt]
      obtain ⟨ih_lo, ih_pair⟩ := ih hItail htail
      refine ⟨fun J hJ ↦ ?_, List.pairwise_cons.2 ⟨fun B hB ↦ hgt.trans_le (ih_lo B hB), ih_pair⟩⟩
      rw [List.mem_cons] at hJ
      rcases hJ with rfl | hJ
      · exact le_rfl
      · exact hcurI.trans (ih_lo J hJ)

private lemma mem_mergeSortedAux_iff {cur : ClosedInterval α}
    {rest : List (ClosedInterval α)} (hcur : ∀ I ∈ rest, cur.lo ≤ I.lo)
    (hrest : rest.Pairwise (fun a b ↦ a.lo ≤ b.lo)) (x : α) :
    (∃ J ∈ mergeSortedAux cur rest, x ∈ J.toSet) ↔
      x ∈ cur.toSet ∨ ∃ I ∈ rest, x ∈ I.toSet := by
  induction rest generalizing cur with
  | nil =>
    simp only [mergeSortedAux_nil, List.mem_singleton, exists_eq_left, List.not_mem_nil,
      false_and, exists_false, or_false]
  | cons I tail ih =>
    have hcurI : cur.lo ≤ I.lo := hcur I List.mem_cons_self
    have hcur_tail : ∀ B ∈ tail, cur.lo ≤ B.lo := fun B hB ↦ hcur B (List.mem_cons_of_mem I hB)
    rw [List.pairwise_cons] at hrest
    rcases hrest with ⟨hItail, htail⟩
    rcases le_or_gt I.lo cur.hi with hle | hgt
    · rw [mergeSortedAux_cons_le hle,
        ih (cur := ⟨cur.lo, max cur.hi I.hi⟩) hcur_tail htail]
      have hsub : x ∈ (⟨cur.lo, max cur.hi I.hi⟩ : ClosedInterval α).toSet ↔
          x ∈ cur.toSet ∨ x ∈ I.toSet := by
        simp only [ClosedInterval.mem_toSet_iff]
        constructor
        · rintro ⟨hxlo, hxhi⟩
          rcases le_or_gt x cur.hi with hxcur | hxgt
          · exact Or.inl ⟨hxlo, hxcur⟩
          · exact Or.inr ⟨hle.trans hxgt.le, (le_max_iff.1 hxhi).resolve_left hxgt.not_ge⟩
        · rintro (⟨hxlo, hxhi⟩ | ⟨hxlo, hxhi⟩)
          · exact ⟨hxlo, le_max_of_le_left hxhi⟩
          · exact ⟨hcurI.trans hxlo, le_max_of_le_right hxhi⟩
      rw [hsub]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
    · rw [mergeSortedAux_cons_gt hgt]
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [ih hItail htail]

private lemma length_mergeSortedAux_le (cur : ClosedInterval α)
    (rest : List (ClosedInterval α)) :
    (mergeSortedAux cur rest).length ≤ rest.length + 1 := by
  induction rest generalizing cur with
  | nil => simp
  | cons I tail ih =>
    rcases le_or_gt I.lo cur.hi with hle | hgt
    · rw [mergeSortedAux_cons_le hle]
      exact (ih _).trans (Nat.le_succ _)
    · rw [mergeSortedAux_cons_gt hgt, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (ih I)

private lemma exists_subset_of_mem_mergeSortedAux {cur : ClosedInterval α}
    {rest : List (ClosedInterval α)} (hcur : ∀ I ∈ rest, cur.lo ≤ I.lo)
    (hrest : rest.Pairwise (fun a b ↦ a.lo ≤ b.lo)) {J : ClosedInterval α}
    (hJ : J ∈ mergeSortedAux cur rest) :
    cur.toSet ⊆ J.toSet ∨ ∃ I ∈ rest, I.toSet ⊆ J.toSet := by
  induction rest generalizing cur with
  | nil =>
    rw [mergeSortedAux_nil, List.mem_singleton] at hJ
    exact Or.inl (hJ ▸ Set.Subset.rfl)
  | cons I tail ih =>
    have hcur_tail : ∀ B ∈ tail, cur.lo ≤ B.lo := fun B hB ↦ hcur B (List.mem_cons_of_mem I hB)
    rw [List.pairwise_cons] at hrest
    rcases hrest with ⟨hItail, htail⟩
    rcases le_or_gt I.lo cur.hi with hle | hgt
    · rw [mergeSortedAux_cons_le hle] at hJ
      rcases ih (cur := ⟨cur.lo, max cur.hi I.hi⟩) hcur_tail htail hJ with hsub | ⟨B, hB, hBJ⟩
      · refine Or.inl (fun x hx ↦ hsub ?_)
        rw [ClosedInterval.mem_toSet_iff] at hx ⊢
        exact ⟨hx.1, le_max_of_le_left hx.2⟩
      · exact Or.inr ⟨B, List.mem_cons_of_mem I hB, hBJ⟩
    · rw [mergeSortedAux_cons_gt hgt, List.mem_cons] at hJ
      rcases hJ with rfl | hJ
      · exact Or.inl Set.Subset.rfl
      · rcases ih hItail htail hJ with hsub | ⟨B, hB, hBJ⟩
        · exact Or.inr ⟨I, List.mem_cons_self, hsub⟩
        · exact Or.inr ⟨B, List.mem_cons_of_mem I hB, hBJ⟩

private lemma pairwise_hi_lt_lo_mergeIntervals (L : List (ClosedInterval α)) :
    (mergeIntervals L).Pairwise (fun A B ↦ A.hi < B.lo) := by
  have hpair := mergeSort_lo_pairwise L
  rcases hS : L.mergeSort (fun a b ↦ decide (a.lo ≤ b.lo)) with _ | ⟨I₀, rest⟩
  · simp [mergeIntervals, hS]
  · rw [mergeIntervals, hS]
    rw [hS, List.pairwise_cons] at hpair
    exact (pairwise_lt_of_mergeSortedAux hpair.1 hpair.2).2

/-- If every interval in `L` is nonempty, then every interval in `mergeIntervals L` is
nonempty. -/
theorem isNonempty_of_mem_mergeIntervals {L : List (ClosedInterval α)}
    (hL : ∀ I ∈ L, I.IsNonempty) {J : ClosedInterval α} (hJ : J ∈ mergeIntervals L) :
    J.IsNonempty := by
  have hperm := List.mergeSort_perm L (fun a b ↦ decide (a.lo ≤ b.lo))
  rcases hS : L.mergeSort (fun a b ↦ decide (a.lo ≤ b.lo)) with _ | ⟨I₀, rest⟩
  · simp [mergeIntervals, hS] at hJ
  · rw [mergeIntervals, hS] at hJ
    have hmem : ∀ I ∈ I₀ :: rest, I.IsNonempty := fun I hI ↦ hL I (hperm.mem_iff.1 (hS ▸ hI))
    exact isNonempty_of_mem_mergeSortedAux (hmem I₀ List.mem_cons_self)
      (fun B hB ↦ hmem B (List.mem_cons_of_mem I₀ hB)) hJ

/-- Consecutive intervals in `mergeIntervals L` are strictly separated (`A.hi < B.lo`). -/
theorem chain_hi_lt_lo_mergeIntervals (L : List (ClosedInterval α)) :
    List.IsChain (fun A B ↦ A.hi < B.lo) (mergeIntervals L) :=
  (pairwise_hi_lt_lo_mergeIntervals L).isChain

/-- Any two elements of `mergeIntervals L` at indices `i < j` are strictly separated:
`(mergeIntervals L)[i].hi < (mergeIntervals L)[j].lo`. -/
theorem getElem_hi_lt_lo_mergeIntervals {L : List (ClosedInterval α)}
    {i j : ℕ} (hi : i < (mergeIntervals L).length) (hj : j < (mergeIntervals L).length)
    (hij : i < j) :
    (mergeIntervals L)[i].hi < (mergeIntervals L)[j].lo :=
  (List.pairwise_iff_getElem.1 (pairwise_hi_lt_lo_mergeIntervals L)) i j hi hj hij

/-- The underlying sets of the intervals produced by `mergeIntervals L` are pairwise
disjoint. -/
theorem pairwise_disjoint_mergeIntervals (L : List (ClosedInterval α)) :
    (mergeIntervals L).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) :=
  (pairwise_hi_lt_lo_mergeIntervals L).imp fun h ↦ ClosedInterval.disjoint_of_hi_lt_lo h

/-- An element `x : α` lies in some interval of `mergeIntervals L` if and only if it lies in some
interval of `L`. -/
theorem mem_mergeIntervals_iff_mem_input (L : List (ClosedInterval α)) (x : α) :
    (∃ J ∈ mergeIntervals L, x ∈ J.toSet) ↔ ∃ I ∈ L, x ∈ I.toSet := by
  have hpair := mergeSort_lo_pairwise L
  have hperm := List.mergeSort_perm L (fun a b ↦ decide (a.lo ≤ b.lo))
  rcases hS : L.mergeSort (fun a b ↦ decide (a.lo ≤ b.lo)) with _ | ⟨I₀, rest⟩
  · have hnil : L = [] := List.perm_nil.1 (hS ▸ hperm.symm)
    subst hnil
    simp
  · rw [mergeIntervals, hS]
    rw [hS, List.pairwise_cons] at hpair
    rw [mem_mergeSortedAux_iff hpair.1 hpair.2]
    have hcons : (x ∈ I₀.toSet ∨ ∃ I ∈ rest, x ∈ I.toSet) ↔
        ∃ I ∈ I₀ :: rest, x ∈ I.toSet := by
      simp only [List.mem_cons, exists_eq_or_imp]
    rw [hcons]
    exact exists_congr fun I ↦ and_congr_left fun _ ↦ (hS ▸ hperm).mem_iff

/-- Merging preserves the union of underlying closed intervals:
`(⋃ J ∈ mergeIntervals L, J.toSet) = ⋃ I ∈ L, I.toSet`. -/
theorem biUnion_toSet_mergeIntervals (L : List (ClosedInterval α)) :
    (⋃ J ∈ mergeIntervals L, J.toSet) = ⋃ I ∈ L, I.toSet := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  exact mem_mergeIntervals_iff_mem_input L x

/-- Greedy merging does not increase the number of intervals:
`(mergeIntervals L).length ≤ L.length`. -/
theorem length_mergeIntervals_le (L : List (ClosedInterval α)) :
    (mergeIntervals L).length ≤ L.length := by
  have hlen : (L.mergeSort (fun a b ↦ decide (a.lo ≤ b.lo))).length = L.length :=
    (List.mergeSort_perm L (fun a b ↦ decide (a.lo ≤ b.lo))).length_eq
  rcases hS : L.mergeSort (fun a b ↦ decide (a.lo ≤ b.lo)) with _ | ⟨I₀, rest⟩
  · simp [mergeIntervals, hS]
  · rw [mergeIntervals, hS]
    rw [hS, List.length_cons] at hlen
    exact (length_mergeSortedAux_le I₀ rest).trans hlen.le

/-- Every interval `J` in `mergeIntervals L` contains the underlying set of at least one input
interval `I ∈ L`. -/
theorem exists_subset_of_mem_mergeIntervals {L : List (ClosedInterval α)}
    {J : ClosedInterval α} (hJ : J ∈ mergeIntervals L) :
    ∃ I ∈ L, I.toSet ⊆ J.toSet := by
  have hpair := mergeSort_lo_pairwise L
  have hperm := List.mergeSort_perm L (fun a b ↦ decide (a.lo ≤ b.lo))
  rcases hS : L.mergeSort (fun a b ↦ decide (a.lo ≤ b.lo)) with _ | ⟨I₀, rest⟩
  · simp [mergeIntervals, hS] at hJ
  · rw [mergeIntervals, hS] at hJ
    rw [hS, List.pairwise_cons] at hpair
    rcases exists_subset_of_mem_mergeSortedAux hpair.1 hpair.2 hJ with hsub | ⟨I, hI, hIJ⟩
    · exact ⟨I₀, (hS ▸ hperm).mem_iff.1 List.mem_cons_self, hsub⟩
    · exact ⟨I, (hS ▸ hperm).mem_iff.1 (List.mem_cons_of_mem I₀ hI), hIJ⟩

/-- If every interval in `L` intersects a finite hitting set `H : Finset α`, then
`(mergeIntervals L).length ≤ H.card`. -/
theorem length_mergeIntervals_le_of_hittingSet {L : List (ClosedInterval α)} {H : Finset α}
    (hH : ∀ I ∈ L, ∃ p ∈ H, p ∈ I.toSet) :
    (mergeIntervals L).length ≤ H.card := by
  classical
  have hhit : ∀ i : Fin (mergeIntervals L).length,
      ∃ p ∈ H, p ∈ (mergeIntervals L)[i].toSet := by
    intro i
    obtain ⟨I, hIL, hsub⟩ := exists_subset_of_mem_mergeIntervals (List.getElem_mem i.isLt)
    obtain ⟨p, hpH, hpI⟩ := hH I hIL
    exact ⟨p, hpH, hsub hpI⟩
  let f : Fin (mergeIntervals L).length → H :=
    fun i ↦ ⟨Classical.choose (hhit i), (Classical.choose_spec (hhit i)).1⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hpt : (f i : α) = (f j : α) := congrArg Subtype.val hij
    have hi_mem : (f i : α) ∈ (mergeIntervals L)[i].toSet := (Classical.choose_spec (hhit i)).2
    have hj_mem : (f i : α) ∈ (mergeIntervals L)[j].toSet :=
      hpt ▸ (Classical.choose_spec (hhit j)).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdisj := ClosedInterval.disjoint_of_hi_lt_lo
        (getElem_hi_lt_lo_mergeIntervals i.isLt j.isLt hlt)
      exact Set.disjoint_left.1 hdisj hi_mem hj_mem
    · have hdisj := ClosedInterval.disjoint_of_hi_lt_lo
        (getElem_hi_lt_lo_mergeIntervals j.isLt i.isLt hgt)
      exact Set.disjoint_left.1 hdisj hj_mem hi_mem
  simpa using Fintype.card_le_of_injective f hf

end Merge

section ConvexSplitting

/-- Convex interval splitting: in a linearly ordered field `R`, given finite families `l u : ι → R`
with `l i ≤ u i` for all `i`, any target `P` satisfying `∑ i, l i ≤ P ≤ ∑ i, u i` is realized as
`∑ i, p i = P` for some `p : ι → R` with `p i ∈ Set.Icc (l i) (u i)` for all `i`. -/
theorem exists_mem_Icc_sum_eq {ι : Type*} [Fintype ι] {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {l u : ι → R} (hlu : ∀ i, l i ≤ u i) {P : R}
    (hPl : ∑ i, l i ≤ P) (hPu : P ≤ ∑ i, u i) :
    ∃ p : ι → R, (∀ i, p i ∈ Set.Icc (l i) (u i)) ∧ ∑ i, p i = P := by
  set L₀ : R := ∑ i, l i
  set U₀ : R := ∑ i, u i
  have hLU : L₀ ≤ U₀ := Finset.sum_le_sum fun i _ ↦ hlu i
  rcases eq_or_lt_of_le hLU with hEq | hLt
  · have hP : P = L₀ := le_antisymm (hPu.trans_eq hEq.symm) hPl
    exact ⟨l, fun i ↦ ⟨le_rfl, hlu i⟩, hP.symm⟩
  · have hpos : 0 < U₀ - L₀ := sub_pos.mpr hLt
    set t : R := (P - L₀) / (U₀ - L₀)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hPl) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hPu L₀)
    refine ⟨fun i ↦ l i + t * (u i - l i), fun i ↦ ?_, ?_⟩
    · have hdiff : 0 ≤ u i - l i := sub_nonneg.mpr (hlu i)
      refine ⟨le_add_of_nonneg_right (mul_nonneg ht0 hdiff), ?_⟩
      have hmul : t * (u i - l i) ≤ u i - l i := mul_le_of_le_one_left hdiff ht1
      exact (add_le_add_right hmul (l i)).trans_eq (add_sub_cancel (l i) (u i))
    · calc
        ∑ i, (l i + t * (u i - l i))
          = (∑ i, l i) + ∑ i, t * (u i - l i) := Finset.sum_add_distrib
        _ = L₀ + t * ∑ i, (u i - l i) := by rw [← Finset.mul_sum]
        _ = L₀ + t * (U₀ - L₀) := by rw [Finset.sum_sub_distrib]
        _ = P := by
          dsimp [t]
          rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

/-- Uniform subset realization: in a linearly ordered field `R`, given `k ≤ Fintype.card ι` and
bounds `l, u : R` with `(k : R) * l ≤ P ≤ (k : R) * u`, there exist a subset `S : Finset ι` of
cardinality `k` and a function `p : ι → R` taking values in `Set.Icc l u` on `S`, vanishing
outside `S` (`Finset.univ \ S`), and satisfying `∑ i, p i = P`. -/
theorem exists_uniform_subset_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {l u P : R}
    (hPl : (k : R) * l ≤ P) (hPu : P ≤ (k : R) * u) :
    ∃ (S : Finset ι) (p : ι → R),
      S.card = k ∧ (∀ i ∈ S, p i ∈ Set.Icc l u) ∧
        (∀ i ∈ Finset.univ \ S, p i = 0) ∧ ∑ i, p i = P := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.cast_zero, zero_mul] at hPl hPu
    have hP : P = 0 := le_antisymm hPu hPl
    refine ⟨∅, fun _ ↦ 0, Finset.card_empty, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ ↦ rfl, ?_⟩
    simp [hP]
  · obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (by simpa using hk)
    have hkR : (0 : R) < (k : R) := Nat.cast_pos.mpr hkpos
    set c : R := P / (k : R)
    have hlc : l ≤ c := (le_div_iff₀ hkR).mpr (by rw [mul_comm]; exact hPl)
    have hcu : c ≤ u := (div_le_iff₀ hkR).mpr (by rw [mul_comm]; exact hPu)
    refine ⟨S, fun i ↦ if i ∈ S then c else 0, hScard, fun i hi ↦ ?_,
      fun i hi ↦ ite_eq_right (Finset.mem_sdiff.1 hi).2, ?_⟩
    · change (if i ∈ S then c else 0) ∈ Set.Icc l u
      rw [ite_eq_left hi]
      exact ⟨hlc, hcu⟩
    · calc
        ∑ i, (if i ∈ S then c else 0)
          = ∑ _i ∈ S, c := Fintype.sum_ite_mem S fun _ ↦ c
        _ = (S.card : R) * c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (k : R) * (P / (k : R)) := by rw [hScard]
        _ = P := mul_div_cancel₀ P hkR.ne'

end ConvexSplitting

end Order

end
