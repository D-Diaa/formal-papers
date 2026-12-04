module

public import PaperLib.Combinatorics.Enumerative.HeapTree.GreedyForest
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Heap-Forest Two-Coloring, Greedy Signing, and Free-Slot Words

This module develops parity two-colorings, canonical greedy sign assignments, and key-sorted
free-slot words for $k$-ary heap forests under standard Lean axioms:

1. **Forest two-coloring and greedy signing (`PaperLib.HeapForest.forestTwoColoring`,
   `PaperLib.HeapForest.greedySigning`)**: well-founded parity two-coloring turning any valid
   $k$-ary heap forest into a valid signed $k$-ary heap forest
   (`PaperLib.HeapForest.isSignedHeapForestParentMap_forestTwoColoring`), together with the
   canonical greedy sign assignment preserving `(k, m)`-heapability and exact $k$-ary heap numbers
   (`PaperLib.HeapForest.isSignedLeKHeapable_greedySigning_of_isLeKHeapable`,
   `PaperLib.HeapForest.signedHeapNumber_greedySigning_eq_heapNumber`).
2. **Free-slot words and tree-count identity (`PaperLib.HeapForest.freeSlotCount`,
   `PaperLib.HeapForest.slotWordAsc`, `PaperLib.HeapForest.slotWordDesc`,
   `PaperLib.HeapForest.slotLetterCount`)**: encoding vertex free-slot counts and signs over
   `Fin (k + 1) × Bool` ordered by key value, and proving
   `w.treeCount + ∑ i ∈ Finset.Icc 1 k, (i - 1) * |z|_{k - i} = |z|_k`
   (`PaperLib.HeapForest.treeCount_add_sum_eq_slotLetterCount_top`,
   `PaperLib.HeapForest.treeCount_eq_slotWordAsc`,
   `PaperLib.HeapForest.treeCount_eq_slotWordDesc`), together with explicit evaluations on
   concrete sequences.

## Main declarations

- `PaperLib.HeapForest.forestTwoColoring`,
  `PaperLib.HeapForest.isSignedHeapForestParentMap_forestTwoColoring`,
  `PaperLib.HeapForest.greedySigning`,
  `PaperLib.HeapForest.isSignedLeKHeapable_greedySigning_of_isLeKHeapable`,
  `PaperLib.HeapForest.signedHeapNumber_greedySigning_eq_heapNumber`,
  `PaperLib.HeapForest.isSignedLeKHeapable_greedySigning_of_isKHeapable`.
- `PaperLib.HeapForest.freeSlotCount`, `PaperLib.HeapForest.freeSlotCountFin`,
  `PaperLib.HeapForest.sortedVerticesAsc`, `PaperLib.HeapForest.sortedVerticesDesc`,
  `PaperLib.HeapForest.slotWordAsc`, `PaperLib.HeapForest.slotWordDesc`,
  `PaperLib.HeapForest.slotLetterCount`,
  `PaperLib.HeapForest.treeCount_add_sum_eq_slotLetterCount_top`,
  `PaperLib.HeapForest.treeCount_eq_slotLetterCount_of_perm`,
  `PaperLib.HeapForest.treeCount_eq_slotWordAsc`, `PaperLib.HeapForest.treeCount_eq_slotWordDesc`.
- Concrete greedy evaluations (`PaperLib.HeapForest.greedyHeapParentMap_witnessSeqFour_eq`,
  `PaperLib.HeapForest.heapNumber_witnessSeqFour_greedy`,
  `PaperLib.HeapForest.signedHeapNumber_witnessSeqFour_greedySigning`).
-/

public section

namespace PaperLib.HeapForest

section TwoColoringAndGreedySigning

namespace HeapForestParentMap

/-- Structural-recursion helper computing the parity two-coloring of a $k$-ary parent map. -/
@[expose] def twoColoringFuel {k n : ℕ} (w : HeapForestParentMap k n) : ℕ → Fin n → Bool
  | 0, _ => false
  | fuel + 1, i =>
    match w.parentOf i with
    | none => false
    | some (p, _) => if p.val < i.val then !(twoColoringFuel w fuel p) else false

private lemma twoColoringFuel_eq_of_lt {k n : ℕ} (w : HeapForestParentMap k n)
    (fuel₁ fuel₂ : ℕ) (i : Fin n) (h₁ : i.val < fuel₁) (h₂ : i.val < fuel₂) :
    twoColoringFuel w fuel₁ i = twoColoringFuel w fuel₂ i := by
  induction fuel₁ generalizing fuel₂ i with
  | zero => omega
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ fuel₂ =>
      simp only [twoColoringFuel]; cases hpar : w.parentOf i with
      | none => rfl
      | some pc =>
        rcases pc with ⟨p, _⟩; dsimp only
        split_ifs with hlt <;> [rw [ih fuel₂ p (by omega) (by omega)]; rfl]

end HeapForestParentMap

/-- Canonical two-coloring of a $k$-ary forest parent map `w : HeapForestParentMap k n`. -/
@[expose] def forestTwoColoring {k n : ℕ} (w : HeapForestParentMap k n) (i : Fin n) : Bool :=
  HeapForestParentMap.twoColoringFuel w (i.val + 1) i

/-- Definitional unfolding of `PaperLib.HeapForest.forestTwoColoring`. -/
theorem forestTwoColoring_def {k n : ℕ} (w : HeapForestParentMap k n) (i : Fin n) :
    forestTwoColoring w i = HeapForestParentMap.twoColoringFuel w (i.val + 1) i := rfl

/-- Every root of `w` receives sign `false` under `forestTwoColoring w`. -/
theorem forestTwoColoring_eq_false_of_parentOf_none {k n : ℕ} (w : HeapForestParentMap k n)
    {i : Fin n} (hnone : w.parentOf i = none) : forestTwoColoring w i = false := by
  simp [forestTwoColoring, HeapForestParentMap.twoColoringFuel, hnone]

/-- Every edge `w.parentOf i = some (p, c)` with `p < i` reverses `forestTwoColoring w`. -/
theorem forestTwoColoring_eq_not_of_parentOf_eq {k n : ℕ} (w : HeapForestParentMap k n)
    {i p : Fin n} {c : Fin k} (hsome : w.parentOf i = some (p, c)) (hlt : p.val < i.val) :
    forestTwoColoring w i = !(forestTwoColoring w p) := by
  simp only [forestTwoColoring, HeapForestParentMap.twoColoringFuel, hsome, hlt, ↓reduceIte]
  exact congrArg (!·) (HeapForestParentMap.twoColoringFuel_eq_of_lt w i.val (p.val + 1) p hlt
    (Nat.lt_succ_self p.val))

/-- Any valid $k$-ary heap forest is a valid signed $k$-ary heap forest with respect to
`forestTwoColoring w`. -/
theorem isSignedHeapForestParentMap_forestTwoColoring {α : Type*} {k : ℕ} {r : α → α → Prop}
    {n : ℕ} {X : Fin n → α} {w : HeapForestParentMap k n} (hw : IsHeapForestParentMap k r X w) :
    IsSignedHeapForestParentMap k r X (forestTwoColoring w) w :=
  ⟨hw, fun _ _ _ hpc ↦ forestTwoColoring_eq_not_of_parentOf_eq w hpc (hw.parent_lt hpc)⟩

/-- Any `(k, m)`-heapable forest `w` witnesses signed `(k, m)`-heapability under
`forestTwoColoring w`. -/
theorem isSignedLeKHeapable_forestTwoColoring {α : Type*} {k : ℕ} {r : α → α → Prop} {m n : ℕ}
    {X : Fin n → α} {w : HeapForestParentMap k n} (hw : IsHeapForestParentMap k r X w)
    (htc : w.treeCount ≤ m) : IsSignedLeKHeapable k r m X (forestTwoColoring w) :=
  ⟨w, isSignedHeapForestParentMap_forestTwoColoring hw, htc⟩

/-- Canonical greedy sign assignment for `X : Fin n → α`: two-coloring `greedyHeapParentMap`. -/
@[expose] def greedySigning {α : Type*} [LinearOrder α] (k : ℕ) (strict : Bool := false) {n : ℕ}
    (X : Fin n → α) : Fin n → Bool := forestTwoColoring (greedyHeapParentMap k strict X)

/-- Definitional unfolding of `PaperLib.HeapForest.greedySigning`. -/
theorem greedySigning_def {α : Type*} [LinearOrder α] (k : ℕ) (strict : Bool) {n : ℕ}
    (X : Fin n → α) :
    greedySigning k strict X = forestTwoColoring (greedyHeapParentMap k strict X) := rfl

/-- `greedyHeapParentMap` is a valid signed $k$-ary heap forest under `greedySigning`. -/
theorem isSignedHeapForestParentMap_greedySigning {α : Type*} [LinearOrder α] (k : ℕ)
    (strict : Bool) {n : ℕ} (X : Fin n → α) :
    IsSignedHeapForestParentMap k (orderRel strict) X (greedySigning k strict X)
      (greedyHeapParentMap k strict X) :=
  isSignedHeapForestParentMap_forestTwoColoring
    (isHeapForestParentMap_greedyHeapParentMap k strict X)

/-- Any `(k, m)`-heapable sequence `X` is signed `(k, m)`-heapable under `greedySigning`. -/
theorem isSignedLeKHeapable_greedySigning_of_isLeKHeapable {α : Type*} [LinearOrder α]
    (k : ℕ) (strict : Bool) (m : ℕ) {n : ℕ} {X : Fin n → α}
    (h : IsLeKHeapable k (orderRel strict) m X) :
    IsSignedLeKHeapable k (orderRel strict) m X (greedySigning k strict X) :=
  isSignedLeKHeapable_forestTwoColoring (isHeapForestParentMap_greedyHeapParentMap k strict X)
    ((isLeKHeapable_iff_treeCount_greedy_le k strict m X).mp h)

/-- Strict-order specialization of `isSignedLeKHeapable_greedySigning_of_isLeKHeapable`. -/
theorem isSignedLeKHeapable_lt_greedySigning_of_isLeKHeapable {α : Type*} [LinearOrder α]
    (k m : ℕ) {n : ℕ} {X : Fin n → α} (h : IsLeKHeapable k (· < ·) m X) :
    IsSignedLeKHeapable k (· < ·) m X (greedySigning k true X) :=
  isSignedLeKHeapable_greedySigning_of_isLeKHeapable k true m h

/-- Non-strict-order specialization of `isSignedLeKHeapable_greedySigning_of_isLeKHeapable`. -/
theorem isSignedLeKHeapable_le_greedySigning_of_isLeKHeapable {α : Type*} [LinearOrder α]
    (k m : ℕ) {n : ℕ} {X : Fin n → α} (h : IsLeKHeapable k (· ≤ ·) m X) :
    IsSignedLeKHeapable k (· ≤ ·) m X (greedySigning k false X) :=
  isSignedLeKHeapable_greedySigning_of_isLeKHeapable k false m h

/-- `greedySigning k strict X` preserves the exact $k$-ary heap number of `X`. -/
theorem signedHeapNumber_greedySigning_eq_heapNumber {α : Type*} [LinearOrder α] (k : ℕ)
    (strict : Bool) {n : ℕ} (X : Fin n → α) :
    signedHeapNumber k (orderRel strict) X (greedySigning k strict X) =
      heapNumber k (orderRel strict) X :=
  le_antisymm ((signedHeapNumber_le_iff _ _ _ _).mpr
    (isSignedLeKHeapable_greedySigning_of_isLeKHeapable k strict _
      (heapNumber_spec k (orderRel strict) X)))
    (heapNumber_le_signedHeapNumber k (orderRel strict) X (greedySigning k strict X))

/-- Strict-order specialization of `signedHeapNumber_greedySigning_eq_heapNumber`. -/
theorem signedHeapNumber_lt_greedySigning_eq_heapNumber {α : Type*} [LinearOrder α] (k : ℕ)
    {n : ℕ} (X : Fin n → α) :
    signedHeapNumber k (· < ·) X (greedySigning k true X) = heapNumber k (· < ·) X :=
  signedHeapNumber_greedySigning_eq_heapNumber k true X

/-- Non-strict-order specialization of `signedHeapNumber_greedySigning_eq_heapNumber`. -/
theorem signedHeapNumber_le_greedySigning_eq_heapNumber {α : Type*} [LinearOrder α] (k : ℕ)
    {n : ℕ} (X : Fin n → α) :
    signedHeapNumber k (· ≤ ·) X (greedySigning k false X) = heapNumber k (· ≤ ·) X :=
  signedHeapNumber_greedySigning_eq_heapNumber k false X

/-- Every single-tree $k$-heapable list `PaperLib.List.IsKHeapable k X` is signed `(k, 1)`-heapable
under `greedySigning`. -/
theorem isSignedLeKHeapable_greedySigning_of_isKHeapable {α : Type*} [LinearOrder α]
    (k : ℕ) {X : List α} (h : PaperLib.List.IsKHeapable k X) :
    IsSignedLeKHeapable k (· ≤ ·) 1 (fun i : Fin X.length ↦ X[i])
      (greedySigning k false (fun i : Fin X.length ↦ X[i])) :=
  isSignedLeKHeapable_le_greedySigning_of_isLeKHeapable k 1
    ((isLeKHeapable_one_iff_isKHeapable k X).mpr h)

/-- Every $1$-heapable sequence (`IsLeKHeapable 1 r 1 X`) is signed `(1, 1)`-heapable under
`greedySigning`. -/
theorem isSignedLeKHeapable_one_greedySigning_of_isLeKHeapable {α : Type*} [LinearOrder α]
    (strict : Bool) {n : ℕ} {X : Fin n → α} (h : IsLeKHeapable 1 (orderRel strict) 1 X) :
    IsSignedLeKHeapable 1 (orderRel strict) 1 X (greedySigning 1 strict X) :=
  isSignedLeKHeapable_greedySigning_of_isLeKHeapable 1 strict 1 h

/-- Every single-tree $1$-heapable list is signed `(1, 1)`-heapable under `greedySigning`. -/
theorem isSignedLeKHeapable_one_greedySigning_of_isKHeapable {α : Type*} [LinearOrder α]
    {X : List α} (h : PaperLib.List.IsKHeapable 1 X) :
    IsSignedLeKHeapable 1 (· ≤ ·) 1 (fun i : Fin X.length ↦ X[i])
      (greedySigning 1 false (fun i : Fin X.length ↦ X[i])) :=
  isSignedLeKHeapable_greedySigning_of_isKHeapable 1 h

end TwoColoringAndGreedySigning

section SlotWords

namespace HeapForestParentMap

/-- Structural insertion helper for sorting a list by a boolean comparator `le`. -/
@[expose] def insertBy {β : Type*} (le : β → β → Bool) (x : β) : List β → List β
  | [] => [x] | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

/-- Structural insertion sort by a boolean comparator `le`. -/
@[expose] def sortBy {β : Type*} (le : β → β → Bool) : List β → List β
  | [] => [] | x :: xs => insertBy le x (sortBy le xs)

private lemma insertBy_perm {β : Type*} (le : β → β → Bool) (x : β) (l : List β) :
    List.Perm (insertBy le x l) (x :: l) := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    rw [insertBy]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma sortBy_perm {β : Type*} (le : β → β → Bool) (l : List β) :
    List.Perm (sortBy le l) l := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => rw [sortBy]; exact (insertBy_perm le x (sortBy le xs)).trans (ih.cons x)

private lemma pairwise_insertBy {β : Type*} {le : β → β → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {x : β} {l : List β} (hl : l.Pairwise fun a b ↦ le a b = true) :
    (insertBy le x l).Pairwise fun a b ↦ le a b = true := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl; rw [insertBy]; split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hxy)
        (fun h ↦ htrans x y z hxy (hl.1 z h)), List.pairwise_cons.mpr hl⟩
    · have hyx : le y x = true := (htotal x y).resolve_left hxy
      exact List.pairwise_cons.mpr ⟨fun z hz ↦
        (List.mem_cons.mp ((insertBy_perm le x ys).mem_iff.mp hz)).elim
          (fun h ↦ h ▸ hyx) (hl.1 z), ih hl.2⟩

private lemma pairwise_sortBy {β : Type*} {le : β → β → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (l : List β) : (sortBy le l).Pairwise fun a b ↦ le a b = true := by
  induction l with | nil => simp [sortBy] | cons x xs ih => exact pairwise_insertBy htrans htotal ih

end HeapForestParentMap

open HeapForestParentMap

/-- Number of unused child slots `c : Fin k` of vertex `p : Fin n` in `w`. -/
@[expose] def freeSlotCount (k : ℕ) {n : ℕ} (w : HeapForestParentMap k n) (p : Fin n) : ℕ :=
  (List.finRange k).countP fun c ↦ (List.finRange n).all fun i ↦ w.parentOf i != some (p, c)

/-- Definitional unfolding of `PaperLib.HeapForest.freeSlotCount`. -/
theorem freeSlotCount_def (k : ℕ) {n : ℕ} (w : HeapForestParentMap k n) (p : Fin n) :
    freeSlotCount k w p = (List.finRange k).countP fun c ↦
      (List.finRange n).all fun i ↦ w.parentOf i != some (p, c) := rfl

/-- `Finset.filter` cardinality characterization of `freeSlotCount`. -/
theorem freeSlotCount_eq_card_filter (k : ℕ) {n : ℕ} (w : HeapForestParentMap k n) (p : Fin n) :
    freeSlotCount k w p =
      (Finset.univ.filter fun c : Fin k ↦ ∀ i : Fin n, w.parentOf i ≠ some (p, c)).card := by
  symm
  change (Multiset.filter (fun c : Fin k ↦ ∀ i : Fin n, w.parentOf i ≠ some (p, c))
    ↑(List.finRange k)).card = _
  rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP, freeSlotCount]
  congr 1; funext c; rw [Bool.eq_iff_iff]; simp

/-- Every vertex has at most `k` free child slots. -/
theorem freeSlotCount_le (k : ℕ) {n : ℕ} (w : HeapForestParentMap k n) (p : Fin n) :
    freeSlotCount k w p ≤ k :=
  (freeSlotCount_eq_card_filter k w p).symm ▸ (Finset.card_filter_le _ _).trans (by simp)

/-- `freeSlotCount k w p` is strictly bounded by `k + 1`. -/
theorem freeSlotCount_lt (k : ℕ) {n : ℕ} (w : HeapForestParentMap k n) (p : Fin n) :
    freeSlotCount k w p < k + 1 := Nat.lt_succ_of_le (freeSlotCount_le k w p)

/-- Free-slot count of vertex `p : Fin n` as an element of `Fin (k + 1)`. -/
@[expose] def freeSlotCountFin (k : ℕ) {n : ℕ} (w : HeapForestParentMap k n)
    (p : Fin n) : Fin (k + 1) :=
  ⟨freeSlotCount k w p, freeSlotCount_lt k w p⟩

@[simp, grind =] theorem val_freeSlotCountFin (k : ℕ) {n : ℕ} (w : HeapForestParentMap k n)
    (p : Fin n) : (freeSlotCountFin k w p).val = freeSlotCount k w p := rfl

/-- Vertices `p : Fin n` sorted in non-decreasing order of `X p`. -/
@[expose] def sortedVerticesAsc {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) :
    List (Fin n) :=
  sortBy (fun p₁ p₂ ↦ decide (X p₁ ≤ X p₂)) (List.finRange n)

/-- Vertices `p : Fin n` sorted in non-increasing order of `X p`. -/
@[expose] def sortedVerticesDesc {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) :
    List (Fin n) :=
  sortBy (fun p₁ p₂ ↦ decide (X p₂ ≤ X p₁)) (List.finRange n)

/-- `sortedVerticesAsc X` is a permutation of `List.finRange n`. -/
theorem sortedVerticesAsc_perm {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) :
    List.Perm (sortedVerticesAsc X) (List.finRange n) := sortBy_perm _ _

/-- `sortedVerticesDesc X` is a permutation of `List.finRange n`. -/
theorem sortedVerticesDesc_perm {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) :
    List.Perm (sortedVerticesDesc X) (List.finRange n) := sortBy_perm _ _

/-- `sortedVerticesAsc X` orders keys non-decreasingly. -/
theorem pairwise_sortedVerticesAsc {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) :
    (sortedVerticesAsc X).Pairwise (fun p₁ p₂ ↦ X p₁ ≤ X p₂) := by
  simpa [sortedVerticesAsc] using pairwise_sortBy (le := fun p₁ p₂ : Fin n ↦ decide (X p₁ ≤ X p₂))
    (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b ↦ by simpa using le_total (X a) (X b)) (List.finRange n)

/-- `sortedVerticesDesc X` orders keys non-increasingly. -/
theorem pairwise_sortedVerticesDesc {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) :
    (sortedVerticesDesc X).Pairwise (fun p₁ p₂ ↦ X p₂ ≤ X p₁) := by
  simpa [sortedVerticesDesc] using pairwise_sortBy (le := fun p₁ p₂ : Fin n ↦ decide (X p₂ ≤ X p₁))
    (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b ↦ by simpa using le_total (X b) (X a)) (List.finRange n)

/-- Sorted slot-count word over `Fin (k + 1) × Bool` ordered by non-decreasing key value `X p`. -/
@[expose] def slotWordAsc {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) : List (Fin (k + 1) × Bool) :=
  (sortedVerticesAsc X).map fun p ↦ (freeSlotCountFin k w p, τ p)

/-- Sorted slot-count word over `Fin (k + 1) × Bool` ordered by non-increasing key value `X p`. -/
@[expose] def slotWordDesc {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) : List (Fin (k + 1) × Bool) :=
  (sortedVerticesDesc X).map fun p ↦ (freeSlotCountFin k w p, τ p)

/-- Definitional unfolding of `PaperLib.HeapForest.slotWordAsc`. -/
theorem slotWordAsc_def {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) :
    slotWordAsc k X τ w = (sortedVerticesAsc X).map fun p ↦ (freeSlotCountFin k w p, τ p) := rfl

/-- Definitional unfolding of `PaperLib.HeapForest.slotWordDesc`. -/
theorem slotWordDesc_def {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) :
    slotWordDesc k X τ w = (sortedVerticesDesc X).map fun p ↦ (freeSlotCountFin k w p, τ p) := rfl

/-- `slotWordAsc` permutes the index-ordered slot-count word. -/
theorem slotWordAsc_perm {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) : List.Perm (slotWordAsc k X τ w)
    ((List.finRange n).map fun p ↦ (freeSlotCountFin k w p, τ p)) :=
  (sortedVerticesAsc_perm X).map _

/-- `slotWordDesc` permutes the index-ordered slot-count word. -/
theorem slotWordDesc_perm {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ} (X : Fin n → α)
    (τ : Fin n → Bool) (w : HeapForestParentMap k n) : List.Perm (slotWordDesc k X τ w)
    ((List.finRange n).map fun p ↦ (freeSlotCountFin k w p, τ p)) :=
  (sortedVerticesDesc_perm X).map _

@[simp, grind =] theorem length_slotWordAsc {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) (w : HeapForestParentMap k n) :
    (slotWordAsc k X τ w).length = n := by
  rw [(slotWordAsc_perm k X τ w).length_eq, List.length_map, List.length_finRange]

@[simp, grind =] theorem length_slotWordDesc {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) (w : HeapForestParentMap k n) :
    (slotWordDesc k X τ w).length = n := by
  rw [(slotWordDesc_perm k X τ w).length_eq, List.length_map, List.length_finRange]

/-- Number of letters `(j', b)` in a slot-count word `z` whose first coordinate equals `j`. -/
@[expose] def slotLetterCount {k : ℕ} (z : List (Fin (k + 1) × Bool)) (j : ℕ) : ℕ :=
  z.countP (fun a ↦ a.1.val == j)

/-- Definitional unfolding of `PaperLib.HeapForest.slotLetterCount`. -/
theorem slotLetterCount_def {k : ℕ} (z : List (Fin (k + 1) × Bool)) (j : ℕ) :
    slotLetterCount z j = z.countP (fun a ↦ a.1.val == j) := rfl

/-- `slotLetterCount` sums the `false`- and `true`-signed occurrences of `j : Fin (k + 1)`. -/
theorem slotLetterCount_eq_count_add_count {k : ℕ} (z : List (Fin (k + 1) × Bool))
    (j : Fin (k + 1)) : slotLetterCount z j.val = z.count (j, false) + z.count (j, true) := by
  induction z with
  | nil => simp [slotLetterCount]
  | cons a rest ih =>
    rcases a with ⟨j', b⟩; simp only [slotLetterCount, List.countP_cons, List.count_cons] at ih ⊢
    rcases eq_or_ne j' j with rfl | hne
    · cases b <;> simp [ih] <;> omega
    · have hj : (j'.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hne)
      have hf : ((j', b) == (j, false)) = false :=
        beq_false_of_ne fun h ↦ hne (Prod.ext_iff.mp h).1
      have ht : ((j', b) == (j, true)) = false :=
        beq_false_of_ne fun h ↦ hne (Prod.ext_iff.mp h).1
      simp [hj, hf, ht, ih]

/-- Ascending and descending free-slot words have identical letter counts `slotLetterCount`. -/
theorem slotLetterCount_slotWordAsc_eq_slotWordDesc {α : Type*} [LinearOrder α] (k : ℕ)
    {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) (w : HeapForestParentMap k n) (j : ℕ) :
    slotLetterCount (slotWordAsc k X τ w) j = slotLetterCount (slotWordDesc k X τ w) j :=
  ((slotWordAsc_perm k X τ w).trans (slotWordDesc_perm k X τ w).symm).countP_eq _

private lemma sum_freeSlotCount_eq_card_freeSlots {k n : ℕ} (w : HeapForestParentMap k n) :
    (∑ p : Fin n, freeSlotCount k w p) = (freeSlots w n).card := by
  have hbi : freeSlots w n = Finset.univ.biUnion fun p : Fin n ↦
      (Finset.univ.filter fun c : Fin k ↦ ∀ i : Fin n, w.parentOf i ≠ some (p, c)).image
        (fun c ↦ (p, c)) := by
    ext ⟨p, c⟩
    simp only [mem_freeSlots, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      Finset.mem_filter, Prod.mk.injEq, true_and]
    exact ⟨fun h ↦ ⟨p, ⟨c, fun i ↦ h.2 i i.isLt, rfl, rfl⟩⟩,
      fun ⟨_, _, hfree, hp, hc⟩ ↦ ⟨p.isLt, fun i _ ↦ hp ▸ hc ▸ hfree i⟩⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [freeSlotCount_eq_card_filter, Finset.card_image_of_injective]
    intro c₁ c₂ h
    exact (Prod.ext_iff.mp h).2
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pc h₁ h₂
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl⟩
    rcases h₂ with ⟨_, _, heq⟩
    exact hne (Prod.ext_iff.mp heq).1.symm

private lemma slotLetterCount_eq_card_fiber {k n : ℕ} (w : HeapForestParentMap k n)
    (τ : Fin n → Bool) {z : List (Fin (k + 1) × Bool)}
    (hz : List.Perm z ((List.finRange n).map fun p ↦ (freeSlotCountFin k w p, τ p))) (j : ℕ) :
    slotLetterCount z j = (Finset.univ.filter fun p : Fin n ↦ freeSlotCount k w p = j).card := by
  rw [slotLetterCount, hz.countP_eq _, List.countP_map]
  symm
  change (Multiset.filter (fun p : Fin n ↦ freeSlotCount k w p = j) ↑(List.finRange n)).card = _
  rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP]
  rfl

private lemma Icc_one_succ (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, f i) = ∑ x ∈ Finset.range k, f (x + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, Nat.add_comm]

private lemma sum_range_reflect_nat (f : ℕ → ℕ) (k : ℕ) :
    (∑ x ∈ Finset.range k, f (k - 1 - x)) = ∑ x ∈ Finset.range k, f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_zero,
      Finset.sum_congr (g := fun x ↦ f (k - 1 - x)) rfl (fun x _ ↦ congrArg f (by omega)), ih]

/-- Additive tree-count identity for any permutation `z` of the slot-count word of a valid
$k$-ary heap forest `w`:
`w.treeCount + ∑ i ∈ Finset.Icc 1 k, (i - 1) * |z|_{k - i} = |z|_k`. -/
theorem treeCount_add_sum_eq_slotLetterCount_top {α : Type*} {k : ℕ} {r : α → α → Prop}
    {n : ℕ} {X : Fin n → α} {τ : Fin n → Bool} {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k r X w) {z : List (Fin (k + 1) × Bool)}
    (hz : List.Perm z ((List.finRange n).map fun p ↦ (freeSlotCountFin k w p, τ p))) :
    w.treeCount + ∑ i ∈ Finset.Icc 1 k, (i - 1) * slotLetterCount z (k - i) =
      slotLetterCount z k := by
  let c : ℕ → ℕ := fun j ↦ (Finset.univ.filter fun p : Fin n ↦ freeSlotCount k w p = j).card
  simp_rw [slotLetterCount_eq_card_fiber w τ hz]
  change w.treeCount + ∑ i ∈ Finset.Icc 1 k, (i - 1) * c (k - i) = c k
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin n)), freeSlotCount k w p ∈ Finset.range (k + 1) :=
    fun p _ ↦ Finset.mem_range.mpr (freeSlotCount_lt k w p)
  have hsum_c : c k + ∑ i ∈ Finset.Icc 1 k, c (k - i) = n := by
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : Fin n ↦ (1 : ℕ))
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, Finset.sum_range_succ] at hfib
    rw [sum_Icc_one_eq_sum_range,
      Finset.sum_congr (g := fun x ↦ c (k - 1 - x)) rfl (fun x _ ↦ congrArg c (by omega)),
      sum_range_reflect_nat c k]
    change (∑ j ∈ Finset.range k, c j) + c k = n at hfib; omega
  have hsum_used : (∑ i ∈ Finset.Icc 1 k, (i - 1) * c (k - i)) +
      (∑ i ∈ Finset.Icc 1 k, c (k - i)) = n - w.treeCount := by
    have hadd_i : (∑ i ∈ Finset.Icc 1 k, (i - 1) * c (k - i)) +
        (∑ i ∈ Finset.Icc 1 k, c (k - i)) = ∑ i ∈ Finset.Icc 1 k, i * c (k - i) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      calc (i - 1) * c (k - i) + c (k - i) = (i - 1 + 1) * c (k - i) := by ring
        _ = i * c (k - i) := by rw [Nat.sub_add_cancel hi1]
    have hshift_i :
        (∑ i ∈ Finset.Icc 1 k, i * c (k - i)) = ∑ j ∈ Finset.range (k + 1), (k - j) * c j := by
      rw [sum_Icc_one_eq_sum_range,
        Finset.sum_congr (g := fun x ↦ (k - (k - 1 - x)) * c (k - 1 - x)) rfl (fun x hx ↦ by
          have hxk : x < k := Finset.mem_range.mp hx
          have hsub1 : k - (x + 1) = k - 1 - x := by omega
          have hsub2 : k - (k - 1 - x) = x + 1 := by omega
          rw [hsub1, hsub2]),
        sum_range_reflect_nat (fun x ↦ (k - x) * c x) k,
        Finset.sum_range_succ (fun x ↦ (k - x) * c x) k, Nat.sub_self, zero_mul, add_zero]
    have hfib_used : (∑ j ∈ Finset.range (k + 1), (k - j) * c j) =
        ∑ p : Fin n, (k - freeSlotCount k w p) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p : Fin n ↦ k - freeSlotCount k w p)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr (g := fun _ ↦ k - j) rfl
        (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
        Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    have hsum_total :
        (∑ p : Fin n, freeSlotCount k w p) + (∑ p : Fin n, (k - freeSlotCount k w p)) = n * k := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr (g := fun _ ↦ k) rfl
        (fun p _ ↦ Nat.add_sub_of_le (freeSlotCount_le k w p)),
        Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hslot := card_freeSlots_add_sub_treeCount hw
    rw [← sum_freeSlotCount_eq_card_freeSlots] at hslot; rw [hadd_i, hshift_i, hfib_used]; omega
  have htc := w.treeCount_le; omega

/-- Tree-count formula for any permutation `z` of the slot-count word of a valid $k$-ary heap
forest `w`: `w.treeCount = |z|_k - ∑ i ∈ Finset.Icc 1 k, (i - 1) * |z|_{k - i}`. -/
theorem treeCount_eq_slotLetterCount_of_perm {α : Type*} {k : ℕ} {r : α → α → Prop}
    {n : ℕ} {X : Fin n → α} {τ : Fin n → Bool} {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k r X w) {z : List (Fin (k + 1) × Bool)}
    (hz : List.Perm z ((List.finRange n).map fun p ↦ (freeSlotCountFin k w p, τ p))) :
    w.treeCount =
      slotLetterCount z k - ∑ i ∈ Finset.Icc 1 k, (i - 1) * slotLetterCount z (k - i) := by
  have h := treeCount_add_sum_eq_slotLetterCount_top hw hz; omega

/-- Tree-count formula via the ascending slot-count word `slotWordAsc`. -/
theorem treeCount_eq_slotWordAsc {α : Type*} [LinearOrder α] (k : ℕ) {r : α → α → Prop}
    {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k r X w) :
    w.treeCount = slotLetterCount (slotWordAsc k X τ w) k -
      ∑ i ∈ Finset.Icc 1 k, (i - 1) * slotLetterCount (slotWordAsc k X τ w) (k - i) :=
  treeCount_eq_slotLetterCount_of_perm hw (slotWordAsc_perm k X τ w)

/-- Tree-count formula via the descending slot-count word `slotWordDesc`. -/
theorem treeCount_eq_slotWordDesc {α : Type*} [LinearOrder α] (k : ℕ) {r : α → α → Prop}
    {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) {w : HeapForestParentMap k n}
    (hw : IsHeapForestParentMap k r X w) :
    w.treeCount = slotLetterCount (slotWordDesc k X τ w) k -
      ∑ i ∈ Finset.Icc 1 k, (i - 1) * slotLetterCount (slotWordDesc k X τ w) (k - i) :=
  treeCount_eq_slotLetterCount_of_perm hw (slotWordDesc_perm k X τ w)

end SlotWords

section GreedyHeapForestWitnesses

open HeapForestParentMap

/-- The greedy non-strict $1$-ary parent map on `witnessSeqFour = ![3, 1, 4, 2]` coincides with
`witnessForestTwoTrees`. -/
theorem greedyHeapParentMap_witnessSeqFour_eq :
    greedyHeapParentMap 1 false witnessSeqFour = witnessForestTwoTrees :=
  HeapForestParentMap.ext (by decide)

/-- Greedy evaluation of `heapNumber 1 (· ≤ ·) witnessSeqFour = 2`. -/
theorem heapNumber_witnessSeqFour_greedy : heapNumber 1 (· ≤ ·) witnessSeqFour = 2 := by
  rw [heapNumber_le_eq_treeCount_greedy, greedyHeapParentMap_witnessSeqFour_eq, treeCount_eq_countP]
  decide

/-- Greedy signing achieves `signedHeapNumber = 2` on `witnessSeqFour`. -/
theorem signedHeapNumber_witnessSeqFour_greedySigning :
    signedHeapNumber 1 (· ≤ ·) witnessSeqFour (greedySigning 1 false witnessSeqFour) = 2 := by
  rw [signedHeapNumber_le_greedySigning_eq_heapNumber]; exact heapNumber_witnessSeqFour_greedy

/-- Alternating signs on `witnessSeqFour` strictly increase the signed $1$-ary heap number to
`3`. -/
theorem signedHeapNumber_witnessSeqFour_alt_eq_three :
    signedHeapNumber 1 (· ≤ ·) witnessSeqFour (fun i : Fin 4 ↦ decide (i.val % 2 = 1)) = 3 := by
  rw [signedHeapNumber_le_eq_treeCount_greedy, treeCount_eq_countP]; decide

/-- `witnessSeqThree = ![1, 2, 3]` with alternating signs has signed $1$-ary heap number `1`. -/
theorem signedHeapNumber_witnessSeqThree_alt_eq_one :
    signedHeapNumber 1 (· ≤ ·) witnessSeqThree witnessSignsAlt = 1 := by
  rw [signedHeapNumber_le_eq_treeCount_greedy, treeCount_eq_countP]; decide

/-- `witnessSeqThree = ![1, 2, 3]` with signs `![true, false, false]` has signed $1$-ary heap
number `2`. -/
theorem signedHeapNumber_witnessSeqThree_sameTail_eq_two :
    signedHeapNumber 1 (· ≤ ·) witnessSeqThree witnessSignsSameTail = 2 := by
  rw [signedHeapNumber_le_eq_treeCount_greedy, treeCount_eq_countP]; decide

/-- `witnessSeqThree = ![1, 2, 3]` with signs `![true, false, false]` has signed $2$-ary heap
number `1`. -/
theorem signedHeapNumber_two_witnessSeqThree_sameTail_eq_one :
    signedHeapNumber 2 (· ≤ ·) witnessSeqThree witnessSignsSameTail = 1 := by
  rw [signedHeapNumber_le_eq_treeCount_greedy, treeCount_eq_countP]; decide

/-- Greedy signing on `witnessSeqThree` achieves signed $1$-ary heap number `1`. -/
theorem signedHeapNumber_witnessSeqThree_greedySigning :
    signedHeapNumber 1 (· ≤ ·) witnessSeqThree (greedySigning 1 false witnessSeqThree) = 1 := by
  rw [signedHeapNumber_le_greedySigning_eq_heapNumber, heapNumber_le_eq_treeCount_greedy,
    treeCount_eq_countP]; decide

/-- Explicit evaluation of `slotWordAsc`, `slotWordDesc`, and the slot-word tree-count formula on
`witnessSeqFour = ![3, 1, 4, 2]`. -/
private theorem slotWord_witnessSeqFour_witness :
    let τ := greedySigning 1 false witnessSeqFour
    let w := greedyHeapParentMap 1 false witnessSeqFour
    slotWordAsc 1 witnessSeqFour τ w = [(0, false), (1, true), (0, false), (1, true)] ∧
      slotWordDesc 1 witnessSeqFour τ w = [(1, true), (0, false), (1, true), (0, false)] ∧
      w.treeCount = 2 ∧
      slotLetterCount (slotWordAsc 1 witnessSeqFour τ w) 1 -
        ∑ i ∈ Finset.Icc 1 1, (i - 1) * slotLetterCount (slotWordAsc 1 witnessSeqFour τ w) (1 - i) =
        2 := by
  intro τ w
  have htc := treeCount_eq_slotWordAsc 1 witnessSeqFour τ
    (isHeapForestParentMap_greedyHeapParentMap 1 false witnessSeqFour)
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [treeCount_eq_countP]; decide
  · rw [← htc, treeCount_eq_countP]; decide

/-- Explicit evaluation of `slotWordAsc`, `slotWordDesc`, and `slotLetterCount` on the binary
signed heap forest for `witnessSeqThree = ![1, 2, 3]` with signs `![true, false, false]`. -/
private theorem slotWord_witnessSeqThree_binary_witness :
    let w := greedySignedHeapParentMap 2 false witnessSeqThree witnessSignsSameTail
    slotWordAsc 2 witnessSeqThree witnessSignsSameTail w = [(0, true), (2, false), (2, false)] ∧
      slotWordDesc 2 witnessSeqThree witnessSignsSameTail w =
        [(2, false), (2, false), (0, true)] ∧
      slotLetterCount (slotWordAsc 2 witnessSeqThree witnessSignsSameTail w) 2 = 2 ∧
      slotLetterCount (slotWordAsc 2 witnessSeqThree witnessSignsSameTail w) 0 = 1 ∧
      w.treeCount = 1 := by
  intro w; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; rw [treeCount_eq_countP]; decide

end GreedyHeapForestWitnesses

end PaperLib.HeapForest

end
