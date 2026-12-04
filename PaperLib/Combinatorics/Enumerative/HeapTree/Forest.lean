module

public import PaperLib.Combinatorics.Enumerative.HeapTree.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.FinsetOps
public import Mathlib.Data.Multiset.Sort

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# $k$-Ary Min-Heap Forests, Signed Heapability, and Multiset Domination

This module develops $k$-ary min-heap forests, signed $k$-ary min-heap forests, bridges to
single-tree $k$-heapable sequences (`PaperLib.List.IsKHeapable`), and reverse (left-padded)
multiset domination (`PaperLib.Multiset.DomLe`) under standard Lean axioms:

1. **Heap-forest parent maps and heap numbers**:
   `PaperLib.HeapForest.HeapForestParentMap` assigns each index `i : Fin n` either `none`
   (starting a new tree root in `PaperLib.HeapForest.HeapForestParentMap.roots`, counted by
   `PaperLib.HeapForest.HeapForestParentMap.treeCount`) or `some (p, c)` (attaching to child slot
   `c : Fin k` of an earlier parent `p : Fin n`). `PaperLib.HeapForest.IsHeapForestParentMap` and
   `PaperLib.HeapForest.IsSignedHeapForestParentMap` formalize order-preserving and
   sign-alternating $k$-ary heap forests, inducing bounded-tree heapability predicates
   `PaperLib.HeapForest.IsLeKHeapable`, `PaperLib.HeapForest.IsSignedLeKHeapable`, and minimum
   tree counts `PaperLib.HeapForest.heapNumber` and `PaperLib.HeapForest.signedHeapNumber`.
2. **Bridges to `PaperLib.List.IsKHeapable`**:
   forgetting signs (`PaperLib.HeapForest.isLeKHeapable_of_isSignedLeKHeapable`), exact
   equivalence between $1$-forest $k$-heapability over `≤` and `PaperLib.List.IsKHeapable`
   (`PaperLib.HeapForest.isLeKHeapable_one_iff_isKHeapable`), and implication from strict `<`
   $1$-forest heapability (`PaperLib.HeapForest.isKHeapable_ofFn_of_isLeKHeapable_lt`).
3. **Reverse / left-padded multiset domination (`PaperLib.Multiset.DomLe`)**:
   comparing multisets over a `LinearOrder α` via total cardinality and upper-tail counts
   `PaperLib.Multiset.gtCount A t = (A.filter (fun y ↦ t < y)).card`. We establish the
   partial-order laws (`PaperLib.Multiset.domLe_refl`, `PaperLib.Multiset.domLe_trans`,
   `PaperLib.Multiset.domLe_antisymm`), the descending-sort prefix characterization
   (`PaperLib.Multiset.domLe_iff_sort_ge`), invariance under multiset addition and subtraction
   (`PaperLib.Multiset.DomLe.add_nsmul`, `PaperLib.Multiset.DomLe.sub_nsmul`), and preservation
   under greedy Hammersley deletion-insertion steps (`PaperLib.Multiset.eraseMaxLt`,
   `PaperLib.Multiset.DomLe.erase_max_lt_of_erase_lt`,
   `PaperLib.Multiset.DomLe.greedyHammersleyStep`), together with separating witnesses.

## Main declarations

- `PaperLib.HeapForest.HeapForestParentMap`, `PaperLib.HeapForest.HeapForestParentMap.roots`,
  `PaperLib.HeapForest.HeapForestParentMap.treeCount`,
  `PaperLib.HeapForest.IsHeapForestParentMap`,
  `PaperLib.HeapForest.IsSignedHeapForestParentMap`, `PaperLib.HeapForest.IsLeKHeapable`,
  `PaperLib.HeapForest.IsSignedLeKHeapable`, `PaperLib.HeapForest.heapNumber`,
  `PaperLib.HeapForest.signedHeapNumber`.
- `PaperLib.HeapForest.isLeKHeapable_of_isSignedLeKHeapable`,
  `PaperLib.HeapForest.heapNumber_le_signedHeapNumber`,
  `PaperLib.HeapForest.isLeKHeapable_one_iff_isKHeapable`,
  `PaperLib.HeapForest.heapNumber_eq_one_iff_isKHeapable`,
  `PaperLib.HeapForest.isKHeapable_ofFn_of_isLeKHeapable_lt`.
- `PaperLib.Multiset.gtCount`, `PaperLib.Multiset.DomLe`, `PaperLib.Multiset.domLe_refl`,
  `PaperLib.Multiset.domLe_trans`, `PaperLib.Multiset.domLe_antisymm`,
  `PaperLib.Multiset.domLe_iff_sort_ge`, `PaperLib.Multiset.DomLe.add_nsmul`,
  `PaperLib.Multiset.DomLe.sub_nsmul`, `PaperLib.Multiset.eraseMaxLt`,
  `PaperLib.Multiset.DomLe.erase_max_lt_of_erase_lt`,
  `PaperLib.Multiset.DomLe.greedyHammersleyStep`.
- Concrete witnesses for heap numbers, signed heap numbers, multiset domination, and failure of
  non-decreasing prefix domination
  (`PaperLib.HeapForest.hammersley_domLe_vs_ascPrefix_counterexample`).
-/

public section

namespace PaperLib.HeapForest

section HeapForestParentMaps

/-- A $k$-ary forest parent-pointer assignment on length-$n$ sequences: `none` starts a new
rooted $k$-ary tree, while `some (p, c)` attaches to child slot `c : Fin k` of parent `p`. -/
@[ext]
structure HeapForestParentMap (k n : ℕ) where
  /-- Parent index and child-slot coordinate for each index `i : Fin n`, or `none` for a root. -/
  parentOf : Fin n → Option (Fin n × Fin k)

namespace HeapForestParentMap

/-- The discrete forest parent-pointer map on `Fin n` in which every vertex is a root. -/
@[expose] def discrete (k n : ℕ) : HeapForestParentMap k n where
  parentOf := fun _ ↦ none

@[simp, grind =]
theorem discrete_parentOf (k n : ℕ) (i : Fin n) : (discrete k n).parentOf i = none := rfl

/-- The finset of root indices `i : Fin n` with `w.parentOf i = none`. -/
@[expose] def roots {k n : ℕ} (w : HeapForestParentMap k n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ w.parentOf i = none

/-- Definitional unfolding of `HeapForestParentMap.roots`. -/
theorem roots_def {k n : ℕ} (w : HeapForestParentMap k n) :
    w.roots = Finset.univ.filter fun i ↦ w.parentOf i = none := rfl

@[simp, grind =]
theorem mem_roots {k n : ℕ} {w : HeapForestParentMap k n} {i : Fin n} :
    i ∈ w.roots ↔ w.parentOf i = none := by
  simp [roots]

/-- The number of rooted trees in `w : HeapForestParentMap k n`. -/
@[expose] def treeCount {k n : ℕ} (w : HeapForestParentMap k n) : ℕ :=
  w.roots.card

/-- Definitional unfolding of `HeapForestParentMap.treeCount`. -/
theorem treeCount_def {k n : ℕ} (w : HeapForestParentMap k n) : w.treeCount = w.roots.card := rfl

@[simp, grind =]
theorem treeCount_eq_card_roots {k n : ℕ} (w : HeapForestParentMap k n) :
    w.treeCount = w.roots.card := rfl

/-- Every $k$-ary forest on `n` vertices has at most `n` trees. -/
theorem treeCount_le {k n : ℕ} (w : HeapForestParentMap k n) : w.treeCount ≤ n := by
  simpa [treeCount, roots] using Finset.card_filter_le Finset.univ (fun i ↦ w.parentOf i = none)

@[simp, grind =]
theorem roots_discrete (k n : ℕ) : (discrete k n).roots = Finset.univ := by
  ext i
  simp

/-- The discrete forest on `n` vertices has exactly `n` rooted trees. -/
theorem treeCount_discrete (k n : ℕ) : (discrete k n).treeCount = n := by
  simp

/-- Embed a `k₁`-ary parent-pointer map into a `k₂`-ary parent-pointer map along `hk : k₁ ≤ k₂`. -/
@[expose] def castArity {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (w : HeapForestParentMap k₁ n) :
    HeapForestParentMap k₂ n where
  parentOf := fun i ↦ (w.parentOf i).map fun (p, c) ↦ (p, Fin.castLE hk c)

@[simp, grind =]
theorem castArity_parentOf {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (w : HeapForestParentMap k₁ n)
    (i : Fin n) :
    (w.castArity hk).parentOf i = (w.parentOf i).map fun (p, c) ↦ (p, Fin.castLE hk c) := rfl

@[simp, grind =]
theorem roots_castArity {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (w : HeapForestParentMap k₁ n) :
    (w.castArity hk).roots = w.roots := by
  ext i
  simp

/-- Embedding arity preserves the number of rooted trees. -/
theorem treeCount_castArity {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (w : HeapForestParentMap k₁ n) :
    (w.castArity hk).treeCount = w.treeCount := by
  simp [treeCount]

end HeapForestParentMap

end HeapForestParentMaps

section HeapForestValidityAndNumbers

/-- Predicate asserting that `w : HeapForestParentMap k n` is a valid $k$-ary heap-forest
parent-pointer assignment for `X : Fin n → α` with respect to `r : α → α → Prop`. -/
@[expose] def IsHeapForestParentMap {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (w : HeapForestParentMap k n) : Prop :=
  (∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄, w.parentOf i = some (p, c) → p.val < i.val ∧ r (X p) (X i)) ∧
  (∀ ⦃i j : Fin n⦄ ⦃pc : Fin n × Fin k⦄, w.parentOf i = some pc → w.parentOf j = some pc → i = j)

/-- Definitional unfolding of `IsHeapForestParentMap`. -/
theorem isHeapForestParentMap_def {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (w : HeapForestParentMap k n) :
    IsHeapForestParentMap k r X w =
      ((∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄,
          w.parentOf i = some (p, c) → p.val < i.val ∧ r (X p) (X i)) ∧
        (∀ ⦃i j : Fin n⦄ ⦃pc : Fin n × Fin k⦄,
          w.parentOf i = some pc → w.parentOf j = some pc → i = j)) := rfl

@[grind =]
theorem isHeapForestParentMap_iff {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    {X : Fin n → α} {w : HeapForestParentMap k n} :
    IsHeapForestParentMap k r X w ↔
      (∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄,
        w.parentOf i = some (p, c) → p.val < i.val ∧ r (X p) (X i)) ∧
      (∀ ⦃i j : Fin n⦄ ⦃pc : Fin n × Fin k⦄,
        w.parentOf i = some pc → w.parentOf j = some pc → i = j) := Iff.rfl

section IsHeapForestParentMapAPI
variable {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ} {X : Fin n → α}
  {w : HeapForestParentMap k n}

lemma IsHeapForestParentMap.parent_lt (hw : IsHeapForestParentMap k r X w)
    {i p : Fin n} {c : Fin k} (h : w.parentOf i = some (p, c)) : p.val < i.val :=
  (hw.1 h).1

lemma IsHeapForestParentMap.parent_rel (hw : IsHeapForestParentMap k r X w)
    {i p : Fin n} {c : Fin k} (h : w.parentOf i = some (p, c)) : r (X p) (X i) :=
  (hw.1 h).2

lemma IsHeapForestParentMap.inj_of_some (hw : IsHeapForestParentMap k r X w)
    {i j : Fin n} {pc : Fin n × Fin k}
    (hi : w.parentOf i = some pc) (hj : w.parentOf j = some pc) : i = j :=
  hw.2 hi hj

/-- Index `0` is always a root in any valid $k$-ary heap forest of positive length. -/
theorem IsHeapForestParentMap.zero_parentOf (hw : IsHeapForestParentMap k r X w) (hn : 0 < n) :
    w.parentOf ⟨0, hn⟩ = none := by
  cases h : w.parentOf ⟨0, hn⟩ with
  | none => rfl
  | some pc =>
    have hlt := hw.parent_lt h
    simp at hlt

/-- Every valid $k$-ary heap forest on `n > 0` vertices contains at least one tree. -/
theorem IsHeapForestParentMap.one_le_treeCount (hw : IsHeapForestParentMap k r X w)
    (hn : 0 < n) : 1 ≤ w.treeCount :=
  Finset.card_pos.mpr ⟨⟨0, hn⟩, HeapForestParentMap.mem_roots.mpr (hw.zero_parentOf hn)⟩

/-- Strengthening or weakening the edge relation preserves `IsHeapForestParentMap`. -/
theorem IsHeapForestParentMap.mono_rel {r₂ : α → α → Prop}
    (hr : ∀ ⦃a b : α⦄, r a b → r₂ a b) (hw : IsHeapForestParentMap k r X w) :
    IsHeapForestParentMap k r₂ X w :=
  ⟨fun _ _ _ h ↦ ⟨hw.parent_lt h, hr (hw.parent_rel h)⟩, hw.2⟩

/-- Transporting a heap forest along a relation-preserving map `f : α → β`. -/
theorem IsHeapForestParentMap.comp {β : Type*} {r₂ : β → β → Prop} {f : α → β}
    (hf : ∀ ⦃a b : α⦄, r a b → r₂ (f a) (f b)) (hw : IsHeapForestParentMap k r X w) :
    IsHeapForestParentMap k r₂ (f ∘ X) w :=
  ⟨fun _ _ _ h ↦ ⟨hw.parent_lt h, hf (hw.parent_rel h)⟩, hw.2⟩

/-- Increasing arity preserves `IsHeapForestParentMap`. -/
theorem IsHeapForestParentMap.castArity {k₂ : ℕ} (hk : k ≤ k₂)
    (hw : IsHeapForestParentMap k r X w) :
    IsHeapForestParentMap k₂ r X (w.castArity hk) := by
  refine ⟨fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩
  · simp only [HeapForestParentMap.castArity_parentOf, Option.map_eq_some_iff,
      Prod.exists, Prod.mk.injEq] at hpc
    rcases hpc with ⟨p', c', hpc', rfl, rfl⟩
    exact ⟨hw.parent_lt hpc', hw.parent_rel hpc'⟩
  · simp only [HeapForestParentMap.castArity_parentOf, Option.map_eq_some_iff,
      Prod.exists, Prod.mk.injEq] at hi hj
    rcases hi with ⟨p₁, c₁, hi₁, rfl, hc₁⟩
    rcases hj with ⟨p₂, c₂, hj₂, rfl, hc₂⟩
    obtain rfl : c₁ = c₂ := Fin.castLE_inj.mp (hc₁.trans hc₂.symm)
    exact hw.inj_of_some hi₁ hj₂

end IsHeapForestParentMapAPI

/-- The discrete forest is a valid $k$-ary heap forest for any relation and sequence. -/
theorem isHeapForestParentMap_discrete {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) : IsHeapForestParentMap k r X (HeapForestParentMap.discrete k n) :=
  ⟨fun _ _ _ h ↦ by simp at h, fun _ _ _ h _ ↦ by simp at h⟩

/-- Predicate asserting that `w : HeapForestParentMap k n` is a valid signed $k$-ary heap forest
for `(X, τ)`: it satisfies `IsHeapForestParentMap k r X w` and every parent-child edge flips the
boolean sign `τ`. -/
@[expose] def IsSignedHeapForestParentMap {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) (w : HeapForestParentMap k n) : Prop :=
  IsHeapForestParentMap k r X w ∧
  ∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄, w.parentOf i = some (p, c) → τ i = !(τ p)

/-- Definitional unfolding of `IsSignedHeapForestParentMap`. -/
theorem isSignedHeapForestParentMap_def {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) (w : HeapForestParentMap k n) :
    IsSignedHeapForestParentMap k r X τ w =
      (IsHeapForestParentMap k r X w ∧
        ∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄, w.parentOf i = some (p, c) → τ i = !(τ p)) := rfl

@[grind =]
theorem isSignedHeapForestParentMap_iff {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ}
    {X : Fin n → α} {τ : Fin n → Bool} {w : HeapForestParentMap k n} :
    IsSignedHeapForestParentMap k r X τ w ↔
      IsHeapForestParentMap k r X w ∧
      ∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄, w.parentOf i = some (p, c) → τ i = !(τ p) := Iff.rfl

section IsSignedHeapForestParentMapAPI
variable {α : Type*} {k : ℕ} {r : α → α → Prop} {n : ℕ} {X : Fin n → α} {τ : Fin n → Bool}
  {w : HeapForestParentMap k n}

lemma IsSignedHeapForestParentMap.toHeapForest (hw : IsSignedHeapForestParentMap k r X τ w) :
    IsHeapForestParentMap k r X w := hw.1

lemma IsSignedHeapForestParentMap.sign_eq_not (hw : IsSignedHeapForestParentMap k r X τ w)
    {i p : Fin n} {c : Fin k} (h : w.parentOf i = some (p, c)) : τ i = !(τ p) :=
  hw.2 h

/-- Every valid signed $k$-ary heap forest on `n > 0` vertices contains at least one tree. -/
theorem IsSignedHeapForestParentMap.one_le_treeCount
    (hw : IsSignedHeapForestParentMap k r X τ w) (hn : 0 < n) : 1 ≤ w.treeCount :=
  hw.toHeapForest.one_le_treeCount hn

/-- Strengthening or weakening the edge relation preserves `IsSignedHeapForestParentMap`. -/
theorem IsSignedHeapForestParentMap.mono_rel {r₂ : α → α → Prop}
    (hr : ∀ ⦃a b : α⦄, r a b → r₂ a b) (hw : IsSignedHeapForestParentMap k r X τ w) :
    IsSignedHeapForestParentMap k r₂ X τ w :=
  ⟨hw.toHeapForest.mono_rel hr, hw.2⟩

/-- Transporting a signed heap forest along a relation-preserving map `f : α → β`. -/
theorem IsSignedHeapForestParentMap.comp {β : Type*} {r₂ : β → β → Prop} {f : α → β}
    (hf : ∀ ⦃a b : α⦄, r a b → r₂ (f a) (f b)) (hw : IsSignedHeapForestParentMap k r X τ w) :
    IsSignedHeapForestParentMap k r₂ (f ∘ X) τ w :=
  ⟨hw.toHeapForest.comp hf, hw.2⟩

/-- Increasing arity preserves `IsSignedHeapForestParentMap`. -/
theorem IsSignedHeapForestParentMap.castArity {k₂ : ℕ} (hk : k ≤ k₂)
    (hw : IsSignedHeapForestParentMap k r X τ w) :
    IsSignedHeapForestParentMap k₂ r X τ (w.castArity hk) := by
  refine ⟨hw.toHeapForest.castArity hk, fun i p c hpc ↦ ?_⟩
  simp only [HeapForestParentMap.castArity_parentOf, Option.map_eq_some_iff,
    Prod.exists, Prod.mk.injEq] at hpc
  rcases hpc with ⟨p', c', hpc', rfl, rfl⟩
  exact hw.sign_eq_not hpc'

end IsSignedHeapForestParentMapAPI

/-- The discrete forest is a valid signed $k$-ary heap forest for any sign assignment. -/
theorem isSignedHeapForestParentMap_discrete {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    IsSignedHeapForestParentMap k r X τ (HeapForestParentMap.discrete k n) :=
  ⟨isHeapForestParentMap_discrete k r X, fun _ _ _ h ↦ by simp at h⟩

/-- Flipping all signs preserves signed heap-forest validity. -/
theorem isSignedHeapForestParentMap_not_signs {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) (w : HeapForestParentMap k n) :
    IsSignedHeapForestParentMap k r X (fun i ↦ !(τ i)) w ↔
      IsSignedHeapForestParentMap k r X τ w := by
  simp only [isSignedHeapForestParentMap_iff, Bool.not_inj_iff]

/-- A sequence `X : Fin n → α` is `(k, m)`-heapable with respect to `r` if it admits a valid
$k$-ary heap forest with at most `m` rooted trees. -/
@[expose] def IsLeKHeapable {α : Type*} (k : ℕ) (r : α → α → Prop) (m : ℕ) {n : ℕ}
    (X : Fin n → α) : Prop :=
  ∃ w : HeapForestParentMap k n, IsHeapForestParentMap k r X w ∧ w.treeCount ≤ m

/-- Definitional unfolding of `IsLeKHeapable`. -/
theorem isLeKHeapable_def {α : Type*} (k : ℕ) (r : α → α → Prop) (m : ℕ) {n : ℕ}
    (X : Fin n → α) :
    IsLeKHeapable k r m X =
      (∃ w : HeapForestParentMap k n, IsHeapForestParentMap k r X w ∧ w.treeCount ≤ m) := rfl

/-- Existential characterization of `IsLeKHeapable`. -/
theorem isLeKHeapable_iff {α : Type*} {k : ℕ} {r : α → α → Prop} {m n : ℕ}
    {X : Fin n → α} :
    IsLeKHeapable k r m X ↔
      ∃ w : HeapForestParentMap k n, IsHeapForestParentMap k r X w ∧ w.treeCount ≤ m := Iff.rfl

/-- Every length-`n` sequence is `(k, n)`-heapable via the discrete forest. -/
theorem isLeKHeapable_self {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ} (X : Fin n → α) :
    IsLeKHeapable k r n X :=
  ⟨HeapForestParentMap.discrete k n, isHeapForestParentMap_discrete k r X, by simp⟩

/-- Monotonicity of `IsLeKHeapable` in the tree bound `m`. -/
theorem IsLeKHeapable.mono_trees {α : Type*} {k : ℕ} {r : α → α → Prop} {m₁ m₂ n : ℕ}
    {X : Fin n → α} (hm : m₁ ≤ m₂) (h : IsLeKHeapable k r m₁ X) : IsLeKHeapable k r m₂ X :=
  let ⟨w, hw, htc⟩ := h; ⟨w, hw, htc.trans hm⟩

/-- Monotonicity of `IsLeKHeapable` in the branching arity `k`. -/
theorem IsLeKHeapable.mono_arity {α : Type*} {k₁ k₂ : ℕ} {r : α → α → Prop} {m n : ℕ}
    {X : Fin n → α} (hk : k₁ ≤ k₂) (h : IsLeKHeapable k₁ r m X) : IsLeKHeapable k₂ r m X :=
  let ⟨w, hw, htc⟩ := h; ⟨w.castArity hk, hw.castArity hk, by simpa using htc⟩

/-- Monotonicity of `IsLeKHeapable` under weakening the edge relation. -/
theorem IsLeKHeapable.mono_rel {α : Type*} {k : ℕ} {r₁ r₂ : α → α → Prop} {m n : ℕ}
    {X : Fin n → α} (hr : ∀ ⦃a b : α⦄, r₁ a b → r₂ a b) (h : IsLeKHeapable k r₁ m X) :
    IsLeKHeapable k r₂ m X :=
  let ⟨w, hw, htc⟩ := h; ⟨w, hw.mono_rel hr, htc⟩

/-- Functoriality of `IsLeKHeapable` along relation-preserving maps. -/
theorem IsLeKHeapable.comp {α β : Type*} {k : ℕ} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    {m n : ℕ} {X : Fin n → α} {f : α → β} (hf : ∀ ⦃a b : α⦄, r₁ a b → r₂ (f a) (f b))
    (h : IsLeKHeapable k r₁ m X) : IsLeKHeapable k r₂ m (f ∘ X) :=
  let ⟨w, hw, htc⟩ := h; ⟨w, hw.comp hf, htc⟩

/-- A sequence admits a $0$-tree $k$-ary heap forest if and only if its length is `0`. -/
@[simp, grind =]
theorem isLeKHeapable_zero_trees_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) : IsLeKHeapable k r 0 X ↔ n = 0 := by
  refine ⟨fun ⟨w, hw, htc⟩ ↦ ?_, ?_⟩
  · by_contra hn0
    have h1 := hw.one_le_treeCount (Nat.pos_of_ne_zero hn0)
    omega
  · rintro rfl
    exact isLeKHeapable_self k r X

/-- A sequence admits an `m`-tree $0$-ary heap forest if and only if `n ≤ m`. -/
@[simp, grind =]
theorem isLeKHeapable_zero_arity_iff {α : Type*} (r : α → α → Prop) (m : ℕ) {n : ℕ}
    (X : Fin n → α) : IsLeKHeapable 0 r m X ↔ n ≤ m := by
  refine ⟨fun ⟨w, _, htc⟩ ↦ ?_, fun hnm ↦ (isLeKHeapable_self 0 r X).mono_trees hnm⟩
  have hroots : w.roots = Finset.univ := by
    ext i
    simp only [HeapForestParentMap.mem_roots, Finset.mem_univ, iff_true]
    cases hpi : w.parentOf i with
    | none => rfl
    | some pc => exact pc.2.elim0
  have hcard : w.treeCount = n := by
    rw [HeapForestParentMap.treeCount_eq_card_roots, hroots, Finset.card_fin]
  omega

/-- A signed sequence `(X, τ)` is signed `(k, m)`-heapable with respect to `r` if it admits a
valid signed $k$-ary heap forest with at most `m` rooted trees. -/
@[expose] def IsSignedLeKHeapable {α : Type*} (k : ℕ) (r : α → α → Prop) (m : ℕ) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) : Prop :=
  ∃ w : HeapForestParentMap k n, IsSignedHeapForestParentMap k r X τ w ∧ w.treeCount ≤ m

/-- Definitional unfolding of `IsSignedLeKHeapable`. -/
theorem isSignedLeKHeapable_def {α : Type*} (k : ℕ) (r : α → α → Prop) (m : ℕ) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    IsSignedLeKHeapable k r m X τ =
      (∃ w : HeapForestParentMap k n,
        IsSignedHeapForestParentMap k r X τ w ∧ w.treeCount ≤ m) := rfl

/-- Existential characterization of `IsSignedLeKHeapable`. -/
theorem isSignedLeKHeapable_iff {α : Type*} {k : ℕ} {r : α → α → Prop} {m n : ℕ}
    {X : Fin n → α} {τ : Fin n → Bool} :
    IsSignedLeKHeapable k r m X τ ↔
      ∃ w : HeapForestParentMap k n,
        IsSignedHeapForestParentMap k r X τ w ∧ w.treeCount ≤ m := Iff.rfl

/-- Every signed sequence of length `n` is signed `(k, n)`-heapable via the discrete forest. -/
theorem isSignedLeKHeapable_self {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) : IsSignedLeKHeapable k r n X τ :=
  ⟨HeapForestParentMap.discrete k n, isSignedHeapForestParentMap_discrete k r X τ, by simp⟩

/-- Monotonicity of `IsSignedLeKHeapable` in the tree bound `m`. -/
theorem IsSignedLeKHeapable.mono_trees {α : Type*} {k : ℕ} {r : α → α → Prop} {m₁ m₂ n : ℕ}
    {X : Fin n → α} {τ : Fin n → Bool} (hm : m₁ ≤ m₂)
    (h : IsSignedLeKHeapable k r m₁ X τ) : IsSignedLeKHeapable k r m₂ X τ :=
  let ⟨w, hw, htc⟩ := h; ⟨w, hw, htc.trans hm⟩

/-- Monotonicity of `IsSignedLeKHeapable` in the branching arity `k`. -/
theorem IsSignedLeKHeapable.mono_arity {α : Type*} {k₁ k₂ : ℕ} {r : α → α → Prop} {m n : ℕ}
    {X : Fin n → α} {τ : Fin n → Bool} (hk : k₁ ≤ k₂)
    (h : IsSignedLeKHeapable k₁ r m X τ) : IsSignedLeKHeapable k₂ r m X τ :=
  let ⟨w, hw, htc⟩ := h; ⟨w.castArity hk, hw.castArity hk, by simpa using htc⟩

/-- Monotonicity of `IsSignedLeKHeapable` under weakening the edge relation. -/
theorem IsSignedLeKHeapable.mono_rel {α : Type*} {k : ℕ} {r₁ r₂ : α → α → Prop} {m n : ℕ}
    {X : Fin n → α} {τ : Fin n → Bool} (hr : ∀ ⦃a b : α⦄, r₁ a b → r₂ a b)
    (h : IsSignedLeKHeapable k r₁ m X τ) : IsSignedLeKHeapable k r₂ m X τ :=
  let ⟨w, hw, htc⟩ := h; ⟨w, hw.mono_rel hr, htc⟩

/-- Functoriality of `IsSignedLeKHeapable` along relation-preserving maps. -/
theorem IsSignedLeKHeapable.comp {α β : Type*} {k : ℕ} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    {m n : ℕ} {X : Fin n → α} {τ : Fin n → Bool} {f : α → β}
    (hf : ∀ ⦃a b : α⦄, r₁ a b → r₂ (f a) (f b))
    (h : IsSignedLeKHeapable k r₁ m X τ) : IsSignedLeKHeapable k r₂ m (f ∘ X) τ :=
  let ⟨w, hw, htc⟩ := h; ⟨w, hw.comp hf, htc⟩

/-- Global sign negation preserves `IsSignedLeKHeapable`. -/
theorem isSignedLeKHeapable_not_signs {α : Type*} (k : ℕ) (r : α → α → Prop) (m : ℕ) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    IsSignedLeKHeapable k r m X (fun i ↦ !(τ i)) ↔ IsSignedLeKHeapable k r m X τ := by
  simp only [isSignedLeKHeapable_iff, isSignedHeapForestParentMap_not_signs]

@[simp, grind =]
theorem isSignedLeKHeapable_zero_trees_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) : IsSignedLeKHeapable k r 0 X τ ↔ n = 0 := by
  refine ⟨fun ⟨w, hw, htc⟩ ↦ ?_, ?_⟩
  · by_contra hn0
    have h1 := hw.one_le_treeCount (Nat.pos_of_ne_zero hn0)
    omega
  · rintro rfl
    exact isSignedLeKHeapable_self k r X τ

/-- A monochromatic sign assignment admits no parent-child edges, so it requires `n ≤ m` trees. -/
theorem isSignedLeKHeapable_const_signs_iff {α : Type*} (k : ℕ) (r : α → α → Prop) (m : ℕ)
    {n : ℕ} (X : Fin n → α) (b : Bool) :
    IsSignedLeKHeapable k r m X (fun _ ↦ b) ↔ n ≤ m := by
  refine ⟨fun ⟨w, hw, htc⟩ ↦ ?_, fun hnm ↦ (isSignedLeKHeapable_self k r X _).mono_trees hnm⟩
  have hroots : w.roots = Finset.univ := by
    ext i
    simp only [HeapForestParentMap.mem_roots, Finset.mem_univ, iff_true]
    cases hpi : w.parentOf i with
    | none => rfl
    | some pc =>
      have hs := hw.sign_eq_not hpi
      simp at hs
  have hcard : w.treeCount = n := by
    rw [HeapForestParentMap.treeCount_eq_card_roots, hroots, Finset.card_fin]
  omega

/-- The $k$-ary heap number of `X : Fin n → α` with respect to `r`: the minimum number of rooted
trees in a valid $k$-ary heap forest for `X`. -/
@[expose] noncomputable def heapNumber {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) : ℕ :=
  @Nat.find (fun m ↦ IsLeKHeapable k r m X) (Classical.decPred _) ⟨n, isLeKHeapable_self k r X⟩

/-- Definitional unfolding of `heapNumber`. -/
theorem heapNumber_def {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ} (X : Fin n → α) :
    heapNumber k r X =
      @Nat.find (fun m ↦ IsLeKHeapable k r m X) (Classical.decPred _)
        ⟨n, isLeKHeapable_self k r X⟩ := rfl

/-- The sequence `X` admits a $k$-ary heap forest with `heapNumber k r X` trees. -/
theorem heapNumber_spec {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ} (X : Fin n → α) :
    IsLeKHeapable k r (heapNumber k r X) X := by
  classical
  exact Nat.find_spec (p := fun m ↦ IsLeKHeapable k r m X) ⟨n, isLeKHeapable_self k r X⟩

/-- Upper bound characterization: `heapNumber k r X ≤ m ↔ IsLeKHeapable k r m X`. -/
theorem heapNumber_le_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {m n : ℕ}
    (X : Fin n → α) : heapNumber k r X ≤ m ↔ IsLeKHeapable k r m X := by
  classical
  exact ⟨fun hm ↦ (heapNumber_spec k r X).mono_trees hm,
    fun hm ↦ Nat.find_le (p := fun m' ↦ IsLeKHeapable k r m' X) hm⟩

/-- Lower bound characterization of `heapNumber`. -/
theorem le_heapNumber_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {m n : ℕ}
    (X : Fin n → α) : m ≤ heapNumber k r X ↔ ∀ m' < m, ¬ IsLeKHeapable k r m' X := by
  classical
  exact Nat.le_find_iff (p := fun m' ↦ IsLeKHeapable k r m' X) ⟨n, isLeKHeapable_self k r X⟩ m

/-- Exact characterization of `heapNumber k r X = m`. -/
theorem heapNumber_eq_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {m n : ℕ}
    (X : Fin n → α) :
    heapNumber k r X = m ↔ IsLeKHeapable k r m X ∧ ∀ m' < m, ¬ IsLeKHeapable k r m' X := by
  classical
  exact Nat.find_eq_iff (p := fun m' ↦ IsLeKHeapable k r m' X) ⟨n, isLeKHeapable_self k r X⟩

/-- The $k$-ary heap number of a length-`n` sequence never exceeds `n`. -/
theorem heapNumber_le {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ} (X : Fin n → α) :
    heapNumber k r X ≤ n :=
  (heapNumber_le_iff k r X).mpr (isLeKHeapable_self k r X)

@[simp, grind =]
theorem heapNumber_eq_zero_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) : heapNumber k r X = 0 ↔ n = 0 := by
  rw [← Nat.le_zero, heapNumber_le_iff, isLeKHeapable_zero_trees_iff]

/-- Every positive-length sequence has $k$-ary heap number at least `1`. -/
theorem one_le_heapNumber {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (hn : 0 < n) : 1 ≤ heapNumber k r X := by
  by_contra hlt
  have h0 : heapNumber k r X = 0 := by omega
  rw [heapNumber_eq_zero_iff] at h0
  omega

/-- Increasing branching arity can only decrease `heapNumber`. -/
theorem heapNumber_mono_arity {α : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (r : α → α → Prop) {n : ℕ} (X : Fin n → α) :
    heapNumber k₂ r X ≤ heapNumber k₁ r X :=
  (heapNumber_le_iff k₂ r X).mpr ((heapNumber_spec k₁ r X).mono_arity hk)

/-- Weakening the edge relation can only decrease `heapNumber`. -/
theorem heapNumber_mono_rel {α : Type*} (k : ℕ) {r₁ r₂ : α → α → Prop}
    (hr : ∀ ⦃a b : α⦄, r₁ a b → r₂ a b) {n : ℕ} (X : Fin n → α) :
    heapNumber k r₂ X ≤ heapNumber k r₁ X :=
  (heapNumber_le_iff k r₂ X).mpr ((heapNumber_spec k r₁ X).mono_rel hr)

@[simp, grind =]
theorem heapNumber_zero_arity {α : Type*} (r : α → α → Prop) {n : ℕ} (X : Fin n → α) :
    heapNumber 0 r X = n := by
  apply le_antisymm (heapNumber_le 0 r X)
  by_contra hlt
  have hspec := (isLeKHeapable_zero_arity_iff r _ X).mp (heapNumber_spec 0 r X)
  omega

/-- The signed $k$-ary heap number of `(X, τ)` with respect to `r`: the minimum number of rooted
trees in a valid signed $k$-ary heap forest for `(X, τ)`. -/
@[expose] noncomputable def signedHeapNumber {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) : ℕ :=
  @Nat.find (fun m ↦ IsSignedLeKHeapable k r m X τ) (Classical.decPred _)
    ⟨n, isSignedLeKHeapable_self k r X τ⟩

/-- Definitional unfolding of `signedHeapNumber`. -/
theorem signedHeapNumber_def {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k r X τ =
      @Nat.find (fun m ↦ IsSignedLeKHeapable k r m X τ) (Classical.decPred _)
        ⟨n, isSignedLeKHeapable_self k r X τ⟩ := rfl

/-- The signed sequence `(X, τ)` admits a signed $k$-ary heap forest with
`signedHeapNumber k r X τ` trees. -/
theorem signedHeapNumber_spec {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    IsSignedLeKHeapable k r (signedHeapNumber k r X τ) X τ := by
  classical
  exact Nat.find_spec (p := fun m ↦ IsSignedLeKHeapable k r m X τ)
    ⟨n, isSignedLeKHeapable_self k r X τ⟩

/-- Upper bound characterization:
`signedHeapNumber k r X τ ≤ m ↔ IsSignedLeKHeapable k r m X τ`. -/
theorem signedHeapNumber_le_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {m n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k r X τ ≤ m ↔ IsSignedLeKHeapable k r m X τ := by
  classical
  exact ⟨fun hm ↦ (signedHeapNumber_spec k r X τ).mono_trees hm,
    fun hm ↦ Nat.find_le (p := fun m' ↦ IsSignedLeKHeapable k r m' X τ) hm⟩

/-- Lower bound characterization of `signedHeapNumber`. -/
theorem le_signedHeapNumber_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {m n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    m ≤ signedHeapNumber k r X τ ↔ ∀ m' < m, ¬ IsSignedLeKHeapable k r m' X τ := by
  classical
  exact Nat.le_find_iff (p := fun m' ↦ IsSignedLeKHeapable k r m' X τ)
    ⟨n, isSignedLeKHeapable_self k r X τ⟩ m

/-- Exact characterization of `signedHeapNumber k r X τ = m`. -/
theorem signedHeapNumber_eq_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {m n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k r X τ = m ↔
      IsSignedLeKHeapable k r m X τ ∧ ∀ m' < m, ¬ IsSignedLeKHeapable k r m' X τ := by
  classical
  exact Nat.find_eq_iff (p := fun m' ↦ IsSignedLeKHeapable k r m' X τ)
    ⟨n, isSignedLeKHeapable_self k r X τ⟩

/-- The signed $k$-ary heap number of a length-`n` sequence never exceeds `n`. -/
theorem signedHeapNumber_le {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) : signedHeapNumber k r X τ ≤ n :=
  (signedHeapNumber_le_iff k r X τ).mpr (isSignedLeKHeapable_self k r X τ)

@[simp, grind =]
theorem signedHeapNumber_eq_zero_iff {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) : signedHeapNumber k r X τ = 0 ↔ n = 0 := by
  rw [← Nat.le_zero, signedHeapNumber_le_iff, isSignedLeKHeapable_zero_trees_iff]

/-- Every positive-length signed sequence has signed $k$-ary heap number at least `1`. -/
theorem one_le_signedHeapNumber {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) (hn : 0 < n) : 1 ≤ signedHeapNumber k r X τ := by
  by_contra hlt
  have h0 : signedHeapNumber k r X τ = 0 := by omega
  rw [signedHeapNumber_eq_zero_iff] at h0
  omega

/-- Increasing branching arity can only decrease `signedHeapNumber`. -/
theorem signedHeapNumber_mono_arity {α : Type*} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (r : α → α → Prop) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k₂ r X τ ≤ signedHeapNumber k₁ r X τ :=
  (signedHeapNumber_le_iff k₂ r X τ).mpr ((signedHeapNumber_spec k₁ r X τ).mono_arity hk)

/-- Weakening the edge relation can only decrease `signedHeapNumber`. -/
theorem signedHeapNumber_mono_rel {α : Type*} (k : ℕ) {r₁ r₂ : α → α → Prop}
    (hr : ∀ ⦃a b : α⦄, r₁ a b → r₂ a b) {n : ℕ} (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k r₂ X τ ≤ signedHeapNumber k r₁ X τ :=
  (signedHeapNumber_le_iff k r₂ X τ).mpr ((signedHeapNumber_spec k r₁ X τ).mono_rel hr)

/-- Global sign negation preserves `signedHeapNumber`. -/
theorem signedHeapNumber_not_signs {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    signedHeapNumber k r X (fun i ↦ !(τ i)) = signedHeapNumber k r X τ := by
  apply le_antisymm
  · rw [signedHeapNumber_le_iff, isSignedLeKHeapable_not_signs]
    exact signedHeapNumber_spec k r X τ
  · rw [signedHeapNumber_le_iff]
    exact (isSignedLeKHeapable_not_signs k r _ X τ).mp (signedHeapNumber_spec k r X _)

/-- Any constant sign assignment forces `signedHeapNumber = n`. -/
theorem signedHeapNumber_const_signs {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (b : Bool) : signedHeapNumber k r X (fun _ ↦ b) = n := by
  apply le_antisymm (signedHeapNumber_le k r X _)
  by_contra hlt
  have hspec := (isSignedLeKHeapable_const_signs_iff k r _ X b).mp
    (signedHeapNumber_spec k r X (fun _ ↦ b))
  omega

end HeapForestValidityAndNumbers

section HeapTreeBridges

/-- Forgetting sign alternation yields an unsigned `(k, m)`-heapable forest. -/
theorem isLeKHeapable_of_isSignedLeKHeapable {α : Type*} {k : ℕ} {r : α → α → Prop}
    {m n : ℕ} {X : Fin n → α} {τ : Fin n → Bool}
    (h : IsSignedLeKHeapable k r m X τ) : IsLeKHeapable k r m X :=
  let ⟨w, hw, htc⟩ := h; ⟨w, hw.toHeapForest, htc⟩

/-- The unsigned heap number is bounded above by any signed heap number of the same sequence. -/
theorem heapNumber_le_signedHeapNumber {α : Type*} (k : ℕ) (r : α → α → Prop) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) :
    heapNumber k r X ≤ signedHeapNumber k r X τ :=
  (heapNumber_le_iff k r X).mpr
    (isLeKHeapable_of_isSignedLeKHeapable (signedHeapNumber_spec k r X τ))

/-- A list `X : List α` is $k$-heapable in the single-tree sense (`PaperLib.List.IsKHeapable`) if
and only if its indexed sequence admits a $k$-ary heap forest with at most `1` tree. -/
theorem isLeKHeapable_one_iff_isKHeapable {α : Type*} [Preorder α] (k : ℕ) (X : List α) :
    IsLeKHeapable k (· ≤ ·) 1 (fun i : Fin X.length ↦ X[i]) ↔ PaperLib.List.IsKHeapable k X := by
  rw [isLeKHeapable_iff, PaperLib.List.isKHeapable_iff]
  constructor
  · rintro ⟨w, hw, htc⟩
    refine ⟨{ parentOf := w.parentOf }, fun i ↦ ?_, hw.1, hw.2⟩
    refine ⟨fun hnone ↦ ?_, fun hi0 ↦ ?_⟩
    · have hn : 0 < X.length := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      have h0 : (⟨0, hn⟩ : Fin X.length) ∈ w.roots :=
        HeapForestParentMap.mem_roots.mpr (hw.zero_parentOf hn)
      have hi : i ∈ w.roots := HeapForestParentMap.mem_roots.mpr hnone
      have heq : i = ⟨0, hn⟩ := Finset.card_le_one.mp htc i hi ⟨0, hn⟩ h0
      exact congrArg Fin.val heq
    · have hn : 0 < X.length := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      exact (Fin.ext hi0 : i = ⟨0, hn⟩) ▸ hw.zero_parentOf hn
  · rintro ⟨w', hw'⟩
    let w : HeapForestParentMap k X.length := { parentOf := w'.parentOf }
    refine ⟨w, ⟨hw'.2.1, hw'.2.2⟩, ?_⟩
    by_cases hn : X.length = 0
    · have hsub : w.roots = ∅ := Finset.eq_empty_of_forall_notMem fun i ↦ (hn ▸ i).elim0
      simp [HeapForestParentMap.treeCount, hsub]
    · have hn_pos : 0 < X.length := Nat.pos_of_ne_zero hn
      have hsub : w.roots ⊆ ({⟨0, hn_pos⟩} : Finset (Fin X.length)) := by
        intro i hi
        rw [HeapForestParentMap.mem_roots] at hi
        rw [Finset.mem_singleton]
        exact Fin.ext ((hw'.1 i).mp hi)
      exact (Finset.card_le_card hsub).trans (by simp)

/-- For any nonempty sequence `X : List α` over a preorder, `heapNumber = 1` characterizes
single-tree $k$-heapability `PaperLib.List.IsKHeapable k X`. -/
theorem heapNumber_eq_one_iff_isKHeapable {α : Type*} [Preorder α] (k : ℕ)
    {X : List α} (hX : 0 < X.length) :
    heapNumber k (· ≤ ·) (fun i : Fin X.length ↦ X[i]) = 1 ↔ PaperLib.List.IsKHeapable k X := by
  rw [← isLeKHeapable_one_iff_isKHeapable k X, ← heapNumber_le_iff]
  have h1 := one_le_heapNumber k (· ≤ ·) (fun i : Fin X.length ↦ X[i]) hX
  omega

/-- Strict `<` $1$-forest $k$-heapability implies single-tree $k$-heapability
`PaperLib.List.IsKHeapable` for `List.ofFn X` over any preorder. -/
theorem isKHeapable_ofFn_of_isLeKHeapable_lt {α : Type*} [Preorder α] {k n : ℕ}
    {X : Fin n → α} (h : IsLeKHeapable k (· < ·) 1 X) :
    PaperLib.List.IsKHeapable k (List.ofFn X) := by
  rw [← isLeKHeapable_one_iff_isKHeapable k (List.ofFn X)]
  rcases (h.mono_rel fun _ _ hab ↦ le_of_lt hab) with ⟨w, hw, htc⟩
  let hlen : (List.ofFn X).length = n := List.length_ofFn
  let w' : HeapForestParentMap k (List.ofFn X).length :=
    { parentOf := fun i ↦ (w.parentOf (i.cast hlen)).map fun (p, c) ↦ (p.cast hlen.symm, c) }
  refine ⟨w', ⟨fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩, ?_⟩
  · simp only [w', Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hpc
    rcases hpc with ⟨p₀, c₀, hpc₀, rfl, rfl⟩
    refine ⟨hw.parent_lt hpc₀, ?_⟩
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    have hp_eq : (⟨(p₀.cast hlen.symm).val,
        Nat.lt_of_lt_of_le (p₀.cast hlen.symm).isLt hlen.le⟩ : Fin n) = p₀ := Fin.ext rfl
    have hi_eq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen.le⟩ : Fin n) = i.cast hlen := Fin.ext rfl
    rw [hp_eq, hi_eq]
    exact hw.parent_rel hpc₀
  · simp only [w', Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hi hj
    rcases hi with ⟨p₁, c₁, hi₁, hp₁, rfl⟩
    rcases hj with ⟨p₂, c₂, hj₂, hp₂, hc₂⟩
    subst hc₂
    obtain rfl : p₁ = p₂ := Fin.ext (by
      have h1 := congrArg Fin.val hp₁
      have h2 := congrArg Fin.val hp₂
      dsimp at h1 h2
      omega)
    exact Fin.ext (by simpa using congrArg Fin.val (hw.inj_of_some hi₁ hj₂))
  · have hcard : w'.roots.card ≤ w.roots.card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ i.cast hlen) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, HeapForestParentMap.mem_roots, w',
          Option.map_eq_none_iff] at hi ⊢
        exact hi
      · intro i _ j _ hij
        exact Fin.ext (by simpa using congrArg Fin.val hij)
    exact hcard.trans htc

end HeapTreeBridges

end PaperLib.HeapForest

namespace PaperLib.Multiset

open _root_.Multiset

section GtCountAndDomLe
variable {α : Type*} [LinearOrder α]

/-- Number of elements in the multiset `A` strictly greater than `t`. -/
@[expose] def gtCount (A : Multiset α) (t : α) : ℕ :=
  (A.filter (fun y ↦ t < y)).card

/-- Definitional unfolding of `PaperLib.Multiset.gtCount`. -/
theorem gtCount_def (A : Multiset α) (t : α) :
    gtCount A t = (A.filter (fun y ↦ t < y)).card := rfl

@[simp, grind =]
theorem gtCount_zero (t : α) : gtCount (0 : Multiset α) t = 0 := by
  simp [gtCount]

@[simp, grind =]
theorem gtCount_singleton (a t : α) :
    gtCount ({a} : Multiset α) t = if t < a then 1 else 0 := by
  rw [gtCount_def, _root_.Multiset.filter_singleton]
  split_ifs <;> simp

@[simp, grind =]
theorem gtCount_add (A B : Multiset α) (t : α) :
    gtCount (A + B) t = gtCount A t + gtCount B t := by
  simp [gtCount, _root_.Multiset.filter_add, _root_.Multiset.card_add]

@[simp, grind =]
theorem gtCount_nsmul (k : ℕ) (A : Multiset α) (t : α) :
    gtCount (k • A) t = k * gtCount A t := by
  induction k with
  | zero => simp
  | succ k ih => simp [succ_nsmul, ih, Nat.succ_mul]

@[simp, grind =]
theorem gtCount_cons (a : α) (A : Multiset α) (t : α) :
    gtCount (a ::ₘ A) t = (if t < a then 1 else 0) + gtCount A t := by
  rw [← singleton_add, gtCount_add, gtCount_singleton]

/-- Upper-tail count under multiset subtraction `A - B` when `B ≤ A`. -/
theorem gtCount_sub_of_le {A B : Multiset α} (h : B ≤ A) (t : α) :
    gtCount (A - B) t = gtCount A t - gtCount B t := by
  have hadd : gtCount (A - B) t + gtCount B t = gtCount A t := by
    rw [← gtCount_add, tsub_add_cancel_of_le h]
  omega

/-- Upper-tail count shift when erasing a single element `y ∈ A`. -/
theorem gtCount_erase {A : Multiset α} {y : α} (hy : y ∈ A) (t : α) :
    gtCount (A.erase y) t = gtCount A t - if t < y then 1 else 0 := by
  have hcons : gtCount (y ::ₘ A.erase y) t = gtCount A t := by rw [cons_erase hy]
  rw [gtCount_cons] at hcons
  omega

private lemma gtCount_erase_of_not_lt {A : Multiset α} {y t : α} (hy : y ∈ A) (hty : ¬ t < y) :
    gtCount (A.erase y) t = gtCount A t := by
  rw [gtCount_erase hy t]
  by_cases h : t < y
  · exact absurd h hty
  · simp [h]

private lemma gtCount_erase_of_lt {A : Multiset α} {y t : α} (hy : y ∈ A) (hty : t < y) :
    gtCount (A.erase y) t = gtCount A t - 1 := by
  rw [gtCount_erase hy t]
  simp [hty]

private lemma gtCount_erase_self {A : Multiset α} {y : α} (hy : y ∈ A) :
    gtCount A y = gtCount (A.erase y) y :=
  (gtCount_erase_of_not_lt hy (lt_irrefl y)).symm

/-- Every upper-tail count `gtCount A t` is bounded by `A.card`. -/
theorem gtCount_le_card (A : Multiset α) (t : α) : gtCount A t ≤ A.card :=
  _root_.Multiset.card_le_card (_root_.Multiset.filter_le _ A)

/-- Upper-tail counts `gtCount A` are antitone in the threshold `t`. -/
theorem gtCount_antitone (A : Multiset α) : Antitone (gtCount A) := by
  intro t₁ t₂ ht
  exact _root_.Multiset.card_le_card
    (_root_.Multiset.monotone_filter_right A fun _ hy ↦ lt_of_le_of_lt ht hy)

/-- Monotonicity of `gtCount` under submultiset inclusion. -/
theorem gtCount_mono_le {A₁ A₂ : Multiset α} (h : A₁ ≤ A₂) (t : α) :
    gtCount A₁ t ≤ gtCount A₂ t :=
  _root_.Multiset.card_le_card (_root_.Multiset.filter_le_filter _ h)

/-- Reverse / left-padded multiset domination `DomLe A₁ A₂`: `A₁` has at most as many elements as
`A₂`, and for every threshold `t`, `A₁` has at most as many elements strictly above `t` as `A₂`.
Equivalently, padding `A₁` on the left with `-∞` to match `A₂.card` yields a componentwise `≤`
domination of sorted multisets. -/
@[expose] def DomLe (A₁ A₂ : Multiset α) : Prop :=
  A₁.card ≤ A₂.card ∧ ∀ t : α, gtCount A₁ t ≤ gtCount A₂ t

/-- Definitional unfolding of `PaperLib.Multiset.DomLe`. -/
theorem domLe_def (A₁ A₂ : Multiset α) :
    DomLe A₁ A₂ = (A₁.card ≤ A₂.card ∧ ∀ t : α, gtCount A₁ t ≤ gtCount A₂ t) := rfl

@[grind =]
theorem domLe_iff {A₁ A₂ : Multiset α} :
    DomLe A₁ A₂ ↔ A₁.card ≤ A₂.card ∧ ∀ t : α, gtCount A₁ t ≤ gtCount A₂ t := Iff.rfl

/-- Reflexivity of `PaperLib.Multiset.DomLe`. -/
theorem domLe_refl (A : Multiset α) : DomLe A A :=
  ⟨le_rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of `PaperLib.Multiset.DomLe`. -/
theorem domLe_trans {A₁ A₂ A₃ : Multiset α} (h₁₂ : DomLe A₁ A₂) (h₂₃ : DomLe A₂ A₃) :
    DomLe A₁ A₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun t ↦ (h₁₂.2 t).trans (h₂₃.2 t)⟩

/-- The empty multiset is dominated by every multiset under `PaperLib.Multiset.DomLe`. -/
theorem zero_domLe (A : Multiset α) : DomLe 0 A := by
  simp [domLe_iff]

/-- Only the empty multiset is dominated by `0` under `PaperLib.Multiset.DomLe`. -/
theorem domLe_zero_iff {A : Multiset α} : DomLe A 0 ↔ A = 0 := by
  refine ⟨fun ⟨hcard, _⟩ ↦ card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), ?_⟩
  rintro rfl
  exact domLe_refl 0

/-- Submultiset inclusion implies `PaperLib.Multiset.DomLe`. -/
theorem domLe_of_le {A₁ A₂ : Multiset α} (h : A₁ ≤ A₂) : DomLe A₁ A₂ :=
  ⟨_root_.Multiset.card_le_card h, fun t ↦ gtCount_mono_le h t⟩

private lemma lt_length_filter_gt_iff_of_pairwise {L : List α} (hpw : L.Pairwise (· ≥ ·))
    (t : α) (k : ℕ) (hk : k < L.length) :
    k < (L.filter (fun y ↦ decide (t < y))).length ↔ t < L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨ha, hxs⟩
    by_cases hta : t < a
    · simp only [List.filter_cons, decide_eq_true hta, ↓reduceIte, List.length_cons]
      cases k with
      | zero => simp [hta]
      | succ k' =>
        simp only [List.getElem_cons_succ, Nat.succ_lt_succ_iff]
        exact ih hxs k' (Nat.lt_of_succ_lt_succ hk)
    · have hnil : (a :: xs).filter (fun y ↦ decide (t < y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hy with rfl | hyxs
        · exact not_lt.mp hta
        · exact le_trans (ha y hyxs) (not_lt.mp hta)
      rw [hnil, List.length_nil]
      refine ⟨fun hk0 ↦ absurd hk0 (Nat.not_lt_zero k), fun htk ↦ ?_⟩
      have hle_a : (a :: xs)[k] ≤ a := by
        cases k with
        | zero => exact le_rfl
        | succ k' => exact ha _ (List.getElem_mem _)
      exact absurd (lt_of_lt_of_le htk hle_a) hta

private lemma lt_gtCount_iff_lt_sort_ge (A : Multiset α) (t : α) (k : ℕ)
    (hk : k < (A.sort (· ≥ ·)).length) :
    k < gtCount A t ↔ t < (A.sort (· ≥ ·))[k] := by
  have hgt : gtCount A t = ((A.sort (· ≥ ·)).filter (fun y ↦ decide (t < y))).length := by
    rw [gtCount_def]
    conv_lhs => rw [← A.sort_eq (· ≥ ·)]
    rw [_root_.Multiset.filter_coe, _root_.Multiset.coe_card]
  rw [hgt]
  exact lt_length_filter_gt_iff_of_pairwise (A.pairwise_sort (· ≥ ·)) t k hk

/-- Characterization of `PaperLib.Multiset.DomLe A₁ A₂` via descending sort `A.sort (· ≥ ·)`:
`DomLe A₁ A₂` holds if and only if `(A₁.sort (· ≥ ·)).length ≤ (A₂.sort (· ≥ ·)).length` and
`(A₁.sort (· ≥ ·))[i] ≤ (A₂.sort (· ≥ ·))[i]` for every valid index `i`. -/
theorem domLe_iff_sort_ge (A₁ A₂ : Multiset α) :
    DomLe A₁ A₂ ↔
      (A₁.sort (· ≥ ·)).length ≤ (A₂.sort (· ≥ ·)).length ∧
        ∀ (i : ℕ) (h₁ : i < (A₁.sort (· ≥ ·)).length)
          (h₂ : i < (A₂.sort (· ≥ ·)).length),
          (A₁.sort (· ≥ ·))[i] ≤ (A₂.sort (· ≥ ·))[i] := by
  rw [domLe_iff, ← A₁.length_sort (· ≥ ·), ← A₂.length_sort (· ≥ ·)]
  refine and_congr_right fun hlen ↦ ⟨fun hgt i h₁ h₂ ↦ ?_, fun hget t ↦ ?_⟩
  · by_contra! hlt
    have hi₁ : i < gtCount A₁ (A₂.sort (· ≥ ·))[i] :=
      (lt_gtCount_iff_lt_sort_ge A₁ _ i h₁).mpr hlt
    have hi₂ : i < gtCount A₂ (A₂.sort (· ≥ ·))[i] := lt_of_lt_of_le hi₁ (hgt _)
    exact lt_irrefl _ ((lt_gtCount_iff_lt_sort_ge A₂ _ i h₂).mp hi₂)
  · by_contra! hgt_lt
    set i := gtCount A₂ t
    have hi₁ : i < (A₁.sort (· ≥ ·)).length := by
      rw [A₁.length_sort (· ≥ ·)]
      exact lt_of_lt_of_le hgt_lt (gtCount_le_card A₁ t)
    have hi₂ : i < (A₂.sort (· ≥ ·)).length := lt_of_lt_of_le hi₁ hlen
    have ht₁ : t < (A₁.sort (· ≥ ·))[i] := (lt_gtCount_iff_lt_sort_ge A₁ t i hi₁).mp hgt_lt
    have ht₂ : t < (A₂.sort (· ≥ ·))[i] := lt_of_lt_of_le ht₁ (hget i hi₁ hi₂)
    exact lt_irrefl i ((lt_gtCount_iff_lt_sort_ge A₂ t i hi₂).mpr ht₂)

/-- Antisymmetry of `PaperLib.Multiset.DomLe`: `gtCount` together with cardinality uniquely
determines any multiset over a linear order. -/
theorem domLe_antisymm {A₁ A₂ : Multiset α} (h₁₂ : DomLe A₁ A₂) (h₂₁ : DomLe A₂ A₁) :
    A₁ = A₂ := by
  obtain ⟨hlen₁₂, hget₁₂⟩ := (domLe_iff_sort_ge A₁ A₂).mp h₁₂
  obtain ⟨hlen₂₁, hget₂₁⟩ := (domLe_iff_sort_ge A₂ A₁).mp h₂₁
  have hsort : A₁.sort (· ≥ ·) = A₂.sort (· ≥ ·) :=
    List.ext_getElem (le_antisymm hlen₁₂ hlen₂₁) fun i h₁ h₂ ↦
      le_antisymm (hget₁₂ i h₁ h₂) (hget₂₁ i h₂ h₁)
  simpa using congrArg (↑· : List α → Multiset α) hsort

/-- Uniqueness of a multiset over a linear order from its cardinality and `gtCount` function. -/
theorem eq_of_card_eq_of_gtCount_eq {A₁ A₂ : Multiset α}
    (hcard : A₁.card = A₂.card) (hgt : ∀ t : α, gtCount A₁ t = gtCount A₂ t) :
    A₁ = A₂ :=
  domLe_antisymm ⟨hcard.le, fun t ↦ (hgt t).le⟩ ⟨hcard.ge, fun t ↦ (hgt t).ge⟩

/-- Adding `k` copies of `x` preserves `PaperLib.Multiset.DomLe`. -/
theorem DomLe.add_nsmul {A₁ A₂ : Multiset α} (h : DomLe A₁ A₂) (x : α) (k : ℕ) :
    DomLe (A₁ + k • {x}) (A₂ + k • {x}) := by
  refine ⟨?_, fun t ↦ ?_⟩
  · simp only [card_add, card_nsmul, card_singleton, mul_one]
    exact Nat.add_le_add_right h.1 k
  · simp only [gtCount_add, gtCount_nsmul]
    exact Nat.add_le_add_right (h.2 t) _

/-- Adding the same multiset on the right preserves `PaperLib.Multiset.DomLe`. -/
theorem DomLe.add_right {A₁ A₂ : Multiset α} (h : DomLe A₁ A₂) (B : Multiset α) :
    DomLe (A₁ + B) (A₂ + B) :=
  ⟨by simpa using Nat.add_le_add_right h.1 B.card,
    fun t ↦ by simpa using Nat.add_le_add_right (h.2 t) (gtCount B t)⟩

/-- Adding the same multiset on the left preserves `PaperLib.Multiset.DomLe`. -/
theorem DomLe.add_left {A₁ A₂ : Multiset α} (B : Multiset α) (h : DomLe A₁ A₂) :
    DomLe (B + A₁) (B + A₂) := by
  simpa [add_comm] using h.add_right B

/-- Adding two pairs of `PaperLib.Multiset.DomLe`-related multisets preserves `DomLe`. -/
theorem DomLe.add {A₁ A₂ B₁ B₂ : Multiset α} (hA : DomLe A₁ A₂) (hB : DomLe B₁ B₂) :
    DomLe (A₁ + B₁) (A₂ + B₂) :=
  domLe_trans (hA.add_right B₁) (hB.add_left A₂)

/-- Subtracting `k` copies of `x` preserves `PaperLib.Multiset.DomLe` when `k • {x}` lies in both
multisets. -/
theorem DomLe.sub_nsmul {A₁ A₂ : Multiset α} (h : DomLe A₁ A₂) (x : α) (k : ℕ)
    (hk₁ : k • {x} ≤ A₁) (hk₂ : k • {x} ≤ A₂) :
    DomLe (A₁ - k • {x}) (A₂ - k • {x}) := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [card_sub hk₁, card_sub hk₂]
    exact Nat.sub_le_sub_right h.1 _
  · rw [gtCount_sub_of_le hk₁ t, gtCount_sub_of_le hk₂ t]
    exact Nat.sub_le_sub_right (h.2 t) _

/-- Erase the maximum element of `A` strictly less than `x`, or leave `A` unchanged if no
element of `A` is strictly less than `x`. -/
@[expose] def eraseMaxLt (A : Multiset α) (x : α) : Multiset α :=
  if h : (A.toFinset.filter (· < x)).Nonempty then
    A.erase ((A.toFinset.filter (· < x)).max' h)
  else
    A

/-- Definitional unfolding of `PaperLib.Multiset.eraseMaxLt`. -/
theorem eraseMaxLt_def (A : Multiset α) (x : α) :
    eraseMaxLt A x =
      if h : (A.toFinset.filter (· < x)).Nonempty then
        A.erase ((A.toFinset.filter (· < x)).max' h)
      else
        A := rfl

@[simp, grind =]
theorem eraseMaxLt_zero (x : α) : eraseMaxLt (0 : Multiset α) x = 0 := by
  simp [eraseMaxLt]

/-- `eraseMaxLt` acts as the identity when no element of `A` is strictly less than `x`. -/
theorem eraseMaxLt_of_not_exists {A : Multiset α} {x : α} (h : ¬ ∃ y ∈ A, y < x) :
    eraseMaxLt A x = A := by
  have hne : ¬ (A.toFinset.filter (· < x)).Nonempty := by
    rintro ⟨y, hy⟩
    rw [Finset.mem_filter, mem_toFinset] at hy
    exact h ⟨y, hy⟩
  rw [eraseMaxLt]
  split_ifs
  rfl

/-- `eraseMaxLt` erases `y₁` whenever `y₁ ∈ A` is the maximum element strictly below `x`. -/
theorem eraseMaxLt_eq_erase {A : Multiset α} {x y₁ : α}
    (hy₁ : y₁ ∈ A) (hy₁x : y₁ < x) (hmax : ∀ z ∈ A, z < x → z ≤ y₁) :
    eraseMaxLt A x = A.erase y₁ := by
  have hne : (A.toFinset.filter (· < x)).Nonempty :=
    ⟨y₁, Finset.mem_filter.mpr ⟨mem_toFinset.mpr hy₁, hy₁x⟩⟩
  have hmax_eq : (A.toFinset.filter (· < x)).max' hne = y₁ := by
    refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨mem_toFinset.mpr hy₁, hy₁x⟩))
    rw [Finset.mem_filter, mem_toFinset] at hz
    exact hmax z hz.1 hz.2
  rw [eraseMaxLt]
  split_ifs
  rw [hmax_eq]

/-- Case dichotomy for `PaperLib.Multiset.eraseMaxLt`. -/
theorem exists_eraseMaxLt (A : Multiset α) (x : α) :
    (eraseMaxLt A x = A ∧ ∀ z ∈ A, ¬ z < x) ∨
      (∃ y₁ ∈ A, y₁ < x ∧ (∀ z ∈ A, z < x → z ≤ y₁) ∧ eraseMaxLt A x = A.erase y₁) := by
  by_cases h : ∃ y ∈ A, y < x
  · have hne : (A.toFinset.filter (· < x)).Nonempty := by
      rcases h with ⟨y, hy, hyx⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨mem_toFinset.mpr hy, hyx⟩⟩
    set y₁ := (A.toFinset.filter (· < x)).max' hne
    have hy₁_mem : y₁ ∈ A.toFinset.filter (· < x) := Finset.max'_mem _ hne
    rw [Finset.mem_filter, mem_toFinset] at hy₁_mem
    refine Or.inr ⟨y₁, hy₁_mem.1, hy₁_mem.2, fun z hz hzx ↦ ?_, ?_⟩
    · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨mem_toFinset.mpr hz, hzx⟩)
    · rw [eraseMaxLt]
      split_ifs
      rfl
  · exact Or.inl ⟨eraseMaxLt_of_not_exists h, fun z hz hzx ↦ h ⟨z, hz, hzx⟩⟩

/-- `eraseMaxLt A x` is always a submultiset of `A`. -/
theorem eraseMaxLt_le (A : Multiset α) (x : α) : eraseMaxLt A x ≤ A := by
  rcases exists_eraseMaxLt A x with ⟨heq, _⟩ | ⟨y₁, _, _, _, heq⟩
  · rw [heq]
  · rw [heq]; exact erase_le y₁ A

private lemma gtCount_eq_of_lt_of_no_lt {A : Multiset α} {x y₁ t y₂ : α}
    (hmax : ∀ z ∈ A, z < x → z ≤ y₁) (hy₁t : y₁ ≤ t) (hty₂ : t ≤ y₂) (hy₂x : y₂ < x) :
    gtCount A t = gtCount A y₂ := by
  refine congrArg _root_.Multiset.card
    (_root_.Multiset.filter_congr fun z hz ↦ ⟨fun htz ↦ ?_, ?_⟩)
  · by_contra! hzy₂
    have hzx : z < x := lt_of_le_of_lt hzy₂ hy₂x
    exact absurd (le_trans (hmax z hz hzx) hy₁t) (not_le_of_gt htz)
  · exact fun hy₂z ↦ lt_of_le_of_lt hty₂ hy₂z

/-- Erasing the maximum element `< x` (if any) from `A₁` and erasing either nothing or any
element `y₂ < x` from `A₂` preserves `PaperLib.Multiset.DomLe`. -/
theorem DomLe.erase_max_lt_of_erase_lt {A₁ A₂ A₂' : Multiset α} (h : DomLe A₁ A₂) (x : α)
    (hA₂ : A₂' = A₂ ∨ ∃ y₂ ∈ A₂, y₂ < x ∧ A₂' = A₂.erase y₂) :
    DomLe (eraseMaxLt A₁ x) A₂' := by
  rcases hA₂ with rfl | ⟨y₂, hy₂, hy₂x, rfl⟩
  · exact domLe_trans (domLe_of_le (eraseMaxLt_le A₁ x)) h
  · rcases exists_eraseMaxLt A₁ x with ⟨heq₁, hno₁⟩ | ⟨y₁, hy₁, _, hmax₁, heq₁⟩
    · rw [heq₁]
      have hcard_le : A₁.card ≤ (A₂.erase y₂).card := by
        have hA₁_eq : A₁.card = gtCount A₁ y₂ := by
          symm
          rw [gtCount_def, filter_eq_self.mpr]
          intro z hz
          exact lt_of_lt_of_le hy₂x (not_lt.mp (hno₁ z hz))
        calc
          A₁.card = gtCount A₁ y₂ := hA₁_eq
          _ ≤ gtCount A₂ y₂ := h.2 y₂
          _ = gtCount (A₂.erase y₂) y₂ := gtCount_erase_self hy₂
          _ ≤ (A₂.erase y₂).card := gtCount_le_card _ y₂
      refine ⟨hcard_le, fun t ↦ ?_⟩
      by_cases hty₂ : t < y₂
      · have hA₁_eq : gtCount A₁ t = gtCount A₁ y₂ :=
          congrArg _root_.Multiset.card (_root_.Multiset.filter_congr fun z hz ↦
            ⟨fun _ ↦ lt_of_lt_of_le hy₂x (not_lt.mp (hno₁ z hz)), fun hy₂z ↦ lt_trans hty₂ hy₂z⟩)
        calc
          gtCount A₁ t = gtCount A₁ y₂ := hA₁_eq
          _ ≤ gtCount A₂ y₂ := h.2 y₂
          _ = gtCount (A₂.erase y₂) y₂ := gtCount_erase_self hy₂
          _ ≤ gtCount (A₂.erase y₂) t := gtCount_antitone _ hty₂.le
      · rw [gtCount_erase_of_not_lt hy₂ hty₂]
        exact h.2 t
    · rw [heq₁]
      refine ⟨?_, fun t ↦ ?_⟩
      · rw [card_erase_of_mem hy₁, card_erase_of_mem hy₂]
        exact Nat.sub_le_sub_right h.1 1
      · by_cases hty₁ : t < y₁
        · rw [gtCount_erase_of_lt hy₁ hty₁]
          by_cases hty₂ : t < y₂
          · rw [gtCount_erase_of_lt hy₂ hty₂]
            exact Nat.sub_le_sub_right (h.2 t) 1
          · rw [gtCount_erase_of_not_lt hy₂ hty₂]
            exact Nat.le_trans (Nat.sub_le _ 1) (h.2 t)
        · rw [gtCount_erase_of_not_lt hy₁ hty₁]
          by_cases hty₂ : t < y₂
          · have hA₁_eq : gtCount A₁ t = gtCount A₁ y₂ :=
              gtCount_eq_of_lt_of_no_lt hmax₁ (not_lt.mp hty₁) hty₂.le hy₂x
            calc
              gtCount A₁ t = gtCount A₁ y₂ := hA₁_eq
              _ ≤ gtCount A₂ y₂ := h.2 y₂
              _ = gtCount (A₂.erase y₂) y₂ := gtCount_erase_self hy₂
              _ ≤ gtCount (A₂.erase y₂) t := gtCount_antitone _ hty₂.le
          · rw [gtCount_erase_of_not_lt hy₂ hty₂]
            exact h.2 t

/-- Relational variant of `PaperLib.Multiset.DomLe.erase_max_lt_of_erase_lt` for an explicit
witness `A₁'` obtained by erasing the maximum element `< x` of `A₁` (or `A₁` if none exists). -/
theorem DomLe.erase_of_max_lt_of_erase_lt {A₁ A₁' A₂ A₂' : Multiset α} (h : DomLe A₁ A₂) (x : α)
    (hA₁ : (A₁' = A₁ ∧ ∀ z ∈ A₁, ¬ z < x) ∨
      ∃ y₁ ∈ A₁, y₁ < x ∧ (∀ z ∈ A₁, z < x → z ≤ y₁) ∧ A₁' = A₁.erase y₁)
    (hA₂ : A₂' = A₂ ∨ ∃ y₂ ∈ A₂, y₂ < x ∧ A₂' = A₂.erase y₂) :
    DomLe A₁' A₂' := by
  have heq : A₁' = eraseMaxLt A₁ x := by
    rcases hA₁ with ⟨rfl, hno⟩ | ⟨y₁, hy₁, hy₁x, hmax, rfl⟩
    · exact (eraseMaxLt_of_not_exists fun ⟨z, hz, hzx⟩ ↦ hno z hz hzx).symm
    · exact (eraseMaxLt_eq_erase hy₁ hy₁x hmax).symm
  rw [heq]
  exact h.erase_max_lt_of_erase_lt x hA₂

/-- Applying `eraseMaxLt` with `x` to both sides preserves `PaperLib.Multiset.DomLe`. -/
theorem DomLe.eraseMaxLt_mono {A₁ A₂ : Multiset α} (h : DomLe A₁ A₂) (x : α) :
    DomLe (eraseMaxLt A₁ x) (eraseMaxLt A₂ x) := by
  rcases exists_eraseMaxLt A₂ x with ⟨heq, _⟩ | ⟨y₂, hy₂, hy₂x, _, heq⟩
  · rw [heq]; exact h.erase_max_lt_of_erase_lt x (Or.inl rfl)
  · rw [heq]; exact h.erase_max_lt_of_erase_lt x (Or.inr ⟨y₂, hy₂, hy₂x, rfl⟩)

/-- Greedy Hammersley step preservation: if `DomLe A₁ A₂`, erasing the maximum element `< x` of
`A₁` (if any) and adding `k` copies of `x` is dominated by either adding `k` copies of `x` to `A₂`
or erasing some `y₂ ∈ A₂` (`y₂ < x`) and adding `k` copies of `x`. -/
theorem DomLe.greedyHammersleyStep {A₁ A₂ A₂' : Multiset α} (h : DomLe A₁ A₂)
    (x : α) (k : ℕ)
    (hA₂ : A₂' = A₂ + k • {x} ∨ ∃ y₂ ∈ A₂, y₂ < x ∧ A₂' = A₂.erase y₂ + k • {x}) :
    DomLe (eraseMaxLt A₁ x + k • {x}) A₂' := by
  rcases hA₂ with rfl | ⟨y₂, hy₂, hy₂x, rfl⟩
  · exact (h.erase_max_lt_of_erase_lt x (Or.inl rfl)).add_nsmul x k
  · exact (h.erase_max_lt_of_erase_lt x (Or.inr ⟨y₂, hy₂, hy₂x, rfl⟩)).add_nsmul x k

/-- Relational variant of `PaperLib.Multiset.DomLe.greedyHammersleyStep` for an explicit `A₁'`. -/
theorem DomLe.greedyHammersleyStep_of_eq {A₁ A₁' A₂ A₂' : Multiset α} (h : DomLe A₁ A₂)
    (x : α) (k : ℕ)
    (hA₁ : (A₁' = A₁ + k • {x} ∧ ∀ z ∈ A₁, ¬ z < x) ∨
      ∃ y₁ ∈ A₁, y₁ < x ∧ (∀ z ∈ A₁, z < x → z ≤ y₁) ∧ A₁' = A₁.erase y₁ + k • {x})
    (hA₂ : A₂' = A₂ + k • {x} ∨ ∃ y₂ ∈ A₂, y₂ < x ∧ A₂' = A₂.erase y₂ + k • {x}) :
    DomLe A₁' A₂' := by
  have heq : A₁' = eraseMaxLt A₁ x + k • {x} := by
    rcases hA₁ with ⟨rfl, hno⟩ | ⟨y₁, hy₁, hy₁x, hmax, rfl⟩
    · rw [eraseMaxLt_of_not_exists fun ⟨z, hz, hzx⟩ ↦ hno z hz hzx]
    · rw [eraseMaxLt_eq_erase hy₁ hy₁x hmax]
  rw [heq]
  exact h.greedyHammersleyStep x k hA₂

/-- Applying the greedy Hammersley update `A ↦ eraseMaxLt A x + k • {x}` to both sides preserves
`PaperLib.Multiset.DomLe`. -/
theorem DomLe.greedyHammersleyStep_mono {A₁ A₂ : Multiset α} (h : DomLe A₁ A₂)
    (x : α) (k : ℕ) :
    DomLe (eraseMaxLt A₁ x + k • {x}) (eraseMaxLt A₂ x + k • {x}) :=
  (h.eraseMaxLt_mono x).add_nsmul x k

end GtCountAndDomLe

end PaperLib.Multiset

namespace PaperLib.HeapForest

section HeapForestWitnesses

/-- Sample length-4 natural-number sequence `![3, 1, 4, 2]`. -/
@[expose] def witnessSeqFour : Fin 4 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 2

/-- Two-tree $1$-ary heap-forest parent map witnessing `3 ≤ 4` and `1 ≤ 2` on `witnessSeqFour`. -/
@[expose] def witnessForestTwoTrees : HeapForestParentMap 1 4 where
  parentOf
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => none
    | ⟨2, _⟩ => some (⟨0, by decide⟩, 0)
    | ⟨3, _⟩ => some (⟨1, by decide⟩, 0)

/-- Positive witness: `![3, 1, 4, 2]` is `(1, 2)`-heapable via two chains `3 ≤ 4` and `1 ≤ 2`. -/
private theorem isLeKHeapable_one_two_witness : IsLeKHeapable 1 (· ≤ ·) 2 witnessSeqFour := by
  refine ⟨witnessForestTwoTrees, ⟨fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩, ?_⟩
  · fin_cases i <;> dsimp [witnessForestTwoTrees] at hpc <;> cases hpc <;> decide
  · fin_cases i <;> fin_cases j <;> dsimp [witnessForestTwoTrees] at hi hj
    all_goals first | rfl | exact absurd (hi.trans hj.symm) (by decide) | cases hi
  · have hroots : witnessForestTwoTrees.roots = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext i
      fin_cases i <;> simp [witnessForestTwoTrees]
    rw [HeapForestParentMap.treeCount_eq_card_roots, hroots]
    decide

/-- Negative witness: `![3, 1, 4, 2]` is not `(1, 1)`-heapable because `1 < 3`. -/
private theorem not_isLeKHeapable_one_one_witness :
    ¬ IsLeKHeapable 1 (· ≤ ·) 1 witnessSeqFour := by
  rintro ⟨w, hw, htc⟩
  have h0 : (⟨0, by decide⟩ : Fin 4) ∈ w.roots :=
    HeapForestParentMap.mem_roots.mpr (hw.zero_parentOf (by decide))
  have h1_not_root : w.parentOf ⟨1, by decide⟩ ≠ none := fun hnone ↦ by
    have h1 : (⟨1, by decide⟩ : Fin 4) ∈ w.roots := HeapForestParentMap.mem_roots.mpr hnone
    have heq := Finset.card_le_one.mp htc ⟨1, by decide⟩ h1 ⟨0, by decide⟩ h0
    cases heq
  cases hp1 : w.parentOf ⟨1, by decide⟩ with
  | none => exact absurd hp1 h1_not_root
  | some pc =>
    rcases pc with ⟨p, c⟩
    have hlt := hw.parent_lt hp1
    have hrel := hw.parent_rel hp1
    have hp0 : p = ⟨0, by decide⟩ := Fin.ext (by simp at hlt ⊢; omega)
    subst hp0
    simp [witnessSeqFour] at hrel

/-- Exact heap number evaluation: `heapNumber 1 (· ≤ ·) witnessSeqFour = 2`. -/
theorem heapNumber_witness_eq_two : heapNumber 1 (· ≤ ·) witnessSeqFour = 2 := by
  rw [heapNumber_eq_iff]
  refine ⟨isLeKHeapable_one_two_witness, fun m hm ↦ ?_⟩
  have hm1 : m ≤ 1 := by omega
  exact fun h ↦ not_isLeKHeapable_one_one_witness (h.mono_trees hm1)

/-- Sample length-3 increasing sequence `![1, 2, 3]`. -/
@[expose] def witnessSeqThree : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

/-- Alternating boolean sign assignment `![true, false, true]`. -/
@[expose] def witnessSignsAlt : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true

/-- Non-alternating boolean sign assignment `![true, false, false]`. -/
@[expose] def witnessSignsSameTail : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

/-- Single $1$-ary chain parent map `0 ← 1 ← 2` on `Fin 3`. -/
@[expose] def witnessChainThree : HeapForestParentMap 1 3 where
  parentOf
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some (⟨0, by decide⟩, 0)
    | ⟨2, _⟩ => some (⟨1, by decide⟩, 0)

/-- Positive signed witness: `![1, 2, 3]` with alternating signs `![true, false, true]` is
signed `(1, 1)`-heapable. -/
private theorem isSignedLeKHeapable_witness :
    IsSignedLeKHeapable 1 (· ≤ ·) 1 witnessSeqThree witnessSignsAlt := by
  refine ⟨witnessChainThree, ⟨⟨fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩,
      fun i p c hpc ↦ ?_⟩, ?_⟩
  · fin_cases i <;> dsimp [witnessChainThree] at hpc <;> cases hpc <;> decide
  · fin_cases i <;> fin_cases j <;> dsimp [witnessChainThree] at hi hj
    all_goals first | rfl | exact absurd (hi.trans hj.symm) (by decide)
  · fin_cases i <;> dsimp [witnessChainThree] at hpc <;> cases hpc <;> decide
  · have hroots : witnessChainThree.roots = {⟨0, by decide⟩} := by
      ext i
      fin_cases i <;> simp [witnessChainThree]
    rw [HeapForestParentMap.treeCount_eq_card_roots, hroots]
    simp

/-- Negative signed witness: `![1, 2, 3]` with signs `![true, false, false]` is not signed
`(1, 1)`-heapable because `1` and `2` share sign `false` while `0` has only one child slot. -/
private theorem not_isSignedLeKHeapable_one_witness :
    ¬ IsSignedLeKHeapable 1 (· ≤ ·) 1 witnessSeqThree witnessSignsSameTail := by
  rintro ⟨w, hw, htc⟩
  have h0 : (⟨0, by decide⟩ : Fin 3) ∈ w.roots :=
    HeapForestParentMap.mem_roots.mpr (hw.toHeapForest.zero_parentOf (by decide))
  have hnot_root : ∀ i : Fin 3, i ≠ ⟨0, by decide⟩ → w.parentOf i ≠ none := fun i hi hnone ↦
    hi (Finset.card_le_one.mp htc i (HeapForestParentMap.mem_roots.mpr hnone) ⟨0, by decide⟩ h0)
  cases hp1 : w.parentOf ⟨1, by decide⟩ with
  | none => exact absurd hp1 (hnot_root ⟨1, by decide⟩ (by decide))
  | some pc₁ =>
    rcases pc₁ with ⟨p₁, c₁⟩
    have hlt₁ := hw.toHeapForest.parent_lt hp1
    have hp₁0 : p₁ = ⟨0, by decide⟩ := Fin.ext (by simp at hlt₁ ⊢; omega)
    have hc₁0 : c₁ = 0 := Subsingleton.elim c₁ 0
    subst hp₁0 hc₁0
    cases hp2 : w.parentOf ⟨2, by decide⟩ with
    | none => exact absurd hp2 (hnot_root ⟨2, by decide⟩ (by decide))
    | some pc₂ =>
      rcases pc₂ with ⟨p₂, c₂⟩
      have hs₂ := hw.sign_eq_not hp2
      have hlt₂ := hw.toHeapForest.parent_lt hp2
      have hc₂0 : c₂ = 0 := Subsingleton.elim c₂ 0
      subst hc₂0
      have hp₂_cases : p₂ = ⟨0, by decide⟩ ∨ p₂ = ⟨1, by decide⟩ := by
        rcases p₂ with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by simp at hlt₂; omega
        rcases this with rfl | rfl <;> simp
      rcases hp₂_cases with rfl | rfl
      · cases hw.toHeapForest.inj_of_some hp1 hp2
      · simp [witnessSignsSameTail] at hs₂

/-- Separating binary signed witness: `![1, 2, 3]` with signs `![true, false, false]` becomes
signed `(2, 1)`-heapable by attaching both `1` and `2` under `0`. -/
private theorem isSignedLeKHeapable_two_witness :
    IsSignedLeKHeapable 2 (· ≤ ·) 1 witnessSeqThree witnessSignsSameTail := by
  let w : HeapForestParentMap 2 3 :=
    { parentOf := fun i ↦ match i with
        | ⟨0, _⟩ => none
        | ⟨1, _⟩ => some (⟨0, by decide⟩, 0)
        | ⟨2, _⟩ => some (⟨0, by decide⟩, 1) }
  refine ⟨w, ⟨⟨fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩, fun i p c hpc ↦ ?_⟩, ?_⟩
  · fin_cases i <;> dsimp [w] at hpc <;> cases hpc <;> decide
  · fin_cases i <;> fin_cases j <;> dsimp [w] at hi hj
    all_goals first | rfl | exact absurd (hi.trans hj.symm) (by decide)
  · fin_cases i <;> dsimp [w] at hpc <;> cases hpc <;> decide
  · have hroots : w.roots = {⟨0, by decide⟩} := by
      ext i
      fin_cases i <;> simp [w]
    rw [HeapForestParentMap.treeCount_eq_card_roots, hroots]
    simp

/-- Positive witness for left-padded multiset domination: `DomLe {3} {1, 4}` over `ℕ`. -/
private theorem domLe_witness :
    PaperLib.Multiset.DomLe ({3} : Multiset ℕ) ({1, 4} : Multiset ℕ) := by
  rw [PaperLib.Multiset.domLe_iff_sort_ge]
  have hs₁ : ({3} : Multiset ℕ).sort (· ≥ ·) = [3] := Multiset.sort_singleton 3 (· ≥ ·)
  have hs₂ : ({1, 4} : Multiset ℕ).sort (· ≥ ·) = [4, 1] := by
    change (1 ::ₘ 4 ::ₘ (0 : Multiset ℕ)).sort (· ≥ ·) = [4, 1]
    rw [Multiset.cons_swap, Multiset.sort_cons]
    · simp
    · intro b hb; simp at hb; omega
  rw [hs₁, hs₂]
  refine ⟨by decide, fun i h₁ _ ↦ ?_⟩
  have hi0 : i = 0 := by simp at h₁; omega
  subst hi0
  simp

/-- Negative witness for multiset domination: `¬ DomLe {3, 4} {1, 2, 5}` over `ℕ`. -/
private theorem not_domLe_witness :
    ¬ PaperLib.Multiset.DomLe ({3, 4} : Multiset ℕ) ({1, 2, 5} : Multiset ℕ) := by
  intro h
  have hgt := h.2 2
  have h1 : PaperLib.Multiset.gtCount ({3, 4} : Multiset ℕ) 2 = 2 := by decide
  have h2 : PaperLib.Multiset.gtCount ({1, 2, 5} : Multiset ℕ) 2 = 1 := by decide
  omega

/-- Separating counterexample showing why prefix domination of non-decreasing lists fails on
`A₁ = {1}`, `A₂ = {1, 1}`, `x = 4`, `k = 2` while `PaperLib.Multiset.DomLe` is preserved:
initially `A₁.sort (· ≤ ·) = [1]` is prefix-dominated by `A₂.sort (· ≤ ·) = [1, 1]`, but after
one greedy Hammersley step `A₁' = {4, 4}` and `A₂' = {1, 4, 4}` satisfy
`PaperLib.Multiset.DomLe A₁' A₂'` whereas `(A₁'.sort (· ≤ ·))[0] = 4 > 1 = (A₂'.sort (· ≤ ·))[0]`.
-/
theorem hammersley_domLe_vs_ascPrefix_counterexample :
    let A₁ : Multiset ℕ := {1}
    let A₂ : Multiset ℕ := {1, 1}
    let A₁' : Multiset ℕ := PaperLib.Multiset.eraseMaxLt A₁ 4 + 2 • {4}
    let A₂' : Multiset ℕ := A₂.erase 1 + 2 • {4}
    PaperLib.Multiset.DomLe A₁ A₂ ∧
      ((A₁.sort (· ≤ ·)).length ≤ (A₂.sort (· ≤ ·)).length ∧
        ∀ (i : ℕ) (h₁ : i < (A₁.sort (· ≤ ·)).length) (h₂ : i < (A₂.sort (· ≤ ·)).length),
          (A₁.sort (· ≤ ·))[i] ≤ (A₂.sort (· ≤ ·))[i]) ∧
      PaperLib.Multiset.DomLe A₁' A₂' ∧
      ∃ (h₁ : 0 < (A₁'.sort (· ≤ ·)).length) (h₂ : 0 < (A₂'.sort (· ≤ ·)).length),
        ¬ ((A₁'.sort (· ≤ ·))[0]'h₁ ≤ (A₂'.sort (· ≤ ·))[0]'h₂) := by
  intro A₁ A₂ A₁' A₂'
  have hdom : PaperLib.Multiset.DomLe A₁ A₂ := PaperLib.Multiset.domLe_of_le (by simp [A₁, A₂])
  have hasc : (A₁.sort (· ≤ ·)).length ≤ (A₂.sort (· ≤ ·)).length ∧
      ∀ (i : ℕ) (h₁ : i < (A₁.sort (· ≤ ·)).length) (h₂ : i < (A₂.sort (· ≤ ·)).length),
        (A₁.sort (· ≤ ·))[i] ≤ (A₂.sort (· ≤ ·))[i] := by
    have hs₁ : A₁.sort (· ≤ ·) = [1] := Multiset.sort_singleton 1 (· ≤ ·)
    have hs₂ : A₂.sort (· ≤ ·) = [1, 1] := by
      change (1 ::ₘ ({1} : Multiset ℕ)).sort (· ≤ ·) = [1, 1]
      rw [Multiset.sort_cons]
      · simp
      · intro b hb; simp at hb; omega
    rw [hs₁, hs₂]
    refine ⟨by decide, fun i h₁ _ ↦ ?_⟩
    have hi0 : i = 0 := by simp at h₁; omega
    subst hi0
    simp
  have hstep : PaperLib.Multiset.DomLe A₁' A₂' :=
    hdom.greedyHammersleyStep 4 2 (Or.inr ⟨1, by simp [A₂], by decide, rfl⟩)
  have hA₁' : A₁' = 4 ::ₘ ({4} : Multiset ℕ) := by
    have her : PaperLib.Multiset.eraseMaxLt A₁ 4 = 0 := by
      rw [PaperLib.Multiset.eraseMaxLt_eq_erase (y₁ := 1) (by simp [A₁]) (by decide)
        (fun z hz _ ↦ by simp [A₁] at hz; omega)]
      simp [A₁]
    simp [A₁', her, two_nsmul, Multiset.singleton_add]
  have hA₂' : A₂' = 1 ::ₘ (4 ::ₘ ({4} : Multiset ℕ)) := by
    have her : A₂.erase 1 = ({1} : Multiset ℕ) :=
      Multiset.erase_cons_head 1 ({1} : Multiset ℕ)
    rw [show A₂' = A₂.erase 1 + 2 • {4} from rfl, her, two_nsmul, Multiset.singleton_add,
      Multiset.singleton_add, Multiset.cons_swap]
  have hs₁' : A₁'.sort (· ≤ ·) = [4, 4] := by
    rw [hA₁', Multiset.sort_cons]
    · simp
    · intro b hb; simp at hb; omega
  have hs₂' : A₂'.sort (· ≤ ·) = [1, 4, 4] := by
    rw [hA₂', Multiset.sort_cons]
    · rw [Multiset.sort_cons]
      · simp
      · intro b hb; simp at hb; omega
    · intro b hb; simp at hb; omega
  refine ⟨hdom, hasc, hstep, by rw [hs₁']; decide, by rw [hs₂']; decide, ?_⟩
  simp [hs₁', hs₂']

end HeapForestWitnesses

end PaperLib.HeapForest

end
