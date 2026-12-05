module

public import PaperLib.Combinatorics.Words.PrefixOrder
public import PaperLib.SetTheory.Ordinal.KleeneBrouwer.Basic

/-!
# Prefix-Closed k-Ary Trees, Min-Heaps, and k-Heapable Sequences

Finite prefix-closed trees `PaperLib.List.IsPrefixClosedTree`, $k$-ary trees
`PaperLib.List.IsKAryTree` (downward closed under `List.PrefixPartialOrder`), $k$-ary min-heaps
`PaperLib.List.IsKAryMinHeap`, and $k$-heapable sequences `PaperLib.List.IsKHeapable` via
parent-pointer maps `PaperLib.List.KHeapParentMap` and tree embeddings
`PaperLib.List.KHeapEmbedding`.

## Main declarations

- `PaperLib.List.IsPrefixClosedTree`, `PaperLib.List.isSeqTree_coe_iff`,
  `PaperLib.List.IsKAryTree`, `PaperLib.List.isKAryTree_iff_isPrefixClosedTree_and_sibling`,
  `PaperLib.List.IsKAryMinHeap`, `PaperLib.List.isKAryMinHeap_iff_parent_le`.
- `PaperLib.List.KHeapParentMap`, `PaperLib.List.IsKHeapParentMap`,
  `PaperLib.List.KHeapEmbedding`, `PaperLib.List.IsKHeapEmbedding`,
  `PaperLib.List.isKHeapEmbedding_iff_strictPrefix`, `PaperLib.List.isKHeapEmbedding_iff_parent`,
  `PaperLib.List.IsKHeapable`.
- `PaperLib.List.KHeapParentMap.toEmbedding`, `PaperLib.List.KHeapEmbedding.toParentMap`,
  `PaperLib.List.kHeapParentMapEquivEmbedding`,
  `PaperLib.List.exists_isKHeapParentMap_iff_exists_isKHeapEmbedding`,
  `PaperLib.List.isKHeapable_iff_exists_isKHeapEmbedding`.
- `PaperLib.List.isKHeapable_nil`, `PaperLib.List.isKHeapable_singleton`,
  `PaperLib.List.IsKHeapable.mono`, `PaperLib.List.IsKHeapable.take`,
  `PaperLib.List.IsKHeapable.of_isPrefix`, `PaperLib.List.isKHeapable_of_append_left`,
  `PaperLib.List.IsKHeapable.head_le`, `PaperLib.List.isKHeapable_zero_iff`,
  `PaperLib.List.isKHeapable_one_iff_pairwise`, `PaperLib.List.IsKHeapable.map`,
  `PaperLib.List.IsKHeapable.map_monotone`, `PaperLib.List.IsKHeapable.map_orderIso`,
  `PaperLib.List.isKHeapable_map_orderEmbedding`, `PaperLib.List.isKHeapable_map_orderIso`.
-/

public section

namespace PaperLib.List

open _root_.List

section PrefixClosedTrees
variable {α : Type*}

/-- A finite set `T : Finset (List α)` is a prefix-closed tree if `x <+: y` and `y ∈ T`
implies `x ∈ T`. -/
@[expose] def IsPrefixClosedTree (T : Finset (List α)) : Prop :=
  ∀ ⦃x y : List α⦄, x <+: y → y ∈ T → x ∈ T

lemma isPrefixClosedTree_def (T : Finset (List α)) :
    IsPrefixClosedTree T = (∀ ⦃x y : List α⦄, x <+: y → y ∈ T → x ∈ T) := rfl

@[grind =] theorem isPrefixClosedTree_iff {T : Finset (List α)} :
    IsPrefixClosedTree T ↔ ∀ ⦃x y : List α⦄, x <+: y → y ∈ T → x ∈ T := Iff.rfl

lemma IsPrefixClosedTree.mem_of_isPrefix {T : Finset (List α)} (hT : IsPrefixClosedTree T)
    {x y : List α} (hxy : x <+: y) (hy : y ∈ T) : x ∈ T := hT hxy hy

lemma IsPrefixClosedTree.mem_of_append_mem {T : Finset (List α)} (hT : IsPrefixClosedTree T)
    {x w : List α} (h : x ++ w ∈ T) : x ∈ T := hT (prefix_append x w) h

lemma IsPrefixClosedTree.mem_of_append_singleton {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) {x : List α} {a : α} (h : x ++ [a] ∈ T) : x ∈ T :=
  hT.mem_of_append_mem h

/-- Every nonempty prefix-closed tree contains `[]`. -/
theorem IsPrefixClosedTree.nil_mem_of_nonempty {T : Finset (List α)}
    (hT : IsPrefixClosedTree T) (hne : T.Nonempty) : [] ∈ T :=
  let ⟨_, hy⟩ := hne; hT nil_prefix hy

/-- One-step characterization: `T` is prefix-closed iff `σ ++ [a] ∈ T → σ ∈ T`. -/
theorem isPrefixClosedTree_iff_append_singleton {T : Finset (List α)} :
    IsPrefixClosedTree T ↔ ∀ ⦃σ : List α⦄ ⦃a : α⦄, σ ++ [a] ∈ T → σ ∈ T := by
  refine ⟨fun hT _ _ h ↦ hT.mem_of_append_singleton h, fun hstep x _ hxy hy ↦ ?_⟩
  rcases hxy with ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simpa using hy
  | append_singleton t a ih => exact ih (hstep (by simpa [append_assoc] using hy))

/-- Bridge between `PaperLib.List.IsPrefixClosedTree` and `List.IsSeqTree`. -/
theorem isSeqTree_coe_iff {T : Finset (List α)} :
    IsSeqTree (↑T : Set (List α)) ↔ [] ∈ T ∧ IsPrefixClosedTree T := by
  rw [isSeqTree_iff]
  exact ⟨fun ⟨hnil, hmem⟩ ↦ ⟨hnil, fun _ _ ⟨t, ht⟩ hy ↦ hmem (ht ▸ hy)⟩,
    fun ⟨hnil, hT⟩ ↦ ⟨hnil, fun _ _ h ↦ hT.mem_of_append_mem h⟩⟩

/-- Every nonempty prefix-closed tree lifts to a sequence tree `(↑T : Set (List α))`. -/
theorem IsPrefixClosedTree.isSeqTree_coe {T : Finset (List α)} (hT : IsPrefixClosedTree T)
    (hne : T.Nonempty) : IsSeqTree (↑T : Set (List α)) :=
  isSeqTree_coe_iff.mpr ⟨hT.nil_mem_of_nonempty hne, hT⟩

/-- Intersection of two prefix-closed trees is a prefix-closed tree. -/
theorem IsPrefixClosedTree.inter [DecidableEq α] {S T : Finset (List α)}
    (hS : IsPrefixClosedTree S) (hT : IsPrefixClosedTree T) : IsPrefixClosedTree (S ∩ T) :=
  fun _ _ hxy hy ↦ Finset.mem_inter.mpr
    ⟨hS hxy (Finset.mem_inter.mp hy).1, hT hxy (Finset.mem_inter.mp hy).2⟩

/-- Union of two prefix-closed trees is a prefix-closed tree. -/
theorem IsPrefixClosedTree.union [DecidableEq α] {S T : Finset (List α)}
    (hS : IsPrefixClosedTree S) (hT : IsPrefixClosedTree T) : IsPrefixClosedTree (S ∪ T) :=
  fun _ _ hxy hy ↦ (Finset.mem_union.mp hy).elim
    (fun h ↦ Finset.mem_union_left T (hS hxy h)) (fun h ↦ Finset.mem_union_right S (hT hxy h))

lemma isPrefixClosedTree_pair_nil_singleton [DecidableEq α] (a : α) :
    IsPrefixClosedTree ({[], [a]} : Finset (List α)) := fun x _ hxy hy ↦ by
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · rw [prefix_nil.mp hxy]; exact Finset.mem_insert_self [] {[a]}
  · rw [Finset.mem_singleton] at hy'; subst hy'
    cases x with
    | nil => exact Finset.mem_insert_self [] {[a]}
    | cons b xs =>
      rcases hxy with ⟨t, ht⟩; simp only [cons_append, cons.injEq, append_eq_nil_iff] at ht
      rcases ht with ⟨rfl, rfl, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

lemma not_isPrefixClosedTree_singleton_cons (a : α) (σ : List α) :
    ¬ IsPrefixClosedTree ({a :: σ} : Finset (List α)) := fun h ↦
  cons_ne_nil a σ (Finset.mem_singleton.mp
    (h.nil_mem_of_nonempty ⟨a :: σ, Finset.mem_singleton_self _⟩)).symm

end PrefixClosedTrees

section KAryTreesAndMinHeaps

/-- A finite set `T : Finset (List (Fin k))` is a $k$-ary tree if it is downward closed under
`List.PrefixPartialOrder` (closed under prefixes and left siblings). -/
@[expose] def IsKAryTree (k : ℕ) (T : Finset (List (Fin k))) : Prop :=
  ∀ ⦃x y : List (Fin k)⦄, PrefixPartialOrder x y → y ∈ T → x ∈ T

lemma isKAryTree_def (k : ℕ) (T : Finset (List (Fin k))) :
    IsKAryTree k T =
      (∀ ⦃x y : List (Fin k)⦄, PrefixPartialOrder x y → y ∈ T → x ∈ T) := rfl

@[grind =] theorem isKAryTree_iff {k : ℕ} {T : Finset (List (Fin k))} :
    IsKAryTree k T ↔
      ∀ ⦃x y : List (Fin k)⦄, PrefixPartialOrder x y → y ∈ T → x ∈ T := Iff.rfl

/-- Every $k$-ary tree is a prefix-closed tree. -/
theorem IsKAryTree.isPrefixClosedTree {k : ℕ} {T : Finset (List (Fin k))}
    (hT : IsKAryTree k T) : IsPrefixClosedTree T :=
  fun _ _ hxy hy ↦ hT (prefixPartialOrder_of_isPrefix hxy) hy

/-- Every nonempty $k$-ary tree contains `[]`. -/
theorem IsKAryTree.nil_mem_of_nonempty {k : ℕ} {T : Finset (List (Fin k))}
    (hT : IsKAryTree k T) (hne : T.Nonempty) : [] ∈ T :=
  hT.isPrefixClosedTree.nil_mem_of_nonempty hne

lemma IsKAryTree.mem_of_snoc_lt {k : ℕ} {T : Finset (List (Fin k))} (hT : IsKAryTree k T)
    {z : List (Fin k)} {a b : Fin k} (hab : a < b) (hb : z ++ [b] ∈ T) : z ++ [a] ∈ T :=
  hT (prefixPartialOrder_snoc_of_lt z hab) hb

/-- Characterization of $k$-ary trees via prefix closure and left-sibling closure. -/
theorem isKAryTree_iff_isPrefixClosedTree_and_sibling {k : ℕ} {T : Finset (List (Fin k))} :
    IsKAryTree k T ↔ IsPrefixClosedTree T ∧
      ∀ ⦃z : List (Fin k)⦄ ⦃a b : Fin k⦄,
        a < b → z ++ [b] ∈ T → z ++ [a] ∈ T := by
  refine ⟨fun hT ↦ ⟨hT.isPrefixClosedTree, fun _ _ _ hab hb ↦ hT.mem_of_snoc_lt hab hb⟩,
    fun ⟨hpref, hsib⟩ _ _ hxy hy ↦ ?_⟩
  rcases prefixPartialOrder_iff.mp hxy with hp | ⟨z, w, a, b, hab, rfl, rfl⟩
  · exact hpref hp hy
  · exact hsib hab (hpref.mem_of_append_mem hy)

/-- Intersection of two $k$-ary trees is a $k$-ary tree. -/
theorem IsKAryTree.inter {k : ℕ} {S T : Finset (List (Fin k))}
    (hS : IsKAryTree k S) (hT : IsKAryTree k T) : IsKAryTree k (S ∩ T) :=
  fun _ _ hxy hy ↦ Finset.mem_inter.mpr
    ⟨hS hxy (Finset.mem_inter.mp hy).1, hT hxy (Finset.mem_inter.mp hy).2⟩

/-- Union of two $k$-ary trees is a $k$-ary tree. -/
theorem IsKAryTree.union {k : ℕ} {S T : Finset (List (Fin k))}
    (hS : IsKAryTree k S) (hT : IsKAryTree k T) : IsKAryTree k (S ∪ T) :=
  fun _ _ hxy hy ↦ (Finset.mem_union.mp hy).elim
    (fun h ↦ Finset.mem_union_left T (hS hxy h)) (fun h ↦ Finset.mem_union_right S (hT hxy h))

/-- A node labeling `f : List (Fin k) → α` on `T` is a $k$-ary min-heap if
`f x ≤ f y` whenever `x, y ∈ T` and `x <+: y`. -/
@[expose] def IsKAryMinHeap {α : Type*} [LE α] (k : ℕ) (T : Finset (List (Fin k)))
    (f : List (Fin k) → α) : Prop :=
  ∀ ⦃x y : List (Fin k)⦄, x ∈ T → y ∈ T → x <+: y → f x ≤ f y

lemma isKAryMinHeap_def {α : Type*} [LE α] (k : ℕ) (T : Finset (List (Fin k)))
    (f : List (Fin k) → α) :
    IsKAryMinHeap k T f =
      (∀ ⦃x y : List (Fin k)⦄, x ∈ T → y ∈ T → x <+: y → f x ≤ f y) := rfl

@[grind =] theorem isKAryMinHeap_iff {α : Type*} [LE α] {k : ℕ}
    {T : Finset (List (Fin k))} {f : List (Fin k) → α} :
    IsKAryMinHeap k T f ↔
      ∀ ⦃x y : List (Fin k)⦄, x ∈ T → y ∈ T → x <+: y → f x ≤ f y := Iff.rfl

/-- The empty tree vacuously forms a $k$-ary min-heap for any labeling. -/
theorem isKAryMinHeap_empty {α : Type*} [LE α] (k : ℕ) (f : List (Fin k) → α) :
    IsKAryMinHeap k ∅ f := fun _ _ hx _ _ ↦ absurd hx (Finset.notMem_empty _)

/-- Over any preorder, every singleton tree labeling `{u}` forms a $k$-ary min-heap. -/
theorem isKAryMinHeap_of_singleton {α : Type*} [Preorder α] (k : ℕ) (u : List (Fin k))
    (f : List (Fin k) → α) : IsKAryMinHeap k {u} f := fun x y hx hy _ ↦ by
  rw [Finset.mem_singleton] at hx hy; subst hx hy; exact le_rfl

/-- Over a preorder, a prefix-closed tree `(T, f)` is a $k$-ary min-heap iff every
parent-child edge `z ++ [c] ∈ T` satisfies `f z ≤ f (z ++ [c])`. -/
theorem isKAryMinHeap_iff_parent_le {α : Type*} [Preorder α] {k : ℕ}
    {T : Finset (List (Fin k))} (hT : IsPrefixClosedTree T) (f : List (Fin k) → α) :
    IsKAryMinHeap k T f ↔
      ∀ ⦃z : List (Fin k)⦄ ⦃c : Fin k⦄, z ++ [c] ∈ T → f z ≤ f (z ++ [c]) := by
  refine ⟨fun hf _ _ hzc ↦ hf (hT.mem_of_append_singleton hzc) hzc (prefix_append _ _), ?_⟩
  intro hstep x _ _ hy hxy; rcases hxy with ⟨w, rfl⟩
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w c ih =>
    have hy' : (x ++ w) ++ [c] ∈ T := by simpa [append_assoc] using hy
    exact le_trans (ih (hT.mem_of_append_singleton hy')) (by simpa [append_assoc] using hstep hy')

/-- Restricting a $k$-ary min-heap to any subset `S ⊆ T` preserves
`PaperLib.List.IsKAryMinHeap`. -/
theorem IsKAryMinHeap.mono_subset {α : Type*} [LE α] {k : ℕ} {S T : Finset (List (Fin k))}
    {f : List (Fin k) → α} (hST : S ⊆ T) (hT : IsKAryMinHeap k T f) : IsKAryMinHeap k S f :=
  fun _ _ hx hy hxy ↦ hT (hST hx) (hST hy) hxy

/-- Postcomposing a $k$-ary min-heap labeling with an order-preserving map yields a min-heap. -/
theorem IsKAryMinHeap.comp_monotone {α β : Type*} [LE α] [LE β] {k : ℕ}
    {T : Finset (List (Fin k))} {f : List (Fin k) → α} {g : α → β}
    (hg : ∀ ⦃a b : α⦄, a ≤ b → g a ≤ g b) (hT : IsKAryMinHeap k T f) :
    IsKAryMinHeap k T (g ∘ f) := fun _ _ hx hy hxy ↦ hg (hT hx hy hxy)

end KAryTreesAndMinHeaps

section ParentMapsAndEmbeddings

/-- A $k$-ary parent-pointer assignment on length-$n$ sequences: `none` for root or
`some (p, c)` for child slot `c : Fin k` of parent `p : Fin n`. -/
@[ext]
structure KHeapParentMap (k n : ℕ) where
  /-- Parent index and child-slot coordinate for each sequence index `i : Fin n`. -/
  parentOf : Fin n → Option (Fin n × Fin k)

/-- Predicate asserting that `w : KHeapParentMap k n` witnesses a $k$-ary min-heap insertion
tree for `X : Fin n → α`. -/
@[expose] def IsKHeapParentMap {α : Type*} [LE α] {k n : ℕ}
    (X : Fin n → α) (w : KHeapParentMap k n) : Prop :=
  (∀ i : Fin n, w.parentOf i = none ↔ i.val = 0) ∧
  (∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄,
    w.parentOf i = some (p, c) → p.val < i.val ∧ X p ≤ X i) ∧
  (∀ ⦃i j : Fin n⦄ ⦃pc : Fin n × Fin k⦄,
    w.parentOf i = some pc → w.parentOf j = some pc → i = j)

lemma isKHeapParentMap_def {α : Type*} [LE α] {k n : ℕ}
    (X : Fin n → α) (w : KHeapParentMap k n) :
    IsKHeapParentMap X w = ((∀ i : Fin n, w.parentOf i = none ↔ i.val = 0) ∧
      (∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄,
        w.parentOf i = some (p, c) → p.val < i.val ∧ X p ≤ X i) ∧
      (∀ ⦃i j : Fin n⦄ ⦃pc : Fin n × Fin k⦄,
        w.parentOf i = some pc → w.parentOf j = some pc → i = j)) := rfl

@[grind =] theorem isKHeapParentMap_iff {α : Type*} [LE α] {k n : ℕ}
    {X : Fin n → α} {w : KHeapParentMap k n} :
    IsKHeapParentMap X w ↔ (∀ i : Fin n, w.parentOf i = none ↔ i.val = 0) ∧
      (∀ ⦃i p : Fin n⦄ ⦃c : Fin k⦄,
        w.parentOf i = some (p, c) → p.val < i.val ∧ X p ≤ X i) ∧
      (∀ ⦃i j : Fin n⦄ ⦃pc : Fin n × Fin k⦄,
        w.parentOf i = some pc → w.parentOf j = some pc → i = j) := Iff.rfl

section ParentMapAPI
variable {α : Type*} [LE α] {k n : ℕ} {X : Fin n → α} {w : KHeapParentMap k n}

lemma IsKHeapParentMap.exists_parent_of_pos (hw : IsKHeapParentMap X w) {i : Fin n}
    (hi : 0 < i.val) : ∃ p c, w.parentOf i = some (p, c) ∧ p.val < i.val ∧ X p ≤ X i := by
  cases hpi : w.parentOf i with
  | none => exact absurd ((hw.1 i).mp hpi) hi.ne'
  | some pc => exact ⟨pc.1, pc.2, rfl, hw.2.1 hpi⟩

lemma IsKHeapParentMap.parent_lt (hw : IsKHeapParentMap X w) {i p : Fin n} {c : Fin k}
    (h : w.parentOf i = some (p, c)) : p.val < i.val := (hw.2.1 h).1

lemma IsKHeapParentMap.parent_le (hw : IsKHeapParentMap X w) {i p : Fin n} {c : Fin k}
    (h : w.parentOf i = some (p, c)) : X p ≤ X i := (hw.2.1 h).2

lemma IsKHeapParentMap.inj_of_some (hw : IsKHeapParentMap X w) {i j : Fin n}
    {pc : Fin n × Fin k} (hi : w.parentOf i = some pc) (hj : w.parentOf j = some pc) :
    i = j := hw.2.2 hi hj

end ParentMapAPI

/-- An assignment of $k$-ary tree addresses in `List (Fin k)` to indices `Fin n`. -/
@[ext]
structure KHeapEmbedding (k n : ℕ) where
  /-- Tree address in `(Fin k)*` assigned to each index `i : Fin n`. -/
  addr : Fin n → List (Fin k)

/-- Predicate asserting that `e : KHeapEmbedding k n` is a $k$-heap tree embedding for
`X : Fin n → α`. -/
@[expose] def IsKHeapEmbedding {α : Type*} [LE α] {k n : ℕ}
    (X : Fin n → α) (e : KHeapEmbedding k n) : Prop :=
  Function.Injective e.addr ∧ IsPrefixClosedTree (Finset.univ.image e.addr) ∧
  ∀ ⦃i j : Fin n⦄, e.addr i <+: e.addr j → i.val ≤ j.val ∧ X i ≤ X j

lemma isKHeapEmbedding_def {α : Type*} [LE α] {k n : ℕ}
    (X : Fin n → α) (e : KHeapEmbedding k n) :
    IsKHeapEmbedding X e = (Function.Injective e.addr ∧
      IsPrefixClosedTree (Finset.univ.image e.addr) ∧
      ∀ ⦃i j : Fin n⦄, e.addr i <+: e.addr j → i.val ≤ j.val ∧ X i ≤ X j) := rfl

@[grind =] theorem isKHeapEmbedding_iff {α : Type*} [LE α] {k n : ℕ}
    {X : Fin n → α} {e : KHeapEmbedding k n} :
    IsKHeapEmbedding X e ↔ Function.Injective e.addr ∧
      IsPrefixClosedTree (Finset.univ.image e.addr) ∧
      ∀ ⦃i j : Fin n⦄, e.addr i <+: e.addr j → i.val ≤ j.val ∧ X i ≤ X j := Iff.rfl

section EmbeddingAPI
variable {α : Type*} [LE α] {k n : ℕ} {X : Fin n → α} {e : KHeapEmbedding k n}

lemma IsKHeapEmbedding.injective (he : IsKHeapEmbedding X e) : Function.Injective e.addr := he.1

lemma IsKHeapEmbedding.isPrefixClosedTree (he : IsKHeapEmbedding X e) :
    IsPrefixClosedTree (Finset.univ.image e.addr) := he.2.1

lemma IsKHeapEmbedding.index_le_of_isPrefix (he : IsKHeapEmbedding X e) {i j : Fin n}
    (h : e.addr i <+: e.addr j) : i.val ≤ j.val := (he.2.2 h).1

lemma IsKHeapEmbedding.le_of_isPrefix (he : IsKHeapEmbedding X e) {i j : Fin n}
    (h : e.addr i <+: e.addr j) : X i ≤ X j := (he.2.2 h).2

lemma IsKHeapEmbedding.addr_zero (he : IsKHeapEmbedding X e) (hn : 0 < n) :
    e.addr ⟨0, hn⟩ = [] := by
  have hne : (Finset.univ.image e.addr).Nonempty :=
    ⟨e.addr ⟨0, hn⟩, Finset.mem_image_of_mem e.addr (Finset.mem_univ _)⟩
  rcases Finset.mem_image.mp (he.isPrefixClosedTree.nil_mem_of_nonempty hne) with ⟨r, _, hr⟩
  have hpref : e.addr r <+: e.addr ⟨0, hn⟩ := by rw [hr]; exact nil_prefix
  exact (Fin.ext (Nat.eq_zero_of_le_zero (he.index_le_of_isPrefix hpref)) : r = ⟨0, hn⟩) ▸ hr

lemma IsKHeapEmbedding.addr_eq_nil_iff (he : IsKHeapEmbedding X e) (i : Fin n) :
    e.addr i = [] ↔ i.val = 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  refine ⟨fun hi ↦ congrArg Fin.val (he.injective (hi.trans (he.addr_zero hn).symm)),
    fun hi ↦ (Fin.ext hi : i = ⟨0, hn⟩) ▸ he.addr_zero hn⟩

/-- Any labeling extending `e.addr i ↦ X i` turns the image of `e` into a
`PaperLib.List.IsKAryMinHeap`. -/
theorem IsKHeapEmbedding.isKAryMinHeap (he : IsKHeapEmbedding X e) {f : List (Fin k) → α}
    (hf : ∀ i : Fin n, f (e.addr i) = X i) : IsKAryMinHeap k (Finset.univ.image e.addr) f := by
  intro x y hx hy hxy
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  rw [hf i, hf j]; exact he.le_of_isPrefix hxy

end EmbeddingAPI

section EmbeddingCharPreorder
variable {α : Type*} [Preorder α] {k n : ℕ} {X : Fin n → α} {e : KHeapEmbedding k n}

/-- Equivalence between `PaperLib.List.IsKHeapEmbedding` and its strict-prefix form over a
preorder. -/
theorem isKHeapEmbedding_iff_strictPrefix :
    IsKHeapEmbedding X e ↔ Function.Injective e.addr ∧
      IsPrefixClosedTree (Finset.univ.image e.addr) ∧
      ∀ ⦃i j : Fin n⦄, StrictPrefix (e.addr i) (e.addr j) →
        i.val < j.val ∧ X i ≤ X j := by
  refine ⟨fun he ↦ ⟨he.injective, he.isPrefixClosedTree, fun _ _ h ↦
      ⟨Nat.lt_of_le_of_ne (he.index_le_of_isPrefix h.isPrefix)
        fun heq ↦ h.ne (congrArg e.addr (Fin.ext heq)), he.le_of_isPrefix h.isPrefix⟩⟩,
    fun ⟨hinj, htree, hsp⟩ ↦ ⟨hinj, htree, fun i j hij ↦ ?_⟩⟩
  rcases isPrefix_iff_eq_or_strictPrefix.mp hij with heq | hstrict
  · obtain rfl := hinj heq; exact ⟨le_rfl, le_rfl⟩
  · have hlt := hsp hstrict; exact ⟨hlt.1.le, hlt.2⟩

/-- Equivalence between `PaperLib.List.IsKHeapEmbedding` and the one-step parent form over a
preorder. -/
theorem isKHeapEmbedding_iff_parent :
    IsKHeapEmbedding X e ↔ Function.Injective e.addr ∧
      IsPrefixClosedTree (Finset.univ.image e.addr) ∧
      ∀ ⦃i : Fin n⦄ ⦃u : List (Fin k)⦄ ⦃c : Fin k⦄, e.addr i = u ++ [c] →
        ∃! j : Fin n, e.addr j = u ∧ j.val < i.val ∧ X j ≤ X i := by
  rw [isKHeapEmbedding_iff_strictPrefix]
  refine and_congr_right fun hinj ↦ and_congr_right fun htree ↦ ⟨?_, ?_⟩
  · intro hsp i u c hi
    have hu := htree (hi ▸ prefix_append u [c]) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rcases Finset.mem_image.mp hu with ⟨j, _, hj⟩
    have hsp_ji : StrictPrefix (e.addr j) (e.addr i) := by
      rw [hj, hi]; exact strictPrefix_iff_exists_cons_append.mpr ⟨c, [], rfl⟩
    obtain ⟨hlt, hle⟩ := hsp hsp_ji
    exact ⟨j, ⟨hj, hlt, hle⟩, fun j' ⟨hj', _, _⟩ ↦ hinj (hj'.trans hj.symm)⟩
  · intro hpar i j hij; rcases hij.isPrefix with ⟨w, hw⟩
    have hstep : ∀ w (i j : Fin n), w ≠ [] → e.addr i ++ w = e.addr j →
        i.val < j.val ∧ X i ≤ X j := fun w ↦ by
      induction w using List.reverseRecOn with
      | nil => intro _ _ hne; exact absurd rfl hne
      | append_singleton w c ih =>
        intro i j _ hw'
        have huc : e.addr j = (e.addr i ++ w) ++ [c] := by simpa [append_assoc] using hw'.symm
        obtain ⟨p, ⟨hp_addr, hp_lt, hp_le⟩, _⟩ := hpar huc
        by_cases hw0 : w = []
        · subst hw0; simp only [append_nil] at hp_addr
          obtain rfl : i = p := hinj hp_addr.symm; exact ⟨hp_lt, hp_le⟩
        · obtain ⟨h1, h2⟩ := ih i p hw0 hp_addr.symm
          exact ⟨lt_trans h1 hp_lt, le_trans h2 hp_le⟩
    exact hstep w i j (fun hw0 ↦ hij.ne (by simpa [hw0] using hw)) hw

end EmbeddingCharPreorder

/-- A sequence `X : List α` is $k$-heapable if it admits an `IsKHeapParentMap`. -/
@[expose] def IsKHeapable {α : Type*} [LE α] (k : ℕ) (X : List α) : Prop :=
  ∃ w : KHeapParentMap k X.length, IsKHeapParentMap (fun i ↦ X[i]) w

lemma isKHeapable_def {α : Type*} [LE α] (k : ℕ) (X : List α) :
    IsKHeapable k X =
      (∃ w : KHeapParentMap k X.length, IsKHeapParentMap (fun i ↦ X[i]) w) := rfl

@[grind =] theorem isKHeapable_iff {α : Type*} [LE α] {k : ℕ} {X : List α} :
    IsKHeapable k X ↔ ∃ w : KHeapParentMap k X.length, IsKHeapParentMap (fun i ↦ X[i]) w :=
  Iff.rfl

end ParentMapsAndEmbeddings

section ParentEmbeddingEquiv

/-- Tree address in `(Fin k)*` induced by `w : KHeapParentMap k n` via recursion on `i.val`. -/
@[expose] def KHeapParentMap.toAddr {k n : ℕ} (w : KHeapParentMap k n) (i : Fin n) :
    List (Fin k) :=
  match w.parentOf i with
  | none => []
  | some (p, c) => if _ : p.val < i.val then w.toAddr p ++ [c] else []
termination_by i.val

/-- Construct the `KHeapEmbedding k n` associated to `w : KHeapParentMap k n`. -/
@[expose] def KHeapParentMap.toEmbedding {k n : ℕ} (w : KHeapParentMap k n) :
    KHeapEmbedding k n where
  addr := w.toAddr

private lemma toEmbedding_addr_eq_none {k n : ℕ} {w : KHeapParentMap k n} {i : Fin n}
    (h : w.parentOf i = none) : w.toEmbedding.addr i = [] := by
  change w.toAddr i = []; rw [KHeapParentMap.toAddr, h]

private lemma toEmbedding_addr_eq_some {k n : ℕ} {w : KHeapParentMap k n} {i p : Fin n}
    {c : Fin k} (h : w.parentOf i = some (p, c)) (hlt : p.val < i.val) :
    w.toEmbedding.addr i = w.toEmbedding.addr p ++ [c] := by
  change w.toAddr i = w.toAddr p ++ [c]
  rw [KHeapParentMap.toAddr, h]; simp only [hlt, ↓reduceDIte]

/-- Construct the `KHeapParentMap k n` associated to `e : KHeapEmbedding k n`. -/
@[expose] def KHeapEmbedding.toParentMap {k n : ℕ} (e : KHeapEmbedding k n) :
    KHeapParentMap k n where
  parentOf i := match (e.addr i).reverse with
    | [] => none
    | c :: r => ((List.finRange n).find? (fun j ↦ decide (e.addr j = r.reverse))).map (·, c)

private lemma toParentMap_parentOf {k n : ℕ} (e : KHeapEmbedding k n) (i : Fin n) :
    e.toParentMap.parentOf i = match (e.addr i).reverse with
      | [] => none
      | c :: r =>
        ((List.finRange n).find? (fun j ↦ decide (e.addr j = r.reverse))).map (·, c) := rfl

private lemma snoc_inj_eq {β : Type*} {z₁ z₂ : List β} {a₁ a₂ : β}
    (h : z₁ ++ [a₁] = z₂ ++ [a₂]) : z₁ = z₂ ∧ a₁ = a₂ := by
  have hlen := congrArg length h
  simp only [length_append, length_singleton, Nat.add_right_cancel_iff] at hlen
  simpa using append_inj h hlen

private lemma find?_finRange_eq_some {β : Type*} [DecidableEq β] {n : ℕ} {f : Fin n → β}
    {y : β} (hy : ∃ j₀ : Fin n, f j₀ = y) :
    ∃ j : Fin n, f j = y ∧ (List.finRange n).find? (fun r ↦ decide (f r = y)) = some j := by
  rcases hy with ⟨j₀, hj₀⟩
  cases hf : (List.finRange n).find? (fun r ↦ decide (f r = y)) with
  | none => have h := List.find?_eq_none.mp hf j₀ (List.mem_finRange j₀); simp [hj₀] at h
  | some j =>
    exact ⟨j, decide_eq_true_eq.mp (List.find?_some (p := fun r ↦ decide (f r = y)) hf), rfl⟩

section ParentToEmbedding
variable {α : Type*} [LE α] {k n : ℕ} {X : Fin n → α} {w : KHeapParentMap k n}

private lemma toEmbedding_addr_eq_nil_iff (hw : IsKHeapParentMap X w) (i : Fin n) :
    w.toEmbedding.addr i = [] ↔ i.val = 0 := by
  refine ⟨fun h ↦ ?_, fun hi ↦ toEmbedding_addr_eq_none ((hw.1 i).mpr hi)⟩
  by_contra hne
  obtain ⟨_, c, hpc, hlt, _⟩ := hw.exists_parent_of_pos (Nat.pos_of_ne_zero hne)
  rw [toEmbedding_addr_eq_some hpc hlt] at h
  exact append_ne_nil_of_right_ne_nil _ (cons_ne_nil c []) h

/-- The tree embedding `w.toEmbedding` induced by a `KHeapParentMap` is injective. -/
theorem IsKHeapParentMap.toEmbedding_injective (hw : IsKHeapParentMap X w) :
    Function.Injective w.toEmbedding.addr := by
  have hstep : ∀ (s : ℕ) (i j : Fin n), i.val + j.val = s →
      w.toEmbedding.addr i = w.toEmbedding.addr j → i = j := fun s ↦ by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro i j rfl hij
      by_cases hi0 : i.val = 0
      · exact Fin.ext (hi0.trans ((toEmbedding_addr_eq_nil_iff hw j).mp
          (hij.symm.trans ((toEmbedding_addr_eq_nil_iff hw i).mpr hi0))).symm)
      · by_cases hj0 : j.val = 0
        · exact Fin.ext (((toEmbedding_addr_eq_nil_iff hw i).mp
            (hij.trans ((toEmbedding_addr_eq_nil_iff hw j).mpr hj0))).trans hj0.symm)
        · obtain ⟨p₁, _, hp₁, hlt₁, _⟩ :=
            hw.exists_parent_of_pos (Nat.pos_of_ne_zero hi0)
          obtain ⟨p₂, _, hp₂, hlt₂, _⟩ :=
            hw.exists_parent_of_pos (Nat.pos_of_ne_zero hj0)
          rw [toEmbedding_addr_eq_some hp₁ hlt₁, toEmbedding_addr_eq_some hp₂ hlt₂] at hij
          obtain ⟨hp_addr, rfl⟩ := snoc_inj_eq hij
          obtain rfl : p₁ = p₂ :=
            ih (p₁.val + p₂.val) (Nat.add_lt_add hlt₁ hlt₂) p₁ p₂ rfl hp_addr
          exact hw.inj_of_some hp₁ hp₂
  exact fun i j hij ↦ hstep (i.val + j.val) i j rfl hij

/-- The image of `w.toEmbedding.addr` for a `KHeapParentMap` is a prefix-closed tree. -/
theorem IsKHeapParentMap.isPrefixClosedTree_toEmbedding (hw : IsKHeapParentMap X w) :
    IsPrefixClosedTree (Finset.univ.image w.toEmbedding.addr) :=
  isPrefixClosedTree_iff_append_singleton.mpr fun σ c hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    by_cases hi0 : i.val = 0
    · rw [(toEmbedding_addr_eq_nil_iff hw i).mpr hi0] at hi
      exact absurd hi.symm (append_ne_nil_of_right_ne_nil σ (cons_ne_nil c []))
    · obtain ⟨p, c', hpc, hlt, _⟩ := hw.exists_parent_of_pos (Nat.pos_of_ne_zero hi0)
      rw [toEmbedding_addr_eq_some hpc hlt] at hi
      exact (snoc_inj_eq hi).1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)

/-- `w.toEmbedding.toParentMap = w` for any `KHeapParentMap` satisfying `IsKHeapParentMap`. -/
theorem IsKHeapParentMap.toParentMap_toEmbedding (hw : IsKHeapParentMap X w) :
    w.toEmbedding.toParentMap = w := by
  ext i; rw [toParentMap_parentOf]
  by_cases hi0 : i.val = 0
  · have hnone := (hw.1 i).mpr hi0; rw [toEmbedding_addr_eq_none hnone, reverse_nil, hnone]
  · obtain ⟨p, c, hpc, hlt, _⟩ := hw.exists_parent_of_pos (Nat.pos_of_ne_zero hi0)
    obtain ⟨q, hq, hfind⟩ := find?_finRange_eq_some (f := w.toEmbedding.addr) ⟨p, rfl⟩
    obtain rfl : q = p := hw.toEmbedding_injective hq
    rw [toEmbedding_addr_eq_some hpc hlt, reverse_append, reverse_singleton, singleton_append]
    dsimp only; rw [reverse_reverse, hfind, Option.map_some, hpc]

end ParentToEmbedding

/-- Over a preorder, `IsKHeapParentMap X w` induces `IsKHeapEmbedding X w.toEmbedding`. -/
theorem IsKHeapParentMap.toEmbedding {α : Type*} [Preorder α] {k n : ℕ} {X : Fin n → α}
    {w : KHeapParentMap k n} (hw : IsKHeapParentMap X w) : IsKHeapEmbedding X w.toEmbedding := by
  rw [isKHeapEmbedding_iff_parent]
  refine ⟨hw.toEmbedding_injective, hw.isPrefixClosedTree_toEmbedding, fun i u c hi ↦ ?_⟩
  by_cases hi0 : i.val = 0
  · rw [(toEmbedding_addr_eq_nil_iff hw i).mpr hi0] at hi
    exact absurd hi.symm (append_ne_nil_of_right_ne_nil u (cons_ne_nil c []))
  · obtain ⟨p, c', hpc, hlt, hle⟩ := hw.exists_parent_of_pos (Nat.pos_of_ne_zero hi0)
    rw [toEmbedding_addr_eq_some hpc hlt] at hi; obtain ⟨hpu, rfl⟩ := snoc_inj_eq hi
    exact ⟨p, ⟨hpu, hlt, hle⟩,
      fun q ⟨hq, _, _⟩ ↦ hw.toEmbedding_injective (hq.trans hpu.symm)⟩

section EmbeddingToParent
variable {α : Type*} [LE α] {k n : ℕ} {X : Fin n → α} {e : KHeapEmbedding k n}

private lemma toParentMap_eq_some_of_rev (he : IsKHeapEmbedding X e) {i : Fin n}
    {u : List (Fin k)} {c : Fin k} (hrev : (e.addr i).reverse = c :: u) :
    ∃ j : Fin n, e.addr i = e.addr j ++ [c] ∧ e.toParentMap.parentOf i = some (j, c) := by
  have hi_eq : e.addr i = u.reverse ++ [c] := by
    rw [← reverse_reverse (e.addr i), hrev, reverse_cons]
  have hu := he.isPrefixClosedTree (hi_eq ▸ prefix_append u.reverse [c])
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rcases Finset.mem_image.mp hu with ⟨j₀, _, hj₀⟩
  obtain ⟨j, hj, hfind⟩ := find?_finRange_eq_some (f := e.addr) ⟨j₀, hj₀⟩
  refine ⟨j, hj ▸ hi_eq, ?_⟩
  rw [toParentMap_parentOf, hrev]; dsimp only; rw [hfind, Option.map_some]

private lemma toParentMap_eq_some_iff (he : IsKHeapEmbedding X e) {i p : Fin n} {c : Fin k}
    (hpc : e.toParentMap.parentOf i = some (p, c)) : e.addr i = e.addr p ++ [c] := by
  cases hrev : (e.addr i).reverse with
  | nil => rw [toParentMap_parentOf, hrev] at hpc; cases hpc
  | cons c' u =>
    obtain ⟨q, hi_eq, hsome⟩ := toParentMap_eq_some_of_rev he hrev
    rcases Prod.mk.inj (Option.some.inj (hsome.symm.trans hpc)) with ⟨rfl, rfl⟩; exact hi_eq

/-- `IsKHeapEmbedding X e` induces `IsKHeapParentMap X e.toParentMap` over any `[LE α]`. -/
theorem IsKHeapEmbedding.toParentMap (he : IsKHeapEmbedding X e) :
    IsKHeapParentMap X e.toParentMap := by
  refine ⟨fun i ↦ ?_, fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩
  · refine ⟨fun hnone ↦ ?_, fun hi0 ↦ by
        rw [toParentMap_parentOf, (he.addr_eq_nil_iff i).mpr hi0, reverse_nil]⟩
    cases hrev : (e.addr i).reverse with
    | nil => exact (he.addr_eq_nil_iff i).mp (reverse_eq_nil_iff.mp hrev)
    | cons c u => obtain ⟨_, _, hsome⟩ := toParentMap_eq_some_of_rev he hrev
                  cases hnone.symm.trans hsome
  · have hi_eq := toParentMap_eq_some_iff he hpc
    have hpref : e.addr p <+: e.addr i := hi_eq ▸ prefix_append (e.addr p) [c]
    have hne : p ≠ i := fun hpi ↦ by
      have hlen := congrArg length (congrArg e.addr hpi)
      rw [hi_eq, length_append, length_singleton] at hlen; omega
    exact ⟨Nat.lt_of_le_of_ne (he.index_le_of_isPrefix hpref) (fun h ↦ hne (Fin.ext h)),
      he.le_of_isPrefix hpref⟩
  · exact he.injective
      ((toParentMap_eq_some_iff he hi).trans (toParentMap_eq_some_iff he hj).symm)

/-- `e.toParentMap.toEmbedding = e` for any `KHeapEmbedding` satisfying `IsKHeapEmbedding`. -/
theorem IsKHeapEmbedding.toEmbedding_toParentMap (he : IsKHeapEmbedding X e) :
    e.toParentMap.toEmbedding = e := by
  ext1; funext i
  have hstep : ∀ (m : ℕ) (i : Fin n), i.val = m →
      e.toParentMap.toEmbedding.addr i = e.addr i := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i rfl
      by_cases hi0 : i.val = 0
      · rw [toEmbedding_addr_eq_none ((he.toParentMap.1 i).mpr hi0),
          (he.addr_eq_nil_iff i).mpr hi0]
      · obtain ⟨p, c, hpc, hlt, _⟩ :=
          he.toParentMap.exists_parent_of_pos (Nat.pos_of_ne_zero hi0)
        rw [toEmbedding_addr_eq_some hpc hlt, ih p.val hlt p rfl]
        exact (toParentMap_eq_some_iff he hpc).symm
  exact hstep i.val i rfl

end EmbeddingToParent

section EquivalenceBridge
variable {α : Type*} [Preorder α] {k n : ℕ} {X : Fin n → α}

/-- Explicit bijection between `IsKHeapParentMap X` and `IsKHeapEmbedding X` witnesses. -/
@[expose] def kHeapParentMapEquivEmbedding (X : Fin n → α) :
    {w : KHeapParentMap k n // IsKHeapParentMap X w} ≃
      {e : KHeapEmbedding k n // IsKHeapEmbedding X e} where
  toFun w := ⟨w.1.toEmbedding, w.2.toEmbedding⟩
  invFun e := ⟨e.1.toParentMap, e.2.toParentMap⟩
  left_inv w := Subtype.ext w.2.toParentMap_toEmbedding
  right_inv e := Subtype.ext e.2.toEmbedding_toParentMap

@[simp] lemma kHeapParentMapEquivEmbedding_apply (X : Fin n → α)
    (w : {w : KHeapParentMap k n // IsKHeapParentMap X w}) :
    (kHeapParentMapEquivEmbedding X w).1 = w.1.toEmbedding := rfl

@[simp] lemma kHeapParentMapEquivEmbedding_symm_apply (X : Fin n → α)
    (e : {e : KHeapEmbedding k n // IsKHeapEmbedding X e}) :
    ((kHeapParentMapEquivEmbedding X).symm e).1 = e.1.toParentMap := rfl

/-- Existence of an `IsKHeapParentMap` witness is equivalent to existence of an
`IsKHeapEmbedding` witness over any preorder. -/
theorem exists_isKHeapParentMap_iff_exists_isKHeapEmbedding :
    (∃ w : KHeapParentMap k n, IsKHeapParentMap X w) ↔
      (∃ e : KHeapEmbedding k n, IsKHeapEmbedding X e) :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w.toEmbedding, hw.toEmbedding⟩,
    fun ⟨e, he⟩ ↦ ⟨e.toParentMap, he.toParentMap⟩⟩

/-- A sequence `X : List α` over a preorder is $k$-heapable iff it admits an embedding. -/
theorem isKHeapable_iff_exists_isKHeapEmbedding {X : List α} :
    IsKHeapable k X ↔ ∃ e : KHeapEmbedding k X.length, IsKHeapEmbedding (fun i ↦ X[i]) e :=
  exists_isKHeapParentMap_iff_exists_isKHeapEmbedding

end EquivalenceBridge
end ParentEmbeddingEquiv

section KHeapableProperties

section BasicClosure
variable {α : Type*} [LE α]

/-- The empty sequence `[]` is $k$-heapable for every `k : ℕ`. -/
theorem isKHeapable_nil (k : ℕ) : IsKHeapable k ([] : List α) :=
  ⟨⟨Fin.elim0⟩, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Every singleton sequence `[a]` is $k$-heapable for every `k : ℕ`. -/
theorem isKHeapable_singleton (k : ℕ) (a : α) : IsKHeapable k [a] := by
  refine ⟨⟨fun _ ↦ none⟩, fun i ↦ by simp [Fin.eq_zero i], fun _ _ _ h ↦ ?_,
    fun _ _ _ h _ ↦ ?_⟩ <;> cases h

/-- Monotonicity in arity: if `k₁ ≤ k₂` and `X` is $k₁$-heapable, then `X` is
$k₂$-heapable. -/
theorem IsKHeapable.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {X : List α}
    (h : IsKHeapable k₁ X) : IsKHeapable k₂ X := by
  rcases h with ⟨w, hw⟩
  let w' : KHeapParentMap k₂ X.length :=
    { parentOf := fun i ↦ (w.parentOf i).map fun (p, c) ↦ (p, Fin.castLE hk c) }
  refine ⟨w', fun i ↦ ?_, fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩
  · simp only [w', Option.map_eq_none_iff]; exact hw.1 i
  · simp only [w', Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hpc
    rcases hpc with ⟨p', c', hpc', rfl, rfl⟩; exact hw.2.1 hpc'
  · simp only [w', Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hi hj
    rcases hi with ⟨p₁, c₁, hi₁, rfl, hc₁⟩; rcases hj with ⟨p₂, c₂, hj₂, rfl, hc₂⟩
    obtain rfl : c₁ = c₂ := Fin.castLE_inj.mp (hc₁.trans hc₂.symm)
    exact hw.inj_of_some hi₁ hj₂

/-- Prefix closure: any initial segment `X.take m` of a $k$-heapable sequence is $k$-heapable. -/
theorem IsKHeapable.take {k : ℕ} {X : List α} (h : IsKHeapable k X) (m : ℕ) :
    IsKHeapable k (X.take m) := by
  rcases h with ⟨w, hw⟩
  let m' : ℕ := (X.take m).length
  have hm' : m' ≤ X.length := by simp [m', length_take]
  let w' : KHeapParentMap k m' :=
    { parentOf := fun i ↦ (w.parentOf (Fin.castLE hm' i)).bind fun (p, c) ↦
        if hp : p.val < i.val then some (⟨p.val, lt_trans hp i.isLt⟩, c) else none }
  have hw_some : ∀ {i p : Fin m'} {c : Fin k}, w'.parentOf i = some (p, c) →
      ∃ p₀ : Fin X.length, p₀.val = p.val ∧
        w.parentOf (Fin.castLE hm' i) = some (p₀, c) ∧
        p.val < i.val ∧ X[p.val]'(lt_of_lt_of_le p.isLt hm') ≤ X[i.val] := by
    intro i p c hpc
    cases hpi : w.parentOf (Fin.castLE hm' i) with
    | none => simp [w', hpi] at hpc
    | some pc =>
      rcases pc with ⟨p₀, c₀⟩; obtain ⟨hlt, hle⟩ := hw.2.1 hpi
      simp only [w', hpi, Option.bind_some, show p₀.val < i.val from hlt, ↓reduceDIte,
        Option.some.injEq, Prod.mk.injEq] at hpc
      rcases hpc with ⟨rfl, rfl⟩; exact ⟨p₀, rfl, rfl, hlt, hle⟩
  refine ⟨w', fun i ↦ ?_, fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩
  · refine ⟨fun hnone ↦ ?_, fun hi0 ↦ by simp [w', (hw.1 (Fin.castLE hm' i)).mpr hi0]⟩
    by_contra hi0
    obtain ⟨p₀, c₀, hwp, hlt, _⟩ :=
      hw.exists_parent_of_pos (i := Fin.castLE hm' i) (Nat.pos_of_ne_zero hi0)
    simp [w', hwp, show p₀.val < i.val from hlt] at hnone
  · obtain ⟨_, _, _, hlt, hle⟩ := hw_some hpc
    exact ⟨hlt, by simpa [getElem_take] using hle⟩
  · obtain ⟨p₁, hp₁v, hp₁, _, _⟩ := hw_some hi; obtain ⟨p₂, hp₂v, hp₂, _, _⟩ := hw_some hj
    obtain rfl : p₁ = p₂ := Fin.ext (hp₁v.trans hp₂v.symm)
    exact Fin.ext (by simpa using congrArg Fin.val (hw.inj_of_some hp₁ hp₂))

/-- Every prefix `X <+: Y` of a $k$-heapable sequence `Y` is $k$-heapable. -/
theorem IsKHeapable.of_isPrefix {k : ℕ} {X Y : List α} (hXY : X <+: Y) (hY : IsKHeapable k Y) :
    IsKHeapable k X := by rw [prefix_iff_eq_take.mp hXY]; exact hY.take X.length

/-- If `X ++ Y` is $k$-heapable, then `X` is $k$-heapable. -/
theorem isKHeapable_of_append_left {k : ℕ} {X Y : List α} (h : IsKHeapable k (X ++ Y)) :
    IsKHeapable k X := h.of_isPrefix (prefix_append X Y)

/-- Characterization of $0$-heapability: `IsKHeapable 0 X` holds iff `X.length ≤ 1`. -/
theorem isKHeapable_zero_iff {X : List α} : IsKHeapable 0 X ↔ X.length ≤ 1 := by
  constructor
  · rintro ⟨w, hw⟩; by_contra hlen
    obtain ⟨_, c, _⟩ :=
      hw.exists_parent_of_pos (i := ⟨1, Nat.lt_of_not_ge hlen⟩) Nat.one_pos
    exact c.elim0
  · intro hlen; cases X with
    | nil => exact isKHeapable_nil 0
    | cons a xs => cases xs with
      | nil => exact isKHeapable_singleton 0 a | cons _ _ => simp at hlen

end BasicClosure

section PreorderProps
variable {α : Type*} [Preorder α]

/-- Over a preorder, the root `a` of a $k$-heapable sequence `a :: xs` is a lower bound for
every element of `a :: xs`. -/
theorem IsKHeapable.head_le {k : ℕ} {a : α} {xs : List α} (h : IsKHeapable k (a :: xs)) :
    ∀ x ∈ a :: xs, a ≤ x := by
  intro x hx
  rcases isKHeapable_iff_exists_isKHeapEmbedding.mp h with ⟨e, he⟩
  rcases mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  have h0 : e.addr ⟨0, Nat.zero_lt_succ _⟩ = [] := he.addr_zero (Nat.zero_lt_succ _)
  have hpref : e.addr ⟨0, Nat.zero_lt_succ _⟩ <+: e.addr ⟨j, hj⟩ := by
    rw [h0]; exact nil_prefix
  exact he.le_of_isPrefix hpref

private lemma parentOf_one_eq {n : ℕ} {X : Fin n → α} {w : KHeapParentMap 1 n}
    (hw : IsKHeapParentMap X w) (i : Fin n) (hi : 0 < i.val) :
    w.parentOf i = some (⟨i.val - 1, by omega⟩, 0) := by
  have hstep : ∀ (m : ℕ) (i : Fin n), i.val = m → 0 < i.val →
      w.parentOf i = some (⟨i.val - 1, by omega⟩, 0) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i rfl hi
      obtain ⟨p, c, hpc, hlt, _⟩ := hw.exists_parent_of_pos hi
      obtain rfl : c = 0 := Subsingleton.elim c 0
      by_cases hpeq : p.val + 1 = i.val
      · exact (Fin.ext (by dsimp; omega) : p = ⟨i.val - 1, by omega⟩) ▸ hpc
      · have hjp : p.val + 1 < i.val := by omega
        let j : Fin n := ⟨p.val + 1, lt_trans hjp i.isLt⟩
        have hj_eq : w.parentOf j = some (p, 0) := by
          have hp_eq : (⟨j.val - 1, by omega⟩ : Fin n) = p := Fin.ext (by simp [j])
          simpa [hp_eq] using ih j.val hjp j rfl (by simp [j])
        have hij := congrArg Fin.val (hw.inj_of_some hpc hj_eq); dsimp [j] at hij; omega
  exact hstep i.val i rfl hi

/-- Characterization of $1$-heapability over a preorder: `IsKHeapable 1 X` holds iff `X` is
weakly increasing (`X.Pairwise (· ≤ ·)`). -/
theorem isKHeapable_one_iff_pairwise {X : List α} :
    IsKHeapable 1 X ↔ X.Pairwise (· ≤ ·) := by
  rw [pairwise_iff_getElem]
  constructor
  · rintro ⟨w, hw⟩ i j hi hj hij
    have hstep : ∀ d (i : ℕ) (hid : i + d < X.length), X[i]'(by omega) ≤ X[i + d] := by
      intro d; induction d with
      | zero => intro _ _; exact le_rfl
      | succ d ih =>
        intro i hid
        have hle := hw.parent_le (parentOf_one_eq hw ⟨i + d + 1, by omega⟩ (Nat.succ_pos _))
        simp only [Nat.add_sub_cancel] at hle; exact le_trans (ih i (by omega)) hle
    have hsub : i + (j - i) = j := by omega
    simpa [hsub] using hstep (j - i) i (by omega)
  · intro hpair
    let w : KHeapParentMap 1 X.length :=
      { parentOf := fun i ↦ if hi : 0 < i.val then some (⟨i.val - 1, by omega⟩, 0) else none }
    refine ⟨w, fun i ↦ ?_, fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩
    · by_cases hi0 : 0 < i.val
      · simp [w, hi0, Nat.ne_of_gt hi0]
      · simp [w, show i.val = 0 by omega]
    · by_cases hi0 : 0 < i.val
      · simp only [w, hi0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hpc
        rcases hpc with ⟨rfl, rfl⟩; have hi_lt : i.val < X.length := i.isLt
        exact ⟨by dsimp; omega, hpair (i.val - 1) i.val (by omega) hi_lt (by omega)⟩
      · simp [w, hi0] at hpc
    · by_cases hi0 : 0 < i.val <;> by_cases hj0 : 0 < j.val
      · simp only [w, hi0, hj0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hi hj
        have h1 := congrArg Fin.val hi.1; have h2 := congrArg Fin.val hj.1
        dsimp at h1 h2; exact Fin.ext (by omega)
      · simp [w, hj0] at hj
      · simp [w, hi0] at hi
      · simp [w, hi0] at hi

end PreorderProps

section Relabeling

private lemma isKHeapable_of_length_eq_of_le {α β : Type*} [LE α] [LE β] {k : ℕ}
    {X : List α} {Y : List β} (hlen : X.length = Y.length)
    (hrel : ∀ ⦃i j : Fin X.length⦄, X[i] ≤ X[j] → Y[i.cast hlen] ≤ Y[j.cast hlen])
    (h : IsKHeapable k X) : IsKHeapable k Y := by
  rcases h with ⟨w, hw⟩
  let w' : KHeapParentMap k Y.length :=
    { parentOf := fun i ↦
        (w.parentOf (i.cast hlen.symm)).map fun (p, c) ↦ (p.cast hlen, c) }
  refine ⟨w', fun i ↦ ?_, fun i p c hpc ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩
  · simp only [w', Option.map_eq_none_iff]; exact (hw.1 (i.cast hlen.symm)).trans (by simp)
  · simp only [w', Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hpc
    rcases hpc with ⟨p₀, c₀, hpc₀, rfl, rfl⟩
    have hi_eq : (i.cast hlen.symm).cast hlen = i := Fin.ext rfl
    exact ⟨hw.parent_lt hpc₀, by simpa [hi_eq] using hrel (hw.parent_le hpc₀)⟩
  · simp only [w', Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hi hj
    rcases hi with ⟨p₁, c₁, hi₁, hp₁, rfl⟩
    rcases hj with ⟨p₂, c₂, hj₂, hp₂, hc₂⟩; subst hc₂
    obtain rfl : p₁ = p₂ := Fin.ext (by
      have h1 := congrArg Fin.val hp₁; have h2 := congrArg Fin.val hp₂
      dsimp at h1 h2; omega)
    exact Fin.ext (by simpa using congrArg Fin.val (hw.inj_of_some hi₁ hj₂))

/-- Order-preserving maps preserve `List.IsKHeapable`. -/
theorem IsKHeapable.map {α β : Type*} [LE α] [LE β] {k : ℕ} {f : α → β}
    (hf : ∀ ⦃a b : α⦄, a ≤ b → f a ≤ f b) {X : List α} (h : IsKHeapable k X) :
    IsKHeapable k (X.map f) :=
  isKHeapable_of_length_eq_of_le (by simp) (fun i j hij ↦ by simpa using hf hij) h

/-- Monotone maps between preorders preserve `List.IsKHeapable`. -/
theorem IsKHeapable.map_monotone {α β : Type*} [Preorder α] [Preorder β] {k : ℕ}
    {f : α → β} (hf : Monotone f) {X : List α} (h : IsKHeapable k X) :
    IsKHeapable k (X.map f) := h.map (fun _ _ hab ↦ hf hab)

/-- Order isomorphisms preserve `List.IsKHeapable`. -/
theorem IsKHeapable.map_orderIso {α β : Type*} [LE α] [LE β] {k : ℕ} (e : α ≃o β)
    {X : List α} (h : IsKHeapable k X) : IsKHeapable k (X.map e) :=
  h.map (fun _ _ hab ↦ e.map_rel_iff.mpr hab)

/-- Order embeddings reflect and preserve `List.IsKHeapable`. -/
theorem isKHeapable_map_orderEmbedding {α β : Type*} [LE α] [LE β] {k : ℕ} (e : α ↪o β)
    (X : List α) : IsKHeapable k (X.map e) ↔ IsKHeapable k X :=
  ⟨fun h ↦ isKHeapable_of_length_eq_of_le (by simp)
      (fun i j hij ↦ e.map_rel_iff.mp (by simpa using hij)) h,
    fun h ↦ h.map (fun _ _ hab ↦ e.map_rel_iff.mpr hab)⟩

/-- Order isomorphisms preserve and reflect `List.IsKHeapable`. -/
theorem isKHeapable_map_orderIso {α β : Type*} [LE α] [LE β] {k : ℕ} (e : α ≃o β)
    (X : List α) : IsKHeapable k (X.map e) ↔ IsKHeapable k X :=
  isKHeapable_map_orderEmbedding e.toOrderEmbedding X

end Relabeling
end KHeapableProperties

section HeapTreeWitnesses

theorem isPrefixClosedTree_pair_nil_zero_nat :
    IsPrefixClosedTree ({[], [0]} : Finset (List ℕ)) :=
  isPrefixClosedTree_pair_nil_singleton (0 : ℕ)

theorem not_isPrefixClosedTree_singleton_zero_nat :
    ¬ IsPrefixClosedTree ({[0]} : Finset (List ℕ)) :=
  not_isPrefixClosedTree_singleton_cons (0 : ℕ) []

theorem isKAryTree_empty (k : ℕ) : IsKAryTree k ∅ :=
  fun _ _ _ hy ↦ absurd hy (Finset.notMem_empty _)

theorem isKAryTree_singleton_nil (k : ℕ) : IsKAryTree k {[]} := fun _ _ hxy hy ↦ by
  rw [Finset.mem_singleton] at hy ⊢; subst hy; simpa using prefixPartialOrder_length_le hxy

theorem isKAryTree_pair_nil_zero {k : ℕ} (hk : 0 < k) :
    IsKAryTree k {[], [(⟨0, hk⟩ : Fin k)]} := by
  rw [isKAryTree_iff_isPrefixClosedTree_and_sibling]
  refine ⟨isPrefixClosedTree_pair_nil_singleton (⟨0, hk⟩ : Fin k), fun z a b hab hb ↦ ?_⟩
  rcases Finset.mem_insert.mp hb with hnil | hsing
  · exact absurd hnil (append_ne_nil_of_right_ne_nil z (cons_ne_nil b []))
  · rw [Finset.mem_singleton] at hsing
    have hz : z = [] := length_eq_zero_iff.mp (by
      have hlen := congrArg length hsing; simp only [length_append, length_singleton] at hlen
      omega)
    subst hz; simp only [nil_append, cons.injEq, and_true] at hsing
    have hab0 : a.val < b.val := hab; simp only [hsing] at hab0; omega

theorem isKAryTree_two_pair_nil_zero : IsKAryTree 2 {[], [(0 : Fin 2)]} :=
  isKAryTree_pair_nil_zero (k := 2) (by decide)

theorem isPrefixClosedTree_pair_nil_one :
    IsPrefixClosedTree ({[], [(1 : Fin 2)]} : Finset (List (Fin 2))) :=
  isPrefixClosedTree_pair_nil_singleton (1 : Fin 2)

/-- Negative witness: `{[], [1]}` is not a `2`-ary tree because `[0]` is missing. -/
theorem not_isKAryTree_pair_nil_one :
    ¬ IsKAryTree 2 ({[], [(1 : Fin 2)]} : Finset (List (Fin 2))) := fun h ↦ by
  have h0 : [(0 : Fin 2)] ∈ ({[], [(1 : Fin 2)]} : Finset (List (Fin 2))) :=
    h.mem_of_snoc_lt (z := []) (by decide : (0 : Fin 2) < 1)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self [(1 : Fin 2)]))
  simp at h0

private theorem isKAryMinHeap_two_witness :
    IsKAryMinHeap 2 ({[], [(0 : Fin 2)], [(1 : Fin 2)]} : Finset (List (Fin 2)))
      (fun x ↦ match x with | [] => (2 : ℕ) | [(0 : Fin 2)] => 4 | _ => 3) := by
  intro x y hx hy hxy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | decide | (exfalso; revert hxy; decide)

private theorem not_isKAryMinHeap_two_witness :
    ¬ IsKAryMinHeap 2 ({[], [(0 : Fin 2)]} : Finset (List (Fin 2)))
      (fun x ↦ if x = [] then (5 : ℕ) else 2) := fun h ↦ by
  have hle := h (Finset.mem_insert_self [] _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self [(0 : Fin 2)])) nil_prefix
  simp at hle

theorem isKHeapable_one_one_two : IsKHeapable 1 ([1, 2] : List ℕ) :=
  isKHeapable_one_iff_pairwise.mpr (by decide)

theorem not_isKHeapable_zero_one_two : ¬ IsKHeapable 0 ([1, 2] : List ℕ) := by
  rw [isKHeapable_zero_iff]; decide

/-- Positive witness separating `k = 2` from `k = 1`: `[2, 4, 3]` is `2`-heapable. -/
theorem isKHeapable_two_two_four_three : IsKHeapable 2 ([2, 4, 3] : List ℕ) := by
  let w : KHeapParentMap 2 3 :=
    { parentOf := fun i ↦ if _ : i.val = 0 then none else some (0, ⟨i.val - 1, by omega⟩) }
  refine ⟨w, fun i ↦ ?_, fun i p c h ↦ ?_, fun i j ⟨p, c⟩ hi hj ↦ ?_⟩
  · by_cases hi : i.val = 0 <;> simp [w, hi]
  · by_cases hi : i.val = 0
    · simp [w, hi] at h
    · simp only [w, hi, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rcases i with ⟨i, hi'⟩; dsimp only at hi ⊢
      have hi3 : i < 3 := hi'; have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl <;> simp
  · by_cases hi0 : i.val = 0
    · simp [w, hi0] at hi
    · by_cases hj0 : j.val = 0
      · simp [w, hj0] at hj
      · simp only [w, hi0, hj0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hi hj
        have h1 := congrArg Fin.val hi.2; have h2 := congrArg Fin.val hj.2
        dsimp at h1 h2; exact Fin.ext (by omega)

theorem not_isKHeapable_one_two_four_three : ¬ IsKHeapable 1 ([2, 4, 3] : List ℕ) := by
  rw [isKHeapable_one_iff_pairwise]; decide

theorem not_isKHeapable_two_three_two_one : ¬ IsKHeapable 2 ([3, 2, 1] : List ℕ) := fun h ↦ by
  have hle := h.head_le 2 (by simp); omega

/-- Root minimality is insufficient for `2`-heapability: `[1, 5, 4, 3]` is not `2`-heapable. -/
theorem not_isKHeapable_two_one_five_four_three :
    ¬ IsKHeapable 2 ([1, 5, 4, 3] : List ℕ) := by
  rintro ⟨w, hw⟩
  obtain ⟨p₁, c₁, hp₁, hlt₁, _⟩ :=
    hw.exists_parent_of_pos (i := ⟨1, by decide⟩) (by decide)
  obtain ⟨p₂, c₂, hp₂, hlt₂, hle₂⟩ :=
    hw.exists_parent_of_pos (i := ⟨2, by decide⟩) (by decide)
  obtain ⟨p₃, c₃, hp₃, hlt₃, hle₃⟩ :=
    hw.exists_parent_of_pos (i := ⟨3, by decide⟩) (by decide)
  have hp₁0 : p₁ = 0 := Fin.ext (by simp at hlt₁ ⊢; omega)
  have hp₂0 : p₂ = 0 := match p₂ with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => by simp at hle₂ | ⟨_ + 2, _⟩ => by simp at hlt₂
  have hp₃0 : p₃ = 0 := match p₃ with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => by simp at hle₃
    | ⟨2, _⟩ => by simp at hle₃ | ⟨_ + 3, _⟩ => by simp at hlt₃
  subst hp₁0 hp₂0 hp₃0
  have h12 : c₁ ≠ c₂ := fun h ↦ by subst h; cases hw.inj_of_some hp₁ hp₂
  have h13 : c₁ ≠ c₃ := fun h ↦ by subst h; cases hw.inj_of_some hp₁ hp₃
  have h23 : c₂ ≠ c₃ := fun h ↦ by subst h; cases hw.inj_of_some hp₂ hp₃
  omega

end HeapTreeWitnesses

end PaperLib.List
