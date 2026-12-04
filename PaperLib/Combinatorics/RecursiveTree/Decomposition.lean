module

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
public import PaperLib.Combinatorics.RecursiveTree.LeafRank
public import PaperLib.Combinatorics.RecursiveTree.OrderedForest
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Subtree Lookup, Root-Child Splitting, and Uniform PORT Probability

Extends `OrderedTree`, `PlaneOrientedRecursiveTree`, and `Nat` with label-based subtree lookup,
vertex rank, path-type checking, the root-child splitting bijection for PORTs, the uniform PORT
probability distribution, and odd double-factorial / central-binomial arithmetic.

## Main declarations

- `OrderedTree.subtreeAt?`, `OrderedTree.subtreeAt?_def`, `OrderedTree.subtreeAt?_label`,
  `OrderedTree.isSome_subtreeAt?_iff_mem_preOrderLabels`,
  `OrderedTree.subtreeAt?_eq_some_iff_of_isDistinctLabels`,
  `OrderedTree.subtreeAt?_map_of_injOn`, `OrderedTree.subtreeAt?_map_of_injective`
- `OrderedTree.rankAt`, `OrderedTree.rankAt_def`, `OrderedTree.rankAt_label`,
  `OrderedTree.rankAt_of_mem_subtrees`, `OrderedTree.rankAt_map_of_injective`,
  `OrderedTree.isPathTypeAt`, `OrderedTree.isPathTypeAt_def`, `OrderedTree.isPathTypeAt_label`,
  `OrderedTree.isPathTypeAt_eq_true_iff_of_isDistinctLabels`,
  `OrderedTree.isPathTypeAt_map_of_injective`
- `PlaneOrientedRecursiveTree.card_filter_rankAt_eq`,
  `PlaneOrientedRecursiveTree.card_filter_le_rankAt`,
  `PlaneOrientedRecursiveTree.card_filter_isPathTypeAt_rankAt_eq`
- `PlaneOrientedRecursiveTree.RootSplit`, `PlaneOrientedRecursiveTree.rootSplitEquiv`,
  `PlaneOrientedRecursiveTree.rank_rootSplitEquiv_zero`,
  `PlaneOrientedRecursiveTree.rank_rootSplitEquiv_of_pos`,
  `PlaneOrientedRecursiveTree.isPathType_iff_rootSplitEquiv`,
  `PlaneOrientedRecursiveTree.rankAt_rootSplitEquiv`,
  `PlaneOrientedRecursiveTree.isPathTypeAt_rootSplitEquiv`,
  `PlaneOrientedRecursiveTree.card_planeOrientedRecursiveTree_succ_eq_sum_posCompositions`
- `PlaneOrientedRecursiveTree.uniformPMF`, `PlaneOrientedRecursiveTree.uniformPMF_apply`,
  `PlaneOrientedRecursiveTree.uniformPMF_toMeasure_apply`,
  `PlaneOrientedRecursiveTree.uniformPMF_toMeasure_finset`
- `Nat.doubleFactorial_two_mul_add_one_mul`, `Nat.doubleFactorial_two_mul_sub_one_mul`,
  `Nat.doubleFactorial_two_mul_add_one_eq_mul`,
  `Nat.doubleFactorial_two_mul_sub_one_mul_two_pow`,
  `Nat.cast_doubleFactorial_two_mul_sub_one_eq_centralBinom`
- `PlaneOrientedRecursiveTree.exists_rootSplit_witness`,
  `PlaneOrientedRecursiveTree.exists_uniformPMF_witness`,
  `OrderedTree.exists_rankAt_isPathTypeAt_witness`
-/

@[expose] public section

open scoped Nat ENNReal

/-! ### 1. Label-Based Subtree Lookup, Vertex Rank, and Path-Type Check -/

namespace OrderedTree

/-- In an ordered tree with distinct labels, subtrees in `t.subtrees` are uniquely determined by
their root labels. -/
theorem eq_of_mem_subtrees_of_label_eq {α : Type*} {t s₁ s₂ : OrderedTree α}
    (ht : t.IsDistinctLabels) (hs₁ : s₁ ∈ t.subtrees) (hs₂ : s₂ ∈ t.subtrees)
    (hlab : s₁.label = s₂.label) : s₁ = s₂ := by
  have hmap_nodup : (t.subtrees.map label).Nodup := by
    rw [map_label_subtrees]
    exact ht
  have hsub_nodup : t.subtrees.Nodup := hmap_nodup.of_map label
  exact (List.nodup_map_iff_inj_on hsub_nodup).mp hmap_nodup _ hs₁ _ hs₂ hlab

section Lookup

variable {α β : Type*} [DecidableEq α]

mutual
  /-- Label-based subtree lookup: returns the first subtree in depth-first pre-order of `t`
  whose root label equals `v`, or `none` if `v` does not occur in `t`. -/
  def subtreeAt? : OrderedTree α → α → Option (OrderedTree α)
    | .node l cs, v => if l = v then some (.node l cs) else subtreeAtList? cs v

  /-- Auxiliary label-based subtree lookup across a list of child subtrees. -/
  def subtreeAtList? : List (OrderedTree α) → α → Option (OrderedTree α)
    | [], _ => none
    | c :: cs, v => (subtreeAt? c v).or (subtreeAtList? cs v)
end

private theorem subtreeAtList?_eq_findSome? (v : α) :
    ∀ cs : List (OrderedTree α), subtreeAtList? cs v = cs.findSome? (·.subtreeAt? v)
  | [] => rfl
  | c :: cs => by
    simp only [subtreeAtList?, List.findSome?_cons, subtreeAtList?_eq_findSome? v cs]
    cases c.subtreeAt? v <;> rfl

/-- Recursive unfolding of `OrderedTree.subtreeAt?` at a node `node l cs`. -/
@[simp, grind =]
theorem subtreeAt?_node (l : α) (cs : List (OrderedTree α)) (v : α) :
    (node l cs).subtreeAt? v =
      if l = v then some (node l cs) else cs.findSome? (·.subtreeAt? v) := by
  rw [subtreeAt?, subtreeAtList?_eq_findSome?]

/-- Definitional characterization of `OrderedTree.subtreeAt?` in terms of `t.label` and
`t.children`. -/
theorem subtreeAt?_def (t : OrderedTree α) (v : α) :
    t.subtreeAt? v =
      if t.label = v then some t else t.children.findSome? (·.subtreeAt? v) := by
  cases t; exact subtreeAt?_node _ _ v

/-- Looking up `t` at its own root label always returns `some t`. -/
@[simp, grind =]
theorem subtreeAt?_label (t : OrderedTree α) : t.subtreeAt? t.label = some t := by
  rw [subtreeAt?_def, ite_eq_left rfl]

/-- A single-vertex leaf `node l []` matches only its own root label `l`. -/
@[grind =]
theorem subtreeAt?_leaf (l v : α) :
    (node l []).subtreeAt? v = if l = v then some (node l []) else none := by
  simp [subtreeAt?_node]

private theorem findSome?_eq_some_iff {γ δ : Type*} {f : γ → Option δ} {b : δ} :
    ∀ {l : List γ}, l.findSome? f = some b → ∃ x ∈ l, f x = some b
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some b' => rw [hx] at h; exact ⟨x, List.mem_cons_self, hx ▸ h⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hfy⟩ := findSome?_eq_some_iff h
      exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩

private theorem isSome_findSome?_iff {γ δ : Type*} {f : γ → Option δ} :
    ∀ {l : List γ}, (l.findSome? f).isSome ↔ ∃ x ∈ l, (f x).isSome
  | [] => by simp
  | x :: xs => by
    simp only [List.findSome?_cons, List.mem_cons, exists_eq_or_imp]
    cases hx : f x with
    | some _ => simp
    | none => simp [isSome_findSome?_iff]

private theorem findSome?_map_option {γ δ ε : Type*} (f : γ → Option δ) (g : δ → ε) :
    ∀ l : List γ, l.findSome? (fun x ↦ (f x).map g) = (l.findSome? f).map g
  | [] => rfl
  | x :: xs => by
    simp only [List.findSome?_cons]
    cases f x <;> simp [findSome?_map_option f g xs]

private theorem findSome?_congr {γ δ : Type*} {f g : γ → Option δ} :
    ∀ {l : List γ}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.findSome?_cons, h x List.mem_cons_self,
      findSome?_congr fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

/-- Any tree `s` returned by `t.subtreeAt? v` is a subtree of `t` with root label `v`. -/
theorem mem_subtrees_and_label_of_subtreeAt?_eq_some {t s : OrderedTree α} {v : α}
    (h : t.subtreeAt? v = some s) : s ∈ t.subtrees ∧ s.label = v := by
  induction t with
  | node l cs ih =>
    rw [subtreeAt?_node] at h
    split_ifs at h with hlv
    · rcases Option.some.inj h with rfl
      exact ⟨self_mem_subtrees _, hlv⟩
    · obtain ⟨c, hc, hcs⟩ := findSome?_eq_some_iff h
      obtain ⟨hsub, hlab⟩ := ih c hc hcs
      exact ⟨mem_subtrees_node.mpr (Or.inr ⟨c, hc, hsub⟩), hlab⟩

/-- `t.subtreeAt? v` succeeds (`isSome`) if and only if `v` occurs in `t.preOrderLabels`. -/
theorem isSome_subtreeAt?_iff_mem_preOrderLabels (t : OrderedTree α) (v : α) :
    (t.subtreeAt? v).isSome ↔ v ∈ t.preOrderLabels := by
  induction t with
  | node l cs ih =>
    rw [subtreeAt?_node, mem_preOrderLabels_node_iff]
    by_cases hlv : l = v
    · simp [hlv]
    · simp only [hlv, ↓reduceIte, isSome_findSome?_iff, Ne.symm hlv, false_or]
      exact exists_congr fun c ↦ and_congr_right (ih c)

/-- `t.subtreeAt? v = none` if and only if `v` does not occur in `t.preOrderLabels`. -/
theorem subtreeAt?_eq_none_iff_notMem_preOrderLabels (t : OrderedTree α) (v : α) :
    t.subtreeAt? v = none ↔ v ∉ t.preOrderLabels := by
  rw [← Option.not_isSome_iff_eq_none, isSome_subtreeAt?_iff_mem_preOrderLabels]

/-- Exact characterization of `t.subtreeAt? v = some s` when `t` has distinct labels:
`t.subtreeAt? v = some s ↔ s ∈ t.subtrees ∧ s.label = v`. -/
theorem subtreeAt?_eq_some_iff_of_isDistinctLabels {t s : OrderedTree α} (ht : t.IsDistinctLabels)
    (v : α) : t.subtreeAt? v = some s ↔ s ∈ t.subtrees ∧ s.label = v := by
  constructor
  · exact mem_subtrees_and_label_of_subtreeAt?_eq_some
  · rintro ⟨hs, rfl⟩
    have hv : s.label ∈ t.preOrderLabels := by
      rw [← map_label_subtrees]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp
      ((isSome_subtreeAt?_iff_mem_preOrderLabels t s.label).mpr hv)
    obtain ⟨hs'_mem, hs'_lab⟩ := mem_subtrees_and_label_of_subtreeAt?_eq_some hs'
    rwa [eq_of_mem_subtrees_of_label_eq ht hs'_mem hs hs'_lab] at hs'

/-- Relabeling commutes with `subtreeAt?` whenever `f` separates `v` from all other labels in
`t.preOrderLabels`. -/
theorem subtreeAt?_map_of_injOn [DecidableEq β] {f : α → β} {t : OrderedTree α} {v : α}
    (hf : ∀ x ∈ t.preOrderLabels, f x = f v → x = v) :
    (t.map f).subtreeAt? (f v) = (t.subtreeAt? v).map (map f) := by
  induction t with
  | node l cs ih =>
    rw [map_node, subtreeAt?_node, subtreeAt?_node]
    by_cases hlv : l = v
    · subst hlv; simp [map_node]
    · have hfl : f l ≠ f v := fun hEq ↦ hlv (hf l (label_mem_preOrderLabels _) hEq)
      simp only [hfl, ↓reduceIte, hlv, List.findSome?_map, ← findSome?_map_option]
      exact findSome?_congr fun c hc ↦
        ih c hc fun x hx ↦ hf x (mem_preOrderLabels_of_mem_children hc hx)

/-- Relabeling by any injective map `f` commutes with `subtreeAt?`. -/
theorem subtreeAt?_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (t : OrderedTree α) (v : α) :
    (t.map f).subtreeAt? (f v) = (t.subtreeAt? v).map (map f) :=
  subtreeAt?_map_of_injOn fun _ _ hEq ↦ hf hEq

/-- Leaf-distance rank of the subtree rooted at the first occurrence of label `v` in `t`,
defaulting to `0` when `v ∉ t.preOrderLabels`. -/
def rankAt (t : OrderedTree α) (v : α) : ℕ :=
  ((t.subtreeAt? v).map rank).getD 0

/-- Definitional characterization of `OrderedTree.rankAt`. -/
theorem rankAt_def (t : OrderedTree α) (v : α) :
    t.rankAt v = ((t.subtreeAt? v).map rank).getD 0 :=
  rfl

/-- Evaluating `t.rankAt` at `t.label` recovers `t.rank`. -/
@[simp, grind =]
theorem rankAt_label (t : OrderedTree α) : t.rankAt t.label = t.rank := by
  simp [rankAt_def]

/-- If `t.subtreeAt? v = some s`, then `t.rankAt v = s.rank`. -/
theorem rankAt_eq_of_subtreeAt?_eq_some {t s : OrderedTree α} {v : α}
    (h : t.subtreeAt? v = some s) : t.rankAt v = s.rank := by
  simp [rankAt_def, h]

/-- In a distinct-label tree `t`, `t.rankAt s.label = s.rank` for every subtree `s ∈ t.subtrees`.
-/
theorem rankAt_of_mem_subtrees {t s : OrderedTree α} (ht : t.IsDistinctLabels)
    (hs : s ∈ t.subtrees) : t.rankAt s.label = s.rank :=
  rankAt_eq_of_subtreeAt?_eq_some ((subtreeAt?_eq_some_iff_of_isDistinctLabels ht s.label).mpr
    ⟨hs, rfl⟩)

/-- Outside `t.preOrderLabels`, `t.rankAt v` defaults to `0`. -/
theorem rankAt_eq_zero_of_notMem_preOrderLabels {t : OrderedTree α} {v : α}
    (hv : v ∉ t.preOrderLabels) : t.rankAt v = 0 := by
  rw [rankAt_def, (subtreeAt?_eq_none_iff_notMem_preOrderLabels t v).mpr hv]; rfl

/-- Relabeling invariance for `rankAt` under maps separating `v` from all other labels of `t`. -/
theorem rankAt_map_of_injOn [DecidableEq β] {f : α → β} {t : OrderedTree α} {v : α}
    (hf : ∀ x ∈ t.preOrderLabels, f x = f v → x = v) :
    (t.map f).rankAt (f v) = t.rankAt v := by
  rw [rankAt_def, subtreeAt?_map_of_injOn hf, rankAt_def]
  cases t.subtreeAt? v <;> simp [rank_map]

/-- Relabeling invariance for `rankAt` under injective maps. -/
theorem rankAt_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (t : OrderedTree α) (v : α) : (t.map f).rankAt (f v) = t.rankAt v :=
  rankAt_map_of_injOn fun _ _ hEq ↦ hf hEq

/-- Boolean check whether the subtree rooted at the first occurrence of label `v` in `t` is
path-type (unary chain), returning `false` if `v ∉ t.preOrderLabels`. -/
def isPathTypeAt (t : OrderedTree α) (v : α) : Bool :=
  ((t.subtreeAt? v).map isPathTypeBool).getD false

/-- Definitional characterization of `OrderedTree.isPathTypeAt`. -/
theorem isPathTypeAt_def (t : OrderedTree α) (v : α) :
    t.isPathTypeAt v = ((t.subtreeAt? v).map isPathTypeBool).getD false :=
  rfl

/-- Evaluating `t.isPathTypeAt` at `t.label` recovers `t.isPathTypeBool`. -/
@[simp, grind =]
theorem isPathTypeAt_label (t : OrderedTree α) : t.isPathTypeAt t.label = t.isPathTypeBool := by
  simp [isPathTypeAt_def]

/-- If `t.subtreeAt? v = some s`, then `t.isPathTypeAt v = s.isPathTypeBool`. -/
theorem isPathTypeAt_eq_of_subtreeAt?_eq_some {t s : OrderedTree α} {v : α}
    (h : t.subtreeAt? v = some s) : t.isPathTypeAt v = s.isPathTypeBool := by
  simp [isPathTypeAt_def, h]

/-- In a distinct-label tree `t`, `t.isPathTypeAt s.label = s.isPathTypeBool` for every
`s ∈ t.subtrees`. -/
theorem isPathTypeAt_eq_isPathTypeBool_of_mem_subtrees {t s : OrderedTree α}
    (ht : t.IsDistinctLabels) (hs : s ∈ t.subtrees) :
    t.isPathTypeAt s.label = s.isPathTypeBool :=
  isPathTypeAt_eq_of_subtreeAt?_eq_some
    ((subtreeAt?_eq_some_iff_of_isDistinctLabels ht s.label).mpr ⟨hs, rfl⟩)

/-- In a distinct-label tree `t`, `t.isPathTypeAt v = true` iff `v` is the root label of some
path-type subtree `s ∈ t.subtrees`. -/
theorem isPathTypeAt_eq_true_iff_of_isDistinctLabels {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (v : α) : t.isPathTypeAt v = true ↔ ∃ s ∈ t.subtrees, s.label = v ∧ s.IsPathType := by
  rw [isPathTypeAt_def]
  cases h : t.subtreeAt? v with
  | none =>
    simp only [Option.map_none, Option.getD_none, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    intro s hs hlab _
    have hsome := (subtreeAt?_eq_some_iff_of_isDistinctLabels ht v).mpr ⟨hs, hlab⟩
    rw [h] at hsome; cases hsome
  | some s =>
    obtain ⟨hs, hlab⟩ := (subtreeAt?_eq_some_iff_of_isDistinctLabels ht v).mp h
    simp only [Option.map_some, Option.getD_some, isPathTypeBool_eq_true_iff]
    refine ⟨fun hp ↦ ⟨s, hs, hlab, hp⟩, ?_⟩
    rintro ⟨s', hs', hlab', hp'⟩
    exact eq_of_mem_subtrees_of_label_eq ht hs hs' (hlab.trans hlab'.symm) ▸ hp'

/-- In a distinct-label tree `t`, `t.isPathTypeAt s.label = true ↔ s.IsPathType` for every
`s ∈ t.subtrees`. -/
theorem isPathTypeAt_eq_true_of_mem_subtrees {t s : OrderedTree α} (ht : t.IsDistinctLabels)
    (hs : s ∈ t.subtrees) : t.isPathTypeAt s.label = true ↔ s.IsPathType := by
  rw [isPathTypeAt_eq_isPathTypeBool_of_mem_subtrees ht hs, isPathTypeBool_eq_true_iff]

/-- Outside `t.preOrderLabels`, `t.isPathTypeAt v = false`. -/
theorem isPathTypeAt_eq_false_of_notMem_preOrderLabels {t : OrderedTree α} {v : α}
    (hv : v ∉ t.preOrderLabels) : t.isPathTypeAt v = false := by
  rw [isPathTypeAt_def, (subtreeAt?_eq_none_iff_notMem_preOrderLabels t v).mpr hv]; rfl

/-- Relabeling invariance for `isPathTypeAt` under maps separating `v` from all other labels of
`t`. -/
theorem isPathTypeAt_map_of_injOn [DecidableEq β] {f : α → β} {t : OrderedTree α} {v : α}
    (hf : ∀ x ∈ t.preOrderLabels, f x = f v → x = v) :
    (t.map f).isPathTypeAt (f v) = t.isPathTypeAt v := by
  rw [isPathTypeAt_def, subtreeAt?_map_of_injOn hf, isPathTypeAt_def]
  cases t.subtreeAt? v <;> simp [isPathTypeBool_map]

/-- Relabeling invariance for `isPathTypeAt` under injective maps. -/
theorem isPathTypeAt_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (t : OrderedTree α) (v : α) : (t.map f).isPathTypeAt (f v) = t.isPathTypeAt v :=
  isPathTypeAt_map_of_injOn fun _ _ hEq ↦ hf hEq

/-- In any distinct-label tree `t`, counting vertices `v ∈ t.vertexFinset` where the subtree at
`v` satisfies a boolean predicate `p` coincides with `t.subtrees.countP p`. -/
theorem card_filter_vertexFinset_eq_countP_subtrees {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (p : OrderedTree α → Bool) :
    (t.vertexFinset.filter (fun v ↦ ((t.subtreeAt? v).map p).getD false = true)).card =
      t.subtrees.countP p := by
  have hmap_nodup : (t.subtrees.map label).Nodup := by rw [map_label_subtrees]; exact ht
  have hsub_nodup : t.subtrees.Nodup := hmap_nodup.of_map label
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hsub_nodup.filter p)]
  refine Finset.card_bij (fun v _ ↦ (t.subtreeAt? v).getD t) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter, mem_vertexFinset_iff, ← isSome_subtreeAt?_iff_mem_preOrderLabels] at hv
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hv.1
    obtain ⟨hsmem, _⟩ := (subtreeAt?_eq_some_iff_of_isDistinctLabels ht v).mp hs
    rw [hs, Option.getD_some, List.mem_toFinset, List.mem_filter]
    exact ⟨hsmem, by simpa [hs] using hv.2⟩
  · intro v₁ hv₁ v₂ hv₂ hEq
    rw [Finset.mem_filter, mem_vertexFinset_iff,
      ← isSome_subtreeAt?_iff_mem_preOrderLabels] at hv₁ hv₂
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hv₁.1
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hv₂.1
    obtain ⟨_, hlab₁⟩ := (subtreeAt?_eq_some_iff_of_isDistinctLabels ht v₁).mp hs₁
    obtain ⟨_, hlab₂⟩ := (subtreeAt?_eq_some_iff_of_isDistinctLabels ht v₂).mp hs₂
    have hsEq : s₁ = s₂ := by simpa [hs₁, hs₂] using hEq
    exact hlab₁.symm.trans (hsEq ▸ hlab₂)
  · intro s hs
    rw [List.mem_toFinset, List.mem_filter] at hs
    have hlookup := (subtreeAt?_eq_some_iff_of_isDistinctLabels ht s.label).mpr ⟨hs.1, rfl⟩
    refine ⟨s.label, Finset.mem_filter.mpr ⟨mem_vertexFinset_iff.mpr ?_, ?_⟩, ?_⟩
    · rw [← map_label_subtrees]; exact List.mem_map.mpr ⟨s, hs.1, rfl⟩
    · simp [hlookup, hs.2]
    · simp [hlookup]

end Lookup

end OrderedTree

namespace PlaneOrientedRecursiveTree

section VertexStatisticsBridge

/-- The vertex finset of any PORT on `n` vertices equals `Finset.Icc 1 n`. -/
@[simp, grind =]
theorem vertexFinset_eq_Icc {n : ℕ} (T : PlaneOrientedRecursiveTree n) :
    T.val.vertexFinset = Finset.Icc 1 n := by
  ext v
  rw [OrderedTree.mem_vertexFinset_iff, T.isPORT.mem_preOrderLabels_iff, Finset.mem_Icc]

private theorem card_filter_Icc_of_subtree_pred {n : ℕ} (T : PlaneOrientedRecursiveTree n)
    (q : ℕ → Prop) [DecidablePred q] (p : OrderedTree ℕ → Bool)
    (hq : ∀ v ∈ T.val.preOrderLabels, q v ↔
      ((T.val.subtreeAt? v).map p).getD false = true) :
    ((Finset.Icc 1 n).filter q).card = T.val.subtrees.countP p := by
  rw [← T.vertexFinset_eq_Icc,
    ← OrderedTree.card_filter_vertexFinset_eq_countP_subtrees T.isPORT.nodup_preOrderLabels p]
  congr 1; ext v
  simp only [Finset.mem_filter, OrderedTree.mem_vertexFinset_iff, and_congr_right_iff]
  exact hq v

/-- The number of vertices `v ∈ Finset.Icc 1 n` whose subtree in `T` has leaf-distance rank `k`
equals `T.val.rankSubtreeCount k`. -/
theorem card_filter_rankAt_eq {n : ℕ} (T : PlaneOrientedRecursiveTree n) (k : ℕ) :
    ((Finset.Icc 1 n).filter (fun v ↦ T.val.rankAt v = k)).card =
      T.val.rankSubtreeCount k := by
  rw [OrderedTree.rankSubtreeCount_def]
  refine card_filter_Icc_of_subtree_pred T _ _ fun v hv ↦ ?_
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
    ((OrderedTree.isSome_subtreeAt?_iff_mem_preOrderLabels T.val v).mpr hv)
  simp [hs, OrderedTree.rankAt_eq_of_subtreeAt?_eq_some hs]

/-- The number of vertices `v ∈ Finset.Icc 1 n` whose subtree in `T` has leaf-distance rank at
least `k` equals `T.val.geRankSubtreeCount k`. -/
theorem card_filter_le_rankAt {n : ℕ} (T : PlaneOrientedRecursiveTree n) (k : ℕ) :
    ((Finset.Icc 1 n).filter (fun v ↦ k ≤ T.val.rankAt v)).card =
      T.val.geRankSubtreeCount k := by
  rw [OrderedTree.geRankSubtreeCount_def]
  refine card_filter_Icc_of_subtree_pred T _ _ fun v hv ↦ ?_
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
    ((OrderedTree.isSome_subtreeAt?_iff_mem_preOrderLabels T.val v).mpr hv)
  simp [hs, OrderedTree.rankAt_eq_of_subtreeAt?_eq_some hs]

/-- The number of vertices `v ∈ Finset.Icc 1 n` whose subtree in `T` is path-type of rank `k`
equals `T.val.pathTypeCount k`. -/
theorem card_filter_isPathTypeAt_rankAt_eq {n : ℕ} (T : PlaneOrientedRecursiveTree n) (k : ℕ) :
    ((Finset.Icc 1 n).filter (fun v ↦ T.val.isPathTypeAt v ∧ T.val.rankAt v = k)).card =
      T.val.pathTypeCount k := by
  rw [OrderedTree.pathTypeCount_def]
  refine card_filter_Icc_of_subtree_pred T _ _ fun v hv ↦ ?_
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
    ((OrderedTree.isSome_subtreeAt?_iff_mem_preOrderLabels T.val v).mpr hv)
  simp [hs, OrderedTree.isPathTypeAt_eq_of_subtreeAt?_eq_some hs,
    OrderedTree.rankAt_eq_of_subtreeAt?_eq_some hs]

end VertexStatisticsBridge

/-! ### 2. Root-Child Splitting Bijection for PORTs -/

section RootSplit

open PaperLib (OrderedTuplePartition)

/-- Decomposition data of a PORT on `n + 1` vertices at its root `1`:
a positive composition `K ∈ Combinatorics.posCompositions n` of child subtree sizes, a
`PaperLib.OrderedTuplePartition` of `Fin n` (corresponding to `{2, ..., n + 1}` via `+ 2`) into
the child vertex sets, and canonically relabeled child PORTs on `{1, ..., K[i]}`. -/
abbrev RootSplit (n : ℕ) : Type :=
  Σ (K : {K : List ℕ // K ∈ Combinatorics.posCompositions n}),
    OrderedTuplePartition n K.1.length (fun i ↦ K.1[i]) ×
      ((i : Fin K.1.length) → PlaneOrientedRecursiveTree K.1[i])

/-- Every PORT has pairwise distinct pre-order labels. -/
theorem isDistinctLabels_of_isPORT {n : ℕ} (T : PlaneOrientedRecursiveTree n) :
    T.val.IsDistinctLabels :=
  T.isPORT.nodup_preOrderLabels

/-- Every direct child subtree of a PORT has pairwise distinct pre-order labels. -/
theorem isDistinctLabels_child_of_isPORT {n : ℕ} (T : PlaneOrientedRecursiveTree n)
    {c : OrderedTree ℕ} (hc : c ∈ T.val.children) : c.IsDistinctLabels := by
  obtain ⟨l, cs, hval⟩ : ∃ l cs, T.val = OrderedTree.node l cs := by
    cases T.val; exact ⟨_, _, rfl⟩
  have hd : (OrderedTree.node l cs).IsDistinctLabels := by
    rw [← hval]; exact T.isPORT.nodup_preOrderLabels
  rw [OrderedTree.isDistinctLabels_node_iff] at hd
  rw [hval, OrderedTree.children_node] at hc
  exact hd.2.1 c hc

/-- Every vertex label inside a direct child of a PORT on `n + 1` vertices lies in
`{2, ..., n + 1}`. -/
theorem mem_preOrderLabels_child_bounds {n : ℕ}
    (T : PlaneOrientedRecursiveTree (n + 1)) {c : OrderedTree ℕ}
    (hc : c ∈ T.val.children) {x : ℕ} (hx : x ∈ c.preOrderLabels) :
    2 ≤ x ∧ x ≤ n + 1 := by
  have h1 : 1 < x := by
    have hlt := OrderedTree.label_lt_of_isHeapOrdered_mem_child T.isHeapOrdered hc x hx
    rwa [T.label_eq_one] at hlt
  have h2 : x ≤ n + 1 :=
    (T.isPORT.mem_preOrderLabels_iff.mp (OrderedTree.mem_preOrderLabels_of_mem_children hc hx)).2
  omega

/-- The list of direct-child vertex counts of a PORT on `n + 1` vertices belongs to
`Combinatorics.posCompositions n`. -/
theorem mem_posCompositions_children_nodeCount {n : ℕ}
    (T : PlaneOrientedRecursiveTree (n + 1)) :
    T.val.children.map OrderedTree.nodeCount ∈ Combinatorics.posCompositions n := by
  rw [Combinatorics.mem_posCompositions_iff]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rcases List.mem_map.mp hk with ⟨c, _, rfl⟩; exact c.one_le_nodeCount
  · have hnc := T.nodeCount_eq
    obtain ⟨l, cs, hval⟩ : ∃ l cs, T.val = OrderedTree.node l cs := by
      cases T.val; exact ⟨_, _, rfl⟩
    rw [hval, OrderedTree.nodeCount_node] at hnc
    simp only [hval, OrderedTree.children_node]; omega

/-- Forward child-size list in `Combinatorics.posCompositions n` extracted from a PORT on `n + 1`
vertices. -/
def splitSizes {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1)) :
    {K : List ℕ // K ∈ Combinatorics.posCompositions n} :=
  ⟨T.val.children.map OrderedTree.nodeCount, mem_posCompositions_children_nodeCount T⟩

@[simp, grind =]
theorem val_splitSizes {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1)) :
    (splitSizes T).1 = T.val.children.map OrderedTree.nodeCount :=
  rfl

/-- Forward ordered tuple partition of `Fin n` induced by the vertex sets of the direct child
subtrees of `T : PlaneOrientedRecursiveTree (n + 1)`. -/
def splitPartition {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1)) :
    OrderedTuplePartition n (splitSizes T).1.length (fun i ↦ (splitSizes T).1[i]) where
  parts i := Finset.univ.filter fun j : Fin n ↦
    j.1 + 2 ∈ (T.val.children[i.1]'(by simpa [splitSizes] using i.2)).vertexFinset
  pairwiseDisjoint := by
    intro i₁ i₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      OrderedTree.mem_vertexFinset_iff] at hj₁ hj₂
    have hi₁ : i₁.1 < T.val.children.length := by simpa [splitSizes] using i₁.2
    have hi₂ : i₂.1 < T.val.children.length := by simpa [splitSizes] using i₂.2
    have hne' : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hne
    obtain ⟨l, cs, hval⟩ : ∃ l cs, T.val = OrderedTree.node l cs := by
      cases T.val; exact ⟨_, _, rfl⟩
    have hd : (OrderedTree.node l cs).IsDistinctLabels := by
      rw [← hval]; exact T.isPORT.nodup_preOrderLabels
    rw [OrderedTree.isDistinctLabels_node_iff] at hd
    have hpw := hd.2.2
    have hdisj : List.Disjoint (T.val.children[i₁.1]'hi₁).preOrderLabels
        (T.val.children[i₂.1]'hi₂).preOrderLabels := by
      simp only [hval, OrderedTree.children_node] at hi₁ hi₂ ⊢
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hpw) i₁.1 i₂.1 hi₁ hi₂ hlt
      · exact ((List.pairwise_iff_getElem.mp hpw) i₂.1 i₁.1 hi₂ hi₁ hgt).symm
    exact hdisj hj₁ hj₂
  biUnion_eq_univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      OrderedTree.mem_vertexFinset_iff, iff_true]
    have hmem : j.1 + 2 ∈ T.val.preOrderLabels :=
      T.isPORT.mem_preOrderLabels_iff.mpr ⟨by omega, by omega⟩
    obtain ⟨l, cs, hval⟩ : ∃ l cs, T.val = OrderedTree.node l cs := by
      cases T.val; exact ⟨_, _, rfl⟩
    have hl : l = 1 := by simpa [hval] using T.label_eq_one
    rw [hval, OrderedTree.mem_preOrderLabels_node_iff, hl] at hmem
    rcases hmem with h1 | ⟨c, hc, hxc⟩
    · omega
    · obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hc
      refine ⟨⟨k, by simpa [splitSizes, hval] using hk⟩, ?_⟩
      simpa [hval, hck] using hxc
  card_parts i := by
    let hi : i.1 < T.val.children.length := by simpa [splitSizes] using i.2
    let c := T.val.children[i.1]'hi
    have hc : c ∈ T.val.children := List.getElem_mem hi
    have hcd := isDistinctLabels_child_of_isPORT T hc
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 + 2 ∈ c.vertexFinset).card =
        c.vertexFinset.card := by
      refine Finset.card_bij (fun j _ ↦ j.1 + 2) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ hEq ↦ Fin.ext (by omega)) (fun x hx ↦ ?_)
      have hxb := mem_preOrderLabels_child_bounds T hc (OrderedTree.mem_vertexFinset_iff.mp hx)
      have hx2 : (⟨x - 2, by omega⟩ : Fin n).1 + 2 = x := by dsimp only; omega
      exact ⟨⟨x - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hx2] using hx⟩,
        by omega⟩
    rw [hcard, OrderedTree.card_vertexFinset_of_isDistinctLabels hcd]
    change c.nodeCount = (T.val.children.map OrderedTree.nodeCount)[i.1]'(by
      rw [List.length_map]; exact hi)
    exact (List.getElem_map OrderedTree.nodeCount).symm

@[grind =]
theorem mem_parts_splitPartition {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    (i : Fin (splitSizes T).1.length) (j : Fin n) :
    j ∈ (splitPartition T).parts i ↔
      j.1 + 2 ∈ (T.val.children[i.1]'(by simpa [splitSizes] using i.2)).vertexFinset := by
  change j ∈ Finset.univ.filter (fun j' : Fin n ↦
    j'.1 + 2 ∈ (T.val.children[i.1]'(by simpa [splitSizes] using i.2)).vertexFinset) ↔ _
  simp

/-- Strict order monotonicity of `x ↦ (S.filter (· < x)).card` when `x ∈ S`. -/
theorem card_filter_lt_lt_of_mem {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) :
    (S.filter (· < x)).card < (S.filter (· < y)).card ↔ x < y := by
  constructor
  · intro hlt; by_contra! hyx
    have hsub : S.filter (· < y) ⊆ S.filter (· < x) := fun z hz ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        lt_of_lt_of_le (Finset.mem_filter.mp hz).2 hyx⟩
    exact absurd (Finset.card_le_card hsub) (by omega)
  · intro hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        lt_trans (Finset.mem_filter.mp hz).2 hxy⟩, fun hEq ↦ ?_⟩)
    have hmem : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact Nat.lt_irrefl x hmem.2

/-- Injectivity of `x ↦ (S.filter (· < x)).card + 1` on `S : Finset ℕ`. -/
theorem injOn_card_filter_lt {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hEq : (S.filter (· < x)).card + 1 = (S.filter (· < y)).card + 1) : x = y := by
  have hcard : (S.filter (· < x)).card = (S.filter (· < y)).card := by omega
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd hcard ((card_filter_lt_lt_of_mem hx).mpr hlt).ne
  · rfl
  · exact absurd hcard.symm ((card_filter_lt_lt_of_mem hy).mpr hgt).ne

private theorem card_filter_lt_eq_partOrderIso_symm {n : ℕ}
    (T : PlaneOrientedRecursiveTree (n + 1)) (i : Fin (splitSizes T).1.length)
    {x : ℕ} (hx : x ∈ (T.val.children[i.1]'(by simpa [splitSizes] using i.2)).vertexFinset) :
    let c := T.val.children[i.1]'(by simpa [splitSizes] using i.2)
    have hxb := mem_preOrderLabels_child_bounds T (List.getElem_mem _)
      (OrderedTree.mem_vertexFinset_iff.mp hx)
    let j : Fin n := ⟨x - 2, by omega⟩
    have hj : j ∈ (splitPartition T).parts i := by
      rw [mem_parts_splitPartition]
      simpa [j, show x - 2 + 2 = x by omega] using hx
    (c.vertexFinset.filter (· < x)).card =
      (((splitPartition T).partOrderIso i).symm ⟨j, hj⟩).1 := by
  intro c hxb j hj
  let a := ((splitPartition T).partOrderIso i).symm ⟨j, hj⟩
  have ha_eq : (splitPartition T).sortedPartElem i a = j := by
    have h1 := congrArg Subtype.val (((splitPartition T).partOrderIso i).apply_symm_apply ⟨j, hj⟩)
    rwa [OrderedTuplePartition.coe_partOrderIso] at h1
  have hcard1 : (c.vertexFinset.filter (· < x)).card =
      ((Finset.univ : Finset (Fin (splitSizes T).1[i])).filter (· < a)).card := by
    refine Finset.card_bij (fun y hy ↦
      have hyb := mem_preOrderLabels_child_bounds T (List.getElem_mem _)
        (OrderedTree.mem_vertexFinset_iff.mp (Finset.mem_filter.mp hy).1)
      ((splitPartition T).partOrderIso i).symm ⟨⟨y - 2, by omega⟩, by
        rw [mem_parts_splitPartition]
        simpa [show y - 2 + 2 = y by omega] using (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      have hyb := mem_preOrderLabels_child_bounds T (List.getElem_mem _)
        (OrderedTree.mem_vertexFinset_iff.mp hy.1)
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← ((splitPartition T).partOrderIso i).lt_iff_lt,
        ((splitPartition T).partOrderIso i).apply_symm_apply]
      change (⟨y - 2, by omega⟩ : Fin n) <
        (((splitPartition T).partOrderIso i a : (splitPartition T).parts i) : Fin n)
      rw [OrderedTuplePartition.coe_partOrderIso, ha_eq]
      exact Fin.lt_def.mpr (by dsimp only [j]; omega)
    · intro y₁ hy₁ y₂ hy₂ hEq
      have hy₁b := mem_preOrderLabels_child_bounds T (List.getElem_mem _)
        (OrderedTree.mem_vertexFinset_iff.mp (Finset.mem_filter.mp hy₁).1)
      have hy₂b := mem_preOrderLabels_child_bounds T (List.getElem_mem _)
        (OrderedTree.mem_vertexFinset_iff.mp (Finset.mem_filter.mp hy₂).1)
      have hEq' := congrArg (fun b ↦ (((splitPartition T).partOrderIso i b :
        (splitPartition T).parts i) : Fin n).1) hEq
      simp only [OrderIso.apply_symm_apply] at hEq'
      omega
    · intro b hb
      rw [Finset.mem_filter] at hb
      let j' := (splitPartition T).sortedPartElem i b
      have hj' : j' ∈ (splitPartition T).parts i := (splitPartition T).sortedPartElem_mem_parts i b
      have hzmem : j'.1 + 2 ∈ c.vertexFinset := (mem_parts_splitPartition T i j').mp hj'
      have hzlt : j'.1 + 2 < x := by
        have hlt := ((splitPartition T).sortedPartElem_lt_iff i).mpr hb.2
        rw [ha_eq] at hlt
        change j'.1 < x - 2 at hlt
        omega
      refine ⟨j'.1 + 2, Finset.mem_filter.mpr ⟨hzmem, hzlt⟩,
        ((splitPartition T).partOrderIso i).injective (Subtype.ext ?_)⟩
      rw [((splitPartition T).partOrderIso i).apply_symm_apply]
      have hb_eq : ((splitPartition T).partOrderIso i b : Fin n) = j' :=
        OrderedTuplePartition.coe_partOrderIso _ i b
      exact Fin.ext (by rw [hb_eq]; dsimp only; omega)
  have hcard2 : ((Finset.univ : Finset (Fin (splitSizes T).1[i])).filter (· < a)).card = a.1 := by
    have hIio : (Finset.univ : Finset (Fin (splitSizes T).1[i])).filter (· < a) =
        Finset.Iio a := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rw [hIio, Fin.card_Iio]
  exact hcard1.trans hcard2

/-- Canonically relabeled `i`-th child PORT in `{1, ..., K[i]}` obtained from `splitSizes T`. -/
def splitChild {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    (i : Fin (splitSizes T).1.length) : PlaneOrientedRecursiveTree (splitSizes T).1[i] :=
  let hi : i.1 < T.val.children.length := by simpa [splitSizes] using i.2
  let c := T.val.children[i.1]'hi
  let f : ℕ → ℕ := fun x ↦ (c.vertexFinset.filter (· < x)).card + 1
  have hc : c ∈ T.val.children := List.getElem_mem hi
  have hd : c.IsDistinctLabels := isDistinctLabels_child_of_isPORT T hc
  have hheap : (c.map f).IsHeapOrdered := by
    rw [OrderedTree.isHeapOrdered_map_iff_on]
    · exact T.isHeapOrdered.of_mem_children hc
    · intro x hx _ _
      simp only [f, Nat.add_lt_add_iff_right]
      exact card_filter_lt_lt_of_mem (OrderedTree.mem_vertexFinset_iff.mpr hx)
  have hperm : (c.map f).preOrderLabels.Perm (List.range' 1 (splitSizes T).1[i]) := by
    rw [OrderedTree.preOrderLabels_map]
    have hnodup1 : (c.preOrderLabels.map f).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy hEq ↦ ?_) hd
      exact injOn_card_filter_lt (OrderedTree.mem_vertexFinset_iff.mpr hx)
        (OrderedTree.mem_vertexFinset_iff.mpr hy) hEq
    have hnodup2 : (List.range' 1 (splitSizes T).1[i]).Nodup := List.nodup_range'
    rw [List.perm_ext_iff_of_nodup hnodup1 hnodup2]
    have hsz : (splitSizes T).1[i] = c.nodeCount := by
      change (T.val.children.map OrderedTree.nodeCount)[i.1]'(by
        rw [List.length_map]; exact hi) = c.nodeCount
      exact List.getElem_map OrderedTree.nodeCount
    have hsub_fin : (c.preOrderLabels.map f).toFinset ⊆
        (List.range' 1 (splitSizes T).1[i]).toFinset := by
      intro z hz
      rw [List.mem_toFinset, List.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩
      have hlt : (c.vertexFinset.filter (· < x)).card < c.vertexFinset.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩)
        have hxm : x ∈ c.vertexFinset.filter (· < x) := by
          rw [hEq]; exact OrderedTree.mem_vertexFinset_iff.mpr hx
        exact Nat.lt_irrefl x (Finset.mem_filter.mp hxm).2
      rw [OrderedTree.card_vertexFinset_of_isDistinctLabels hd] at hlt
      rw [List.mem_toFinset, List.mem_range'_1]
      exact ⟨Nat.le_add_left 1 _, by dsimp only [f]; omega⟩
    have hcard_eq : (c.preOrderLabels.map f).toFinset.card =
        (List.range' 1 (splitSizes T).1[i]).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup1, List.toFinset_card_of_nodup hnodup2,
        List.length_map, OrderedTree.length_preOrderLabels, List.length_range', hsz]
    have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
    intro z
    rw [← List.mem_toFinset, ← List.mem_toFinset (l := List.range' 1 _), heq_fin]
  mk (c.map f) ⟨hheap, hperm⟩

@[simp, grind =]
theorem val_splitChild {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    (i : Fin (splitSizes T).1.length) :
    (splitChild T i).val =
      (T.val.children[i.1]'(by simpa [splitSizes] using i.2)).map
        fun x ↦ ((T.val.children[i.1]'(by simpa [splitSizes] using i.2)).vertexFinset.filter
          (· < x)).card + 1 :=
  rfl

/-- Relabeling map from `{1, ..., K[i]}` into `{2, ..., n + 1}` along the `i`-th part of `P`. -/
def splitLiftMap {n : ℕ} {K : {K : List ℕ // K ∈ Combinatorics.posCompositions n}}
    (P : OrderedTuplePartition n K.1.length (fun i ↦ K.1[i])) (i : Fin K.1.length) (x : ℕ) : ℕ :=
  (P.sortedPartElem i ⟨min (x - 1) (K.1[i] - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
      (Nat.sub_lt ((Combinatorics.mem_posCompositions_iff.mp K.2).1 K.1[i]
        (List.getElem_mem i.2)) Nat.zero_lt_one)⟩).1 + 2

private theorem splitLiftMap_apply {n : ℕ}
    {K : {K : List ℕ // K ∈ Combinatorics.posCompositions n}}
    (P : OrderedTuplePartition n K.1.length (fun i ↦ K.1[i])) (i : Fin K.1.length)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ K.1[i]) :
    splitLiftMap P i x = (P.sortedPartElem i ⟨x - 1, by omega⟩).1 + 2 := by
  simp only [splitLiftMap]
  congr 1
  exact congrArg (fun a ↦ (P.sortedPartElem i a).1) (Fin.ext (Nat.min_eq_left (by omega)))

/-- Inverse reconstruction of a PORT on `n + 1` vertices from `RootSplit n`. -/
def splitMerge {n : ℕ} (S : RootSplit n) : PlaneOrientedRecursiveTree (n + 1) :=
  let cs : List (OrderedTree ℕ) := List.ofFn fun i : Fin S.1.1.length ↦
    (S.2.2 i).val.map (splitLiftMap S.2.1 i)
  have hlift : ∀ (i : Fin S.1.1.length) (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ S.1.1[i]),
      splitLiftMap S.2.1 i x = (S.2.1.sortedPartElem i ⟨x - 1, by omega⟩).1 + 2 := by
    intro i x hx1 hx2
    simp only [splitLiftMap]
    congr 1
    exact congrArg (fun a ↦ (S.2.1.sortedPartElem i a).1) (Fin.ext (Nat.min_eq_left (by omega)))
  have hheap : (OrderedTree.node 1 cs).IsHeapOrdered := by
    rw [OrderedTree.isHeapOrdered_node_iff]
    intro c hc
    rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩
    refine ⟨by simp only [OrderedTree.label_map, splitLiftMap]; omega, ?_⟩
    rw [OrderedTree.isHeapOrdered_map_iff_on]
    · exact (S.2.2 i).isHeapOrdered
    · intro x hx y hy
      obtain ⟨hx1, hx2⟩ := (S.2.2 i).isPORT.mem_preOrderLabels_iff.mp hx
      obtain ⟨hy1, hy2⟩ := (S.2.2 i).isPORT.mem_preOrderLabels_iff.mp hy
      rw [hlift i x hx1 hx2, hlift i y hy1 hy2, Nat.add_lt_add_iff_right,
        ← Fin.lt_def, S.2.1.sortedPartElem_lt_iff, Fin.lt_def]
      change x - 1 < y - 1 ↔ x < y; omega
  have hperm : (OrderedTree.node 1 cs).preOrderLabels.Perm (List.range' 1 (n + 1)) := by
    rw [OrderedTree.preOrderLabels_node, List.range'_succ]
    refine List.Perm.cons 1 ?_
    have hflat : (cs.map OrderedTree.preOrderLabels).flatten =
        (List.finRange S.1.1.length).flatMap fun i ↦
          (S.2.2 i).val.preOrderLabels.map (splitLiftMap S.2.1 i) := by
      simp only [cs, List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map, List.map_map]
      congr 1; funext i; exact OrderedTree.preOrderLabels_map _ _
    have hnodup_flat : (cs.map OrderedTree.preOrderLabels).flatten.Nodup := by
      rw [hflat, List.nodup_flatMap]
      refine ⟨fun i _ ↦ List.Nodup.map_on (fun x hx y hy hEq ↦ ?_)
        (S.2.2 i).isPORT.nodup_preOrderLabels, ?_⟩
      · obtain ⟨hx1, hx2⟩ := (S.2.2 i).isPORT.mem_preOrderLabels_iff.mp hx
        obtain ⟨hy1, hy2⟩ := (S.2.2 i).isPORT.mem_preOrderLabels_iff.mp hy
        rw [hlift i x hx1 hx2, hlift i y hy1 hy2] at hEq
        have hElem : S.2.1.sortedPartElem i ⟨x - 1, by omega⟩ =
            S.2.1.sortedPartElem i ⟨y - 1, by omega⟩ := Fin.ext (by omega)
        have hfin := S.2.1.sortedPartElem_injective i hElem
        have hval := congrArg Fin.val hfin
        dsimp only at hval; omega
      · refine (List.nodup_finRange S.1.1.length).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
        intro z hz₁ hz₂
        rcases List.mem_map.mp hz₁ with ⟨x₁, hx₁, rfl⟩
        rcases List.mem_map.mp hz₂ with ⟨x₂, hx₂, hEq⟩
        obtain ⟨hx₁1, hx₁2⟩ := (S.2.2 i₁).isPORT.mem_preOrderLabels_iff.mp hx₁
        obtain ⟨hx₂1, hx₂2⟩ := (S.2.2 i₂).isPORT.mem_preOrderLabels_iff.mp hx₂
        rw [hlift i₁ x₁ hx₁1 hx₁2, hlift i₂ x₂ hx₂1 hx₂2] at hEq
        have hc1 := S.2.1.sortedPartElem_mem_parts i₁ ⟨x₁ - 1, by omega⟩
        have hc2 := S.2.1.sortedPartElem_mem_parts i₂ ⟨x₂ - 1, by omega⟩
        have hElem : S.2.1.sortedPartElem i₁ ⟨x₁ - 1, by omega⟩ =
            S.2.1.sortedPartElem i₂ ⟨x₂ - 1, by omega⟩ := Fin.ext (by omega)
        rw [hElem] at hc1
        exact Finset.disjoint_left.mp (S.2.1.parts_disjoint hne) hc1 hc2
    rw [List.perm_ext_iff_of_nodup hnodup_flat List.nodup_range']
    intro z
    rw [hflat, List.mem_flatMap, List.mem_range'_1]
    constructor
    · rintro ⟨i, _, hz⟩
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := (S.2.2 i).isPORT.mem_preOrderLabels_iff.mp hx
      rw [hlift i x hx1 hx2]; omega
    · rintro ⟨hz1, hz2⟩
      let j : Fin n := ⟨z - 2, by omega⟩
      let i := S.2.1.colorOf j
      have hj : j ∈ S.2.1.parts i := S.2.1.mem_parts_colorOf j
      let a := (S.2.1.partOrderIso i).symm ⟨j, hj⟩
      have ha_eq : S.2.1.sortedPartElem i a = j := by
        have h1 := congrArg Subtype.val ((S.2.1.partOrderIso i).apply_symm_apply ⟨j, hj⟩)
        rwa [OrderedTuplePartition.coe_partOrderIso] at h1
      refine ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨a.1 + 1,
        (S.2.2 i).isPORT.mem_preOrderLabels_iff.mpr ⟨by omega, by omega⟩, ?_⟩⟩
      rw [hlift i (a.1 + 1) (by omega) (by omega)]
      have hfin : (⟨a.1 + 1 - 1, by omega⟩ : Fin S.1.1[i]) = a := Fin.ext (by simp)
      rw [hfin, ha_eq]; dsimp only [j]; omega
  mk (.node 1 cs) ⟨hheap, hperm⟩

@[simp, grind =]
theorem val_splitMerge {n : ℕ} (S : RootSplit n) :
    (splitMerge S).val = OrderedTree.node 1 (List.ofFn fun i : Fin S.1.1.length ↦
      (S.2.2 i).val.map (splitLiftMap S.2.1 i)) :=
  rfl

private theorem splitMerge_splitSizes_partition_sub {n : ℕ}
    (T : PlaneOrientedRecursiveTree (n + 1)) :
    splitMerge ⟨splitSizes T, splitPartition T, splitChild T⟩ = T := by
  apply PlaneOrientedRecursiveTree.ext
  apply OrderedTree.ext
  · simp [T.label_eq_one]
  · rw [val_splitMerge, OrderedTree.children_node]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, val_splitChild]
    dsimp only
    rw [OrderedTree.map_comp]
    conv_rhs => rw [← OrderedTree.map_id T.val.children[i]]
    refine OrderedTree.map_congr fun x hx ↦ ?_
    have hc : T.val.children[i] ∈ T.val.children := List.getElem_mem hi₂
    have hxb := mem_preOrderLabels_child_bounds T hc hx
    let iFin : Fin (splitSizes T).1.length := ⟨i, by simpa using hi₂⟩
    have hsz : (splitSizes T).1[iFin] = (T.val.children[i]).nodeCount := by
      change (T.val.children.map OrderedTree.nodeCount)[i]'(by
        rw [List.length_map]; exact hi₂) = (T.val.children[i]).nodeCount
      exact List.getElem_map OrderedTree.nodeCount
    have hcard_lt : ((T.val.children[i]).vertexFinset.filter (· < x)).card <
        (T.val.children[i]).nodeCount := by
      have hsub : (T.val.children[i]).vertexFinset.filter (· < x) ⊂
          (T.val.children[i]).vertexFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩
        have hxm : x ∈ (T.val.children[i]).vertexFinset.filter (· < x) := by
          rw [hEq]; exact OrderedTree.mem_vertexFinset_iff.mpr hx
        exact Nat.lt_irrefl x (Finset.mem_filter.mp hxm).2
      have hlt := Finset.card_lt_card hsub
      rwa [OrderedTree.card_vertexFinset_of_isDistinctLabels
        (isDistinctLabels_child_of_isPORT T hc)] at hlt
    have hmin : min (((T.val.children[i]).vertexFinset.filter (· < x)).card + 1 - 1)
        ((splitSizes T).1[iFin] - 1) =
        ((T.val.children[i]).vertexFinset.filter (· < x)).card := by omega
    have hbridge := card_filter_lt_eq_partOrderIso_symm T iFin
      (OrderedTree.mem_vertexFinset_iff.mpr hx)
    dsimp only at hbridge
    simp only [Function.comp_apply, splitLiftMap]
    have hx2 : (⟨x - 2, by omega⟩ : Fin n).1 + 2 = x := by dsimp only; omega
    have hj_mem : (⟨x - 2, by omega⟩ : Fin n) ∈ (splitPartition T).parts iFin := by
      rw [mem_parts_splitPartition]
      simpa [hx2] using OrderedTree.mem_vertexFinset_iff.mpr hx
    have hfin : (⟨min (((T.val.children[i]).vertexFinset.filter (· < x)).card + 1 - 1)
        ((splitSizes T).1[iFin] - 1), by omega⟩ : Fin (splitSizes T).1[iFin]) =
        ((splitPartition T).partOrderIso iFin).symm ⟨⟨x - 2, by omega⟩, hj_mem⟩ :=
      Fin.ext (by change min _ _ = _; rw [hmin]; exact hbridge)
    rw [hfin]
    have happ := congrArg (fun p : (splitPartition T).parts iFin ↦ (p : Fin n).1)
      (((splitPartition T).partOrderIso iFin).apply_symm_apply ⟨⟨x - 2, by omega⟩, hj_mem⟩)
    rw [OrderedTuplePartition.coe_partOrderIso] at happ
    change ((splitPartition T).sortedPartElem iFin
      (((splitPartition T).partOrderIso iFin).symm ⟨⟨x - 2, by omega⟩, _⟩)).1 + 2 = x
    rw [happ]; dsimp only; omega

private theorem rootSplit_eq_of {n : ℕ}
    {K₁ K₂ : {K : List ℕ // K ∈ Combinatorics.posCompositions n}}
    {P₁ : OrderedTuplePartition n K₁.1.length (fun i ↦ K₁.1[i])}
    {P₂ : OrderedTuplePartition n K₂.1.length (fun i ↦ K₂.1[i])}
    {sub₁ : (i : Fin K₁.1.length) → PlaneOrientedRecursiveTree K₁.1[i]}
    {sub₂ : (i : Fin K₂.1.length) → PlaneOrientedRecursiveTree K₂.1[i]}
    (hK : K₁ = K₂)
    (hP : ∀ l : Fin K₂.1.length,
      P₁.parts (l.cast (congrArg (List.length ∘ Subtype.val) hK.symm)) = P₂.parts l)
    (hsub : ∀ i : Fin K₂.1.length,
      (sub₁ (i.cast (congrArg (List.length ∘ Subtype.val) hK.symm))).val = (sub₂ i).val) :
    (⟨K₁, (P₁, sub₁)⟩ : RootSplit n) = ⟨K₂, (P₂, sub₂)⟩ := by
  subst hK
  congr 1
  refine Prod.ext ?_ (funext fun i ↦ PlaneOrientedRecursiveTree.ext (hsub i))
  ext l j; exact Iff.of_eq (congrArg (j ∈ ·) (hP l))

private theorem split_splitMerge {n : ℕ} (S : RootSplit n) :
    (⟨splitSizes (splitMerge S), splitPartition (splitMerge S), splitChild (splitMerge S)⟩ :
      RootSplit n) = S := by
  rcases S with ⟨K, P, sub⟩
  have hK : splitSizes (splitMerge ⟨K, P, sub⟩) = K := by
    apply Subtype.ext
    rw [val_splitSizes, val_splitMerge, OrderedTree.children_node, List.map_ofFn]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn, Function.comp_apply, OrderedTree.nodeCount_map,
      PlaneOrientedRecursiveTree.nodeCount_eq]
    rfl
  refine rootSplit_eq_of hK (fun l ↦ ?_) (fun i ↦ ?_)
  · ext j
    rw [mem_parts_splitPartition]
    simp only [val_splitMerge, OrderedTree.children_node, List.getElem_ofFn, Fin.val_cast,
      OrderedTree.mem_vertexFinset_iff, OrderedTree.preOrderLabels_map, List.mem_map]
    constructor
    · rintro ⟨x, hx, hEq⟩
      obtain ⟨hx1, hx2⟩ := (sub l).isPORT.mem_preOrderLabels_iff.mp hx
      rw [splitLiftMap_apply P l hx1 hx2] at hEq
      have hjEq : j = P.sortedPartElem l ⟨x - 1, by omega⟩ := Fin.ext (by omega)
      rw [hjEq]; exact P.sortedPartElem_mem_parts l _
    · intro hj
      let a := (P.partOrderIso l).symm ⟨j, hj⟩
      have ha_lt : a.1 < K.1[l] := a.2
      refine ⟨a.1 + 1, (sub l).isPORT.mem_preOrderLabels_iff.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [splitLiftMap_apply P l (by omega) (by omega)]
      have happ := congrArg (fun z : P.parts l ↦ (z : Fin n).1)
        ((P.partOrderIso l).apply_symm_apply ⟨j, hj⟩)
      rw [OrderedTuplePartition.coe_partOrderIso] at happ
      have hfin : (⟨a.1 + 1 - 1, by omega⟩ : Fin K.1[l]) = a := Fin.ext (by simp)
      rw [hfin]; change (P.sortedPartElem l a).1 + 2 = j.1 + 2
      rw [happ]
  · rw [val_splitChild]
    simp only [val_splitMerge, OrderedTree.children_node, List.getElem_ofFn, Fin.val_cast,
      OrderedTree.map_comp]
    conv_rhs => rw [← OrderedTree.map_id (sub i).val]
    refine OrderedTree.map_congr fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := (sub i).isPORT.mem_preOrderLabels_iff.mp hx
    let a : Fin K.1[i] := ⟨x - 1, by omega⟩
    have hlift : splitLiftMap P i x = (P.sortedPartElem i a).1 + 2 :=
      splitLiftMap_apply P i hx1 hx2
    have hset : ((sub i).val.map (splitLiftMap P i)).vertexFinset.filter
        (· < splitLiftMap P i x) =
        (Finset.Iio a).image (fun b : Fin K.1[i] ↦ (P.sortedPartElem i b).1 + 2) := by
      ext z
      simp only [Finset.mem_filter, OrderedTree.mem_vertexFinset_iff,
        OrderedTree.preOrderLabels_map, List.mem_map, Finset.mem_image, Finset.mem_Iio]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
        obtain ⟨hy1, hy2⟩ := (sub i).isPORT.mem_preOrderLabels_iff.mp hy
        have hlift_y := splitLiftMap_apply P i hy1 hy2
        rw [hlift, hlift_y, Nat.add_lt_add_iff_right, ← Fin.lt_def,
          P.sortedPartElem_lt_iff, Fin.lt_def] at hlt
        exact ⟨⟨y - 1, by omega⟩, hlt, hlift_y.symm⟩
      · rintro ⟨b, hba, rfl⟩
        have hb_lt : b.1 < K.1[i] := b.2
        have hlift_b := splitLiftMap_apply P i (by omega : 1 ≤ b.1 + 1) (by omega)
        have hfin : (⟨b.1 + 1 - 1, by omega⟩ : Fin K.1[i]) = b := Fin.ext (by simp)
        refine ⟨⟨b.1 + 1, (sub i).isPORT.mem_preOrderLabels_iff.mpr ⟨by omega, by omega⟩,
          by rw [hlift_b, hfin]⟩, ?_⟩
        rw [hlift, Nat.add_lt_add_iff_right, ← Fin.lt_def, P.sortedPartElem_lt_iff]
        exact hba
    rw [Function.comp_apply, hset, Finset.card_image_of_injective _ (fun b₁ b₂ hEq ↦
      P.sortedPartElem_injective i (Fin.ext (by omega))), Fin.card_Iio]
    dsimp only [a, id]; omega

/-- Round-trip identity: merging `splitSizes T`, `splitPartition T`, and `splitChild T`
recovers `T`. -/
@[simp, grind =]
theorem rootSplitEquiv_left_inv {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1)) :
    splitMerge ⟨splitSizes T, splitPartition T, splitChild T⟩ = T :=
  splitMerge_splitSizes_partition_sub T

/-- Round-trip identity: splitting `splitMerge S` recovers `S`. -/
@[simp, grind =]
theorem rootSplitEquiv_right_inv {n : ℕ} (S : RootSplit n) :
    (⟨splitSizes (splitMerge S), splitPartition (splitMerge S), splitChild (splitMerge S)⟩ :
      RootSplit n) = S :=
  split_splitMerge S

/-- Computable root-child splitting bijection between `PlaneOrientedRecursiveTree (n + 1)` and
`RootSplit n`. -/
def rootSplitEquiv (n : ℕ) : PlaneOrientedRecursiveTree (n + 1) ≃ RootSplit n where
  toFun T := ⟨splitSizes T, splitPartition T, splitChild T⟩
  invFun S := splitMerge S
  left_inv T := rootSplitEquiv_left_inv T
  right_inv S := rootSplitEquiv_right_inv S

@[simp, grind =]
theorem rootSplitEquiv_fst {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1)) :
    (rootSplitEquiv n T).1 = splitSizes T :=
  rfl

@[simp, grind =]
theorem rootSplitEquiv_snd_fst {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1)) :
    (rootSplitEquiv n T).2.1 = splitPartition T :=
  rfl

@[simp, grind =]
theorem rootSplitEquiv_snd_snd {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1)) :
    (rootSplitEquiv n T).2.2 = splitChild T :=
  rfl

@[simp, grind =]
theorem rootSplitEquiv_symm_apply {n : ℕ} (S : RootSplit n) :
    (rootSplitEquiv n).symm S = splitMerge S :=
  rfl

@[grind =]
theorem mem_parts_rootSplitEquiv {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    (i : Fin (rootSplitEquiv n T).1.1.length) (j : Fin n) :
    j ∈ (rootSplitEquiv n T).2.1.parts i ↔
      j.1 + 2 ∈ (T.val.children[i.1]'(by simpa using i.2)).vertexFinset :=
  mem_parts_splitPartition T i j

@[grind =]
theorem val_rootSplitEquiv_snd_snd {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    (i : Fin (rootSplitEquiv n T).1.1.length) :
    ((rootSplitEquiv n T).2.2 i).val =
      (T.val.children[i.1]'(by simpa using i.2)).map
        fun x ↦ ((T.val.children[i.1]'(by simpa using i.2)).vertexFinset.filter
          (· < x)).card + 1 :=
  rfl

/-- For `n ≥ 1`, any PORT on `n + 1` vertices has at least one direct child, so the index type of
`(rootSplitEquiv n T).1` is nonempty. -/
theorem rootSplitEquiv_nonempty {n : ℕ} (hn : 1 ≤ n) (T : PlaneOrientedRecursiveTree (n + 1)) :
    (Finset.univ : Finset (Fin (rootSplitEquiv n T).1.1.length)).Nonempty := by
  have hsum : (rootSplitEquiv n T).1.1.sum = n :=
    (Combinatorics.mem_posCompositions_iff.mp (rootSplitEquiv n T).1.2).2
  have hne : (rootSplitEquiv n T).1.1 ≠ [] := fun hnil ↦ by rw [hnil, List.sum_nil] at hsum; omega
  exact Finset.univ_nonempty_iff.mpr ⟨⟨0, List.length_pos_iff.mpr hne⟩⟩

/-- Every `K ∈ Combinatorics.posCompositions n` with `1 ≤ n` has nonempty index type `Fin K.length`.
-/
theorem posCompositions_nonempty {n : ℕ} (hn : 1 ≤ n)
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositions n) :
    (Finset.univ : Finset (Fin K.length)).Nonempty := by
  have hsum : K.sum = n := (Combinatorics.mem_posCompositions_iff.mp hK).2
  have hne : K ≠ [] := fun hnil ↦ by rw [hnil, List.sum_nil] at hsum; omega
  exact Finset.univ_nonempty_iff.mpr ⟨⟨0, List.length_pos_iff.mpr hne⟩⟩

private theorem rankList_eq_inf'_of_ne_nil {α : Type*} (cs : List (OrderedTree α)) (hcs : cs ≠ []) :
    OrderedTree.rankList cs =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, List.length_pos_iff.mpr hcs⟩⟩)
        (fun i : Fin cs.length ↦ cs[i].rank) := by
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ OrderedTree.rankList_le_of_mem
    (List.getElem_mem i.2)) ?_
  obtain ⟨m, hm, hmeq⟩ := OrderedTree.exists_mem_rank_eq_rankList hcs
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
  rw [← hmeq]
  exact Finset.inf'_le (fun i : Fin cs.length ↦ cs[i].rank) (Finset.mem_univ ⟨k, hk⟩)

/-- At `n = 0`, the unique PORT on `1` vertex has leaf-distance rank `0`. -/
theorem rank_rootSplitEquiv_zero (T : PlaneOrientedRecursiveTree 1) : T.val.rank = 0 := by
  rw [Subsingleton.elim T default, val_default_one, OrderedTree.rank_leaf]

/-- For `n ≥ 1`, the leaf-distance rank of `T : PlaneOrientedRecursiveTree (n + 1)` equals `1` plus
the minimum rank among its split child PORTs `(rootSplitEquiv n T).2.2 i`. -/
theorem rank_rootSplitEquiv_of_pos {n : ℕ} (hn : 1 ≤ n) (T : PlaneOrientedRecursiveTree (n + 1)) :
    T.val.rank =
      1 + Finset.univ.inf' (rootSplitEquiv_nonempty hn T)
        (fun i ↦ ((rootSplitEquiv n T).2.2 i).val.rank) := by
  obtain ⟨l, cs, hval⟩ : ∃ l cs, T.val = OrderedTree.node l cs := by
    cases T.val; exact ⟨_, _, rfl⟩
  have hne : cs ≠ [] := by
    intro hnil
    have hnc := T.nodeCount_eq
    rw [hval, hnil, OrderedTree.nodeCount_node, List.map_nil, List.sum_nil] at hnc; omega
  rw [hval, OrderedTree.rank_node_of_ne_nil l hne, rankList_eq_inf'_of_ne_nil cs hne]
  congr 1
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ ?_) (Finset.le_inf' _ _ fun j _ ↦ ?_)
  · have hi : i.1 < cs.length := by simpa [hval] using i.2
    have hchild : T.val.children[i.1]'(by simpa using i.2) = cs[i.1]'hi := by
      simp only [hval, OrderedTree.children_node]
    have hr : ((rootSplitEquiv n T).2.2 i).val.rank = (cs[i.1]'hi).rank := by
      rw [val_rootSplitEquiv_snd_snd, OrderedTree.rank_map, hchild]
    rw [hr]
    exact Finset.inf'_le (fun j : Fin cs.length ↦ cs[j].rank) (Finset.mem_univ ⟨i.1, hi⟩)
  · have hj' : j.1 < (rootSplitEquiv n T).1.1.length := by simp [hval]
    have hchild : T.val.children[j.1]'(by simpa using hj') = cs[j] := by
      simp only [hval, OrderedTree.children_node]; rfl
    have hr : ((rootSplitEquiv n T).2.2 ⟨j.1, hj'⟩).val.rank = cs[j].rank := by
      rw [val_rootSplitEquiv_snd_snd, OrderedTree.rank_map, hchild]
    rw [Finset.inf'_le_iff]
    exact ⟨⟨j.1, hj'⟩, Finset.mem_univ _, hr.le⟩

/-- Symmetric rank formula for `(rootSplitEquiv n).symm S` when `1 ≤ n`. -/
theorem rank_rootSplitEquiv_symm_of_pos {n : ℕ} (hn : 1 ≤ n) (S : RootSplit n) :
    ((rootSplitEquiv n).symm S).val.rank =
      1 + Finset.univ.inf' (posCompositions_nonempty hn S.1.2)
        (fun i ↦ (S.2.2 i).val.rank) := by
  rcases Finset.univ_nonempty_iff.mp (posCompositions_nonempty hn S.1.2) with ⟨i₀⟩
  let cs := List.ofFn fun i : Fin S.1.1.length ↦ (S.2.2 i).val.map (splitLiftMap S.2.1 i)
  have hlen : cs.length = S.1.1.length := List.length_ofFn
  have hne : cs ≠ [] := fun hnil ↦ by
    have hzero : S.1.1.length = 0 := hlen.symm.trans (by simp [hnil])
    have := i₀.2
    omega
  rw [rootSplitEquiv_symm_apply, val_splitMerge]
  change (OrderedTree.node 1 cs).rank = _
  rw [OrderedTree.rank_node_of_ne_nil 1 hne, rankList_eq_inf'_of_ne_nil cs hne]
  congr 1
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ ?_) (Finset.le_inf' _ _ fun j _ ↦ ?_)
  · have hr : (S.2.2 i).val.rank = (cs[i.1]'(by simp [cs])).rank := by
      simp [cs, OrderedTree.rank_map]
    rw [hr]
    exact Finset.inf'_le (fun j : Fin cs.length ↦ cs[j].rank) (Finset.mem_univ ⟨i.1, by simp [cs]⟩)
  · have hj' : j.1 < S.1.1.length := by simpa [cs] using j.2
    have hr : (S.2.2 ⟨j.1, hj'⟩).val.rank = cs[j].rank := by simp [cs, OrderedTree.rank_map]
    rw [Finset.inf'_le_iff]
    exact ⟨⟨j.1, hj'⟩, Finset.mem_univ _, hr.le⟩

/-- A PORT `T : PlaneOrientedRecursiveTree (n + 1)` is path-type if and only if its root has at
most one child (`(rootSplitEquiv n T).1.1.length ≤ 1`) and every split child PORT is path-type. -/
theorem isPathType_iff_rootSplitEquiv {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1)) :
    T.val.IsPathType ↔
      (rootSplitEquiv n T).1.1.length ≤ 1 ∧
        ∀ i, ((rootSplitEquiv n T).2.2 i).val.IsPathType := by
  obtain ⟨l, cs, hval⟩ : ∃ l cs, T.val = OrderedTree.node l cs := by
    cases T.val; exact ⟨_, _, rfl⟩
  cases cs with
  | nil =>
    simp only [hval, OrderedTree.isPathType_leaf, rootSplitEquiv_fst, val_splitSizes,
      OrderedTree.children_node, List.map_nil, List.length_nil, Nat.zero_le, true_and, true_iff]
    intro i; exact absurd i.2 (by simp [hval])
  | cons c ds =>
    cases ds with
    | nil =>
      rw [hval, OrderedTree.isPathType_singleton_iff]
      have hlen : (rootSplitEquiv n T).1.1.length = 1 := by simp [hval]
      have hc0 : T.val.children[0]'(by simp [hval]) = c := by simp [hval]
      refine ⟨fun hc ↦ ⟨by omega, fun i ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
        subst hi0
        rw [val_rootSplitEquiv_snd_snd, OrderedTree.isPathType_map_iff, hc0]
        exact hc
      · have h0 := h ⟨0, by omega⟩
        rwa [val_rootSplitEquiv_snd_snd, OrderedTree.isPathType_map_iff, hc0] at h0
    | cons d es =>
      simp only [hval, OrderedTree.not_isPathType_cons_cons, rootSplitEquiv_fst, val_splitSizes,
        OrderedTree.children_node, List.map_cons, List.length_cons, false_iff, not_and]
      intro hlen; omega

/-- Symmetric path-type characterization for `(rootSplitEquiv n).symm S`. -/
theorem isPathType_rootSplitEquiv_symm_iff {n : ℕ} (S : RootSplit n) :
    ((rootSplitEquiv n).symm S).val.IsPathType ↔
      S.1.1.length ≤ 1 ∧ ∀ i, (S.2.2 i).val.IsPathType := by
  rcases S with ⟨⟨K, hK⟩, P, sub⟩
  cases K with
  | nil =>
    have hsum := (Combinatorics.mem_posCompositions_iff.mp hK).2
    rw [List.sum_nil] at hsum
    subst hsum
    have hz : (((rootSplitEquiv 0).symm ⟨⟨[], hK⟩, P, sub⟩).val).IsPathType := by
      simp [OrderedTree.isPathType_leaf]
    simp only [hz, List.length_nil, Nat.zero_le, true_and, true_iff]
    intro i; exact absurd i.2 (by simp)
  | cons k₁ ks =>
    cases ks with
    | nil =>
      simp only [rootSplitEquiv_symm_apply, val_splitMerge, List.length_cons, List.length_nil,
        Nat.reduceAdd, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
        OrderedTree.isPathType_singleton_iff, OrderedTree.isPathType_map_iff, le_refl, true_and]
      exact ⟨fun h i ↦ by rw [Subsingleton.elim i 0]; exact h, fun h ↦ h 0⟩
    | cons k₂ ks' =>
      simp only [rootSplitEquiv_symm_apply, val_splitMerge, List.length_cons, List.ofFn_succ,
        OrderedTree.not_isPathType_cons_cons, false_iff, not_and]
      intro hlen; omega

/-- Evaluating `T.val.rankAt` at the root label `1` recovers `T.val.rank`. -/
@[simp, grind =]
theorem rankAt_one {n : ℕ} (T : PlaneOrientedRecursiveTree n) : T.val.rankAt 1 = T.val.rank := by
  conv_lhs => rw [← T.label_eq_one]
  exact T.val.rankAt_label

/-- Evaluating `T.val.isPathTypeAt` at the root label `1` checks `T.val.IsPathType`. -/
@[simp, grind =]
theorem isPathTypeAt_one_eq_true_iff {n : ℕ} (T : PlaneOrientedRecursiveTree n) :
    T.val.isPathTypeAt 1 = true ↔ T.val.IsPathType := by
  conv_lhs => rw [← T.label_eq_one]
  rw [T.val.isPathTypeAt_label, OrderedTree.isPathTypeBool_eq_true_iff]

private theorem subtreeAt?_rootSplitEquiv_map {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    {v : ℕ} (hv : v ∈ Finset.Icc 2 (n + 1)) :
    let P := (rootSplitEquiv n T).2.1
    let sub := (rootSplitEquiv n T).2.2
    let j : Fin n := ⟨v - 2, by rw [Finset.mem_Icc] at hv; omega⟩
    let i := P.colorOf j
    let c := T.val.children[i.1]'(by simpa using i.2)
    let f : ℕ → ℕ := fun x ↦ (c.vertexFinset.filter (· < x)).card + 1
    let v' := ((P.partOrderIso i).symm ⟨j, P.mem_parts_colorOf j⟩).1 + 1
    T.val.subtreeAt? v = c.subtreeAt? v ∧
      (sub i).val.subtreeAt? v' = (c.subtreeAt? v).map (OrderedTree.map f) := by
  rw [Finset.mem_Icc] at hv
  intro P sub j i c f v'
  have hj_mem : j ∈ P.parts i := P.mem_parts_colorOf j
  have hv_child : v ∈ c.vertexFinset := by
    rw [mem_parts_rootSplitEquiv] at hj_mem
    simpa [j, show j.1 + 2 = v by dsimp only [j]; omega] using hj_mem
  have hc : c ∈ T.val.children := List.getElem_mem _
  have hv_pre : v ∈ c.preOrderLabels := OrderedTree.mem_vertexFinset_iff.mp hv_child
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
    ((OrderedTree.isSome_subtreeAt?_iff_mem_preOrderLabels c v).mpr hv_pre)
  obtain ⟨hs_mem, hs_lab⟩ := OrderedTree.mem_subtrees_and_label_of_subtreeAt?_eq_some hs
  have hs_t : s ∈ T.val.subtrees :=
    OrderedTree.mem_subtrees_trans (OrderedTree.mem_subtrees_of_mem_children hc) hs_mem
  have hsub_eq : T.val.subtreeAt? v = c.subtreeAt? v := by
    rw [(OrderedTree.subtreeAt?_eq_some_iff_of_isDistinctLabels
      (isDistinctLabels_of_isPORT T) v).mpr ⟨hs_t, hs_lab⟩, hs]
  have hbridge := card_filter_lt_eq_partOrderIso_symm T i hv_child
  dsimp only at hbridge
  have hv'_eq : v' = f v := by
    dsimp only [v', f, P, i, j]
    exact (congrArg (· + 1) hbridge).symm
  have hinj : ∀ x ∈ c.preOrderLabels, f x = f v → x = v := fun x hx hEq ↦
    injOn_card_filter_lt (OrderedTree.mem_vertexFinset_iff.mpr hx) hv_child hEq
  refine ⟨hsub_eq, ?_⟩
  rw [val_rootSplitEquiv_snd_snd, hv'_eq]
  exact OrderedTree.subtreeAt?_map_of_injOn hinj

/-- For every non-root vertex `v ∈ Finset.Icc 2 (n + 1)` of a PORT `T`, `T.val.rankAt v` equals the
rank in `(rootSplitEquiv n T).2.2 i` at the canonically shifted label
`((P.partOrderIso i).symm ⟨j, _⟩).1 + 1`, where `j = ⟨v - 2, _⟩` and `i = P.colorOf j`. -/
theorem rankAt_rootSplitEquiv {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    {v : ℕ} (hv : v ∈ Finset.Icc 2 (n + 1)) :
    let P := (rootSplitEquiv n T).2.1
    let sub := (rootSplitEquiv n T).2.2
    let j : Fin n := ⟨v - 2, by rw [Finset.mem_Icc] at hv; omega⟩
    let i := P.colorOf j
    let v' := ((P.partOrderIso i).symm ⟨j, P.mem_parts_colorOf j⟩).1 + 1
    T.val.rankAt v = (sub i).val.rankAt v' := by
  obtain ⟨h1, h2⟩ := subtreeAt?_rootSplitEquiv_map T hv
  dsimp only
  rw [OrderedTree.rankAt_def, h1, OrderedTree.rankAt_def, h2]
  cases OrderedTree.subtreeAt? _ v <;> simp [OrderedTree.rank_map]

/-- For every non-root vertex `v ∈ Finset.Icc 2 (n + 1)` of a PORT `T`, `T.val.isPathTypeAt v`
equals `(sub i).val.isPathTypeAt v'` at the canonically shifted label `v'` in child `i`. -/
theorem isPathTypeAt_rootSplitEquiv {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    {v : ℕ} (hv : v ∈ Finset.Icc 2 (n + 1)) :
    let P := (rootSplitEquiv n T).2.1
    let sub := (rootSplitEquiv n T).2.2
    let j : Fin n := ⟨v - 2, by rw [Finset.mem_Icc] at hv; omega⟩
    let i := P.colorOf j
    let v' := ((P.partOrderIso i).symm ⟨j, P.mem_parts_colorOf j⟩).1 + 1
    T.val.isPathTypeAt v = (sub i).val.isPathTypeAt v' := by
  obtain ⟨h1, h2⟩ := subtreeAt?_rootSplitEquiv_map T hv
  dsimp only
  rw [OrderedTree.isPathTypeAt_def, h1, OrderedTree.isPathTypeAt_def, h2]
  cases OrderedTree.subtreeAt? _ v <;> simp [OrderedTree.isPathTypeBool_map]

/-- **Multinomial positive-composition recurrence for PORTs.** Counting `RootSplit n` across
`rootSplitEquiv n` expresses `Fintype.card (PlaneOrientedRecursiveTree (n + 1))` as the sum over
all positive compositions `K ∈ Combinatorics.posCompositions n` of the multinomial coefficient times
the product of the child PORT counts. -/
theorem card_planeOrientedRecursiveTree_succ_eq_sum_posCompositions (n : ℕ) :
    Fintype.card (PlaneOrientedRecursiveTree (n + 1)) =
      ∑ K ∈ Combinatorics.posCompositions n,
        Nat.multinomial Finset.univ (fun i : Fin K.length ↦ K[i]) *
          ∏ i : Fin K.length, Fintype.card (PlaneOrientedRecursiveTree K[i]) := by
  rw [Fintype.card_congr (rootSplitEquiv n), Fintype.card_sigma]
  have hterm : ∀ K : {K : List ℕ // K ∈ Combinatorics.posCompositions n},
      Fintype.card (OrderedTuplePartition n K.1.length (fun i ↦ K.1[i]) ×
        ((i : Fin K.1.length) → PlaneOrientedRecursiveTree K.1[i])) =
        Nat.multinomial Finset.univ (fun i : Fin K.1.length ↦ K.1[i]) *
          ∏ i : Fin K.1.length, Fintype.card (PlaneOrientedRecursiveTree K.1[i]) := by
    intro ⟨K, hK⟩
    have hsum : ∑ i : Fin K.length, K[i] = n := by
      have hof : (List.ofFn fun i : Fin K.length ↦ K[i]) = K := List.ofFn_getElem
      rw [← List.sum_ofFn, hof]
      exact (Combinatorics.mem_posCompositions_iff.mp hK).2
    rw [Fintype.card_prod, OrderedTuplePartition.card_orderedTuplePartition hsum, Fintype.card_pi]
  simp_rw [hterm]
  exact Finset.sum_coe_sort (Combinatorics.posCompositions n)
    (fun K ↦ Nat.multinomial Finset.univ (fun i : Fin K.length ↦ K[i]) *
      ∏ i : Fin K.length, Fintype.card (PlaneOrientedRecursiveTree K[i]))

end RootSplit

/-! ### 3. Uniform PORT Probability Mass Function and Measure -/

section UniformPMF

/-- Uniform probability mass function on `PlaneOrientedRecursiveTree n` for `n ≠ 0`, assigning
equal mass `((2 * n - 3)‼ : ℝ≥0∞)⁻¹` to each PORT on `{1, ..., n}`. -/
noncomputable def uniformPMF (n : ℕ) [NeZero n] : PMF (PlaneOrientedRecursiveTree n) :=
  PMF.ofFintype
    (fun _ ↦ ((2 * n - 3)‼ : ℝ≥0∞)⁻¹)
    (by
      have hcard : Fintype.card (PlaneOrientedRecursiveTree n) = (2 * n - 3)‼ :=
        card_planeOrientedRecursiveTree (Nat.pos_of_ne_zero (NeZero.ne n))
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')
          (ENNReal.natCast_ne_top _)])

/-- Point-mass formula for `PlaneOrientedRecursiveTree.uniformPMF`: every PORT on `n` vertices
has probability `((2 * n - 3)‼ : ℝ≥0∞)⁻¹`. -/
@[simp, grind =]
theorem uniformPMF_apply (n : ℕ) [NeZero n] (T : PlaneOrientedRecursiveTree n) :
    uniformPMF n T = ((2 * n - 3)‼ : ℝ≥0∞)⁻¹ :=
  rfl

/-- Every PORT on `n` vertices lies in the support of `uniformPMF n`. -/
@[simp]
theorem support_uniformPMF (n : ℕ) [NeZero n] : (uniformPMF n).support = Set.univ := by
  ext T
  simp [PMF.mem_support_iff, ENNReal.inv_eq_zero]

/-- The measure induced by `uniformPMF n` on any measurable set `s` is `s.ncard / (2 * n - 3)‼`
in `ℝ≥0∞`. -/
theorem uniformPMF_toMeasure_apply (n : ℕ) [NeZero n]
    [MeasurableSpace (PlaneOrientedRecursiveTree n)]
    {s : Set (PlaneOrientedRecursiveTree n)} (hs : MeasurableSet s) :
    (uniformPMF n).toMeasure s = (s.ncard : ℝ≥0∞) / ((2 * n - 3)‼ : ℝ≥0∞) := by
  classical
  rw [PMF.toMeasure_apply (uniformPMF n) hs, tsum_fintype]
  have hsum : ∑ T : PlaneOrientedRecursiveTree n, s.indicator (uniformPMF n) T =
      ∑ T ∈ Finset.univ.filter (· ∈ s), ((2 * n - 3)‼ : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hT : T ∈ s <;> simp [hT]
  have hcard : (Finset.univ.filter (· ∈ s)).card = s.ncard := by
    rw [← Set.ncard_coe_finset (Finset.univ.filter (· ∈ s))]
    congr 1; ext T; simp
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]

/-- The measure induced by `uniformPMF n` on any `Finset s` is `s.card / (2 * n - 3)‼` in
`ℝ≥0∞`. -/
theorem uniformPMF_toMeasure_finset (n : ℕ) [NeZero n]
    [MeasurableSpace (PlaneOrientedRecursiveTree n)]
    [MeasurableSingletonClass (PlaneOrientedRecursiveTree n)]
    (s : Finset (PlaneOrientedRecursiveTree n)) :
    (uniformPMF n).toMeasure s = (s.card : ℝ≥0∞) / ((2 * n - 3)‼ : ℝ≥0∞) := by
  rw [uniformPMF_toMeasure_apply n s.measurableSet, Set.ncard_coe_finset]

end UniformPMF

end PlaneOrientedRecursiveTree

/-! ### 4. Odd Double-Factorial and Central-Binomial Identities in `Nat` -/

namespace Nat

/-- Odd-factorial splitting identity `(2 * n + 1)‼ * (2 ^ n * n !) = (2 * n + 1)!`. -/
theorem doubleFactorial_two_mul_add_one_mul (n : ℕ) :
    (2 * n + 1)‼ * (2 ^ n * n !) = (2 * n + 1)! := by
  rw [← Nat.doubleFactorial_two_mul n, ← Nat.factorial_eq_mul_doubleFactorial (2 * n)]

/-- Even-factorial splitting identity `(2 * n - 1)‼ * (2 ^ n * n !) = (2 * n)!`. -/
theorem doubleFactorial_two_mul_sub_one_mul :
    ∀ n : ℕ, (2 * n - 1)‼ * (2 ^ n * n !) = (2 * n)!
  | 0 => rfl
  | k + 1 => by
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hmul : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hsub, hmul, Nat.factorial_eq_mul_doubleFactorial (2 * k + 1),
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul (k + 1), mul_comm]

/-- Step identity `(2 * n + 1)‼ = (2 * n + 1) * (2 * n - 1)‼` valid for all `n : ℕ` (in
particular for `n ≥ 1`). -/
theorem doubleFactorial_two_mul_add_one_eq_mul (n : ℕ) :
    (2 * n + 1)‼ = (2 * n + 1) * (2 * n - 1)‼ :=
  Nat.doubleFactorial_add_one (2 * n)

/-- Central-binomial double-factorial identity `(2 * n - 1)‼ * 2 ^ n = Nat.centralBinom n * n !`
in `ℕ`. -/
theorem doubleFactorial_two_mul_sub_one_mul_two_pow (n : ℕ) :
    (2 * n - 1)‼ * 2 ^ n = Nat.centralBinom n * n ! := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
  calc
    (2 * n - 1)‼ * 2 ^ n * n ! = (2 * n - 1)‼ * (2 ^ n * n !) := by ring
    _ = (2 * n)! := doubleFactorial_two_mul_sub_one_mul n
    _ = Nat.centralBinom n * n ! * n ! := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.add_choose_mul_factorial_mul_factorial]

/-- Rational central-binomial formula for odd double factorials:
`((2 * n - 1)‼ : ℚ) = (Nat.centralBinom n : ℚ) * (n ! : ℚ) / 2 ^ n`. -/
theorem cast_doubleFactorial_two_mul_sub_one_eq_centralBinom (n : ℕ) :
    ((2 * n - 1)‼ : ℚ) = (Nat.centralBinom n : ℚ) * (n ! : ℚ) / 2 ^ n := by
  have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [eq_div_iff h2]
  exact_mod_cast doubleFactorial_two_mul_sub_one_mul_two_pow n

end Nat

/-! ### 5. Concrete Positive and Separation Witnesses -/

namespace OrderedTree

/-- Concrete positive and separation witness on `OrderedTree ℕ`: the distinct-label tree
`node 1 [node 2 [], node 3 [node 4 []]]` has root rank `1`, subtree at `3` of rank `1`, is
path-type at `3` (`isPathTypeAt 3 = true`) but not at `1` (`isPathTypeAt 1 = false`), and
returns `none` at the absent label `5`. -/
theorem exists_rankAt_isPathTypeAt_witness :
    ∃ t : OrderedTree ℕ,
      t.IsDistinctLabels ∧
      t.rankAt 1 = 1 ∧ t.rankAt 3 = 1 ∧
      t.isPathTypeAt 3 = true ∧ t.isPathTypeAt 1 = false ∧
      t.subtreeAt? 5 = none := by
  refine ⟨node 1 [node 2 [], node 3 [node 4 []]], ?_⟩
  decide

end OrderedTree

namespace PlaneOrientedRecursiveTree

/-- Concrete root-splitting witness on `PlaneOrientedRecursiveTree 3`: separates the two-child
tree `node 1 [node 3 [], node 2 []]` (sizes `[1, 1]`, non-path-type, rank `1`) from the unary
chain `node 1 [node 2 [node 3 []]]` (sizes `[2]`, path-type, rank `2`). -/
theorem exists_rootSplit_witness :
    ∃ T₁ T₂ : PlaneOrientedRecursiveTree 3,
      T₁ ≠ T₂ ∧
      (rootSplitEquiv 2 T₁).1.1 = [1, 1] ∧
      (rootSplitEquiv 2 T₂).1.1 = [2] ∧
      ¬ T₁.val.IsPathType ∧ T₂.val.IsPathType ∧
      T₁.val.rank = 1 ∧ T₂.val.rank = 2 := by
  let T₁ : PlaneOrientedRecursiveTree 3 := mk (.node 1 [.node 3 [], .node 2 []]) (by decide)
  let T₂ : PlaneOrientedRecursiveTree 3 := mk (.node 1 [.node 2 [.node 3 []]]) (by decide)
  refine ⟨T₁, T₂, by decide, rfl, rfl, by decide, by decide, rfl, rfl⟩

/-- Concrete uniform probability witness on `PlaneOrientedRecursiveTree 3` under the discrete
measurable space: each of the `3` PORTs on `3` vertices carries mass `(3 : ℝ≥0∞)⁻¹`, and a
two-tree event `{T₁, T₂}` has measure `2 / 3`. -/
theorem exists_uniformPMF_witness :
    ∃ (T₁ T₂ : PlaneOrientedRecursiveTree 3)
      (m : MeasurableSpace (PlaneOrientedRecursiveTree 3)),
      @DiscreteMeasurableSpace (PlaneOrientedRecursiveTree 3) m ∧
      T₁ ≠ T₂ ∧
      uniformPMF 3 T₁ = (3 : ℝ≥0∞)⁻¹ ∧
      @PMF.toMeasure (PlaneOrientedRecursiveTree 3) m (uniformPMF 3)
        ({T₁, T₂} : Set (PlaneOrientedRecursiveTree 3)) = (2 : ℝ≥0∞) / 3 := by
  let T₁ : PlaneOrientedRecursiveTree 3 := mk (.node 1 [.node 3 [], .node 2 []]) (by decide)
  let T₂ : PlaneOrientedRecursiveTree 3 := mk (.node 1 [.node 2 [.node 3 []]]) (by decide)
  have hne : T₁ ≠ T₂ := by decide
  refine ⟨T₁, T₂, ⊤, inferInstance, hne, by simp [uniformPMF_apply], ?_⟩
  rw [@uniformPMF_toMeasure_apply 3 _ ⊤ {T₁, T₂} trivial, Set.ncard_pair hne]
  simp

end PlaneOrientedRecursiveTree

end
