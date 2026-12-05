/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PhylogeneticTree.UnaryBinaryTree
public import Mathlib.Data.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Ranked Binary Trees and Time-Sliced Unary-Binary Trees

This module develops rankings on ordered rooted binary trees (`BinaryTree.Ranking`), the canonical
time-sliced unary-binary tree `BinaryTree.Ranking.slicedTree` obtained by subdividing edges across
time slices, the resulting time-slice partition of vertices and leaf-indexed ancestor paths, and
time-slice incomparability finsets.

## Main declarations

* `UnaryBinaryTree.IsChild`: immediate parent-child relation on `UnaryBinaryTree.Node`, with
  exact characterization by `unaryChild`, `leftChild`, and `rightChild`.
* `UnaryBinaryTree.leafEquivFin`: canonical left-to-right DFS equivalence between
  `UnaryBinaryTree.LeafNode t` and `Fin t.numLeaves`.
* `BinaryTree.Ranking`: structure of a ranking `π : V(t) → {1, ..., n}` on a binary tree `t` with
  `n = t.numLeaves` leaves, together with `rank_lt_of_isBinary`,
  `existsUnique_internal_with_rank`, `rank_root`, and concrete witnesses `caterpillarRanking`,
  `completeTwoRanking`, and `completeTwoRankingAlt`.
* `BinaryTree.Ranking.slicedSubtree`, `BinaryTree.Ranking.slicedTree`: recursive edge-subdivision
  construction of the time-sliced unary-binary tree `T_π`, with `numLeaves_slicedTree`,
  `depth_lt_numLeaves`, `isLeaf_slicedTree_iff`, `sliceFinset`, `card_sliceFinset`,
  `existsUnique_isBinary_in_slice`, `two_mul_totalNodes_slicedTree`, and `totalNodes_slicedTree`.
* `BinaryTree.Ranking.nodeAtSlice`, `BinaryTree.Ranking.leafEquivFin`,
  `BinaryTree.Ranking.nodeAtSliceByFin`: time-slice ancestor selection for leaves, with uniqueness
  (`eq_nodeAtSlice_of_isAncestor`), endpoint values (`nodeAtSlice_one`, `nodeAtSlice_numLeaves`),
  and single-step child transitions (`nodeAtSlice_succ_child`).
* `BinaryTree.Ranking.sliceIncompFinset`: same-slice incomparability finset, with
  `mem_sliceIncompFinset_iff`, `card_sliceIncompFinset`, `incomparable_of_mem_sliceIncompFinset`,
  `three_mul_sum_card_sliceIncompFinset`, and `sum_card_sliceIncompFinset_le`.
-/

@[expose] public section

open scoped BinaryTree

namespace UnaryBinaryTree

/-! ### Immediate child relation and canonical leaf numbering -/

/-- `IsChild u v` means `v` is an immediate child of `u` in `t`, i.e., `v.parent? = some u`. -/
def IsChild {t : UnaryBinaryTree} (u v : t.Node) : Prop := v.parent? = some u

theorem isChild_def {t : UnaryBinaryTree} (u v : t.Node) :
    IsChild u v ↔ v.parent? = some u := Iff.rfl

/-- Decidability of `UnaryBinaryTree.IsChild`. -/
instance instDecidableIsChild {t : UnaryBinaryTree} (u v : t.Node) : Decidable (IsChild u v) :=
  inferInstanceAs (Decidable (v.parent? = some u))

/-- `v` is an immediate child of `u` if and only if `v`'s path extends `u`'s by a single step. -/
theorem isChild_iff_exists_step {t : UnaryBinaryTree} {u v : t.Node} :
    IsChild u v ↔ ∃ step : Step, v.1 = u.1 ++ [step] := by
  constructor
  · intro h; rw [isChild_def, Node.parent?_def] at h
    by_cases hnil : v.1 = []
    · simp [hnil] at h
    · rw [ite_eq_right_iff.2 fun heq ↦ False.elim (hnil heq)] at h
      have hdrop : v.1.dropLast = u.1 := congrArg Subtype.val (Option.some.inj h)
      exact ⟨v.1.getLast hnil, by rw [← hdrop, List.dropLast_append_getLast hnil]⟩
  · rintro ⟨step, hstep⟩
    rw [isChild_def, Node.parent?_def, ite_eq_right_iff.2 fun h ↦ by simp [hstep] at h]
    congr 1; exact Node.ext (by simp [hstep])

/-- Every immediate child is a proper descendant. -/
theorem isProperAncestor_of_isChild {t : UnaryBinaryTree} {u v : t.Node} (h : IsChild u v) :
    IsProperAncestor u v := by
  rcases isChild_iff_exists_step.1 h with ⟨step, hstep⟩
  refine ⟨⟨[step], hstep.symm⟩, fun heq ↦ ?_⟩
  have hlen := congrArg (fun x : t.Node ↦ x.1.length) heq; simp [hstep] at hlen

/-- The immediate child of a unary node `u` is uniquely `u.unaryChild hu`. -/
theorem isChild_iff_eq_unaryChild {t : UnaryBinaryTree} {u v : t.Node} (hu : u.isUnary) :
    IsChild u v ↔ v = u.unaryChild hu := by
  constructor
  · intro h; rcases isChild_iff_exists_step.1 h with ⟨step, hstep⟩
    rcases (Node.isUnary_iff u).1 hu with ⟨c, hc⟩
    have hv := v.2; rw [hstep, validPath_append u.2, ← Node.subtree_def, hc] at hv
    cases step with | unary => exact Node.ext hstep | left | right => simp at hv
  · rintro rfl; exact Node.parent?_unaryChild u hu

/-- The immediate children of a binary node `u` are `u.leftChild hu` and `u.rightChild hu`. -/
theorem isChild_iff_eq_leftChild_or_rightChild {t : UnaryBinaryTree} {u v : t.Node}
    (hu : u.isBinary) :
    IsChild u v ↔ v = u.leftChild hu ∨ v = u.rightChild hu := by
  constructor
  · intro h; rcases isChild_iff_exists_step.1 h with ⟨step, hstep⟩
    rcases (Node.isBinary_iff u).1 hu with ⟨l, r, hlr⟩
    have hv := v.2; rw [hstep, validPath_append u.2, ← Node.subtree_def, hlr] at hv
    cases step with
    | unary => simp at hv
    | left => exact Or.inl (Node.ext hstep)
    | right => exact Or.inr (Node.ext hstep)
  · rintro (rfl | rfl)
    · exact Node.parent?_leftChild u hu
    · exact Node.parent?_rightChild u hu

/-- A leaf has no immediate children. -/
theorem not_isChild_of_isLeaf {t : UnaryBinaryTree} {u v : t.Node} (hu : u.isLeaf) :
    ¬ IsChild u v := by
  intro h; rcases isChild_iff_exists_step.1 h with ⟨step, hstep⟩
  have hv := v.2; rw [hstep, validPath_append u.2, ← Node.subtree_def, (Node.isLeaf_iff u).1 hu]
    at hv; simp at hv

/-- A vertex cannot simultaneously be a leaf and a binary node. -/
theorem not_isLeaf_and_isBinary {t : UnaryBinaryTree} (u : t.Node) : ¬ (u.isLeaf ∧ u.isBinary) := by
  rintro ⟨hl, hb⟩; rcases (Node.isBinary_iff u).1 hb with ⟨_, _, hlr⟩
  rw [(Node.isLeaf_iff u).1 hl] at hlr; cases hlr

/-- A vertex cannot simultaneously be a leaf and a unary node. -/
theorem not_isLeaf_and_isUnary {t : UnaryBinaryTree} (u : t.Node) : ¬ (u.isLeaf ∧ u.isUnary) := by
  rintro ⟨hl, hu⟩; rcases (Node.isUnary_iff u).1 hu with ⟨_, hc⟩
  rw [(Node.isLeaf_iff u).1 hl] at hc; cases hc

/-- A vertex cannot simultaneously be a unary node and a binary node. -/
theorem not_isUnary_and_isBinary {t : UnaryBinaryTree} (u : t.Node) :
    ¬ (u.isUnary ∧ u.isBinary) := by
  rintro ⟨hu, hb⟩; rcases (Node.isUnary_iff u).1 hu with ⟨_, hc⟩
  rcases (Node.isBinary_iff u).1 hb with ⟨_, _, hlr⟩; rw [hc] at hlr; cases hlr

/-- In a binary `UnaryBinaryTree`, no vertex is unary. -/
theorem not_isUnary_of_isBinary {t : UnaryBinaryTree} (ht : t.IsBinary) (u : t.Node) :
    ¬ u.isUnary := by
  induction t with
  | leaf =>
    cases hp : u.1 with
    | nil => have hu : u = Node.root .leaf := Node.ext hp; rw [hu, Node.isUnary_iff]; simp
    | cons _ _ => have hv := u.2; rw [hp] at hv; simp at hv
  | unary c _ => exact False.elim (not_isBinary_unary c ht)
  | binary l r ihl ihr =>
    have hlr := (isBinary_binary_iff l r).1 ht
    cases hp : u.1 with
    | nil => have hu : u = Node.root (.binary l r) := Node.ext hp; rw [hu, Node.isUnary_iff]; simp
    | cons s ps =>
      have hv := u.2; rw [hp] at hv
      cases s with
      | unary => simp at hv
      | left =>
        let u' : l.Node := ⟨ps, hv⟩
        have hsub : u.subtree = u'.subtree := by rw [Node.subtree_def, Node.subtree_def, hp]; rfl
        rw [Node.isUnary_iff, hsub]; exact fun h ↦ ihl hlr.1 u' ((Node.isUnary_iff u').2 h)
      | right =>
        let u' : r.Node := ⟨ps, hv⟩
        have hsub : u.subtree = u'.subtree := by rw [Node.subtree_def, Node.subtree_def, hp]; rfl
        rw [Node.isUnary_iff, hsub]; exact fun h ↦ ihr hlr.2 u' ((Node.isUnary_iff u').2 h)

/-- In a binary `UnaryBinaryTree`, every vertex is either a leaf or a binary node. -/
theorem isLeaf_or_isBinary_of_isBinary {t : UnaryBinaryTree} (ht : t.IsBinary) (u : t.Node) :
    u.isLeaf ∨ u.isBinary :=
  match u.isLeaf_or_isUnary_or_isBinary with
  | Or.inl hl => Or.inl hl
  | Or.inr (Or.inl hu) => False.elim (not_isUnary_of_isBinary ht u hu)
  | Or.inr (Or.inr hb) => Or.inr hb

/-- `allLeaves t` agrees with the root's `leafList`. -/
theorem allLeaves_eq_root_leafList (t : UnaryBinaryTree) :
    allLeaves t = (Node.root t).leafList := by
  rw [Node.leafList_def]
  cases t with
  | leaf => rfl
  | unary c =>
    change allLeaves (.unary c) =
      (allLeaves (.unary c)).map (Node.ofSubtreeLeaf (Node.root (.unary c)))
    conv_lhs => rw [← List.map_id (allLeaves (.unary c))]
    refine congrArg (fun f ↦ List.map f _) ?_; funext _; apply LeafNode.ext; apply Node.ext; rfl
  | binary l r =>
    change allLeaves (.binary l r) =
      (allLeaves (.binary l r)).map (Node.ofSubtreeLeaf (Node.root (.binary l r)))
    conv_lhs => rw [← List.map_id (allLeaves (.binary l r))]
    refine congrArg (fun f ↦ List.map f _) ?_; funext _; apply LeafNode.ext; apply Node.ext; rfl

/-- The length of `allLeaves t` equals `t.numLeaves`. -/
theorem length_allLeaves (t : UnaryBinaryTree) : (allLeaves t).length = t.numLeaves := by
  rw [allLeaves_eq_root_leafList, Node.leafList_root_length]

/-- Every leaf vertex of `t` appears in `allLeaves t`. -/
theorem mem_allLeaves {t : UnaryBinaryTree} (ℓ : LeafNode t) : ℓ ∈ allLeaves t := by
  rw [allLeaves_eq_root_leafList, Node.mem_leafList_iff]; exact root_isAncestor ℓ.1

/-- `allLeaves t` contains no duplicate leaves. -/
theorem nodup_allLeaves (t : UnaryBinaryTree) : (allLeaves t).Nodup := by
  rw [allLeaves_eq_root_leafList]; exact Node.nodup_leafList (Node.root t)

/-- Canonical left-to-right DFS equivalence between `LeafNode t` and `Fin t.numLeaves`. -/
def leafEquivFin (t : UnaryBinaryTree) : LeafNode t ≃ Fin t.numLeaves where
  toFun ℓ := ⟨(allLeaves t).idxOf ℓ, by
    rw [← length_allLeaves t]; exact List.idxOf_lt_length_of_mem (mem_allLeaves ℓ)⟩
  invFun i := (allLeaves t)[i.1]'(by rw [length_allLeaves t]; exact i.2)
  left_inv ℓ := List.getElem_idxOf _
  right_inv i := Fin.ext
    (List.Nodup.idxOf_getElem (nodup_allLeaves t) i.1 (by rw [length_allLeaves t]; exact i.2))

@[simp, grind =] theorem leafEquivFin_apply_val (t : UnaryBinaryTree) (ℓ : LeafNode t) :
    (leafEquivFin t ℓ).1 = (allLeaves t).idxOf ℓ := rfl

@[simp, grind =] theorem leafEquivFin_symm_apply (t : UnaryBinaryTree) (i : Fin t.numLeaves) :
    (leafEquivFin t).symm i = (allLeaves t)[i.1]'(by rw [length_allLeaves t]; exact i.2) := rfl

/-! ### Recursive level counts on `UnaryBinaryTree` -/

/-- Number of vertices of `t` at depth `d`. -/
def countAtDepth : UnaryBinaryTree → ℕ → ℕ
  | _, 0 => 1
  | .leaf, _ + 1 => 0
  | .unary c, d + 1 => c.countAtDepth d
  | .binary l r, d + 1 => l.countAtDepth d + r.countAtDepth d

/-- Number of binary vertices of `t` at depth `d`. -/
def countBinaryAtDepth : UnaryBinaryTree → ℕ → ℕ
  | .leaf, _ => 0
  | .unary _, 0 => 0
  | .unary c, d + 1 => c.countBinaryAtDepth d
  | .binary _ _, 0 => 1
  | .binary l r, d + 1 => l.countBinaryAtDepth d + r.countBinaryAtDepth d

private lemma card_filter_eq_length_allPaths (t : UnaryBinaryTree) (p : t.Node → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = ((allPaths t).filter (fun u ↦ decide (p u))).length := by
  change ((Multiset.ofList (allPaths t)).filter p).card = _
  rw [Multiset.filter_coe, Multiset.coe_card]

private lemma card_filter_leaf (p : (UnaryBinaryTree.leaf).Node → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = if p (Node.root .leaf) then 1 else 0 := by
  rw [card_filter_eq_length_allPaths, allPaths_leaf]; by_cases h : p (Node.root .leaf) <;> simp [h]

private lemma card_filter_unary (c : UnaryBinaryTree) (p : (unary c).Node → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p (Node.root (.unary c)) then 1 else 0) +
        (Finset.univ.filter (fun v : c.Node ↦ p v.liftUnary)).card := by
  rw [card_filter_eq_length_allPaths, card_filter_eq_length_allPaths, allPaths_unary,
    List.filter_cons, List.filter_map]
  by_cases h : p (Node.root (.unary c)) <;> simp [h, Function.comp_def, Nat.add_comm]

private lemma card_filter_binary (l r : UnaryBinaryTree) (p : (binary l r).Node → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p (Node.root (.binary l r)) then 1 else 0) +
        (Finset.univ.filter (fun v : l.Node ↦ p v.liftLeft)).card +
        (Finset.univ.filter (fun v : r.Node ↦ p v.liftRight)).card := by
  rw [card_filter_eq_length_allPaths, card_filter_eq_length_allPaths,
    card_filter_eq_length_allPaths, allPaths_binary, List.filter_cons, List.filter_append,
    List.filter_map, List.filter_map]
  by_cases h : p (Node.root (.binary l r)) <;> simp [h, Function.comp_def]; omega

/-- The number of binary vertices in `t.Node` equals `t.numBinary`. -/
theorem card_filter_isBinary (t : UnaryBinaryTree) :
    (Finset.univ.filter fun u : t.Node ↦ u.isBinary).card = t.numBinary := by
  induction t with
  | leaf => rw [card_filter_leaf]; simp
  | unary c ih =>
    rw [card_filter_unary]
    have hroot : ¬ (Node.root (.unary c)).isBinary := by simp
    rw [ite_eq_right_iff.2 fun h ↦ False.elim (hroot h), Nat.zero_add]; exact ih
  | binary l r ihl ihr =>
    rw [card_filter_binary]
    have hroot : (Node.root (.binary l r)).isBinary := by simp
    rw [ite_eq_left_iff.2 fun h ↦ False.elim (h hroot)]
    change 1 + (Finset.univ.filter fun v : l.Node ↦ v.isBinary).card +
      (Finset.univ.filter fun v : r.Node ↦ v.isBinary).card = (binary l r).numBinary
    rw [ihl, ihr, numBinary_binary]; omega

/-- The number of vertices of `t` at depth `d` equals `t.countAtDepth d`. -/
theorem card_filter_depth (t : UnaryBinaryTree) (d : ℕ) :
    (Finset.univ.filter fun v : t.Node ↦ v.1.length = d).card = t.countAtDepth d := by
  induction t generalizing d with
  | leaf => rw [card_filter_leaf]; cases d <;> simp [countAtDepth]
  | unary c ih => rw [card_filter_unary]; cases d with
    | zero => simp [countAtDepth] | succ d' => simp [countAtDepth, ih d']
  | binary l r ihl ihr => rw [card_filter_binary]; cases d with
    | zero => simp [countAtDepth] | succ d' => simp [countAtDepth, ihl d', ihr d']

/-- The number of binary vertices of `t` at depth `d` equals `t.countBinaryAtDepth d`. -/
theorem card_filter_isBinary_depth (t : UnaryBinaryTree) (d : ℕ) :
    (Finset.univ.filter fun v : t.Node ↦ v.isBinary ∧ v.1.length = d).card =
      t.countBinaryAtDepth d := by
  induction t generalizing d with
  | leaf => rw [card_filter_leaf]; cases d <;> simp [countBinaryAtDepth]
  | unary c ih =>
    rw [card_filter_unary]
    cases d with
    | zero => simp [countBinaryAtDepth]
    | succ d' =>
      have hroot : ¬ ((Node.root (.unary c)).isBinary ∧
          (Node.root (.unary c)).1.length = d' + 1) := by simp
      rw [ite_eq_right_iff.2 fun h ↦ False.elim (hroot h), Nat.zero_add, countBinaryAtDepth,
        ← ih d']
      refine congrArg Finset.card ?_; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Node.liftUnary_val, List.length_cons,
        Nat.add_right_cancel_iff]; rfl
  | binary l r ihl ihr =>
    rw [card_filter_binary]
    cases d with
    | zero => simp [countBinaryAtDepth]
    | succ d' =>
      have hroot : ¬ ((Node.root (.binary l r)).isBinary ∧
          (Node.root (.binary l r)).1.length = d' + 1) := by simp
      rw [ite_eq_right_iff.2 fun h ↦ False.elim (hroot h), Nat.zero_add, countBinaryAtDepth,
        ← ihl d', ← ihr d']
      congr 1

/-- Level-transition identity: if no vertex of `t` at depth `d` is a leaf, then
`t.countAtDepth (d + 1) = t.countAtDepth d + t.countBinaryAtDepth d`. -/
theorem countAtDepth_succ (t : UnaryBinaryTree) (d : ℕ)
    (hnoLeaf : ∀ v : t.Node, v.1.length = d → ¬ v.isLeaf) :
    t.countAtDepth (d + 1) = t.countAtDepth d + t.countBinaryAtDepth d := by
  induction t generalizing d with
  | leaf =>
    cases d with
    | zero => exact False.elim (hnoLeaf (Node.root .leaf) rfl rfl)
    | succ _ => rfl
  | unary c ih => cases d with
    | zero => cases c <;> rfl
    | succ d' => exact ih d' fun v hv hl ↦ hnoLeaf v.liftUnary (by simp [hv]) hl
  | binary l r ihl ihr => cases d with
    | zero => cases l <;> cases r <;> rfl
    | succ d' =>
      have hL := ihl d' fun v hv hl ↦ hnoLeaf (v.liftLeft (r := r)) (by simp [hv]) hl
      have hR := ihr d' fun v hv hl ↦ hnoLeaf (v.liftRight (l := l)) (by simp [hv]) hl
      simp only [countAtDepth, countBinaryAtDepth, hL, hR]; omega

end UnaryBinaryTree

/-! ### Ranked binary trees -/

namespace BinaryTree

/-- A ranking on an ordered rooted binary tree `t` with `n = t.numLeaves` leaves: a map
`rank : V(t) → {1, ..., n}` taking value `n` on all leaves, injective on internal (binary)
vertices, and strictly increasing along proper ancestry. -/
@[ext]
structure Ranking (t : BinaryTree Unit) : Type where
  /-- Rank assigned to each vertex of `t.toUnaryBinaryTree`. -/
  rank : t.toUnaryBinaryTree.Node → ℕ
  /-- Every rank is at least `1`. -/
  rank_pos : ∀ u, 1 ≤ rank u
  /-- Every rank is at most `t.numLeaves`. -/
  rank_le : ∀ u, rank u ≤ t.numLeaves
  /-- Every leaf receives rank `t.numLeaves`. -/
  rank_leaf : ∀ u, u.isLeaf → rank u = t.numLeaves
  /-- Distinct internal (binary) vertices receive distinct ranks. -/
  rank_inj_internal : ∀ u v, u.isBinary → v.isBinary → rank u = rank v → u = v
  /-- Proper ancestors receive strictly smaller ranks than their descendants. -/
  rank_lt_of_isProperAncestor : ∀ u v, UnaryBinaryTree.IsProperAncestor u v → rank u < rank v

namespace Ranking

variable {t : BinaryTree Unit}

/-- Every internal (binary) vertex of a ranked binary tree has rank strictly less than
`t.numLeaves`. -/
theorem rank_lt_of_isBinary (π : Ranking t) {u : t.toUnaryBinaryTree.Node} (hu : u.isBinary) :
    π.rank u < t.numLeaves := by
  let ℓ := u.leftmostLeaf
  have hanc : UnaryBinaryTree.IsAncestor u ℓ.1 :=
    (UnaryBinaryTree.Node.mem_leafList_iff).1 u.leftmostLeaf_mem_leafList
  have hne : u ≠ ℓ.1 := fun heq ↦ UnaryBinaryTree.not_isLeaf_and_isBinary u ⟨heq ▸ ℓ.2, hu⟩
  have hlt := π.rank_lt_of_isProperAncestor u ℓ.1 ⟨hanc, hne⟩
  rwa [π.rank_leaf ℓ.1 ℓ.2] at hlt

/-- For every `k` with `1 ≤ k < t.numLeaves`, there is a unique internal (binary) vertex of `t`
with rank `k`. -/
theorem existsUnique_internal_with_rank (π : Ranking t) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < t.numLeaves) :
    ∃! u : t.toUnaryBinaryTree.Node, u.isBinary ∧ π.rank u = k := by
  let B : Finset t.toUnaryBinaryTree.Node := Finset.univ.filter fun u ↦ u.isBinary
  let I : Finset ℕ := Finset.Ico 1 t.numLeaves
  have hmaps : Set.MapsTo π.rank (B : Set t.toUnaryBinaryTree.Node) (I : Set ℕ) := by
    intro u hu; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B] at hu
    simp only [Finset.mem_coe, Finset.mem_Ico, I]; exact ⟨π.rank_pos u, π.rank_lt_of_isBinary hu⟩
  have hinj : Set.InjOn π.rank (B : Set t.toUnaryBinaryTree.Node) := by
    intro u hu v hv heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B] at hu hv
    exact π.rank_inj_internal u v hu hv heq
  have hcard : I.card ≤ B.card := by
    have hB : B.card = t.toUnaryBinaryTree.numBinary :=
      UnaryBinaryTree.card_filter_isBinary t.toUnaryBinaryTree
    have hL : t.toUnaryBinaryTree.numLeaves = t.toUnaryBinaryTree.numBinary + 1 :=
      t.toUnaryBinaryTree.numLeaves_eq_numBinary_add_one
    rw [toUnaryBinaryTree_numLeaves] at hL
    have hI : I.card = t.numLeaves - 1 := Nat.card_Ico 1 t.numLeaves; omega
  have hsurj := Finset.surjOn_of_injOn_of_card_le π.rank hmaps hinj hcard
  rcases hsurj (by simp only [Finset.mem_coe, Finset.mem_Ico, I]; exact ⟨hk1, hkn⟩) with
    ⟨u, huB, hur⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B] at huB
  exact ⟨u, ⟨huB, hur⟩, fun v ⟨hvB, hvr⟩ ↦ π.rank_inj_internal v u hvB huB (hvr.trans hur.symm)⟩

/-- In any ranked binary tree with more than one leaf, the root has rank `1`. -/
theorem rank_root (π : Ranking t) (h : 1 < t.numLeaves) :
    π.rank (UnaryBinaryTree.Node.root t.toUnaryBinaryTree) = 1 := by
  rcases π.existsUnique_internal_with_rank (le_refl 1) h with ⟨u, ⟨_, hur⟩, _⟩
  by_cases hru : UnaryBinaryTree.Node.root t.toUnaryBinaryTree = u
  · rw [hru, hur]
  · have := π.rank_lt_of_isProperAncestor (UnaryBinaryTree.Node.root t.toUnaryBinaryTree) u
      ⟨UnaryBinaryTree.root_isAncestor u, hru⟩
    have := π.rank_pos (UnaryBinaryTree.Node.root t.toUnaryBinaryTree); omega

/-- In any ranked binary tree (including a single leaf), the root has rank `1`. -/
theorem rank_root_eq_one (π : Ranking t) :
    π.rank (UnaryBinaryTree.Node.root t.toUnaryBinaryTree) = 1 := by
  by_cases h : 1 < t.numLeaves
  · exact π.rank_root h
  · have h1 : t.numLeaves = 1 := by have := t.numLeaves_pos; omega
    have hnil : t = .nil := by
      cases t with
      | nil => rfl
      | node _ l r => have := l.numLeaves_pos; have := r.numLeaves_pos; simp at h1; omega
    subst hnil; exact π.rank_leaf (UnaryBinaryTree.Node.root _) rfl

/-! ### Time-sliced unary-binary tree `T_π` -/

/-- For a binary vertex `u`, its left child has rank at least `π.rank u + 1`. -/
theorem rank_succ_le_leftChild (π : Ranking t) {u : t.toUnaryBinaryTree.Node}
    (hb : u.isBinary) : π.rank u + 1 ≤ π.rank (u.leftChild hb) :=
  π.rank_lt_of_isProperAncestor u (u.leftChild hb)
    (UnaryBinaryTree.isProperAncestor_of_isChild (UnaryBinaryTree.Node.parent?_leftChild u hb))

/-- For a binary vertex `u`, its right child has rank at least `π.rank u + 1`. -/
theorem rank_succ_le_rightChild (π : Ranking t) {u : t.toUnaryBinaryTree.Node}
    (hb : u.isBinary) : π.rank u + 1 ≤ π.rank (u.rightChild hb) :=
  π.rank_lt_of_isProperAncestor u (u.rightChild hb)
    (UnaryBinaryTree.isProperAncestor_of_isChild (UnaryBinaryTree.Node.parent?_rightChild u hb))

/-- Recursive construction of the time-sliced subtree rooted at vertex `u` starting at time slice
`s ≤ π.rank u`. Edges spanning multiple time slices are subdivided by `UnaryBinaryTree.unary`. -/
def slicedSubtree (π : Ranking t) (u : t.toUnaryBinaryTree.Node) (s : ℕ) (hs : s ≤ π.rank u) :
    UnaryBinaryTree :=
  if hlt : s < π.rank u then
    .unary (slicedSubtree π u (s + 1) hlt)
  else if hb : u.isBinary then
    have hseq : s = π.rank u := le_antisymm hs (not_lt.1 hlt)
    .binary (slicedSubtree π (u.leftChild hb) (s + 1) (hseq ▸ π.rank_succ_le_leftChild hb))
      (slicedSubtree π (u.rightChild hb) (s + 1) (hseq ▸ π.rank_succ_le_rightChild hb))
  else
    .leaf
termination_by t.numLeaves - s
decreasing_by
  · have := π.rank_le u; omega
  · have := π.rank_lt_of_isBinary hb; omega
  · have := π.rank_lt_of_isBinary hb; omega

/-- Evaluation of `slicedSubtree` when `s < π.rank u`. -/
theorem slicedSubtree_of_lt (π : Ranking t) (u : t.toUnaryBinaryTree.Node) (s : ℕ)
    (hs : s ≤ π.rank u) (hlt : s < π.rank u) :
    π.slicedSubtree u s hs = .unary (π.slicedSubtree u (s + 1) hlt) := by
  rw [slicedSubtree]; simp [hlt]

/-- Evaluation of `slicedSubtree` when `s = π.rank u` and `u` is binary. -/
theorem slicedSubtree_of_eq_binary (π : Ranking t) (u : t.toUnaryBinaryTree.Node) (s : ℕ)
    (hs : s ≤ π.rank u) (heq : s = π.rank u) (hb : u.isBinary)
    (hlt_l : s + 1 ≤ π.rank (u.leftChild hb)) (hlt_r : s + 1 ≤ π.rank (u.rightChild hb)) :
    π.slicedSubtree u s hs =
      .binary (π.slicedSubtree (u.leftChild hb) (s + 1) hlt_l)
        (π.slicedSubtree (u.rightChild hb) (s + 1) hlt_r) := by
  rw [slicedSubtree]; subst heq; simp only [lt_self_iff_false, ↓reduceDIte, hb]

/-- Evaluation of `slicedSubtree` when `s = π.rank u` and `u` is a leaf. -/
theorem slicedSubtree_of_eq_leaf (π : Ranking t) (u : t.toUnaryBinaryTree.Node) (s : ℕ)
    (hs : s ≤ π.rank u) (heq : s = π.rank u) (hl : u.isLeaf) :
    π.slicedSubtree u s hs = .leaf := by
  have hnb : ¬ u.isBinary := fun hb ↦ UnaryBinaryTree.not_isLeaf_and_isBinary u ⟨hl, hb⟩
  rw [slicedSubtree]; subst heq; simp only [lt_self_iff_false, ↓reduceDIte, hnb]

/-- The time-sliced unary-binary tree `T_π` associated to a ranked binary tree `π`. -/
def slicedTree (π : Ranking t) : UnaryBinaryTree :=
  π.slicedSubtree (UnaryBinaryTree.Node.root t.toUnaryBinaryTree) 1
    (π.rank_pos (UnaryBinaryTree.Node.root t.toUnaryBinaryTree))

theorem slicedTree_def (π : Ranking t) :
    π.slicedTree = π.slicedSubtree (UnaryBinaryTree.Node.root t.toUnaryBinaryTree) 1
      (π.rank_pos (UnaryBinaryTree.Node.root t.toUnaryBinaryTree)) := rfl

private lemma isLeaf_of_rank_eq_numLeaves (π : Ranking t) {u : t.toUnaryBinaryTree.Node}
    (h : π.rank u = t.numLeaves) : u.isLeaf :=
  (UnaryBinaryTree.isLeaf_or_isBinary_of_isBinary (isBinary_toUnaryBinaryTree t) u).resolve_right
    fun hb ↦ by have := π.rank_lt_of_isBinary hb; omega

private lemma numLeaves_slicedSubtree_aux (π : Ranking t) :
    ∀ d (u : t.toUnaryBinaryTree.Node) (s : ℕ) (hs : s ≤ π.rank u),
      t.numLeaves - s = d → (π.slicedSubtree u s hs).numLeaves = u.subtree.numLeaves := by
  intro d; induction d with
  | zero =>
    intro u s hs hd; have hle := π.rank_le u
    have hl : u.isLeaf := π.isLeaf_of_rank_eq_numLeaves (by omega)
    rw [π.slicedSubtree_of_eq_leaf u s hs (by omega) hl, (UnaryBinaryTree.Node.isLeaf_iff u).1 hl]
  | succ d ih =>
    intro u s hs hd
    by_cases hlt : s < π.rank u
    · rw [π.slicedSubtree_of_lt u s hs hlt, UnaryBinaryTree.numLeaves_unary]
      exact ih u (s + 1) hlt (by omega)
    · have hseq : s = π.rank u := by omega
      rcases UnaryBinaryTree.isLeaf_or_isBinary_of_isBinary (isBinary_toUnaryBinaryTree t) u with
        hl | hb
      · rw [π.slicedSubtree_of_eq_leaf u s hs hseq hl, (UnaryBinaryTree.Node.isLeaf_iff u).1 hl]
      · have hlt_l : s + 1 ≤ π.rank (u.leftChild hb) := hseq ▸ π.rank_succ_le_leftChild hb
        have hlt_r : s + 1 ≤ π.rank (u.rightChild hb) := hseq ▸ π.rank_succ_le_rightChild hb
        rw [π.slicedSubtree_of_eq_binary u s hs hseq hb hlt_l hlt_r,
          UnaryBinaryTree.numLeaves_binary,
          ih (u.leftChild hb) (s + 1) hlt_l (by omega),
          ih (u.rightChild hb) (s + 1) hlt_r (by omega)]
        rcases (UnaryBinaryTree.Node.isBinary_iff u).1 hb with ⟨l, r, hlr⟩
        rw [UnaryBinaryTree.Node.subtree_leftChild hlr hb,
          UnaryBinaryTree.Node.subtree_rightChild hlr hb, hlr, UnaryBinaryTree.numLeaves_binary]

/-- The time-sliced tree `π.slicedTree` has the same number of leaves as `t`. -/
@[simp, grind =] theorem numLeaves_slicedTree (π : Ranking t) :
    π.slicedTree.numLeaves = t.numLeaves := by
  rw [slicedTree_def, numLeaves_slicedSubtree_aux π (t.numLeaves - 1) _ 1 _ rfl,
    UnaryBinaryTree.Node.subtree_root, toUnaryBinaryTree_numLeaves]

private lemma validPath_depth_and_isLeaf_slicedSubtree (π : Ranking t) :
    ∀ d (u : t.toUnaryBinaryTree.Node) (s : ℕ) (hs : s ≤ π.rank u),
      t.numLeaves - s = d →
      ∀ p : List UnaryBinaryTree.Step, (π.slicedSubtree u s hs).validPath p = true →
        p.length + s ≤ t.numLeaves ∧
          ((π.slicedSubtree u s hs).subtreeAt p = .leaf ↔ p.length + s = t.numLeaves) := by
  intro d; induction d with
  | zero =>
    intro u s hs hd p hp; have hle := π.rank_le u
    have hl : u.isLeaf := π.isLeaf_of_rank_eq_numLeaves (by omega)
    rw [π.slicedSubtree_of_eq_leaf u s hs (by omega) hl] at hp ⊢
    cases p with | nil => simp; omega | cons _ _ => simp at hp
  | succ d ih =>
    intro u s hs hd p hp
    by_cases hlt : s < π.rank u
    · rw [π.slicedSubtree_of_lt u s hs hlt] at hp ⊢
      cases p with
      | nil => have := π.rank_le u; simp; omega
      | cons step ps => cases step with
        | unary =>
          have hih := ih u (s + 1) hlt (by omega) ps hp
          simp only [List.length_cons, UnaryBinaryTree.subtreeAt_unary_cons_unary]
          exact ⟨by omega, by rw [hih.2]; omega⟩
        | left | right => simp at hp
    · have hseq : s = π.rank u := by omega
      rcases UnaryBinaryTree.isLeaf_or_isBinary_of_isBinary (isBinary_toUnaryBinaryTree t) u with
        hl | hb
      · rw [π.slicedSubtree_of_eq_leaf u s hs hseq hl] at hp ⊢
        have := π.rank_leaf u hl
        cases p with | nil => simp; omega | cons _ _ => simp at hp
      · have hlt_l : s + 1 ≤ π.rank (u.leftChild hb) := hseq ▸ π.rank_succ_le_leftChild hb
        have hlt_r : s + 1 ≤ π.rank (u.rightChild hb) := hseq ▸ π.rank_succ_le_rightChild hb
        rw [π.slicedSubtree_of_eq_binary u s hs hseq hb hlt_l hlt_r] at hp ⊢
        cases p with
        | nil => have := π.rank_lt_of_isBinary hb; simp; omega
        | cons step ps => cases step with
          | unary => simp at hp
          | left =>
            have hih := ih (u.leftChild hb) (s + 1) hlt_l (by omega) ps hp
            simp only [List.length_cons, UnaryBinaryTree.subtreeAt_binary_cons_left]
            exact ⟨by omega, by rw [hih.2]; omega⟩
          | right =>
            have hih := ih (u.rightChild hb) (s + 1) hlt_r (by omega) ps hp
            simp only [List.length_cons, UnaryBinaryTree.subtreeAt_binary_cons_right]
            exact ⟨by omega, by rw [hih.2]; omega⟩

/-- Every vertex of `π.slicedTree` has depth strictly less than `t.numLeaves`. -/
theorem depth_lt_numLeaves (π : Ranking t) (v : π.slicedTree.Node) :
    v.1.length < t.numLeaves := by
  have := (validPath_depth_and_isLeaf_slicedSubtree π (t.numLeaves - 1) _ 1 _ rfl v.1 v.2).1; omega

/-- A vertex of `π.slicedTree` is a leaf if and only if its time slice `v.1.length + 1` equals
`t.numLeaves`. -/
theorem isLeaf_slicedTree_iff (π : Ranking t) (v : π.slicedTree.Node) :
    v.isLeaf ↔ v.1.length + 1 = t.numLeaves :=
  (validPath_depth_and_isLeaf_slicedSubtree π (t.numLeaves - 1) _ 1 _ rfl v.1 v.2).2

/-! ### Time slices, unique binary vertex per slice, and total vertex count -/

/-- The `s`-th time slice of `π.slicedTree`, consisting of all vertices at depth `s - 1`
(i.e., `v.1.length + 1 = s`). -/
def sliceFinset (π : Ranking t) (s : ℕ) : Finset π.slicedTree.Node :=
  Finset.univ.filter fun v : π.slicedTree.Node ↦ v.1.length + 1 = s

theorem sliceFinset_def (π : Ranking t) (s : ℕ) :
    π.sliceFinset s = Finset.univ.filter (fun v : π.slicedTree.Node ↦ v.1.length + 1 = s) := rfl

@[simp, grind =] theorem mem_sliceFinset_iff (π : Ranking t) {s : ℕ} {v : π.slicedTree.Node} :
    v ∈ π.sliceFinset s ↔ v.1.length + 1 = s := by simp [sliceFinset_def]

private lemma isAncestor_binary_iff {u w : t.toUnaryBinaryTree.Node} (hu : u.isBinary) :
    UnaryBinaryTree.IsAncestor u w ↔
      w = u ∨ UnaryBinaryTree.IsAncestor (u.leftChild hu) w ∨
        UnaryBinaryTree.IsAncestor (u.rightChild hu) w := by
  constructor
  · rintro ⟨q, hq⟩; cases q with
    | nil => exact Or.inl (UnaryBinaryTree.Node.ext (by simpa using hq.symm))
    | cons step qs =>
      rcases (UnaryBinaryTree.Node.isBinary_iff u).1 hu with ⟨l, r, hlr⟩
      have hw := w.2
      rw [← hq, UnaryBinaryTree.validPath_append u.2, ← UnaryBinaryTree.Node.subtree_def, hlr] at hw
      cases step with
      | unary => simp at hw
      | left => exact Or.inr (Or.inl ⟨qs, by simpa [UnaryBinaryTree.Node.leftChild_val] using hq⟩)
      | right => exact Or.inr (Or.inr ⟨qs, by simpa [UnaryBinaryTree.Node.rightChild_val] using hq⟩)
  · rintro (h | hl | hr)
    · subst h; exact UnaryBinaryTree.isAncestor_refl _
    · exact UnaryBinaryTree.isAncestor_trans (UnaryBinaryTree.isProperAncestor_of_isChild
        (UnaryBinaryTree.Node.parent?_leftChild u hu)).1 hl
    · exact UnaryBinaryTree.isAncestor_trans (UnaryBinaryTree.isProperAncestor_of_isChild
        (UnaryBinaryTree.Node.parent?_rightChild u hu)).1 hr

private lemma eq_of_isAncestor_leaf {u w : t.toUnaryBinaryTree.Node} (hl : u.isLeaf)
    (hanc : UnaryBinaryTree.IsAncestor u w) : w = u := by
  rcases hanc with ⟨q, hq⟩; cases q with
  | nil => exact UnaryBinaryTree.Node.ext (by simpa using hq.symm)
  | cons _ _ =>
    have hw := w.2
    rw [← hq, UnaryBinaryTree.validPath_append u.2, ← UnaryBinaryTree.Node.subtree_def,
      (UnaryBinaryTree.Node.isLeaf_iff u).1 hl] at hw
    simp at hw

private lemma countBinaryAtDepth_slicedSubtree (π : Ranking t) :
    ∀ d (u : t.toUnaryBinaryTree.Node) (s : ℕ) (hs : s ≤ π.rank u) (k : ℕ),
      t.numLeaves - s = d →
      (π.slicedSubtree u s hs).countBinaryAtDepth k =
        (Finset.univ.filter fun w : t.toUnaryBinaryTree.Node ↦
          UnaryBinaryTree.IsAncestor u w ∧ w.isBinary ∧ π.rank w = s + k).card := by
  intro d; induction d with
  | zero =>
    intro u s hs k hd; have hle := π.rank_le u
    have hl : u.isLeaf := π.isLeaf_of_rank_eq_numLeaves (by omega)
    rw [π.slicedSubtree_of_eq_leaf u s hs (by omega) hl, UnaryBinaryTree.countBinaryAtDepth]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨hanc, hwb, _⟩
    exact UnaryBinaryTree.not_isLeaf_and_isBinary u ⟨hl, eq_of_isAncestor_leaf hl hanc ▸ hwb⟩
  | succ d ih =>
    intro u s hs k hd
    by_cases hlt : s < π.rank u
    · rw [π.slicedSubtree_of_lt u s hs hlt]; cases k with
      | zero =>
        rw [UnaryBinaryTree.countBinaryAtDepth]
        symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ ⟨hanc, _, hwr⟩
        by_cases hwu : w = u
        · rw [hwu] at hwr; omega
        · have := π.rank_lt_of_isProperAncestor u w ⟨hanc, fun h ↦ hwu h.symm⟩; omega
      | succ k' =>
        rw [UnaryBinaryTree.countBinaryAtDepth, ih u (s + 1) hlt k' (by omega)]
        congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hadd : s + 1 + k' = s + (k' + 1) := by omega
        rw [hadd]
    · have hseq : s = π.rank u := by omega
      rcases UnaryBinaryTree.isLeaf_or_isBinary_of_isBinary (isBinary_toUnaryBinaryTree t) u with
        hl | hb
      · rw [π.slicedSubtree_of_eq_leaf u s hs hseq hl, UnaryBinaryTree.countBinaryAtDepth]
        symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ ⟨hanc, hwb, _⟩
        exact UnaryBinaryTree.not_isLeaf_and_isBinary u ⟨hl, eq_of_isAncestor_leaf hl hanc ▸ hwb⟩
      · have hlt_l : s + 1 ≤ π.rank (u.leftChild hb) := hseq ▸ π.rank_succ_le_leftChild hb
        have hlt_r : s + 1 ≤ π.rank (u.rightChild hb) := hseq ▸ π.rank_succ_le_rightChild hb
        rw [π.slicedSubtree_of_eq_binary u s hs hseq hb hlt_l hlt_r]; cases k with
        | zero =>
          rw [UnaryBinaryTree.countBinaryAtDepth]
          have hset : (Finset.univ.filter fun w : t.toUnaryBinaryTree.Node ↦
              UnaryBinaryTree.IsAncestor u w ∧ w.isBinary ∧ π.rank w = s + 0) = {u} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨_, hwb, hwr⟩ ↦ π.rank_inj_internal w u hwb hb (by omega),
              fun hwu ↦ by subst hwu; exact ⟨UnaryBinaryTree.isAncestor_refl _, hb, by omega⟩⟩
          rw [hset, Finset.card_singleton]
        | succ k' =>
          rw [UnaryBinaryTree.countBinaryAtDepth,
            ih (u.leftChild hb) (s + 1) hlt_l k' (by omega),
            ih (u.rightChild hb) (s + 1) hlt_r k' (by omega)]
          have hadd : s + 1 + k' = s + (k' + 1) := by omega
          simp only [hadd]
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext w
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [isAncestor_binary_iff hb]
            exact ⟨fun h ↦ h.elim (fun ⟨hl, hb', hr⟩ ↦ ⟨Or.inr (Or.inl hl), hb', hr⟩)
                (fun ⟨hr, hb', hwr⟩ ↦ ⟨Or.inr (Or.inr hr), hb', hwr⟩),
              fun ⟨h, hb', hwr⟩ ↦ by rcases h with rfl | hl | hr
                                     · omega
                                     · exact Or.inl ⟨hl, hb', hwr⟩
                                     · exact Or.inr ⟨hr, hb', hwr⟩⟩
          · rw [Finset.disjoint_left]; intro w hwL hwR
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwL hwR
            rcases hwL.1 with ⟨qL, hqL⟩; rcases hwR.1 with ⟨qR, hqR⟩
            rw [UnaryBinaryTree.Node.leftChild_val] at hqL
            rw [UnaryBinaryTree.Node.rightChild_val] at hqR
            have heq := hqL.trans hqR.symm; simp [List.append_assoc] at heq

/-- For every `1 ≤ s < t.numLeaves`, the `s`-th time slice of `π.slicedTree` contains a unique
binary vertex. -/
theorem existsUnique_isBinary_in_slice (π : Ranking t) {s : ℕ} (hs1 : 1 ≤ s)
    (hsn : s < t.numLeaves) :
    ∃! v : π.slicedTree.Node, v ∈ π.sliceFinset s ∧ v.isBinary := by
  have hcard : (Finset.univ.filter fun v : π.slicedTree.Node ↦
      v.isBinary ∧ v.1.length = s - 1).card = 1 := by
    rw [UnaryBinaryTree.card_filter_isBinary_depth, slicedTree_def,
      countBinaryAtDepth_slicedSubtree π (t.numLeaves - 1) _ 1 _ (s - 1) rfl]
    rcases π.existsUnique_internal_with_rank hs1 hsn with ⟨u, ⟨hub, hur⟩, huuniq⟩
    have hset : (Finset.univ.filter fun w : t.toUnaryBinaryTree.Node ↦
        UnaryBinaryTree.IsAncestor (UnaryBinaryTree.Node.root t.toUnaryBinaryTree) w ∧
          w.isBinary ∧ π.rank w = 1 + (s - 1)) = {u} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        UnaryBinaryTree.root_isAncestor]
      have hs' : 1 + (s - 1) = s := by omega
      rw [hs']; exact ⟨fun hw ↦ huuniq w hw, fun hwu ↦ hwu ▸ ⟨hub, hur⟩⟩
    rw [hset, Finset.card_singleton]
  rcases Finset.card_eq_one.1 hcard with ⟨v, hv⟩
  refine ⟨v, ?_, ?_⟩
  · have hmem : v ∈ Finset.univ.filter fun w : π.slicedTree.Node ↦
        w.isBinary ∧ w.1.length = s - 1 := by rw [hv]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact ⟨(π.mem_sliceFinset_iff).2 (by omega), hmem.1⟩
  · rintro w ⟨hws, hwb⟩
    have hmem : w ∈ Finset.univ.filter fun z : π.slicedTree.Node ↦
        z.isBinary ∧ z.1.length = s - 1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := (π.mem_sliceFinset_iff).1 hws; exact ⟨hwb, by omega⟩
    rw [hv, Finset.mem_singleton] at hmem; exact hmem

/-- Every non-binary vertex in time slice `s` (`1 ≤ s < t.numLeaves`) is unary. -/
theorem isUnary_of_mem_sliceFinset_of_not_isBinary (π : Ranking t) {s : ℕ}
    (hsn : s < t.numLeaves) {v : π.slicedTree.Node} (hv : v ∈ π.sliceFinset s)
    (hnb : ¬ v.isBinary) : v.isUnary := by
  have hnl : ¬ v.isLeaf := by
    rw [π.isLeaf_slicedTree_iff]; have := (π.mem_sliceFinset_iff).1 hv; omega
  exact match v.isLeaf_or_isUnary_or_isBinary with
    | Or.inl hl => False.elim (hnl hl)
    | Or.inr (Or.inl hu) => hu
    | Or.inr (Or.inr hb) => False.elim (hnb hb)

/-- Every vertex in time slice `s` (`1 ≤ s < t.numLeaves`) other than the unique binary vertex is
unary. -/
theorem isUnary_of_mem_sliceFinset_ne (π : Ranking t) {s : ℕ} (hsn : s < t.numLeaves)
    {v b : π.slicedTree.Node} (hv : v ∈ π.sliceFinset s) (hb : b ∈ π.sliceFinset s)
    (hbb : b.isBinary) (hne : v ≠ b) : v.isUnary := by
  have hs1 : 1 ≤ s := by have := (π.mem_sliceFinset_iff).1 hv; omega
  refine π.isUnary_of_mem_sliceFinset_of_not_isBinary hsn hv fun hvb ↦ hne ?_
  rcases π.existsUnique_isBinary_in_slice hs1 hsn with ⟨u, _, huniq⟩
  exact (huniq v ⟨hv, hvb⟩).trans (huniq b ⟨hb, hbb⟩).symm

/-- The `s`-th time slice of `π.slicedTree` has cardinality `s` for every `1 ≤ s ≤ t.numLeaves`. -/
theorem card_sliceFinset (π : Ranking t) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ t.numLeaves) :
    (π.sliceFinset s).card = s := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hfilt : ∀ m, (π.sliceFinset (m + 1)).card = π.slicedTree.countAtDepth m := fun m ↦ by
    rw [← UnaryBinaryTree.card_filter_depth]; refine congrArg Finset.card ?_
    ext v; simp [sliceFinset_def]
  rw [hfilt]; induction k with
  | zero => cases π.slicedTree <;> rfl
  | succ k ih =>
    have hnoLeaf : ∀ v : π.slicedTree.Node, v.1.length = k → ¬ v.isLeaf := fun v hv ↦ by
      rw [π.isLeaf_slicedTree_iff]; omega
    rw [UnaryBinaryTree.countAtDepth_succ π.slicedTree k hnoLeaf, ih (by omega) (by omega)]
    have hbin : π.slicedTree.countBinaryAtDepth k = 1 := by
      rw [← UnaryBinaryTree.card_filter_isBinary_depth]
      rcases π.existsUnique_isBinary_in_slice (by omega : 1 ≤ k + 1) (by omega) with
        ⟨b, ⟨hbs, hbb⟩, hbuniq⟩
      have hset : (Finset.univ.filter fun v : π.slicedTree.Node ↦
          v.isBinary ∧ v.1.length = k) = {b} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hvb, hlen⟩ ↦ hbuniq v ⟨(π.mem_sliceFinset_iff).2 (by omega), hvb⟩,
          fun hvb ↦ hvb ▸ ⟨hbb, by have := (π.mem_sliceFinset_iff).1 hbs; omega⟩⟩
      rw [hset, Finset.card_singleton]
    omega

private lemma two_mul_sum_Icc_one (n : ℕ) : 2 * ∑ s ∈ Finset.Icc 1 n, s = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.mul_add, ih, ← Nat.add_mul, Nat.mul_comm]
    congr 1; omega

/-- Twice the total number of vertices in `π.slicedTree` equals `n (n + 1)` where
`n = t.numLeaves`. -/
theorem two_mul_totalNodes_slicedTree (π : Ranking t) :
    2 * π.slicedTree.totalNodes = t.numLeaves * (t.numLeaves + 1) := by
  have hcard : π.slicedTree.totalNodes = ∑ s ∈ Finset.Icc 1 t.numLeaves, s := by
    rw [← UnaryBinaryTree.card_node π.slicedTree, ← Finset.card_univ]
    have hfilt : (Finset.univ.filter fun v : π.slicedTree.Node ↦
        v.1.length + 1 ∈ Finset.Icc 1 t.numLeaves) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, iff_true]
      exact ⟨Nat.succ_pos _, π.depth_lt_numLeaves v⟩
    rw [← hfilt, ← Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
      (t := Finset.Icc 1 t.numLeaves) (g := fun v : π.slicedTree.Node ↦ v.1.length + 1)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs; exact π.card_sliceFinset hs.1 hs.2
  rw [hcard, two_mul_sum_Icc_one]

/-- The total number of vertices in `π.slicedTree` is `t.numLeaves * (t.numLeaves + 1) / 2`. -/
theorem totalNodes_slicedTree (π : Ranking t) :
    π.slicedTree.totalNodes = t.numLeaves * (t.numLeaves + 1) / 2 := by
  have := π.two_mul_totalNodes_slicedTree; omega

/-! ### Time-slice leaf partition and ancestor transitions -/

/-- The unique ancestor of leaf `ℓ` in time slice `s` (`1 ≤ s ≤ t.numLeaves`) of `π.slicedTree`,
obtained by taking the prefix of length `s - 1` of `ℓ`'s path. -/
def nodeAtSlice (π : Ranking t) (ℓ : UnaryBinaryTree.LeafNode π.slicedTree) (s : ℕ)
    (_hs1 : 1 ≤ s) (_hsn : s ≤ t.numLeaves) : π.slicedTree.Node :=
  ⟨ℓ.1.1.take (s - 1),
    UnaryBinaryTree.validPath_of_prefix (List.take_prefix (s - 1) ℓ.1.1) ℓ.1.2⟩

theorem nodeAtSlice_def (π : Ranking t) (ℓ : UnaryBinaryTree.LeafNode π.slicedTree) (s : ℕ)
    (hs1 : 1 ≤ s) (hsn : s ≤ t.numLeaves) :
    π.nodeAtSlice ℓ s hs1 hsn = ⟨ℓ.1.1.take (s - 1),
      UnaryBinaryTree.validPath_of_prefix (List.take_prefix (s - 1) ℓ.1.1) ℓ.1.2⟩ := rfl

@[simp, grind =] theorem nodeAtSlice_val (π : Ranking t)
    (ℓ : UnaryBinaryTree.LeafNode π.slicedTree) (s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ t.numLeaves) :
    (π.nodeAtSlice ℓ s hs1 hsn).1 = ℓ.1.1.take (s - 1) := rfl

/-- The time slice of `π.nodeAtSlice ℓ s hs1 hsn` is `s`. -/
@[grind =] theorem timeSlice_nodeAtSlice (π : Ranking t)
    (ℓ : UnaryBinaryTree.LeafNode π.slicedTree) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ t.numLeaves) :
    (π.nodeAtSlice ℓ s hs1 hsn).1.length + 1 = s := by
  have hlen : ℓ.1.1.length + 1 = t.numLeaves := (π.isLeaf_slicedTree_iff ℓ.1).1 ℓ.2
  rw [nodeAtSlice_val, List.length_take]; omega

/-- `π.nodeAtSlice ℓ s hs1 hsn` belongs to `π.sliceFinset s`. -/
theorem nodeAtSlice_mem_sliceFinset (π : Ranking t) (ℓ : UnaryBinaryTree.LeafNode π.slicedTree)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ t.numLeaves) :
    π.nodeAtSlice ℓ s hs1 hsn ∈ π.sliceFinset s :=
  (π.mem_sliceFinset_iff).2 (π.timeSlice_nodeAtSlice ℓ hs1 hsn)

/-- `π.nodeAtSlice ℓ s hs1 hsn` is an ancestor of `ℓ`. -/
theorem isAncestor_nodeAtSlice (π : Ranking t) (ℓ : UnaryBinaryTree.LeafNode π.slicedTree)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ t.numLeaves) :
    UnaryBinaryTree.IsAncestor (π.nodeAtSlice ℓ s hs1 hsn) ℓ.1 :=
  List.take_prefix (s - 1) ℓ.1.1

/-- Uniqueness of the ancestor of `ℓ` in time slice `s`: any ancestor `v` of `ℓ` with time slice
`s` equals `π.nodeAtSlice ℓ s hs1 hsn`. -/
theorem eq_nodeAtSlice_of_isAncestor (π : Ranking t) (ℓ : UnaryBinaryTree.LeafNode π.slicedTree)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ t.numLeaves) {v : π.slicedTree.Node}
    (hv : UnaryBinaryTree.IsAncestor v ℓ.1) (hs : v.1.length + 1 = s) :
    v = π.nodeAtSlice ℓ s hs1 hsn := by
  rcases hv with ⟨q, hq⟩; apply UnaryBinaryTree.Node.ext; rw [nodeAtSlice_val, ← hq]
  have hlen : s - 1 = v.1.length := by omega
  rw [hlen, List.take_left]

/-- At time slice `1`, `nodeAtSlice` returns the root of `π.slicedTree`. -/
@[simp, grind =] theorem nodeAtSlice_one (π : Ranking t)
    (ℓ : UnaryBinaryTree.LeafNode π.slicedTree) (hs1 : 1 ≤ 1) (hsn : 1 ≤ t.numLeaves) :
    π.nodeAtSlice ℓ 1 hs1 hsn = UnaryBinaryTree.Node.root π.slicedTree := by
  apply UnaryBinaryTree.Node.ext; simp

/-- At the final time slice `t.numLeaves`, `nodeAtSlice` returns the leaf `ℓ` itself. -/
@[simp, grind =] theorem nodeAtSlice_numLeaves (π : Ranking t)
    (ℓ : UnaryBinaryTree.LeafNode π.slicedTree) (hs1 : 1 ≤ t.numLeaves)
    (hsn : t.numLeaves ≤ t.numLeaves) :
    π.nodeAtSlice ℓ t.numLeaves hs1 hsn = ℓ.1 := by
  have hlen : ℓ.1.1.length + 1 = t.numLeaves := (π.isLeaf_slicedTree_iff ℓ.1).1 ℓ.2
  apply UnaryBinaryTree.Node.ext; rw [nodeAtSlice_val, List.take_of_length_le (by omega)]

/-- For any vertex `v` of `π.slicedTree`, applying `nodeAtSlice` to `v.leftmostLeaf` at `v`'s time
slice recovers `v`. -/
theorem nodeAtSlice_leftmostLeaf (π : Ranking t) (v : π.slicedTree.Node) :
    π.nodeAtSlice v.leftmostLeaf (v.1.length + 1) (Nat.succ_pos _) (π.depth_lt_numLeaves v) = v :=
  (π.eq_nodeAtSlice_of_isAncestor v.leftmostLeaf (Nat.succ_pos _) (π.depth_lt_numLeaves v)
    ((UnaryBinaryTree.Node.mem_leafList_iff).1 v.leftmostLeaf_mem_leafList) rfl).symm

/-- Single-step child transition for `nodeAtSlice`: for `1 ≤ s < t.numLeaves`,
`π.nodeAtSlice ℓ (s + 1)` is an immediate child of `π.nodeAtSlice ℓ s`, equal to `unaryChild` when
`π.nodeAtSlice ℓ s` is unary and equal to `leftChild` or `rightChild` when it is binary. -/
theorem nodeAtSlice_succ_child (π : Ranking t) (ℓ : UnaryBinaryTree.LeafNode π.slicedTree)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < t.numLeaves) :
    UnaryBinaryTree.IsChild (π.nodeAtSlice ℓ s hs1 hs.le)
      (π.nodeAtSlice ℓ (s + 1) (by omega) hs) ∧
    (∀ hu : (π.nodeAtSlice ℓ s hs1 hs.le).isUnary,
      π.nodeAtSlice ℓ (s + 1) (by omega) hs = (π.nodeAtSlice ℓ s hs1 hs.le).unaryChild hu) ∧
    (∀ hb : (π.nodeAtSlice ℓ s hs1 hs.le).isBinary,
      π.nodeAtSlice ℓ (s + 1) (by omega) hs = (π.nodeAtSlice ℓ s hs1 hs.le).leftChild hb ∨
      π.nodeAtSlice ℓ (s + 1) (by omega) hs = (π.nodeAtSlice ℓ s hs1 hs.le).rightChild hb) := by
  have hlen : ℓ.1.1.length + 1 = t.numLeaves := (π.isLeaf_slicedTree_iff ℓ.1).1 ℓ.2
  have hlt : s - 1 < ℓ.1.1.length := by omega
  have hchild : UnaryBinaryTree.IsChild (π.nodeAtSlice ℓ s hs1 hs.le)
      (π.nodeAtSlice ℓ (s + 1) (by omega) hs) := by
    rw [UnaryBinaryTree.isChild_iff_exists_step]
    refine ⟨ℓ.1.1[s - 1]'hlt, ?_⟩
    have hsucc : s + 1 - 1 = (s - 1) + 1 := by omega
    rw [nodeAtSlice_val, nodeAtSlice_val, hsucc, List.take_succ_eq_append_getElem hlt]
  exact ⟨hchild, fun hu ↦ (UnaryBinaryTree.isChild_iff_eq_unaryChild hu).1 hchild,
    fun hb ↦ (UnaryBinaryTree.isChild_iff_eq_leftChild_or_rightChild hb).1 hchild⟩

/-- Canonical left-to-right DFS numbering of the leaves of `π.slicedTree` by `Fin t.numLeaves`. -/
def leafEquivFin (π : Ranking t) : UnaryBinaryTree.LeafNode π.slicedTree ≃ Fin t.numLeaves :=
  (UnaryBinaryTree.leafEquivFin π.slicedTree).trans (finCongr π.numLeaves_slicedTree)

@[simp, grind =] theorem leafEquivFin_apply_val (π : Ranking t)
    (ℓ : UnaryBinaryTree.LeafNode π.slicedTree) :
    (π.leafEquivFin ℓ).1 = (UnaryBinaryTree.allLeaves π.slicedTree).idxOf ℓ := rfl

@[simp, grind =] theorem leafEquivFin_symm_apply (π : Ranking t) (i : Fin t.numLeaves) :
    π.leafEquivFin.symm i = (UnaryBinaryTree.allLeaves π.slicedTree)[i.1]'(by
      rw [UnaryBinaryTree.length_allLeaves, π.numLeaves_slicedTree]; exact i.2) := rfl

/-- The ancestor in time slice `s` of the `i`-th leaf (in left-to-right DFS order) of
`π.slicedTree`. -/
def nodeAtSliceByFin (π : Ranking t) (i : Fin t.numLeaves) (s : ℕ) (hs1 : 1 ≤ s)
    (hsn : s ≤ t.numLeaves) : π.slicedTree.Node :=
  π.nodeAtSlice (π.leafEquivFin.symm i) s hs1 hsn

theorem nodeAtSliceByFin_def (π : Ranking t) (i : Fin t.numLeaves) (s : ℕ) (hs1 : 1 ≤ s)
    (hsn : s ≤ t.numLeaves) :
    π.nodeAtSliceByFin i s hs1 hsn = π.nodeAtSlice (π.leafEquivFin.symm i) s hs1 hsn := rfl

@[simp, grind =] theorem timeSlice_nodeAtSliceByFin (π : Ranking t) (i : Fin t.numLeaves)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ t.numLeaves) :
    (π.nodeAtSliceByFin i s hs1 hsn).1.length + 1 = s :=
  π.timeSlice_nodeAtSlice (π.leafEquivFin.symm i) hs1 hsn

@[simp, grind =] theorem nodeAtSliceByFin_one (π : Ranking t) (i : Fin t.numLeaves)
    (hs1 : 1 ≤ 1) (hsn : 1 ≤ t.numLeaves) :
    π.nodeAtSliceByFin i 1 hs1 hsn = UnaryBinaryTree.Node.root π.slicedTree :=
  π.nodeAtSlice_one (π.leafEquivFin.symm i) hs1 hsn

@[simp, grind =] theorem nodeAtSliceByFin_numLeaves (π : Ranking t) (i : Fin t.numLeaves)
    (hs1 : 1 ≤ t.numLeaves) (hsn : t.numLeaves ≤ t.numLeaves) :
    π.nodeAtSliceByFin i t.numLeaves hs1 hsn = (π.leafEquivFin.symm i).1 :=
  π.nodeAtSlice_numLeaves (π.leafEquivFin.symm i) hs1 hsn

/-- Every vertex `v` of `π.slicedTree` is of the form `π.nodeAtSliceByFin i (v.1.length + 1)` for
some leaf index `i : Fin t.numLeaves` (namely the index of `v.leftmostLeaf`). -/
theorem exists_fin_nodeAtSliceByFin (π : Ranking t) (v : π.slicedTree.Node) :
    ∃ i : Fin t.numLeaves,
      π.nodeAtSliceByFin i (v.1.length + 1) (Nat.succ_pos _) (π.depth_lt_numLeaves v) = v :=
  ⟨π.leafEquivFin v.leftmostLeaf, by
    rw [nodeAtSliceByFin_def, Equiv.symm_apply_apply]; exact π.nodeAtSlice_leftmostLeaf v⟩

/-! ### Time-slice incomparability finsets -/

/-- The finset of vertices in the same time slice as `v` and distinct from `v`. -/
def sliceIncompFinset (π : Ranking t) (v : π.slicedTree.Node) : Finset π.slicedTree.Node :=
  π.sliceFinset (v.1.length + 1) \ {v}

theorem sliceIncompFinset_def (π : Ranking t) (v : π.slicedTree.Node) :
    π.sliceIncompFinset v = π.sliceFinset (v.1.length + 1) \ {v} := rfl

@[simp, grind =] theorem mem_sliceIncompFinset_iff (π : Ranking t) {v w : π.slicedTree.Node} :
    w ∈ π.sliceIncompFinset v ↔ w.1.length = v.1.length ∧ w ≠ v := by simp [sliceIncompFinset_def]

/-- The cardinality of `π.sliceIncompFinset v` equals `v.1.length` (one less than its time slice
index). -/
theorem card_sliceIncompFinset (π : Ranking t) (v : π.slicedTree.Node) :
    (π.sliceIncompFinset v).card = v.1.length := by
  rw [sliceIncompFinset_def, Finset.sdiff_singleton_eq_erase,
    Finset.card_erase_of_mem ((π.mem_sliceFinset_iff).2 rfl),
    π.card_sliceFinset (Nat.succ_pos _) (π.depth_lt_numLeaves v)]; omega

/-- Every vertex in `π.sliceIncompFinset v` is incomparable to `v` in `π.slicedTree`. -/
theorem incomparable_of_mem_sliceIncompFinset (π : Ranking t) {v w : π.slicedTree.Node}
    (hw : w ∈ π.sliceIncompFinset v) : UnaryBinaryTree.Incomparable v w := by
  rcases (π.mem_sliceIncompFinset_iff).1 hw with ⟨hlen, hne⟩
  exact ⟨fun hvw ↦ hne (UnaryBinaryTree.Node.ext (List.IsPrefix.eq_of_length hvw hlen.symm)).symm,
    fun hwv ↦ hne (UnaryBinaryTree.Node.ext (List.IsPrefix.eq_of_length hwv hlen))⟩

private lemma three_mul_sum_Icc_mul_pred (n : ℕ) :
    3 * ∑ s ∈ Finset.Icc 1 n, s * (s - 1) = n * (n - 1) * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 + 1 - 1 = m + 1 := rfl
      have h2 : m + 1 - 1 = m := rfl
      rw [h1, h2]
      have hL : 3 * ((m + 1 + 1) * (m + 1)) = 3 * ((m + 1) * (m + 1 + 1)) := by
        rw [Nat.mul_comm (m + 1 + 1) (m + 1)]
      have hR : (m + 1) * m * (m + 1 + 1) = m * ((m + 1) * (m + 1 + 1)) := by
        rw [Nat.mul_comm (m + 1) m, Nat.mul_assoc]
      rw [hL, hR, ← Nat.add_mul, Nat.mul_comm (3 + m)]
      have h3 : 3 + m = m + 1 + 1 + 1 := by omega
      rw [h3, Nat.mul_comm (m + 1) (m + 1 + 1)]

/-- Exact cubic formula for the sum of same-slice incomparability sizes across all vertices of
`π.slicedTree`: `3 * ∑ v, #(sliceIncompFinset π v) = n (n - 1) (n + 1)`. -/
theorem three_mul_sum_card_sliceIncompFinset (π : Ranking t) :
    3 * ∑ v : π.slicedTree.Node, (π.sliceIncompFinset v).card =
      t.numLeaves * (t.numLeaves - 1) * (t.numLeaves + 1) := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset π.slicedTree.Node),
      v.1.length + 1 ∈ Finset.Icc 1 t.numLeaves := fun v _ ↦ by
    simp only [Finset.mem_Icc]; exact ⟨Nat.succ_pos _, π.depth_lt_numLeaves v⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hinner : ∑ s ∈ Finset.Icc 1 t.numLeaves,
        ∑ v ∈ Finset.univ.filter (fun v : π.slicedTree.Node ↦ v.1.length + 1 = s),
          (π.sliceIncompFinset v).card = ∑ s ∈ Finset.Icc 1 t.numLeaves, s * (s - 1) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    have hconst : ∑ v ∈ Finset.univ.filter (fun v : π.slicedTree.Node ↦ v.1.length + 1 = s),
          (π.sliceIncompFinset v).card = ∑ _v ∈ π.sliceFinset s, (s - 1) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [π.card_sliceIncompFinset v]; have := (π.mem_sliceFinset_iff).1 hv; omega
    rw [hconst, Finset.sum_const, smul_eq_mul, π.card_sliceFinset hs.1 hs.2]
  rw [hinner, three_mul_sum_Icc_mul_pred]

/-- The sum of same-slice incomparability sizes over all vertices of `π.slicedTree` is at most
`t.numLeaves ^ 3`. -/
theorem sum_card_sliceIncompFinset_le (π : Ranking t) :
    ∑ v : π.slicedTree.Node, (π.sliceIncompFinset v).card ≤ t.numLeaves ^ 3 := by
  have h3 := π.three_mul_sum_card_sliceIncompFinset
  have hbound : t.numLeaves * (t.numLeaves - 1) * (t.numLeaves + 1) ≤ t.numLeaves ^ 3 := by
    cases hn : t.numLeaves with
    | zero => simp
    | succ m =>
      have hsq : m * (m + 2) ≤ (m + 1) * (m + 1) := by
        have : m * (m + 2) + 1 = (m + 1) * (m + 1) := by simp [Nat.mul_add, Nat.add_mul]; omega
        omega
      calc (m + 1) * (m + 1 - 1) * (m + 1 + 1)
          = (m + 1) * (m * (m + 2)) := by rw [Nat.add_sub_cancel, Nat.mul_assoc]
        _ ≤ (m + 1) * ((m + 1) * (m + 1)) := Nat.mul_le_mul_left (m + 1) hsq
        _ = (m + 1) ^ 3 := by simp [pow_succ, Nat.mul_assoc]
  omega

end Ranking

/-! ### Concrete non-degenerate witnesses -/

private lemma caterpillar_isBinary_path :
    ∀ (k : ℕ) (u : (caterpillar k).toUnaryBinaryTree.Node),
      u.isBinary → u.1 = List.replicate u.1.length .left ∧ u.1.length < k := by
  intro k; induction k with
  | zero =>
    intro u hub; cases hp : u.1 with
    | nil =>
      rcases (UnaryBinaryTree.Node.isBinary_iff u).1 hub with ⟨_, _, hlr⟩
      rw [UnaryBinaryTree.Node.subtree_def, hp, caterpillar_zero, toUnaryBinaryTree_nil,
        UnaryBinaryTree.subtreeAt_nil] at hlr; cases hlr
    | cons _ _ => have hv := u.2; rw [hp] at hv; simp at hv
  | succ k ih =>
    intro u hub; cases hp : u.1 with
    | nil => simp
    | cons step ps =>
      have hv := u.2; rw [hp, caterpillar_succ, toUnaryBinaryTree_node, toUnaryBinaryTree_nil] at hv
      cases step with
      | unary => simp at hv
      | right =>
        have hps : ps = [] := by cases ps with | nil => rfl | cons _ _ => simp at hv
        have hsub : u.subtree = .leaf := by
          rw [UnaryBinaryTree.Node.subtree_def, hp, hps, caterpillar_succ, toUnaryBinaryTree_node,
            toUnaryBinaryTree_nil]; rfl
        exact False.elim (UnaryBinaryTree.not_isLeaf_and_isBinary u ⟨hsub, hub⟩)
      | left =>
        let u' : (caterpillar k).toUnaryBinaryTree.Node := ⟨ps, hv⟩
        have hub' : u'.isBinary := by
          rcases (UnaryBinaryTree.Node.isBinary_iff u).1 hub with ⟨l, r, hlr⟩
          refine (UnaryBinaryTree.Node.isBinary_iff u').2 ⟨l, r, ?_⟩
          rw [UnaryBinaryTree.Node.subtree_def, hp, caterpillar_succ, toUnaryBinaryTree_node] at hlr
          exact hlr
        rcases ih u' hub' with ⟨hrep, hlen⟩
        have hlen' : ps.length < k := hlen
        exact ⟨by simp only [List.length_cons, List.replicate_succ]
                  exact congrArg (.left :: ·) hrep, by simp [hlen']⟩

/-- Canonical ranking on `BinaryTree.caterpillar k` assigning rank `u.1.length + 1` to every
internal vertex `u` and `k + 1` to every leaf. -/
def caterpillarRanking (k : ℕ) : Ranking (caterpillar k) where
  rank u := if u.isLeaf then k + 1 else u.1.length + 1
  rank_pos u := by split_ifs <;> omega
  rank_le u := by
    rw [numLeaves_caterpillar]; split_ifs with hl
    · exact le_refl _
    · have hb := (UnaryBinaryTree.isLeaf_or_isBinary_of_isBinary
        (isBinary_toUnaryBinaryTree (caterpillar k)) u).resolve_left hl
      have := (caterpillar_isBinary_path k u hb).2; omega
  rank_leaf u hl := by rw [numLeaves_caterpillar, ite_eq_left_iff.2 fun h ↦ False.elim (h hl)]
  rank_inj_internal u v hu hv heq := by
    have hnu : ¬ u.isLeaf := fun hl ↦ UnaryBinaryTree.not_isLeaf_and_isBinary u ⟨hl, hu⟩
    have hnv : ¬ v.isLeaf := fun hl ↦ UnaryBinaryTree.not_isLeaf_and_isBinary v ⟨hl, hv⟩
    simp only [hnu, hnv, ↓reduceIte] at heq
    have hlen : u.1.length = v.1.length := by omega
    apply UnaryBinaryTree.Node.ext
    rw [(caterpillar_isBinary_path k u hu).1, (caterpillar_isBinary_path k v hv).1, hlen]
  rank_lt_of_isProperAncestor u v huv := by
    have hnu : ¬ u.isLeaf := fun hl ↦ huv.2 (Ranking.eq_of_isAncestor_leaf hl huv.1).symm
    have hu := (UnaryBinaryTree.isLeaf_or_isBinary_of_isBinary
      (isBinary_toUnaryBinaryTree (caterpillar k)) u).resolve_left hnu
    have hlen_lt : u.1.length < v.1.length := by
      rcases huv.1 with ⟨q, hq⟩; cases q with
      | nil => exact False.elim (huv.2 (UnaryBinaryTree.Node.ext (by simpa using hq)))
      | cons _ _ => have := congrArg List.length hq; simp at this; omega
    simp only [hnu, ↓reduceIte]; split_ifs
    · have := (caterpillar_isBinary_path k u hu).2; omega
    · omega

/-- Canonical ranking on `BinaryTree.complete 2` assigning rank `1` to the root, `2` to the left
child, `3` to the right child, and `4` to the four leaves. -/
def completeTwoRanking : Ranking (complete 2) where
  rank u := match u.1 with | [] => 1 | [.left] => 2 | [.right] => 3 | _ => 4
  rank_pos := by decide
  rank_le := by decide
  rank_leaf := by decide
  rank_inj_internal := by decide
  rank_lt_of_isProperAncestor := by decide

/-- Alternative ranking on `BinaryTree.complete 2` exchanging the ranks of the left and right
children of the root (`3` on the left child, `2` on the right child). -/
def completeTwoRankingAlt : Ranking (complete 2) where
  rank u := match u.1 with | [] => 1 | [.left] => 3 | [.right] => 2 | _ => 4
  rank_pos := by decide
  rank_le := by decide
  rank_leaf := by decide
  rank_inj_internal := by decide
  rank_lt_of_isProperAncestor := by decide

/-- Witness: `completeTwoRanking.slicedTree` equals the explicit unary-binary tree with `4` leaves
and `10` vertices matching the left-before-right splitting of `complete 2`. -/
theorem slicedTree_completeTwoRanking :
    completeTwoRanking.slicedTree =
      .binary (.binary (.unary .leaf) (.unary .leaf)) (.unary (.binary .leaf .leaf)) := by
  let π := completeTwoRanking
  let r : (complete 2).toUnaryBinaryTree.Node := UnaryBinaryTree.Node.root _
  have hrb : r.isBinary := by simp [r]
  let rl := r.leftChild hrb; let rr := r.rightChild hrb
  have hlb : rl.isBinary := by simp [rl, r, UnaryBinaryTree.Node.subtree_def]
  have hrb' : rr.isBinary := by simp [rr, r, UnaryBinaryTree.Node.subtree_def]
  let rll := rl.leftChild hlb; let rlr := rl.rightChild hlb
  let rrl := rr.leftChild hrb'; let rrr := rr.rightChild hrb'
  have hll_l : rll.isLeaf := by simp [rll, rl, r, UnaryBinaryTree.Node.subtree_def]
  have hlr_l : rlr.isLeaf := by simp [rlr, rl, r, UnaryBinaryTree.Node.subtree_def]
  have hrl_l : rrl.isLeaf := by simp [rrl, rr, r, UnaryBinaryTree.Node.subtree_def]
  have hrr_l : rrr.isLeaf := by simp [rrr, rr, r, UnaryBinaryTree.Node.subtree_def]
  have h1 : π.rank rl = 2 := rfl; have h2 : π.rank rr = 3 := rfl
  have h3 : π.rank rll = 4 := rfl; have h4 : π.rank rlr = 4 := rfl
  have h5 : π.rank rrl = 4 := rfl; have h6 : π.rank rrr = 4 := rfl
  change π.slicedSubtree r 1 _ = _
  rw [π.slicedSubtree_of_eq_binary r 1 _ rfl hrb (by change 2 ≤ π.rank rl; omega)
    (by change 2 ≤ π.rank rr; omega)]
  rw [π.slicedSubtree_of_eq_binary rl 2 _ h1.symm hlb (by change 3 ≤ π.rank rll; omega)
    (by change 3 ≤ π.rank rlr; omega)]
  rw [π.slicedSubtree_of_lt rr 2 _ (by omega),
    π.slicedSubtree_of_eq_binary rr 3 _ h2.symm hrb' (by change 4 ≤ π.rank rrl; omega)
      (by change 4 ≤ π.rank rrr; omega)]
  rw [π.slicedSubtree_of_lt rll 3 _ (by omega), π.slicedSubtree_of_eq_leaf rll 4 _ h3.symm hll_l]
  rw [π.slicedSubtree_of_lt rlr 3 _ (by omega), π.slicedSubtree_of_eq_leaf rlr 4 _ h4.symm hlr_l]
  rw [π.slicedSubtree_of_eq_leaf rrl 4 _ h5.symm hrl_l,
    π.slicedSubtree_of_eq_leaf rrr 4 _ h6.symm hrr_l]

/-- Witness: `completeTwoRankingAlt.slicedTree` is the mirror image of
`completeTwoRanking.slicedTree`. -/
theorem slicedTree_completeTwoRankingAlt :
    completeTwoRankingAlt.slicedTree =
      .binary (.unary (.binary .leaf .leaf)) (.binary (.unary .leaf) (.unary .leaf)) := by
  let π := completeTwoRankingAlt
  let r : (complete 2).toUnaryBinaryTree.Node := UnaryBinaryTree.Node.root _
  have hrb : r.isBinary := by simp [r]
  let rl := r.leftChild hrb; let rr := r.rightChild hrb
  have hlb : rl.isBinary := by simp [rl, r, UnaryBinaryTree.Node.subtree_def]
  have hrb' : rr.isBinary := by simp [rr, r, UnaryBinaryTree.Node.subtree_def]
  let rll := rl.leftChild hlb; let rlr := rl.rightChild hlb
  let rrl := rr.leftChild hrb'; let rrr := rr.rightChild hrb'
  have hll_l : rll.isLeaf := by simp [rll, rl, r, UnaryBinaryTree.Node.subtree_def]
  have hlr_l : rlr.isLeaf := by simp [rlr, rl, r, UnaryBinaryTree.Node.subtree_def]
  have hrl_l : rrl.isLeaf := by simp [rrl, rr, r, UnaryBinaryTree.Node.subtree_def]
  have hrr_l : rrr.isLeaf := by simp [rrr, rr, r, UnaryBinaryTree.Node.subtree_def]
  have h1 : π.rank rl = 3 := rfl; have h2 : π.rank rr = 2 := rfl
  have h3 : π.rank rll = 4 := rfl; have h4 : π.rank rlr = 4 := rfl
  have h5 : π.rank rrl = 4 := rfl; have h6 : π.rank rrr = 4 := rfl
  change π.slicedSubtree r 1 _ = _
  rw [π.slicedSubtree_of_eq_binary r 1 _ rfl hrb (by change 2 ≤ π.rank rl; omega)
    (by change 2 ≤ π.rank rr; omega)]
  rw [π.slicedSubtree_of_lt rl 2 _ (by omega),
    π.slicedSubtree_of_eq_binary rl 3 _ h1.symm hlb (by change 4 ≤ π.rank rll; omega)
      (by change 4 ≤ π.rank rlr; omega)]
  rw [π.slicedSubtree_of_eq_binary rr 2 _ h2.symm hrb' (by change 3 ≤ π.rank rrl; omega)
    (by change 3 ≤ π.rank rrr; omega)]
  rw [π.slicedSubtree_of_eq_leaf rll 4 _ h3.symm hll_l,
    π.slicedSubtree_of_eq_leaf rlr 4 _ h4.symm hlr_l]
  rw [π.slicedSubtree_of_lt rrl 3 _ (by omega), π.slicedSubtree_of_eq_leaf rrl 4 _ h5.symm hrl_l]
  rw [π.slicedSubtree_of_lt rrr 3 _ (by omega), π.slicedSubtree_of_eq_leaf rrr 4 _ h6.symm hrr_l]

/-- Witness: distinct rankings on the same binary tree (`complete 2`) can induce distinct
time-sliced unary-binary trees. -/
theorem slicedTree_completeTwoRanking_ne_alt :
    completeTwoRanking.slicedTree ≠ completeTwoRankingAlt.slicedTree := by
  rw [slicedTree_completeTwoRanking, slicedTree_completeTwoRankingAlt]; decide

end BinaryTree
