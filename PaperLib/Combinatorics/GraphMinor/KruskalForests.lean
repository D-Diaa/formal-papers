/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Order.WellQuasiOrder.Kruskal

/-!
# Kruskal's Tree Theorem for Finite Forests and Trees

This module proves **Kruskal's Tree Theorem** for finite acyclic simple graphs (finite forests)
and finite trees under both `SimpleGraph.finTopologicalMinorRel` and `SimpleGraph.finMinorRel`
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), by encoding
rooted connected components as finite unlabeled rose trees `Order.RoseTree Unit` and lifting
`Order.wellQuasiOrdered_treeEmbed_eq` from `PaperLib.Order.WellQuasiOrder.Kruskal`:

1. **Rooted-tree encoding & topological minor lifting (`PaperLib.SimpleGraph`)**:
   - `PaperLib.SimpleGraph.IsTree.roseTreeAt`, `PaperLib.SimpleGraph.IsTree.roseTreeAt_eq_node`,
     `PaperLib.SimpleGraph.IsTree.roseTree`, `PaperLib.SimpleGraph.IsTree.roseTree_def`:
     encoding of finite rooted trees into `Order.RoseTree Unit`.
   - `PaperLib.SimpleGraph.IsTree.exists_ancestor_preserving_of_treeEmbed`,
     `PaperLib.SimpleGraph.IsTree.isTopologicalMinor_of_treeEmbed`,
     `PaperLib.SimpleGraph.isTopologicalMinor_of_components`: ancestor-preserving maps from
     rose-tree embeddings, single-tree lifting to `SimpleGraph.IsTopologicalMinor`, and
     componentwise forest assembly.
2. **Finite forests (`SimpleGraph.IsAcyclic`)**:
   - `PaperLib.SimpleGraph.partiallyWellOrderedOn_isAcyclic_finTopologicalMinorRel`: the class of
     finite acyclic simple graphs on `Σ n : ℕ, SimpleGraph (Fin n)` is partially well-ordered
     under `SimpleGraph.finTopologicalMinorRel`.
   - `PaperLib.SimpleGraph.partiallyWellOrderedOn_isAcyclic_finMinorRel`: partial well-ordering
     under `SimpleGraph.finMinorRel`.
   - `PaperLib.SimpleGraph.exists_lt_isTopologicalMinor_of_isAcyclic` and
     `PaperLib.SimpleGraph.exists_lt_isMinor_of_isAcyclic`: universe-polymorphic sequence
     extraction forms on arbitrary finite vertex types `V : ℕ → Type u`.
3. **Finite trees (`SimpleGraph.IsTree`) and sharpness contrast**:
   - `PaperLib.SimpleGraph.partiallyWellOrderedOn_isTree_finTopologicalMinorRel`,
     `PaperLib.SimpleGraph.partiallyWellOrderedOn_isTree_finMinorRel`, and
     `PaperLib.SimpleGraph.exists_lt_isMinor_of_isTree`: specializations to finite trees.
   - `PaperLib.SimpleGraph.partiallyWellOrderedOn_isAcyclic_and_not_wqo_finTopologicalMinorRel`:
     acyclicity is essential for topological-minor WQO (contrasting finite forests with
     `SimpleGraph.not_wellQuasiOrdered_finTopologicalMinorRel`).

## Main definitions

* `PaperLib.SimpleGraph.IsTree.roseTreeAt`
* `PaperLib.SimpleGraph.IsTree.roseTree`

## Main results

* `PaperLib.SimpleGraph.IsTree.roseTreeAt_eq_node`
* `PaperLib.SimpleGraph.IsTree.roseTree_def`
* `PaperLib.SimpleGraph.IsTree.exists_ancestor_preserving_of_treeEmbed`
* `PaperLib.SimpleGraph.IsTree.isTopologicalMinor_of_treeEmbed`
* `PaperLib.SimpleGraph.isTopologicalMinor_of_components`
* `PaperLib.SimpleGraph.partiallyWellOrderedOn_isAcyclic_finTopologicalMinorRel`
* `PaperLib.SimpleGraph.partiallyWellOrderedOn_isAcyclic_finMinorRel`
* `PaperLib.SimpleGraph.exists_lt_isTopologicalMinor_of_isAcyclic`
* `PaperLib.SimpleGraph.exists_lt_isMinor_of_isAcyclic`
* `PaperLib.SimpleGraph.partiallyWellOrderedOn_isTree_finTopologicalMinorRel`
* `PaperLib.SimpleGraph.partiallyWellOrderedOn_isTree_finMinorRel`
* `PaperLib.SimpleGraph.exists_lt_isMinor_of_isTree`
* `PaperLib.SimpleGraph.partiallyWellOrderedOn_isAcyclic_and_not_wqo_finTopologicalMinorRel`

## References

* J. B. Kruskal, *Well-quasi-ordering, the Tree Theorem, and Vazsonyi's conjecture* (1960),
  Transactions of the American Mathematical Society 95(2), 210–225.
* [C. S. J. A. Nash-Williams, *On well-quasi-ordering finite trees*][Nash-Williams63] (1963),
  Mathematical Proceedings of the Cambridge Philosophical Society 59(4), 833–835,
  doi:10.1017/s0305004100003844.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Chapter 12,
  doi:10.1007/978-3-662-70107-2.

## Tags

Kruskal theorem, well-quasi-order, topological minor, graph minor, forest, rooted tree
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section KruskalFiniteForests

universe u

/-! ### Rooted-tree rose-tree encoding and topological minor lifting -/

private noncomputable def treeChildren {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (o u : W) : List W :=
  (Set.toFinite (hT.children o u)).toFinset.toList

private lemma mem_treeChildren_iff {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {o u c : W} : c ∈ treeChildren hT o u ↔ hT.IsChild o u c := by
  simp [treeChildren, hT.mem_children_iff]

private lemma sector_ncard_lt_of_isChild {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {o p c : W} (hc : hT.IsChild o p c) :
    (hT.sector o c).ncard < (hT.sector o p).ncard :=
  Set.ncard_lt_ncard ⟨fun _ h ↦ hT.isAncestor_trans hc.isAncestor h,
    fun hs ↦ hT.notMem_sector_of_isChild hc (hs (hT.self_mem_sector o p))⟩ (Set.toFinite _)

/-- Unlabeled ordered rose tree encoding the subtree of a finite rooted tree `(T, o)` rooted at
vertex `u`. -/
noncomputable def IsTree.roseTreeAt {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (o u : W) : Order.RoseTree Unit :=
  Order.RoseTree.node ()
    ((treeChildren hT o u).attach.map fun ⟨c, _⟩ ↦ IsTree.roseTreeAt hT o c)
termination_by (hT.sector o u).ncard
decreasing_by exact sector_ncard_lt_of_isChild hT ((mem_treeChildren_iff hT).mp (by assumption))

/-- Unfolding equation for `PaperLib.SimpleGraph.IsTree.roseTreeAt` at vertex `u`. -/
theorem IsTree.roseTreeAt_eq_node {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (o u : W) :
    IsTree.roseTreeAt hT o u =
      Order.RoseTree.node ()
        ((Set.toFinite (hT.children o u)).toFinset.toList.map (IsTree.roseTreeAt hT o)) := by
  rw [IsTree.roseTreeAt, List.attach_map_val]; rfl

/-- Unlabeled ordered rose tree encoding a finite rooted tree `(T, o)` at its root `o`. -/
noncomputable def IsTree.roseTree {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (o : W) : Order.RoseTree Unit :=
  IsTree.roseTreeAt hT o o

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTree.roseTree` in terms of
`PaperLib.SimpleGraph.IsTree.roseTreeAt`. -/
theorem IsTree.roseTree_def {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (o : W) :
    IsTree.roseTree hT o = IsTree.roseTreeAt hT o o := by
  unfold IsTree.roseTree; rfl

private lemma treeAt_eq {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) (o u : W) :
    IsTree.roseTreeAt hT o u =
      Order.RoseTree.node () ((treeChildren hT o u).map (IsTree.roseTreeAt hT o)) :=
  IsTree.roseTreeAt_eq_node hT o u

private def castMapEmbedding {α β γ δ : Type*} {L₁ : List α} {L₂ : List β}
    {f₁ : α → γ} {f₂ : β → δ}
    (e : Fin (L₁.map f₁).length ↪o Fin (L₂.map f₂).length) :
    Fin L₁.length ↪ Fin L₂.length where
  toFun i := Fin.cast (List.length_map _) (e (Fin.cast (List.length_map _).symm i))
  inj' _ _ hij := Fin.cast_injective _ (e.injective (Fin.cast_injective _ hij))

private lemma nodup_getElem_castMap_injective {α β γ δ : Type*}
    {L₁ : List α} {L₂ : List β} (hL₂ : L₂.Nodup) {f₁ : α → γ} {f₂ : β → δ}
    (e : Fin (L₁.map f₁).length ↪o Fin (L₂.map f₂).length) :
    Function.Injective fun i : Fin L₁.length ↦ L₂[(castMapEmbedding e i).1] := fun _ _ hij ↦
  (castMapEmbedding e).injective (Fin.ext ((List.Nodup.getElem_inj_iff hL₂).mp hij))

private def HasTreeEmbedMap {W₁ W₂ : Type*} {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (hT₁ : T₁.IsTree) (o₁ u₁ : W₁) (hT₂ : T₂.IsTree) (o₂ u₂ : W₂) (f : W₁ → W₂) : Prop :=
  (∀ x ∈ hT₁.sector o₁ u₁, f x ∈ hT₂.sector o₂ u₂) ∧
  (∀ x ∈ hT₁.sector o₁ u₁, ∀ y ∈ hT₁.sector o₁ u₁,
    hT₁.IsAncestor o₁ x y ↔ hT₂.IsAncestor o₂ (f x) (f y)) ∧
  ∀ p c₁ c₂ : W₁, p ∈ hT₁.sector o₁ u₁ → hT₁.IsChild o₁ p c₁ → hT₁.IsChild o₁ p c₂ → c₁ ≠ c₂ →
    ∃ d₁ d₂ : W₂, hT₂.IsChild o₂ (f p) d₁ ∧ hT₂.IsChild o₂ (f p) d₂ ∧ d₁ ≠ d₂ ∧
      f c₁ ∈ hT₂.sector o₂ d₁ ∧ f c₂ ∈ hT₂.sector o₂ d₂

private lemma exists_hasTreeEmbedMap {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (hT₁ : T₁.IsTree) (o₁ : W₁) (hT₂ : T₂.IsTree) (o₂ : W₂) :
    ∀ n : ℕ, ∀ u₁ : W₁, ∀ u₂ : W₂, (hT₂.sector o₂ u₂).ncard = n →
      Order.TreeEmbed (· = · : Unit → Unit → Prop)
        (IsTree.roseTreeAt hT₁ o₁ u₁) (IsTree.roseTreeAt hT₂ o₂ u₂) →
      ∃ f : W₁ → W₂, HasTreeEmbedMap hT₁ o₁ u₁ hT₂ o₂ u₂ f := by
  classical
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro u₁ u₂ hn hem
  rw [treeAt_eq hT₂ o₂ u₂, Order.treeEmbed_node_right_iff] at hem
  rcases hem with ⟨-, hdom⟩ | ⟨t, ht_mem, ht_em⟩
  · -- Step 1: Root-branching case: match child subtrees via an order-preserving subword map.
    rw [treeAt_eq hT₁ o₁ u₁, Order.RoseTree.children_node] at hdom
    let L₁ := treeChildren hT₁ o₁ u₁; let L₂ := treeChildren hT₂ o₂ u₂
    obtain ⟨e, he⟩ := Order.dominatedSubword_iff_exists_orderEmbedding.mp hdom
    let eIdx : Fin L₁.length ↪ Fin L₂.length := castMapEmbedding e
    have hc2 (i : Fin L₁.length) : hT₂.IsChild o₂ u₂ L₂[(eIdx i).1] :=
      (mem_treeChildren_iff hT₂).mp (List.getElem_mem _)
    have hsub (i : Fin L₁.length) :
        ∃ f : W₁ → W₂, HasTreeEmbedMap hT₁ o₁ L₁[i.1] hT₂ o₂ L₂[(eIdx i).1] f := by
      have h := he (Fin.cast (List.length_map _).symm i)
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map, List.getElem_map] at h
      exact ih _ (hn ▸ sector_ncard_lt_of_isChild hT₂ (hc2 i)) _ _ rfl h
    choose fc hfc using hsub
    let idx (c : W₁) (hc : hT₁.IsChild o₁ u₁ c) : Fin L₁.length :=
      ⟨L₁.idxOf c, List.idxOf_lt_length_iff.mpr ((mem_treeChildren_iff hT₁).mpr hc)⟩
    have hidx (c : W₁) (hc : hT₁.IsChild o₁ u₁ c) : L₁[(idx c hc).1] = c := List.getElem_idxOf _
    -- Step 2: Glue `u₁ ↦ u₂` with the child sector maps `fc` along unique child sectors.
    let f (x : W₁) : W₂ :=
      if hx : x ∈ hT₁.sector o₁ u₁ ∧ x ≠ u₁ then
        let h := hT₁.mem_sector_ne_iff_existsUnique_child.mp hx
        fc (idx h.choose h.choose_spec.1.1) x
      else u₂
    have hf_root : f u₁ = u₂ := by simp [f]
    have hf_ch {c : W₁} (hc : hT₁.IsChild o₁ u₁ c) {x : W₁} (hx : x ∈ hT₁.sector o₁ c) :
        f x = fc (idx c hc) x := by
      have hx' : x ∈ hT₁.sector o₁ u₁ ∧ x ≠ u₁ :=
        ⟨hT₁.isAncestor_trans hc.isAncestor hx, fun h ↦ hT₁.notMem_sector_of_isChild hc (h ▸ hx)⟩
      dsimp only [f]; split_ifs
      have hu := (hT₁.mem_sector_ne_iff_existsUnique_child.mp hx').choose_spec.2 c ⟨hc, hx⟩
      congr 1; exact Fin.ext (congrArg L₁.idxOf hu.symm)
    have hf_mem (x : W₁) (hx : x ∈ hT₁.sector o₁ u₁) : f x ∈ hT₂.sector o₂ u₂ := by
      by_cases hxu : x = u₁; · subst hxu; rw [hf_root]; exact hT₂.self_mem_sector o₂ u₂
      obtain ⟨c, ⟨hc, hxc⟩, -⟩ := hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hx, hxu⟩
      rw [hf_ch hc hxc]
      exact hT₂.isAncestor_trans (hc2 _).isAncestor ((hfc _).1 x (by rwa [hidx]))
    have hne2 {c₁ c₂ : W₁} (hc₁ : hT₁.IsChild o₁ u₁ c₁) (hc₂ : hT₁.IsChild o₁ u₁ c₂)
        (hne : c₁ ≠ c₂) : L₂[(eIdx (idx c₁ hc₁)).1] ≠ L₂[(eIdx (idx c₂ hc₂)).1] := fun h ↦ hne
      (by have heq := nodup_getElem_castMap_injective (Finset.nodup_toList _) e h
          rw [← hidx _ hc₁, ← hidx _ hc₂, heq])
    -- Step 3: Verify two-way ancestor preservation and sibling sector separation.
    refine ⟨f, hf_mem, ?_, ?_⟩
    · intro x hx y hy
      by_cases hxu : x = u₁; · subst hxu; rw [hf_root]; exact ⟨fun _ ↦ hf_mem y hy, fun _ ↦ hy⟩
      obtain ⟨cx, ⟨hcx, hxcx⟩, -⟩ := hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hx, hxu⟩
      by_cases hyu : y = u₁
      · subst hyu; rw [hf_root, hf_ch hcx hxcx]
        exact ⟨fun h ↦ (hxu (hT₁.isAncestor_antisymm h (hT₁.mem_sector_iff.mp hx))).elim,
          fun h ↦ (hT₂.notMem_sector_of_isChild (hc2 _)
            (hT₂.isAncestor_trans ((hfc (idx cx hcx)).1 x (by rwa [hidx])) h)).elim⟩
      obtain ⟨cy, ⟨hcy, hycy⟩, -⟩ := hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hy, hyu⟩
      rw [hf_ch hcx hxcx, hf_ch hcy hycy]
      by_cases hceq : cx = cy
      · subst hceq; exact (hfc (idx cx hcx)).2.1 x (by rwa [hidx]) y (by rwa [hidx])
      exact ⟨fun hxy ↦ (Set.disjoint_left.mp (hT₁.disjoint_sector_of_isChild_ne hcx hcy hceq)
          (hT₁.isAncestor_trans hxcx hxy) hycy).elim,
        fun hxy ↦ (Set.disjoint_left.mp (hT₂.disjoint_sector_of_isChild_ne (hc2 _) (hc2 _)
          (hne2 hcx hcy hceq)) (hT₂.isAncestor_trans ((hfc (idx cx hcx)).1 x (by rwa [hidx]))
          hxy) ((hfc (idx cy hcy)).1 y (by rwa [hidx]))).elim⟩
    · intro p c₁ c₂ hp hc₁ hc₂ hne
      by_cases hpu : p = u₁
      · subst hpu; rw [hf_root]
        have hfc_s {c : W₁} (hc : hT₁.IsChild o₁ p c) :
            f c ∈ hT₂.sector o₂ L₂[(eIdx (idx c hc)).1] := by
          rw [hf_ch hc (hT₁.self_mem_sector o₁ c)]
          exact (hfc (idx c hc)).1 c (by rw [hidx c hc]; exact hT₁.self_mem_sector _ _)
        exact ⟨_, _, hc2 _, hc2 _, hne2 hc₁ hc₂ hne, hfc_s hc₁, hfc_s hc₂⟩
      obtain ⟨cp, ⟨hcp, hpcp⟩, -⟩ := hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hp, hpu⟩
      rw [hf_ch hcp hpcp, hf_ch hcp (hT₁.isAncestor_trans hpcp hc₁.isAncestor),
        hf_ch hcp (hT₁.isAncestor_trans hpcp hc₂.isAncestor)]
      exact (hfc (idx cp hcp)).2.2 p c₁ c₂ (by rwa [hidx]) hc₁ hc₂ hne
  · -- Subtree descent case: embed into an immediate child sector `c₂` of `u₂`.
    rcases List.mem_map.mp ht_mem with ⟨c₂, hc₂_mem, rfl⟩
    have hc₂ : hT₂.IsChild o₂ u₂ c₂ := (mem_treeChildren_iff hT₂).mp hc₂_mem
    obtain ⟨f, hf1, hf2, hf3⟩ := ih _ (hn ▸ sector_ncard_lt_of_isChild hT₂ hc₂) u₁ c₂ rfl ht_em
    exact ⟨f, fun x hx ↦ hT₂.isAncestor_trans hc₂.isAncestor (hf1 x hx), hf2, hf3⟩

/-- Any homeomorphic rose-tree embedding from `IsTree.roseTree hT₁ o₁` into `IsTree.roseTree hT₂ o₂`
induces a vertex map preserving and reflecting the rooted ancestor order and separating sibling
sectors. -/
theorem IsTree.exists_ancestor_preserving_of_treeEmbed {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (hT₁ : T₁.IsTree) (o₁ : W₁)
    (hT₂ : T₂.IsTree) (o₂ : W₂)
    (hem : Order.TreeEmbed (· = · : Unit → Unit → Prop)
      (IsTree.roseTree hT₁ o₁) (IsTree.roseTree hT₂ o₂)) :
    ∃ f : W₁ → W₂,
      (∀ x y : W₁, hT₁.IsAncestor o₁ x y ↔ hT₂.IsAncestor o₂ (f x) (f y)) ∧
      ∀ p c₁ c₂ : W₁, hT₁.IsChild o₁ p c₁ → hT₁.IsChild o₁ p c₂ → c₁ ≠ c₂ →
        ∃ d₁ d₂ : W₂, hT₂.IsChild o₂ (f p) d₁ ∧ hT₂.IsChild o₂ (f p) d₂ ∧ d₁ ≠ d₂ ∧
          f c₁ ∈ hT₂.sector o₂ d₁ ∧ f c₂ ∈ hT₂.sector o₂ d₂ := by
  rw [IsTree.roseTree_def, IsTree.roseTree_def] at hem
  obtain ⟨f, _, hanc, hchild⟩ := exists_hasTreeEmbedMap hT₁ o₁ hT₂ o₂ _ o₁ o₂ rfl hem
  exact ⟨f,
    fun x y ↦ hanc x (hT₁.sector_root o₁ ▸ Set.mem_univ x) y (hT₁.sector_root o₁ ▸ Set.mem_univ y),
    fun p c₁ c₂ hc₁ hc₂ hne ↦ hchild p c₁ c₂ (hT₁.sector_root o₁ ▸ Set.mem_univ p) hc₁ hc₂ hne⟩

private lemma isAncestor_of_mem_uniquePath_support {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {o a b z : W} (hab : hT.IsAncestor o a b) (hz : z ∈ (hT.uniquePath a b).support) :
    hT.IsAncestor o a z ∧ hT.IsAncestor o z b := by
  have hzb : hT.IsAncestor o z b := by
    rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support hab]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
  have hdist_azb := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  have hdist_oab := hT.isAncestor_iff_dist_add_dist_eq.mp hab
  have hdist_ozb := hT.isAncestor_iff_dist_add_dist_eq.mp hzb
  exact ⟨hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega), hzb⟩

private lemma isAncestor_total_of_isAncestor {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {o a b z : W} (ha : hT.IsAncestor o a z) (hb : hT.IsAncestor o b z) :
    hT.IsAncestor o a b ∨ hT.IsAncestor o b a := by
  have hdist_oaz := hT.isAncestor_iff_dist_add_dist_eq.mp ha
  have hdist_obz := hT.isAncestor_iff_dist_add_dist_eq.mp hb
  rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support hb] at ha
  rcases (Walk.mem_support_append_iff _ _).mp ha with h | h; · exact Or.inl h
  have hdist_bza := hT.dist_add_dist_eq_of_mem_uniquePath_support h
  exact Or.inr (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))

private lemma branch_disjoint_of_treeEmbed {W₁ W₂ : Type*}
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (hT₁ : T₁.IsTree) (o₁ : W₁)
    (hT₂ : T₂.IsTree) (o₂ : W₂) {f : W₁ → W₂} (hinj : Function.Injective f)
    (hanc_all : ∀ x y : W₁, hT₁.IsAncestor o₁ x y ↔ hT₂.IsAncestor o₂ (f x) (f y))
    (hchild : ∀ p c₁ c₂ : W₁, hT₁.IsChild o₁ p c₁ → hT₁.IsChild o₁ p c₂ → c₁ ≠ c₂ →
      ∃ d₁ d₂ : W₂, hT₂.IsChild o₂ (f p) d₁ ∧ hT₂.IsChild o₂ (f p) d₂ ∧ d₁ ≠ d₂ ∧
        f c₁ ∈ hT₂.sector o₂ d₁ ∧ f c₂ ∈ hT₂.sector o₂ d₂)
    {z : W₂} {a₁ b₁ a₂ b₂ : W₁} (hc₁ : hT₁.IsChild o₁ a₁ b₁) (hc₂ : hT₁.IsChild o₁ a₂ b₂)
    (hsne : s(a₁, b₁) ≠ s(a₂, b₂)) (ha₁z : hT₂.IsAncestor o₂ (f a₁) z)
    (hzb₁ : hT₂.IsAncestor o₂ z (f b₁)) (ha₂z : hT₂.IsAncestor o₂ (f a₂) z)
    (hzb₂ : hT₂.IsAncestor o₂ z (f b₂)) (ha₁₂ : hT₂.IsAncestor o₂ (f a₁) (f a₂)) :
    (z = f a₁ ∨ z = f b₁) ∧ (z = f a₂ ∨ z = f b₂) := by
  classical
  rcases (hT₁.isAncestor_iff_eq_or_isAncestor_treeParent hc₁.ne_root).mp
      ((hanc_all _ _).mpr (hT₂.isAncestor_trans ha₂z hzb₁)) with rfl | ha₂a₁
  · exact ⟨Or.inr (hT₂.isAncestor_antisymm hzb₁ ha₂z),
      Or.inl (hT₂.isAncestor_antisymm hzb₁ ha₂z)⟩
  · rw [hT₁.isAncestor_treeParent_of_isChild hc₁] at ha₂a₁
    obtain rfl : a₁ = a₂ := hinj (hT₂.isAncestor_antisymm ha₁₂ ((hanc_all _ _).mp ha₂a₁))
    obtain ⟨d₁, d₂, hd₁, hd₂, hdne, hb₁, hb₂⟩ := hchild a₁ b₁ b₂ hc₁ hc₂ fun hb ↦ hsne (hb ▸ rfl)
    by_cases hza : z = f a₁; · exact ⟨Or.inl hza, Or.inl hza⟩
    obtain ⟨d, ⟨hd, hzd⟩, -⟩ := hT₂.mem_sector_ne_iff_existsUnique_child.mp ⟨ha₁z, hza⟩
    have h1 : d = d₁ := by_contra fun hn ↦ Set.disjoint_left.mp
      (hT₂.disjoint_sector_of_isChild_ne hd hd₁ hn) (hT₂.isAncestor_trans hzd hzb₁) hb₁
    have h2 : d = d₂ := by_contra fun hn ↦ Set.disjoint_left.mp
      (hT₂.disjoint_sector_of_isChild_ne hd hd₂ hn) (hT₂.isAncestor_trans hzd hzb₂) hb₂
    exact (hdne (h1.symm.trans h2)).elim

/-- A homeomorphic rose-tree embedding `IsTree.roseTree hT₁ o₁ ↪ IsTree.roseTree hT₂ o₂` lifts to a
topological minor embedding `SimpleGraph.IsTopologicalMinor T₁ T₂`. -/
theorem IsTree.isTopologicalMinor_of_treeEmbed {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂} (hT₁ : T₁.IsTree) (o₁ : W₁)
    (hT₂ : T₂.IsTree) (o₂ : W₂)
    (hem : Order.TreeEmbed (· = · : Unit → Unit → Prop)
      (IsTree.roseTree hT₁ o₁) (IsTree.roseTree hT₂ o₂)) :
    IsTopologicalMinor T₁ T₂ := by
  -- Step 1: Extract the ancestor-preserving branch map `f` and orient edges via `uniquePath`.
  obtain ⟨f, hanc_all, hchild⟩ :=
    IsTree.exists_ancestor_preserving_of_treeEmbed hT₁ o₁ hT₂ o₂ hem
  have hinj : Function.Injective f := fun x y hxy ↦ hT₁.isAncestor_antisymm
    ((hanc_all x y).mpr (hxy ▸ hT₂.isAncestor_refl o₂ (f x)))
    ((hanc_all y x).mpr (hxy ▸ hT₂.isAncestor_refl o₂ (f x)))
  let P ⦃u v : W₁⦄ (_ : T₁.Adj u v) : T₂.Walk (f u) (f v) := hT₂.uniquePath (f u) (f v)
  have orient : ∀ ⦃u v : W₁⦄ (h : T₁.Adj u v), ∃ a b : W₁, hT₁.IsChild o₁ a b ∧
      s(a, b) = s(u, v) ∧ ∀ {z : W₂}, z ∈ (P h).support →
        hT₂.IsAncestor o₂ (f a) z ∧ hT₂.IsAncestor o₂ z (f b) := fun {u v} h ↦ by
    rcases (hT₁.adj_iff_isChild_or_isChild (o := o₁)).mp h with huv | hvu
    · exact ⟨u, v, huv, rfl, fun hz ↦
        isAncestor_of_mem_uniquePath_support hT₂ ((hanc_all _ _).mp huv.isAncestor) hz⟩
    · refine ⟨v, u, hvu, Sym2.eq_swap, fun hz ↦
        isAncestor_of_mem_uniquePath_support hT₂ ((hanc_all _ _).mp hvu.isAncestor) ?_⟩
      rwa [← hT₂.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hinj P (fun _ _ _ ↦ hT₂.uniquePath_isPath _ _)
    (fun {u v} h w hw ↦ ?_) (fun {u₁ v₁ u₂ v₂} h₁ h₂ hne z hz₁ hz₂ ↦ ?_)⟩
  · -- Step 2: Show each edge path avoids all foreign branch vertices `f w`.
    obtain ⟨a, b, hab, hs, ho⟩ := orient h; obtain ⟨h1, h2⟩ := ho hw
    have hwb : w = a ∨ w = b := by
      rcases (hT₁.isAncestor_iff_eq_or_isAncestor_treeParent hab.ne_root).mp
          ((hanc_all w b).mpr h2) with rfl | hwa; · exact Or.inr rfl
      rw [hT₁.isAncestor_treeParent_of_isChild hab] at hwa
      exact Or.inl (hT₁.isAncestor_antisymm hwa ((hanc_all _ _).mpr h1))
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hwb, hwb.symm]
  · -- Step 3: Show edge paths from distinct edges of `T₁` are internally vertex-disjoint.
    obtain ⟨a₁, b₁, hc₁, hs₁, ho₁⟩ := orient h₁; obtain ⟨a₂, b₂, hc₂, hs₂, ho₂⟩ := orient h₂
    obtain ⟨ha₁, hb₁⟩ := ho₁ hz₁; obtain ⟨ha₂, hb₂⟩ := ho₂ hz₂
    have hpair {a b u v : W₁} (hs : s(a, b) = s(u, v)) (hab : z = f a ∨ z = f b) :
        z = f u ∨ z = f v := by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm]
    rcases isAncestor_total_of_isAncestor hT₂ ha₁ ha₂ with h | h
    · have r := branch_disjoint_of_treeEmbed hT₁ o₁ hT₂ o₂ hinj hanc_all hchild
        hc₁ hc₂ (by rwa [hs₁, hs₂]) ha₁ hb₁ ha₂ hb₂ h
      exact ⟨hpair hs₁ r.1, hpair hs₂ r.2⟩
    · have r := branch_disjoint_of_treeEmbed hT₁ o₁ hT₂ o₂ hinj hanc_all hchild
        hc₂ hc₁ (fun he ↦ hne (hs₁ ▸ hs₂ ▸ he.symm)) ha₂ hb₂ ha₁ hb₁ h
      exact ⟨hpair hs₁ r.2, hpair hs₂ r.1⟩

private noncomputable def compList {n : ℕ} (G : SimpleGraph (Fin n)) :
    List G.ConnectedComponent :=
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  (Finset.univ : Finset G.ConnectedComponent).toList

private noncomputable def forestCode {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic) :
    List (Order.RoseTree Unit) :=
  (compList G).map fun c : G.ConnectedComponent ↦
    IsTree.roseTree (hG.isTree_connectedComponent c)
      ⟨c.nonempty_supp.choose, c.nonempty_supp.choose_spec⟩

/-- Componentwise topological-minor assembly: an injective map `target` from the connected
components of `G₁` into those of `G₂` realizing
`IsTopologicalMinor (G₁.induce c.supp) (G₂.induce (target c).supp)` for every component `c` lifts
to `IsTopologicalMinor G₁ G₂`. -/
theorem isTopologicalMinor_of_components {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (target : G₁.ConnectedComponent → G₂.ConnectedComponent) (htarget : Function.Injective target)
    (hcomp : ∀ c : G₁.ConnectedComponent,
      IsTopologicalMinor (G₁.induce c.supp) (G₂.induce (target c).supp)) :
    IsTopologicalMinor G₁ G₂ := by
  classical
  -- Step 1: Choose componentwise topological minor models and glue their vertex maps into `φ`.
  choose fc hfc using fun c ↦ (isTopologicalMinor_iff _ _).mp (hcomp c)
  let Pc (c : G₁.ConnectedComponent) : ∀ ⦃a b : c.supp⦄, (G₁.induce c.supp).Adj a b →
      (G₂.induce (target c).supp).Walk (fc c a) (fc c b) :=
    ((isTopologicalMinorModel_iff _ _ _).mp (hfc c)).2.choose
  have hPc (c : G₁.ConnectedComponent) :=
    ((isTopologicalMinorModel_iff _ _ _).mp (hfc c)).2.choose_spec
  let φ (v : V₁) : V₂ :=
    (fc (G₁.connectedComponentMk v) ⟨v, (ConnectedComponent.mem_supp_iff _ v).mpr rfl⟩).1
  have hφ_at (c : G₁.ConnectedComponent) {v : V₁} (hv : v ∈ c.supp) : φ v = (fc c ⟨v, hv⟩).1 := by
    have hc : G₁.connectedComponentMk v = c := (ConnectedComponent.mem_supp_iff c v).mp hv
    dsimp [φ]; subst hc; rfl
  have hφ_comp (v : V₁) : G₂.connectedComponentMk (φ v) = target (G₁.connectedComponentMk v) :=
    (ConnectedComponent.mem_supp_iff _ _).mp (fc (G₁.connectedComponentMk v) ⟨v, _⟩).2
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    let c := G₁.connectedComponentMk u
    have hu : u ∈ c.supp := (ConnectedComponent.mem_supp_iff c u).mpr rfl
    have hv : v ∈ c.supp := (ConnectedComponent.mem_supp_iff c v).mpr <| htarget
      ((hφ_comp u).symm.trans (congrArg G₂.connectedComponentMk huv |>.trans (hφ_comp v))).symm
    exact congrArg Subtype.val ((hfc c).injective
      (Subtype.ext ((hφ_at c hu).symm.trans (huv.trans (hφ_at c hv)))))
  -- Step 2: Lift component edge paths into `G₂` via the component inclusion homomorphisms.
  have hhom (c : G₁.ConnectedComponent) {v : V₁} (hv : v ∈ c.supp) :
      (Embedding.induce (G := G₂) (target c).supp).toHom (fc c ⟨v, hv⟩) = φ v :=
    (hφ_at c hv).symm
  let P ⦃u v : V₁⦄ (huv : G₁.Adj u v) : G₂.Walk (φ u) (φ v) :=
    let c := G₁.connectedComponentMk u
    have hu : u ∈ c.supp := (ConnectedComponent.mem_supp_iff c u).mpr rfl
    have hv : v ∈ c.supp :=
      (ConnectedComponent.mem_supp_iff c v).mpr (ConnectedComponent.eq.mpr huv.symm.reachable)
    ((Pc c (induce_adj.mpr huv)).map
      (Embedding.induce (G := G₂) (target c).supp).toHom).copy (hhom c hu) (hhom c hv)
  have mem_P_at : ∀ {u v : V₁} (h : G₁.Adj u v) {z : V₂}, z ∈ (P h).support →
      let c := G₁.connectedComponentMk u
      ∃ (hu : u ∈ c.supp) (hv : v ∈ c.supp) (huv : (G₁.induce c.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩)
        (hz : z ∈ (target c).supp), ⟨z, hz⟩ ∈ (Pc c huv).support := by
    intro u v h z hz; dsimp only [P] at hz; rw [Walk.support_copy, Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨⟨z', hz'⟩, hsup, rfl⟩
    exact ⟨_, _, induce_adj.mpr h, hz', hsup⟩
  -- Step 3: Verify simplicity, branch-vertex avoidance, and internal path disjointness.
  refine ⟨φ, IsTopologicalMinorModel.of_unsymmetrized hφ_inj P (fun {u v} h ↦ ?_)
    (fun {u v} h w hw ↦ ?_) (fun {u₁ v₁ u₂ v₂} h₁ h₂ hne z hz₁ hz₂ ↦ ?_)⟩
  · dsimp [P]; exact (Walk.isPath_copy _ _ _).mpr (((hPc _).2.1 _).map Subtype.coe_injective)
  · let c := G₁.connectedComponentMk u; obtain ⟨hu, hv, huv, hz, hsup⟩ := mem_P_at h hw
    have hw_supp : w ∈ c.supp := (ConnectedComponent.mem_supp_iff c w).mpr
      (htarget ((hφ_comp w).symm.trans ((ConnectedComponent.mem_supp_iff (target c) (φ w)).mp hz)))
    rcases (hPc c).2.2.1 huv ⟨w, hw_supp⟩
        ((Subtype.ext (hφ_at c hw_supp) : (⟨φ w, hz⟩ : (target c).supp) = _) ▸ hsup) with h | h
    exacts [Or.inl (congrArg Subtype.val h), Or.inr (congrArg Subtype.val h)]
  · obtain ⟨hu₁, hv₁, h₁', hz₁', hsup₁⟩ := mem_P_at h₁ hz₁
    obtain ⟨hu₂, hv₂, h₂', hz₂', hsup₂⟩ := mem_P_at h₂ hz₂
    have hcc : G₁.connectedComponentMk u₁ = G₁.connectedComponentMk u₂ := htarget
      (((ConnectedComponent.mem_supp_iff _ z).mp hz₁').symm.trans
        ((ConnectedComponent.mem_supp_iff _ z).mp hz₂'))
    let c₁ := G₁.connectedComponentMk u₁
    have hcast : ∀ {c d : G₁.ConnectedComponent}, c = d →
        ∀ (hdu : u₂ ∈ d.supp) (hdv : v₂ ∈ d.supp)
          (hadj : (G₁.induce d.supp).Adj ⟨u₂, hdu⟩ ⟨v₂, hdv⟩)
          (hzd : z ∈ (target d).supp) (hzc : z ∈ (target c).supp),
          ⟨z, hzd⟩ ∈ (Pc d hadj).support → ∃ (hcu : u₂ ∈ c.supp) (hcv : v₂ ∈ c.supp)
            (hadj' : (G₁.induce c.supp).Adj ⟨u₂, hcu⟩ ⟨v₂, hcv⟩),
            ⟨z, hzc⟩ ∈ (Pc c hadj').support := by
      rintro c _ rfl hdu hdv hadj _ _ hs; exact ⟨hdu, hdv, hadj, hs⟩
    obtain ⟨hu₂', hv₂', h₂'', hsup₂'⟩ := hcast hcc hu₂ hv₂ h₂' hz₂' hz₁' hsup₂
    have hsne : s((⟨u₁, hu₁⟩ : c₁.supp), ⟨v₁, hv₁⟩) ≠
        s(⟨u₂, hu₂'⟩, ⟨v₂, hv₂'⟩) := fun hs ↦ hne (by
      rcases Sym2.eq_iff.mp hs with ⟨h', h''⟩ | ⟨h', h''⟩ <;>
        simp only [Subtype.mk.injEq] at h' h'' <;> rcases h' with rfl <;> rcases h'' with rfl
      exacts [rfl, Sym2.eq_swap])
    have hres := (hPc c₁).2.2.2 h₁' h₂'' hsne ⟨z, hz₁'⟩ hsup₁ hsup₂'
    refine ⟨?_, ?_⟩
    · rcases hres.1 with h | h <;> have hval := congrArg Subtype.val h
      exacts [Or.inl (hval.trans (hφ_at c₁ hu₁).symm), Or.inr (hval.trans (hφ_at c₁ hv₁).symm)]
    · rcases hres.2 with h | h <;> have hval := congrArg Subtype.val h
      exacts [Or.inl (hval.trans (hφ_at c₁ hu₂').symm), Or.inr (hval.trans (hφ_at c₁ hv₂').symm)]

/-! ### Kruskal's tree theorem for finite forests and trees -/

/-- **Kruskal's Tree Theorem for Finite Forests (Topological Minor Order)**: the class of finite
acyclic simple graphs is partially well-ordered under `SimpleGraph.finTopologicalMinorRel`. -/
theorem partiallyWellOrderedOn_isAcyclic_finTopologicalMinorRel :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsAcyclic}.PartiallyWellOrderedOn
      finTopologicalMinorRel := by
  classical
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]; intro f hf
  obtain ⟨i, j, hij, hdom⟩ := (Order.wellQuasiOrdered_treeEmbed_eq (α := Unit)).dominatedSubword
    fun k ↦ forestCode (f k).2 (hf k)
  refine ⟨i, j, hij, finTopologicalMinorRel_iff.mpr ?_⟩
  let L₁ := compList (f i).2; let L₂ := compList (f j).2
  obtain ⟨e, he⟩ := Order.dominatedSubword_iff_exists_orderEmbedding.mp hdom
  let eIdx : Fin L₁.length ↪ Fin L₂.length := castMapEmbedding e
  let idx (c : (f i).2.ConnectedComponent) : Fin L₁.length :=
    ⟨L₁.idxOf c, List.idxOf_lt_length_iff.mpr (by
      let _ : Fintype (f i).2.ConnectedComponent := Fintype.ofFinite _
      exact Finset.mem_toList.mpr (Finset.mem_univ c))⟩
  have hidx (c) : L₁[(idx c).1] = c := List.getElem_idxOf _
  let target (c : (f i).2.ConnectedComponent) : (f j).2.ConnectedComponent := L₂[(eIdx (idx c)).1]
  have htarget_inj : Function.Injective target := fun c₁ c₂ heq ↦ by
    have hi1 : idx c₁ = idx c₂ :=
      nodup_getElem_castMap_injective (Finset.nodup_toList _) e heq
    rw [← hidx c₁, ← hidx c₂, hi1]
  refine isTopologicalMinor_of_components target htarget_inj fun c ↦ ?_
  have hem := he (Fin.cast (List.length_map _).symm (idx c)); dsimp only [forestCode] at hem
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map, List.getElem_map] at hem
  refine (congrArg (fun x : (f i).2.ConnectedComponent ↦
    IsTopologicalMinor ((f i).2.induce x.supp) ((f j).2.induce (target c).supp))
    (hidx c)).mp ?_
  exact IsTree.isTopologicalMinor_of_treeEmbed ((hf i).isTree_connectedComponent _) _
    ((hf j).isTree_connectedComponent _) _ hem

/-- **Kruskal's Tree Theorem for Finite Forests (Graph Minor Order)**: the class of finite acyclic
simple graphs is partially well-ordered under `SimpleGraph.finMinorRel`. -/
theorem partiallyWellOrderedOn_isAcyclic_finMinorRel :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsAcyclic}.PartiallyWellOrderedOn finMinorRel := by
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]; intro f hf
  obtain ⟨i, j, hij, htm⟩ := Set.partiallyWellOrderedOn_iff_exists_lt.mp
    partiallyWellOrderedOn_isAcyclic_finTopologicalMinorRel f hf
  exact ⟨i, j, hij, finMinorRel_iff.mpr (finTopologicalMinorRel_iff.mp htm).isMinor⟩

/-- Any infinite sequence of finite acyclic simple graphs on universe-polymorphic vertex types
admits indices `i < j` with `SimpleGraph.IsTopologicalMinor (G i) (G j)`. -/
theorem exists_lt_isTopologicalMinor_of_isAcyclic (V : ℕ → Type u) [∀ n, Finite (V n)]
    (G : ∀ n, SimpleGraph (V n)) (hacyc : ∀ n, (G n).IsAcyclic) :
    ∃ i j : ℕ, i < j ∧ IsTopologicalMinor (G i) (G j) := by
  let f (n : ℕ) : Σ m : ℕ, SimpleGraph (Fin m) :=
    ⟨Nat.card (V n), (G n).comap (Finite.equivFin (V n)).symm⟩
  obtain ⟨i, j, hij, htm⟩ := (Set.partiallyWellOrderedOn_iff_exists_lt.mp
    partiallyWellOrderedOn_isAcyclic_finTopologicalMinorRel) f fun n ↦
    ((Iso.comap (Finite.equivFin (V n)).symm (G n)).isAcyclic_iff).mpr (hacyc n)
  exact ⟨i, j, hij,
    (Iso.comap (Finite.equivFin (V i)).symm (G i)).isTopologicalMinor_congr_left.mp
      ((Iso.comap (Finite.equivFin (V j)).symm (G j)).isTopologicalMinor_congr_right.mp
        (finTopologicalMinorRel_iff.mp htm))⟩

/-- Any infinite sequence of finite acyclic simple graphs on universe-polymorphic vertex types
admits indices `i < j` with `SimpleGraph.IsMinor (G i) (G j)`. -/
theorem exists_lt_isMinor_of_isAcyclic (V : ℕ → Type u) [∀ n, Finite (V n)]
    (G : ∀ n, SimpleGraph (V n)) (hacyc : ∀ n, (G n).IsAcyclic) :
    ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j) :=
  let ⟨i, j, hij, htm⟩ := exists_lt_isTopologicalMinor_of_isAcyclic V G hacyc
  ⟨i, j, hij, htm.isMinor⟩

/-- **Kruskal's Tree Theorem (Finite Trees, Topological Minor Order)**: the class of finite simple
trees is partially well-ordered under `SimpleGraph.finTopologicalMinorRel`. -/
theorem partiallyWellOrderedOn_isTree_finTopologicalMinorRel :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsTree}.PartiallyWellOrderedOn
      finTopologicalMinorRel :=
  partiallyWellOrderedOn_isAcyclic_finTopologicalMinorRel.mono fun _ h ↦ h.isAcyclic

/-- **Kruskal's Tree Theorem (Finite Trees, Graph Minor Order)**: the class of finite simple trees
is partially well-ordered under `SimpleGraph.finMinorRel`. -/
theorem partiallyWellOrderedOn_isTree_finMinorRel :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsTree}.PartiallyWellOrderedOn finMinorRel :=
  partiallyWellOrderedOn_isAcyclic_finMinorRel.mono fun _ h ↦ h.isAcyclic

/-- Any infinite sequence of finite trees on universe-polymorphic vertex types admits indices
`i < j` with `SimpleGraph.IsMinor (G i) (G j)`. -/
theorem exists_lt_isMinor_of_isTree (V : ℕ → Type u) [∀ n, Finite (V n)]
    (G : ∀ n, SimpleGraph (V n)) (htree : ∀ n, (G n).IsTree) :
    ∃ i j : ℕ, i < j ∧ IsMinor (G i) (G j) :=
  exists_lt_isMinor_of_isAcyclic V G fun n ↦ (htree n).isAcyclic

/-- Sharpness contrast for topological-minor WQO: finite acyclic graphs are partially well-ordered
under `SimpleGraph.finTopologicalMinorRel`, whereas general finite simple graphs are not
well-quasi-ordered under `SimpleGraph.finTopologicalMinorRel`. -/
theorem partiallyWellOrderedOn_isAcyclic_and_not_wqo_finTopologicalMinorRel :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsAcyclic}.PartiallyWellOrderedOn
        finTopologicalMinorRel ∧
      ¬ WellQuasiOrdered finTopologicalMinorRel :=
  ⟨partiallyWellOrderedOn_isAcyclic_finTopologicalMinorRel,
    not_wellQuasiOrdered_finTopologicalMinorRel⟩

-- Non-degenerate sanity check on concrete nontrivial finite trees `pathGraph 2` and `pathGraph 3`.
example :
    (pathGraph 2).IsTree ∧ (pathGraph 3).IsTree ∧ IsTopologicalMinor (pathGraph 2) (pathGraph 3) :=
  ⟨isTree_pathGraph.mpr (by decide), isTree_pathGraph.mpr (by decide),
    ({ toHom := ⟨Fin.castLE (by decide), fun {u v} huv ↦ by
         simpa [pathGraph_adj] using huv⟩
       injective' := Fin.castLE_injective (by decide) } :
      Copy (pathGraph 2) (pathGraph 3)).isTopologicalMinor⟩

end KruskalFiniteForests

end PaperLib.SimpleGraph
