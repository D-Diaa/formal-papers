/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

import Mathlib.Tactic.FinCases

/-!
# 1-Extendable Simple Graphs, Weighted 1-Extendability, and Modular Characterizations

Under standard Lean axioms, this module develops Berge's class of *1-extendable* simple graphs
(*B-graphs*, in which every vertex belongs to a maximum independent set) together with vertex-weight
generalizations (`IsMaxWeightIndepSet`, `maxIndepWeight`, `IsWeightOneExtendable`), sum and
complete-join characterizations, universal-vertex rigidity, module heredity, Gallai
modular-quotient characterizations, and the balanced-part characterization of 1-extendable complete
multipartite graphs.

## Main definitions

* `PaperLib.SimpleGraph.vertexSetWeight`, `PaperLib.SimpleGraph.IsMaxWeightIndepSet`,
  `PaperLib.SimpleGraph.maxIndepWeight`: total vertex weight of a finset, maximum-weight independent
  finsets, and the maximum independent weight $\alpha_\omega(G)$ on finite vertex types.
* `PaperLib.SimpleGraph.IsOneExtendable`: every vertex of a finite simple graph `G` belongs to at
  least one maximum independent set (`_root_.SimpleGraph.IsMaximumIndepSet`).
* `PaperLib.SimpleGraph.IsWeightOneExtendable`: every vertex of `G` belongs to at least one
  maximum-weight independent finset (`IsMaxWeightIndepSet G ω`).

## Main results

* `PaperLib.SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum`,
  `PaperLib.SimpleGraph.isOneExtendable_iff_forall_exists_isNIndepSet`,
  `PaperLib.SimpleGraph.isWeightOneExtendable_const_one_iff`: characterizations via `G.indepNum`
  and unit vertex weights.
* `PaperLib.SimpleGraph.isOneExtendable_of_subsingleton`,
  `PaperLib.SimpleGraph.isOneExtendable_bot`,
  `PaperLib.SimpleGraph.isOneExtendable_top`,
  `PaperLib.SimpleGraph.isOneExtendable_iff_of_iso`,
  `PaperLib.SimpleGraph.isWeightOneExtendable_iff_of_iso`: base graphs and isomorphism invariance.
* `PaperLib.SimpleGraph.eq_top_of_isOneExtendable_of_forall_adj`: a finite 1-extendable graph
  possessing a universal vertex is complete (`G = ⊤`).
* `PaperLib.SimpleGraph.indepNum_sum`, `PaperLib.SimpleGraph.indepNum_join`,
  `PaperLib.SimpleGraph.isOneExtendable_sum_iff`,
  `PaperLib.SimpleGraph.isOneExtendable_join_iff`: independence numbers and 1-extendability of
  disjoint sums `G ⊕g H` and complete joins `G.join H`.
* `PaperLib.SimpleGraph.isOneExtendable_induce_of_isModule`,
  `PaperLib.SimpleGraph.maxIndepWeight_modularQuotient_eq_indepNum`,
  `PaperLib.SimpleGraph.isWeightOneExtendable_modularQuotient_of_isOneExtendable`,
  `PaperLib.SimpleGraph.isOneExtendable_iff_isModularPartition`: heredity to graph modules and
  Gallai modular-quotient characterization via vertex weights `t ↦ (G.induce (P t)).indepNum`.
* `PaperLib.SimpleGraph.indepNum_completeMultipartiteGraph`,
  `PaperLib.SimpleGraph.isOneExtendable_completeMultipartiteGraph_iff`,
  `PaperLib.SimpleGraph.isOneExtendable_iff_of_isCompleteMultipartite`: a finite complete
  multipartite graph with nonempty parts is 1-extendable if and only if all parts have equal
  cardinality.

## References

* C. Berge, *Some common properties for regularizable graphs, edge-critical graphs and B-graphs*,
  Tohoku Math. J. (2) **34** (1982), no. 4, 595–609.
* M. D. Plummer, *Some covering concepts in graphs*, J. Combinatorial Theory **8** (1970), 91–98.
* N. Dean and J. Zito, *Well-covered graphs and extendability*, Discrete Math. **126** (1994),
  67–80.
* S. Klein, C. P. de Mello, and A. Morgana, *Recognizing well-covered graphs of families with
  special $P_4$-components*, Graphs Combin. **29** (2013), 553–567.

## Tags

simple graph, 1-extendable graph, B-graph, maximum independent set, modular decomposition, complete
multipartite graph
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Vertex Weights, Unweighted and Weighted 1-Extendability -/

section Basic

variable {V W M : Type*}

/-- Total weight `∑ v ∈ S, ω v` of a vertex finset `S` with respect to `ω : V → M`. -/
@[expose]
def vertexSetWeight [AddCommMonoid M] (ω : V → M) (S : Finset V) : M :=
  ∑ v ∈ S, ω v

/-- Mapping a finset along an embedding pulls back `vertexSetWeight`. -/
theorem vertexSetWeight_map [AddCommMonoid M] (ω : W → M) (f : V ↪ W) (S : Finset V) :
    vertexSetWeight ω (S.map f) = vertexSetWeight (ω ∘ f) S :=
  Finset.sum_map S f ω

/-- A finset `S` is a **maximum-weight independent set** of `G` with respect to `ω : V → M` if `S`
is independent in `G` and has maximum `vertexSetWeight ω` among all independent finsets of `G`. -/
def IsMaxWeightIndepSet [AddCommMonoid M] [Preorder M] (G : _root_.SimpleGraph V) (ω : V → M)
    (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧
    ∀ T : Finset V, G.IsIndepSet (T : Set V) → vertexSetWeight ω T ≤ vertexSetWeight ω S

/-- Underlying independence of a `IsMaxWeightIndepSet`. -/
theorem IsMaxWeightIndepSet.isIndepSet [AddCommMonoid M] [Preorder M] {G : _root_.SimpleGraph V}
    {ω : V → M} {S : Finset V} (h : IsMaxWeightIndepSet G ω S) :
    G.IsIndepSet (S : Set V) :=
  h.1

/-- Weight maximality of a `IsMaxWeightIndepSet`. -/
theorem IsMaxWeightIndepSet.maximum [AddCommMonoid M] [Preorder M] {G : _root_.SimpleGraph V}
    {ω : V → M} {S : Finset V} (h : IsMaxWeightIndepSet G ω S) (T : Finset V)
    (hT : G.IsIndepSet (T : Set V)) :
    vertexSetWeight ω T ≤ vertexSetWeight ω S :=
  h.2 T hT

/-- Under constant unit `ℕ`-weights on a finite vertex type, `IsMaxWeightIndepSet` coincides with
`SimpleGraph.IsMaximumIndepSet`. -/
theorem isMaxWeightIndepSet_const_one_iff [Finite V] {G : _root_.SimpleGraph V} {S : Finset V} :
    IsMaxWeightIndepSet G (fun _ ↦ (1 : ℕ)) S ↔ G.IsMaximumIndepSet S := by
  rw [IsMaxWeightIndepSet, isMaximumIndepSet_iff]
  simp [vertexSetWeight]

/-- Graph isomorphisms preserve and reflect `IsMaxWeightIndepSet` under weight pullback. -/
theorem isMaxWeightIndepSet_image_iff [AddCommMonoid M] [Preorder M] {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (e : G ≃g H) (ω : W → M) (S : Finset V) :
    IsMaxWeightIndepSet H ω (S.map e.toEquiv.toEmbedding) ↔
      IsMaxWeightIndepSet G (ω ∘ e) S := by
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨?_, fun T hT ↦ ?_⟩, fun ⟨hS, hmax⟩ ↦ ⟨?_, fun T hT ↦ ?_⟩⟩
  · intro a ha b hb hab hadj
    exact hS (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb, rfl⟩))
      (e.injective.ne hab) (e.map_adj_iff.mpr hadj)
  · have hT' : H.IsIndepSet ((T.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
      exact hT ha hb (e.injective.ne_iff.mp hab) (e.map_adj_iff.mp hadj)
    have hle := hmax (T.map e.toEquiv.toEmbedding) hT'
    rw [vertexSetWeight_map, vertexSetWeight_map] at hle
    exact hle
  · rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact hS ha hb (e.injective.ne_iff.mp hab) (e.map_adj_iff.mp hadj)
  · have hT' : G.IsIndepSet ((T.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
      exact hT ha hb (e.symm.injective.ne_iff.mp hab) (e.symm.map_adj_iff.mp hadj)
    have hle := hmax (T.map e.symm.toEquiv.toEmbedding) hT'
    have hcomp : (ω ∘ e) ∘ e.symm.toEquiv.toEmbedding = ω :=
      funext fun x ↦ congrArg ω (e.apply_symm_apply x)
    rw [vertexSetWeight_map, hcomp] at hle
    rw [vertexSetWeight_map]
    exact hle

/-- The **maximum independent weight** $\alpha_\omega(G)$ of a finite simple graph `G` with weights
`ω : V → M` in a linearly ordered additive commutative monoid. -/
noncomputable def maxIndepWeight [Finite V] [AddCommMonoid M] [LinearOrder M]
    (G : _root_.SimpleGraph V) (ω : V → M) : M := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ((Finset.univ : Finset V).powerset.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsIndepSet]⟩⟩
    (vertexSetWeight ω)

/-- Every independent finset of `G` has weight at most `maxIndepWeight G ω`. -/
theorem vertexSetWeight_le_maxIndepWeight [Finite V] [AddCommMonoid M] [LinearOrder M]
    {G : _root_.SimpleGraph V} {ω : V → M} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    vertexSetWeight ω S ≤ maxIndepWeight G ω := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ind : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter fun T : Finset V ↦ G.IsIndepSet (T : Set V)
  have hne : ind.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsIndepSet]⟩⟩
  have hSeval : Finset.sup' ind hne (vertexSetWeight ω) = maxIndepWeight G ω := by
    unfold maxIndepWeight
    rfl
  rw [← hSeval]
  exact Finset.le_sup' (vertexSetWeight ω)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)

/-- Every finite simple graph attains `maxIndepWeight G ω` on some maximum-weight independent
finset. -/
theorem exists_isMaxWeightIndepSet [Finite V] [AddCommMonoid M] [LinearOrder M]
    (G : _root_.SimpleGraph V) (ω : V → M) :
    ∃ S : Finset V, IsMaxWeightIndepSet G ω S ∧ vertexSetWeight ω S = maxIndepWeight G ω := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ind : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)
  have hne : ind.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsIndepSet]⟩⟩
  obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_sup' hne (vertexSetWeight ω)
  have hSeval : Finset.sup' ind hne (vertexSetWeight ω) = maxIndepWeight G ω := by
    unfold maxIndepWeight
    rfl
  refine ⟨S, ⟨(Finset.mem_filter.mp hSmem).2, fun T hT ↦ ?_⟩, hSeq.symm.trans hSeval⟩
  rw [← hSeq]
  exact Finset.le_sup' (vertexSetWeight ω)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hT⟩)

/-- Characterization of `IsMaxWeightIndepSet` on `[Finite V]` via `maxIndepWeight`. -/
theorem isMaxWeightIndepSet_iff_maxIndepWeight [Finite V] [AddCommMonoid M] [LinearOrder M]
    {G : _root_.SimpleGraph V} {ω : V → M} {S : Finset V} :
    IsMaxWeightIndepSet G ω S ↔
      G.IsIndepSet (S : Set V) ∧ vertexSetWeight ω S = maxIndepWeight G ω := by
  refine ⟨fun h ↦ ⟨h.isIndepSet, le_antisymm (vertexSetWeight_le_maxIndepWeight h.isIndepSet) ?_⟩,
    fun ⟨hS, heq⟩ ↦ ⟨hS, fun T hT ↦ heq ▸ vertexSetWeight_le_maxIndepWeight hT⟩⟩
  obtain ⟨T, hT, hTeq⟩ := exists_isMaxWeightIndepSet G ω
  exact hTeq ▸ h.maximum T hT.isIndepSet

/-- Graph isomorphisms preserve `maxIndepWeight` under weight pullback. -/
theorem maxIndepWeight_eq_of_iso [Finite V] [Finite W] [AddCommMonoid M] [LinearOrder M]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (ω : W → M) :
    maxIndepWeight G (ω ∘ e) = maxIndepWeight H ω := by
  obtain ⟨S, hS, hSeq⟩ := exists_isMaxWeightIndepSet G (ω ∘ e)
  have hS' : IsMaxWeightIndepSet H ω (S.map e.toEquiv.toEmbedding) :=
    (isMaxWeightIndepSet_image_iff e ω S).mpr hS
  rw [← hSeq, ← (isMaxWeightIndepSet_iff_maxIndepWeight.mp hS').2, vertexSetWeight_map]
  rfl

/-- A finite simple graph `G` is **1-extendable** (or a **B-graph** in the sense of Berge) if every
vertex `v : V` belongs to at least one maximum independent set of `G`. -/
def IsOneExtendable [Finite V] (G : _root_.SimpleGraph V) : Prop :=
  ∀ v : V, ∃ S : Finset V, G.IsMaximumIndepSet S ∧ v ∈ S

/-- A simple graph `G` is **weight-1-extendable** with respect to vertex weights `ω : V → M` if
every vertex `v : V` belongs to at least one maximum-weight independent finset of `G`. -/
def IsWeightOneExtendable [AddCommMonoid M] [Preorder M] (G : _root_.SimpleGraph V) (ω : V → M) :
    Prop :=
  ∀ v : V, ∃ S : Finset V, IsMaxWeightIndepSet G ω S ∧ v ∈ S

/-- On a finite vertex type, a finset `S` is a maximum independent set of `G` if and only if `S` is
a `G.indepNum`-independent set of `G`. -/
theorem isMaximumIndepSet_iff_isNIndepSet_indepNum [Finite V] {G : _root_.SimpleGraph V}
    {S : Finset V} : G.IsMaximumIndepSet S ↔ G.IsNIndepSet G.indepNum S := by
  rw [isMaximumIndepSet_iff, isNIndepSet_iff]
  refine and_congr_right fun hS ↦ ⟨G.maximumIndepSet_card_eq_indepNum S ∘ .mk hS, fun hcard T hT ↦
    hcard ▸ hT.card_le_indepNum⟩

/-- A finite simple graph `G` is 1-extendable if and only if every vertex belongs to an independent
finset of cardinality `G.indepNum`. -/
theorem isOneExtendable_iff_forall_exists_isNIndepSet [Finite V] {G : _root_.SimpleGraph V} :
    IsOneExtendable G ↔ ∀ v : V, ∃ S : Finset V, G.IsNIndepSet G.indepNum S ∧ v ∈ S := by
  simp only [IsOneExtendable, isMaximumIndepSet_iff_isNIndepSet_indepNum]

/-- Under constant unit `ℕ`-weights, `IsWeightOneExtendable` coincides with `IsOneExtendable`. -/
theorem isWeightOneExtendable_const_one_iff [Finite V] {G : _root_.SimpleGraph V} :
    IsWeightOneExtendable G (fun _ ↦ (1 : ℕ)) ↔ IsOneExtendable G := by
  simp only [IsWeightOneExtendable, IsOneExtendable, isMaxWeightIndepSet_const_one_iff]

/-- Characterization of `IsWeightOneExtendable` on `[Finite V]` via `maxIndepWeight G ω`. -/
theorem isWeightOneExtendable_iff_maxIndepWeight [Finite V] [AddCommMonoid M] [LinearOrder M]
    {G : _root_.SimpleGraph V} {ω : V → M} :
    IsWeightOneExtendable G ω ↔
      ∀ v : V, ∃ S : Finset V,
        G.IsIndepSet (S : Set V) ∧ vertexSetWeight ω S = maxIndepWeight G ω ∧ v ∈ S := by
  simp only [IsWeightOneExtendable, isMaxWeightIndepSet_iff_maxIndepWeight, and_assoc]

/-- Decidability of `IsOneExtendable` on `[Fintype V]` with decidable equality and adjacency. -/
instance instDecidableIsOneExtendable [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] : Decidable (IsOneExtendable G) :=
  let ind : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)
  decidable_of_iff
    (∀ v : V,
      (ind.filter fun S ↦ (ind.filter fun T ↦ ¬ T.card ≤ S.card) = ∅ ∧ v ∈ S).Nonempty)
    (by
      rw [IsOneExtendable]
      refine forall_congr' fun v ↦ ⟨fun ⟨S, hSf⟩ ↦ ?_, fun ⟨S, hS, hv⟩ ↦ ?_⟩
      · obtain ⟨hSind, hemp, hv⟩ := Finset.mem_filter.mp hSf
        refine ⟨S, ⟨(Finset.mem_filter.mp hSind).2, fun T hT ↦ ?_⟩, hv⟩
        by_contra hnot
        exact Finset.eq_empty_iff_forall_notMem.mp hemp T
          (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hT⟩, hnot⟩)
      · refine ⟨S, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS.isIndepSet⟩,
           Finset.eq_empty_iff_forall_notMem.mpr fun T hTf ↦ ?_, hv⟩⟩
        obtain ⟨hTind, hnot⟩ := Finset.mem_filter.mp hTf
        exact hnot (hS.maximum T (Finset.mem_filter.mp hTind).2))

/-- Decidability of `IsWeightOneExtendable` on `[Fintype V]` with decidable order on weights. -/
instance instDecidableIsWeightOneExtendable [Fintype V] [DecidableEq V] [AddCommMonoid M]
    [Preorder M] [DecidableLE M] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → M) : Decidable (IsWeightOneExtendable G ω) :=
  let ind : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)
  decidable_of_iff
    (∀ v : V,
      (ind.filter fun S ↦
        (ind.filter fun T ↦ ¬ vertexSetWeight ω T ≤ vertexSetWeight ω S) = ∅ ∧
          v ∈ S).Nonempty)
    (by
      rw [IsWeightOneExtendable]
      refine forall_congr' fun v ↦ ⟨fun ⟨S, hSf⟩ ↦ ?_, fun ⟨S, hS, hv⟩ ↦ ?_⟩
      · obtain ⟨hSind, hemp, hv⟩ := Finset.mem_filter.mp hSf
        refine ⟨S, ⟨(Finset.mem_filter.mp hSind).2, fun T hT ↦ ?_⟩, hv⟩
        by_contra hnot
        exact Finset.eq_empty_iff_forall_notMem.mp hemp T
          (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hT⟩, hnot⟩)
      · refine ⟨S, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS.isIndepSet⟩,
           Finset.eq_empty_iff_forall_notMem.mpr fun T hTf ↦ ?_, hv⟩⟩
        obtain ⟨hTind, hnot⟩ := Finset.mem_filter.mp hTf
        exact hnot (hS.maximum T (Finset.mem_filter.mp hTind).2))

/-- Every simple graph on a subsingleton vertex type is 1-extendable. -/
theorem isOneExtendable_of_subsingleton [Subsingleton V] (G : _root_.SimpleGraph V) :
    IsOneExtendable G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro v
  refine ⟨{v}, ⟨by simp [IsIndepSet], fun T _ ↦ ?_⟩, Finset.mem_singleton_self v⟩
  have hle : T.card ≤ Fintype.card V := Finset.card_le_univ T
  have hcard : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  simpa using hle.trans hcard

/-- Every finite edgeless graph `⊥` is 1-extendable. -/
@[simp]
theorem isOneExtendable_bot [Finite V] : IsOneExtendable (⊥ : _root_.SimpleGraph V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact fun v ↦ ⟨Finset.univ, ⟨fun _ _ _ _ _ hadj ↦ hadj, fun T _ ↦ Finset.card_le_univ T⟩,
    Finset.mem_univ v⟩

/-- Every finite complete graph `⊤` is 1-extendable. -/
@[simp]
theorem isOneExtendable_top [Finite V] : IsOneExtendable (⊤ : _root_.SimpleGraph V) := by
  classical
  intro v
  refine ⟨{v}, ⟨by simp [IsIndepSet], fun T hT ↦ ?_⟩, Finset.mem_singleton_self v⟩
  rw [Finset.card_singleton]
  exact Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab
    exact hT (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab hab

/-- Graph isomorphisms preserve and reflect `IsWeightOneExtendable` under weight pullback. -/
theorem isWeightOneExtendable_iff_of_iso [AddCommMonoid M] [Preorder M]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (ω : W → M) :
    IsWeightOneExtendable G (ω ∘ e) ↔ IsWeightOneExtendable H ω := by
  refine ⟨fun hG w ↦ ?_, fun hH v ↦ ?_⟩
  · obtain ⟨S, hS, hw⟩ := hG (e.symm w)
    refine ⟨S.map e.toEquiv.toEmbedding, (isMaxWeightIndepSet_image_iff e ω S).mpr hS, ?_⟩
    exact Finset.mem_map.mpr ⟨e.symm w, hw, e.apply_symm_apply w⟩
  · obtain ⟨T, hT, hv⟩ := hH (e v)
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · have hcomp : (ω ∘ e) ∘ e.symm = ω := funext fun x ↦ congrArg ω (e.apply_symm_apply x)
      exact (isMaxWeightIndepSet_image_iff e.symm (ω ∘ e) T).mpr (hcomp.symm ▸ hT)
    · exact Finset.mem_map.mpr ⟨e v, hv, e.symm_apply_apply v⟩

/-- Graph isomorphisms preserve and reflect `IsOneExtendable`. -/
theorem isOneExtendable_iff_of_iso [Finite V] [Finite W] {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (e : G ≃g H) : IsOneExtendable G ↔ IsOneExtendable H := by
  rw [← isWeightOneExtendable_const_one_iff, ← isWeightOneExtendable_const_one_iff]
  exact isWeightOneExtendable_iff_of_iso e (fun _ ↦ (1 : ℕ))

/-- If a finite 1-extendable graph `G` has a universal vertex `v` adjacent to every `u ≠ v`, then
`G` is the complete graph `⊤`. -/
theorem eq_top_of_isOneExtendable_of_forall_adj [Finite V] {G : _root_.SimpleGraph V}
    (hG : IsOneExtendable G) {v : V} (hv : ∀ u : V, u ≠ v → G.Adj v u) : G = ⊤ := by
  classical
  obtain ⟨S, hS, hvS⟩ := hG v
  have hS_sub : S ⊆ {v} := fun u huS ↦ by
    by_contra huv
    have hne : u ≠ v := Finset.notMem_singleton.mp huv
    exact hS.isIndepSet hvS huS hne.symm (hv u hne)
  have hcard1 : S.card ≤ 1 := (Finset.card_le_card hS_sub).trans (by simp)
  ext a b
  rw [top_adj]
  refine ⟨G.ne_of_adj, fun hab ↦ ?_⟩
  by_contra hnadj
  have hpair : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [hxy rfl, hnadj hadj, hnadj hadj.symm, hxy rfl]
  have hle := hS.maximum {a, b} hpair
  rw [Finset.card_pair hab] at hle
  omega

end Basic

/-! ### 2. Disjoint Sums and Complete Joins -/

section SumAndJoin

variable {V W : Type*}

/-- Independence number of a disjoint sum: `(G ⊕g H).indepNum = G.indepNum + H.indepNum`. -/
@[simp]
theorem indepNum_sum [Finite V] [Finite W] (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    (G ⊕g H).indepNum = G.indepNum + H.indepNum := by
  rw [← cliqueNum_compl, compl_sum_eq_join_compl, cliqueNum_join, cliqueNum_compl, cliqueNum_compl]

/-- Independence number of a complete join: `(G.join H).indepNum = max G.indepNum H.indepNum`. -/
@[simp]
theorem indepNum_join [Finite V] [Finite W] (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    (G.join H).indepNum = max G.indepNum H.indepNum := by
  rw [← cliqueNum_compl, compl_join_eq_sum_compl, cliqueNum_sum, cliqueNum_compl, cliqueNum_compl]

private lemma isIndepSet_toLeft_sum {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    {S : Finset (V ⊕ W)} (hS : (G ⊕g H).IsIndepSet (S : Set (V ⊕ W))) :
    G.IsIndepSet (S.toLeft : Set V) :=
  fun _ hu _ hv hne hadj ↦ hS (Finset.mem_toLeft.mp hu) (Finset.mem_toLeft.mp hv)
    (Sum.inl_injective.ne hne) (sum_adj_inl.mpr hadj)

private lemma isIndepSet_toRight_sum {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    {S : Finset (V ⊕ W)} (hS : (G ⊕g H).IsIndepSet (S : Set (V ⊕ W))) :
    H.IsIndepSet (S.toRight : Set W) :=
  fun _ hu _ hv hne hadj ↦ hS (Finset.mem_toRight.mp hu) (Finset.mem_toRight.mp hv)
    (Sum.inr_injective.ne hne) (sum_adj_inr.mpr hadj)

private lemma isIndepSet_disjSum {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    {S₁ : Finset V} {S₂ : Finset W} (h₁ : G.IsIndepSet (S₁ : Set V))
    (h₂ : H.IsIndepSet (S₂ : Set W)) :
    (G ⊕g H).IsIndepSet ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
  rintro (u₁ | w₁) h₁' (u₂ | w₂) h₂' hne hadj
  · exact h₁ (Finset.inl_mem_disjSum.mp h₁') (Finset.inl_mem_disjSum.mp h₂')
      (Sum.inl_injective.ne_iff.mp hne) (sum_adj_inl.mp hadj)
  · exact not_adj_sum_inl_inr u₁ w₂ hadj
  · exact not_adj_sum_inl_inr u₂ w₁ hadj.symm
  · exact h₂ (Finset.inr_mem_disjSum.mp h₁') (Finset.inr_mem_disjSum.mp h₂')
      (Sum.inr_injective.ne_iff.mp hne) (sum_adj_inr.mp hadj)

/-- A disjoint sum `G ⊕g H` of finite graphs is 1-extendable if and only if both `G` and `H` are
1-extendable. -/
theorem isOneExtendable_sum_iff [Finite V] [Finite W] {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} :
    IsOneExtendable (G ⊕g H) ↔ IsOneExtendable G ∧ IsOneExtendable H := by
  simp only [isOneExtendable_iff_forall_exists_isNIndepSet, indepNum_sum]
  refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun w ↦ ?_⟩, fun ⟨hG, hH⟩ x ↦ ?_⟩
  · obtain ⟨S, hS, huS⟩ := h (.inl u)
    have hL := (isIndepSet_toLeft_sum hS.isIndepSet).card_le_indepNum
    have hR := (isIndepSet_toRight_sum hS.isIndepSet).card_le_indepNum
    have hsum := Finset.card_toLeft_add_card_toRight (u := S)
    have hcard : S.toLeft.card = G.indepNum := by have := hS.card_eq; omega
    exact ⟨S.toLeft, ⟨isIndepSet_toLeft_sum hS.isIndepSet, hcard⟩, Finset.mem_toLeft.mpr huS⟩
  · obtain ⟨S, hS, hwS⟩ := h (.inr w)
    have hL := (isIndepSet_toLeft_sum hS.isIndepSet).card_le_indepNum
    have hR := (isIndepSet_toRight_sum hS.isIndepSet).card_le_indepNum
    have hsum := Finset.card_toLeft_add_card_toRight (u := S)
    have hcard : S.toRight.card = H.indepNum := by have := hS.card_eq; omega
    exact ⟨S.toRight, ⟨isIndepSet_toRight_sum hS.isIndepSet, hcard⟩, Finset.mem_toRight.mpr hwS⟩
  · rcases x with u | w
    · obtain ⟨S₁, hS₁, hu⟩ := hG u
      obtain ⟨S₂, hS₂⟩ := H.exists_isNIndepSet_indepNum
      refine ⟨S₁.disjSum S₂, ⟨isIndepSet_disjSum hS₁.isIndepSet hS₂.isIndepSet, ?_⟩,
        Finset.inl_mem_disjSum.mpr hu⟩
      rw [Finset.card_disjSum, hS₁.card_eq, hS₂.card_eq]
    · obtain ⟨S₁, hS₁⟩ := G.exists_isNIndepSet_indepNum
      obtain ⟨S₂, hS₂, hw⟩ := hH w
      refine ⟨S₁.disjSum S₂, ⟨isIndepSet_disjSum hS₁.isIndepSet hS₂.isIndepSet, ?_⟩,
        Finset.inr_mem_disjSum.mpr hw⟩
      rw [Finset.card_disjSum, hS₁.card_eq, hS₂.card_eq]

/-- A complete join `G.join H` of nonempty finite graphs is 1-extendable if and only if both `G`
and `H` are 1-extendable and `G.indepNum = H.indepNum`. -/
theorem isOneExtendable_join_iff [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} :
    IsOneExtendable (G.join H) ↔
      IsOneExtendable G ∧ IsOneExtendable H ∧ G.indepNum = H.indepNum := by
  simp only [isOneExtendable_iff_forall_exists_isNIndepSet, indepNum_join]
  refine ⟨fun h ↦ ?_, fun ⟨hG, hH, heq⟩ x ↦ ?_⟩
  · have hleft_all : ∀ u : V, ∃ S₁ : Finset V,
        G.IsIndepSet (S₁ : Set V) ∧ S₁.card = max G.indepNum H.indepNum ∧ u ∈ S₁ := fun u ↦ by
      obtain ⟨S, hS, huS⟩ := h (.inl u)
      have hRempty : S.toRight = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        hS.isIndepSet huS (Finset.mem_toRight.mp hw) Sum.inl_ne_inr (join_adj_inl_inr u w)
      have hL : G.IsIndepSet (S.toLeft : Set V) := fun _ ha _ hb hne hadj ↦
        hS.isIndepSet (Finset.mem_toLeft.mp ha) (Finset.mem_toLeft.mp hb)
          (Sum.inl_injective.ne hne) (join_adj_inl.mpr hadj)
      have hcard : S.toLeft.card = max G.indepNum H.indepNum := by
        have hsum := Finset.card_toLeft_add_card_toRight (u := S)
        rw [hRempty, Finset.card_empty, add_zero] at hsum
        exact hsum.trans hS.card_eq
      exact ⟨S.toLeft, hL, hcard, Finset.mem_toLeft.mpr huS⟩
    have hright_all : ∀ w : W, ∃ S₂ : Finset W,
        H.IsIndepSet (S₂ : Set W) ∧ S₂.card = max G.indepNum H.indepNum ∧ w ∈ S₂ := fun w ↦ by
      obtain ⟨S, hS, hwS⟩ := h (.inr w)
      have hLempty : S.toLeft = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        hS.isIndepSet (Finset.mem_toLeft.mp hu) hwS Sum.inl_ne_inr (join_adj_inl_inr u w)
      have hR : H.IsIndepSet (S.toRight : Set W) := fun _ ha _ hb hne hadj ↦
        hS.isIndepSet (Finset.mem_toRight.mp ha) (Finset.mem_toRight.mp hb)
          (Sum.inr_injective.ne hne) (join_adj_inr.mpr hadj)
      have hcard : S.toRight.card = max G.indepNum H.indepNum := by
        have hsum := Finset.card_toLeft_add_card_toRight (u := S)
        rw [hLempty, Finset.card_empty, zero_add] at hsum
        exact hsum.trans hS.card_eq
      exact ⟨S.toRight, hR, hcard, Finset.mem_toRight.mpr hwS⟩
    obtain ⟨u₀⟩ := ‹Nonempty V›
    obtain ⟨w₀⟩ := ‹Nonempty W›
    obtain ⟨S₁₀, hS₁₀, hcard₁₀, -⟩ := hleft_all u₀
    obtain ⟨S₂₀, hS₂₀, hcard₂₀, -⟩ := hright_all w₀
    have hle₁ : max G.indepNum H.indepNum ≤ G.indepNum := hcard₁₀ ▸ hS₁₀.card_le_indepNum
    have hle₂ : max G.indepNum H.indepNum ≤ H.indepNum := hcard₂₀ ▸ hS₂₀.card_le_indepNum
    have heq : G.indepNum = H.indepNum := by omega
    refine ⟨fun u ↦ ?_, fun w ↦ ?_, heq⟩
    · obtain ⟨S₁, hS₁, hc₁, hu⟩ := hleft_all u
      exact ⟨S₁, ⟨hS₁, by omega⟩, hu⟩
    · obtain ⟨S₂, hS₂, hc₂, hw⟩ := hright_all w
      exact ⟨S₂, ⟨hS₂, by omega⟩, hw⟩
  · rcases x with u | w
    · obtain ⟨S₁, hS₁, hu⟩ := hG u
      refine ⟨S₁.map ⟨Sum.inl, Sum.inl_injective⟩, ⟨?_, ?_⟩, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
      · rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
        exact hS₁.isIndepSet ha hb (Sum.inl_injective.ne_iff.mp hne) (join_adj_inl.mp hadj)
      · rw [Finset.card_map, hS₁.card_eq, heq, max_self]
    · obtain ⟨S₂, hS₂, hw⟩ := hH w
      refine ⟨S₂.map ⟨Sum.inr, Sum.inr_injective⟩, ⟨?_, ?_⟩, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
      · rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
        exact hS₂.isIndepSet ha hb (Sum.inr_injective.ne_iff.mp hne) (join_adj_inr.mp hadj)
      · rw [Finset.card_map, hS₂.card_eq, heq, max_self]

end SumAndJoin

/-! ### 3. Module Heredity and Gallai Modular-Quotient Characterization -/

section ModularDecomposition

variable {I V : Type*}

private lemma isIndepSet_swap_module [DecidableEq V] {G : _root_.SimpleGraph V} {M : Set V}
    (hM : G.IsModule M) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hSM : ((S : Set V) ∩ M).Nonempty) {J : Finset ↥M}
    (hJ : (G.induce M).IsIndepSet (J : Set ↥M)) [DecidablePred (· ∈ M)] :
    G.IsIndepSet
      (((S.filter (· ∉ M) ∪ J.map (Function.Embedding.subtype (· ∈ M))) : Finset V) : Set V) := by
  obtain ⟨u₀, hu₀S, hu₀M⟩ := hSM
  rw [Finset.coe_union, Finset.coe_filter, Finset.coe_map]
  have hcross : ∀ x ∈ S, x ∉ M → ∀ y ∈ M, ¬ G.Adj x y := fun x hxS hxM y hyM hadj ↦
    hS hxS hu₀S (fun h ↦ hxM (h ▸ hu₀M)) ((hM.adj_iff hxM hyM hu₀M).mp hadj)
  rintro a (⟨haS, haM⟩ | ⟨a', haJ, rfl⟩) b (⟨hbS, hbM⟩ | ⟨b', hbJ, rfl⟩) hab hadj
  · exact hS haS hbS hab hadj
  · exact hcross a haS haM b'.1 b'.2 hadj
  · exact hcross b hbS hbM a'.1 a'.2 hadj.symm
  · exact hJ haJ hbJ (Subtype.coe_ne_coe.mp hab) hadj

/-- **Module heredity of 1-extendability**: if `G` is finite and 1-extendable and `M : Set V` is a
module of `G`, then the induced subgraph `G.induce M` is 1-extendable. -/
theorem isOneExtendable_induce_of_isModule [Finite V] {G : _root_.SimpleGraph V}
    (hG : IsOneExtendable G) {M : Set V} (hM : G.IsModule M) :
    IsOneExtendable (G.induce M) := by
  classical
  intro v
  obtain ⟨S, hS, hvS⟩ := hG v.1
  let I_M : Finset ↥M := S.subtype (· ∈ M)
  have hvI : v ∈ I_M := Finset.mem_subtype.mpr hvS
  have hIM_ind : (G.induce M).IsIndepSet (I_M : Set ↥M) := fun a ha b hb hab hadj ↦
    hS.isIndepSet (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
      (Subtype.coe_ne_coe.mpr hab) hadj
  refine ⟨I_M, ⟨hIM_ind, fun J hJ ↦ ?_⟩, hvI⟩
  by_contra! hgt
  let S_out := S.filter (· ∉ M)
  let J' := J.map (Function.Embedding.subtype (· ∈ M))
  have hdisj : Disjoint S_out J' := Finset.disjoint_left.mpr fun x hx hJ' ↦ by
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hJ'
    exact (Finset.mem_filter.mp hx).2 u.2
  have hSind := isIndepSet_swap_module hM hS.isIndepSet ⟨v.1, hvS, v.2⟩ hJ
  have hle := hS.maximum (S_out ∪ J') hSind
  have hScard : S.card = S_out.card + I_M.card := by
    have hd_split : Disjoint S_out (S.filter (· ∈ M)) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
    have hu_split : S_out ∪ S.filter (· ∈ M) = S := by
      ext x
      simp only [S_out, Finset.mem_union, Finset.mem_filter]
      by_cases hxM : x ∈ M <;> simp [hxM]
    have h1 : S.card = S_out.card + (S.filter (· ∈ M)).card := by
      conv_lhs => rw [← hu_split, Finset.card_union_of_disjoint hd_split]
    have h2 : (S.filter (· ∈ M)).card = I_M.card := by
      simp [I_M, Finset.card_subtype]
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hScard] at hle
  omega

/-- For any modular partition `P : I → Set V` of a finite graph `G`, the maximum independent weight
of `G.modularQuotient P` with respect to `t ↦ (G.induce (P t)).indepNum` equals `G.indepNum`. -/
theorem maxIndepWeight_modularQuotient_eq_indepNum [Finite V] [Finite I]
    {G : _root_.SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P) :
    maxIndepWeight (G.modularQuotient P) (fun t ↦ (G.induce (P t)).indepNum) = G.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype I := Fintype.ofFinite I
  let ω : I → ℕ := fun t ↦ (G.induce (P t)).indepNum
  apply le_antisymm
  · obtain ⟨T, hT, hmax⟩ := exists_isMaxWeightIndepSet (G.modularQuotient P) ω
    have hchoice : ∀ t : I, ∃ J : Finset ↥(P t), (G.induce (P t)).IsNIndepSet (ω t) J :=
      fun t ↦ (G.induce (P t)).exists_isNIndepSet_indepNum
    choose J hJ using hchoice
    let F : I → Finset V := fun t ↦ (J t).map (Function.Embedding.subtype (· ∈ P t))
    have hdisj : (T : Set I).PairwiseDisjoint F := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun x hxi hxj ↦ by
        obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hxi
        obtain ⟨v, -, hveq⟩ := Finset.mem_map.mp hxj
        have hvu : v.1 = u.1 := hveq
        exact Set.disjoint_left.mp (hP.disjoint hij) u.2 (hvu ▸ v.2)
    let S : Finset V := T.biUnion F
    have hSind : G.IsIndepSet (S : Set V) := by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx hy
      obtain ⟨i, hiT, hxi⟩ := hx
      obtain ⟨j, hjT, hyj⟩ := hy
      obtain ⟨u, huJ, rfl⟩ := Finset.mem_map.mp hxi
      obtain ⟨v, hvJ, rfl⟩ := Finset.mem_map.mp hyj
      rcases eq_or_ne i j with rfl | hij
      · exact (hJ i).isIndepSet huJ hvJ (Subtype.coe_ne_coe.mp hxy) hadj
      · exact hT.isIndepSet hiT hjT hij ⟨hij, u.1, u.2, v.1, v.2, hadj⟩
    have hcard : S.card = vertexSetWeight ω T := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.card_map, (hJ t).card_eq]
    exact hmax ▸ hcard ▸ hSind.card_le_indepNum
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    let T : Finset I := Finset.univ.filter fun t ↦ ∃ u ∈ S, u ∈ P t
    have hTind : (G.modularQuotient P).IsIndepSet (T : Set I) := by
      intro i hi j hj hij hadj
      obtain ⟨-, u, huS, huP⟩ := Finset.mem_filter.mp hi
      obtain ⟨-, v, hvS, hvP⟩ := Finset.mem_filter.mp hj
      exact hS.isIndepSet huS hvS (hP.ne_of_mem_of_ne hij huP hvP)
        ((hP.modularQuotient_adj_iff_forall hij).mp hadj u huP v hvP)
    have hScard_le : S.card ≤ vertexSetWeight ω T := by
      have hpart : S.card = ∑ t ∈ T, (S.subtype (· ∈ P t)).card := by
        have hd : (T : Set I).PairwiseDisjoint (fun t ↦ S.filter (· ∈ P t)) := fun i _ j _ hij ↦
          Finset.disjoint_left.mpr fun x hxi hxj ↦
            Set.disjoint_left.mp (hP.disjoint hij)
              (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
        have hunion : T.biUnion (fun t ↦ S.filter (· ∈ P t)) = S := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_univ, true_and]
          refine ⟨fun ⟨_, _, hxS, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
          obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ x)
          exact ⟨t, ⟨x, hxS, hxt⟩, hxS, hxt⟩
        conv_lhs => rw [← hunion, Finset.card_biUnion hd]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [Finset.card_subtype]
      rw [hpart]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hind_t :
          (G.induce (P t)).IsIndepSet ((S.subtype (· ∈ P t) : Finset ↥(P t)) : Set ↥(P t)) :=
        fun a ha b hb hab hadj ↦ hS.isIndepSet (Finset.mem_subtype.mp ha)
          (Finset.mem_subtype.mp hb) (Subtype.coe_ne_coe.mpr hab) hadj
      exact hind_t.card_le_indepNum
    exact hS.card_eq ▸ hScard_le.trans (vertexSetWeight_le_maxIndepWeight hTind)

/-- If a finite graph `G` is 1-extendable and `P : I → Set V` is a modular partition of `G`, then
the modular quotient `G.modularQuotient P` is weight-1-extendable under
`t ↦ (G.induce (P t)).indepNum`. -/
theorem isWeightOneExtendable_modularQuotient_of_isOneExtendable [Finite V] [Finite I]
    {G : _root_.SimpleGraph V} (hG : IsOneExtendable G) {P : I → Set V}
    (hP : G.IsModularPartition P) :
    IsWeightOneExtendable (G.modularQuotient P) (fun t ↦ (G.induce (P t)).indepNum) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype I := Fintype.ofFinite I
  let ω : I → ℕ := fun t ↦ (G.induce (P t)).indepNum
  rw [isWeightOneExtendable_iff_maxIndepWeight]
  intro t₀
  obtain ⟨v₀, hv₀⟩ := hP.nonempty t₀
  obtain ⟨S, hS, hv₀S⟩ := (isOneExtendable_iff_forall_exists_isNIndepSet.mp hG) v₀
  let T : Finset I := Finset.univ.filter fun t ↦ ∃ u ∈ S, u ∈ P t
  have ht₀T : t₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀, hv₀S, hv₀⟩
  have hTind : (G.modularQuotient P).IsIndepSet (T : Set I) := by
    intro i hi j hj hij hadj
    obtain ⟨-, u, huS, huP⟩ := Finset.mem_filter.mp hi
    obtain ⟨-, v, hvS, hvP⟩ := Finset.mem_filter.mp hj
    exact hS.isIndepSet huS hvS (hP.ne_of_mem_of_ne hij huP hvP)
      ((hP.modularQuotient_adj_iff_forall hij).mp hadj u huP v hvP)
  have hScard_le : S.card ≤ vertexSetWeight ω T := by
    have hd : (T : Set I).PairwiseDisjoint (fun t ↦ S.filter (· ∈ P t)) := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun x hxi hxj ↦
        Set.disjoint_left.mp (hP.disjoint hij)
          (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
    have hunion : T.biUnion (fun t ↦ S.filter (· ∈ P t)) = S := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, _, hxS, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
      obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ x)
      exact ⟨t, ⟨x, hxS, hxt⟩, hxS, hxt⟩
    have hpart : S.card = ∑ t ∈ T, (S.subtype (· ∈ P t)).card := by
      conv_lhs => rw [← hunion, Finset.card_biUnion hd]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [Finset.card_subtype]
    rw [hpart]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hind_t :
        (G.induce (P t)).IsIndepSet ((S.subtype (· ∈ P t) : Finset ↥(P t)) : Set ↥(P t)) :=
      fun a ha b hb hab hadj ↦ hS.isIndepSet (Finset.mem_subtype.mp ha)
        (Finset.mem_subtype.mp hb) (Subtype.coe_ne_coe.mpr hab) hadj
    exact hind_t.card_le_indepNum
  have hwt_eq : vertexSetWeight ω T = maxIndepWeight (G.modularQuotient P) ω := by
    apply le_antisymm (vertexSetWeight_le_maxIndepWeight hTind)
    rw [maxIndepWeight_modularQuotient_eq_indepNum hP, ← hS.card_eq]
    exact hScard_le
  exact ⟨T, hTind, hwt_eq, ht₀T⟩

/-- **Gallai modular-quotient characterization of 1-extendability**: for any modular partition
`P : I → Set V` of a finite graph `G`, `G` is 1-extendable if and only if every module subgraph
`G.induce (P t)` is 1-extendable and `G.modularQuotient P` is weight-1-extendable under
`t ↦ (G.induce (P t)).indepNum`. -/
theorem isOneExtendable_iff_isModularPartition [Finite V] [Finite I]
    {G : _root_.SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P) :
    IsOneExtendable G ↔
      (∀ t : I, IsOneExtendable (G.induce (P t))) ∧
        IsWeightOneExtendable (G.modularQuotient P) (fun t ↦ (G.induce (P t)).indepNum) := by
  refine ⟨fun hG ↦ ⟨fun t ↦ isOneExtendable_induce_of_isModule hG (hP.isModule t),
    isWeightOneExtendable_modularQuotient_of_isOneExtendable hG hP⟩, fun ⟨hmods, hquot⟩ ↦ ?_⟩
  classical
  let ω : I → ℕ := fun t ↦ (G.induce (P t)).indepNum
  rw [isOneExtendable_iff_forall_exists_isNIndepSet]
  intro v
  obtain ⟨t₀, hvt₀, -⟩ := hP.exists_unique_mem v
  obtain ⟨T, hTind, hTwt, ht₀T⟩ := (isWeightOneExtendable_iff_maxIndepWeight.mp hquot) t₀
  obtain ⟨I₀, hI₀, hvI₀⟩ :=
    (isOneExtendable_iff_forall_exists_isNIndepSet.mp (hmods t₀)) ⟨v, hvt₀⟩
  have hchoice : ∀ t : I, ∃ J : Finset ↥(P t), (G.induce (P t)).IsNIndepSet (ω t) J :=
    fun t ↦ (G.induce (P t)).exists_isNIndepSet_indepNum
  choose J hJ using hchoice
  let K : ∀ t : I, Finset ↥(P t) := fun t ↦ if h : t = t₀ then h ▸ I₀ else J t
  have hK : ∀ t : I, (G.induce (P t)).IsNIndepSet (ω t) (K t) := fun t ↦ by
    dsimp [K]
    split_ifs with h
    · subst h; exact hI₀
    · exact hJ t
  let F : I → Finset V := fun t ↦ (K t).map (Function.Embedding.subtype (· ∈ P t))
  have hdisj : (T : Set I).PairwiseDisjoint F := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hxi
      obtain ⟨w, -, hweq⟩ := Finset.mem_map.mp hxj
      have hwu : w.1 = u.1 := hweq
      exact Set.disjoint_left.mp (hP.disjoint hij) u.2 (hwu ▸ w.2)
  let S : Finset V := T.biUnion F
  have hvS : v ∈ S := by
    refine Finset.mem_biUnion.mpr ⟨t₀, ht₀T, Finset.mem_map.mpr ⟨⟨v, hvt₀⟩, ?_, rfl⟩⟩
    simpa [K] using hvI₀
  have hSind : G.IsIndepSet (S : Set V) := by
    intro x hx y hy hxy hadj
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx hy
    obtain ⟨i, hiT, hxi⟩ := hx
    obtain ⟨j, hjT, hyj⟩ := hy
    obtain ⟨u, huK, rfl⟩ := Finset.mem_map.mp hxi
    obtain ⟨w, hwK, rfl⟩ := Finset.mem_map.mp hyj
    rcases eq_or_ne i j with rfl | hij
    · exact (hK i).isIndepSet huK hwK (Subtype.coe_ne_coe.mp hxy) hadj
    · exact hTind hiT hjT hij ⟨hij, u.1, u.2, w.1, w.2, hadj⟩
  have hScard : S.card = G.indepNum := by
    rw [Finset.card_biUnion hdisj, ← maxIndepWeight_modularQuotient_eq_indepNum hP, ← hTwt]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.card_map, (hK t).card_eq]
  exact ⟨S, ⟨hSind, hScard⟩, hvS⟩

end ModularDecomposition

/-! ### 4. Complete Multipartite Graphs -/

section CompleteMultipartite

variable {ι : Type*} {W : ι → Type*}

/-- Independence number of a finite complete multipartite graph: maximum part cardinality
`Finset.univ.sup (fun i ↦ Nat.card (W i))`. -/
theorem indepNum_completeMultipartiteGraph [Fintype ι] [∀ i, Finite (W i)] :
    (completeMultipartiteGraph W).indepNum = Finset.univ.sup (fun i : ι ↦ Nat.card (W i)) := by
  classical
  let _ : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (completeMultipartiteGraph W).exists_isNIndepSet_indepNum
    by_cases hne : S.Nonempty
    · obtain ⟨⟨i₀, u₀⟩, hu₀⟩ := hne
      have hsame : ∀ x ∈ S, x.1 = i₀ := fun x hx ↦ by
        by_contra hne_i
        exact hS.isIndepSet hx hu₀ (fun h ↦ hne_i (congrArg Sigma.fst h)) hne_i
      let f : ↥S → W i₀ := fun x ↦ hsame x.1 x.2 ▸ x.1.2
      have hfinj : Function.Injective f := by
        rintro ⟨⟨i₁, w₁⟩, h₁⟩ ⟨⟨i₂, w₂⟩, h₂⟩ heq
        have hi₁ : i₁ = i₀ := hsame _ h₁
        have hi₂ : i₂ = i₀ := hsame _ h₂
        subst hi₁ hi₂
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))
      have hle : S.card ≤ Nat.card (W i₀) := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        exact Fintype.card_le_of_injective f hfinj
      exact hS.card_eq ▸ hle.trans
        (Finset.le_sup (f := fun i : ι ↦ Nat.card (W i)) (Finset.mem_univ i₀))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : (completeMultipartiteGraph W).indepNum = 0 := by
        rw [← hS.card_eq, hne, Finset.card_empty]
      rw [h0]
      exact Nat.zero_le _
  · refine Finset.sup_le fun i _ ↦ ?_
    let S : Finset (Σ j : ι, W j) :=
      Finset.univ.map ⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    have hSind : (completeMultipartiteGraph W).IsIndepSet (S : Set (Σ j : ι, W j)) := by
      rw [Finset.coe_map]
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ _ hadj
      exact hadj rfl
    have hcard : S.card = Nat.card (W i) := by
      rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]
    exact hcard ▸ hSind.card_le_indepNum

/-- A finite complete multipartite graph `completeMultipartiteGraph W` with nonempty parts is
1-extendable if and only if it is balanced (`∀ i j, Nat.card (W i) = Nat.card (W j)`). -/
theorem isOneExtendable_completeMultipartiteGraph_iff [Finite ι] [∀ i, Finite (W i)]
    [∀ i, Nonempty (W i)] :
    IsOneExtendable (completeMultipartiteGraph W) ↔ ∀ i j : ι, Nat.card (W i) = Nat.card (W j) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  rw [isOneExtendable_iff_forall_exists_isNIndepSet, indepNum_completeMultipartiteGraph]
  refine ⟨fun h i j ↦ ?_, fun hbal ⟨i, u⟩ ↦ ?_⟩
  · have heq_sup : ∀ k : ι, Nat.card (W k) = Finset.univ.sup (fun m : ι ↦ Nat.card (W m)) := by
      intro k
      obtain ⟨w₀⟩ := ‹∀ m, Nonempty (W m)› k
      obtain ⟨S, hS, hmem⟩ := h ⟨k, w₀⟩
      have hsame : ∀ x ∈ S, x.1 = k := fun x hx ↦ by
        by_contra hne_i
        exact hS.isIndepSet hx hmem (fun heq ↦ hne_i (congrArg Sigma.fst heq)) hne_i
      let f : ↥S → W k := fun x ↦ hsame x.1 x.2 ▸ x.1.2
      have hfinj : Function.Injective f := by
        rintro ⟨⟨i₁, w₁⟩, h₁⟩ ⟨⟨i₂, w₂⟩, h₂⟩ heq
        have hi₁ : i₁ = k := hsame _ h₁
        have hi₂ : i₂ = k := hsame _ h₂
        subst hi₁ hi₂
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))
      have hle : S.card ≤ Nat.card (W k) := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        exact Fintype.card_le_of_injective f hfinj
      exact le_antisymm
        (Finset.le_sup (f := fun m : ι ↦ Nat.card (W m)) (Finset.mem_univ k))
        (hS.card_eq ▸ hle)
    exact (heq_sup i).trans (heq_sup j).symm
  · let S : Finset (Σ j : ι, W j) :=
      Finset.univ.map ⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    refine ⟨S, ⟨?_, ?_⟩, Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
    · rw [Finset.coe_map]
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ _ hadj
      exact hadj rfl
    · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact le_antisymm
        (Finset.le_sup (f := fun m : ι ↦ Nat.card (W m)) (Finset.mem_univ i))
        (Finset.sup_le fun j _ ↦ (hbal j i).le)

/-- Intrinsic form: a finite complete multipartite graph `G` (`G.IsCompleteMultipartite`) is
1-extendable if and only if all non-adjacency equivalence classes have equal cardinality. -/
theorem isOneExtendable_iff_of_isCompleteMultipartite {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    IsOneExtendable G ↔
      ∀ u v : V, Nat.card {x : V // ¬ G.Adj u x} = Nat.card {x : V // ¬ G.Adj v x} := by
  have _ : ∀ c : Quotient hG.setoid, Nonempty {x : V // hG.setoid.r c.out x} :=
    fun c ↦ ⟨⟨c.out, hG.setoid.refl c.out⟩⟩
  rw [isOneExtendable_iff_of_iso hG.iso, isOneExtendable_completeMultipartiteGraph_iff]
  refine ⟨fun h u v ↦ ?_, fun h c₁ c₂ ↦ ?_⟩
  · have hcu : {x : V // ¬ G.Adj u x} ≃ {x : V // hG.setoid.r (Quotient.mk hG.setoid u).out x} :=
      Equiv.subtypeEquivRight fun x ↦
        ⟨fun hux ↦ hG.setoid.trans (Quotient.mk_out u) hux,
         fun hout ↦ hG.setoid.trans (hG.setoid.symm (Quotient.mk_out u)) hout⟩
    have hcv : {x : V // ¬ G.Adj v x} ≃ {x : V // hG.setoid.r (Quotient.mk hG.setoid v).out x} :=
      Equiv.subtypeEquivRight fun x ↦
        ⟨fun hvx ↦ hG.setoid.trans (Quotient.mk_out v) hvx,
         fun hout ↦ hG.setoid.trans (hG.setoid.symm (Quotient.mk_out v)) hout⟩
    rw [Nat.card_congr hcu, Nat.card_congr hcv]
    exact h (Quotient.mk hG.setoid u) (Quotient.mk hG.setoid v)
  · exact h c₁.out c₂.out

end CompleteMultipartite

/-! ### 5. Separation Witnesses -/

section Witnesses

-- Non-vacuity and separation: `pathGraph 6` is 1-extendable (`α = 3`, covered by `{0, 2, 4}` and
-- `{1, 3, 5}`, while `{1, 4}` is inclusion-maximal independent of smaller size `2`), whereas
-- `pathGraph 3` is not 1-extendable (`1` lies in no independent set of size `2`).
example : IsOneExtendable (pathGraph 6) := by
  have hind_le : ∀ T : Finset (Fin 6), (pathGraph 6).IsIndepSet (T : Set (Fin 6)) → T.card ≤ 3 := by
    intro T hT
    let f : ↥T → Fin 3 := fun x ↦ ⟨x.1.1 / 2, by omega⟩
    have hinj : Function.Injective f := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val heq
      by_contra hab
      have hne : a ≠ b := Subtype.coe_ne_coe.mpr hab
      have hadj : (pathGraph 6).Adj a b := by
        rw [pathGraph_adj]
        omega
      exact hT ha hb hne hadj
    simpa using Fintype.card_le_of_injective f hinj
  have h024 : (pathGraph 6).IsIndepSet (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
    intro a ha b hb hab hadj
    fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
  have h135 : (pathGraph 6).IsIndepSet (({1, 3, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
    intro a ha b hb hab hadj
    fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
  intro v
  fin_cases v
  · exact ⟨{0, 2, 4}, ⟨h024, fun T hT ↦ (hind_le T hT).trans (by decide)⟩, by decide⟩
  · exact ⟨{1, 3, 5}, ⟨h135, fun T hT ↦ (hind_le T hT).trans (by decide)⟩, by decide⟩
  · exact ⟨{0, 2, 4}, ⟨h024, fun T hT ↦ (hind_le T hT).trans (by decide)⟩, by decide⟩
  · exact ⟨{1, 3, 5}, ⟨h135, fun T hT ↦ (hind_le T hT).trans (by decide)⟩, by decide⟩
  · exact ⟨{0, 2, 4}, ⟨h024, fun T hT ↦ (hind_le T hT).trans (by decide)⟩, by decide⟩
  · exact ⟨{1, 3, 5}, ⟨h135, fun T hT ↦ (hind_le T hT).trans (by decide)⟩, by decide⟩

example : ¬ IsOneExtendable (pathGraph 3) := by
  intro h
  obtain ⟨S, hS, h1S⟩ := h 1
  have hsub : S ⊆ {1} := fun x hx ↦ by
    fin_cases x
    · exact (hS.isIndepSet hx h1S (by decide) (by decide)).elim
    · simp
    · exact (hS.isIndepSet h1S hx (by decide) (by decide)).elim
  have h02 : (pathGraph 3).IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro a ha b hb hab hadj
    fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
  have hle := (hS.maximum {0, 2} h02).trans (Finset.card_le_card hsub)
  revert hle; decide

end Witnesses

end PaperLib.SimpleGraph
