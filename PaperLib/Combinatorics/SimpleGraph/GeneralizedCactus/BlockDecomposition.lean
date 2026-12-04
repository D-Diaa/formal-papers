/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedCactus.Coalescence
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic

import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Block Decomposition, Cut-Vertex Splitting, and Iterated Coalescence

Develops the edge-block partition of a finite simple graph, the single-block and cut-vertex
characterizations, cut-vertex splitting via pointed coalescence, leaf-block peeling via the
block--cut tree, and iterated block-coalescence decomposition with vertex- and edge-count
identities on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main definitions

- `PaperLib.SimpleGraph.blockEdges`: set of edges of a simple graph having both endpoints in a
  given vertex set.
- `PaperLib.SimpleGraph.cutSplitSet`: vertex set corresponding to a connected component of
  `G - v`.
- `PaperLib.SimpleGraph.cutSplitCoalesceIso`: canonical graph isomorphism identifying `G` with the
  pointed coalescence of `G[insert v (cutSplitSet G v C)]` and `G[(cutSplitSet G v C)ᶜ]`.

## Main results

- `PaperLib.SimpleGraph.Iso.blockEdges_image`,
  `PaperLib.SimpleGraph.existsUnique_isBlock_mem_edge`,
  `PaperLib.SimpleGraph.pairwiseDisjoint_blockEdges`,
  `PaperLib.SimpleGraph.biUnion_blockEdges_eq_edgeSet`,
  `PaperLib.SimpleGraph.edgeSet_ncard_eq_sum_blockList`,
  `PaperLib.SimpleGraph.edgeSet_ncard_eq_sum_blocks`,
  `PaperLib.SimpleGraph.IsBlock.isVertexConnected_two_or_isEdgeBlock`: edge-block partition and
  block trichotomy.
- `PaperLib.SimpleGraph.one_le_blockCount_of_connected`,
  `PaperLib.SimpleGraph.blockCount_eq_one_iff_forall_not_isCutVertex`,
  `PaperLib.SimpleGraph.blockCount_eq_one_iff_isVertexConnected_two`,
  `PaperLib.SimpleGraph.two_le_blockCount_iff_exists_isCutVertex`: single-block and cut-vertex
  characterizations.
- `PaperLib.SimpleGraph.notMem_cutSplitSet_self`, `PaperLib.SimpleGraph.cutSplitSet_nonempty`,
  `PaperLib.SimpleGraph.connected_induce_insert_cutSplitSet`,
  `PaperLib.SimpleGraph.nontrivial_insert_cutSplitSet`,
  `PaperLib.SimpleGraph.connected_induce_compl_cutSplitSet`,
  `PaperLib.SimpleGraph.nontrivial_compl_cutSplitSet`,
  `PaperLib.SimpleGraph.blockCount_cutVertexSplit`: cut-vertex splitting and block-count
  additivity.
- `PaperLib.SimpleGraph.exists_leaf_isBlock_unique_isCutVertex`,
  `PaperLib.SimpleGraph.leafBlockPeel_decomp`: leaf-block peeling via the block--cut tree.
- `PaperLib.SimpleGraph.exists_blockList_isCoalescence`,
  `PaperLib.SimpleGraph.card_verts_sub_one_eq_sum_blockList`,
  `PaperLib.SimpleGraph.card_verts_sub_one_eq_sum_blocks`: iterated block-coalescence
  decomposition and vertex-count identities.

## References

- H. Whitney, *Non-separable and planar graphs*, Trans. Amer. Math. Soc. **34** (1932), 339–362,
  `doi:10.1090/s0002-9947-1932-1501641-2`.
- F. Harary and G. E. Uhlenbeck, *On the number of Husimi trees*, Proc. Natl. Acad. Sci. U.S.A.
  **39** (1953), 315–322, `doi:10.1073/pnas.39.4.315`.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.

## Tags

simple graph, block decomposition, cut-vertex, coalescence, block-cut tree
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

section EdgeBlockPartition

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {B : Set V}

/-- The set of edges of `G` having both endpoints in `B`. -/
@[expose]
def blockEdges (G : SimpleGraph V) (B : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ B}

/-- Definitional characterization of `PaperLib.SimpleGraph.blockEdges`. -/
theorem blockEdges_def (G : SimpleGraph V) (B : Set V) :
    blockEdges G B = {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ B} :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.blockEdges`. -/
@[grind =]
theorem mem_blockEdges_iff {e : Sym2 V} :
    e ∈ blockEdges G B ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ B :=
  Iff.rfl

/-- Graph isomorphisms push `blockEdges` forward via `Sym2.map`. -/
theorem Iso.blockEdges_image (e : G ≃g H) (B : Set V) :
    blockEdges H (e '' B) = Sym2.map e '' blockEdges G B := by
  ext s
  induction s using Sym2.ind with | _ a b =>
  simp only [mem_blockEdges_iff, mem_edgeSet, Set.mem_image]
  constructor
  · rintro ⟨hab, hmem⟩
    obtain ⟨x, hxB, hxe⟩ := hmem a (Sym2.mem_mk_left a b)
    obtain ⟨y, hyB, hye⟩ := hmem b (Sym2.mem_mk_right a b)
    subst hxe hye
    refine ⟨s(x, y), ⟨e.map_adj_iff.mp hab, fun v hv ↦ ?_⟩, rfl⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  · rintro ⟨t, ⟨ht, hB⟩, hteq⟩
    induction t using Sym2.ind with | _ x y =>
    simp only [Sym2.map_mk] at hteq
    rcases Sym2.eq_iff.mp hteq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨e.map_adj_iff.mpr ht, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨x, hB x (Sym2.mem_mk_left x y), rfl⟩
      · exact ⟨y, hB y (Sym2.mem_mk_right x y), rfl⟩
    · refine ⟨(e.map_adj_iff.mpr ht).symm, fun v hv ↦ ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨y, hB y (Sym2.mem_mk_right x y), rfl⟩
      · exact ⟨x, hB x (Sym2.mem_mk_left x y), rfl⟩

private lemma image_induce_edgeSet_eq_blockEdges (G : SimpleGraph V) (B : Set V) :
    Sym2.map (Subtype.val : B → V) '' (G.induce B).edgeSet = blockEdges G B := by
  ext s
  induction s using Sym2.ind with | _ u v =>
  simp only [Set.mem_image, mem_blockEdges_iff, mem_edgeSet]
  constructor
  · rintro ⟨t, ht, hteq⟩
    induction t using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at hteq
    rcases Sym2.eq_iff.mp hteq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨induce_adj.mp ht, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact a.2; exact b.2]
    · refine ⟨(induce_adj.mp ht).symm, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact b.2; exact a.2]
  · rintro ⟨huv, hmem⟩
    exact ⟨s(⟨u, hmem u (Sym2.mem_mk_left u v)⟩, ⟨v, hmem v (Sym2.mem_mk_right u v)⟩),
      induce_adj.mpr huv, rfl⟩

private lemma ncard_blockEdges_eq_induce (G : SimpleGraph V) (B : Set V) :
    (blockEdges G B).ncard = (G.induce B).edgeSet.ncard := by
  rw [← image_induce_edgeSet_eq_blockEdges G B,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Every edge lies in a unique block. -/
theorem existsUnique_isBlock_mem_edge {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! B : Set V, G.IsBlock B ∧ ∀ v ∈ e, v ∈ B := by
  revert he
  induction e using Sym2.ind with | _ u v =>
  intro he
  have huv : G.Adj u v := he
  obtain ⟨B, ⟨hB, huvB⟩, huniq⟩ := huv.existsUnique_isBlock_superset_pair
  refine ⟨B, ⟨hB, fun w hw ↦ huvB ?_⟩, fun C ⟨hC, hCw⟩ ↦ huniq C ⟨hC, ?_⟩⟩
  · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hCw w (Sym2.mem_mk_left w v)
    · exact Set.mem_singleton_iff.mp hw ▸ hCw v (Sym2.mem_mk_right u v)

/-- Distinct blocks of a simple graph have disjoint `blockEdges`. -/
theorem pairwiseDisjoint_blockEdges (G : SimpleGraph V) :
    Set.PairwiseDisjoint {B : Set V | G.IsBlock B} (blockEdges G) := by
  intro B hB C hC hBC
  rw [Function.onFun, Set.disjoint_left]
  intro e heB heC
  revert heB heC
  induction e using Sym2.ind with | _ u v =>
  intro heB heC
  have hadj : G.Adj u v := heB.1
  exact hBC (hB.eq_of_adj_mem hC hadj (heB.2 u (Sym2.mem_mk_left u v))
    (heB.2 v (Sym2.mem_mk_right u v)) (heC.2 u (Sym2.mem_mk_left u v))
    (heC.2 v (Sym2.mem_mk_right u v)))

/-- In any simple graph, the blocks partition the edge set:
`⋃ B ∈ {B | G.IsBlock B}, blockEdges G B = G.edgeSet`. -/
theorem biUnion_blockEdges_eq_edgeSet (G : SimpleGraph V) :
    ⋃ B ∈ {B : Set V | G.IsBlock B}, blockEdges G B = G.edgeSet := by
  ext e
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_blockEdges_iff]
  constructor
  · rintro ⟨_, _, he, _⟩
    exact he
  · intro he
    obtain ⟨B, ⟨hB, hvB⟩, -⟩ := existsUnique_isBlock_mem_edge he
    exact ⟨B, hB, he, hvB⟩

private lemma ncard_biUnion_blockEdges_list [Finite V] (G : SimpleGraph V) :
    ∀ {bs : List G.BlockVertex}, bs.Nodup →
      (⋃ B ∈ bs, blockEdges G B.1).ncard =
        (bs.map fun B ↦ (G.induce B.1).edgeSet.ncard).sum
  | [], _ => by simp
  | B :: l, hnodup => by
      rw [List.nodup_cons] at hnodup
      have hU : (⋃ C ∈ B :: l, blockEdges G C.1) =
          blockEdges G B.1 ∪ ⋃ C ∈ l, blockEdges G C.1 := by
        ext e
        simp
      have hdisj : Disjoint (blockEdges G B.1) (⋃ C ∈ l, blockEdges G C.1) := by
        rw [Set.disjoint_iUnion_right]
        intro C
        rw [Set.disjoint_iUnion_right]
        intro hC
        have hne : B.1 ≠ C.1 := fun h ↦ hnodup.1 (Subtype.ext h.symm ▸ hC)
        exact pairwiseDisjoint_blockEdges G B.2 C.2 hne
      rw [hU, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        ncard_blockEdges_eq_induce, ncard_biUnion_blockEdges_list G hnodup.2,
        List.map_cons, List.sum_cons]

/-- In a finite simple graph, the edge count equals the sum of edge counts over any duplicate-free
list containing all blocks. -/
theorem edgeSet_ncard_eq_sum_blockList [Finite V] {bs : List G.BlockVertex}
    (hnodup : bs.Nodup) (hmem : ∀ B : G.BlockVertex, B ∈ bs) :
    G.edgeSet.ncard = (bs.map fun B ↦ (G.induce B.1).edgeSet.ncard).sum := by
  have hU : (⋃ B ∈ bs, blockEdges G B.1) = G.edgeSet := by
    rw [← biUnion_blockEdges_eq_edgeSet G]
    ext e
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨B, _, he⟩
      exact ⟨B.1, B.2, he⟩
    · rintro ⟨B, hB, he⟩
      exact ⟨⟨B, hB⟩, hmem ⟨B, hB⟩, he⟩
  rw [← hU, ncard_biUnion_blockEdges_list G hnodup]

/-- In a finite simple graph, the edge count equals the sum of edge counts over all blocks. -/
theorem edgeSet_ncard_eq_sum_blocks [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard = ∑ᶠ B : G.BlockVertex, (G.induce B.1).edgeSet.ncard := by
  let _ : Fintype G.BlockVertex := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_map_toList (Finset.univ : Finset G.BlockVertex)]
  exact edgeSet_ncard_eq_sum_blockList Finset.univ.nodup_toList
    (fun B ↦ Finset.mem_toList.mpr (Finset.mem_univ B))

/-- In a nontrivial connected graph, every block induces a `2`-vertex-connected subgraph or is an
edge block (`K_2`). -/
theorem IsBlock.isVertexConnected_two_or_isEdgeBlock [Nontrivial V]
    (hB : G.IsBlock B) (hG : G.Connected) :
    (G.induce B).IsVertexConnected 2 ∨ G.IsEdgeBlock B := by
  by_cases h3 : 3 ≤ B.encard
  · exact Or.inl (hB.isVertexConnected_two h3)
  · refine Or.inr ⟨hB, ?_⟩
    have h1 : 1 < B.encard := Set.one_lt_encard_iff_nontrivial.mpr (hB.nontrivial_of_connected hG)
    have hlt : B.encard < 3 := lt_of_not_ge h3
    have h2 : B.encard = 2 := by
      have h2le : (2 : ℕ∞) ≤ B.encard := Order.add_one_le_of_lt h1
      have hle2 : B.encard ≤ 2 := Order.le_of_lt_add_one hlt
      exact le_antisymm hle2 h2le
    rw [Set.ncard_def, h2]
    rfl

end EdgeBlockPartition

section BlockCountCharacterization

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite connected simple graph has at least `1` block. -/
theorem one_le_blockCount_of_connected [Finite V] (hG : G.Connected) : 1 ≤ G.blockCount := by
  obtain ⟨v⟩ := hG.nonempty
  obtain ⟨B, hB, -⟩ := G.exists_isBlock_mem v
  rw [blockCount_def]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨B, hB⟩

/-- A finite connected simple graph has block count `1` iff it has no cut vertices. -/
theorem blockCount_eq_one_iff_forall_not_isCutVertex [Finite V] (hG : G.Connected) :
    G.blockCount = 1 ↔ ∀ v : V, ¬G.IsCutVertex v := by
  constructor
  · intro h1 v hv
    obtain ⟨B, C, hB, hC, hBC, -, -⟩ := hv.exists_isBlock_ne
    have hsub : ({B, C} : Set (Set V)) ⊆ {D : Set V | G.IsBlock D} := by
      intro D hD
      rcases Set.mem_insert_iff.mp hD with rfl | hD
      · exact hB
      · exact Set.mem_singleton_iff.mp hD ▸ hC
    have hle : ({B, C} : Set (Set V)).ncard ≤ G.blockCount := by
      rw [blockCount_def]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hBC, h1] at hle
    omega
  · exact blockCount_eq_one_of_forall_not_isCutVertex hG

/-- A finite connected simple graph on at least `3` vertices has block count `1` iff it is
`2`-vertex-connected. -/
theorem blockCount_eq_one_iff_isVertexConnected_two [Finite V] (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    G.blockCount = 1 ↔ G.IsVertexConnected 2 := by
  rw [blockCount_eq_one_iff_forall_not_isCutVertex hG, isVertexConnected_two_iff,
    ENat.card_eq_coe_natCard]
  exact ⟨fun hcut ↦ ⟨by exact_mod_cast hcard, hG, hcut⟩, fun ⟨_, _, hcut⟩ ↦ hcut⟩

/-- A finite connected simple graph has at least `2` blocks iff it has a cut vertex. -/
theorem two_le_blockCount_iff_exists_isCutVertex [Finite V] (hG : G.Connected) :
    2 ≤ G.blockCount ↔ ∃ v : V, G.IsCutVertex v := by
  have hpos := one_le_blockCount_of_connected hG
  have h1 := blockCount_eq_one_iff_forall_not_isCutVertex hG
  constructor
  · intro h2
    by_contra hnone
    push Not at hnone
    have : G.blockCount = 1 := h1.mpr hnone
    omega
  · rintro ⟨v, hv⟩
    by_contra hlt
    have heq1 : G.blockCount = 1 := by omega
    exact (h1.mp heq1 v) hv

end BlockCountCharacterization

section CutVertexSplit

variable {V : Type*}

/-- The vertex set in `V` corresponding to a connected component `C` of `G - v`. -/
@[expose]
def cutSplitSet (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) : Set V :=
  {x : V | ∃ hx : x ≠ v, (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩ = C}

/-- Definitional characterization of `PaperLib.SimpleGraph.cutSplitSet`. -/
theorem cutSplitSet_def (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    cutSplitSet G v C =
      {x : V | ∃ hx : x ≠ v, (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩ = C} :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.cutSplitSet`. -/
@[grind =]
theorem mem_cutSplitSet_iff {G : SimpleGraph V} {v x : V}
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent} :
    x ∈ cutSplitSet G v C ↔
      ∃ hx : x ≠ v, (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hx⟩ = C :=
  Iff.rfl

/-- A vertex `v` never belongs to any of its own cut-split sets `cutSplitSet G v C`. -/
theorem notMem_cutSplitSet_self (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    v ∉ cutSplitSet G v C := by
  rintro ⟨hv, _⟩
  exact hv rfl

/-- Every cut-split set `cutSplitSet G v C` is nonempty. -/
theorem cutSplitSet_nonempty (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    (cutSplitSet G v C).Nonempty := by
  obtain ⟨⟨x, hx⟩, hC⟩ := C.exists_rep
  exact ⟨x, hx, hC⟩

private lemma exists_adj_of_cutSplitSet {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    ∃ y ∈ cutSplitSet G v D, G.Adj y v := by
  obtain ⟨x, hx⟩ := cutSplitSet_nonempty G v D
  obtain ⟨p⟩ := hG.preconnected x v
  obtain ⟨d, -, hfst, hsnd⟩ :=
    p.exists_boundary_dart (cutSplitSet G v D) hx (notMem_cutSplitSet_self G v D)
  have hdsnd : d.snd = v := by
    by_contra hne
    apply hsnd
    refine ⟨hne, ?_⟩
    obtain ⟨hfstne, hmk⟩ := hfst
    have hadj : (G.induce ({v}ᶜ : Set V)).Adj ⟨d.fst, hfstne⟩ ⟨d.snd, hne⟩ :=
      induce_adj.mpr d.adj
    exact (ConnectedComponent.sound hadj.reachable).symm.trans hmk
  exact ⟨d.fst, hfst, hdsnd ▸ d.adj⟩

private lemma reachable_induce_of_cutSplitSet {G : SimpleGraph V} (hG : G.Connected) {v : V}
    (D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) {T : Set V}
    (hDT : cutSplitSet G v D ⊆ T) (hvT : v ∈ T) {x : V} (hxD : x ∈ cutSplitSet G v D) :
    (G.induce T).Reachable ⟨x, hDT hxD⟩ ⟨v, hvT⟩ := by
  classical
  obtain ⟨y, hyD, hyadj⟩ := exists_adj_of_cutSplitSet hG v D
  obtain ⟨hxne, hmkx⟩ := hxD
  obtain ⟨hyne, hmky⟩ := hyD
  obtain ⟨q⟩ := ConnectedComponent.exact (hmkx.trans hmky.symm)
  have hqsupp : ∀ z ∈ q.support, z.1 ∈ T := by
    intro z hz
    apply hDT
    refine ⟨z.2, ?_⟩
    have hreach : (G.induce ({v}ᶜ : Set V)).Reachable z ⟨y, hyne⟩ :=
      (q.dropUntil z hz).reachable
    exact (ConnectedComponent.sound hreach).trans hmky
  have hsupp : ∀ w ∈ (q.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support, w ∈ T := by
    intro w hw
    simp only [Walk.support_map, List.mem_map] at hw
    obtain ⟨z, hz, hzw⟩ := hw
    exact hzw ▸ hqsupp z hz
  have hxy : (G.induce T).Reachable ⟨x, hDT ⟨hxne, hmkx⟩⟩ ⟨y, hDT ⟨hyne, hmky⟩⟩ :=
    ((q.map (Embedding.induce ({v}ᶜ : Set V)).toHom).induce T hsupp).reachable
  exact hxy.trans (Adj.reachable (induce_adj.mpr hyadj))

/-- In a connected graph, `insert v (cutSplitSet G v C)` induces a connected subgraph. -/
theorem connected_induce_insert_cutSplitSet {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    (G.induce (insert v (cutSplitSet G v C))).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr
    ⟨⟨v, Set.mem_insert v _⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxC
  · exact .rfl
  · exact (reachable_induce_of_cutSplitSet hG C (Set.subset_insert v _)
      (Set.mem_insert v _) hxC).symm

/-- `insert v (cutSplitSet G v C)` has at least two vertices. -/
theorem nontrivial_insert_cutSplitSet (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    Nontrivial ↑(insert v (cutSplitSet G v C)) := by
  obtain ⟨x, hx⟩ := cutSplitSet_nonempty G v C
  have hne : x ≠ v := fun h ↦ notMem_cutSplitSet_self G v C (h ▸ hx)
  exact ⟨⟨⟨x, Set.mem_insert_of_mem v hx⟩, ⟨v, Set.mem_insert v _⟩,
    fun h ↦ hne (congrArg Subtype.val h)⟩⟩

/-- In a connected graph, `(cutSplitSet G v C)ᶜ` induces a connected subgraph. -/
theorem connected_induce_compl_cutSplitSet {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    (G.induce (cutSplitSet G v C)ᶜ).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr
    ⟨⟨v, notMem_cutSplitSet_self G v C⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv
    exact .rfl
  · let D := (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hxv⟩
    have hDC : D ≠ C := fun h ↦ hx ⟨hxv, h⟩
    have hDsub : cutSplitSet G v D ⊆ (cutSplitSet G v C)ᶜ := by
      rintro z ⟨hzv, hmk⟩ ⟨_, hmkC⟩
      exact hDC (hmk.symm.trans hmkC)
    exact (reachable_induce_of_cutSplitSet hG D hDsub
      (notMem_cutSplitSet_self G v C) ⟨hxv, rfl⟩).symm

/-- When `v` is a cut vertex, `(cutSplitSet G v C)ᶜ` has at least two vertices. -/
theorem nontrivial_compl_cutSplitSet {G : SimpleGraph V} {v : V} (hv : G.IsCutVertex v)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    Nontrivial ↑(cutSplitSet G v C)ᶜ := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, -, hall⟩ := hv
  have hnot : ¬(G.induce ({v}ᶜ : Set V)).Reachable ⟨u, huv⟩ ⟨w, hwv⟩ := by
    rintro ⟨p⟩
    have hmem : v ∈ (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support :=
      hall (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom)
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, -, hzv⟩ := hmem
    exact z.2 (by simpa using hzv)
  have hne : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨u, huv⟩ ≠
      (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨w, hwv⟩ :=
    fun h ↦ hnot (ConnectedComponent.exact h)
  by_cases huC : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨u, huv⟩ = C
  · have hwC : w ∉ cutSplitSet G v C := by
      rintro ⟨hwv', hmk⟩
      exact hne (huC.trans hmk.symm)
    exact ⟨⟨⟨w, hwC⟩, ⟨v, notMem_cutSplitSet_self G v C⟩,
      fun h ↦ hwv (congrArg Subtype.val h)⟩⟩
  · have huC' : u ∉ cutSplitSet G v C := by
      rintro ⟨_, hmk⟩
      exact huC hmk
    exact ⟨⟨⟨u, huC'⟩, ⟨v, notMem_cutSplitSet_self G v C⟩,
      fun h ↦ huv (congrArg Subtype.val h)⟩⟩

/-- Canonical graph isomorphism identifying `G` with the pointed coalescence at `v` of
`G[insert v (cutSplitSet G v C)]` and `G[(cutSplitSet G v C)ᶜ]`. -/
@[expose]
noncomputable def cutSplitCoalesceIso (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    G ≃g coalesce
      (G.induce (insert v (cutSplitSet G v C))) ⟨v, Set.mem_insert v _⟩
      (G.induce (cutSplitSet G v C)ᶜ) ⟨v, notMem_cutSplitSet_self G v C⟩ := by
  classical
  let toFun : V → ↑(insert v (cutSplitSet G v C)) ⊕
      {w : ↑(cutSplitSet G v C)ᶜ // w ≠ ⟨v, notMem_cutSplitSet_self G v C⟩} :=
    fun x ↦ if hx : x ∈ insert v (cutSplitSet G v C) then Sum.inl ⟨x, hx⟩
      else Sum.inr ⟨⟨x, fun hxs ↦ hx (Set.mem_insert_of_mem v hxs)⟩,
        fun h ↦ hx (by
          have h' : x = v := congrArg Subtype.val h
          rw [h']
          exact Set.mem_insert v _)⟩
  let invFun : ↑(insert v (cutSplitSet G v C)) ⊕
      {w : ↑(cutSplitSet G v C)ᶜ // w ≠ ⟨v, notMem_cutSplitSet_self G v C⟩} → V :=
    Sum.elim Subtype.val (fun w ↦ w.1.1)
  have hleft : ∀ x : V, invFun (toFun x) = x := fun x ↦ by
    dsimp only [toFun, invFun]
    split_ifs <;> rfl
  have hmap : ∀ a b,
      (coalesce
          (G.induce (insert v (cutSplitSet G v C))) ⟨v, Set.mem_insert v _⟩
          (G.induce (cutSplitSet G v C)ᶜ) ⟨v, notMem_cutSplitSet_self G v C⟩).Adj a b ↔
        G.Adj (invFun a) (invFun b) := by
    intro a b
    rcases a with ⟨x, hx⟩ | ⟨⟨u, hu⟩, huv⟩ <;>
      rcases b with ⟨y, hy⟩ | ⟨⟨w, hw⟩, hwv⟩
    · simp [invFun, coalesce_adj_inl_inl]
    · simp only [invFun, coalesce_adj_inl_inr, Subtype.ext_iff, induce_adj, Sum.elim_inl,
        Sum.elim_inr]
      constructor
      · rintro ⟨rfl, hvw⟩
        exact hvw
      · intro hxw
        rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · exact ⟨rfl, hxw⟩
        · obtain ⟨hxv, hmk⟩ := hxS
          have hwv' : w ≠ v := fun h ↦ hwv (Subtype.ext h)
          have hadj : (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hxv⟩ ⟨w, hwv'⟩ := induce_adj.mpr hxw
          exact absurd ⟨hwv', (ConnectedComponent.sound hadj.reachable).symm.trans hmk⟩ hw
    · simp only [invFun, coalesce_adj_inr_inl, Subtype.ext_iff, induce_adj, Sum.elim_inr,
        Sum.elim_inl]
      constructor
      · rintro ⟨rfl, hvu⟩
        exact hvu.symm
      · intro huy
        rcases Set.mem_insert_iff.mp hy with rfl | hyS
        · exact ⟨rfl, huy.symm⟩
        · obtain ⟨hyv, hmk⟩ := hyS
          have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
          have hadj : (G.induce ({v}ᶜ : Set V)).Adj ⟨y, hyv⟩ ⟨u, huv'⟩ :=
            induce_adj.mpr huy.symm
          exact absurd ⟨huv', (ConnectedComponent.sound hadj.reachable).symm.trans hmk⟩ hu
    · simp [invFun, coalesce_adj_inr_inr]
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv a := by
        rcases a with ⟨x, hx⟩ | ⟨⟨x, hx⟩, hxv⟩
        · dsimp only [toFun, invFun]
          split_ifs with h
          · rfl
          · exact False.elim (h hx)
        · have hnot : x ∉ insert v (cutSplitSet G v C) := by
            rintro (rfl | hxS)
            · exact hxv rfl
            · exact hx hxS
          dsimp only [toFun, invFun]
          split_ifs with h
          · exact False.elim (hnot h)
          · rfl
      map_rel_iff' {x y} := by
        dsimp
        rw [hmap, hleft x, hleft y] }

@[simp]
theorem cutSplitCoalesceIso_symm_inl (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent)
    (x : ↑(insert v (cutSplitSet G v C))) :
    (cutSplitCoalesceIso G v C).symm (Sum.inl x) = x.1 :=
  rfl

@[simp]
theorem cutSplitCoalesceIso_symm_inr (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent)
    (w : {w : ↑(cutSplitSet G v C)ᶜ // w ≠ ⟨v, notMem_cutSplitSet_self G v C⟩}) :
    (cutSplitCoalesceIso G v C).symm (Sum.inr w) = w.1.1 :=
  rfl

/-- Forward evaluation of `cutSplitCoalesceIso` on `insert v (cutSplitSet G v C)`. -/
theorem cutSplitCoalesceIso_apply_of_mem (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) {x : V}
    (hx : x ∈ insert v (cutSplitSet G v C)) :
    cutSplitCoalesceIso G v C x = Sum.inl ⟨x, hx⟩ := by
  apply (cutSplitCoalesceIso G v C).symm.injective
  simp

/-- Forward evaluation of `cutSplitCoalesceIso` outside `insert v (cutSplitSet G v C)`. -/
theorem cutSplitCoalesceIso_apply_of_notMem (G : SimpleGraph V) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) {x : V}
    (hx : x ∉ insert v (cutSplitSet G v C)) :
    cutSplitCoalesceIso G v C x =
      Sum.inr ⟨⟨x, fun hxs ↦ hx (Set.mem_insert_of_mem v hxs)⟩,
        fun h ↦ hx (by
          have h' : x = v := congrArg Subtype.val h
          rw [h']
          exact Set.mem_insert v _)⟩ := by
  apply (cutSplitCoalesceIso G v C).symm.injective
  simp

/-- Cut-vertex splitting adds the block counts of the two split pieces, each at least `1` and
strictly smaller than `G.blockCount`. -/
theorem blockCount_cutVertexSplit [Finite V] {G : SimpleGraph V} (hG : G.Connected) {v : V}
    (hv : G.IsCutVertex v) (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    G.blockCount =
        (G.induce (insert v (cutSplitSet G v C))).blockCount +
          (G.induce (cutSplitSet G v C)ᶜ).blockCount ∧
      1 ≤ (G.induce (insert v (cutSplitSet G v C))).blockCount ∧
      1 ≤ (G.induce (cutSplitSet G v C)ᶜ).blockCount ∧
      (G.induce (insert v (cutSplitSet G v C))).blockCount < G.blockCount ∧
      (G.induce (cutSplitSet G v C)ᶜ).blockCount < G.blockCount := by
  have hconn₁ := connected_induce_insert_cutSplitSet hG v C
  have hconn₂ := connected_induce_compl_cutSplitSet hG v C
  have hnt₁ := nontrivial_insert_cutSplitSet G v C
  have hnt₂ := nontrivial_compl_cutSplitSet hv C
  have hsum : G.blockCount =
      (G.induce (insert v (cutSplitSet G v C))).blockCount +
        (G.induce (cutSplitSet G v C)ᶜ).blockCount := by
    rw [(cutSplitCoalesceIso G v C).symm.blockCount_eq,
      blockCount_coalesce hconn₁ ⟨v, Set.mem_insert v _⟩ hconn₂
        ⟨v, notMem_cutSplitSet_self G v C⟩]
  have h1 : 1 ≤ (G.induce (insert v (cutSplitSet G v C))).blockCount :=
    one_le_blockCount_of_connected hconn₁
  have h2 : 1 ≤ (G.induce (cutSplitSet G v C)ᶜ).blockCount :=
    one_le_blockCount_of_connected hconn₂
  exact ⟨hsum, h1, h2, by omega, by omega⟩

end CutVertexSplit

section LeafBlockPeel

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite connected simple graph with at least `2` blocks has a leaf block containing a
unique cut vertex of `G`. -/
theorem exists_leaf_isBlock_unique_isCutVertex [Finite V] (hG : G.Connected)
    (hb : 2 ≤ G.blockCount) :
    ∃ B : Set V, G.IsBlock B ∧ ∃! v : V, G.IsCutVertex v ∧ v ∈ B := by
  classical
  have htree : G.blockCutGraph.IsTree := blockCutGraph_isTree_iff.mpr hG
  have hntBlocks : ({B : Set V | G.IsBlock B}).Nontrivial := by
    rw [blockCount_def] at hb
    by_contra hnot
    have hsub : ({B : Set V | G.IsBlock B}).Subsingleton := Set.not_nontrivial_iff.mp hnot
    have hle := (Set.ncard_le_one (Set.toFinite _)).mpr hsub
    omega
  obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := hntBlocks
  have hntBC : Nontrivial G.BlockCutVertex :=
    ⟨⟨.inl ⟨B₁, hB₁⟩, .inl ⟨B₂, hB₂⟩, fun h ↦ hBne (congrArg Subtype.val (Sum.inl.inj h))⟩⟩
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.BlockCutVertex := Fintype.ofFinite _
  obtain ⟨x, hxdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
  rcases x with B | c
  · have hcard : Nat.card {v : G.CutVertex // (v : V) ∈ (B : Set V)} = 1 := by
      rw [← Nat.card_congr (G.neighborSetBlockEquiv B), Nat.card_coe_set_eq,
        ncard_neighborSet, hxdeg]
    obtain ⟨hsub, ⟨⟨v, hvB⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
    refine ⟨B.1, B.2, v.1, ⟨v.2, hvB⟩, fun w ⟨hwcut, hwB⟩ ↦ ?_⟩
    exact congrArg Subtype.val (congrArg Subtype.val (hsub.elim ⟨⟨w, hwcut⟩, hwB⟩ ⟨v, hvB⟩))
  · exfalso
    obtain ⟨C₁, C₂, hC₁, hC₂, hCne, hc₁, hc₂⟩ := c.2.exists_isBlock_ne
    let n₁ : G.blockCutGraph.neighborSet (.inr c) :=
      (G.neighborSetCutVertexEquiv c).symm ⟨⟨C₁, hC₁⟩, hc₁⟩
    let n₂ : G.blockCutGraph.neighborSet (.inr c) :=
      (G.neighborSetCutVertexEquiv c).symm ⟨⟨C₂, hC₂⟩, hc₂⟩
    have hnne : n₁ ≠ n₂ := fun h ↦ hCne <| by
      have h' := congrArg (G.neighborSetCutVertexEquiv c) h
      simp only [n₁, n₂, Equiv.apply_symm_apply] at h'
      exact congrArg (fun z ↦ (z.1 : Set V)) h'
    have h2 : 2 ≤ G.blockCutGraph.degree (.inr c) := by
      rw [← ncard_neighborSet]
      exact Set.one_lt_ncard_iff_nontrivial.mpr
        ⟨n₁.1, n₁.2, n₂.1, n₂.2, fun h ↦ hnne (Subtype.ext h)⟩
    omega

private lemma not_adj_of_notMem_of_mem_sdiff {B : Set V} (hB : G.IsBlock B)
    {v : V} (huniq : ∀ w, G.IsCutVertex w → w ∈ B → w = v) {x y : V}
    (hx : x ∉ B) (hyB : y ∈ B) (hyv : y ≠ v) : ¬G.Adj x y := by
  intro hadj
  obtain ⟨D, hD, hxyD⟩ := hadj.exists_isBlock_superset_pair
  have hDB : D ≠ B := fun h ↦ hx (h ▸ hxyD (Set.mem_insert x {y}))
  have hycut : G.IsCutVertex y :=
    hD.isCutVertex_of_ne hB hDB (hxyD (Set.mem_insert_of_mem x (Set.mem_singleton y))) hyB
  exact hyv (huniq y hycut hyB)

private lemma reachable_induce_sdiff_compl_of_walk {B : Set V} (hB : G.IsBlock B)
    {v : V} (huniq : ∀ w, G.IsCutVertex w → w ∈ B → w = v) :
    ∀ {x z : V}, G.Walk x z → x ∉ B → ∀ (hxSc : x ∈ (B \ {v})ᶜ), z ∈ B →
      (G.induce (B \ {v})ᶜ).Reachable ⟨x, hxSc⟩ ⟨v, fun h ↦ h.2 rfl⟩
  | _, _, .nil, hx, _, hz => (hx hz).elim
  | x, _, .cons (v := y) hadj q, hx, hxSc, hz => by
      by_cases hyB : y ∈ B
      · have hyv : y = v :=
          by_contra fun hne ↦ not_adj_of_notMem_of_mem_sdiff hB huniq hx hyB hne hadj
        subst hyv
        exact Adj.reachable (induce_adj.mpr hadj)
      · have hySc : y ∈ (B \ {v})ᶜ := fun h ↦ hyB h.1
        have ih := reachable_induce_sdiff_compl_of_walk hB huniq q hyB hySc hz
        exact (Adj.reachable (induce_adj.mpr hadj)).trans ih

private noncomputable def leafBlockPeelCoalesceIso (G : SimpleGraph V)
    {B : Set V} (hB : G.IsBlock B) {v : V} (hvB : v ∈ B)
    (huniq : ∀ w, G.IsCutVertex w → w ∈ B → w = v) :
    coalesce (G.induce (B \ {v})ᶜ) ⟨v, fun h ↦ h.2 rfl⟩
      (G.induce B) ⟨v, hvB⟩ ≃g G := by
  classical
  refine
    { toFun
        | Sum.inl x => x.1
        | Sum.inr w => w.1.1
      invFun x := if hx : x ∈ (B \ {v})ᶜ then Sum.inl ⟨x, hx⟩
        else
          have hxB : x ∈ B := by_contra fun hnB ↦ hx fun h ↦ hnB h.1
          have hxv : x ≠ v := fun h ↦ hx fun h' ↦ h'.2 h
          Sum.inr ⟨⟨x, hxB⟩, fun h ↦ hxv (congrArg Subtype.val h)⟩
      left_inv a := by
        rcases a with ⟨x, hx⟩ | ⟨⟨⟨x, hxB⟩, hxv⟩⟩
        · simp [hx]
        · have hnot : x ∉ (B \ {v})ᶜ := fun hc ↦ hc ⟨hxB, fun h ↦ hxv (Subtype.ext h)⟩
          simp [hnot]
      right_inv x := by
        by_cases hx : x ∈ (B \ {v})ᶜ <;> simp [hx]
      map_rel_iff' {a b} := ?_ }
  rcases a with ⟨x, hx⟩ | ⟨⟨u, huB⟩, huv⟩ <;>
    rcases b with ⟨y, hy⟩ | ⟨⟨w, hwB⟩, hwv⟩
  · simp [coalesce_adj_inl_inl]
  · simp only [coalesce_adj_inl_inr, Subtype.ext_iff, induce_adj]
    refine ⟨fun hxw ↦ ⟨?_, ?_⟩, fun ⟨hxv, hvw⟩ ↦ hxv ▸ hvw⟩
    · by_contra hxv
      have hxB : x ∉ B := fun hxB ↦ hx ⟨hxB, hxv⟩
      have hwv' : w ≠ v := fun h ↦ hwv (Subtype.ext h)
      exact not_adj_of_notMem_of_mem_sdiff hB huniq hxB hwB hwv' hxw
    · by_contra hvw
      apply hvw
      have hxv : x = v := by_contra fun hne ↦
        not_adj_of_notMem_of_mem_sdiff hB huniq (fun hxB ↦ hx ⟨hxB, hne⟩) hwB
          (fun h ↦ hwv (Subtype.ext h)) hxw
      exact hxv ▸ hxw
  · simp only [coalesce_adj_inr_inl, Subtype.ext_iff, induce_adj]
    refine ⟨fun huy ↦ ⟨?_, ?_⟩, fun ⟨hyv, hvu⟩ ↦ (hyv ▸ hvu).symm⟩
    · by_contra hyv
      have hyB : y ∉ B := fun hyB ↦ hy ⟨hyB, hyv⟩
      have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
      exact not_adj_of_notMem_of_mem_sdiff hB huniq hyB huB huv' huy.symm
    · by_contra hvu
      apply hvu
      have hyv : y = v := by_contra fun hne ↦
        not_adj_of_notMem_of_mem_sdiff hB huniq (fun hyB ↦ hy ⟨hyB, hne⟩) huB
          (fun h ↦ huv (Subtype.ext h)) huy.symm
      rw [← hyv]
      exact huy.symm
  · simp [coalesce_adj_inr_inr]

private noncomputable def induceSubtypeImageIso {V : Type*} (G : SimpleGraph V) (T : Set V)
    (D : Set ↑T) (C : Set V) (hDC : Subtype.val '' D = C) :
    G.induce C ≃g (G.induce T).induce D where
  toFun x := ⟨⟨x.1, by
    have hx : x.1 ∈ Subtype.val '' D := by rw [hDC]; exact x.2
    obtain ⟨z, _, hzx⟩ := hx
    exact hzx ▸ z.2⟩, by
    have hx : x.1 ∈ Subtype.val '' D := by rw [hDC]; exact x.2
    obtain ⟨z, hzD, hzx⟩ := hx
    exact (Subtype.ext hzx : z = ⟨x.1, hzx ▸ z.2⟩) ▸ hzD⟩
  invFun y := ⟨y.1.1, hDC ▸ Set.mem_image_of_mem _ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Leaf-block peeling: given a block `B` containing `v` as its unique cut vertex of `G`, deleting
`S := B \ {v}` leaves a nontrivial connected graph `G' := G.induce Sᶜ` with `G'.blockCount + 1 =
G.blockCount`, `G ≃g coalesce G' ⟨v, ...⟩ (G.induce B) ⟨v, hvB⟩`, and a block
bijection `{C | G.IsBlock C ∧ C ≠ B} ≃ G'.BlockVertex` preserving induced subgraphs. -/
theorem leafBlockPeel_decomp [Finite V] (hG : G.Connected) {B : Set V} (hB : G.IsBlock B)
    {v : V} (hv : G.IsCutVertex v) (hvB : v ∈ B)
    (huniq : ∀ w, G.IsCutVertex w → w ∈ B → w = v) :
    (G.induce (B \ {v})ᶜ).Connected ∧
      Nontrivial ↑(B \ {v})ᶜ ∧
      (G.induce (B \ {v})ᶜ).blockCount + 1 = G.blockCount ∧
      Nonempty (G ≃g coalesce (G.induce (B \ {v})ᶜ) ⟨v, fun h ↦ h.2 rfl⟩
        (G.induce B) ⟨v, hvB⟩) ∧
      ∃ e : {C : Set V // G.IsBlock C ∧ C ≠ B} ≃ (G.induce (B \ {v})ᶜ).BlockVertex,
        ∀ C, Subtype.val '' (e C).1 = C.1 ∧
          Nonempty (G.induce C.1 ≃g (G.induce (B \ {v})ᶜ).induce (e C).1) := by
  classical
  let G' := G.induce (B \ {v})ᶜ
  have hvSc : v ∈ (B \ {v})ᶜ := fun h ↦ h.2 rfl
  have hG'conn : G'.Connected := by
    refine (connected_iff_exists_forall_reachable G').mpr ⟨⟨v, hvSc⟩, fun ⟨x, hxSc⟩ ↦ ?_⟩
    by_cases hxv : x = v
    · subst hxv
      exact .rfl
    · have hxB : x ∉ B := fun hxB ↦ hxSc ⟨hxB, hxv⟩
      obtain ⟨p⟩ := hG.preconnected x v
      exact (reachable_induce_sdiff_compl_of_walk hB huniq p hxB hxSc hvB).symm
  have hnt' : Nontrivial ↑(B \ {v})ᶜ := by
    obtain ⟨B₁, B₂, hB₁, hB₂, hBne, hv₁, hv₂⟩ := hv.exists_isBlock_ne
    obtain ⟨C, hC, hCB, hvC⟩ : ∃ C, G.IsBlock C ∧ C ≠ B ∧ v ∈ C := by
      by_cases h1 : B₁ = B
      · exact ⟨B₂, hB₂, h1 ▸ hBne.symm, hv₂⟩
      · exact ⟨B₁, hB₁, h1, hv₁⟩
    obtain ⟨u, huC, hadj⟩ := hC.exists_adj_of_ne hB hCB hvC hvB
    have huv : u ≠ v := hadj.ne'
    have huB : u ∉ B := fun huB ↦ huv (hC.inter_subsingleton hB hCB ⟨huC, huB⟩ ⟨hvC, hvB⟩)
    exact ⟨⟨⟨u, fun h ↦ huB h.1⟩, ⟨v, hvSc⟩, fun h ↦ huv (congrArg Subtype.val h)⟩⟩
  have hntV : Nontrivial V := by
    obtain ⟨a, b, hab⟩ := hnt'
    exact ⟨⟨a.1, b.1, fun h ↦ hab (Subtype.ext h)⟩⟩
  have hntB : Nontrivial ↑B := (hB.nontrivial_of_connected hG).coe_sort
  let φ := leafBlockPeelCoalesceIso G hB hvB huniq
  have hφ_inl : ∀ x : ↑(B \ {v})ᶜ, φ (Sum.inl x) = x.1 := fun _ ↦ rfl
  have hφ_inr : ∀ w : {w : ↑B // w ≠ ⟨v, hvB⟩}, φ (Sum.inr w) = w.1.1 := fun _ ↦ rfl
  have hBcount : (G.induce B).blockCount = 1 :=
    blockCount_eq_one_of_forall_not_isCutVertex hB.connected hB.not_isCutVertex
  have hbc : G'.blockCount + 1 = G.blockCount := by
    have heq := φ.blockCount_eq
    rw [blockCount_coalesce hG'conn ⟨v, hvSc⟩ hB.connected ⟨v, hvB⟩, hBcount] at heq
    exact heq.symm
  have himgB : φ '' (coalesceRightEmb G' ⟨v, hvSc⟩ (G.induce B) ⟨v, hvB⟩ '' Set.univ) = B := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨y, hyB⟩, rfl⟩, rfl⟩
      by_cases hyv : (⟨y, hyB⟩ : ↑B) = ⟨v, hvB⟩
      · rw [hyv, coalesceRightEmb_self, hφ_inl]
        exact hvB
      · rw [coalesceRightEmb_of_ne G' ⟨v, hvSc⟩ (G.induce B) ⟨v, hvB⟩ hyv, hφ_inr]
        exact hyB
    · intro hxB
      refine ⟨coalesceRightEmb G' ⟨v, hvSc⟩ (G.induce B) ⟨v, hvB⟩ ⟨x, hxB⟩, ⟨⟨x, hxB⟩, rfl⟩, ?_⟩
      by_cases hxv : (⟨x, hxB⟩ : ↑B) = ⟨v, hvB⟩
      · rw [hxv, coalesceRightEmb_self, hφ_inl]
        exact (congrArg Subtype.val hxv).symm
      · rw [coalesceRightEmb_of_ne G' ⟨v, hvSc⟩ (G.induce B) ⟨v, hvB⟩ hxv, hφ_inr]
  have hblockIff : ∀ C : Set V,
      G.IsBlock C ↔ (∃ D : Set ↑(B \ {v})ᶜ, G'.IsBlock D ∧ C = Subtype.val '' D) ∨ C = B := by
    intro C
    have hpre : ∀ K, φ.symm '' C = K ↔ C = φ '' K := fun K ↦ by
      constructor
      · intro h
        rw [← h, ← Set.image_comp]
        ext x
        simp
      · intro h
        rw [h, ← Set.image_comp]
        ext a
        simp
    have himgD : ∀ D : Set ↑(B \ {v})ᶜ, φ '' (Sum.inl '' D) = Subtype.val '' D := fun D ↦ by
      ext x
      simp only [Set.mem_image, exists_exists_and_eq_and, hφ_inl]
    rw [← φ.symm.isBlock_image_iff (B := C),
      isBlock_coalesce_iff hG'conn ⟨v, hvSc⟩ hB.connected ⟨v, hvB⟩]
    constructor
    · rintro (⟨D, hD, hEq⟩ | ⟨B', hB', hEq⟩)
      · exact Or.inl ⟨D, hD, (hpre _).mp hEq |>.trans (himgD D)⟩
      · have hB'u : B' = Set.univ :=
          (isBlock_iff_eq_univ_of_forall_not_isCutVertex hB.connected hB.not_isCutVertex).mp hB'
        subst hB'u
        exact Or.inr ((hpre _).mp hEq |>.trans himgB)
    · rintro (⟨D, hD, rfl⟩ | rfl)
      · exact Or.inl ⟨D, hD, (hpre _).mpr (himgD D).symm⟩
      · exact Or.inr ⟨Set.univ,
          isBlock_univ_of_forall_not_isCutVertex hB.connected hB.not_isCutVertex,
          (hpre _).mpr himgB.symm⟩
  have hneB : ∀ D : Set ↑(B \ {v})ᶜ, G'.IsBlock D → Subtype.val '' D ≠ B := by
    intro D hD hEq
    obtain ⟨x, hxD, hxv⟩ := (hD.nontrivial_of_connected hG'conn).exists_ne ⟨v, hvSc⟩
    have hxne : x.1 ≠ v := fun h ↦ hxv (Subtype.ext h)
    have hxnotB : x.1 ∉ B := fun hxB ↦ x.2 ⟨hxB, hxne⟩
    have hxmem : x.1 ∈ Subtype.val '' D := Set.mem_image_of_mem _ hxD
    rw [hEq] at hxmem
    exact hxnotB hxmem
  have htoFun : ∀ C : {C : Set V // G.IsBlock C ∧ C ≠ B},
      G'.IsBlock ((Subtype.val : ↑(B \ {v})ᶜ → V) ⁻¹' C.1) ∧
        (Subtype.val : ↑(B \ {v})ᶜ → V) '' ((Subtype.val : ↑(B \ {v})ᶜ → V) ⁻¹' C.1) = C.1 := by
    rintro ⟨C, hC, hCB⟩
    obtain ⟨D, hD, rfl⟩ := (hblockIff C).mp hC |>.resolve_right hCB
    rw [Set.preimage_image_eq _ Subtype.val_injective]
    exact ⟨hD, rfl⟩
  let e : {C : Set V // G.IsBlock C ∧ C ≠ B} ≃ G'.BlockVertex :=
    { toFun C := ⟨(Subtype.val : ↑(B \ {v})ᶜ → V) ⁻¹' C.1, (htoFun C).1⟩
      invFun D := ⟨Subtype.val '' D.1, (hblockIff _).mpr (Or.inl ⟨D.1, D.2, rfl⟩), hneB D.1 D.2⟩
      left_inv C := Subtype.ext (htoFun C).2
      right_inv D := Subtype.ext (Set.preimage_image_eq _ Subtype.val_injective) }
  refine ⟨hG'conn, hnt', hbc, ⟨φ.symm⟩, e, fun C ↦ ⟨(htoFun C).2, ?_⟩⟩
  exact ⟨induceSubtypeImageIso G (B \ {v})ᶜ (e C).1 C.1 (htoFun C).2⟩

end LeafBlockPeel

section IteratedBlockDecomposition

universe u

private lemma forall₂_append_list {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {r₁ : List β}, List.Forall₂ R l₁ r₁ →
      ∀ {l₂ : List α} {r₂ : List β}, List.Forall₂ R l₂ r₂ →
        List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂)
  | [], [], .nil, _, _, h₂ => h₂
  | _ :: _, _ :: _, .cons ha hr, _, _, h₂ => .cons ha (forall₂_append_list hr h₂)

private theorem exists_blockList_isCoalescence_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      G.Connected → G.blockCount = n →
      ∃ bs : List G.BlockVertex, bs.Nodup ∧ (∀ B, B ∈ bs) ∧
        IsCoalescence (bs.map fun B : G.BlockVertex ↦
          (⟨↥B.1, G.induce B.1⟩ : Σ W : Type u, SimpleGraph W)) G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hG hn
    have hpos := one_le_blockCount_of_connected hG
    by_cases h1 : G.blockCount = 1
    · have hcut : ∀ v, ¬G.IsCutVertex v :=
        (blockCount_eq_one_iff_forall_not_isCutVertex hG).mp h1
      have hUniv : G.IsBlock Set.univ := isBlock_univ_of_forall_not_isCutVertex hG hcut
      refine ⟨[⟨Set.univ, hUniv⟩], List.nodup_singleton _, fun B ↦ ?_, ?_⟩
      · have hBeq : B.1 = Set.univ :=
          (isBlock_iff_eq_univ_of_forall_not_isCutVertex hG hcut).mp B.2
        exact List.mem_singleton.mpr (Subtype.ext hBeq)
      · exact isCoalescence_singleton (G.induce Set.univ) G.induceUnivIso.symm
    · have hb2 : 2 ≤ G.blockCount := by omega
      obtain ⟨B, hB, v, ⟨hv, hvB⟩, huniq⟩ := exists_leaf_isBlock_unique_isCutVertex hG hb2
      have huniq' : ∀ w, G.IsCutVertex w → w ∈ B → w = v := fun w hw hwB ↦ huniq w ⟨hw, hwB⟩
      obtain ⟨hG', -, hbc', ⟨φ⟩, e, he⟩ := leafBlockPeel_decomp hG hB hv hvB huniq'
      let G' := G.induce (B \ {v})ᶜ
      have hlt : G'.blockCount < n := by
        dsimp only [G']
        omega
      obtain ⟨bs', hbs'nodup, hbs'mem, hcoal'⟩ := ih G'.blockCount hlt hG' rfl
      have hcoal_step : IsCoalescence
          ((bs'.map fun D : G'.BlockVertex ↦
            (⟨↥D.1, G'.induce D.1⟩ : Σ W : Type u, SimpleGraph W)) ++
            [⟨↥B, G.induce B⟩]) G :=
        (hcoal'.coalesce (G.induce B) ⟨v, fun h ↦ h.2 rfl⟩ ⟨v, hvB⟩).iso_left φ
      let f : G'.BlockVertex → G.BlockVertex := fun D ↦ ⟨(e.symm D).1, (e.symm D).2.1⟩
      let bs : List G.BlockVertex := bs'.map f ++ [⟨B, hB⟩]
      have hfinj : Function.Injective f := by
        intro D₁ D₂ hD
        exact e.symm.injective (Subtype.ext (congrArg (fun X : G.BlockVertex ↦ (X : Set V)) hD))
      have hnotMem : ⟨B, hB⟩ ∉ bs'.map f := by
        simp only [List.mem_map]
        rintro ⟨D, -, hD⟩
        exact (e.symm D).2.2 (congrArg (fun X : G.BlockVertex ↦ (X : Set V)) hD)
      have hbs_nodup : bs.Nodup :=
        (hbs'nodup.map hfinj).append (List.nodup_singleton _) (by simpa using hnotMem)
      have hbs_mem : ∀ C : G.BlockVertex, C ∈ bs := by
        intro C
        by_cases hCB : C.1 = B
        · exact List.mem_append_right _ (List.mem_singleton.mpr (Subtype.ext hCB))
        · refine List.mem_append_left _ (List.mem_map.mpr ?_)
          let C' : {X : Set V // G.IsBlock X ∧ X ≠ B} := ⟨C.1, C.2, hCB⟩
          refine ⟨e C', hbs'mem (e C'), ?_⟩
          apply Subtype.ext
          change (e.symm (e C')).1 = C.1
          simp [C']
      refine ⟨bs, hbs_nodup, hbs_mem, hcoal_step.congr ?_⟩
      simp only [bs, List.map_append, List.map_map, List.map_singleton]
      refine forall₂_append_list ?_ (.cons ⟨Iso.refl⟩ .nil)
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun D _ ↦ ?_
      obtain ⟨_, ⟨ψ⟩⟩ := he (e.symm D)
      have hD : e (e.symm D) = D := e.apply_symm_apply D
      exact ⟨(hD ▸ ψ).symm⟩

/-- Every finite connected simple graph is a coalescence of its block-induced subgraphs. -/
theorem exists_blockList_isCoalescence {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ bs : List G.BlockVertex, bs.Nodup ∧ (∀ B, B ∈ bs) ∧
      IsCoalescence (bs.map fun B : G.BlockVertex ↦
        (⟨↥B.1, G.induce B.1⟩ : Σ W : Type u, SimpleGraph W)) G :=
  exists_blockList_isCoalescence_aux G.blockCount hG rfl

private lemma sum_map_sub_one_add_length {α : Type*} (f : α → ℕ) :
    ∀ {l : List α}, (∀ x ∈ l, 1 ≤ f x) →
      (l.map fun x ↦ f x - 1).sum + l.length = (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
      have ha : 1 ≤ f a := h a (List.mem_cons_self)
      have hl := sum_map_sub_one_add_length f (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- In a finite connected simple graph, `|V| - 1` equals `∑ B, (|B| - 1)` over any duplicate-free
list containing all blocks. -/
theorem card_verts_sub_one_eq_sum_blockList {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {bs : List G.BlockVertex} (hnodup : bs.Nodup)
    (hmem : ∀ B : G.BlockVertex, B ∈ bs) :
    Nat.card V - 1 = (bs.map fun B ↦ Nat.card B.1 - 1).sum := by
  obtain ⟨bs₀, hbs₀_nodup, hbs₀_mem, hcoal⟩ := exists_blockList_isCoalescence hG
  have hperm : bs.Perm bs₀ :=
    (List.perm_ext_iff_of_nodup hnodup hbs₀_nodup).mpr fun B ↦
      ⟨fun _ ↦ hbs₀_mem B, fun _ ↦ hmem B⟩
  have hfin : ∀ g ∈ bs₀.map fun B : G.BlockVertex ↦
      (⟨↥B.1, G.induce B.1⟩ : Σ W : Type u, SimpleGraph W),
      Finite g.1 ∧ Nonempty g.1 := by
    rintro g hg
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨Subtype.finite, ⟨⟨_, B.2.nonempty.some_mem⟩⟩⟩
  have hcard := hcoal.card_verts_add hfin
  simp only [List.length_map, List.map_map, Function.comp_def] at hcard
  have hones : ∀ B ∈ bs₀, 1 ≤ Nat.card B.1 := fun B _ ↦ by
    have : Finite ↥B.1 := Subtype.finite
    have : Nonempty ↥B.1 := ⟨⟨_, B.2.nonempty.some_mem⟩⟩
    exact Nat.card_pos
  have hsum := sum_map_sub_one_add_length (fun B : G.BlockVertex ↦ Nat.card B.1) hones
  have hlen : 1 ≤ bs₀.length := List.length_pos_of_ne_nil fun hnil ↦ by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨B, hB, -⟩ := G.exists_isBlock_mem v
    have hmem' := hbs₀_mem ⟨B, hB⟩
    simp [hnil] at hmem'
  have hVpos : 1 ≤ Nat.card V := by
    have : Nonempty V := hG.nonempty
    exact Nat.card_pos
  rw [← hsum] at hcard
  have hEq₀ : Nat.card V - 1 = (bs₀.map fun B ↦ Nat.card B.1 - 1).sum := by omega
  rw [hEq₀, (hperm.map _).sum_eq]

/-- In a finite connected simple graph, `|V| - 1` equals `∑ᶠ B : G.BlockVertex, (|B| - 1)`. -/
theorem card_verts_sub_one_eq_sum_blocks {V : Type u} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) :
    Nat.card V - 1 = ∑ᶠ B : G.BlockVertex, (Nat.card B.1 - 1) := by
  let _ : Fintype G.BlockVertex := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_map_toList (Finset.univ : Finset G.BlockVertex)]
  exact card_verts_sub_one_eq_sum_blockList hG Finset.univ.nodup_toList
    (fun B ↦ Finset.mem_toList.mpr (Finset.mem_univ B))

end IteratedBlockDecomposition

end PaperLib.SimpleGraph
