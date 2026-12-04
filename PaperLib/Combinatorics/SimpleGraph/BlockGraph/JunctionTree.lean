/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Cactus

/-!
# Block Graphs: Junction Trees and Shortest-Path Separation

Junction-tree and shortest-path separation theory for block graphs
(`PaperLib.SimpleGraph.IsBlockGraph`), bridging
`PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic` with
`PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree`,
`PaperLib.Combinatorics.SimpleGraph.RootedTree`, and
`PaperLib.Combinatorics.SimpleGraph.TwoEdgeComponent.Branch`:

1. **Block-clique equivalence & singleton-separator junction trees**:
   in a finite block graph `G`, the blocks of `G` coincide with its inclusion-maximal cliques
   (`PaperLib.SimpleGraph.IsBlockGraph.isBlock_iff_maximal_isClique`), so
   `G.cliqueOverlapDefect = 0` and every junction tree of `G` has singleton edge separators.
2. **Edge separators & tree-invariant multiplicity**:
   `HasSingletonSeparators.sepOfAdj` and `HasSingletonSeparators.sepOfEdge` extract the unique
   vertex separator of each tree edge; walks across an edge separator pass through it; in a
   finite junction tree with singleton separators, each vertex `v` separates `G.cliqueDegree v - 1`
   tree edges
   (`PaperLib.SimpleGraph.IsJunctionTree.card_filter_sepOfEdge_eq_cliqueDegree_sub_one`),
   yielding the tree gauge identity
   `PaperLib.SimpleGraph.IsTree.sum_sepOfEdge_add_sum_eq_sum_edge_lift`.
3. **Unique shortest paths & junction-tree path separation**:
   finite block graphs are geodetic (`PaperLib.SimpleGraph.IsBlockGraph.existsUnique_shortestPath`);
   every vertex on `hG.shortestPath i j` lies on every `i`–`j` walk (and internal ones are cut
   vertices), and edge separators along the junction-tree path between the terminal blocks lie
   inside `(hG.shortestPath i j).support` with nondecreasing index and consecutive-vertex
   transitions.
4. **Concrete witnesses**: positive witnesses on `twoTriangleCactus` and `pathGraph 4`.

## Main declarations

- **Block-clique junction trees**: `PaperLib.SimpleGraph.IsClique.connected_induce`,
  `PaperLib.SimpleGraph.IsClique.not_isCutVertex_induce`,
  `PaperLib.SimpleGraph.IsBlockGraph.isBlock_iff_maximal_isClique`,
  `PaperLib.SimpleGraph.IsBlockGraph.cliqueOverlapDefect_eq_zero`,
  `PaperLib.SimpleGraph.IsBlockGraph.hasSingletonSeparators_of_isJunctionTree`,
  `PaperLib.SimpleGraph.IsBlockGraph.exists_isJunctionTree_hasSingletonSeparators`.
- **Edge separators & multiplicity**:
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfAdj`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfAdj_def`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfAdj_mem_inter`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfAdj_eq_of_mem`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfAdj_symm`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.existsUnique_mem_of_edgeSet`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfEdge`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfEdge_def`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfEdge_mk_adj`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfEdge_mem_bag`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfEdge_eq_of_mem`,
  `PaperLib.SimpleGraph.IsTreeDecomposition.exists_mem_inter_of_adj_of_walk`,
  `PaperLib.SimpleGraph.HasSingletonSeparators.sepOfAdj_mem_support_of_walk`,
  `PaperLib.SimpleGraph.IsJunctionTree.card_filter_sepOfEdge_eq_cliqueDegree_sub_one`,
  `PaperLib.SimpleGraph.IsJunctionTree.sum_sepOfEdge_eq_sum_cliqueDegree_sub_one`,
  `PaperLib.SimpleGraph.IsTree.cliqueDegree_eq_degree`,
  `PaperLib.SimpleGraph.IsTree.sum_sepOfEdge_eq_sum_degree_sub_one`,
  `PaperLib.SimpleGraph.IsTree.sum_sepOfEdge_add_sum_eq_sum_edge_lift`.
- **Shortest-path separation**: `PaperLib.SimpleGraph.Walk.adj_getVert_iff_succ_of_isShortest`,
  `PaperLib.SimpleGraph.IsBlockGraph.existsUnique_shortestPath`,
  `PaperLib.SimpleGraph.IsBlockGraph.shortestPath`,
  `PaperLib.SimpleGraph.IsBlockGraph.shortestPath_length`,
  `PaperLib.SimpleGraph.IsBlockGraph.shortestPath_isPath`,
  `PaperLib.SimpleGraph.IsBlockGraph.shortestPath_eq_of_length_eq_dist`,
  `PaperLib.SimpleGraph.IsBlockGraph.shortestPath_append_of_mem_support`,
  `PaperLib.SimpleGraph.IsBlockGraph.isCutVertex_of_mem_shortestPath_of_ne`,
  `PaperLib.SimpleGraph.IsBlockGraph.mem_support_of_mem_shortestPath_of_ne`,
  `PaperLib.SimpleGraph.IsBlockGraph.exists_edge_sepOfEdge_eq_of_mem_shortestPath`,
  `PaperLib.SimpleGraph.IsTree.uniquePath_eq_cons_uniquePath`,
  `PaperLib.SimpleGraph.IsTree.uniquePath_getVert_mem_sector`,
  `PaperLib.SimpleGraph.IsBlockGraph.exists_endpoints_mem_bag_of_two_le_dist`,
  `PaperLib.SimpleGraph.IsBlockGraph.sep_mem_shortestPath_and_monotone`,
  `PaperLib.SimpleGraph.IsBlockGraph.sep_first_last_of_uniquePath`,
  `PaperLib.SimpleGraph.IsBlockGraph.idxOf_sep_le_of_uniquePath`,
  `PaperLib.SimpleGraph.IsBlockGraph.idxOf_sep_eq_add_one_of_ne`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.exists_isJunctionTree_twoTriangleCactus`,
  `PaperLib.SimpleGraph.dist_twoTriangleCactus_inl_inr`,
  `PaperLib.SimpleGraph.treeGauge_pathGraph_four`.

## References

- F. Harary, "A characterization of block-graphs," *Canad. Math. Bull.* **6** (1963), no. 1,
  1–6, `doi:10.4153/cmb-1963-001-x`.
- F. Gavril, "The intersection graphs of subtrees in trees are exactly the chordal graphs,"
  *J. Combin. Theory Ser. B* **16** (1974), no. 1, 47–56,
  `doi:10.1016/0095-8956(74)90094-x`.
- P. Buneman, "A characterisation of rigid circuit graphs," *Discrete Math.* **9** (1974),
  no. 3, 205–212, `doi:10.1016/0012-365x(74)90002-8`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

section BlockCliqueJunction

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-- Every nonempty clique induces a connected subgraph. -/
theorem IsClique.connected_induce {C : Set V} (hC : G.IsClique C) (hne : C.Nonempty) :
    (G.induce C).Connected := by
  have : Nonempty C := hne.to_subtype
  refine ⟨fun a b ↦ ?_⟩
  by_cases hab : a = b
  · rw [hab]
  · exact Adj.reachable (hC a.2 b.2 (Subtype.coe_ne_coe.mpr hab))

/-- No vertex of a clique is a cut vertex of its induced subgraph. -/
theorem IsClique.not_isCutVertex_induce {C : Set V} (hC : G.IsClique C) (v : C) :
    ¬(G.induce C).IsCutVertex v := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨a, b, hav, hbv, -, hall⟩
  by_cases hab : a = b
  · subst hab; exact hav ((List.mem_singleton.mp (hall Walk.nil)).symm)
  · have hadj : (G.induce C).Adj a b := hC a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
    have hv := hall hadj.toWalk
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> contradiction

/-- In a block graph, the blocks are precisely the inclusion-maximal cliques. -/
theorem IsBlockGraph.isBlock_iff_maximal_isClique (hG : IsBlockGraph G) {B : Set V} :
    G.IsBlock B ↔ Maximal G.IsClique B := by
  constructor
  · intro hB
    refine ⟨hG.isClique_of_isBlock hB, fun K hK hBK x hxK ↦ ?_⟩
    exact (hB.eq_of_subset (IsClique.connected_induce hK (hB.nonempty.mono hBK))
      (IsClique.not_isCutVertex_induce hK) hBK) ▸ hxK
  · intro hMax
    have hBne : B.Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      obtain ⟨v₀⟩ := hG.connected.nonempty
      have hsub := hMax.le_of_ge (isClique_singleton v₀) (hEmpty ▸ Set.empty_subset {v₀})
      exact hEmpty ▸ hsub <| Set.mem_singleton v₀
    obtain ⟨C, hC, hBC⟩ :=
      exists_isBlock_superset (IsClique.connected_induce hMax.prop hBne)
        (IsClique.not_isCutVertex_induce hMax.prop)
    exact (Set.Subset.antisymm (hMax.le_of_ge (hG.isClique_of_isBlock hC) hBC) hBC) ▸ hC

/-- Every finite block graph has vanishing clique-overlap defect. -/
theorem IsBlockGraph.cliqueOverlapDefect_eq_zero [Fintype V] (hG : IsBlockGraph G) :
    G.cliqueOverlapDefect = 0 := by
  rw [cliqueOverlapDefect_eq_zero_iff_subsingleton]
  intro C₁ hC₁ C₂ hC₂ hne
  have hB₁ : G.IsBlock (C₁ : Set V) :=
    (IsBlockGraph.isBlock_iff_maximal_isClique hG).mpr (mem_maximalCliquesFinset_iff.mp hC₁)
  have hB₂ : G.IsBlock (C₂ : Set V) :=
    (IsBlockGraph.isBlock_iff_maximal_isClique hG).mpr (mem_maximalCliquesFinset_iff.mp hC₂)
  exact hB₁.inter_subsingleton hB₂ (fun heq ↦ hne (Finset.coe_injective heq))

/-- Every junction tree of a finite block graph has singleton edge separators. -/
theorem IsBlockGraph.hasSingletonSeparators_of_isJunctionTree [Finite V] (hG : IsBlockGraph G)
    (hJT : G.IsJunctionTree T bag) : HasSingletonSeparators T bag := by
  have := Fintype.ofFinite V
  exact hJT.hasSingletonSeparators_of_connected_of_cliqueOverlapDefect_eq_zero hG.connected
    (IsBlockGraph.cliqueOverlapDefect_eq_zero hG)

/-- Every finite block graph admits a junction tree on its maximal cliques with singleton edge
separators. -/
theorem IsBlockGraph.exists_isJunctionTree_hasSingletonSeparators [Fintype V]
    (hG : IsBlockGraph G) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
      G.IsJunctionTree T (fun C ↦ (C.1 : Set V)) ∧
        HasSingletonSeparators T (fun C ↦ (C.1 : Set V)) := by
  obtain ⟨T, hJT⟩ := hG.isChordal.exists_isJunctionTree_on_maximalCliques
  exact ⟨T, hJT, IsBlockGraph.hasSingletonSeparators_of_isJunctionTree hG hJT⟩

end BlockCliqueJunction

section EdgeSeparators

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-- The unique vertex separating an adjacent pair `T.Adj i j` under `HasSingletonSeparators`. -/
@[expose]
noncomputable def HasSingletonSeparators.sepOfAdj (h : HasSingletonSeparators T bag)
    {i j : I} (hadj : T.Adj i j) : V :=
  Classical.choose (h hadj)

/-- Definitional expansion of `HasSingletonSeparators.sepOfAdj`. -/
theorem HasSingletonSeparators.sepOfAdj_def (h : HasSingletonSeparators T bag)
    {i j : I} (hadj : T.Adj i j) :
    HasSingletonSeparators.sepOfAdj h hadj = Classical.choose (h hadj) := rfl

/-- The edge separator `HasSingletonSeparators.sepOfAdj h hadj` belongs to `bag i ∩ bag j`. -/
theorem HasSingletonSeparators.sepOfAdj_mem_inter (h : HasSingletonSeparators T bag)
    {i j : I} (hadj : T.Adj i j) :
    HasSingletonSeparators.sepOfAdj h hadj ∈ bag i ∩ bag j :=
  (Classical.choose_spec (h hadj)).1

/-- The edge separator `HasSingletonSeparators.sepOfAdj h hadj` belongs to `bag i`. -/
@[simp]
theorem HasSingletonSeparators.sepOfAdj_mem_left (h : HasSingletonSeparators T bag)
    {i j : I} (hadj : T.Adj i j) :
    HasSingletonSeparators.sepOfAdj h hadj ∈ bag i :=
  (HasSingletonSeparators.sepOfAdj_mem_inter h hadj).1

/-- The edge separator `HasSingletonSeparators.sepOfAdj h hadj` belongs to `bag j`. -/
@[simp]
theorem HasSingletonSeparators.sepOfAdj_mem_right (h : HasSingletonSeparators T bag)
    {i j : I} (hadj : T.Adj i j) :
    HasSingletonSeparators.sepOfAdj h hadj ∈ bag j :=
  (HasSingletonSeparators.sepOfAdj_mem_inter h hadj).2

/-- Any common vertex of adjacent bags `bag i` and `bag j` equals
`HasSingletonSeparators.sepOfAdj h hadj`. -/
theorem HasSingletonSeparators.sepOfAdj_eq_of_mem (h : HasSingletonSeparators T bag)
    {i j : I} (hadj : T.Adj i j) {v : V} (hvi : v ∈ bag i) (hvj : v ∈ bag j) :
    HasSingletonSeparators.sepOfAdj h hadj = v :=
  ((Classical.choose_spec (h hadj)).2 v ⟨hvi, hvj⟩).symm

/-- `HasSingletonSeparators.sepOfAdj` is symmetric in the two endpoints of the tree edge. -/
theorem HasSingletonSeparators.sepOfAdj_symm (h : HasSingletonSeparators T bag)
    {i j : I} (hadj : T.Adj i j) :
    HasSingletonSeparators.sepOfAdj h hadj.symm = HasSingletonSeparators.sepOfAdj h hadj :=
  HasSingletonSeparators.sepOfAdj_eq_of_mem h hadj.symm
    (HasSingletonSeparators.sepOfAdj_mem_right h hadj)
    (HasSingletonSeparators.sepOfAdj_mem_left h hadj)

/-- Every edge in `T.edgeSet` determines a unique vertex belonging to both endpoint bags. -/
theorem HasSingletonSeparators.existsUnique_mem_of_edgeSet (h : HasSingletonSeparators T bag)
    {e : Sym2 I} (he : e ∈ T.edgeSet) : ∃! v : V, ∀ i ∈ e, v ∈ bag i := by
  induction e using Sym2.ind with | _ i j =>
  obtain ⟨v, hv, huniq⟩ := h ((T.mem_edgeSet).mp he)
  refine ⟨v, fun k hk ↦ ?_, fun w hw ↦ huniq w ⟨hw i (by simp), hw j (by simp)⟩⟩
  rcases Sym2.mem_iff.mp hk with rfl | rfl
  · exact hv.1
  · exact hv.2

/-- The unique vertex separator attached to an undirected tree edge `e : T.edgeSet`. -/
@[expose]
noncomputable def HasSingletonSeparators.sepOfEdge (h : HasSingletonSeparators T bag)
    (e : T.edgeSet) : V :=
  Classical.choose (HasSingletonSeparators.existsUnique_mem_of_edgeSet h e.2)

/-- Definitional expansion of `HasSingletonSeparators.sepOfEdge`. -/
theorem HasSingletonSeparators.sepOfEdge_def (h : HasSingletonSeparators T bag) (e : T.edgeSet) :
    HasSingletonSeparators.sepOfEdge h e =
      Classical.choose (HasSingletonSeparators.existsUnique_mem_of_edgeSet h e.2) := rfl

/-- The undirected edge separator `HasSingletonSeparators.sepOfEdge h e` belongs to every
endpoint bag of `e`. -/
@[simp]
theorem HasSingletonSeparators.sepOfEdge_mem_bag (h : HasSingletonSeparators T bag)
    (e : T.edgeSet) {i : I} (hi : i ∈ (e : Sym2 I)) :
    HasSingletonSeparators.sepOfEdge h e ∈ bag i :=
  (Classical.choose_spec (HasSingletonSeparators.existsUnique_mem_of_edgeSet h e.2)).1 i hi

/-- Any vertex belonging to both endpoint bags of `e : T.edgeSet` equals
`HasSingletonSeparators.sepOfEdge h e`. -/
theorem HasSingletonSeparators.sepOfEdge_eq_of_mem (h : HasSingletonSeparators T bag)
    {e : T.edgeSet} {v : V} (hv : ∀ i ∈ (e : Sym2 I), v ∈ bag i) :
    HasSingletonSeparators.sepOfEdge h e = v :=
  ((Classical.choose_spec (HasSingletonSeparators.existsUnique_mem_of_edgeSet h e.2)).2 v hv).symm

/-- Characterization of `HasSingletonSeparators.sepOfEdge h e = v` as membership in every
endpoint bag of `e`. -/
theorem HasSingletonSeparators.sepOfEdge_eq_iff (h : HasSingletonSeparators T bag)
    {e : T.edgeSet} {v : V} :
    HasSingletonSeparators.sepOfEdge h e = v ↔ ∀ i ∈ (e : Sym2 I), v ∈ bag i :=
  ⟨fun heq _ hi ↦ heq ▸ HasSingletonSeparators.sepOfEdge_mem_bag h e hi,
    HasSingletonSeparators.sepOfEdge_eq_of_mem h⟩

/-- Evaluation of `HasSingletonSeparators.sepOfEdge` on the unordered pair `s(i, j)` for
`T.Adj i j`. -/
@[simp, grind =]
theorem HasSingletonSeparators.sepOfEdge_mk_adj (h : HasSingletonSeparators T bag)
    {i j : I} (hadj : T.Adj i j) :
    HasSingletonSeparators.sepOfEdge h ⟨s(i, j), T.mem_edgeSet.mpr hadj⟩ =
      HasSingletonSeparators.sepOfAdj h hadj := by
  refine HasSingletonSeparators.sepOfEdge_eq_of_mem h fun k hk ↦ ?_
  rcases Sym2.mem_iff.mp hk with rfl | rfl
  · exact HasSingletonSeparators.sepOfAdj_mem_left h hadj
  · exact HasSingletonSeparators.sepOfAdj_mem_right h hadj

private lemma walk_exists_adj_mem_notMem {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x y : W, x ∈ p.support ∧ H.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, y, hxp, hxy, hxS, hyS⟩ := ih hv hb
      exact ⟨x, y, List.mem_cons_of_mem _ hxp, hxy, hxS, hyS⟩
    · exact ⟨u, v, Walk.start_mem_support _, hadj, ha, hv⟩

private lemma eq_of_adj_sector_notMem (hT : T.IsTree) {i j x y : I}
    (hij : T.Adj i j) (hxy : T.Adj x y) (hx : x ∈ hT.sector i j) (hy : y ∉ hT.sector i j) :
    x = j ∧ y = i := by
  have hchild_ij : hT.IsChild i i j := ⟨hij, hT.isAncestor_root i j⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := i)).mp hxy with hchild | hpar
  · exact (hy (hT.isAncestor_trans hx hchild.isAncestor)).elim
  · have hxi : x ≠ i := fun heq ↦ hT.notMem_sector_of_isChild hchild_ij (heq ▸ hx)
    have hparent : hT.treeParent i x = y := hT.isAncestor_treeParent_of_isChild hpar
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxi).mp hx with rfl | hanc
    · exact ⟨rfl, hpar.unique_parent hchild_ij⟩
    · exact (hy (hparent ▸ hanc)).elim

private lemma mem_inter_of_sector_notMem_sector (hTD : G.IsTreeDecomposition T bag)
    {i j a b : I} (hij : T.Adj i j) (ha : a ∈ hTD.isTree.sector i j)
    (hb : b ∉ hTD.isTree.sector i j) {z : V} (hza : z ∈ bag a) (hzb : z ∈ bag b) :
    z ∈ bag i ∩ bag j := by
  obtain ⟨p⟩ := hTD.preconnected_fiber z ⟨a, hza⟩ ⟨b, hzb⟩
  obtain ⟨x, y, -, hxy, hxS, hyS⟩ :=
    walk_exists_adj_mem_notMem (S := {t : {t : I | z ∈ bag t} | t.1 ∈ hTD.isTree.sector i j})
      p ha hb
  obtain ⟨hxj, hyi⟩ := eq_of_adj_sector_notMem hTD.isTree hij hxy hxS hyS
  exact ⟨hyi ▸ y.2, hxj ▸ x.2⟩

/-- In a tree decomposition `(T, bag)`, if `a ∈ sector i j` and `b ∉ sector i j` across an edge
`T.Adj i j`, then every walk between `x ∈ bag a` and `y ∈ bag b` visits `bag i ∩ bag j`. -/
theorem IsTreeDecomposition.exists_mem_inter_of_adj_of_walk (hTD : G.IsTreeDecomposition T bag)
    {i j a b : I} (hij : T.Adj i j) (ha : a ∈ hTD.isTree.sector i j)
    (hb : b ∉ hTD.isTree.sector i j) {x y : V} (hx : x ∈ bag a) (hy : y ∈ bag b)
    (q : G.Walk x y) :
    ∃ z ∈ q.support, z ∈ bag i ∩ bag j := by
  let A : Set I := hTD.isTree.sector i j
  let U : Set V := ⋃ t ∈ A, bag t
  by_cases hyU : y ∈ U
  · obtain ⟨a', ha'A, hya'⟩ := Set.mem_iUnion₂.mp hyU
    exact ⟨y, q.end_mem_support, mem_inter_of_sector_notMem_sector hTD hij ha'A hb hya' hy⟩
  · obtain ⟨u, v, huq, huv, huU, hvU⟩ := walk_exists_adj_mem_notMem q (Set.mem_biUnion ha hx) hyU
    obtain ⟨t, hut, hvt⟩ := hTD.exists_bag_of_adj huv
    obtain ⟨a', ha'A, hua'⟩ := Set.mem_iUnion₂.mp huU
    exact ⟨u, huq, mem_inter_of_sector_notMem_sector hTD hij ha'A
      (fun ht ↦ hvU (Set.mem_biUnion ht hvt)) hua' hut⟩

/-- Under `HasSingletonSeparators`, any walk between bags on opposite sides of a tree edge
`T.Adj i j` contains `HasSingletonSeparators.sepOfAdj hsing hij` in its support. -/
theorem HasSingletonSeparators.sepOfAdj_mem_support_of_walk (hsing : HasSingletonSeparators T bag)
    (hTD : G.IsTreeDecomposition T bag) {i j a b : I} (hij : T.Adj i j)
    (ha : a ∈ hTD.isTree.sector i j) (hb : b ∉ hTD.isTree.sector i j)
    {x y : V} (hx : x ∈ bag a) (hy : y ∈ bag b) (q : G.Walk x y) :
    HasSingletonSeparators.sepOfAdj hsing hij ∈ q.support := by
  obtain ⟨z, hzq, hzint⟩ :=
    IsTreeDecomposition.exists_mem_inter_of_adj_of_walk hTD hij ha hb hx hy q
  rwa [HasSingletonSeparators.sepOfAdj_eq_of_mem hsing hij hzint.1 hzint.2]

/-- In a finite junction tree with singleton edge separators, each vertex `v : V` separates
precisely `G.cliqueDegree v - 1` tree edges. -/
theorem IsJunctionTree.card_filter_sepOfEdge_eq_cliqueDegree_sub_one
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableRel T.Adj]
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag) (v : V) :
    (Finset.univ.filter fun e : T.edgeSet ↦ HasSingletonSeparators.sepOfEdge hsing e = v).card =
      G.cliqueDegree v - 1 := by
  classical
  let S : Set I := {i : I | v ∈ bag i}
  have hS_tree : (T.induce S).IsTree :=
    ⟨hJT.isTreeDecomposition.connected_fiber v, hJT.isTree.isAcyclic.induce S⟩
  have hS_edges := hS_tree.card_edgeFinset
  have hS_card : Fintype.card S = G.cliqueDegree v := by
    rw [cliqueDegree_def]
    let f : S → {C : Finset V // C ∈ G.maximalCliquesFinset.filter (v ∈ ·)} := fun i ↦
      ⟨(Set.toFinite (bag i.1)).toFinset, Finset.mem_filter.mpr
        ⟨mem_maximalCliquesFinset_iff.mpr
          ((Set.Finite.coe_toFinset _).symm ▸ hJT.bag_maximal_isClique i.1),
          (Set.Finite.mem_toFinset _).mpr i.2⟩⟩
    have hfbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ Subtype.ext (hJT.bag_injective ?_), fun ⟨C, hC⟩ ↦ ?_⟩
      · have hval := congrArg (fun x ↦ (x.1 : Set V)) hij
        simpa [f, Set.Finite.coe_toFinset] using hval
      · obtain ⟨hCmax, hvC⟩ := Finset.mem_filter.mp hC
        obtain ⟨i, hi⟩ :=
          hJT.exists_bag_eq_of_maximal_isClique (mem_maximalCliquesFinset_iff.mp hCmax)
        refine ⟨⟨i, show v ∈ bag i from hi.symm ▸ Finset.mem_coe.mpr hvC⟩,
          Subtype.ext (Finset.coe_injective ?_)⟩
        simp [f, hi]
    rw [Fintype.card_of_bijective hfbij, Fintype.card_coe]
  have hbij_edges :
      (Finset.univ.filter fun e : T.edgeSet ↦ HasSingletonSeparators.sepOfEdge hsing e = v).card =
        (T.induce S).edgeFinset.card := by
    symm
    refine Finset.card_bij
      (fun (e : Sym2 S) he ↦ ⟨Sym2.map Subtype.val e, by
        induction e using Sym2.ind with | _ i j => exact T.mem_edgeSet.mpr (mem_edgeFinset.mp he)⟩)
      (fun e he ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_) (fun e he ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      induction e using Sym2.ind with | _ i j =>
      refine HasSingletonSeparators.sepOfEdge_eq_of_mem hsing fun k hk ↦ ?_
      change k ∈ s(i.1, j.1) at hk
      rcases Sym2.mem_iff.mp hk with rfl | rfl
      · exact i.2
      · exact j.2
    · exact Sym2.map.injective Subtype.coe_injective (congrArg Subtype.val heq)
    · obtain ⟨-, hv⟩ := Finset.mem_filter.mp he
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with | _ i j =>
      refine ⟨s(⟨i, (HasSingletonSeparators.sepOfEdge_eq_iff hsing).mp hv i (by simp)⟩,
        ⟨j, (HasSingletonSeparators.sepOfEdge_eq_iff hsing).mp hv j (by simp)⟩),
        mem_edgeFinset.mpr ((T.induce S).mem_edgeSet.mpr (T.mem_edgeSet.mp he₀)), rfl⟩
  omega

/-- Summing a map over the singleton edge separators of a junction tree equals summing against
`G.cliqueDegree v - 1`. -/
theorem IsJunctionTree.sum_sepOfEdge_eq_sum_cliqueDegree_sub_one
    [Fintype V] [Fintype I] [DecidableRel T.Adj]
    {M : Type*} [AddCommMonoid M]
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag) (φ : V → M) :
    ∑ e : T.edgeSet, φ (HasSingletonSeparators.sepOfEdge hsing e) =
      ∑ v : V, (G.cliqueDegree v - 1) • φ v := by
  classical
  calc
    ∑ e : T.edgeSet, φ (HasSingletonSeparators.sepOfEdge hsing e)
        = ∑ v : V, ∑ e ∈ Finset.univ.filter
            (fun e : T.edgeSet ↦ HasSingletonSeparators.sepOfEdge hsing e = v),
            φ (HasSingletonSeparators.sepOfEdge hsing e) :=
          (Finset.sum_fiberwise (Finset.univ : Finset T.edgeSet)
            (HasSingletonSeparators.sepOfEdge hsing)
            (fun e ↦ φ (HasSingletonSeparators.sepOfEdge hsing e))).symm
    _ = ∑ v : V, (Finset.univ.filter
          fun e : T.edgeSet ↦ HasSingletonSeparators.sepOfEdge hsing e = v).card • φ v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
            Finset.sum_const]
    _ = ∑ v : V, (G.cliqueDegree v - 1) • φ v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [IsJunctionTree.card_filter_sepOfEdge_eq_cliqueDegree_sub_one hJT hsing v]

/-- In a finite nontrivial tree, the clique degree of each vertex equals its graph degree. -/
theorem IsTree.cliqueDegree_eq_degree [Fintype V] [DecidableRel G.Adj] [Nontrivial V]
    (hT : G.IsTree) (v : V) : G.cliqueDegree v = G.degree v := by
  classical
  rw [cliqueDegree_def, ← card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun w _ ↦ ({v, w} : Finset V)) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun C hC ↦ ?_)
  · have hmax : Maximal G.IsClique ({v, w} : Set V) :=
      (IsBlockGraph.isBlock_iff_maximal_isClique (IsTree.isBlockGraph hT)).mp
        (hT.isAcyclic.isBlock_pair ((mem_neighborFinset G v w).mp hw))
    refine Finset.mem_filter.mpr ⟨mem_maximalCliquesFinset_iff.mpr ?_, by simp⟩
    simpa [Finset.coe_insert, Finset.coe_singleton] using hmax
  · have hw₁v : w₁ ≠ v := ((mem_neighborFinset G v w₁).mp hw₁).ne'
    rcases Finset.mem_insert.mp (heq ▸ by simp : w₁ ∈ ({v, w₂} : Finset V)) with rfl | hmem'
    · exact (hw₁v rfl).elim
    · exact Finset.mem_singleton.mp hmem'
  · obtain ⟨hCmax, hvC⟩ := Finset.mem_filter.mp hC
    have hB : G.IsBlock (C : Set V) :=
      (IsBlockGraph.isBlock_iff_maximal_isClique (IsTree.isBlockGraph hT)).mpr
        (mem_maximalCliquesFinset_iff.mp hCmax)
    have hnt : (C : Set V).Nontrivial :=
      hB.nontrivial_of_not_isIsolated hvC (hT.connected.preconnected.not_isIsolated v)
    obtain ⟨x, y, hxy, hCeq⟩ := hT.isAcyclic.exists_adj_pair_of_isBlock hB hnt
    have hCfin : C = {x, y} := Finset.coe_injective (by simpa using hCeq)
    rcases (by simpa using (hCfin ▸ hvC : v ∈ ({x, y} : Finset V))) with rfl | rfl
    · exact ⟨y, (mem_neighborFinset G v y).mpr hxy, hCfin.symm⟩
    · exact ⟨x, (mem_neighborFinset G v x).mpr hxy.symm, by rw [hCfin, Finset.pair_comm]⟩

/-- In any junction tree of a finite nontrivial tree `G`, summing a vertex function over all
singleton edge separators equals `∑ v, (G.degree v - 1) • φ v`. -/
theorem IsTree.sum_sepOfEdge_eq_sum_degree_sub_one
    [Fintype V] [DecidableRel G.Adj] [Nontrivial V] [Fintype I] [DecidableRel T.Adj]
    {M : Type*} [AddCommMonoid M]
    (hG : G.IsTree) (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    (φ : V → M) :
    ∑ e : T.edgeSet, φ (HasSingletonSeparators.sepOfEdge hsing e) =
      ∑ v : V, (G.degree v - 1) • φ v := by
  rw [IsJunctionTree.sum_sepOfEdge_eq_sum_cliqueDegree_sub_one hJT hsing φ]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [IsTree.cliqueDegree_eq_degree hG v]

private lemma sum_degree_smul_eq_sum_edge_lift [Fintype V] [DecidableRel G.Adj]
    {M : Type*} [AddCommMonoid M] (φ : V → M) :
    ∑ v : V, G.degree v • φ v =
      ∑ e : G.edgeSet, Sym2.lift ⟨fun u v ↦ φ u + φ v, fun _ _ ↦ add_comm _ _⟩ e.1 := by
  classical
  have h1 : ∑ d : G.Dart, φ d.fst = ∑ v : V, G.degree v • φ v := by
    calc ∑ d : G.Dart, φ d.fst
        = ∑ v : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), φ d.fst :=
          (Finset.sum_fiberwise (Finset.univ : Finset G.Dart) (fun d : G.Dart ↦ d.fst)
            (fun d : G.Dart ↦ φ d.fst)).symm
      _ = ∑ v : V, G.degree v • φ v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2],
            Finset.sum_const, G.dart_fst_fiber_card_eq_degree v]
  let edgeOf : G.Dart → G.edgeSet := fun d ↦ ⟨d.edge, d.edge_mem⟩
  have h2 : ∑ d : G.Dart, φ d.fst =
      ∑ e : G.edgeSet, Sym2.lift ⟨fun u v ↦ φ u + φ v, fun _ _ ↦ add_comm _ _⟩ e.1 := by
    calc ∑ d : G.Dart, φ d.fst
        = ∑ e : G.edgeSet, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ edgeOf d = e), φ d.fst :=
          (Finset.sum_fiberwise Finset.univ edgeOf (fun d ↦ φ d.fst)).symm
      _ = ∑ e : G.edgeSet, Sym2.lift ⟨fun u v ↦ φ u + φ v, fun _ _ ↦ add_comm _ _⟩ e.1 := by
          refine Finset.sum_congr rfl fun ⟨e₀, he₀⟩ _ ↦ ?_
          induction e₀ using Sym2.ind with | _ u v =>
          let d₀ : G.Dart := ⟨(u, v), G.mem_edgeSet.mp he₀⟩
          have hfilt : Finset.univ.filter (fun d : G.Dart ↦ edgeOf d = ⟨s(u, v), he₀⟩) =
              {d₀, d₀.symm} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Subtype.ext_iff, edgeOf]
            exact dart_edge_eq_iff d d₀
          rw [hfilt, Finset.sum_pair d₀.symm_ne.symm]
          rfl
  exact h1.symm.trans h2

/-- **Tree gauge identity**: in any junction tree `(T, bag)` of a finite nontrivial tree `G`, the
edge-separator sum plus vertex sum equals the edge-endpoint sum of `G`. -/
theorem IsTree.sum_sepOfEdge_add_sum_eq_sum_edge_lift
    [Fintype V] [DecidableRel G.Adj] [Nontrivial V] [Fintype I] [DecidableRel T.Adj]
    {M : Type*} [AddCommMonoid M]
    (hG : G.IsTree) (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    (φ : V → M) :
    ∑ e : T.edgeSet, φ (HasSingletonSeparators.sepOfEdge hsing e) + ∑ v : V, φ v =
      ∑ e : G.edgeSet, Sym2.lift ⟨fun u v ↦ φ u + φ v, fun _ _ ↦ add_comm _ _⟩ e.1 := by
  rw [IsTree.sum_sepOfEdge_eq_sum_degree_sub_one hG hJT hsing φ, ← Finset.sum_add_distrib]
  have hdeg : ∀ v : V, 1 ≤ G.degree v := fun v ↦
    le_trans hG.minDegree_eq_one_of_nontrivial.ge (G.minDegree_le_degree v)
  calc ∑ v : V, ((G.degree v - 1) • φ v + φ v)
      = ∑ v : V, G.degree v • φ v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        conv_lhs => rhs; rw [← one_smul ℕ (φ v)]
        rw [← add_smul, Nat.sub_add_cancel (hdeg v)]
    _ = ∑ e : G.edgeSet, Sym2.lift ⟨fun u v ↦ φ u + φ v, fun _ _ ↦ add_comm _ _⟩ e.1 :=
        sum_degree_smul_eq_sum_edge_lift φ

/-- Difference form of `PaperLib.SimpleGraph.IsTree.sum_sepOfEdge_add_sum_eq_sum_edge_lift` over an
`AddCommGroup`. -/
theorem IsTree.sum_sepOfEdge_eq_sum_edge_lift_sub
    [Fintype V] [DecidableRel G.Adj] [Nontrivial V] [Fintype I] [DecidableRel T.Adj]
    {M : Type*} [AddCommGroup M]
    (hG : G.IsTree) (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    (φ : V → M) :
    ∑ e : T.edgeSet, φ (HasSingletonSeparators.sepOfEdge hsing e) =
      (∑ e : G.edgeSet, Sym2.lift ⟨fun u v ↦ φ u + φ v, fun _ _ ↦ add_comm _ _⟩ e.1) -
        ∑ v : V, φ v :=
  eq_sub_of_add_eq (IsTree.sum_sepOfEdge_add_sum_eq_sum_edge_lift hG hJT hsing φ)

end EdgeSeparators

section ShortestPathSeparation

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

/-- Along any shortest walk `p` in a simple graph, vertices at indices `k, l ≤ p.length` are
adjacent iff `|k - l| = 1`. -/
theorem Walk.adj_getVert_iff_succ_of_isShortest {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {k l : ℕ} (hk : k ≤ p.length) (hl : l ≤ p.length) :
    G.Adj (p.getVert k) (p.getVert l) ↔ k + 1 = l ∨ l + 1 = k := by
  constructor
  · intro hadj
    wlog hkl : k ≤ l generalizing k l
    · exact (this hl hk hadj.symm (Nat.le_of_not_ge hkl)).symm
    have hne : k ≠ l := fun heq ↦ hadj.ne (by rw [heq])
    let q : G.Walk u v := ((p.take k).concat hadj).append (p.drop l)
    have hle : p.length ≤ q.length := hp ▸ dist_le q
    have hqlen : q.length = k + 1 + (p.length - l) := by
      simp [q, Walk.length_append, Walk.length_concat, Walk.take_length, Walk.drop_length,
        Nat.min_eq_left hk]
    omega
  · rintro (rfl | rfl)
    · exact p.adj_getVert_succ hl
    · exact (p.adj_getVert_succ hk).symm

private lemma mem_support_take_iff_exists_getVert {u v : V} {p : G.Walk u v} {k : ℕ} {z : V} :
    z ∈ (p.take k).support ↔ ∃ t ≤ min k p.length, p.getVert t = z := by
  rw [Walk.mem_support_iff_exists_getVert]
  simp only [Walk.take_length, Walk.take_getVert]
  constructor
  · rintro ⟨t, ht, hle⟩
    exact ⟨t, hle, by rwa [Nat.min_eq_right (hle.trans (Nat.min_le_left _ _))] at ht⟩
  · rintro ⟨t, hle, ht⟩
    exact ⟨t, by rwa [Nat.min_eq_right (hle.trans (Nat.min_le_left _ _))], hle⟩

private lemma mem_support_drop_iff_exists_getVert {u v : V} {p : G.Walk u v} {k : ℕ} {z : V} :
    z ∈ (p.drop k).support ↔ ∃ t ≤ p.length - k, p.getVert (k + t) = z := by
  rw [Walk.mem_support_iff_exists_getVert]
  simp only [Walk.drop_length, Walk.drop_getVert]
  exact ⟨fun ⟨t, ht, hle⟩ ↦ ⟨t, hle, ht⟩, fun ⟨t, hle, ht⟩ ↦ ⟨t, ht, hle⟩⟩

private lemma existsUnique_shortestPath_aux [Finite V] (hG : IsBlockGraph G) :
    ∀ (n : ℕ) {i j : V} (p q : G.Walk i j),
      p.length = n → p.length = G.dist i j → q.length = G.dist i j → p = q
  | 0, _, _, .nil, .nil, _, _, _ => rfl
  | 0, _, _, .nil, .cons _ _, _, hp, hq => by
    rw [← hp, Walk.length_nil, Walk.length_cons] at hq; cases hq
  | 0, _, _, .cons _ _, _, hlen, _, _ => by simp at hlen
  | _ + 1, _, _, .nil, _, hlen, _, _ => by simp at hlen
  | _ + 1, _, _, .cons _ _, .nil, _, hp, hq => by
    rw [← hq, Walk.length_nil, Walk.length_cons] at hp; cases hp
  | n + 1, i, j, .cons (v := u) hpu p₁, .cons (v := u') hqu' q₁, hlen, hp, hq => by
    classical
    have hp_path : (Walk.cons hpu p₁).IsPath := (Walk.cons hpu p₁).isPath_of_length_eq_dist hp
    have hq_path : (Walk.cons hqu' q₁).IsPath := (Walk.cons hqu' q₁).isPath_of_length_eq_dist hq
    have hp₁_len : p₁.length = n := by simp only [Walk.length_cons] at hlen; omega
    have hp₁_dist : p₁.length = G.dist u j := by
      refine le_antisymm ?_ (dist_le p₁)
      have htri := hG.connected.dist_triangle (u := i) (v := u) (w := j)
      rw [← hp, dist_eq_one_iff_adj.mpr hpu, Walk.length_cons] at htri; omega
    have hq₁_dist : q₁.length = G.dist u' j := by
      refine le_antisymm ?_ (dist_le q₁)
      have htri := hG.connected.dist_triangle (u := i) (v := u') (w := j)
      rw [← hq, dist_eq_one_iff_adj.mpr hqu', Walk.length_cons] at htri; omega
    by_cases huu' : u = u'
    · subst huu'; congr 1
      exact existsUnique_shortestPath_aux hG n p₁ q₁ hp₁_len hp₁_dist hq₁_dist
    · exfalso
      let S : Finset ℕ := (Finset.range (p₁.length + 1)).filter (fun k ↦ p₁.getVert k ∈ q₁.support)
      have hSne : S.Nonempty := ⟨p₁.length, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by simp⟩⟩
      let k₀ : ℕ := S.min' hSne
      obtain ⟨hk₀_range, hm_q₁⟩ := Finset.mem_filter.mp (S.min'_mem hSne)
      have hk₀_le : k₀ ≤ p₁.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_range)
      let m : V := p₁.getVert k₀
      have hk₀_pos : 0 < k₀ := by
        by_contra hk0
        have hk0' : k₀ = 0 := by omega
        have hu_q₁ : u ∈ q₁.support := by
          have hm0 : p₁.getVert k₀ ∈ q₁.support := hm_q₁
          simpa [hk0'] using hm0
        have hr_le := dist_le (Walk.cons hpu (q₁.dropUntil u hu_q₁))
        rw [← hq, Walk.length_cons, Walk.length_cons, Walk.length_dropUntil] at hr_le
        have hidx_lt := List.idxOf_lt_length_of_mem hu_q₁
        rw [q₁.length_support] at hidx_lt
        have hidx0 : q₁.support.idxOf u = 0 := by omega
        have hu_eq : u' = u := by
          have := q₁.getVert_support_idxOf hu_q₁
          rwa [hidx0, Walk.getVert_zero] at this
        exact huu' hu_eq.symm
      have hm_p : m ∈ (Walk.cons hpu p₁).support :=
        List.mem_cons_of_mem _ (p₁.getVert_mem_support k₀)
      have hm_q : m ∈ (Walk.cons hqu' q₁).support := List.mem_cons_of_mem _ hm_q₁
      let P : G.Walk i m := (Walk.cons hpu p₁).takeUntil m hm_p
      let Q : G.Walk i m := (Walk.cons hqu' q₁).takeUntil m hm_q
      have hmi : m ≠ i := fun hmi ↦
        ((Walk.cons_isPath_iff hpu p₁).mp hp_path).2 (hmi ▸ p₁.getVert_mem_support k₀)
      have hPQ_ne : P ≠ Q := fun heq ↦ by
        have hsnd : P.snd = Q.snd := congrArg Walk.snd heq
        rw [Walk.snd_takeUntil hmi, Walk.snd_takeUntil hmi] at hsnd
        simp only [Walk.snd_cons] at hsnd
        exact huu' hsnd
      have hP_len : P.length = k₀ + 1 := by
        have h1 := (Walk.cons hpu p₁).getVert_length_takeUntil hm_p
        have h2 : (Walk.cons hpu p₁).getVert (k₀ + 1) = m := rfl
        have hle_len : P.length ≤ p₁.length + 1 := Walk.length_takeUntil_le_length _ hm_p
        exact hp_path.getVert_injOn hle_len (by simp [hk₀_le]) (h1.trans h2.symm)
      have hPQ_disj : P.InternallyDisjoint Q := by
        rw [Walk.internallyDisjoint_def]
        intro x hxP hxQ
        by_cases hxi : x = i
        · exact Or.inl hxi
        · by_cases hxm : x = m
          · exact Or.inr hxm
          · exfalso
            obtain ⟨t, htx, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxP
            have ht_pos : 0 < t := by
              by_contra ht0; have ht0' : t = 0 := by omega
              rw [ht0', Walk.getVert_zero] at htx; exact hxi htx.symm
            have ht_lt : t < P.length := by
              by_contra hge; have hte : t = P.length := by omega
              rw [hte, Walk.getVert_length] at htx; exact hxm htx.symm
            have hget : p₁.getVert (t - 1) = x := by
              have := (Walk.getVert_takeUntil hm_p ht_le).symm.trans htx
              rwa [Walk.getVert_cons p₁ hpu (by omega : t ≠ 0)] at this
            have hx_q := Walk.support_takeUntil_subset_support _ hm_q hxQ
            rw [Walk.support_cons, List.mem_cons] at hx_q
            have := S.min'_le (t - 1) (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hget.symm ▸ hx_q.resolve_left hxi⟩)
            omega
      let c : G.Walk i i := P.append Q.reverse
      have hc : c.IsCycle :=
        hPQ_disj.isCycle_append_reverse (hp_path.takeUntil hm_p) (hq_path.takeUntil hm_q) hPQ_ne
      obtain ⟨B, hB, hcB⟩ := Walk.IsCycle.exists_isBlock_superset_support hc
      have hadj_im : G.Adj i m := hG.isClique_of_isBlock hB (hcB c.start_mem_support)
        (hcB ((Walk.mem_support_append_iff _ _).mpr (Or.inl P.end_mem_support))) hmi.symm
      have hadj_iff := (Walk.adj_getVert_iff_succ_of_isShortest hp
        (k := 0) (l := k₀ + 1) (Nat.zero_le _) (by simp [hk₀_le])).mp
        (by simpa [m] using hadj_im)
      omega

/-- **Geodetic property**: in a finite block graph, there is a unique shortest walk between any
two vertices. -/
theorem IsBlockGraph.existsUnique_shortestPath [Finite V] (hG : IsBlockGraph G) (i j : V) :
    ∃! p : G.Walk i j, p.length = G.dist i j := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist i j
  exact ⟨p, hp, fun q hq ↦ (existsUnique_shortestPath_aux hG p.length p q rfl hp hq).symm⟩

/-- The unique shortest path between `i` and `j` in a finite block graph. -/
@[expose]
noncomputable def IsBlockGraph.shortestPath [Finite V] (hG : IsBlockGraph G) (i j : V) :
    G.Walk i j :=
  Classical.choose (IsBlockGraph.existsUnique_shortestPath hG i j)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsBlockGraph.shortestPath`. -/
theorem IsBlockGraph.shortestPath_def [Finite V] (hG : IsBlockGraph G) (i j : V) :
    IsBlockGraph.shortestPath hG i j =
      Classical.choose (IsBlockGraph.existsUnique_shortestPath hG i j) := rfl

/-- Length of the unique shortest path equals the graph distance `G.dist i j`. -/
@[simp]
theorem IsBlockGraph.shortestPath_length [Finite V] (hG : IsBlockGraph G) (i j : V) :
    (IsBlockGraph.shortestPath hG i j).length = G.dist i j :=
  (Classical.choose_spec (IsBlockGraph.existsUnique_shortestPath hG i j)).1

/-- The unique shortest path `IsBlockGraph.shortestPath hG i j` is a simple path. -/
theorem IsBlockGraph.shortestPath_isPath [Finite V] (hG : IsBlockGraph G) (i j : V) :
    (IsBlockGraph.shortestPath hG i j).IsPath :=
  (IsBlockGraph.shortestPath hG i j).isPath_of_length_eq_dist
    (IsBlockGraph.shortestPath_length hG i j)

/-- Any `i`–`j` walk achieving `G.dist i j` coincides with `IsBlockGraph.shortestPath hG i j`. -/
theorem IsBlockGraph.shortestPath_eq_of_length_eq_dist [Finite V] (hG : IsBlockGraph G)
    {i j : V} {p : G.Walk i j} (hp : p.length = G.dist i j) :
    p = IsBlockGraph.shortestPath hG i j :=
  (Classical.choose_spec (IsBlockGraph.existsUnique_shortestPath hG i j)).2 p hp

/-- The unique shortest walk from `i` to `i` is `Walk.nil`. -/
@[simp]
theorem IsBlockGraph.shortestPath_self [Finite V] (hG : IsBlockGraph G) (i : V) :
    IsBlockGraph.shortestPath hG i i = .nil :=
  (IsBlockGraph.shortestPath_eq_of_length_eq_dist hG (p := .nil) (by simp)).symm

/-- Reversing `IsBlockGraph.shortestPath hG i j` gives `IsBlockGraph.shortestPath hG j i`. -/
theorem IsBlockGraph.shortestPath_reverse [Finite V] (hG : IsBlockGraph G) (i j : V) :
    (IsBlockGraph.shortestPath hG i j).reverse = IsBlockGraph.shortestPath hG j i :=
  IsBlockGraph.shortestPath_eq_of_length_eq_dist hG (by simp [dist_comm])

/-- Splitting `IsBlockGraph.shortestPath hG i j` at any vertex `z` on its support recovers the
concatenation of `IsBlockGraph.shortestPath hG i z` and `IsBlockGraph.shortestPath hG z j`. -/
theorem IsBlockGraph.shortestPath_append_of_mem_support [Finite V] (hG : IsBlockGraph G)
    {i j z : V} (hz : z ∈ (IsBlockGraph.shortestPath hG i j).support) :
    (IsBlockGraph.shortestPath hG i z).append (IsBlockGraph.shortestPath hG z j) =
      IsBlockGraph.shortestPath hG i j := by
  classical
  let p := IsBlockGraph.shortestPath hG i j
  let p₁ := p.takeUntil z hz
  let p₂ := p.dropUntil z hz
  have hlen : p₁.length + p₂.length = G.dist i j := by
    rw [← Walk.length_append, p.take_spec hz]; exact IsBlockGraph.shortestPath_length hG i j
  have h1 : G.dist i z ≤ p₁.length := dist_le p₁
  have h2 : G.dist z j ≤ p₂.length := dist_le p₂
  have htri : G.dist i j ≤ G.dist i z + G.dist z j := hG.connected.dist_triangle
  rw [← IsBlockGraph.shortestPath_eq_of_length_eq_dist hG (p := p₁) (by omega),
    ← IsBlockGraph.shortestPath_eq_of_length_eq_dist hG (p := p₂) (by omega), p.take_spec hz]

private lemma exists_distinct_blocks_of_mem_shortestPath [Finite V] (hG : IsBlockGraph G)
    {i j z : V} (hz : z ∈ (IsBlockGraph.shortestPath hG i j).support) (hzi : z ≠ i)
    (hzj : z ≠ j) :
    ∃ (k : ℕ) (B₁ B₂ : Set V), 0 < k ∧ k < (IsBlockGraph.shortestPath hG i j).length ∧
      (IsBlockGraph.shortestPath hG i j).getVert k = z ∧ G.IsBlock B₁ ∧ G.IsBlock B₂ ∧
        B₁ ≠ B₂ ∧ (IsBlockGraph.shortestPath hG i j).getVert (k - 1) ∈ B₁ ∧ z ∈ B₁ ∧
        z ∈ B₂ ∧ (IsBlockGraph.shortestPath hG i j).getVert (k + 1) ∈ B₂ := by
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hk_pos : 0 < k := by
    by_contra hk0; have hk0' : k = 0 := by omega
    rw [hk0', Walk.getVert_zero] at hk_eq; exact hzi hk_eq.symm
  have hk_lt : k < (IsBlockGraph.shortestPath hG i j).length := by
    by_contra hkge; have hk_end : k = (IsBlockGraph.shortestPath hG i j).length := by omega
    rw [hk_end, Walk.getVert_length] at hk_eq; exact hzj hk_eq.symm
  have hadj_uz : G.Adj ((IsBlockGraph.shortestPath hG i j).getVert (k - 1)) z := by
    rw [← hk_eq, show k = (k - 1) + 1 by omega]
    exact (IsBlockGraph.shortestPath hG i j).adj_getVert_succ (by omega)
  have hadj_zv : G.Adj z ((IsBlockGraph.shortestPath hG i j).getVert (k + 1)) := by
    rw [← hk_eq]; exact (IsBlockGraph.shortestPath hG i j).adj_getVert_succ hk_lt
  have hnadj_uv :
      ¬G.Adj ((IsBlockGraph.shortestPath hG i j).getVert (k - 1))
        ((IsBlockGraph.shortestPath hG i j).getVert (k + 1)) := by
    rw [Walk.adj_getVert_iff_succ_of_isShortest (IsBlockGraph.shortestPath_length hG i j)
      (by omega) (by omega)]
    omega
  obtain ⟨B₁, hB₁, huv₁⟩ := hadj_uz.exists_isBlock_superset_pair
  obtain ⟨B₂, hB₂, huv₂⟩ := hadj_zv.exists_isBlock_superset_pair
  have hne : B₁ ≠ B₂ := fun heq ↦ by
    have hne_uv :
        (IsBlockGraph.shortestPath hG i j).getVert (k - 1) ≠
          (IsBlockGraph.shortestPath hG i j).getVert (k + 1) := by
      intro huv_eq
      have := (IsBlockGraph.shortestPath_isPath hG i j).getVert_injOn
        (show k - 1 ≤ (IsBlockGraph.shortestPath hG i j).length by omega)
        (show k + 1 ≤ (IsBlockGraph.shortestPath hG i j).length by omega) huv_eq
      omega
    exact hnadj_uv (hG.isClique_of_isBlock hB₁ (huv₁ (Set.mem_insert _ _))
      (heq ▸ huv₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hne_uv)
  exact ⟨k, B₁, B₂, hk_pos, hk_lt, hk_eq, hB₁, hB₂, hne,
    huv₁ (Set.mem_insert _ _), huv₁ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    huv₂ (Set.mem_insert _ _), huv₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- Every internal vertex on the unique shortest path in a finite block graph is a cut vertex. -/
theorem IsBlockGraph.isCutVertex_of_mem_shortestPath_of_ne [Finite V] (hG : IsBlockGraph G)
    {i j z : V} (hz : z ∈ (IsBlockGraph.shortestPath hG i j).support) (hzi : z ≠ i)
    (hzj : z ≠ j) :
    G.IsCutVertex z := by
  obtain ⟨_, B₁, B₂, _, _, _, hB₁, hB₂, hne, _, hz₁, hz₂, _⟩ :=
    exists_distinct_blocks_of_mem_shortestPath hG hz hzi hzj
  exact hB₁.isCutVertex_of_ne hB₂ hne hz₁ hz₂

/-- Every vertex on `IsBlockGraph.shortestPath hG i j` in a finite block graph lies on every walk
between `i` and `j`. -/
theorem IsBlockGraph.mem_support_of_mem_shortestPath_of_ne [Finite V] (hG : IsBlockGraph G)
    {i j z : V} (hz : z ∈ (IsBlockGraph.shortestPath hG i j).support) (q : G.Walk i j) :
    z ∈ q.support := by
  by_cases hzi : z = i
  · exact hzi ▸ q.start_mem_support
  · by_cases hzj : z = j
    · exact hzj ▸ q.end_mem_support
    · obtain ⟨k, B₁, B₂, hk_pos, hk_lt, hk_eq, hB₁, hB₂, hne, hu₁, hz₁, hz₂, hv₂⟩ :=
        exists_distinct_blocks_of_mem_shortestPath hG hz hzi hzj
      have hadj_uz : G.Adj ((IsBlockGraph.shortestPath hG i j).getVert (k - 1)) z := by
        rw [← hk_eq, show k = (k - 1) + 1 by omega]
        exact (IsBlockGraph.shortestPath hG i j).adj_getVert_succ (by omega)
      have hv_br := IsBlock.subset_branchComponent_of_mem_of_ne hB₁ hB₂ hne.symm hz₁ hz₂ hv₂
      have hj_br : j ∈ branchComponent G B₁ z := by
        by_contra hj_not
        have hz_tail := (IsBlock.hasNoExternalBypass hB₁).mem_support_of_branchComponent_of_notMem
          hz₁ hv_br hj_not ((IsBlockGraph.shortestPath hG i j).drop (k + 1))
        obtain ⟨t, ht_le, ht_eq⟩ := mem_support_drop_iff_exists_getVert.mp hz_tail
        have := (IsBlockGraph.shortestPath_isPath hG i j).getVert_injOn
          (show k + 1 + t ≤ (IsBlockGraph.shortestPath hG i j).length by omega)
          (show k ≤ (IsBlockGraph.shortestPath hG i j).length by omega) (ht_eq.trans hk_eq.symm)
        omega
      have hi_not : i ∉ branchComponent G B₁ z := by
        intro hi_br
        have hu_not :
            (IsBlockGraph.shortestPath hG i j).getVert (k - 1) ∉ branchComponent G B₁ z :=
          fun hu_br ↦ hadj_uz.ne (mem_of_mem_branchComponent_of_mem hz₁ hu_br hu₁)
        have hz_pref := (IsBlock.hasNoExternalBypass hB₁).mem_support_of_branchComponent_of_notMem
          hz₁ hi_br hu_not ((IsBlockGraph.shortestPath hG i j).take (k - 1))
        obtain ⟨t, ht_le, ht_eq⟩ := mem_support_take_iff_exists_getVert.mp hz_pref
        have ht_lt : t ≤ k - 1 := ht_le.trans (Nat.min_le_left _ _)
        have := (IsBlockGraph.shortestPath_isPath hG i j).getVert_injOn
          (show t ≤ (IsBlockGraph.shortestPath hG i j).length by omega)
          (show k ≤ (IsBlockGraph.shortestPath hG i j).length by omega) (ht_eq.trans hk_eq.symm)
        omega
      simpa [Walk.support_reverse] using
        (IsBlock.hasNoExternalBypass hB₁).mem_support_of_branchComponent_of_notMem
          hz₁ hj_br hi_not q.reverse

private lemma exists_walk_notMem_of_forall_sepOfAdj_ne
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag) :
    ∀ {a b : I} (q : T.Walk a b) {i j z : V},
      i ∈ bag a → j ∈ bag b → z ≠ i → z ≠ j →
      (∀ (u v : I) (hadj : T.Adj u v), s(u, v) ∈ q.edges →
        HasSingletonSeparators.sepOfAdj hsing hadj ≠ z) →
      ∃ r : G.Walk i j, z ∉ r.support
  | a, _, .nil, i, j, z, hi, hj, hzi, hzj, _ => by
    by_cases hij : i = j
    · subst hij; exact ⟨Walk.nil, by simp [hzi]⟩
    · refine ⟨(hJT.bag_isClique a hi hj hij).toWalk, ?_⟩
      simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hzi, hzj⟩
  | a, b, .cons (v := c) hac q', i, j, z, hi, hj, hzi, hzj, havoid => by
    let w := HasSingletonSeparators.sepOfAdj hsing hac
    have hwz : w ≠ z := havoid a c hac (by simp)
    obtain ⟨r₂, hr₂⟩ := exists_walk_notMem_of_forall_sepOfAdj_ne hJT hsing q'
      (HasSingletonSeparators.sepOfAdj_mem_right hsing hac) hj hwz.symm hzj
      fun u v huv he ↦ havoid u v huv (List.mem_cons_of_mem _ he)
    by_cases hiw : i = w
    · subst hiw; exact ⟨r₂, hr₂⟩
    · refine ⟨Walk.cons (hJT.bag_isClique a hi
        (HasSingletonSeparators.sepOfAdj_mem_left hsing hac) hiw) r₂, ?_⟩
      simp only [Walk.support_cons, List.mem_cons, not_or]; exact ⟨hzi, hr₂⟩

/-- In a junction tree with singleton separators of a finite block graph, every internal vertex
`z` of `IsBlockGraph.shortestPath hG i j` separates at least one edge along
`hJT.isTree.uniquePath a b` whenever `i ∈ bag a` and `j ∈ bag b`. -/
theorem IsBlockGraph.exists_edge_sepOfEdge_eq_of_mem_shortestPath [Finite V]
    (hG : IsBlockGraph G) (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    {a b : I} {i j z : V} (hi : i ∈ bag a) (hj : j ∈ bag b)
    (hz : z ∈ (IsBlockGraph.shortestPath hG i j).support) (hzi : z ≠ i) (hzj : z ≠ j) :
    ∃ (u v : I) (hadj : T.Adj u v), s(u, v) ∈ (hJT.isTree.uniquePath a b).edges ∧
      HasSingletonSeparators.sepOfEdge hsing ⟨s(u, v), T.mem_edgeSet.mpr hadj⟩ = z := by
  by_contra hnone; push Not at hnone
  obtain ⟨r, hr⟩ := exists_walk_notMem_of_forall_sepOfAdj_ne hJT hsing
    (hJT.isTree.uniquePath a b) hi hj hzi hzj fun u v hadj hedge ↦ by
      rw [← HasSingletonSeparators.sepOfEdge_mk_adj hsing hadj]; exact hnone u v hadj hedge
  exact hr (IsBlockGraph.mem_support_of_mem_shortestPath_of_ne hG hz r)

/-- Splitting the unique path `hT.uniquePath a b` at its first edge whenever `a ≠ b`. -/
theorem IsTree.uniquePath_eq_cons_uniquePath (hT : T.IsTree) {a b : I} (hab : a ≠ b) :
    hT.uniquePath a b =
      Walk.cons ((hT.uniquePath a b).adj_snd (Walk.not_nil_of_ne hab))
        (hT.uniquePath (hT.uniquePath a b).snd b) := by
  let q := hT.uniquePath a b
  have hnil : ¬q.Nil := Walk.not_nil_of_ne hab
  have htail : q.tail.IsPath := by
    have hcons : (Walk.cons (q.adj_snd hnil) q.tail).IsPath := by
      rw [Walk.cons_tail_eq q hnil]; exact hT.uniquePath_isPath a b
    exact hcons.of_cons
  rw [← hT.uniquePath_eq_of_isPath htail, Walk.cons_tail_eq q hnil]

/-- Along `q = hT.uniquePath a b` in a tree `T`, vertices at index `≤ m` lie outside
`hT.sector (q.getVert m) (q.getVert (m + 1))`, while vertices at index `≥ m + 1` lie inside it. -/
theorem IsTree.uniquePath_getVert_mem_sector (hT : T.IsTree) {a b : I} {m : ℕ}
    (hm : m < (hT.uniquePath a b).length) :
    (∀ s ≤ m, (hT.uniquePath a b).getVert s ∉
        hT.sector ((hT.uniquePath a b).getVert m) ((hT.uniquePath a b).getVert (m + 1))) ∧
      (∀ s, m + 1 ≤ s → s ≤ (hT.uniquePath a b).length →
        (hT.uniquePath a b).getVert s ∈
          hT.sector ((hT.uniquePath a b).getVert m) ((hT.uniquePath a b).getVert (m + 1))) := by
  have hq_path : (hT.uniquePath a b).IsPath := hT.uniquePath_isPath a b
  constructor
  · intro s hs hmem
    let p₁ : T.Walk ((hT.uniquePath a b).getVert s) ((hT.uniquePath a b).getVert m) :=
      (((hT.uniquePath a b).drop s).take (m - s)).copy rfl
        (by rw [Walk.drop_getVert, show s + (m - s) = m by omega])
    have hp₁_path : p₁.IsPath :=
      (Walk.isPath_copy _ _ _).mpr ((hq_path.drop s).take (m - s))
    have huniq := (hT.uniquePath_eq_of_isPath hp₁_path.reverse).symm
    have hv_mem : (hT.uniquePath a b).getVert (m + 1) ∈
        (((hT.uniquePath a b).drop s).take (m - s)).support := by
      have hv_anc : hT.IsAncestor ((hT.uniquePath a b).getVert m)
          ((hT.uniquePath a b).getVert (m + 1)) ((hT.uniquePath a b).getVert s) :=
        hT.mem_sector_iff.mp hmem
      rw [hT.isAncestor_def, huniq, Walk.support_reverse, List.mem_reverse] at hv_anc
      simpa [p₁] using hv_anc
    obtain ⟨t, ht_le, ht_eq⟩ := mem_support_take_iff_exists_getVert.mp hv_mem
    rw [Walk.drop_getVert] at ht_eq
    have ht_le' : t ≤ m - s := ht_le.trans (Nat.min_le_left _ _)
    have := hq_path.getVert_injOn
      (show s + t ≤ (hT.uniquePath a b).length by omega)
      (show m + 1 ≤ (hT.uniquePath a b).length by omega) ht_eq
    omega
  · intro s hms _
    let p₂ : T.Walk ((hT.uniquePath a b).getVert m) ((hT.uniquePath a b).getVert s) :=
      (((hT.uniquePath a b).drop m).take (s - m)).copy rfl
        (by rw [Walk.drop_getVert, show m + (s - m) = s by omega])
    have hp₂_path : p₂.IsPath :=
      (Walk.isPath_copy _ _ _).mpr ((hq_path.drop m).take (s - m))
    have huniq := (hT.uniquePath_eq_of_isPath hp₂_path).symm
    rw [hT.mem_sector_iff, hT.isAncestor_def, huniq]
    have hv_eq : p₂.getVert 1 = (hT.uniquePath a b).getVert (m + 1) := by
      simp [p₂, Walk.take_getVert, Walk.drop_getVert, show min (s - m) 1 = 1 by omega]
    rw [← hv_eq]; exact p₂.getVert_mem_support 1

/-- Given `2 ≤ G.dist i j` in a finite block graph, any junction tree has bags `bag a` and `bag b`
covering the first edge `{i, p.getVert 1}` and last edge `{p.getVert (p.length - 1), j}` of
`p = IsBlockGraph.shortestPath hG i j`. -/
theorem IsBlockGraph.exists_endpoints_mem_bag_of_two_le_dist [Finite V] (hG : IsBlockGraph G)
    (hJT : G.IsJunctionTree T bag) {i j : V} (hij : 2 ≤ G.dist i j) :
    ∃ a b : I, i ∈ bag a ∧ (IsBlockGraph.shortestPath hG i j).getVert 1 ∈ bag a ∧
      (IsBlockGraph.shortestPath hG i j).getVert ((IsBlockGraph.shortestPath hG i j).length - 1) ∈
        bag b ∧ j ∈ bag b := by
  have hlen : 2 ≤ (IsBlockGraph.shortestPath hG i j).length :=
    (IsBlockGraph.shortestPath_length hG i j).symm ▸ hij
  have hadj₁ : G.Adj i ((IsBlockGraph.shortestPath hG i j).getVert 1) := by
    simpa [Walk.getVert_zero] using
      (IsBlockGraph.shortestPath hG i j).adj_getVert_succ (i := 0) (by omega)
  have hadj₂ :
      G.Adj ((IsBlockGraph.shortestPath hG i j).getVert
        ((IsBlockGraph.shortestPath hG i j).length - 1)) j := by
    simpa [Walk.penultimate] using
      (IsBlockGraph.shortestPath hG i j).adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))
  obtain ⟨B₁, hB₁, hsub₁⟩ := hadj₁.exists_isBlock_superset_pair
  obtain ⟨B₂, hB₂, hsub₂⟩ := hadj₂.exists_isBlock_superset_pair
  obtain ⟨a, ha⟩ :=
    hJT.exists_bag_eq_of_maximal_isClique ((IsBlockGraph.isBlock_iff_maximal_isClique hG).mp hB₁)
  obtain ⟨b, hb⟩ :=
    hJT.exists_bag_eq_of_maximal_isClique ((IsBlockGraph.isBlock_iff_maximal_isClique hG).mp hB₂)
  exact ⟨a, b, ha ▸ hsub₁ (Set.mem_insert _ _),
    ha ▸ hsub₁ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    hb ▸ hsub₂ (Set.mem_insert _ _),
    hb ▸ hsub₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

private lemma ne_of_two_le_dist_of_mem_bags (hJT : G.IsJunctionTree T bag)
    {i j : V} (hij : 2 ≤ G.dist i j) {a b : I} (ha : i ∈ bag a) (hb : j ∈ bag b) : a ≠ b := by
  rintro rfl
  have hij_ne : i ≠ j := by rintro rfl; simp at hij
  have hd : G.dist i j = 1 := dist_eq_one_iff_adj.mpr (hJT.bag_isClique a ha hb hij_ne)
  omega

private lemma sep_mem_shortestPath_aux [Finite V] (hG : IsBlockGraph G)
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    {i j : V} (hij : 2 ≤ G.dist i j) {a b : I}
    (ha_i : i ∈ bag a) (ha_1 : (IsBlockGraph.shortestPath hG i j).getVert 1 ∈ bag a)
    (hb_m : (IsBlockGraph.shortestPath hG i j).getVert
      ((IsBlockGraph.shortestPath hG i j).length - 1) ∈ bag b)
    (hb_j : j ∈ bag b) {m : ℕ} (hm : m < (hJT.isTree.uniquePath a b).length) :
    let z := HasSingletonSeparators.sepOfAdj hsing ((hJT.isTree.uniquePath a b).adj_getVert_succ hm)
    z ∈ (IsBlockGraph.shortestPath hG i j).support ∧ z ≠ i ∧ z ≠ j := by
  have hp_path : (IsBlockGraph.shortestPath hG i j).IsPath :=
    IsBlockGraph.shortestPath_isPath hG i j
  have hplen : 2 ≤ (IsBlockGraph.shortestPath hG i j).length :=
    (IsBlockGraph.shortestPath_length hG i j).symm ▸ hij
  have hq_pos : 0 < (hJT.isTree.uniquePath a b).length := Nat.zero_lt_of_lt hm
  obtain ⟨hsec_not, hsec_mem⟩ := IsTree.uniquePath_getVert_mem_sector hJT.isTree hm
  have ha_not : a ∉ hJT.isTree.sector ((hJT.isTree.uniquePath a b).getVert m)
      ((hJT.isTree.uniquePath a b).getVert (m + 1)) := by
    simpa using hsec_not 0 (Nat.zero_le m)
  have hb_mem : b ∈ hJT.isTree.sector ((hJT.isTree.uniquePath a b).getVert m)
      ((hJT.isTree.uniquePath a b).getVert (m + 1)) := by
    simpa using hsec_mem (hJT.isTree.uniquePath a b).length (Nat.succ_le_of_lt hm) le_rfl
  have hz_supp : HasSingletonSeparators.sepOfAdj hsing
      ((hJT.isTree.uniquePath a b).adj_getVert_succ hm) ∈
      (IsBlockGraph.shortestPath hG i j).support := by
    have hz_rev := HasSingletonSeparators.sepOfAdj_mem_support_of_walk hsing hJT.isTreeDecomposition
      ((hJT.isTree.uniquePath a b).adj_getVert_succ hm) hb_mem ha_not hb_j ha_i
      (IsBlockGraph.shortestPath hG i j).reverse
    simpa [Walk.support_reverse] using hz_rev
  have hz_ne_i : HasSingletonSeparators.sepOfAdj hsing
      ((hJT.isTree.uniquePath a b).adj_getVert_succ hm) ≠ i := by
    intro hzi
    have hi_m1 : i ∈ bag ((hJT.isTree.uniquePath a b).getVert (m + 1)) :=
      hzi ▸ HasSingletonSeparators.sepOfAdj_mem_right hsing _
    have hi_1 : i ∈ bag ((hJT.isTree.uniquePath a b).getVert 1) := by
      let q' := (hJT.isTree.uniquePath a b).take (m + 1)
      have h1_eq : q'.getVert 1 = (hJT.isTree.uniquePath a b).getVert 1 := by
        simp [q', Walk.take_getVert]
      exact hJT.isTreeDecomposition.inter_subset_of_mem_path
        ((hJT.isTree.uniquePath_isPath a b).take (m + 1)) (h1_eq ▸ q'.getVert_mem_support 1)
        ⟨by simpa [q'] using ha_i, by simpa [q', Walk.take_getVert] using hi_m1⟩
    have hz0_eq : HasSingletonSeparators.sepOfAdj hsing
        ((hJT.isTree.uniquePath a b).adj_getVert_succ hq_pos) = i :=
      HasSingletonSeparators.sepOfAdj_eq_of_mem hsing _ (by simpa using ha_i) hi_1
    obtain ⟨hsec0_not, hsec0_mem⟩ := IsTree.uniquePath_getVert_mem_sector hJT.isTree hq_pos
    have hi_drop := HasSingletonSeparators.sepOfAdj_mem_support_of_walk hsing
      hJT.isTreeDecomposition
      ((hJT.isTree.uniquePath a b).adj_getVert_succ hq_pos)
      (by simpa using hsec0_mem (hJT.isTree.uniquePath a b).length hq_pos le_rfl)
      (by simpa using hsec0_not 0 (le_refl 0)) hb_j (by simpa using ha_1)
      ((IsBlockGraph.shortestPath hG i j).drop 1).reverse
    rw [hz0_eq, Walk.support_reverse, List.mem_reverse] at hi_drop
    obtain ⟨t, _, ht_eq⟩ := mem_support_drop_iff_exists_getVert.mp hi_drop
    have := hp_path.getVert_injOn
      (show 1 + t ≤ (IsBlockGraph.shortestPath hG i j).length by omega)
      (show 0 ≤ (IsBlockGraph.shortestPath hG i j).length by omega)
      (ht_eq.trans (IsBlockGraph.shortestPath hG i j).getVert_zero.symm)
    omega
  have hz_ne_j : HasSingletonSeparators.sepOfAdj hsing
      ((hJT.isTree.uniquePath a b).adj_getVert_succ hm) ≠ j := by
    intro hzj
    have hj_m : j ∈ bag ((hJT.isTree.uniquePath a b).getVert m) :=
      hzj ▸ HasSingletonSeparators.sepOfAdj_mem_left hsing _
    have hj_last : j ∈ bag ((hJT.isTree.uniquePath a b).getVert
        ((hJT.isTree.uniquePath a b).length - 1)) := by
      let q' := (hJT.isTree.uniquePath a b).drop m
      have hl_eq : q'.getVert ((hJT.isTree.uniquePath a b).length - 1 - m) =
          (hJT.isTree.uniquePath a b).getVert ((hJT.isTree.uniquePath a b).length - 1) := by
        rw [Walk.drop_getVert, show m + ((hJT.isTree.uniquePath a b).length - 1 - m) =
          (hJT.isTree.uniquePath a b).length - 1 by omega]
      exact hJT.isTreeDecomposition.inter_subset_of_mem_path
        ((hJT.isTree.uniquePath_isPath a b).drop m)
        (hl_eq ▸ q'.getVert_mem_support ((hJT.isTree.uniquePath a b).length - 1 - m))
        ⟨by simpa [q', Walk.drop_getVert] using hj_m,
          by simpa [q', Walk.drop_getVert] using hb_j⟩
    have hlast_lt : (hJT.isTree.uniquePath a b).length - 1 <
        (hJT.isTree.uniquePath a b).length := Nat.sub_lt hq_pos one_pos
    have hlen_succ : (hJT.isTree.uniquePath a b).length - 1 + 1 =
        (hJT.isTree.uniquePath a b).length := by omega
    have hzlast_eq : HasSingletonSeparators.sepOfAdj hsing
        ((hJT.isTree.uniquePath a b).adj_getVert_succ hlast_lt) = j :=
      HasSingletonSeparators.sepOfAdj_eq_of_mem hsing _ hj_last (by simp [hlen_succ, hb_j])
    obtain ⟨hsecl_not, hsecl_mem⟩ := IsTree.uniquePath_getVert_mem_sector hJT.isTree hlast_lt
    have hj_take := HasSingletonSeparators.sepOfAdj_mem_support_of_walk hsing
      hJT.isTreeDecomposition
      ((hJT.isTree.uniquePath a b).adj_getVert_succ hlast_lt)
      (by simpa using hsecl_mem (hJT.isTree.uniquePath a b).length (by omega) le_rfl)
      (by simpa using hsecl_not 0 (Nat.zero_le _)) hb_m (by simpa using ha_i)
      ((IsBlockGraph.shortestPath hG i j).take
        ((IsBlockGraph.shortestPath hG i j).length - 1)).reverse
    rw [hzlast_eq, Walk.support_reverse, List.mem_reverse] at hj_take
    obtain ⟨t, ht_le, ht_eq⟩ := mem_support_take_iff_exists_getVert.mp hj_take
    have ht_lt : t ≤ (IsBlockGraph.shortestPath hG i j).length - 1 :=
      ht_le.trans (Nat.min_le_left _ _)
    have := hp_path.getVert_injOn
      (show t ≤ (IsBlockGraph.shortestPath hG i j).length by omega)
      (show (IsBlockGraph.shortestPath hG i j).length ≤
        (IsBlockGraph.shortestPath hG i j).length by omega)
      (ht_eq.trans (IsBlockGraph.shortestPath hG i j).getVert_length.symm)
    omega
  exact ⟨hz_supp, hz_ne_i, hz_ne_j⟩

/-- Along the unique `T`-path `q = hJT.isTree.uniquePath a b` between the first and last edge bags
of `p = IsBlockGraph.shortestPath hG i j` (`2 ≤ G.dist i j`), every edge separator lies strictly
inside `p`, and consecutive edge separators have nondecreasing index along `p` (incrementing by `1`
whenever distinct). -/
theorem IsBlockGraph.sep_mem_shortestPath_and_monotone [Finite V] (hG : IsBlockGraph G)
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    {i j : V} (hij : 2 ≤ G.dist i j) {a b : I}
    (ha_i : i ∈ bag a) (ha_1 : (IsBlockGraph.shortestPath hG i j).getVert 1 ∈ bag a)
    (hb_m : (IsBlockGraph.shortestPath hG i j).getVert
      ((IsBlockGraph.shortestPath hG i j).length - 1) ∈ bag b)
    (hb_j : j ∈ bag b) :
    0 < (hJT.isTree.uniquePath a b).length ∧
      (∀ (m : ℕ) (hm : m < (hJT.isTree.uniquePath a b).length),
        let z := HasSingletonSeparators.sepOfAdj hsing
          ((hJT.isTree.uniquePath a b).adj_getVert_succ hm)
        z ∈ (IsBlockGraph.shortestPath hG i j).support ∧ z ≠ i ∧ z ≠ j) ∧
      (∀ (m : ℕ) (hm : m + 1 < (hJT.isTree.uniquePath a b).length) {k₁ k₂ : ℕ},
        k₁ ≤ (IsBlockGraph.shortestPath hG i j).length →
        k₂ ≤ (IsBlockGraph.shortestPath hG i j).length →
        (IsBlockGraph.shortestPath hG i j).getVert k₁ =
          HasSingletonSeparators.sepOfAdj hsing
            ((hJT.isTree.uniquePath a b).adj_getVert_succ (Nat.lt_of_succ_lt hm)) →
        (IsBlockGraph.shortestPath hG i j).getVert k₂ =
          HasSingletonSeparators.sepOfAdj hsing
            ((hJT.isTree.uniquePath a b).adj_getVert_succ hm) →
        k₁ ≤ k₂ ∧
          (HasSingletonSeparators.sepOfAdj hsing
              ((hJT.isTree.uniquePath a b).adj_getVert_succ (Nat.lt_of_succ_lt hm)) ≠
            HasSingletonSeparators.sepOfAdj hsing
              ((hJT.isTree.uniquePath a b).adj_getVert_succ hm) →
            k₂ = k₁ + 1)) := by
  have hp_path : (IsBlockGraph.shortestPath hG i j).IsPath :=
    IsBlockGraph.shortestPath_isPath hG i j
  have hab : a ≠ b := ne_of_two_le_dist_of_mem_bags hJT hij ha_i hb_j
  have hq_pos : 0 < (hJT.isTree.uniquePath a b).length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hab)
  refine ⟨hq_pos,
    fun m hm ↦ sep_mem_shortestPath_aux hG hJT hsing hij ha_i ha_1 hb_m hb_j hm,
    fun m hm k₁ k₂ hk₁ hk₂ hpk₁ hpk₂ ↦ ?_⟩
  let z₁ := HasSingletonSeparators.sepOfAdj hsing
    ((hJT.isTree.uniquePath a b).adj_getVert_succ (Nat.lt_of_succ_lt hm))
  let z₂ := HasSingletonSeparators.sepOfAdj hsing
    ((hJT.isTree.uniquePath a b).adj_getVert_succ hm)
  obtain ⟨hsec_not, hsec_mem⟩ := IsTree.uniquePath_getVert_mem_sector hJT.isTree hm
  have hz₁_bag : z₁ ∈ bag ((hJT.isTree.uniquePath a b).getVert (m + 1)) :=
    HasSingletonSeparators.sepOfAdj_mem_right hsing _
  have hz₂_drop := HasSingletonSeparators.sepOfAdj_mem_support_of_walk hsing hJT.isTreeDecomposition
    ((hJT.isTree.uniquePath a b).adj_getVert_succ hm)
    (by simpa using hsec_mem (hJT.isTree.uniquePath a b).length (Nat.succ_le_of_lt hm) le_rfl)
    (hsec_not (m + 1) (le_refl _)) hb_j hz₁_bag
    (((IsBlockGraph.shortestPath hG i j).drop k₁).copy hpk₁ rfl).reverse
  rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz₂_drop
  obtain ⟨t, ht_le, ht_eq⟩ := mem_support_drop_iff_exists_getVert.mp hz₂_drop
  have hkeq : k₁ + t = k₂ :=
    hp_path.getVert_injOn
      (show k₁ + t ≤ (IsBlockGraph.shortestPath hG i j).length by omega)
      (show k₂ ≤ (IsBlockGraph.shortestPath hG i j).length by omega) (ht_eq.trans hpk₂.symm)
  refine ⟨by omega, fun hne ↦ ?_⟩
  have hadj_z : G.Adj z₁ z₂ := hJT.bag_isClique ((hJT.isTree.uniquePath a b).getVert (m + 1))
    hz₁_bag (HasSingletonSeparators.sepOfAdj_mem_left hsing _) hne
  have hadj_iff := (Walk.adj_getVert_iff_succ_of_isShortest
    (IsBlockGraph.shortestPath_length hG i j) hk₁ hk₂).mp (hpk₁ ▸ hpk₂ ▸ hadj_z)
  omega

/-- Under the hypotheses of `sep_mem_shortestPath_and_monotone`, the first and last edge
separators on `hJT.isTree.uniquePath a b` equal `(IsBlockGraph.shortestPath hG i j).getVert 1` and
`(IsBlockGraph.shortestPath hG i j).getVert ((IsBlockGraph.shortestPath hG i j).length - 1)`. -/
theorem IsBlockGraph.sep_first_last_of_uniquePath [Finite V] (hG : IsBlockGraph G)
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    {i j : V} (hij : 2 ≤ G.dist i j) {a b : I}
    (ha_i : i ∈ bag a) (ha_1 : (IsBlockGraph.shortestPath hG i j).getVert 1 ∈ bag a)
    (hb_m : (IsBlockGraph.shortestPath hG i j).getVert
      ((IsBlockGraph.shortestPath hG i j).length - 1) ∈ bag b)
    (hb_j : j ∈ bag b) :
    ∃ hpos : 0 < (hJT.isTree.uniquePath a b).length,
      HasSingletonSeparators.sepOfAdj hsing ((hJT.isTree.uniquePath a b).adj_getVert_succ hpos) =
          (IsBlockGraph.shortestPath hG i j).getVert 1 ∧
        HasSingletonSeparators.sepOfAdj hsing ((hJT.isTree.uniquePath a b).adj_getVert_succ
            (Nat.sub_lt hpos one_pos)) =
          (IsBlockGraph.shortestPath hG i j).getVert
            ((IsBlockGraph.shortestPath hG i j).length - 1) := by
  obtain ⟨hpos, hsupp, -⟩ :=
    IsBlockGraph.sep_mem_shortestPath_and_monotone hG hJT hsing hij ha_i ha_1 hb_m hb_j
  refine ⟨hpos, ?_, ?_⟩
  · obtain ⟨hz_mem, hz_nei, -⟩ := hsupp 0 hpos
    obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_mem
    have hadj : G.Adj ((IsBlockGraph.shortestPath hG i j).getVert 0)
        ((IsBlockGraph.shortestPath hG i j).getVert k) := by
      rw [Walk.getVert_zero, hk_eq]
      exact hJT.bag_isClique a (by simpa using ha_i) (by simp) hz_nei.symm
    have := (Walk.adj_getVert_iff_succ_of_isShortest (IsBlockGraph.shortestPath_length hG i j)
      (Nat.zero_le _) hk_le).mp hadj
    have hk1 : k = 1 := by omega
    rw [← hk_eq, hk1]
  · have hlast := Nat.sub_lt hpos one_pos
    obtain ⟨hz_mem, -, hz_nej⟩ := hsupp ((hJT.isTree.uniquePath a b).length - 1) hlast
    obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_mem
    have hsucc : (hJT.isTree.uniquePath a b).length - 1 + 1 =
        (hJT.isTree.uniquePath a b).length := by omega
    have hadj : G.Adj ((IsBlockGraph.shortestPath hG i j).getVert k)
        ((IsBlockGraph.shortestPath hG i j).getVert (IsBlockGraph.shortestPath hG i j).length) := by
      rw [Walk.getVert_length, hk_eq]
      exact hJT.bag_isClique b (by simp [hsucc]) hb_j hz_nej
    have := (Walk.adj_getVert_iff_succ_of_isShortest (IsBlockGraph.shortestPath_length hG i j)
      hk_le le_rfl).mp hadj
    have hkm : k = (IsBlockGraph.shortestPath hG i j).length - 1 := by omega
    rw [← hk_eq, hkm]

private lemma idxOf_le_length_of_mem_support {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {u v z : W} {p : H.Walk u v} (hz : z ∈ p.support) : p.support.idxOf z ≤ p.length := by
  have hlt := List.idxOf_lt_length_of_mem hz; rw [Walk.length_support] at hlt; omega

/-- Index monotonicity (`List.idxOf`) along `IsBlockGraph.shortestPath hG i j` for consecutive edge
separators along `hJT.isTree.uniquePath a b`. -/
theorem IsBlockGraph.idxOf_sep_le_of_uniquePath [Finite V] [DecidableEq V] (hG : IsBlockGraph G)
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    {i j : V} (hij : 2 ≤ G.dist i j) {a b : I}
    (ha_i : i ∈ bag a) (ha_1 : (IsBlockGraph.shortestPath hG i j).getVert 1 ∈ bag a)
    (hb_m : (IsBlockGraph.shortestPath hG i j).getVert
      ((IsBlockGraph.shortestPath hG i j).length - 1) ∈ bag b)
    (hb_j : j ∈ bag b) {m : ℕ} (hm : m + 1 < (hJT.isTree.uniquePath a b).length) :
    (IsBlockGraph.shortestPath hG i j).support.idxOf
        (HasSingletonSeparators.sepOfAdj hsing
          ((hJT.isTree.uniquePath a b).adj_getVert_succ (Nat.lt_of_succ_lt hm))) ≤
      (IsBlockGraph.shortestPath hG i j).support.idxOf
        (HasSingletonSeparators.sepOfAdj hsing
          ((hJT.isTree.uniquePath a b).adj_getVert_succ hm)) := by
  obtain ⟨-, hsupp, hmono⟩ :=
    IsBlockGraph.sep_mem_shortestPath_and_monotone hG hJT hsing hij ha_i ha_1 hb_m hb_j
  have hm₁ := (hsupp m (Nat.lt_of_succ_lt hm)).1
  have hm₂ := (hsupp (m + 1) hm).1
  exact (hmono m hm (idxOf_le_length_of_mem_support hm₁) (idxOf_le_length_of_mem_support hm₂)
    ((IsBlockGraph.shortestPath hG i j).getVert_support_idxOf hm₁)
    ((IsBlockGraph.shortestPath hG i j).getVert_support_idxOf hm₂)).1

/-- Adjacent distinct edge separators along `hJT.isTree.uniquePath a b` correspond to consecutive
vertices of `IsBlockGraph.shortestPath hG i j`. -/
theorem IsBlockGraph.idxOf_sep_eq_add_one_of_ne [Finite V] [DecidableEq V] (hG : IsBlockGraph G)
    (hJT : G.IsJunctionTree T bag) (hsing : HasSingletonSeparators T bag)
    {i j : V} (hij : 2 ≤ G.dist i j) {a b : I}
    (ha_i : i ∈ bag a) (ha_1 : (IsBlockGraph.shortestPath hG i j).getVert 1 ∈ bag a)
    (hb_m : (IsBlockGraph.shortestPath hG i j).getVert
      ((IsBlockGraph.shortestPath hG i j).length - 1) ∈ bag b)
    (hb_j : j ∈ bag b) {m : ℕ} (hm : m + 1 < (hJT.isTree.uniquePath a b).length)
    (hne : HasSingletonSeparators.sepOfAdj hsing
        ((hJT.isTree.uniquePath a b).adj_getVert_succ (Nat.lt_of_succ_lt hm)) ≠
      HasSingletonSeparators.sepOfAdj hsing ((hJT.isTree.uniquePath a b).adj_getVert_succ hm)) :
    (IsBlockGraph.shortestPath hG i j).support.idxOf
        (HasSingletonSeparators.sepOfAdj hsing ((hJT.isTree.uniquePath a b).adj_getVert_succ hm)) =
      (IsBlockGraph.shortestPath hG i j).support.idxOf
          (HasSingletonSeparators.sepOfAdj hsing
            ((hJT.isTree.uniquePath a b).adj_getVert_succ (Nat.lt_of_succ_lt hm))) +
        1 := by
  obtain ⟨-, hsupp, hmono⟩ :=
    IsBlockGraph.sep_mem_shortestPath_and_monotone hG hJT hsing hij ha_i ha_1 hb_m hb_j
  have hm₁ := (hsupp m (Nat.lt_of_succ_lt hm)).1
  have hm₂ := (hsupp (m + 1) hm).1
  exact (hmono m hm (idxOf_le_length_of_mem_support hm₁) (idxOf_le_length_of_mem_support hm₂)
    ((IsBlockGraph.shortestPath hG i j).getVert_support_idxOf hm₁)
    ((IsBlockGraph.shortestPath hG i j).getVert_support_idxOf hm₂)).2 hne

end ShortestPathSeparation

section Witnesses

/-- Explicit singleton-separator junction tree `(pathGraph 2, bag)` for `twoTriangleCactus`, with
shared cut vertex `Sum.inl 0` as the unique edge separator. -/
theorem exists_isJunctionTree_twoTriangleCactus :
    ∃ (T : SimpleGraph (Fin 2)) (bag : Fin 2 → Set (Fin 3 ⊕ Fin 2))
      (hsing : HasSingletonSeparators T bag),
      twoTriangleCactus.IsJunctionTree T bag ∧
        ∃ hadj : T.Adj 0 1, HasSingletonSeparators.sepOfAdj hsing hadj = Sum.inl 0 := by
  let bag : Fin 2 → Set (Fin 3 ⊕ Fin 2) := fun
    | 0 => Sum.inl '' Set.univ
    | 1 => attachRightSet (0 : Fin 3) (Fin 2)
  have hmax0 : Maximal twoTriangleCactus.IsClique (bag 0) :=
    (IsBlockGraph.isBlock_iff_maximal_isClique isBlockGraph_twoTriangleCactus).mp (by
      rw [twoTriangleCactus_def,
        isBlock_attachGraph_iff connected_cycleGraph_three
          (connected_induce_attachTriangle (cycleGraph 3) 0)
          (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0)]
      exact Or.inr ⟨Set.univ, isBlock_cycleGraph_three_iff.mpr rfl, rfl⟩)
  have hmax1 : Maximal twoTriangleCactus.IsClique (bag 1) :=
    (IsBlockGraph.isBlock_iff_maximal_isClique isBlockGraph_twoTriangleCactus).mp (by
      rw [twoTriangleCactus_def,
        isBlock_attachGraph_iff connected_cycleGraph_three
          (connected_induce_attachTriangle (cycleGraph 3) 0)
          (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0)]
      exact Or.inl rfl)
  have hne01 : bag 0 ≠ bag 1 := fun h ↦ by
    have : Sum.inl (1 : Fin 3) ∈ bag 1 := h ▸ ⟨1, Set.mem_univ _, rfl⟩
    simp [bag] at this
  have hTD : twoTriangleCactus.IsTreeDecomposition (pathGraph 2) bag := by
    refine ⟨isTree_pathGraph_add_one 1, ?_, ?_, ?_⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases x with i | _
      · exact ⟨0, i, Set.mem_univ _, rfl⟩
      · exact ⟨1, by simp [bag]⟩
    · intro u v hadj
      rcases u with i | _ <;> rcases v with j | _
      · exact ⟨0, ⟨i, Set.mem_univ _, rfl⟩, ⟨j, Set.mem_univ _, rfl⟩⟩
      · rw [twoTriangleCactus_def, attachGraph_adj_inl_inr] at hadj
        obtain rfl := hadj.1; exact ⟨1, by simp [bag], by simp [bag]⟩
      · rw [twoTriangleCactus_def, attachGraph_adj_inr_inl] at hadj
        obtain rfl := hadj.1; exact ⟨1, by simp [bag], by simp [bag]⟩
      · exact ⟨1, by simp [bag], by simp [bag]⟩
    · rintro (i | w)
      · by_cases hi : i = 0
        · subst hi
          have hset : {k : Fin 2 | Sum.inl 0 ∈ bag k} = Set.univ := by
            ext k; fin_cases k <;> simp [bag]
          rw [hset]
          intro ⟨x, _⟩ ⟨y, _⟩
          have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
          fin_cases x <;> fin_cases y
          · exact .refl _
          · exact Adj.reachable h01
          · exact Adj.reachable h01.symm
          · exact .refl _
        · have hset : {k : Fin 2 | Sum.inl i ∈ bag k} = {0} := by
            ext k; fin_cases k <;> simp [bag, hi]
          rw [hset]; exact Preconnected.of_subsingleton
      · have hset : {k : Fin 2 | Sum.inr w ∈ bag k} = {1} := by
          ext k; fin_cases k <;> simp [bag]
        rw [hset]; exact Preconnected.of_subsingleton
  have hJT : twoTriangleCactus.IsJunctionTree (pathGraph 2) bag := by
    refine ⟨hTD, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (hne01 hij).elim | exact (hne01 hij.symm).elim
    · intro i; fin_cases i; exacts [hmax0, hmax1]
    · intro C hC
      have hBC :=
        (IsBlockGraph.isBlock_iff_maximal_isClique isBlockGraph_twoTriangleCactus).mpr hC
      rw [twoTriangleCactus_def,
        isBlock_attachGraph_iff connected_cycleGraph_three
          (connected_induce_attachTriangle (cycleGraph 3) 0)
          (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0)] at hBC
      rcases hBC with rfl | ⟨B', hB', rfl⟩
      · exact ⟨1, rfl⟩
      · rw [isBlock_cycleGraph_three_iff.mp hB']; exact ⟨0, rfl⟩
  have hsing :=
    IsBlockGraph.hasSingletonSeparators_of_isJunctionTree isBlockGraph_twoTriangleCactus hJT
  have hadj01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  exact ⟨pathGraph 2, bag, hsing, hJT, hadj01,
    HasSingletonSeparators.sepOfAdj_eq_of_mem hsing hadj01 ⟨0, Set.mem_univ _, rfl⟩ (by simp [bag])⟩

/-- Unique shortest path `Sum.inl 1 → Sum.inl 0 → Sum.inr 0` on `twoTriangleCactus`, passing
through the cut-vertex separator `Sum.inl 0`. -/
theorem dist_twoTriangleCactus_inl_inr :
    let hG := isBlockGraph_twoTriangleCactus
    twoTriangleCactus.dist (Sum.inl 1) (Sum.inr 0) = 2 ∧
      Sum.inl 0 ∈ (IsBlockGraph.shortestPath hG (Sum.inl 1) (Sum.inr 0)).support ∧
      twoTriangleCactus.IsCutVertex (Sum.inl 0) := by
  have h10 : twoTriangleCactus.Adj (Sum.inl 1) (Sum.inl 0) := by
    rw [twoTriangleCactus_def, attachGraph_adj_inl_inl, cycleGraph_three_eq_top]; decide
  have h0r : twoTriangleCactus.Adj (Sum.inl 0) (Sum.inr 0) := by
    rw [twoTriangleCactus_def, attachGraph_adj_inl_inr]; simp
  have hn1r : ¬twoTriangleCactus.Adj (Sum.inl 1) (Sum.inr 0) := by
    rw [twoTriangleCactus_def, attachGraph_adj_inl_inr]; simp
  let w : twoTriangleCactus.Walk (Sum.inl 1) (Sum.inr 0) :=
    Walk.cons h10 (Walk.cons h0r Walk.nil)
  have hd : twoTriangleCactus.dist (Sum.inl 1) (Sum.inr 0) = 2 := by
    refine le_antisymm (dist_le w) ?_
    have h1lt := isBlockGraph_twoTriangleCactus.connected.one_lt_dist_of_ne_of_not_adj
      (by simp) hn1r
    omega
  have hw_eq :=
    IsBlockGraph.shortestPath_eq_of_length_eq_dist isBlockGraph_twoTriangleCactus (p := w)
      (by rw [hd]; rfl)
  refine ⟨hd, ?_, (isCutVertex_twoTriangleCactus_iff (Sum.inl 0)).mpr rfl⟩
  rw [← hw_eq]; simp [w]

/-- On `pathGraph 4`, clique degrees equal graph degrees (`1, 2, 2, 1`) and the tree gauge
identity holds for any vertex function `φ : Fin 4 → M`. -/
theorem treeGauge_pathGraph_four {M : Type*} [AddCommMonoid M] (φ : Fin 4 → M) :
    ((pathGraph 4).cliqueDegree 0 = 1 ∧ (pathGraph 4).cliqueDegree 1 = 2 ∧
      (pathGraph 4).cliqueDegree 2 = 2 ∧ (pathGraph 4).cliqueDegree 3 = 1) ∧
      φ 1 + φ 2 + ∑ v : Fin 4, φ v = (φ 0 + φ 1) + (φ 1 + φ 2) + (φ 2 + φ 3) := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  refine ⟨?_, ?_⟩
  · have hd (v : Fin 4) : (pathGraph 4).cliqueDegree v = (pathGraph 4).degree v :=
      IsTree.cliqueDegree_eq_degree hT v
    simp only [hd, degree, neighborFinset_def]
    refine ⟨by decide, by decide, by decide, by decide⟩
  · have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Finset.sum_insert,
      Finset.sum_singleton, or_self, not_false_eq_true, Fin.reduceEq]
    simp only [add_assoc, add_left_comm]

end Witnesses

end PaperLib.SimpleGraph
