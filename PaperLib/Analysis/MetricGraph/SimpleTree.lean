module

public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Topology.GeodesicQuasiIsometry
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Simple Trees as Metric Trees and $\mathbb{R}$-Trees

This module bridges combinatorial simple trees (`SimpleGraph.IsTree`) with metric multigraph trees
(`MetricGraph.IsMetricTree`) and geodesic $\mathbb{R}$-trees (`Metric.IsRealTree`) via the
unit-edge metric realization `SimpleGraph.toUnitMetricGraph`:

1. **Finite simple trees are finite metric trees**: for any tree `T : SimpleGraph V` with finite
   edge set, deleting any single edge separates its endpoints, so a cut-sum parity argument in
   `ZMod 2` yields `T.toUnitMetricGraph.cycleSpace = ⊥` and hence `T.toUnitMetricGraph.IsMetricTree`
   (and for any `MetricGraph` combinatorially isomorphic to it).
2. **Subtree isometric embedding**: in an arbitrary (possibly infinite) tree `T`, every subtree `H`
   preserves combinatorial graph distance (`H.coe.dist u v = T.dist u.1 v.1`) and induces a global
   `Isometry` from `H.coe.toUnitMetricGraph.Point` into `T.toUnitMetricGraph.Point`.
3. **Arbitrary simple trees are $\mathbb{R}$-trees and simply connected**: collecting the at most
   eight endpoint vertices of any four points in `T.toUnitMetricGraph.Point` inside a finite
   subtree hull (`T.subtreeHull`) reduces Gromov $0$-hyperbolicity to the finite metric tree case,
   yielding `Metric.IsGromovHyperbolicWith 0 T.toUnitMetricGraph.Point`, `Metric.IsRealTree`,
   `ContractibleSpace`, `SimplyConnectedSpace`, and `PathConnectedSpace`, together with `CombIso`
   transfers and positive/negative nontrivial witnesses (`hasse ℤ` and `⊤ : SimpleGraph (Fin 3)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SimpleGraph.IsTree.cycleSpace_eq_bot_toUnitMetricGraph`,
  `SimpleGraph.IsTree.isMetricTree_toUnitMetricGraph`,
  `SimpleGraph.IsTree.isMetricTree_of_combIso`.
- `SimpleGraph.Subgraph.IsSubtree.dist_coe_eq`,
  `SimpleGraph.Subgraph.toUnitMetricGraphEdge`, `SimpleGraph.Subgraph.toUnitMetricGraphPoint`,
  `SimpleGraph.Subgraph.toUnitMetricGraphPoint_vertex`,
  `SimpleGraph.Subgraph.toUnitMetricGraphPoint_edgeMap`,
  `SimpleGraph.IsTree.isometry_toUnitMetricGraph_subtree`.
- `SimpleGraph.IsTree.isGromovHyperbolicWith_zero_toUnitMetricGraph`,
  `SimpleGraph.IsTree.isRealTree_toUnitMetricGraph`,
  `SimpleGraph.IsTree.contractibleSpace_toUnitMetricGraph`,
  `SimpleGraph.IsTree.simplyConnectedSpace_toUnitMetricGraph`,
  `SimpleGraph.IsTree.pathConnectedSpace_toUnitMetricGraph`,
  `SimpleGraph.IsTree.isRealTree_of_combIso`,
  `SimpleGraph.IsTree.simplyConnectedSpace_of_combIso`.
- `SimpleGraph.hasse_int_isRealTree_and_simplyConnectedSpace_toUnitMetricGraph`,
  `SimpleGraph.not_isTree_and_not_isRealTree_top_fin_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Finite Simple Trees as Metric Trees -/

section FiniteTrees

/-- In a simple tree `T`, deleting any single edge `e₀` disconnects its endpoints in
`T.toUnitMetricGraph`. -/
private lemma not_reachable_deleteEdges_toUnitMetricGraph {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (e₀ : { p : Sym2 V // p ∈ T.edgeSet }) :
    ¬ (T.deleteEdges {e₀.1}).Reachable
        (T.toUnitMetricGraph.src e₀) (T.toUnitMetricGraph.tgt e₀) := by
  intro hreach
  have hadj : T.Adj (T.toUnitMetricGraph.src e₀) (T.toUnitMetricGraph.tgt e₀) :=
    T.toUnitMetricGraph_adj e₀
  have hs : s(T.toUnitMetricGraph.src e₀, T.toUnitMetricGraph.tgt e₀) = e₀.1 :=
    T.toUnitMetricGraph_endpoints e₀
  obtain ⟨u, p, hp, -⟩ :=
    adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨hadj, hs.symm ▸ hreach⟩
  exact hT.isAcyclic p hp

/-- The binary cycle space of `T.toUnitMetricGraph` vanishes for any simple tree `T` with finite
edge set, proved by summing the incidence boundary over a single-edge cut in `ZMod 2`. -/
theorem IsTree.cycleSpace_eq_bot_toUnitMetricGraph {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) : T.toUnitMetricGraph.cycleSpace = ⊥ := by
  classical
  let G := T.toUnitMetricGraph
  have hfinV : Finite V :=
    (T.isConnected_toUnitMetricGraph_iff.mpr hT.connected).finite_of_finite_edges
  cases nonempty_fintype V
  rw [Submodule.eq_bot_iff]
  intro c hc
  ext e₀
  change c e₀ = 0
  let u₀ := G.src e₀
  let v₀ := G.tgt e₀
  let S : Finset V := Finset.univ.filter fun w ↦ (T.deleteEdges {e₀.1}).Reachable u₀ w
  have hu₀ : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl u₀⟩
  have hv₀ : v₀ ∉ S := fun h ↦
    not_reachable_deleteEdges_toUnitMetricGraph hT e₀ (Finset.mem_filter.mp h).2
  have hsum_zero : ∑ w ∈ S, G.edgeBoundary c w = 0 := by
    have hbd : G.edgeBoundary c = 0 := (G.mem_cycleSpace_iff c).mp hc
    simp [hbd]
  have hedge_cut : ∀ e : { p : Sym2 V // p ∈ T.edgeSet }, e ≠ e₀ →
      (G.src e ∈ S ↔ G.tgt e ∈ S) := by
    intro e hne
    have hadj_del : (T.deleteEdges {e₀.1}).Adj (G.src e) (G.tgt e) := by
      refine deleteEdges_adj.mpr ⟨T.toUnitMetricGraph_adj e, ?_⟩
      rw [T.toUnitMetricGraph_endpoints e]
      exact Subtype.coe_ne_coe.mpr hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hs ↦ hs.trans hadj_del.reachable, fun ht ↦ ht.trans hadj_del.symm.reachable⟩
  have hsum_calc : ∑ w ∈ S, G.edgeBoundary c w = c e₀ := by
    simp_rw [G.edgeBoundary_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ e : { p : Sym2 V // p ∈ T.edgeSet },
        ∑ w ∈ S, ((if G.src e = w then c e else 0) + (if G.tgt e = w then c e else 0)) =
          if e = e₀ then c e₀ else 0 := by
      intro e
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      by_cases he : e = e₀
      · subst he
        have hs : G.src e ∈ S := hu₀
        have ht : G.tgt e ∉ S := hv₀
        simp [hs, ht]
      · simp only [he, ↓reduceIte]
        by_cases hsrc : G.src e ∈ S
        · have htgt : G.tgt e ∈ S := (hedge_cut e he).mp hsrc
          simp [hsrc, htgt, CharTwo.add_self_eq_zero]
        · have htgt : G.tgt e ∉ S := fun ht ↦ hsrc ((hedge_cut e he).mpr ht)
          simp [hsrc, htgt]
    simp_rw [hterm]
    simp
  exact hsum_calc.symm.trans hsum_zero

/-- Any simple tree `T` with finite edge set has a finite metric tree realization
`T.toUnitMetricGraph`. -/
theorem IsTree.isMetricTree_toUnitMetricGraph {V : Type*} {T : SimpleGraph V}
    [Finite T.edgeSet] (hT : T.IsTree) : T.toUnitMetricGraph.IsMetricTree := by
  classical
  cases nonempty_fintype T.edgeSet
  exact (T.toUnitMetricGraph.isMetricTree_iff_cycleSpace_eq_bot).mpr
    ⟨T.isConnected_toUnitMetricGraph_iff.mpr hT.connected, inferInstance,
      hT.cycleSpace_eq_bot_toUnitMetricGraph⟩

/-- Any metric multigraph combinatorially isomorphic to the unit realization of a finite simple
tree is a finite metric tree. -/
theorem IsTree.isMetricTree_of_combIso {V V' BEdge' Ray' : Type*} {T : SimpleGraph V}
    [Finite T.edgeSet] (hT : T.IsTree) {G : MetricGraph V' BEdge' Ray'}
    (φ : G.CombIso T.toUnitMetricGraph) : G.IsMetricTree :=
  φ.isMetricTree_iff.mpr hT.isMetricTree_toUnitMetricGraph

end FiniteTrees

/-! ### 2. Subtree Isometric Embedding -/

section SubtreeIsometry

/-- Inside a tree `T`, every subtree `H` preserves combinatorial graph distance between its
vertices: `H.coe.dist u v = T.dist u.1 v.1`. -/
theorem Subgraph.IsSubtree.dist_coe_eq {V : Type*} {T : SimpleGraph V} {H : T.Subgraph}
    (hH : H.IsSubtree) (hT : T.IsTree) (u v : H.verts) : H.coe.dist u v = T.dist u.1 v.1 := by
  have hlen := congrArg Walk.length (hT.uniquePath_eq_of_isPath
    ((hH.isTree.uniquePath_isPath u v).map H.hom_injective))
  rwa [Walk.length_map, hH.isTree.uniquePath_length_eq_dist,
    hT.uniquePath_length_eq_dist] at hlen

/-- Canonical edge embedding from `H.coe.edgeSet` into `G.edgeSet` for any subgraph `H` of `G`. -/
@[expose] def Subgraph.toUnitMetricGraphEdge {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (e : { p : Sym2 H.verts // p ∈ H.coe.edgeSet }) : { p : Sym2 V // p ∈ G.edgeSet } :=
  ⟨Sym2.map Subtype.val e.1, by
    rw [← H.coe.toUnitMetricGraph_endpoints e, Sym2.map_mk]
    exact G.mem_edgeSet.mpr (H.adj_sub (H.coe.toUnitMetricGraph_adj e))⟩

/-- Definitional unfolding of `Subgraph.toUnitMetricGraphEdge`. -/
lemma Subgraph.toUnitMetricGraphEdge_def {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (e : { p : Sym2 H.verts // p ∈ H.coe.edgeSet }) :
    (H.toUnitMetricGraphEdge e).1 = Sym2.map Subtype.val e.1 := rfl

/-- Underlying unordered pair of `Subgraph.toUnitMetricGraphEdge`. -/
@[simp, grind =]
lemma Subgraph.coe_toUnitMetricGraphEdge {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (e : { p : Sym2 H.verts // p ∈ H.coe.edgeSet }) :
    (H.toUnitMetricGraphEdge e).1 = Sym2.map Subtype.val e.1 := rfl

/-- `Subgraph.toUnitMetricGraphEdge` is injective. -/
theorem Subgraph.toUnitMetricGraphEdge_injective {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) : Function.Injective H.toUnitMetricGraphEdge := by
  intro e₁ e₂ h
  apply Subtype.ext
  exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)

private lemma toUnitMetricGraphEdge_endpoints {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (e : { p : Sym2 H.verts // p ∈ H.coe.edgeSet }) :
    (G.toUnitMetricGraph.src (H.toUnitMetricGraphEdge e) = (H.coe.toUnitMetricGraph.src e).1 ∧
      G.toUnitMetricGraph.tgt (H.toUnitMetricGraphEdge e) = (H.coe.toUnitMetricGraph.tgt e).1) ∨
    (G.toUnitMetricGraph.src (H.toUnitMetricGraphEdge e) = (H.coe.toUnitMetricGraph.tgt e).1 ∧
      G.toUnitMetricGraph.tgt (H.toUnitMetricGraphEdge e) = (H.coe.toUnitMetricGraph.src e).1) := by
  have h1 := G.toUnitMetricGraph_endpoints (H.toUnitMetricGraphEdge e)
  rw [Subgraph.coe_toUnitMetricGraphEdge, ← H.coe.toUnitMetricGraph_endpoints e] at h1
  simpa using Sym2.eq_iff.mp h1

/-- Canonical orientation-aware point inclusion from `H.coe.toUnitMetricGraph.Point` into
`G.toUnitMetricGraph.Point` for any subgraph `H` of `G`. -/
@[expose] noncomputable def Subgraph.toUnitMetricGraphPoint {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) : H.coe.toUnitMetricGraph.Point → G.toUnitMetricGraph.Point
  | .vertex u => .vertex u.1
  | .edge e s => by
    classical
    let e' := H.toUnitMetricGraphEdge e
    exact if G.toUnitMetricGraph.src e' = (H.coe.toUnitMetricGraph.src e).1 ∧
        G.toUnitMetricGraph.tgt e' = (H.coe.toUnitMetricGraph.tgt e).1 then
      .edge e' ⟨s.1, s.2.1, s.2.2⟩
    else .edge e' ⟨1 - s.1, sub_pos.mpr s.2.2, sub_lt_self _ s.2.1⟩
  | .ray r _ => Empty.elim r

/-- Definitional evaluation of `Subgraph.toUnitMetricGraphPoint` on a vertex. -/
@[simp, grind =]
lemma Subgraph.toUnitMetricGraphPoint_vertex {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (u : H.verts) : H.toUnitMetricGraphPoint (.vertex u) = .vertex u.1 := rfl

/-- Definitional unfolding of `Subgraph.toUnitMetricGraphPoint`. -/
lemma Subgraph.toUnitMetricGraphPoint_def {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (x : H.coe.toUnitMetricGraph.Point) :
    H.toUnitMetricGraphPoint x = match x with
      | .vertex u => .vertex u.1
      | .edge e s => by
        classical
        let e' := H.toUnitMetricGraphEdge e
        exact if G.toUnitMetricGraph.src e' = (H.coe.toUnitMetricGraph.src e).1 ∧
            G.toUnitMetricGraph.tgt e' = (H.coe.toUnitMetricGraph.tgt e).1 then
          .edge e' ⟨s.1, s.2.1, s.2.2⟩
        else .edge e' ⟨1 - s.1, sub_pos.mpr s.2.2, sub_lt_self _ s.2.1⟩
      | .ray r _ => Empty.elim r := by
  cases x <;> rfl

/-- Orientation-dependent evaluation of `Subgraph.toUnitMetricGraphPoint` on an interior point
`.edge e s`. -/
lemma Subgraph.toUnitMetricGraphPoint_edge {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    [DecidableEq V] (e : { p : Sym2 H.verts // p ∈ H.coe.edgeSet })
    (s : Set.Ioo (0 : ℝ) (H.coe.toUnitMetricGraph.edgeLen e)) :
    H.toUnitMetricGraphPoint (.edge e s) =
      if G.toUnitMetricGraph.src (H.toUnitMetricGraphEdge e) = (H.coe.toUnitMetricGraph.src e).1 ∧
          G.toUnitMetricGraph.tgt (H.toUnitMetricGraphEdge e) = (H.coe.toUnitMetricGraph.tgt e).1
      then .edge (H.toUnitMetricGraphEdge e) ⟨s.1, s.2.1, s.2.2⟩
      else .edge (H.toUnitMetricGraphEdge e)
        ⟨1 - s.1, sub_pos.mpr s.2.2, sub_lt_self _ s.2.1⟩ := by
  rw [Subgraph.toUnitMetricGraphPoint_def]
  dsimp only
  split_ifs <;> rfl

/-- Orientation-dependent evaluation of `Subgraph.toUnitMetricGraphPoint` on `edgeMap`. -/
lemma Subgraph.toUnitMetricGraphPoint_edgeMap {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    [DecidableEq V] (e : { p : Sym2 H.verts // p ∈ H.coe.edgeSet }) (t : ℝ) :
    H.toUnitMetricGraphPoint (H.coe.toUnitMetricGraph.edgeMap e t) =
      if G.toUnitMetricGraph.src (H.toUnitMetricGraphEdge e) = (H.coe.toUnitMetricGraph.src e).1 ∧
          G.toUnitMetricGraph.tgt (H.toUnitMetricGraphEdge e) = (H.coe.toUnitMetricGraph.tgt e).1
      then G.toUnitMetricGraph.edgeMap (H.toUnitMetricGraphEdge e) t
      else G.toUnitMetricGraph.edgeMap (H.toUnitMetricGraphEdge e) (1 - t) := by
  let e' := H.toUnitMetricGraphEdge e
  split_ifs with hc
  · by_cases ht0 : t ≤ 0
    · rw [H.coe.toUnitMetricGraph.edgeMap_of_le_zero e ht0,
        G.toUnitMetricGraph.edgeMap_of_le_zero e' ht0, H.toUnitMetricGraphPoint_vertex, hc.1]
    · by_cases htl : H.coe.toUnitMetricGraph.edgeLen e ≤ t
      · rw [H.coe.toUnitMetricGraph.edgeMap_of_ge_edgeLen e htl,
          G.toUnitMetricGraph.edgeMap_of_ge_edgeLen e' htl, H.toUnitMetricGraphPoint_vertex, hc.2]
      · have h1 := not_le.mp ht0
        have h2 := not_le.mp htl
        rw [H.coe.toUnitMetricGraph.edgeMap_of_mem_Ioo e ⟨h1, h2⟩,
          G.toUnitMetricGraph.edgeMap_of_mem_Ioo e' ⟨h1, h2⟩,
          H.toUnitMetricGraphPoint_edge]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
  · have hrev := (toUnitMetricGraphEdge_endpoints H e).resolve_left hc
    by_cases ht0 : t ≤ 0
    · rw [H.coe.toUnitMetricGraph.edgeMap_of_le_zero e ht0,
        G.toUnitMetricGraph.edgeMap_of_ge_edgeLen e' (by
          change (1 : ℝ) ≤ 1 - t
          linarith),
        H.toUnitMetricGraphPoint_vertex, hrev.2]
    · by_cases htl : H.coe.toUnitMetricGraph.edgeLen e ≤ t
      · have htl' : (1 : ℝ) ≤ t := htl
        rw [H.coe.toUnitMetricGraph.edgeMap_of_ge_edgeLen e htl,
          G.toUnitMetricGraph.edgeMap_of_le_zero e' (sub_nonpos.mpr htl'),
          H.toUnitMetricGraphPoint_vertex, hrev.1]
      · have h1 := not_le.mp ht0
        have h2 := not_le.mp htl
        have h2' : t < 1 := h2
        rw [H.coe.toUnitMetricGraph.edgeMap_of_mem_Ioo e ⟨h1, h2⟩,
          G.toUnitMetricGraph.edgeMap_of_mem_Ioo e' ⟨sub_pos.mpr h2', sub_lt_self _ h1⟩,
          H.toUnitMetricGraphPoint_edge]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hc

private lemma dist_toUnitMetricGraphPoint_vertex_any {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    [Fact H.coe.Connected] [Fact T.Connected] (u : H.verts)
    (y : H.coe.toUnitMetricGraph.Point) :
    Dist.dist (H.toUnitMetricGraphPoint (.vertex u)) (H.toUnitMetricGraphPoint y) =
      Dist.dist (MetricGraph.Point.vertex u : H.coe.toUnitMetricGraph.Point) y := by
  classical
  cases y with
  | ray r _ => exact Empty.elim r
  | vertex v =>
    simp only [Subgraph.toUnitMetricGraphPoint_vertex, dist_toUnitMetricGraph_vertex_vertex]
    exact_mod_cast (hH.dist_coe_eq hT u v).symm
  | edge e t =>
    rw [Subgraph.toUnitMetricGraphPoint_vertex, H.toUnitMetricGraphPoint_edge]
    split_ifs with hc
    · rw [dist_toUnitMetricGraph_vertex_edge, dist_toUnitMetricGraph_vertex_edge, hc.1, hc.2,
        hH.dist_coe_eq hT, hH.dist_coe_eq hT]
    · have hrev := (toUnitMetricGraphEdge_endpoints H e).resolve_left hc
      rw [dist_toUnitMetricGraph_vertex_edge, dist_toUnitMetricGraph_vertex_edge, hrev.1, hrev.2,
        hH.dist_coe_eq hT, hH.dist_coe_eq hT, sub_sub_cancel, min_comm]

/-- For any subtree `H` of a simple tree `T`, the natural point inclusion
`H.toUnitMetricGraphPoint : H.coe.toUnitMetricGraph.Point → T.toUnitMetricGraph.Point`
is an `Isometry`. -/
theorem IsTree.isometry_toUnitMetricGraph_subtree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {H : T.Subgraph} (hH : H.IsSubtree) :
    let _ : Fact H.coe.Connected := ⟨hH.connected⟩
    let _ : Fact T.Connected := ⟨hT.connected⟩
    Isometry H.toUnitMetricGraphPoint := by
  classical
  let _ : Fact H.coe.Connected := ⟨hH.connected⟩
  let _ : Fact T.Connected := ⟨hT.connected⟩
  refine Isometry.of_dist_eq fun x y ↦ ?_
  cases x with
  | ray r _ => exact Empty.elim r
  | vertex u => exact dist_toUnitMetricGraphPoint_vertex_any hT hH u y
  | edge e₁ s =>
    by_cases hy : y ∈ H.coe.toUnitMetricGraph.openEdgeSet e₁
    · rcases hy with ⟨t, rfl⟩
      have hs1 : H.coe.toUnitMetricGraph.edgeMap e₁ s.1 = .edge e₁ s :=
        H.coe.toUnitMetricGraph.edgeMap_coe_Ioo e₁ s
      have ht1 : H.coe.toUnitMetricGraph.edgeMap e₁ t.1 = .edge e₁ t :=
        H.coe.toUnitMetricGraph.edgeMap_coe_Ioo e₁ t
      have hsI : s.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨s.2.1.le, s.2.2.le⟩
      have htI : t.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2.1.le, t.2.2.le⟩
      rw [← hs1, ← ht1, H.toUnitMetricGraphPoint_edgeMap, H.toUnitMetricGraphPoint_edgeMap]
      rw [dist_toUnitMetricGraph_edgeMap_eq_abs_sub e₁ hsI htI]
      split_ifs
      · exact T.dist_toUnitMetricGraph_edgeMap_eq_abs_sub (H.toUnitMetricGraphEdge e₁) hsI htI
      · have hsI' : 1 - s.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
        have htI' : 1 - t.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [htI.2], by linarith [htI.1]⟩
        rw [T.dist_toUnitMetricGraph_edgeMap_eq_abs_sub (H.toUnitMetricGraphEdge e₁) hsI' htI']
        rw [show (1 - t.1) - (1 - s.1) = -(t.1 - s.1) by ring, abs_neg]
    · have hy' : H.toUnitMetricGraphPoint y ∉
          T.toUnitMetricGraph.openEdgeSet (H.toUnitMetricGraphEdge e₁) := by
        cases y with
        | vertex v =>
          rw [Subgraph.toUnitMetricGraphPoint_vertex]
          exact Set.disjoint_left.mp
            (T.toUnitMetricGraph.disjoint_vertexSet_openEdgeSet _)
            (T.toUnitMetricGraph.vertex_mem_vertexSet v.1)
        | ray r _ => exact Empty.elim r
        | edge e₂ t =>
          have hne : e₂ ≠ e₁ := fun h ↦ hy (h ▸ H.coe.toUnitMetricGraph.edge_mem_openEdgeSet e₂ t)
          have hne' : H.toUnitMetricGraphEdge e₂ ≠ H.toUnitMetricGraphEdge e₁ :=
            H.toUnitMetricGraphEdge_injective.ne hne
          have hmem : H.toUnitMetricGraphPoint (.edge e₂ t) ∈
              T.toUnitMetricGraph.openEdgeSet (H.toUnitMetricGraphEdge e₂) := by
            rw [H.toUnitMetricGraphPoint_edge]
            split_ifs
            · exact T.toUnitMetricGraph.edge_mem_openEdgeSet _ _
            · exact T.toUnitMetricGraph.edge_mem_openEdgeSet _ _
          exact Set.disjoint_left.mp (T.toUnitMetricGraph.disjoint_openEdgeSet hne') hmem
      rw [H.coe.dist_toUnitMetricGraph_edge_of_notMem_openEdgeSet e₁ s hy,
        H.toUnitMetricGraphPoint_edge]
      split_ifs with hc
      · rw [T.dist_toUnitMetricGraph_edge_of_notMem_openEdgeSet (H.toUnitMetricGraphEdge e₁) _ hy',
          hc.1, hc.2, ← H.toUnitMetricGraphPoint_vertex (H.coe.toUnitMetricGraph.src e₁),
          ← H.toUnitMetricGraphPoint_vertex (H.coe.toUnitMetricGraph.tgt e₁),
          dist_toUnitMetricGraphPoint_vertex_any hT hH,
          dist_toUnitMetricGraphPoint_vertex_any hT hH]
      · have hrev := (toUnitMetricGraphEdge_endpoints H e₁).resolve_left hc
        rw [T.dist_toUnitMetricGraph_edge_of_notMem_openEdgeSet (H.toUnitMetricGraphEdge e₁) _ hy',
          hrev.1, hrev.2, sub_sub_cancel,
          ← H.toUnitMetricGraphPoint_vertex (H.coe.toUnitMetricGraph.tgt e₁),
          ← H.toUnitMetricGraphPoint_vertex (H.coe.toUnitMetricGraph.src e₁),
          dist_toUnitMetricGraphPoint_vertex_any hT hH,
          dist_toUnitMetricGraphPoint_vertex_any hT hH, min_comm]

end SubtreeIsometry

/-! ### 3. Arbitrary Simple Trees as $\mathbb{R}$-Trees and Topology -/

section ArbitraryTrees

private noncomputable def pointVerts {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    (p : T.toUnitMetricGraph.Point) : Finset V :=
  match p with
  | .vertex v => {v}
  | .edge e _ => {T.toUnitMetricGraph.src e, T.toUnitMetricGraph.tgt e}
  | .ray r _ => Empty.elim r

private lemma pointVerts_nonempty {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    (p : T.toUnitMetricGraph.Point) : (pointVerts T p).Nonempty := by
  cases p with
  | vertex v => exact ⟨v, Finset.mem_singleton_self v⟩
  | edge e _ => exact ⟨_, Finset.mem_insert_self _ _⟩
  | ray r _ => exact Empty.elim r

private lemma edge_point_eq_of_edge_eq {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : { p : Sym2 V // p ∈ G.edgeSet }} (he : e₁ = e₂)
    (s₁ : Set.Ioo (0 : ℝ) (G.toUnitMetricGraph.edgeLen e₁))
    (s₂ : Set.Ioo (0 : ℝ) (G.toUnitMetricGraph.edgeLen e₂)) (hs : s₁.1 = s₂.1) :
    (MetricGraph.Point.edge e₁ s₁ : G.toUnitMetricGraph.Point) = .edge e₂ s₂ := by
  subst he
  exact congrArg (MetricGraph.Point.edge e₁) (Subtype.ext hs)

private lemma exists_preimage_toUnitMetricGraphPoint {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree) [DecidableEq V]
    (p : T.toUnitMetricGraph.Point) (hp : ∀ v ∈ pointVerts T p, v ∈ H.verts) :
    ∃ p' : H.coe.toUnitMetricGraph.Point, H.toUnitMetricGraphPoint p' = p := by
  classical
  cases p with
  | ray r _ => exact Empty.elim r
  | vertex v =>
    have hv : v ∈ H.verts := hp v (Finset.mem_singleton_self v)
    exact ⟨.vertex ⟨v, hv⟩, rfl⟩
  | edge e t =>
    let u := T.toUnitMetricGraph.src e
    let v := T.toUnitMetricGraph.tgt e
    have hu : u ∈ H.verts := hp u (Finset.mem_insert_self _ _)
    have hv : v ∈ H.verts := hp v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hadjT : T.Adj u v := T.toUnitMetricGraph_adj e
    have hle : hT.pathSubgraph u v ≤ H := hT.pathSubgraph_le_of_isSubtree hH hu hv
    have hadjP : (hT.pathSubgraph u v).Adj u v := by
      rw [← hT.toSubgraph_eq_pathSubgraph (Walk.IsPath.of_adj hadjT), Adj.toSubgraph_toWalk]
      exact (T.subgraphOfAdj_adj hadjT u v).mpr rfl
    have hadjH : H.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hle.2 hadjP
    let eH : { q : Sym2 H.verts // q ∈ H.coe.edgeSet } :=
      ⟨s(⟨u, hu⟩, ⟨v, hv⟩), H.coe.mem_edgeSet.mpr hadjH⟩
    have he' : H.toUnitMetricGraphEdge eH = e := by
      apply Subtype.ext
      rw [Subgraph.coe_toUnitMetricGraphEdge, Sym2.map_mk]
      exact T.toUnitMetricGraph_endpoints e
    have hor := H.coe.toUnitMetricGraph_endpoints eH
    rcases Sym2.eq_iff.mp hor with ⟨hsH, htH⟩ | ⟨hsH, htH⟩
    · refine ⟨.edge eH ⟨t.1, t.2.1, t.2.2⟩, ?_⟩
      rw [H.toUnitMetricGraphPoint_edge]
      split_ifs with hc
      · exact edge_point_eq_of_edge_eq he' _ _ rfl
      · exfalso
        apply hc
        refine ⟨?_, ?_⟩
        · simpa [he', u] using (congrArg Subtype.val hsH).symm
        · simpa [he', v] using (congrArg Subtype.val htH).symm
    · refine ⟨.edge eH ⟨1 - t.1, sub_pos.mpr t.2.2, sub_lt_self _ t.2.1⟩, ?_⟩
      rw [H.toUnitMetricGraphPoint_edge]
      split_ifs with hc
      · exfalso
        have hne : u ≠ v := hadjT.ne
        have hs' : u = v := by
          have hsrc := hc.1
          rw [he', show (H.coe.toUnitMetricGraph.src eH).1 = v
            from congrArg Subtype.val hsH] at hsrc
          exact hsrc
        exact hne hs'
      · exact edge_point_eq_of_edge_eq he' _ _ (by dsimp; ring)

/-- Every (possibly infinite) simple tree `T` has a Gromov $0$-hyperbolic unit-edge realization
`T.toUnitMetricGraph.Point`. -/
theorem IsTree.isGromovHyperbolicWith_zero_toUnitMetricGraph {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) :
    let _ : Fact T.Connected := ⟨hT.connected⟩
    Metric.IsGromovHyperbolicWith 0 T.toUnitMetricGraph.Point := by
  classical
  let _ : Fact T.Connected := ⟨hT.connected⟩
  rw [Metric.isGromovHyperbolicWith_iff_four_point]
  refine ⟨le_rfl, fun w x y z ↦ ?_⟩
  simp only [mul_zero, add_zero]
  let A : Finset V := pointVerts T w ∪ pointVerts T x ∪ pointVerts T y ∪ pointVerts T z
  have hAne : (A : Set V).Nonempty := by
    obtain ⟨v₀, hv₀⟩ := pointVerts_nonempty T w
    exact ⟨v₀, Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hv₀)))⟩
  let H : T.Subgraph := T.subtreeHull (A : Set V)
  have hH : H.IsSubtree := hT.isSubtree_subtreeHull hAne
  have hfinV : Finite H.verts :=
    ((hT.finite_verts_subtreeHull_iff (A : Set V)).mpr A.finite_toSet).to_subtype
  have hfinE : Finite H.coe.edgeSet := inferInstance
  have hHmt : H.coe.toUnitMetricGraph.IsMetricTree := hH.isTree.isMetricTree_toUnitMetricGraph
  let _ : Fact H.coe.Connected := ⟨hH.connected⟩
  have hHrt : Metric.IsRealTree H.coe.toUnitMetricGraph.Point :=
    MetricGraph.isRealTree_of_isMetricTree H.coe.toUnitMetricGraph hHmt
  have hsubA : (A : Set V) ⊆ H.verts := T.subset_verts_subtreeHull (A : Set V)
  obtain ⟨w', hw'⟩ := exists_preimage_toUnitMetricGraphPoint hT hH w fun v hv ↦
    hsubA (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hv))))
  obtain ⟨x', hx'⟩ := exists_preimage_toUnitMetricGraphPoint hT hH x fun v hv ↦
    hsubA (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hv))))
  obtain ⟨y', hy'⟩ := exists_preimage_toUnitMetricGraphPoint hT hH y fun v hv ↦
    hsubA (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
  obtain ⟨z', hz'⟩ := exists_preimage_toUnitMetricGraphPoint hT hH z fun v hv ↦
    hsubA (Finset.mem_coe.mpr (Finset.mem_union_right _ hv))
  have hiso : Isometry H.toUnitMetricGraphPoint := hT.isometry_toUnitMetricGraph_subtree hH
  rw [← hw', ← hx', ← hy', ← hz']
  simpa only [hiso.dist_eq] using @Metric.IsRealTree.four_point_ineq _ _ hHrt w' x' y' z'

/-- Every (possibly infinite) simple tree `T` has an $\mathbb{R}$-tree unit-edge metric graph
realization `T.toUnitMetricGraph.Point`. -/
theorem IsTree.isRealTree_toUnitMetricGraph {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    let _ : Fact T.Connected := ⟨hT.connected⟩
    Metric.IsRealTree T.toUnitMetricGraph.Point :=
  let _ : Fact T.Connected := ⟨hT.connected⟩
  { toIsGeodesicSpace := T.instIsGeodesicSpaceToUnitMetricGraph
    isGromovHyperbolicWith_zero := hT.isGromovHyperbolicWith_zero_toUnitMetricGraph }

/-- The unit-edge metric graph realization of any simple tree `T` is contractible. -/
theorem IsTree.contractibleSpace_toUnitMetricGraph {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) :
    let _ : Fact T.Connected := ⟨hT.connected⟩
    ContractibleSpace T.toUnitMetricGraph.Point :=
  let _ : Fact T.Connected := ⟨hT.connected⟩
  have : Metric.IsRealTree T.toUnitMetricGraph.Point := hT.isRealTree_toUnitMetricGraph
  have : Nonempty T.toUnitMetricGraph.Point := ⟨.vertex (Classical.choice hT.connected.nonempty)⟩
  Metric.IsRealTree.contractibleSpace

/-- The unit-edge metric graph realization of any simple tree `T` is simply connected. -/
theorem IsTree.simplyConnectedSpace_toUnitMetricGraph {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) :
    let _ : Fact T.Connected := ⟨hT.connected⟩
    SimplyConnectedSpace T.toUnitMetricGraph.Point :=
  let _ : Fact T.Connected := ⟨hT.connected⟩
  have : Metric.IsRealTree T.toUnitMetricGraph.Point := hT.isRealTree_toUnitMetricGraph
  have : Nonempty T.toUnitMetricGraph.Point := ⟨.vertex (Classical.choice hT.connected.nonempty)⟩
  Metric.IsRealTree.simplyConnectedSpace

/-- The unit-edge metric graph realization of any simple tree `T` is path-connected. -/
theorem IsTree.pathConnectedSpace_toUnitMetricGraph {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) :
    let _ : Fact T.Connected := ⟨hT.connected⟩
    PathConnectedSpace T.toUnitMetricGraph.Point :=
  let _ : Fact T.Connected := ⟨hT.connected⟩
  have : Metric.IsRealTree T.toUnitMetricGraph.Point := hT.isRealTree_toUnitMetricGraph
  have : Nonempty T.toUnitMetricGraph.Point := ⟨.vertex (Classical.choice hT.connected.nonempty)⟩
  Metric.IsRealTree.pathConnectedSpace

/-- Any rayless metric multigraph combinatorially isomorphic to the unit realization of an
arbitrary simple tree `T` is an $\mathbb{R}$-tree (`Metric.IsRealTree`). -/
theorem IsTree.isRealTree_of_combIso {V V' BEdge' : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {G : MetricGraph V' BEdge' Empty} (φ : G.CombIso T.toUnitMetricGraph) :
    let _ : Fact G.IsPreconnected :=
      ⟨φ.isPreconnected_iff.mpr
        (T.isPreconnected_toUnitMetricGraph_iff.mpr hT.connected.preconnected)⟩
    let _ : Fact G.HasPosInfEdgeLen :=
      ⟨φ.hasPosInfEdgeLen_iff.mpr T.toUnitMetricGraph_hasPosInfEdgeLen⟩
    Metric.IsRealTree G.Point :=
  let _ : Fact T.Connected := ⟨hT.connected⟩
  let _ : Fact G.IsPreconnected :=
    ⟨φ.isPreconnected_iff.mpr
      (T.isPreconnected_toUnitMetricGraph_iff.mpr hT.connected.preconnected)⟩
  let _ : Fact G.HasPosInfEdgeLen :=
    ⟨φ.hasPosInfEdgeLen_iff.mpr T.toUnitMetricGraph_hasPosInfEdgeLen⟩
  have : Metric.IsRealTree T.toUnitMetricGraph.Point := hT.isRealTree_toUnitMetricGraph
  φ.isRealTree_iff.mpr this

/-- Any rayless metric multigraph combinatorially isomorphic to the unit realization of an
arbitrary simple tree `T` is simply connected (`SimplyConnectedSpace`). -/
theorem IsTree.simplyConnectedSpace_of_combIso {V V' BEdge' : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {G : MetricGraph V' BEdge' Empty} (φ : G.CombIso T.toUnitMetricGraph) :
    let _ : Fact G.IsPreconnected :=
      ⟨φ.isPreconnected_iff.mpr
        (T.isPreconnected_toUnitMetricGraph_iff.mpr hT.connected.preconnected)⟩
    let _ : Fact G.HasPosInfEdgeLen :=
      ⟨φ.hasPosInfEdgeLen_iff.mpr T.toUnitMetricGraph_hasPosInfEdgeLen⟩
    SimplyConnectedSpace G.Point :=
  let _ : Fact G.IsPreconnected :=
    ⟨φ.isPreconnected_iff.mpr
      (T.isPreconnected_toUnitMetricGraph_iff.mpr hT.connected.preconnected)⟩
  let _ : Fact G.HasPosInfEdgeLen :=
    ⟨φ.hasPosInfEdgeLen_iff.mpr T.toUnitMetricGraph_hasPosInfEdgeLen⟩
  have : Metric.IsRealTree G.Point := hT.isRealTree_of_combIso φ
  have : Nonempty G.Point := ⟨.vertex (φ.vEquiv.symm (Classical.choice hT.connected.nonempty))⟩
  Metric.IsRealTree.simplyConnectedSpace

end ArbitraryTrees

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive infinite witness: the bi-infinite integer line `hasse ℤ` is an infinite tree whose
unit-edge realization is an $\mathbb{R}$-tree and simply connected. -/
theorem hasse_int_isRealTree_and_simplyConnectedSpace_toUnitMetricGraph :
    let _ : Fact (hasse ℤ).Connected := ⟨isTree_hasse_int.connected⟩
    Infinite ℤ ∧ Metric.IsRealTree (hasse ℤ).toUnitMetricGraph.Point ∧
      SimplyConnectedSpace (hasse ℤ).toUnitMetricGraph.Point :=
  let _ : Fact (hasse ℤ).Connected := ⟨isTree_hasse_int.connected⟩
  ⟨inferInstance, isTree_hasse_int.isRealTree_toUnitMetricGraph,
    isTree_hasse_int.simplyConnectedSpace_toUnitMetricGraph⟩

/-- Negative witness: the complete 3-vertex cycle `⊤ : SimpleGraph (Fin 3)` is connected, is not a
tree, and its unit-edge realization is not an $\mathbb{R}$-tree. -/
theorem not_isTree_and_not_isRealTree_top_fin_three :
    let K : SimpleGraph (Fin 3) := ⊤
    let _ : Fact K.Connected := ⟨connected_top⟩
    Nontrivial K.toUnitMetricGraph.Point ∧ ¬ K.IsTree ∧
      ¬ Metric.IsRealTree K.toUnitMetricGraph.Point := by
  let K : SimpleGraph (Fin 3) := ⊤
  let _ : Fact K.Connected := ⟨connected_top⟩
  refine ⟨⟨⟨.vertex 0, .vertex 1, fun h ↦ by cases h⟩⟩, fun htree ↦ ?_, fun hrt ↦ ?_⟩
  · have hcyc : (Walk.cons (by decide : K.Adj 0 1)
        (Walk.cons (by decide : K.Adj 1 2)
          (Walk.cons (by decide : K.Adj 2 0) Walk.nil))).IsCycle := by
      simp [Walk.isCycle_def, Walk.isTrail_def]
    exact htree.isAcyclic _ hcyc
  · let e : { p : Sym2 (Fin 3) // p ∈ K.edgeSet } := ⟨s(0, 1), by decide⟩
    let m : K.toUnitMetricGraph.Point := .edge e ⟨1 / 2, by norm_num, by norm_num⟩
    have h01 : Dist.dist (MetricGraph.Point.vertex (0 : Fin 3) : K.toUnitMetricGraph.Point)
        (.vertex 1) = 1 := by
      rw [dist_toUnitMetricGraph_vertex_vertex]
      simp [K, dist_top]
    have h02 : Dist.dist (MetricGraph.Point.vertex (0 : Fin 3) : K.toUnitMetricGraph.Point)
        (.vertex 2) = 1 := by
      rw [dist_toUnitMetricGraph_vertex_vertex]
      simp [K, dist_top]
    have h12 : Dist.dist (MetricGraph.Point.vertex (1 : Fin 3) : K.toUnitMetricGraph.Point)
        (.vertex 2) = 1 := by
      rw [dist_toUnitMetricGraph_vertex_vertex]
      simp [K, dist_top]
    have h2m : Dist.dist (MetricGraph.Point.vertex (2 : Fin 3) : K.toUnitMetricGraph.Point) m =
        3 / 2 := by
      rw [dist_toUnitMetricGraph_vertex_edge]
      rcases Sym2.eq_iff.mp (K.toUnitMetricGraph_endpoints e) with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
        simp [K, dist_top, hs, ht] <;> norm_num
    have h0m : Dist.dist (MetricGraph.Point.vertex (0 : Fin 3) : K.toUnitMetricGraph.Point) m =
        1 / 2 := by
      rw [dist_toUnitMetricGraph_vertex_edge]
      rcases Sym2.eq_iff.mp (K.toUnitMetricGraph_endpoints e) with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
        simp [K, dist_top, hs, ht] <;> norm_num
    have h1m : Dist.dist (MetricGraph.Point.vertex (1 : Fin 3) : K.toUnitMetricGraph.Point) m =
        1 / 2 := by
      rw [dist_toUnitMetricGraph_vertex_edge]
      rcases Sym2.eq_iff.mp (K.toUnitMetricGraph_endpoints e) with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
        simp [K, dist_top, hs, ht] <;> norm_num
    have hfour := @Metric.IsRealTree.four_point_ineq _ _ hrt
      (.vertex 0) (.vertex 1) (.vertex 2) m
    rw [h01, h2m, h02, h1m, h0m, h12] at hfour
    rcases le_max_iff.mp hfour with h | h <;> linarith

end Witnesses

end SimpleGraph
