/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.CubicGraph.CycleCover
public import PaperLib.Combinatorics.CubicGraph.PetersenMatching
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# The Petersen Multigraph, $H$-Coloring Cycle Pullbacks, and Cubic Graph Conjectures

This module constructs the multigraph Petersen graph (`Graph.petersenGraph`), determines its
structural, perfect-matching, hypohamiltonian $5$-cycle double cover, and shortest cycle cover
invariants ($\mathrm{scc}(P) = 21$), develops incidence bijections and pullbacks of cycle
subgraphs, perfect matchings, and $k$-cycle double covers along Jaeger--Steffen edge $H$-colorings
(`Graph.IsHColoring.pullbackCycleSubgraph`), proves the $\frac{3}{5}|E(G)|$ cycle lower bound
inside a $5$-cycle double cover for Petersen-colorable cubic multigraphs, and states six classical
open conjectures on bridgeless and cubic multigraphs with universe-polymorphic eliminators and
Jaeger's implication from the Petersen Coloring Conjecture to the Berge--Fulkerson Conjecture.

## Main declarations

* `Graph.petersenGraph`, `Graph.petersenGraph_simple`, `Graph.ncard_vertexSet_petersenGraph`,
  `Graph.ncard_edgeSet_petersenGraph`, `Graph.isRegularOfDegree_petersenGraph`,
  `Graph.isEdgeConnected_petersenGraph`, `Graph.not_isBridge_petersenGraph`,
  `Graph.exists_six_perfectMatchings_petersenGraph`,
  `Graph.not_isCoverableByPerfectMatchings_four_petersenGraph`,
  `Graph.exists_isKCycleDoubleCover_five_petersenGraph_avoiding`,
  `Graph.shortestCycleCoverLength_petersenGraph`: structural and covering invariants of $P$.
* `Graph.IsHColoring.exists_vertexMap`, `Graph.IsHColoring.bijOn_inc_of_isRegularOfDegree`,
  `Graph.IsHColoring.preimage_isPerfectMatching`, `Graph.IsHColoring.pullbackCycleSubgraph`,
  `Graph.IsHColoring.isPositiveEvenSubgraph_pullbackCycleSubgraph`,
  `Graph.IsHColoring.vertexSet_pullbackCycleSubgraph`,
  `Graph.IsHColoring.ncard_edgeSet_pullbackCycleSubgraph`,
  `Graph.IsHColoring.pullback_isKCycleDoubleCover`,
  `Graph.AdmitsHColoring.exists_isKCycleDoubleCover_five_three_fifths_of_petersenGraph`:
  local incidence bijections, cycle/$k$-CDC pullbacks, and the $\frac{3}{5}|E(G)|$ cycle bound.
* `Graph.PetersenColoringConjecture`, `Graph.BergeFulkersonConjecture`,
  `Graph.FiveCycleDoubleCoverConjecture`, `Graph.ShortestCycleCoverConjecture`,
  `Graph.ZhangDepthTwoCycleCoverConjecture`, `Graph.ClawFreeFourMatchingCoverConjecture`,
  `Graph.PetersenColoringConjecture.bergeFulkersonConjecture`: canonical open conjectures,
  universe-polymorphic eliminators, and Jaeger's implication.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v u' v'

namespace Graph

section InternalIsoHelpers
variable {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}

private theorem mem_restrict_right {F : Set β₁} (e : E(G₁.restrict F)) : e.1 ∈ F :=
  (show e.1 ∈ E(G₁) ∩ F by rw [← edgeSet_restrict]; exact e.2).2
private theorem map_mem_restrict (Φ : G₁.Iso G₂) {F : Set β₁} (hF : F ⊆ E(G₁))
    (e : E(G₁.restrict F)) :
    (Φ.edgeEquiv ⟨e.1, hF (mem_restrict_right e)⟩).1 ∈ E(G₂.restrict (Φ.mapEdgeSet F)) := by
  rw [edgeSet_restrict]; refine ⟨(Φ.edgeEquiv _).2, (Φ.mem_mapEdgeSet_iff F _).mpr ?_⟩
  rw [Equiv.symm_apply_apply]; exact mem_restrict_right e
private theorem inv_mem_restrict (Φ : G₁.Iso G₂) {F : Set β₁}
    (e' : E(G₂.restrict (Φ.mapEdgeSet F))) :
    (Φ.edgeEquiv.symm ⟨e'.1, Φ.mapEdgeSet_subset_edgeSet F (mem_restrict_right e')⟩).1 ∈
      E(G₁.restrict F) := by
  rw [edgeSet_restrict]
  exact ⟨(Φ.edgeEquiv.symm _).2, (Φ.mem_mapEdgeSet_iff F _).mp (mem_restrict_right e')⟩
private def restrictMapEdgeSetIso (Φ : G₁.Iso G₂) {F : Set β₁} (hF : F ⊆ E(G₁)) :
    (G₁.restrict F).Iso (G₂.restrict (Φ.mapEdgeSet F)) where
  vertexEquiv := Φ.vertexEquiv
  edgeEquiv :=
    { toFun := fun e ↦ ⟨(Φ.edgeEquiv ⟨e.1, hF (mem_restrict_right e)⟩).1, map_mem_restrict Φ hF e⟩
      invFun := fun e' ↦
        ⟨(Φ.edgeEquiv.symm ⟨e'.1, Φ.mapEdgeSet_subset_edgeSet F (mem_restrict_right e')⟩).1,
          inv_mem_restrict Φ e'⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  map_isLink_iff e x y := by
    simp only [restrict_isLink]; have heF := mem_restrict_right e
    have hm : (Φ.edgeEquiv ⟨e.1, hF heF⟩).1 ∈ Φ.mapEdgeSet F :=
      (edgeSet_restrict G₂ _ ▸ map_mem_restrict Φ hF e).2
    exact ⟨fun ⟨_, hl⟩ ↦ ⟨heF, (Φ.map_isLink_iff ⟨e.1, hF heF⟩ x y).mp hl⟩,
      fun ⟨_, hl⟩ ↦ ⟨hm, (Φ.map_isLink_iff ⟨e.1, hF heF⟩ x y).mpr hl⟩⟩
private theorem degree_restrict_of_le {C : Graph α₁ β₁} (hCG : C ≤ G₁) (v : α₁) :
    (G₁.restrict E(C)).degree v = C.degree v := by
  have hinc : (G₁.restrict E(C)).incidenceSet v = C.incidenceSet v := Set.ext fun e ↦ by
    simp only [mem_incidenceSet, restrict_inc]
    exact ⟨fun ⟨hi, he⟩ ↦ (hCG.inc_congr he).mpr hi, fun hi ↦ ⟨hi.mono hCG, hi.edge_mem⟩⟩
  have hloop : (G₁.restrict E(C)).loopSet v = C.loopSet v := Set.ext fun e ↦ by
    simp only [mem_loopSet, restrict_isLoopAt]
    exact ⟨fun ⟨hl, he⟩ ↦ (hCG.isLoopAt_congr he).mpr hl, fun hl ↦ ⟨hl.mono hCG, hl.edge_mem⟩⟩
  rw [degree_def, degree_def, eDegree_def, eDegree_def, hinc, hloop]
private theorem mapCycleSubgraph_props [Finite E(G₁)] [Finite E(G₂)] (Φ : G₁.Iso G₂)
    {C : Graph α₁ β₁} (hC : G₁.IsPositiveEvenSubgraph C) :
    let C' := G₂.cycleSubgraphOfEdgeSet (Φ.mapEdgeSet E(C))
    G₂.IsPositiveEvenSubgraph C' ∧ E(C') = Φ.mapEdgeSet E(C) ∧ E(C').ncard = E(C).ncard ∧
      ∀ x : V(G₁), (Φ.vertexEquiv x).1 ∈ V(C') ↔ x.1 ∈ V(C) := by
  let Ψ := restrictMapEdgeSetIso Φ hC.edgeSet_subset
  have heven₂ : (G₂.restrict (Φ.mapEdgeSet E(C))).IsEven := Ψ.isEven_iff.mpr hC.isEven_restrict
  have hedge : E(G₂.cycleSubgraphOfEdgeSet (Φ.mapEdgeSet E(C))) = Φ.mapEdgeSet E(C) :=
    edgeSet_cycleSubgraphOfEdgeSet_of_subset (Φ.mapEdgeSet_subset_edgeSet E(C))
  have hE₂ : E(G₂.restrict (Φ.mapEdgeSet E(C))) = Φ.mapEdgeSet E(C) := by
    rw [edgeSet_restrict, Set.inter_eq_right.mpr (Φ.mapEdgeSet_subset_edgeSet E(C))]
  have hcard : E(G₂.cycleSubgraphOfEdgeSet (Φ.mapEdgeSet E(C))).ncard = E(C).ncard := by
    calc E(G₂.cycleSubgraphOfEdgeSet (Φ.mapEdgeSet E(C))).ncard
        = E(G₂.restrict (Φ.mapEdgeSet E(C))).ncard := by rw [hedge, hE₂]
      _ = E(G₁.restrict E(C)).ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact (Nat.card_congr Ψ.edgeEquiv).symm
      _ = E(C).ncard := by rw [hC.edgeSet_restrict_eq]
  refine ⟨isPositiveEvenSubgraph_cycleSubgraphOfEdgeSet heven₂, hedge, hcard, fun x ↦ ?_⟩
  have _ : Finite E(G₂.restrict (Φ.mapEdgeSet E(C))) :=
    (Set.toFinite E(G₂)).subset restrict_le.edgeSet_mono
  have hfin₂ := (G₂.restrict (Φ.mapEdgeSet E(C))).finite_incidenceSet (Φ.vertexEquiv x).1
  let xR : V(G₁.restrict E(C)) := ⟨x.1, by rw [vertexSet_restrict]; exact x.2⟩
  rw [vertexSet_cycleSubgraphOfEdgeSet, mem_activeVertexSet_iff, Set.nonempty_iff_ne_empty]
  refine (not_congr ((G₂.restrict _).degree_eq_zero_iff hfin₂)).symm.trans ?_
  rw [show (Φ.vertexEquiv x).1 = (Ψ.vertexEquiv xR).1 from rfl, Ψ.degree_eq xR,
    show xR.1 = x.1 from rfl, degree_restrict_of_le hC.le x.1]
  exact ⟨fun hne ↦ by_contra fun hnm ↦ hne (C.degree_eq_zero_of_notMem hnm),
    fun hm ↦ ((isPositiveEvenSubgraph_iff.mp hC).2 x.1 hm).1.ne'⟩
end InternalIsoHelpers

/-! ### 1. The Multigraph Petersen Graph and Its Covering Invariants -/

section PetersenInvariants

/-- The multigraph **Petersen graph** on `Fin 5 × Bool`, realized via `Graph.ofSimpleGraph` from
`SimpleGraph.petersenGraph`. -/
def petersenGraph : Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool)) :=
  Graph.ofSimpleGraph SimpleGraph.petersenGraph
/-- Unfolding characterization of `Graph.petersenGraph`. -/
theorem petersenGraph_def : petersenGraph = Graph.ofSimpleGraph SimpleGraph.petersenGraph := (rfl)
/-- Every element of `Fin 5 × Bool` is an actual vertex of `Graph.petersenGraph`. -/
@[simp] theorem vertexSet_petersenGraph : V(petersenGraph) = Set.univ := (rfl)

/-- `Graph.petersenGraph` is a simple multigraph (`Graph.Simple`). -/
theorem petersenGraph_simple : petersenGraph.Simple where
  not_isLoopAt _ x h := SimpleGraph.petersenGraph.loopless.irrefl x
    (by have hmem := h.1 ▸ h.2; rwa [SimpleGraph.mem_edgeSet] at hmem)
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm
/-- Simple-multigraph typeclass instance on `Graph.petersenGraph`. -/
instance instSimplePetersenGraph : petersenGraph.Simple := petersenGraph_simple
/-- `Graph.petersenGraph` has `10` vertices. -/
theorem ncard_vertexSet_petersenGraph : V(petersenGraph).ncard = 10 := by
  rw [vertexSet_petersenGraph, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
/-- `Graph.petersenGraph` is $3$-regular. -/
theorem isRegularOfDegree_petersenGraph : petersenGraph.IsRegularOfDegree 3 :=
  isRegularOfDegree_ofSimpleGraph_iff.mpr SimpleGraph.isRegularOfDegree_petersenGraph
/-- `Graph.petersenGraph` has `15` edges. -/
theorem ncard_edgeSet_petersenGraph : E(petersenGraph).ncard = 15 := by
  have h := isRegularOfDegree_petersenGraph.mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet
  rw [ncard_vertexSet_petersenGraph] at h; omega
private instance instFiniteEdgeSetPetersenGraph : Finite E(petersenGraph) :=
  isRegularOfDegree_petersenGraph.finite_edgeSet.to_subtype

private def petersenEndL : Fin 3 × Fin 5 → Fin 5 × Bool
  | (0, i) => (i, false) | (1, i) => (i, true) | (2, i) => (i, false)
private def petersenEndR : Fin 3 × Fin 5 → Fin 5 × Bool
  | (0, i) => (i + 1, false) | (1, i) => (i + 2, true) | (2, i) => (i, true)
private def petersenEdge (p : Fin 3 × Fin 5) : Sym2 (Fin 5 × Bool) :=
  s(petersenEndL p, petersenEndR p)
private theorem petersenEnd_adj :
    ∀ p : Fin 3 × Fin 5, SimpleGraph.petersenGraph.Adj (petersenEndL p) (petersenEndR p) := by
  decide
private theorem petersenEdge_isLink (p : Fin 3 × Fin 5) :
    petersenGraph.IsLink (petersenEdge p) (petersenEndL p) (petersenEndR p) :=
  ⟨rfl, (SimpleGraph.petersenGraph.mem_edgeSet).mpr (petersenEnd_adj p)⟩
private theorem petersenEdge_mem (p : Fin 3 × Fin 5) : petersenEdge p ∈ E(petersenGraph) :=
  (petersenEdge_isLink p).edge_mem
private theorem petersenEdge_injective : Function.Injective petersenEdge := by
  change ∀ p q : Fin 3 × Fin 5, petersenEdge p = petersenEdge q → p = q; decide

private theorem exists_petersenEdge_eq {e : Sym2 (Fin 5 × Bool)} (he : e ∈ E(petersenGraph)) :
    ∃ p : Fin 3 × Fin 5, petersenEdge p = e := by
  have hreq : Set.range petersenEdge = E(petersenGraph) :=
    Set.eq_of_subset_of_ncard_le (by rintro _ ⟨p, rfl⟩; exact petersenEdge_mem p)
      (by rw [ncard_edgeSet_petersenGraph, Set.ncard_range_of_injective petersenEdge_injective,
            Nat.card_eq_fintype_card]; decide) (Set.toFinite E(petersenGraph))
  rwa [← hreq] at he

private theorem petersenEdge_inc_iff (p : Fin 3 × Fin 5) (v : Fin 5 × Bool) :
    petersenGraph.Inc (petersenEdge p) v ↔ v = petersenEndL p ∨ v = petersenEndR p := by
  rw [petersenGraph_def, inc_ofSimpleGraph]
  exact ⟨fun ⟨_, hv⟩ ↦ Sym2.mem_iff.mp hv, fun h ↦ ⟨petersenEdge_mem p, Sym2.mem_iff.mpr h⟩⟩
private theorem outer_cut_ge : ∀ a : Fin 5 → Bool,
    1 ≤ (Finset.univ.filter fun i ↦ a i = true).card →
    (Finset.univ.filter fun i ↦ a i = true).card ≤ 4 →
    2 ≤ (Finset.univ.filter fun i : Fin 5 ↦ a i != a (i + 1)).card := by decide
private theorem inner_cut_ge : ∀ b : Fin 5 → Bool,
    1 ≤ (Finset.univ.filter fun i ↦ b i = true).card →
    (Finset.univ.filter fun i ↦ b i = true).card ≤ 4 →
    2 ≤ (Finset.univ.filter fun i : Fin 5 ↦ b i != b (i + 2)).card := by decide

private theorem three_le_ncard_edgeCut_petersenGraph {S : Set (Fin 5 × Bool)}
    (hne : S.Nonempty) (hproper : S ≠ Set.univ) : 3 ≤ (petersenGraph.edgeCut S).ncard := by
  classical
  let a : Fin 5 → Bool := fun i ↦ decide ((i, false) ∈ S)
  let b : Fin 5 → Bool := fun i ↦ decide ((i, true) ∈ S)
  let cross : Fin 3 × Fin 5 → Bool :=
    fun p ↦ decide (petersenEndL p ∈ S) != decide (petersenEndR p ∈ S)
  have hmem_cut : ∀ p, petersenEdge p ∈ petersenGraph.edgeCut S ↔ cross p = true := fun p ↦ by
    rw [(petersenEdge_isLink p).mem_edgeCut_iff]
    by_cases hL : petersenEndL p ∈ S <;> by_cases hR : petersenEndR p ∈ S <;> simp [cross, hL, hR]
  let F := Finset.univ.filter fun p : Fin 3 × Fin 5 ↦ cross p = true
  have hle_cut : F.card ≤ (petersenGraph.edgeCut S).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ petersenEdge_injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨p, hp, rfl⟩; exact (hmem_cut p).mpr (Finset.mem_filter.mp hp).2
  let na := (Finset.univ.filter fun i : Fin 5 ↦ a i = true).card
  let nb := (Finset.univ.filter fun i : Fin 5 ↦ b i = true).card
  let cOut := (Finset.univ.filter fun i : Fin 5 ↦ (a i != a (i + 1)) = true).card
  let cIn := (Finset.univ.filter fun i : Fin 5 ↦ (b i != b (i + 2)) = true).card
  let cSp := (Finset.univ.filter fun i : Fin 5 ↦ (a i != b i) = true).card
  have hF_split : F.card = cOut + cIn + cSp := by
    have hsum : F.card = ∑ p : Fin 3 × Fin 5, if cross p = true then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Finset.sum_boole, Nat.cast_id]; rfl
  have hna_le : na ≤ 5 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  have hnb_le : nb ≤ 5 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  have hpos_ab : 1 ≤ na + nb := by
    obtain ⟨⟨i, r⟩, hm⟩ := hne; cases r
    · have : 1 ≤ na := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, decide_eq_true hm⟩⟩; omega
    · have : 1 ≤ nb := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, decide_eq_true hm⟩⟩; omega
  have hlt_ab : na + nb ≤ 9 := by
    by_contra h10
    have haU : (Finset.univ.filter fun i : Fin 5 ↦ a i = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    have hbU : (Finset.univ.filter fun i : Fin 5 ↦ b i = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    refine hproper (Set.eq_univ_of_forall fun ⟨i, r⟩ ↦ ?_); cases r
    · have hi : i ∈ Finset.univ.filter (fun j : Fin 5 ↦ a j = true) := haU.symm ▸ Finset.mem_univ i
      exact of_decide_eq_true (Finset.mem_filter.mp hi).2
    · have hi : i ∈ Finset.univ.filter (fun j : Fin 5 ↦ b j = true) := hbU.symm ▸ Finset.mem_univ i
      exact of_decide_eq_true (Finset.mem_filter.mp hi).2
  have hsp_ab : na ≤ nb + cSp ∧ nb ≤ na + cSp :=
    ⟨(Finset.card_le_card fun i hi ↦ by
        have hai := (Finset.mem_filter.mp hi).2
        by_cases hbi : b i = true <;> simp [hai, hbi]).trans (Finset.card_union_le _ _),
     (Finset.card_le_card fun i hi ↦ by
        have hbi := (Finset.mem_filter.mp hi).2
        by_cases hai : a i = true <;> simp [hai, hbi]).trans (Finset.card_union_le _ _)⟩
  have ho := outer_cut_ge a; have hi := inner_cut_ge b; rw [hF_split] at hle_cut; omega

/-- `Graph.petersenGraph` is $3$-edge-connected. -/
theorem isEdgeConnected_petersenGraph : petersenGraph.IsEdgeConnected 3 := by
  rw [isEdgeConnected_def]; intro x hx y _; rw [isEdgeReachable_def]; intro F hF; by_contra hnr
  let S : Set (Fin 5 × Bool) := {z | (petersenGraph.deleteEdges F).Reachable x z}
  have hxS : x ∈ S := Reachable.refl (by rwa [vertexSet_deleteEdges])
  have hge3 := three_le_ncard_edgeCut_petersenGraph ⟨x, hxS⟩
    fun huniv ↦ hnr (by have hyS : y ∈ S := huniv ▸ trivial; exact hyS)
  have hlt : (petersenGraph.edgeCut S).encard < 3 := (Set.encard_le_encard
    (petersenGraph.edgeCut_setOf_reachable_deleteEdges_subset F x)).trans_lt hF
  rw [← (Set.toFinite (petersenGraph.edgeCut S)).cast_ncard_eq] at hlt
  have hlt_nat : (petersenGraph.edgeCut S).ncard < 3 := ENat.natCast_lt_natCast.mp hlt; omega

/-- `Graph.petersenGraph` is bridgeless: no edge is a bridge. -/
theorem not_isBridge_petersenGraph (e : Sym2 (Fin 5 × Bool)) : ¬ petersenGraph.IsBridge e :=
  (isEdgeConnected_two_iff_forall_reachable_and_forall_not_isBridge.mp
    (isEdgeConnected_petersenGraph.anti (by decide : 2 ≤ 3))).2 e

private def petersenPMBits : Fin 6 → Fin 3 × Fin 5 → Bool
  | 0, (t, _) => t == 2
  | 1, (0, i) => i == 1 || i == 3 | 1, (1, i) => i == 1 || i == 2 | 1, (2, i) => i == 0
  | 2, (0, i) => i == 2 || i == 4 | 2, (1, i) => i == 2 || i == 3 | 2, (2, i) => i == 1
  | 3, (0, i) => i == 3 || i == 0 | 3, (1, i) => i == 3 || i == 4 | 3, (2, i) => i == 2
  | 4, (0, i) => i == 4 || i == 1 | 4, (1, i) => i == 4 || i == 0 | 4, (2, i) => i == 3
  | 5, (0, i) => i == 0 || i == 2 | 5, (1, i) => i == 0 || i == 1 | 5, (2, i) => i == 4
private theorem petersenPMBits_inc_card_one : ∀ (r : Fin 6) (v : Fin 5 × Bool),
    (Finset.univ.filter fun p : Fin 3 × Fin 5 ↦
      petersenPMBits r p && decide (v = petersenEndL p ∨ v = petersenEndR p)).card = 1 := by decide
private theorem petersenPMBits_double_cover :
    ∀ p : Fin 3 × Fin 5, (Finset.univ.filter fun r : Fin 6 ↦ petersenPMBits r p).card = 2 := by
  decide
private theorem petersenPMBits_inter_nonempty : ∀ r s : Fin 6, r ≠ s →
    (Finset.univ.filter fun p : Fin 3 × Fin 5 ↦
      petersenPMBits r p && petersenPMBits s p).Nonempty := by decide
private def petersenPM (r : Fin 6) : Set E(petersenGraph) :=
  {e : E(petersenGraph) | ∃ p : Fin 3 × Fin 5, petersenPMBits r p = true ∧ petersenEdge p = e.1}
private theorem mem_petersenPM_petersenEdge (r : Fin 6) (p : Fin 3 × Fin 5) :
    (⟨petersenEdge p, petersenEdge_mem p⟩ : E(petersenGraph)) ∈ petersenPM r ↔
      petersenPMBits r p = true :=
  ⟨fun ⟨_, hp', heq⟩ ↦ petersenEdge_injective heq ▸ hp', fun hp ↦ ⟨p, hp, rfl⟩⟩
private theorem isPerfectMatching_petersenPM (r : Fin 6) :
    petersenGraph.IsPerfectMatching (petersenPM r) := by
  rw [isPerfectMatching_def, isMatching_def]
  have huniq : ∀ v : Fin 5 × Bool, ∃! p : Fin 3 × Fin 5,
      petersenPMBits r p = true ∧ (v = petersenEndL p ∨ v = petersenEndR p) := fun v ↦ by
    obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (petersenPMBits_inc_card_one r v)
    have hm : p₀ ∈ Finset.univ.filter _ := hp₀ ▸ Finset.mem_singleton_self p₀
    simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq,
      true_and] at hm
    exact ⟨p₀, hm, fun p hp ↦ Finset.mem_singleton.mp (hp₀ ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr ⟨hp.1, decide_eq_true hp.2⟩⟩)⟩
  refine ⟨⟨fun e _ x ↦ petersenGraph.not_isLoopAt e.1 x, fun e he f hf hef x ⟨hex, hfx⟩ ↦ ?_⟩,
    fun v ↦ let ⟨p, ⟨hp, hinc⟩, _⟩ := huniq v.1
      ⟨⟨petersenEdge p, petersenEdge_mem p⟩, ⟨p, hp, rfl⟩, (petersenEdge_inc_iff p v.1).mpr hinc⟩⟩
  obtain ⟨pe, hpe, he_eq⟩ := he; obtain ⟨pf, hpf, hf_eq⟩ := hf
  rw [← he_eq, petersenEdge_inc_iff] at hex; rw [← hf_eq, petersenEdge_inc_iff] at hfx
  exact hef (Subtype.ext (he_eq.symm.trans (((huniq x).unique ⟨hpe, hex⟩ ⟨hpf, hfx⟩) ▸ hf_eq)))

/-- **Berge--Fulkerson Property of `Graph.petersenGraph`**: `petersenGraph` admits six perfect
matchings covering every edge of `petersenGraph` with multiplicity `2`. -/
theorem exists_six_perfectMatchings_petersenGraph :
    ∃ M : Fin 6 → Set E(petersenGraph),
      (∀ i, petersenGraph.IsPerfectMatching (M i)) ∧
        ∀ e : E(petersenGraph), {i : Fin 6 | e ∈ M i}.ncard = 2 := by
  refine ⟨petersenPM, isPerfectMatching_petersenPM, fun e ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_petersenEdge_eq e.2
  rw [show e = ⟨petersenEdge p, petersenEdge_mem p⟩ from Subtype.ext hp.symm]
  simp_rw [mem_petersenPM_petersenEdge]
  rw [← petersenPMBits_double_cover p, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun _ ↦ by simp)

private theorem outer_inc_iff : ∀ (i : Fin 5) (p : Fin 3 × Fin 5),
    ((i, false) = petersenEndL p ∨ (i, false) = petersenEndR p) ↔
      p = (0, i) ∨ p = (0, i - 1) ∨ p = (2, i) := by decide
private theorem inner_inc_iff : ∀ (i : Fin 5) (p : Fin 3 × Fin 5),
    ((i, true) = petersenEndL p ∨ (i, true) = petersenEndR p) ↔
      p = (1, i) ∨ p = (1, i - 2) ∨ p = (2, i) := by decide
private theorem outer_matching_cases :
    ∀ m : Fin 5 → Bool, (∀ i : Fin 5, !(m i && m (i - 1)) = true) →
      (∀ i : Fin 5, m i = false) ∨
        (∃ a : Fin 5, ∀ i : Fin 5, (m i || m (i - 1)) = (i == a || i == a + 1)) ∨
        (∃ d : Fin 5, ∀ i : Fin 5, m i = (i == d + 1 || i == d + 3)) := by decide
private theorem inner_matching_no_adj_pair : ∀ (a : Fin 5) (n : Fin 5 → Bool),
    ¬ ((∀ i : Fin 5, !(n i && n (i - 2)) = true) ∧
      (∀ i : Fin 5, (n i || n (i - 2)) = (i == a || i == a + 1))) := by decide
private theorem inner_matching_of_miss_one : ∀ (d : Fin 5) (n : Fin 5 → Bool),
    (∀ i : Fin 5, !(n i && n (i - 2)) = true) →
    (∀ i : Fin 5, (n i || n (i - 2)) = (i != d)) →
      ∀ i : Fin 5, n i = (i == d + 1 || i == d + 2) := by decide
private theorem spoke_of_outer_two : ∀ (d i : Fin 5),
    (!((i == d + 1 || i == d + 3) || (i - 1 == d + 1 || i - 1 == d + 3))) = (i == d) := by decide
private theorem petersenPMBits_characterization :
    ∀ d : Option (Fin 5), ∃ r : Fin 6, ∀ p : Fin 3 × Fin 5, petersenPMBits r p =
      match d, p with
      | none, (t, _) => t == 2 | some j, (0, i) => i == j + 1 || i == j + 3
      | some j, (1, i) => i == j + 1 || i == j + 2 | some j, (2, i) => i == j := by decide
private theorem classify_pm_bits (b : Fin 3 × Fin 5 → Bool)
    (huniq : ∀ v : Fin 5 × Bool, ∃! p : Fin 3 × Fin 5,
      b p = true ∧ (v = petersenEndL p ∨ v = petersenEndR p)) :
    ∃ r : Fin 6, ∀ p : Fin 3 × Fin 5, b p = petersenPMBits r p := by
  have htriple (v : Fin 5 × Bool) (p₁ p₂ p₃ : Fin 3 × Fin 5) (hne₁₂ : p₁ ≠ p₂) (hne₁₃ : p₁ ≠ p₃)
      (hne₂₃ : p₂ ≠ p₃)
      (hiff : ∀ p, (v = petersenEndL p ∨ v = petersenEndR p) ↔ p = p₁ ∨ p = p₂ ∨ p = p₃) :
      !(b p₁ && b p₂) = true ∧ (b p₁ || b p₂) = !b p₃ := by
    obtain ⟨p₀, ⟨hp₀B, hp₀I⟩, hp₀U⟩ := huniq v; rcases (hiff p₀).mp hp₀I with rfl | rfl | rfl
    · have h2 : b p₂ ≠ true := fun h ↦ hne₁₂.symm (hp₀U p₂ ⟨h, (hiff p₂).mpr (.inr (.inl rfl))⟩)
      have h3 : b p₃ ≠ true := fun h ↦ hne₁₃.symm (hp₀U p₃ ⟨h, (hiff p₃).mpr (.inr (.inr rfl))⟩)
      simp [hp₀B, h2, h3]
    · have h1 : b p₁ ≠ true := fun h ↦ hne₁₂ (hp₀U p₁ ⟨h, (hiff p₁).mpr (.inl rfl)⟩)
      have h3 : b p₃ ≠ true := fun h ↦ hne₂₃.symm (hp₀U p₃ ⟨h, (hiff p₃).mpr (.inr (.inr rfl))⟩)
      simp [hp₀B, h1, h3]
    · have h1 : b p₁ ≠ true := fun h ↦ hne₁₃ (hp₀U p₁ ⟨h, (hiff p₁).mpr (.inl rfl)⟩)
      have h2 : b p₂ ≠ true := fun h ↦ hne₂₃ (hp₀U p₂ ⟨h, (hiff p₂).mpr (.inr (.inl rfl))⟩)
      simp [hp₀B, h1, h2]
  have hout : ∀ i : Fin 5, !(b (0, i) && b (0, i - 1)) = true ∧
      (b (0, i) || b (0, i - 1)) = !b (2, i) := fun i ↦
    htriple (i, false) (0, i) (0, i - 1) (2, i) (by revert i; decide)
      (fun h ↦ by injection h with h1; exact absurd h1 (by decide))
      (fun h ↦ by injection h with h1; exact absurd h1 (by decide)) (outer_inc_iff i)
  have hin : ∀ i : Fin 5, !(b (1, i) && b (1, i - 2)) = true ∧
      (b (1, i) || b (1, i - 2)) = !b (2, i) := fun i ↦
    htriple (i, true) (1, i) (1, i - 2) (2, i) (by revert i; decide)
      (fun h ↦ by injection h with h1; exact absurd h1 (by decide))
      (fun h ↦ by injection h with h1; exact absurd h1 (by decide)) (inner_inc_iff i)
  have hd_case : ∃ d : Option (Fin 5), ∀ p : Fin 3 × Fin 5, b p =
      match d, p with
      | none, (t, _) => t == 2 | some j, (0, i) => i == j + 1 || i == j + 3
      | some j, (1, i) => i == j + 1 || i == j + 2 | some j, (2, i) => i == j := by
    rcases outer_matching_cases (fun i ↦ b (0, i)) (fun i ↦ (hout i).1) with h0 | ⟨a, ha⟩ | ⟨d, hd⟩
    · refine ⟨none, fun ⟨t, i⟩ ↦ ?_⟩
      have hsp : b (2, i) = true := by simpa [h0] using (hout i).2
      have hin0 : b (1, i) = false := by
        have h := (hin i).2; rw [hsp, Bool.not_true, Bool.or_eq_false_iff] at h; exact h.1
      fin_cases t; exacts [h0 i, hin0, hsp]
    · exact absurd ⟨fun i ↦ (hin i).1, fun i ↦ (hin i).2.trans ((hout i).2.symm.trans (ha i))⟩
        (inner_matching_no_adj_pair a (fun i ↦ b (1, i)))
    · refine ⟨some d, fun ⟨t, i⟩ ↦ ?_⟩
      have hsp : ∀ j : Fin 5, b (2, j) = (j == d) := fun j ↦ by
        have h1 := congrArg Bool.not (hout j).2
        rw [Bool.not_not, hd j, hd (j - 1)] at h1; exact h1.symm.trans (spoke_of_outer_two d j)
      have hin1 := inner_matching_of_miss_one d (fun j ↦ b (1, j)) (fun j ↦ (hin j).1) fun j ↦ by
        rw [(hin j).2, hsp j]; rfl
      fin_cases t; exacts [hd i, hin1 i, hsp i]
  obtain ⟨d, hd⟩ := hd_case; obtain ⟨r, hr⟩ := petersenPMBits_characterization d
  exact ⟨r, fun p ↦ (hd p).trans (hr p).symm⟩

private theorem eq_petersenPM_of_isPerfectMatching {M : Set E(petersenGraph)}
    (hM : petersenGraph.IsPerfectMatching M) : ∃ r : Fin 6, M = petersenPM r := by
  classical
  obtain ⟨r, hr⟩ := classify_pm_bits
    (fun p ↦ decide ((⟨petersenEdge p, petersenEdge_mem p⟩ : _) ∈ M)) fun v ↦ by
      obtain ⟨e, ⟨heM, heInc⟩, hu⟩ := hM.existsUnique_inc ⟨v, Set.mem_univ v⟩
      obtain ⟨p, hp⟩ := exists_petersenEdge_eq e.2
      have hep : (⟨petersenEdge p, petersenEdge_mem p⟩ : E(petersenGraph)) = e := Subtype.ext hp
      refine ⟨p, ⟨decide_eq_true (hep ▸ heM), (petersenEdge_inc_iff p v).mp (hp ▸ heInc)⟩,
        fun p' ⟨hp'M, hp'Inc⟩ ↦ petersenEdge_injective ?_⟩
      exact (congrArg Subtype.val (hu ⟨petersenEdge p', petersenEdge_mem p'⟩
        ⟨of_decide_eq_true hp'M, (petersenEdge_inc_iff p' v).mpr hp'Inc⟩)).trans hp.symm
  refine ⟨r, Set.ext fun e ↦ ?_⟩; obtain ⟨p, hp⟩ := exists_petersenEdge_eq e.2
  rw [show e = ⟨petersenEdge p, petersenEdge_mem p⟩ from Subtype.ext hp.symm,
    mem_petersenPM_petersenEdge, ← hr p, decide_eq_true_eq]

/-- `Graph.petersenGraph` is not coverable by `4` perfect matchings. -/
theorem not_isCoverableByPerfectMatchings_four_petersenGraph :
    ¬ petersenGraph.IsCoverableByPerfectMatchings 4 := by
  classical
  intro hcov4; obtain ⟨M, hM, hcov⟩ := isCoverableByPerfectMatchings_iff.mp hcov4
  choose idx hidx using fun i : Fin 4 ↦ eq_petersenPM_of_isPerfectMatching (hM i)
  let S : Finset (Fin 6) := Finset.univ.image idx
  have hScard : S.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hcompl_card : 2 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  obtain ⟨p, hp⟩ := petersenPMBits_inter_nonempty r s hrs
  simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, true_and] at hp
  have hTeq : ({r, s} : Finset (Fin 6)) = Finset.univ.filter (petersenPMBits · p) :=
    Finset.eq_of_subset_of_card_le
      (fun t ht ↦ by rcases Finset.mem_insert.mp ht with rfl | ht'; exacts
        [Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp ht' ▸ hp.2⟩])
      (by rw [petersenPMBits_double_cover p, Finset.card_pair hrs])
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
    (hcov.symm ▸ Set.mem_univ (⟨petersenEdge p, petersenEdge_mem p⟩ : E(petersenGraph)))
  rw [hidx i, mem_petersenPM_petersenEdge] at hi
  have hidx_T : idx i ∈ ({r, s} : Finset (Fin 6)) :=
    hTeq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hidx_S : idx i ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ i)
  rcases Finset.mem_insert.mp hidx_T with h_eq | h_eq
  · exact (Finset.mem_sdiff.mp hr).2 (h_eq ▸ hidx_S)
  · exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_singleton.mp h_eq ▸ hidx_S)

private def petersenCDC0Bits : Fin 5 → Fin 3 × Fin 5 → Bool
  | 0, (0, i) => i == 1 || i == 2 || i == 3 | 0, (1, i) => i != 4 | 0, (2, i) => i == 1 || i == 4
  | 1, (0, i) => i == 0 || i == 1 | 1, (1, i) => i == 0 | 1, (2, i) => i == 0 || i == 2
  | 2, (0, i) => i == 0 || i == 4 | 2, (1, i) => i == 4 | 2, (2, i) => i == 1 || i == 4
  | 3, (0, i) => i == 3 || i == 4 | 3, (1, i) => i == 3 | 3, (2, i) => i == 0 || i == 3
  | 4, (0, i) => i == 2 | 4, (1, i) => i == 1 || i == 2 || i == 4 | 4, (2, i) => i == 2 || i == 3
private theorem petersenCDC0Bits_even_deg : ∀ (r : Fin 5) (v : Fin 5 × Bool),
    Even (Finset.univ.filter fun p : Fin 3 × Fin 5 ↦
      petersenCDC0Bits r p && decide (v = petersenEndL p ∨ v = petersenEndR p)).card := by decide
private theorem petersenCDC0Bits_double_cover :
    ∀ p : Fin 3 × Fin 5, (Finset.univ.filter fun r : Fin 5 ↦ petersenCDC0Bits r p).card = 2 := by
  decide
private theorem petersenCDC0Bits_zero_avoids_origin : ∀ p : Fin 3 × Fin 5,
    petersenCDC0Bits 0 p = true →
      (0, false) ≠ petersenEndL p ∧ (0, false) ≠ petersenEndR p := by decide
private theorem petersenCDC0Bits_zero_card :
    (Finset.univ.filter fun p : Fin 3 × Fin 5 ↦ petersenCDC0Bits 0 p).card = 9 := by decide
private def petersenCDC0Set (r : Fin 5) : Set (Sym2 (Fin 5 × Bool)) :=
  {e | ∃ p : Fin 3 × Fin 5, petersenCDC0Bits r p = true ∧ petersenEdge p = e}

private theorem petersenCDC0_base :
    ∃ C : Fin 5 → Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool)),
      petersenGraph.IsKCycleDoubleCover 5 C ∧ (0, false) ∉ V(C 0) ∧ E(C 0).ncard = 9 := by
  let C := fun r : Fin 5 ↦ petersenGraph.cycleSubgraphOfEdgeSet (petersenCDC0Set r)
  have hsub : ∀ r, petersenCDC0Set r ⊆ E(petersenGraph) := by
    rintro r _ ⟨p, _, rfl⟩; exact petersenEdge_mem p
  have heven : ∀ r, (petersenGraph.restrict (petersenCDC0Set r)).IsEven := fun r ↦ by
    have _ : Finite E(petersenGraph.restrict (petersenCDC0Set r)) :=
      (Set.toFinite E(petersenGraph)).subset restrict_le.edgeSet_mono
    rw [isEven_iff_forall_even_degree]; intro v _
    have _ : (petersenGraph.restrict (petersenCDC0Set r)).Loopless := Loopless.anti restrict_le
    rw [(petersenGraph.restrict _).degree_eq_incidenceCount, incidenceCount_def]
    let S := Finset.univ.filter fun p : Fin 3 × Fin 5 ↦
      petersenCDC0Bits r p && decide (v = petersenEndL p ∨ v = petersenEndR p)
    have himg : petersenEdge '' (S : Set (Fin 3 × Fin 5)) =
        (petersenGraph.restrict (petersenCDC0Set r)).incidenceSet v := by
      ext e; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        Bool.and_eq_true, decide_eq_true_eq, true_and, mem_incidenceSet, restrict_inc, S]
      exact ⟨fun ⟨p, ⟨hp, hinc⟩, hpe⟩ ↦ hpe ▸ ⟨(petersenEdge_inc_iff p v).mpr hinc, p, hp, rfl⟩,
        fun ⟨hinc, p, hp, hpe⟩ ↦ ⟨p, ⟨hp, (petersenEdge_inc_iff p v).mp (hpe.symm ▸ hinc)⟩, hpe⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ petersenEdge_injective, Set.ncard_coe_finset]
    exact petersenCDC0Bits_even_deg r v
  refine ⟨C, isKCycleDoubleCover_iff.mpr
    ⟨fun r ↦ isPositiveEvenSubgraph_cycleSubgraphOfEdgeSet (heven r), fun e he ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := exists_petersenEdge_eq he
    have hmem : ∀ r : Fin 5, petersenEdge p ∈ E(C r) ↔ petersenCDC0Bits r p = true := fun r ↦ by
      dsimp only [C]; rw [edgeSet_cycleSubgraphOfEdgeSet_of_subset (hsub r)]
      exact ⟨fun ⟨_, hp', hEq⟩ ↦ petersenEdge_injective hEq ▸ hp', fun hp ↦ ⟨p, hp, rfl⟩⟩
    simp_rw [hmem]; rw [← petersenCDC0Bits_double_cover p, ← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun _ ↦ by simp)
  · dsimp only [C]; rw [vertexSet_cycleSubgraphOfEdgeSet, mem_activeVertexSet_iff]
    rintro ⟨e, he⟩; rw [mem_incidenceSet, restrict_inc] at he; obtain ⟨hinc, p, hp, rfl⟩ := he
    exact ((petersenEdge_inc_iff p (0, false)).mp hinc).elim
      (petersenCDC0Bits_zero_avoids_origin p hp).1 (petersenCDC0Bits_zero_avoids_origin p hp).2
  · dsimp only [C]; rw [edgeSet_cycleSubgraphOfEdgeSet_of_subset (hsub 0)]
    rw [show petersenCDC0Set 0 = petersenEdge ''
          ((Finset.univ.filter (petersenCDC0Bits 0 ·)) : Set (Fin 3 × Fin 5)) by
          ext; simp [petersenCDC0Set],
      Set.ncard_image_of_injective _ petersenEdge_injective, Set.ncard_coe_finset,
      petersenCDC0Bits_zero_card]

private def petersenSwapFun : Fin 5 × Bool → Fin 5 × Bool
  | (0, false) => (0, true) | (0, true) => (0, false)
  | (1, false) => (2, true) | (2, true) => (1, false)
  | (2, false) => (2, false) | (3, false) => (3, false)
  | (4, false) => (3, true) | (3, true) => (4, false)
  | (1, true) => (4, true) | (4, true) => (1, true)
private theorem petersenSwapFun_involutive : Function.Involutive petersenSwapFun := by
  change ∀ x : Fin 5 × Bool, petersenSwapFun (petersenSwapFun x) = x; decide
private theorem petersenSwapFun_adj : ∀ x y : Fin 5 × Bool,
    SimpleGraph.petersenGraph.Adj (petersenSwapFun x) (petersenSwapFun y) ↔
      SimpleGraph.petersenGraph.Adj x y := by decide
private def petersenRotFun (d : Fin 5) (x : Fin 5 × Bool) : Fin 5 × Bool := (x.1 + d, x.2)
private theorem petersenRotFun_adj (d : Fin 5) (x y : Fin 5 × Bool) :
    SimpleGraph.petersenGraph.Adj (petersenRotFun d x) (petersenRotFun d y) ↔
      SimpleGraph.petersenGraph.Adj x y := by
  rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [petersenRotFun, add_right_comm _ d]
private theorem map_mem_edgeSet_petersenGraph
    (σ : SimpleGraph.petersenGraph ≃g SimpleGraph.petersenGraph)
    {q : Sym2 (Fin 5 × Bool)} (hq : q ∈ E(petersenGraph)) : q.map σ ∈ E(petersenGraph) := by
  induction q using Sym2.ind with | _ u v => ?_
  obtain ⟨x, y, hxy⟩ := petersenGraph.exists_isLink_of_mem_edgeSet hq
  rw [petersenGraph_def, ofSimpleGraph_isLink] at hxy
  exact IsLink.edge_mem (G := petersenGraph) (x := σ u) (y := σ v)
    (by rw [petersenGraph_def, ofSimpleGraph_isLink]; exact ⟨rfl,
      SimpleGraph.petersenGraph.mem_edgeSet.mpr
        (σ.map_adj_iff.mpr (SimpleGraph.petersenGraph.mem_edgeSet.mp hxy.2))⟩)

private def petersenIsoTo (z : Fin 5 × Bool) : petersenGraph.Iso petersenGraph :=
  let rot : SimpleGraph.petersenGraph ≃g SimpleGraph.petersenGraph :=
    { toEquiv := { toFun := petersenRotFun z.1, invFun := petersenRotFun (-z.1)
                   left_inv := fun ⟨_, _⟩ ↦ by simp [petersenRotFun]
                   right_inv := fun ⟨_, _⟩ ↦ by simp [petersenRotFun] }
      map_rel_iff' := petersenRotFun_adj z.1 _ _ }
  let σ : SimpleGraph.petersenGraph ≃g SimpleGraph.petersenGraph :=
    if z.2 then ({ toEquiv := petersenSwapFun_involutive.toPerm
                   map_rel_iff' := petersenSwapFun_adj _ _ } :
      SimpleGraph.petersenGraph ≃g SimpleGraph.petersenGraph).trans rot else rot
  { vertexEquiv := (Equiv.Set.univ _).trans (σ.toEquiv.trans (Equiv.Set.univ _).symm)
    edgeEquiv :=
      { toFun := fun e ↦ ⟨e.1.map σ, map_mem_edgeSet_petersenGraph σ e.2⟩
        invFun := fun e ↦ ⟨e.1.map σ.symm, map_mem_edgeSet_petersenGraph σ.symm e.2⟩
        left_inv := fun _ ↦ Subtype.ext (by simp [Sym2.map_map])
        right_inv := fun _ ↦ Subtype.ext (by simp [Sym2.map_map]) }
    map_isLink_iff := fun e x y ↦ by
      simp only [petersenGraph_def, ofSimpleGraph_isLink]
      change e.1.map σ = s(σ x.1, σ y.1) ∧ e.1.map σ ∈ SimpleGraph.petersenGraph.edgeSet ↔
        e.1 = s(x.1, y.1) ∧ e.1 ∈ SimpleGraph.petersenGraph.edgeSet
      refine ⟨fun ⟨heq, _⟩ ↦ ⟨Sym2.map.injective σ.injective (by simpa using heq), ?_⟩,
        fun ⟨heq, hm⟩ ↦ ⟨by simp [heq], by
          rw [heq]; exact SimpleGraph.petersenGraph.mem_edgeSet.mpr
            (σ.map_adj_iff.mpr (SimpleGraph.petersenGraph.mem_edgeSet.mp (heq ▸ hm)))⟩⟩
      obtain ⟨u, v, huv⟩ := petersenGraph.exists_isLink_of_mem_edgeSet e.2
      simp only [petersenGraph_def, ofSimpleGraph_isLink] at huv; exact huv.2 }
private theorem petersenIsoTo_origin (z : Fin 5 × Bool) :
    ((petersenIsoTo z).vertexEquiv ⟨(0, false), Set.mem_univ _⟩).1 = z := by
  rcases z with ⟨i, b⟩; cases b
  · change petersenRotFun i (0, false) = (i, false); simp [petersenRotFun]
  · change petersenRotFun i (petersenSwapFun (0, false)) = (i, true)
    simp [petersenSwapFun, petersenRotFun]

/-- **Hypohamiltonian $5$-Cycle Double Cover of `Graph.petersenGraph`**: for every vertex `z` of
`petersenGraph`, `petersenGraph` admits a $5$-cycle double cover `C` whose initial cycle `C 0` has
length `9` and avoids `z`. -/
theorem exists_isKCycleDoubleCover_five_petersenGraph_avoiding (z : Fin 5 × Bool) :
    ∃ C : Fin 5 → Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool)),
      petersenGraph.IsKCycleDoubleCover 5 C ∧ z ∉ V(C 0) ∧ E(C 0).ncard = 9 := by
  obtain ⟨C₀, hCDC₀, hav₀, hlen₀⟩ := petersenCDC0_base
  obtain ⟨hcyc₀, hcov₀⟩ := isKCycleDoubleCover_iff.mp hCDC₀
  let Φ := petersenIsoTo z
  let C := fun r : Fin 5 ↦ petersenGraph.cycleSubgraphOfEdgeSet (Φ.mapEdgeSet E(C₀ r))
  refine ⟨C, isKCycleDoubleCover_iff.mpr
    ⟨fun r ↦ (mapCycleSubgraph_props Φ (hcyc₀ r)).1, fun e he ↦ ?_⟩, ?_,
    (mapCycleSubgraph_props Φ (hcyc₀ 0)).2.2.1.trans hlen₀⟩
  · have hmem : ∀ r : Fin 5, e ∈ E(C r) ↔ (Φ.edgeEquiv.symm ⟨e, he⟩).1 ∈ E(C₀ r) := fun r ↦ by
      dsimp only [C]; rw [(mapCycleSubgraph_props Φ (hcyc₀ r)).2.1]
      exact Φ.mem_mapEdgeSet_iff E(C₀ r) ⟨e, he⟩
    simp_rw [hmem]; exact hcov₀ _ (Φ.edgeEquiv.symm ⟨e, he⟩).2
  · have hv := (mapCycleSubgraph_props Φ (hcyc₀ 0)).2.2.2 ⟨(0, false), Set.mem_univ _⟩
    rw [petersenIsoTo_origin z] at hv; exact fun hz ↦ hav₀ (hv.mp hz)

private theorem not_triangle_petersenGraph (x y z : Fin 5 × Bool)
    (hxy : SimpleGraph.petersenGraph.Adj x y) (hyz : SimpleGraph.petersenGraph.Adj y z) :
    ¬ SimpleGraph.petersenGraph.Adj z x := by
  rcases x with ⟨i, b₁⟩; rcases y with ⟨j, b₂⟩; rcases z with ⟨k, b₃⟩
  cases b₁ <;> cases b₂ <;> cases b₃ <;> revert i j k hxy hyz <;> decide
private theorem common_neighbors_le_one_petersenGraph : ∀ x y : Fin 5 × Bool, x ≠ y →
    (Finset.univ.filter fun u : Fin 5 × Bool ↦
      SimpleGraph.petersenGraph.Adj x u && SimpleGraph.petersenGraph.Adj y u).card ≤ 1 := by decide

private theorem five_le_length_isCycle_petersenGraph {u : Fin 5 × Bool}
    {p : SimpleGraph.petersenGraph.Walk u u} (hp : p.IsCycle) : 5 ≤ p.length := by
  have hge3 := hp.three_le_length; by_contra hlt5
  rcases (by omega : p.length = 3 ∨ p.length = 4) with h3 | h4
  · rcases p with _ | @⟨_, v, _, h1, _ | @⟨_, w, _, h2, _ | @⟨_, _, _, h3', _ | _⟩⟩⟩
    all_goals simp [SimpleGraph.Walk.length_cons] at h3
    exact not_triangle_petersenGraph u v w h1 h2 h3'
  · rcases p with _ | @⟨_, v, _, h1, _ | @⟨_, w, _, h2, _ | @⟨_, z, _, h3',
      _ | @⟨_, _, _, h4', _ | _⟩⟩⟩⟩
    all_goals simp [SimpleGraph.Walk.length_cons] at h4
    have hnodup : ([v, w, z, u] : List (Fin 5 × Bool)).Nodup := hp.support_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
    have hle1 := common_neighbors_le_one_petersenGraph u w (fun h ↦ hnodup.2.1 (.inr h.symm))
    have hgt1 : 1 < (Finset.univ.filter fun t : Fin 5 × Bool ↦
        SimpleGraph.petersenGraph.Adj u t && SimpleGraph.petersenGraph.Adj w t).card :=
      Finset.one_lt_card.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2.symm⟩⟩,
        z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true h4'.symm, decide_eq_true h3'⟩⟩,
        fun h ↦ hnodup.1 (.inr (.inl h))⟩
    omega

private theorem five_le_ncard_of_isPositiveEvenSubgraph_petersenGraph
    {C : Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool))}
    (hC : petersenGraph.IsPositiveEvenSubgraph C) (hne : E(C).Nonempty) : 5 ≤ E(C).ncard := by
  classical
  have hC' : (Graph.ofSimpleGraph SimpleGraph.petersenGraph).IsPositiveEvenSubgraph C := hC
  let H' := (Graph.ofSimpleGraph SimpleGraph.petersenGraph).restrict E(C)
  have _ : Finite V(H') := by rw [vertexSet_restrict]; infer_instance
  have _ : Finite E(H') := (Set.toFinite E(petersenGraph)).subset restrict_le.edgeSet_mono
  obtain ⟨u, _, c, hc⟩ := hC'.isEven_restrict.exists_isCycle_of_nonempty
    (by rwa [hC'.edgeSet_restrict_eq])
  let c' : (Graph.ofSimpleGraph SimpleGraph.petersenGraph).Walk u u := c.mapLe restrict_le
  have hp : c'.toSimpleGraph.IsCycle :=
    c'.isCycle_toSimpleGraph_iff.mpr ((c.isCycle_mapLe restrict_le).mpr hc)
  have h5 := five_le_length_isCycle_petersenGraph hp
  rw [← c'.toSimpleGraph.length_edges, ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    c'.edges_toSimpleGraph, Walk.edges_mapLe_eq_edges] at h5
  refine h5.trans ((Set.ncard_coe_finset c.edges.toFinset).symm.trans_le
    (Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite E(C))))
  rw [← hC'.edgeSet_restrict_eq]; exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)

private theorem list_forall_eq_of_le_of_sum_eq {ι : Type*} {L : List ι} {f g : ι → ℕ}
    (hle : ∀ x ∈ L, f x ≤ g x) (hsum : (L.map f).sum = (L.map g).sum) :
    ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => intro _ h; cases h
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha := hle a List.mem_cons_self
    have hL := List.sum_le_sum fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact ih (fun y hy ↦ hle y (List.mem_cons_of_mem a hy)) (by omega) x hx'

private theorem sum_incidenceSet_edgeDepth_eq_sum_degree {α₁ β₁ : Type*}
    {G : Graph α₁ β₁} [Finite E(G)] [G.Loopless] (L : List (Graph α₁ β₁)) (v : α₁) :
    ∑ e ∈ (G.finite_incidenceSet v).toFinset, edgeDepth L e =
      (L.map fun D ↦ (G.restrict E(D)).degree v).sum := by
  classical
  induction L with
  | nil => simp
  | cons D L ih =>
    simp only [edgeDepth_cons, Finset.sum_add_distrib, List.map_cons, List.sum_cons, ih]; congr 1
    have _ : (G.restrict E(D)).Loopless := Loopless.anti restrict_le
    rw [(G.restrict E(D)).degree_eq_incidenceCount, incidenceCount_def,
      show ((G.restrict E(D)).incidenceSet v).ncard =
        ((G.finite_incidenceSet v).toFinset.filter (· ∈ E(D))).card by
          rw [← Set.ncard_coe_finset]
          exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [restrict_inc])]
    have hcongr : ∑ e ∈ (G.finite_incidenceSet v).toFinset, E(D).indicator (fun _ ↦ (1 : ℕ)) e =
        ∑ e ∈ (G.finite_incidenceSet v).toFinset, if e ∈ E(D) then 1 else 0 :=
      Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ∈ E(D) <;> simp [hb]
    rw [hcongr, Finset.sum_boole, Nat.cast_id]

private theorem even_ncard_edgeSet_of_min_petersen_cover
    {L : List (Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool)))} (hL : petersenGraph.IsCycleCover L)
    (heq : 4 * E(petersenGraph).ncard = 3 * cycleCoverLength L)
    {C : Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool))} (hCL : C ∈ L) : Even E(C).ncard := by
  classical
  have hcub := isRegularOfDegree_petersenGraph
  obtain ⟨hMstar, h12⟩ :=
    (petersenGraph.four_mul_ncard_edgeSet_eq_three_mul_cycleCoverLength_iff hcub hL).mp heq
  let Mstar : Set E(petersenGraph) := {e | edgeDepth L e.1 = 2}
  let ev : Fin 5 × Bool → E(petersenGraph) :=
    fun v ↦ (hMstar.existsUnique_inc ⟨v, Set.mem_univ v⟩).choose
  have hevM : ∀ v, ev v ∈ Mstar ∧ petersenGraph.Inc (ev v).1 v :=
    fun v ↦ (hMstar.existsUnique_inc ⟨v, Set.mem_univ v⟩).choose_spec.1
  have hevU : ∀ v (e : E(petersenGraph)), e ∈ Mstar ∧ petersenGraph.Inc e.1 v → e = ev v :=
    fun v ↦ (hMstar.existsUnique_inc ⟨v, Set.mem_univ v⟩).choose_spec.2
  have hC : petersenGraph.IsPositiveEvenSubgraph C := (isCycleCover_iff.mp hL).1 C hCL
  have hdegC : ∀ v, C.degree v = 2 * (if (ev v).1 ∈ E(C) then 1 else 0) := fun v ↦ by
    let f := fun D : Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool)) ↦
      2 * E(D).indicator (fun _ ↦ 1) (ev v).1
    let g := fun D : Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool)) ↦
      (petersenGraph.restrict E(D)).degree v
    have hfg : ∀ D ∈ L, f D ≤ g D := fun D hDL ↦ by
      have hD := (isCycleCover_iff.mp hL).1 D hDL
      have _ : Finite E(petersenGraph.restrict E(D)) :=
        (Set.toFinite E(petersenGraph)).subset restrict_le.edgeSet_mono
      obtain ⟨k, hk⟩ := ((petersenGraph.restrict E(D)).isEven_iff_forall_even_degree.mp
        hD.isEven_restrict) v (Set.mem_univ v)
      dsimp only [f, g]; by_cases hm : (ev v).1 ∈ E(D)
      · rw [Set.indicator_of_mem hm]
        have _ : (petersenGraph.restrict E(D)).Loopless := Loopless.anti restrict_le
        have hpos : 0 < (petersenGraph.restrict E(D)).degree v := by
          rw [(petersenGraph.restrict E(D)).degree_eq_incidenceCount, incidenceCount_def]
          exact (Set.ncard_pos ((petersenGraph.restrict E(D)).finite_incidenceSet v)).mpr
            ⟨(ev v).1, restrict_inc.mpr ⟨(hevM v).2, hm⟩⟩
        omega
      · rw [Set.indicator_of_notMem hm]; omega
    have hsum_f : (L.map f).sum = 4 := by
      rw [show L.map f = (L.map fun D ↦ E(D).indicator (fun _ ↦ 1) (ev v).1).map (2 * ·) by
        rw [List.map_map]; rfl, List.sum_map_mul_left]
      simp only [List.map_id']; rw [← edgeDepth_def]
      have hd2 : edgeDepth L (ev v).1 = 2 := (hevM v).1; omega
    have hsum_g : (L.map g).sum = 4 := by
      rw [← sum_incidenceSet_edgeDepth_eq_sum_degree L v]
      let S_inc := (petersenGraph.finite_incidenceSet v).toFinset
      have hmem_ev : (ev v).1 ∈ S_inc :=
        (petersenGraph.finite_incidenceSet v).mem_toFinset.mpr (hevM v).2
      have hcard_inc : S_inc.card = 3 := by
        rw [← Set.ncard_coe_finset, (petersenGraph.finite_incidenceSet v).coe_toFinset,
          ← petersenGraph.incidenceCount_def, hcub.incidenceCount_eq (Set.mem_univ v)]
      have herase : ∀ b ∈ S_inc.erase (ev v).1, edgeDepth L b = 1 := fun b hb ↦ by
        have hbinc := (petersenGraph.finite_incidenceSet v).mem_toFinset.mp
          (Finset.mem_of_mem_erase hb)
        exact (h12 b hbinc.edge_mem).resolve_right fun hd2 ↦ Finset.ne_of_mem_erase hb
          (congrArg Subtype.val (hevU v ⟨b, hbinc.edge_mem⟩ ⟨hd2, hbinc⟩))
      rw [← Finset.add_sum_erase S_inc (edgeDepth L) hmem_ev, Finset.sum_congr rfl herase,
        Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hmem_ev, hcard_inc]
      have hd2 : edgeDepth L (ev v).1 = 2 := (hevM v).1; omega
    have heqC := list_forall_eq_of_le_of_sum_eq hfg (hsum_f.trans hsum_g.symm) C hCL
    rw [← degree_restrict_of_le hC.le v]; change g C = _; rw [← heqC]; dsimp only [f]
    by_cases hm : (ev v).1 ∈ E(C) <;> simp [hm]
  have hhandC : ∑ v : Fin 5 × Bool, C.degree v = 2 * E(C).ncard := by
    have _ : Finite E(C) := (Set.toFinite E(petersenGraph)).subset hC.edgeSet_subset
    rw [← C.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet]
    exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
      C.degree_eq_zero_of_notMem fun hxC ↦ hx ((Set.toFinite V(C)).mem_toFinset.mpr hxC)).symm
  let SV := Finset.univ.filter fun v : Fin 5 × Bool ↦ (ev v).1 ∈ E(C)
  have hSV_card : E(C).ncard = SV.card := by
    simp_rw [hdegC, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hhandC
    dsimp only [SV]; omega
  cases nonempty_fintype E(petersenGraph)
  rw [hSV_card, Finset.card_eq_sum_card_fiberwise (f := ev) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) Even.zero fun e _ ↦ ?_
  by_cases hne : (SV.filter fun v ↦ ev v = e).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne; obtain ⟨hv₀S, hv₀e⟩ := Finset.mem_filter.mp hv₀
    have heM : e ∈ Mstar := hv₀e ▸ (hevM v₀).1
    have heC : e.1 ∈ E(C) := hv₀e ▸ (Finset.mem_filter.mp hv₀S).2
    obtain ⟨x, y, hxy⟩ := petersenGraph.exists_isLink_of_mem_edgeSet e.2
    have hx := (hevU x e ⟨heM, hxy.inc_left⟩).symm
    have hy := (hevU y e ⟨heM, hxy.inc_right⟩).symm
    have hpair : (SV.filter fun v ↦ ev v = e) = {x, y} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, SV]
      exact ⟨fun ⟨_, hve⟩ ↦ (hve ▸ (hevM v).2).eq_or_eq_of_isLink hxy,
        fun h ↦ h.elim (fun hvx ↦ hvx ▸ ⟨hx ▸ heC, hx⟩) (fun hvy ↦ hvy ▸ ⟨hy ▸ heC, hy⟩)⟩
    rw [hpair, Finset.card_pair hxy.ne]; exact even_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Even.zero

/-- **Shortest Cycle Cover Length of `Graph.petersenGraph`**:
`petersenGraph.shortestCycleCoverLength = 21`. -/
theorem shortestCycleCoverLength_petersenGraph :
    petersenGraph.shortestCycleCoverLength = 21 := by
  classical
  apply le_antisymm
  · obtain ⟨C, hCDC, _, hC0⟩ := petersenCDC0_base
    obtain ⟨hcyc, hcov⟩ := isKCycleDoubleCover_iff.mp hCDC
    let L4 : List (Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool))) := [C 1, C 2, C 3, C 4]
    have hL4cov : petersenGraph.IsCycleCover L4 := isCycleCover_iff.mpr
      ⟨fun D hD ↦ by
        simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl | rfl <;> exact hcyc _,
       fun e he ↦ by
        have hnot_sub : ¬ ({i : Fin 5 | e ∈ E(C i)} ⊆ {0}) := fun hsub ↦ by
          have := Set.ncard_le_ncard hsub (Set.finite_singleton 0)
          rw [hcov e he, Set.ncard_singleton] at this; omega
        obtain ⟨i, hiC, hi0⟩ := Set.not_subset.mp hnot_sub
        have hi_ne : i ≠ 0 := Set.mem_singleton_iff.not.mp hi0
        fin_cases i; · exact absurd rfl hi_ne
        all_goals exact ⟨_, by simp [L4], hiC⟩⟩
    have hsum30 : cycleCoverLength (C 0 :: L4) = 30 := by
      change cycleCoverLength (List.ofFn C) = 30
      rw [cycleCoverLength_eq_sum_edgeDepth
        (fun D hD ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp hD; hi ▸ (hcyc i).edgeSet_subset)
        (Set.toFinite E(petersenGraph))]
      have hd2 : ∀ e ∈ (Set.toFinite E(petersenGraph)).toFinset,
          edgeDepth (List.ofFn C) e = 2 := fun e he ↦ by
        rw [edgeDepth_def, List.map_ofFn, List.sum_ofFn]; dsimp only [Function.comp_def]
        have hcongr : (∑ i : Fin 5, E(C i).indicator (fun _ ↦ (1 : ℕ)) e) =
            ∑ i : Fin 5, if e ∈ E(C i) then 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases h : e ∈ E(C i) <;> simp [h]
        rw [hcongr, Finset.sum_boole, Nat.cast_id,
          ← hcov e ((Set.toFinite E(petersenGraph)).mem_toFinset.mp he), ← Set.ncard_coe_finset]
        exact congrArg Set.ncard (Set.ext fun _ ↦ by simp)
      rw [Finset.sum_congr rfl hd2, Finset.sum_const, smul_eq_mul,
        ← Set.ncard_coe_finset, (Set.toFinite E(petersenGraph)).coe_toFinset,
        ncard_edgeSet_petersenGraph]
    rw [cycleCoverLength_cons, hC0] at hsum30
    exact hL4cov.shortestCycleCoverLength_le.trans (by omega)
  · obtain ⟨L, hL, hLeq⟩ :=
      petersenGraph.exists_shortestCycleCoverLength_of_bridgeless not_isBridge_petersenGraph
    have hge20 := petersenGraph.four_mul_ncard_edgeSet_le_three_mul_cycleCoverLength
      isRegularOfDegree_petersenGraph hL
    rw [ncard_edgeSet_petersenGraph] at hge20; by_contra hlt21
    have hlen20 : cycleCoverLength L = 20 := by omega
    have heq60 : 4 * E(petersenGraph).ncard = 3 * cycleCoverLength L := by
      rw [ncard_edgeSet_petersenGraph, hlen20]
    let L' := L.filter fun D ↦ decide E(D).Nonempty
    have hL'cov : petersenGraph.IsCycleCover L' := isCycleCover_iff.mpr
      ⟨fun D hD ↦ (isCycleCover_iff.mp hL).1 D (List.mem_of_mem_filter hD),
       fun e he ↦ let ⟨D, hDL, heD⟩ := (isCycleCover_iff.mp hL).2 e he
        ⟨D, List.mem_filter.mpr ⟨hDL, decide_eq_true ⟨e, heD⟩⟩, heD⟩⟩
    have hL'len : cycleCoverLength L' = cycleCoverLength L := by
      suffices ∀ M : List (Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool))),
          cycleCoverLength (M.filter fun D ↦ decide E(D).Nonempty) = cycleCoverLength M from this L
      intro M; induction M with | nil => rfl | cons D M ih =>
        rw [List.filter_cons]; by_cases hne : E(D).Nonempty
        · simp [hne, ih]
        · simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, cycleCoverLength_cons, ih]
          rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, zero_add]
    have hge6 : ∀ D ∈ L', 6 ≤ E(D).ncard := fun D hD ↦ by
      obtain ⟨hDL, hneB⟩ := List.mem_filter.mp hD
      have h5 := five_le_ncard_of_isPositiveEvenSubgraph_petersenGraph
        ((isCycleCover_iff.mp hL).1 D hDL) (of_decide_eq_true hneB)
      obtain ⟨m, hm⟩ := even_ncard_edgeSet_of_min_petersen_cover hL heq60 hDL; omega
    have hlen_le3 : 6 * L'.length ≤ cycleCoverLength L' := by
      suffices ∀ M : List (Graph (Fin 5 × Bool) (Sym2 (Fin 5 × Bool))),
          (∀ D ∈ M, 6 ≤ E(D).ncard) → 6 * M.length ≤ cycleCoverLength M from this L' hge6
      intro M hM; induction M with | nil => simp | cons D M ih =>
        rw [List.length_cons, Nat.mul_add, Nat.mul_one, add_comm, cycleCoverLength_cons]
        exact Nat.add_le_add (hM D List.mem_cons_self)
          (ih fun D' hD' ↦ hM D' (List.mem_cons_of_mem D hD'))
    rw [hL'len, hlen20] at hlen_le3
    have hub4 : petersenGraph.shortestKCycleCoverLength 4 ≤ (20 : ℕ∞) :=
      (petersenGraph.shortestKCycleCoverLength_le hL'cov (by omega)).trans_eq
        (by rw [hL'len, hlen20]; rfl)
    have hlb4 : (20 : ℕ∞) ≤ petersenGraph.shortestKCycleCoverLength 4 := by
      have := petersenGraph.cast_shortestCycleCoverLength_le_shortestKCycleCoverLength 4
      rwa [← hLeq, hlen20] at this
    have hscc4 : 3 * petersenGraph.shortestKCycleCoverLength 4 =
        (4 * E(petersenGraph).ncard : ℕ∞) := by
      rw [le_antisymm hub4 hlb4, ncard_edgeSet_petersenGraph]; rfl
    exact not_isCoverableByPerfectMatchings_four_petersenGraph
      ((petersenGraph.isCoverableByPerfectMatchings_four_iff_shortestKCycleCoverLength
        isRegularOfDegree_petersenGraph).mpr hscc4)

end PetersenInvariants

/-! ### 2. $H$-Coloring Incidence Bijections, Cycle Pullbacks, and the $\frac{3}{5}$ Bound -/

section HColoringPullback

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- Every $H$-coloring `φ : E(G) → E(H)` (into a nonempty ambient vertex type `α'`) admits a
vertex map `w_of : α → α'` sending each `v ∈ V(G)` to `w_of v ∈ V(H)` whose incidence set is the
`φ`-image of `{e : E(G) | G.Inc e.1 v}`. -/
theorem IsHColoring.exists_vertexMap [Nonempty α'] {φ : E(G) → E(H)} (hφ : IsHColoring H G φ) :
    ∃ w_of : α → α', ∀ v ∈ V(G), w_of v ∈ V(H) ∧
      Subtype.val '' (φ '' {e : E(G) | G.Inc e.1 v}) = H.incidenceSet (w_of v) := by
  classical
  have hex := isHColoring_iff.mp hφ
  refine ⟨fun v ↦ if hv : v ∈ V(G) then (hex v hv).choose else Classical.arbitrary α',
    fun v hv ↦ ?_⟩
  simp only [hv, ↓reduceDIte]; exact (hex v hv).choose_spec

private theorem image_val_inc_eq {α₁ β₁ : Type*} (G₁ : Graph α₁ β₁) (x : α₁) :
    Subtype.val '' {e : E(G₁) | G₁.Inc e.1 x} = G₁.incidenceSet x :=
  Set.ext fun b ↦ ⟨fun ⟨_, he, hval⟩ ↦ hval ▸ he, fun hb ↦ ⟨⟨b, hb.edge_mem⟩, hb, rfl⟩⟩

private theorem finite_and_ncard_inc_of_isRegularOfDegree {α₁ β₁ : Type*}
    {G₁ : Graph α₁ β₁} {k : ℕ} (hG₁ : G₁.IsRegularOfDegree k) {x : α₁} (hx : x ∈ V(G₁)) :
    {e : E(G₁) | G₁.Inc e.1 x}.Finite ∧ {e : E(G₁) | G₁.Inc e.1 x}.ncard = k := by
  have hfin_inc : (G₁.incidenceSet x).Finite := Set.encard_lt_top_iff.mp
    (by rw [isRegularOfDegree_def.mp hG₁ x hx]; exact ENat.natCast_lt_top k)
  refine ⟨(image_val_inc_eq G₁ x ▸ hfin_inc).of_finite_image Subtype.val_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, image_val_inc_eq,
    ← G₁.incidenceCount_def, hG₁.incidenceCount_eq hx]

/-- Under `k`-regularity of both `G` and `H`, an $H$-coloring `φ` restricts at each `v ∈ V(G)` to a
bijection between `{e : E(G) | G.Inc e.1 v}` and `{f : E(H) | H.Inc f.1 w}`, both of cardinality
`k`. -/
theorem IsHColoring.bijOn_inc_of_isRegularOfDegree {φ : E(G) → E(H)} (_ : IsHColoring H G φ)
    {k : ℕ} (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k) {v : α} {w : α'}
    (hv : v ∈ V(G)) (hw : w ∈ V(H))
    (hvw : Subtype.val '' (φ '' {e : E(G) | G.Inc e.1 v}) = H.incidenceSet w) :
    Set.BijOn φ {e : E(G) | G.Inc e.1 v} {f : E(H) | H.Inc f.1 w} ∧
      {e : E(G) | G.Inc e.1 v}.ncard = k ∧ {f : E(H) | H.Inc f.1 w}.ncard = k := by
  let IG : Set E(G) := {e : E(G) | G.Inc e.1 v}
  let IH : Set E(H) := {f : E(H) | H.Inc f.1 w}
  change Set.BijOn φ IG IH ∧ IG.ncard = k ∧ IH.ncard = k
  obtain ⟨hIG_fin, hIG_card⟩ := finite_and_ncard_inc_of_isRegularOfDegree hG hv
  obtain ⟨_, hIH_card⟩ := finite_and_ncard_inc_of_isRegularOfDegree hH hw
  have him : φ '' IG = IH := Subtype.val_injective.image_injective
    (by rw [hvw, image_val_inc_eq H w])
  refine ⟨⟨fun _ (he : _ ∈ IG) ↦ by rw [← him]; exact Set.mem_image_of_mem φ he,
      fun e₁ (he₁ : e₁ ∈ IG) e₂ (he₂ : e₂ ∈ IG) heq ↦ ?_, him.ge⟩, hIG_card, hIH_card⟩
  by_contra hne
  have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he₁) hIG_fin
  have him_sdiff : φ '' (IG \ {e₁}) = IH := Subset.antisymm
    (him ▸ Set.image_mono Set.sdiff_subset) fun f hf ↦ by
      obtain ⟨e, heIG, rfl⟩ := him ▸ hf
      by_cases hee₁ : e = e₁
      · exact ⟨e₂, ⟨he₂, fun h ↦ hne (hee₁ ▸ (Set.mem_singleton_iff.mp h).symm)⟩, hee₁ ▸ heq.symm⟩
      · exact ⟨e, ⟨heIG, hee₁⟩, rfl⟩
  have hle : IH.ncard ≤ (IG \ {e₁}).ncard := him_sdiff ▸ Set.ncard_image_le hIG_fin.sdiff
  rw [Set.ncard_singleton, hIG_card] at hadd; rw [hIH_card] at hle; omega

/-- Pulling back a perfect matching of a `k`-regular multigraph `H` along an $H$-coloring of a
loopless `k`-regular multigraph `G` yields a perfect matching of `G`. -/
theorem IsHColoring.preimage_isPerfectMatching [G.Loopless] {φ : E(G) → E(H)}
    (hφ : IsHColoring H G φ) {k : ℕ} (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k)
    {M : Set E(H)} (hM : H.IsPerfectMatching M) : G.IsPerfectMatching (φ ⁻¹' M) := by
  have huniq : ∀ v : V(G), ∃! e : E(G), e ∈ φ ⁻¹' M ∧ G.Inc e.1 v.1 := fun v ↦ by
    obtain ⟨w, hw, hvw⟩ := isHColoring_iff.mp hφ v.1 v.2
    obtain ⟨hbij, _, _⟩ := hφ.bijOn_inc_of_isRegularOfDegree hG hH v.2 hw hvw
    obtain ⟨f₀, ⟨hf₀M, hf₀I⟩, hf₀U⟩ := hM.existsUnique_inc ⟨w, hw⟩
    obtain ⟨e₀, he₀I, rfl⟩ := hbij.surjOn hf₀I
    exact ⟨e₀, ⟨hf₀M, he₀I⟩, fun e' ⟨he'M, he'I⟩ ↦
      hbij.injOn he'I he₀I (hf₀U (φ e') ⟨he'M, hbij.mapsTo he'I⟩)⟩
  rw [isPerfectMatching_def, isMatching_def]
  exact ⟨⟨fun e _ x ↦ G.not_isLoopAt e.1 x, fun e he f hf hef x ⟨hex, hfx⟩ ↦
      hef ((huniq ⟨x, hex.vertex_mem⟩).unique ⟨he, hex⟩ ⟨hf, hfx⟩)⟩,
    fun v ↦ let ⟨e, he, _⟩ := huniq v; ⟨e, he.1, he.2⟩⟩

/-- Canonical cycle-subgraph pullback `G.cycleSubgraphOfEdgeSet {e ∈ E(G) | (φ e).1 ∈ E(C)}` of a
subgraph `C` of `H` along an $H$-coloring `φ : E(G) → E(H)`. -/
def IsHColoring.pullbackCycleSubgraph {φ : E(G) → E(H)} (_ : IsHColoring H G φ)
    (C : Graph α' β') : Graph α β :=
  G.cycleSubgraphOfEdgeSet {e ∈ E(G) | ∃ he : e ∈ E(G), (φ ⟨e, he⟩).1 ∈ E(C)}

/-- Unfolding characterization of `Graph.IsHColoring.pullbackCycleSubgraph`. -/
theorem IsHColoring.pullbackCycleSubgraph_def {φ : E(G) → E(H)} (hφ : IsHColoring H G φ)
    (C : Graph α' β') :
    hφ.pullbackCycleSubgraph C =
      G.cycleSubgraphOfEdgeSet {e ∈ E(G) | ∃ he : e ∈ E(G), (φ ⟨e, he⟩).1 ∈ E(C)} := (rfl)

/-- Edge set of `hφ.pullbackCycleSubgraph C`. -/
@[simp, grind =]
theorem IsHColoring.edgeSet_pullbackCycleSubgraph {φ : E(G) → E(H)} (hφ : IsHColoring H G φ)
    (C : Graph α' β') :
    E(hφ.pullbackCycleSubgraph C) = {e ∈ E(G) | ∃ he : e ∈ E(G), (φ ⟨e, he⟩).1 ∈ E(C)} :=
  edgeSet_cycleSubgraphOfEdgeSet_of_subset fun _ h ↦ h.1

private theorem degree_restrict_pullback_eq [G.Loopless] [H.Loopless] {φ : E(G) → E(H)}
    (hφ : IsHColoring H G φ) {k : ℕ} (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k)
    {C : Graph α' β'} (hCG : C ≤ H) {v : α} {w : α'} (hv : v ∈ V(G)) (hw : w ∈ V(H))
    (hvw : Subtype.val '' (φ '' {e : E(G) | G.Inc e.1 v}) = H.incidenceSet w) :
    (G.restrict {e ∈ E(G) | ∃ he : e ∈ E(G), (φ ⟨e, he⟩).1 ∈ E(C)}).degree v = C.degree w := by
  let F := {e ∈ E(G) | ∃ he : e ∈ E(G), (φ ⟨e, he⟩).1 ∈ E(C)}
  have _ : (G.restrict F).Loopless := Loopless.anti restrict_le
  have _ : C.Loopless := Loopless.anti hCG
  obtain ⟨hbij, _, _⟩ := hφ.bijOn_inc_of_isRegularOfDegree hG hH hv hw hvw
  let AG : Set E(G) := {e : E(G) | G.Inc e.1 v ∧ (φ e).1 ∈ E(C)}
  let AH : Set E(H) := {f : E(H) | H.Inc f.1 w ∧ f.1 ∈ E(C)}
  have hAG_img : Subtype.val '' AG = (G.restrict F).incidenceSet v := Set.ext fun b ↦ by
    simp only [AG, F, Set.mem_image, Set.mem_ofPred_eq, mem_incidenceSet, restrict_inc]
    exact ⟨fun ⟨e, ⟨hi, heC⟩, hval⟩ ↦ hval ▸ ⟨hi, e.2, e.2, heC⟩,
      fun ⟨hi, hbG, _, heC⟩ ↦ ⟨⟨b, hbG⟩, ⟨hi, heC⟩, rfl⟩⟩
  have hAH_img : Subtype.val '' AH = C.incidenceSet w := Set.ext fun b' ↦ by
    simp only [AH, Set.mem_image, Set.mem_ofPred_eq, mem_incidenceSet]
    exact ⟨fun ⟨f, ⟨hi, hfC⟩, hval⟩ ↦ hval ▸ (hCG.inc_congr hfC).mpr hi,
      fun hi ↦ ⟨⟨b', hCG.edgeSet_mono hi.edge_mem⟩, ⟨hi.mono hCG, hi.edge_mem⟩, rfl⟩⟩
  have hAH_eq : φ '' AG = AH := Set.ext fun f ↦
    ⟨fun ⟨e, ⟨heI, heC⟩, hfe⟩ ↦ hfe ▸ ⟨hbij.mapsTo heI, heC⟩,
     fun ⟨hfI, hfC⟩ ↦ let ⟨e, heI, hfe⟩ := hbij.surjOn hfI; ⟨e, ⟨heI, hfe.symm ▸ hfC⟩, hfe⟩⟩
  rw [(G.restrict F).degree_eq_incidenceCount, incidenceCount_def, ← hAG_img,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    C.degree_eq_incidenceCount, incidenceCount_def, ← hAH_img,
    Set.ncard_image_of_injective _ Subtype.val_injective, ← hAH_eq,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.Set.imageOfInjOn φ AG (hbij.injOn.mono fun _ h ↦ h.1))

/-- Pulling back a cycle subgraph along an $H$-coloring between loopless `k`-regular multigraphs
yields a cycle subgraph. -/
theorem IsHColoring.isPositiveEvenSubgraph_pullbackCycleSubgraph [G.Loopless] [H.Loopless]
    {φ : E(G) → E(H)} (hφ : IsHColoring H G φ) {k : ℕ} (hG : G.IsRegularOfDegree k)
    (hH : H.IsRegularOfDegree k) {C : Graph α' β'} (hC : H.IsPositiveEvenSubgraph C) :
    G.IsPositiveEvenSubgraph (hφ.pullbackCycleSubgraph C) := by
  refine isPositiveEvenSubgraph_cycleSubgraphOfEdgeSet ((isEven_def _).mpr fun v hv ↦ ?_)
  rw [vertexSet_restrict] at hv; obtain ⟨w, hw, hvw⟩ := isHColoring_iff.mp hφ v hv
  have hfinG : (G.incidenceSet v).Finite := Set.encard_lt_top_iff.mp
    (by rw [isRegularOfDegree_def.mp hG v hv]; exact ENat.natCast_lt_top k)
  refine ⟨hfinG.subset fun _ hi ↦ (restrict_inc.mp hi).1, ?_⟩
  rw [degree_restrict_pullback_eq hφ hG hH hC.le hv hw hvw]
  by_cases hwC : w ∈ V(C)
  · exact ((isPositiveEvenSubgraph_iff.mp hC).2 w hwC).2
  · rw [C.degree_eq_zero_of_notMem hwC]; exact Even.zero

/-- Given a vertex witness map `w_of : α → α'` for `hφ`, the vertex set of
`hφ.pullbackCycleSubgraph C` is the preimage `{v ∈ V(G) | w_of v ∈ V(C)}`. -/
theorem IsHColoring.vertexSet_pullbackCycleSubgraph [G.Loopless] [H.Loopless]
    {φ : E(G) → E(H)} (hφ : IsHColoring H G φ) {k : ℕ} (hG : G.IsRegularOfDegree k)
    (hH : H.IsRegularOfDegree k) {C : Graph α' β'} (hC : H.IsPositiveEvenSubgraph C) {w_of : α → α'}
    (hw : ∀ v ∈ V(G), w_of v ∈ V(H) ∧
      Subtype.val '' (φ '' {e : E(G) | G.Inc e.1 v}) = H.incidenceSet (w_of v)) :
    V(hφ.pullbackCycleSubgraph C) = {v ∈ V(G) | w_of v ∈ V(C)} := by
  let F := {e ∈ E(G) | ∃ he : e ∈ E(G), (φ ⟨e, he⟩).1 ∈ E(C)}
  ext v; rw [pullbackCycleSubgraph_def, vertexSet_cycleSubgraphOfEdgeSet, mem_activeVertexSet_iff,
    Set.mem_ofPred_eq]
  change ((G.restrict F).incidenceSet v).Nonempty ↔ v ∈ V(G) ∧ w_of v ∈ V(C)
  by_cases hv : v ∈ V(G)
  · have hfinG : (G.incidenceSet v).Finite := Set.encard_lt_top_iff.mp
      (by rw [isRegularOfDegree_def.mp hG v hv]; exact ENat.natCast_lt_top k)
    have hfinR : ((G.restrict F).incidenceSet v).Finite :=
      hfinG.subset fun _ hi ↦ (restrict_inc.mp hi).1
    rw [Set.nonempty_iff_ne_empty]; refine ⟨fun hne ↦ ⟨hv, ?_⟩, fun ⟨_, hwC⟩ hemp ↦ ?_⟩
    · have hd0 : (G.restrict F).degree v ≠ 0 :=
        fun h0 ↦ hne (((G.restrict F).degree_eq_zero_iff hfinR).mp h0)
      rw [degree_restrict_pullback_eq hφ hG hH hC.le hv (hw v hv).1 (hw v hv).2] at hd0
      exact by_contra fun hnm ↦ hd0 (C.degree_eq_zero_of_notMem hnm)
    · have hd0 : (G.restrict F).degree v = 0 := ((G.restrict F).degree_eq_zero_iff hfinR).mpr hemp
      rw [degree_restrict_pullback_eq hφ hG hH hC.le hv (hw v hv).1 (hw v hv).2] at hd0
      exact ((isPositiveEvenSubgraph_iff.mp hC).2 (w_of v) hwC).1.ne' hd0
  · exact ⟨fun ⟨_, hi⟩ ↦ absurd (restrict_inc.mp hi).1.vertex_mem hv, fun ⟨hvG, _⟩ ↦ absurd hvG hv⟩

private theorem ncard_vertexSet_eq_ncard_edgeSet_of_cubic {α₁ β₁ : Type*}
    {G₁ D : Graph α₁ β₁} [Finite V(G₁)] [G₁.Loopless] (hG₁ : G₁.IsRegularOfDegree 3)
    (hD : G₁.IsPositiveEvenSubgraph D) : V(D).ncard = E(D).ncard := by
  have _ : Finite V(D) := (Set.toFinite V(G₁)).subset hD.le.vertexSet_mono
  have _ : Finite E(D) := (hG₁.finite_edgeSet.subset hD.edgeSet_subset).to_subtype
  have _ : D.Loopless := Loopless.anti hD.le
  have hdeg2 : ∀ u ∈ (Set.toFinite V(D)).toFinset, D.degree u = 2 := fun u huF ↦ by
    have huD := (Set.toFinite V(D)).mem_toFinset.mp huF
    have huG := hD.le.vertexSet_mono huD
    obtain ⟨hpos, m, hm⟩ := (isPositiveEvenSubgraph_iff.mp hD).2 u huD
    have hfin : (G₁.incidenceSet u).Finite := Set.encard_lt_top_iff.mp
      (by rw [isRegularOfDegree_def.mp hG₁ u huG]; exact ENat.natCast_lt_top 3)
    have hle3 : D.degree u ≤ 3 := by
      rw [D.degree_eq_incidenceCount, incidenceCount_def, ← hG₁.incidenceCount_eq huG,
        G₁.incidenceCount_def]
      exact Set.ncard_le_ncard (fun _ hi ↦ hi.mono hD.le) hfin
    omega
  have hsum := D.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  rw [Finset.sum_congr rfl hdeg2, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset, (Set.toFinite V(D)).coe_toFinset] at hsum; omega

/-- On finite loopless $3$-regular multigraphs, the number of edges of `hφ.pullbackCycleSubgraph C`
equals `{v ∈ V(G) | w_of v ∈ V(C)}.ncard`. -/
theorem IsHColoring.ncard_edgeSet_pullbackCycleSubgraph [Finite V(G)] [G.Loopless] [H.Loopless]
    {φ : E(G) → E(H)} (hφ : IsHColoring H G φ) (hG : G.IsRegularOfDegree 3)
    (hH : H.IsRegularOfDegree 3) {C : Graph α' β'} (hC : H.IsPositiveEvenSubgraph C) {w_of : α → α'}
    (hw : ∀ v ∈ V(G), w_of v ∈ V(H) ∧
      Subtype.val '' (φ '' {e : E(G) | G.Inc e.1 v}) = H.incidenceSet (w_of v)) :
    E(hφ.pullbackCycleSubgraph C).ncard = {v ∈ V(G) | w_of v ∈ V(C)}.ncard := by
  rw [← ncard_vertexSet_eq_ncard_edgeSet_of_cubic hG
    (hφ.isPositiveEvenSubgraph_pullbackCycleSubgraph hG hH hC)]
  exact congrArg Set.ncard (hφ.vertexSet_pullbackCycleSubgraph hG hH hC hw)

/-- Pulling back a $k$-cycle double cover along an $H$-coloring between loopless `d`-regular
multigraphs yields a $k$-cycle double cover. -/
theorem IsHColoring.pullback_isKCycleDoubleCover [G.Loopless] [H.Loopless]
    {φ : E(G) → E(H)} (hφ : IsHColoring H G φ) {d : ℕ} (hG : G.IsRegularOfDegree d)
    (hH : H.IsRegularOfDegree d) {k : ℕ} {C : Fin k → Graph α' β'}
    (hC : H.IsKCycleDoubleCover k C) :
    G.IsKCycleDoubleCover k (fun i ↦ hφ.pullbackCycleSubgraph (C i)) := by
  obtain ⟨hcyc, hcov⟩ := isKCycleDoubleCover_iff.mp hC
  refine isKCycleDoubleCover_iff.mpr
    ⟨fun i ↦ hφ.isPositiveEvenSubgraph_pullbackCycleSubgraph hG hH (hcyc i), fun e he ↦ ?_⟩
  rw [show {i : Fin k | e ∈ E(hφ.pullbackCycleSubgraph (C i))} =
      {i : Fin k | (φ ⟨e, he⟩).1 ∈ E(C i)} by ext; simp [he]]
  exact hcov (φ ⟨e, he⟩).1 (φ ⟨e, he⟩).2

/-- **$\frac{3}{5}$-Edge / $\frac{9}{10}$-Vertex Cycle Bound inside a $5$-CDC**: every finite
loopless $3$-regular multigraph `G` admitting a `petersenGraph`-coloring admits a $5$-cycle double
cover `C` with `3 * E(G).ncard ≤ 5 * E(C 0).ncard` and `9 * V(G).ncard ≤ 10 * E(C 0).ncard`. -/
theorem AdmitsHColoring.exists_isKCycleDoubleCover_five_three_fifths_of_petersenGraph
    [Finite V(G)] [G.Loopless] (hcub : G.IsRegularOfDegree 3)
    (hcol : AdmitsHColoring petersenGraph G) :
    ∃ C : Fin 5 → Graph α β, G.IsKCycleDoubleCover 5 C ∧
      3 * E(G).ncard ≤ 5 * E(C 0).ncard ∧ 9 * V(G).ncard ≤ 10 * E(C 0).ncard := by
  classical
  obtain ⟨φ, hφ⟩ := admitsHColoring_iff.mp hcol; obtain ⟨w_of, hw⟩ := hφ.exists_vertexMap
  let Vfin := (Set.toFinite V(G)).toFinset
  let fib : Fin 5 × Bool → ℕ := fun z ↦ (Vfin.filter fun v ↦ w_of v = z).card
  obtain ⟨z, _, hz_min⟩ := Finset.exists_min_image Finset.univ fib Finset.univ_nonempty
  have h10_fib : 10 * fib z ≤ V(G).ncard := by
    calc 10 * fib z = ∑ _u : Fin 5 × Bool, fib z := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ,
            show Fintype.card (Fin 5 × Bool) = 10 by decide]
      _ ≤ ∑ u : Fin 5 × Bool, fib u := Finset.sum_le_sum fun u _ ↦ hz_min u (Finset.mem_univ u)
      _ = V(G).ncard := by
          rw [← (Finset.card_eq_sum_card_fiberwise (f := w_of) (t := Finset.univ)
            fun _ _ ↦ Finset.mem_univ _), ← Set.ncard_coe_finset, (Set.toFinite V(G)).coe_toFinset]
  obtain ⟨CP, hCDC_P, hz_notMem, hE9⟩ := exists_isKCycleDoubleCover_five_petersenGraph_avoiding z
  have hC0_cyc : petersenGraph.IsPositiveEvenSubgraph (CP 0) :=
    (isKCycleDoubleCover_iff.mp hCDC_P).1 0
  have hV9 : V(CP 0).ncard = 9 :=
    (ncard_vertexSet_eq_ncard_edgeSet_of_cubic isRegularOfDegree_petersenGraph hC0_cyc).trans hE9
  have hV_eq : V(CP 0) = Set.univ \ {z} := by
    refine Set.eq_of_subset_of_ncard_le (fun u hu ↦ ⟨Set.mem_univ u, fun h ↦ hz_notMem (h ▸ hu)⟩)
      ?_ (Set.toFinite _)
    have hadd := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr (Set.mem_univ z)) Set.finite_univ
    have huniv10 : (Set.univ : Set (Fin 5 × Bool)).ncard = 10 := ncard_vertexSet_petersenGraph
    rw [Set.ncard_singleton, huniv10] at hadd; omega
  have hcardC0 := hφ.ncard_edgeSet_pullbackCycleSubgraph hcub isRegularOfDegree_petersenGraph
    hC0_cyc hw
  have hfib_ncard : {v ∈ V(G) | w_of v = z}.ncard = fib z := by
    dsimp only [fib]; rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun v ↦ by simp [Vfin])
  have haddG := Set.ncard_sdiff_add_ncard_of_subset
    (fun _ h ↦ h.1 : {v ∈ V(G) | w_of v = z} ⊆ V(G)) (Set.toFinite V(G))
  rw [show {v ∈ V(G) | w_of v ∈ V(CP 0)} = V(G) \ {v ∈ V(G) | w_of v = z} by ext; simp [hV_eq]]
    at hcardC0
  rw [hfib_ncard] at haddG
  have h3V := hcub.mul_ncard_vertexSet_eq_two_mul_ncard_edgeSet
  exact ⟨fun i ↦ hφ.pullbackCycleSubgraph (CP i),
    hφ.pullback_isKCycleDoubleCover hcub isRegularOfDegree_petersenGraph hCDC_P,
    by dsimp only; omega, by dsimp only; omega⟩

end HColoringPullback

/-! ### 3. Canonical Open Conjectures and Universe-Polymorphic Eliminators -/

section CubicConjectures
section IsoTransport
variable {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}

private def copyGraph {α₀ β₀ : Type} (G : Graph α₁ β₁) (ev : V(G) ≃ α₀) (ee : E(G) ≃ β₀) :
    Graph α₀ β₀ where
  vertexSet := Set.univ
  IsLink e x y := G.IsLink (ee.symm e).1 (ev.symm x).1 (ev.symm y).1
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := (h1.left_eq_or_eq h2).imp
    (fun h ↦ ev.symm.injective (Subtype.ext h)) (fun h ↦ ev.symm.injective (Subtype.ext h))
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _
private theorem edgeSet_copyGraph {α₀ β₀ : Type} (G : Graph α₁ β₁) (ev : V(G) ≃ α₀)
    (ee : E(G) ≃ β₀) : E(copyGraph G ev ee) = Set.univ := by
  ext e; simp only [Set.mem_univ, iff_true, edge_mem_iff_exists_isLink]
  obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet (ee.symm e).2
  exact ⟨ev ⟨u, huw.left_mem⟩, ev ⟨w, huw.right_mem⟩,
    by change G.IsLink (ee.symm e).1 _ _; simpa using huw⟩
private def copyGraphIso {α₀ β₀ : Type} (G : Graph α₁ β₁) (ev : V(G) ≃ α₀) (ee : E(G) ≃ β₀) :
    G.Iso (copyGraph G ev ee) where
  vertexEquiv := ev.trans (Equiv.Set.univ α₀).symm
  edgeEquiv :=
    { toFun := fun e ↦ ⟨ee e, by rw [edgeSet_copyGraph]; trivial⟩
      invFun := fun e' ↦ ee.symm e'.1
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  map_isLink_iff e x y := by
    change G.IsLink (ee.symm (ee e)).1 (ev.symm (ev x)).1 (ev.symm (ev y)).1 ↔ G.IsLink e.1 x.1 y.1
    simp
private theorem iso_loopless [G₁.Loopless] (Φ : G₁.Iso G₂) : G₂.Loopless where
  not_isLoopAt e x h := G₁.not_isLoopAt _ _
    ((Φ.symm.map_isLoopAt_iff_degree ⟨e, h.edge_mem⟩ ⟨x, h.vertex_mem⟩).mpr h)
private theorem exists_typeZero_iso (G : Graph α₁ β₁) [Finite V(G)] [Finite E(G)] [G.Loopless] :
    ∃ (n m : ℕ) (H : Graph (Fin n) (Fin m)) (_ : H.Loopless), Nonempty (G.Iso H) := by
  obtain ⟨n, ⟨ev⟩⟩ := Finite.exists_equiv_fin V(G)
  obtain ⟨m, ⟨ee⟩⟩ := Finite.exists_equiv_fin E(G)
  exact ⟨n, m, copyGraph G ev ee, iso_loopless (copyGraphIso G ev ee), ⟨copyGraphIso G ev ee⟩⟩
private theorem iso_isRegularOfDegree (Φ : G₁.Iso G₂) {k : ℕ} (h : G₁.IsRegularOfDegree k) :
    G₂.IsRegularOfDegree k :=
  isRegularOfDegree_def.mpr fun y hy ↦ by
    have heq := Φ.encard_incidenceSet_eq (Φ.symm.vertexEquiv ⟨y, hy⟩)
    simp only [Iso.vertexEquiv_apply_symm_vertexEquiv] at heq
    exact heq.trans (isRegularOfDegree_def.mp h _ (Φ.symm.vertexEquiv ⟨y, hy⟩).2)
private theorem iso_not_isBridge (Φ : G₁.Iso G₂) (h : ∀ e, ¬ G₁.IsBridge e) :
    ∀ e, ¬ G₂.IsBridge e := fun e hb ↦
  h _ ((Φ.symm.isBridge_edgeEquiv_iff ⟨e, hb.mem_edgeSet⟩).mpr hb)
private theorem symm_edgeEquiv_symm (Φ : G₁.Iso G₂) (e : E(G₁)) :
    Φ.symm.edgeEquiv.symm e = Φ.edgeEquiv e := by
  rw [Φ.symm_edgeEquiv, Equiv.symm_symm]

private theorem iso_isEdgeConnected (Φ : G₁.Iso G₂) {k : ℕ} (h : G₁.IsEdgeConnected k) :
    G₂.IsEdgeConnected k := by
  rw [isEdgeConnected_def]; intro x hx y hy
  rw [isEdgeReachable_iff_forall_subset_edgeSet]; intro F hFsub hFlt
  let F₁ := Φ.symm.mapEdgeSet F
  have hF₁_card : F₁.encard = F.encard := by
    let Ψ := restrictMapEdgeSetIso Φ.symm hFsub
    have hE₂ : E(G₂.restrict F) = F := by rw [edgeSet_restrict, Set.inter_eq_right.mpr hFsub]
    have hE₁ : E(G₁.restrict F₁) = F₁ := by
      rw [edgeSet_restrict, Set.inter_eq_right.mpr (Φ.symm.mapEdgeSet_subset_edgeSet F)]
    rw [← hE₁, ← hE₂, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
    exact (ENat.card_congr Ψ.edgeEquiv).symm
  obtain ⟨_, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp (isEdgeReachable_def.mp
    (h.isEdgeReachable (Φ.symm.vertexEquiv ⟨x, hx⟩).2 (Φ.symm.vertexEquiv ⟨y, hy⟩).2)
    (hF₁_card.trans_lt hFlt))
  refine reachable_deleteEdges_iff_exists_walk.mpr
    ⟨hx, (Φ.mapWalk p).copy
      (congrArg Subtype.val (Φ.vertexEquiv_apply_symm_vertexEquiv ⟨x, hx⟩))
      (congrArg Subtype.val (Φ.vertexEquiv_apply_symm_vertexEquiv ⟨y, hy⟩)), fun b hb hbF ↦ ?_⟩
  have hb' : b ∈ (Φ.mapWalk p).edges := by simpa using hb
  have he₁ : (Φ.edgeEquiv.symm ⟨b, hFsub hbF⟩).1 ∈ p.edges :=
    (Φ.edgeEquiv_mem_edges_mapWalk_iff p (Φ.edgeEquiv.symm ⟨b, hFsub hbF⟩)).mp (by simpa using hb')
  refine hp _ he₁ ((Φ.symm.mem_mapEdgeSet_iff F _).mpr ?_)
  rw [symm_edgeEquiv_symm]; simpa using hbF
private theorem iso_toSimpleGraph_isClawFree (Φ : G₁.Iso G₂)
    (h : G₁.toSimpleGraph.IsClawFree) : G₂.toSimpleGraph.IsClawFree := by
  let σ : G₁.toSimpleGraph ≃g G₂.toSimpleGraph :=
    { toEquiv := Φ.vertexEquiv
      map_rel_iff' := by
        intro u v; simp only [toSimpleGraph_adj, Φ.vertexEquiv.injective.ne_iff]
        exact and_congr_right fun _ ↦
          ⟨fun ⟨e', he'⟩ ↦ ⟨(Φ.edgeEquiv.symm ⟨e', he'.edge_mem⟩).1,
             (Φ.map_isLink_iff (Φ.edgeEquiv.symm ⟨e', he'.edge_mem⟩) u v).mp (by simpa using he')⟩,
           fun ⟨e, he⟩ ↦ ⟨(Φ.edgeEquiv ⟨e, he.edge_mem⟩).1,
             (Φ.map_isLink_iff ⟨e, he.edge_mem⟩ u v).mpr he⟩⟩ }
  exact σ.isClawFree_iff.mp h
private theorem iso_isHColoring (Φ : G₁.Iso G₂) : IsHColoring G₂ G₁ Φ.edgeEquiv :=
  isHColoring_iff.mpr fun x hx ↦ ⟨(Φ.vertexEquiv ⟨x, hx⟩).1, (Φ.vertexEquiv ⟨x, hx⟩).2, by
    ext e'; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_incidenceSet]
    refine ⟨fun ⟨_, ⟨e, heI, hfe⟩, hval⟩ ↦ hval ▸ hfe ▸ (Φ.map_inc_iff e ⟨x, hx⟩).mpr heI,
      fun hi ↦ ?_⟩
    let eg := Φ.edgeEquiv.symm ⟨e', hi.edge_mem⟩
    exact ⟨Φ.edgeEquiv eg, ⟨eg, (Φ.map_inc_iff eg ⟨x, hx⟩).mp (by simpa [eg] using hi), rfl⟩,
      by simp [eg]⟩⟩
private theorem iso_edgeDepth_mapCycle [Finite E(G₁)] [Finite E(G₂)] (Φ : G₁.Iso G₂)
    {L : List (Graph α₁ β₁)} (hL : ∀ C ∈ L, G₁.IsPositiveEvenSubgraph C) (e : E(G₂)) :
    edgeDepth (L.map fun C ↦ G₂.cycleSubgraphOfEdgeSet (Φ.mapEdgeSet E(C))) e.1 =
      edgeDepth L (Φ.edgeEquiv.symm e).1 := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.map_cons, edgeDepth_cons]
    rw [ih fun D hD ↦ hL D (List.mem_cons_of_mem C hD)]; congr 1
    rw [(mapCycleSubgraph_props Φ (hL C List.mem_cons_self)).2.1]
    by_cases hm : (Φ.edgeEquiv.symm e).1 ∈ E(C)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((Φ.mem_mapEdgeSet_iff E(C) e).mpr hm)]
    · rw [Set.indicator_of_notMem hm,
        Set.indicator_of_notMem (mt (Φ.mem_mapEdgeSet_iff E(C) e).mp hm)]
private theorem iso_cycleCoverLength_mapCycle [Finite E(G₁)] [Finite E(G₂)] (Φ : G₁.Iso G₂)
    {L : List (Graph α₁ β₁)} (hL : ∀ C ∈ L, G₁.IsPositiveEvenSubgraph C) :
    cycleCoverLength (L.map fun C ↦ G₂.cycleSubgraphOfEdgeSet (Φ.mapEdgeSet E(C))) =
      cycleCoverLength L := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.map_cons, cycleCoverLength_cons]
    rw [(mapCycleSubgraph_props Φ (hL C List.mem_cons_self)).2.2.1,
      ih fun D hD ↦ hL D (List.mem_cons_of_mem C hD)]
private theorem iso_isCycleCover_mapCycle [Finite E(G₁)] [Finite E(G₂)] (Φ : G₁.Iso G₂)
    {L : List (Graph α₁ β₁)} (hL : G₁.IsCycleCover L) :
    G₂.IsCycleCover (L.map fun C ↦ G₂.cycleSubgraphOfEdgeSet (Φ.mapEdgeSet E(C))) := by
  obtain ⟨hcyc, hcov⟩ := isCycleCover_iff.mp hL
  refine isCycleCover_iff.mpr ⟨fun C' hC' ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨C, hCL, rfl⟩ := List.mem_map.mp hC'; exact (mapCycleSubgraph_props Φ (hcyc C hCL)).1
  · obtain ⟨C, hCL, heC⟩ := hcov _ (Φ.edgeEquiv.symm ⟨e, he⟩).2
    refine ⟨_, List.mem_map.mpr ⟨C, hCL, rfl⟩, ?_⟩
    rw [(mapCycleSubgraph_props Φ (hcyc C hCL)).2.1]
    exact (Φ.mem_mapEdgeSet_iff E(C) ⟨e, he⟩).mpr heC
private theorem iso_shortestCycleCoverLength_eq [Finite E(G₁)] [Finite E(G₂)] (Φ : G₁.Iso G₂) :
    G₁.shortestCycleCoverLength = G₂.shortestCycleCoverLength := by
  rw [shortestCycleCoverLength_def, shortestCycleCoverLength_def, show
    {k : ℕ | ∃ L, G₁.IsCycleCover L ∧ cycleCoverLength L = k} =
    {k : ℕ | ∃ L, G₂.IsCycleCover L ∧ cycleCoverLength L = k} from Set.ext fun k ↦
      ⟨fun ⟨L, hL, hk⟩ ↦ ⟨_, iso_isCycleCover_mapCycle Φ hL,
          (iso_cycleCoverLength_mapCycle Φ (isCycleCover_iff.mp hL).1).trans hk⟩,
       fun ⟨L, hL, hk⟩ ↦ ⟨_, iso_isCycleCover_mapCycle Φ.symm hL,
          (iso_cycleCoverLength_mapCycle Φ.symm (isCycleCover_iff.mp hL).1).trans hk⟩⟩]
end IsoTransport

/-- **Jaeger's Petersen Coloring Conjecture** (1988): every finite bridgeless loopless $3$-regular
multigraph admits a `Graph.petersenGraph`-coloring. -/
def PetersenColoringConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
    G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → AdmitsHColoring petersenGraph G
/-- Unfolding characterization of `Graph.PetersenColoringConjecture`. -/
theorem petersenColoringConjecture_def : PetersenColoringConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
      G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → AdmitsHColoring petersenGraph G := Iff.rfl
@[simp, grind =] theorem petersenColoringConjecture_iff : PetersenColoringConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
      G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → AdmitsHColoring petersenGraph G := Iff.rfl

/-- Universe-polymorphic eliminator for `Graph.PetersenColoringConjecture`. -/
theorem PetersenColoringConjecture.admitsHColoring (h : PetersenColoringConjecture)
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) (hbr : ∀ e, ¬ G.IsBridge e) :
    AdmitsHColoring petersenGraph G := by
  have _ : Finite E(G) := hcub.finite_edgeSet.to_subtype
  obtain ⟨_, _, H, _, ⟨Φ⟩⟩ := exists_typeZero_iso G
  exact (h H (iso_isRegularOfDegree Φ hcub) (iso_not_isBridge Φ hbr)).trans
    (admitsHColoring_iff.mpr ⟨Φ.edgeEquiv, iso_isHColoring Φ⟩)

/-- **Berge--Fulkerson Conjecture** (Fulkerson 1971; Seymour 1979): every finite bridgeless loopless
$3$-regular multigraph admits six perfect matchings covering every edge with multiplicity `2`. -/
def BergeFulkersonConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
    G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → ∃ M : Fin 6 → Set E(G),
      (∀ i, G.IsPerfectMatching (M i)) ∧ ∀ e : E(G), {i : Fin 6 | e ∈ M i}.ncard = 2
/-- Unfolding characterization of `Graph.BergeFulkersonConjecture`. -/
theorem bergeFulkersonConjecture_def : BergeFulkersonConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
      G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → ∃ M : Fin 6 → Set E(G),
        (∀ i, G.IsPerfectMatching (M i)) ∧ ∀ e : E(G), {i : Fin 6 | e ∈ M i}.ncard = 2 := Iff.rfl
@[simp, grind =] theorem bergeFulkersonConjecture_iff : BergeFulkersonConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
      G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → ∃ M : Fin 6 → Set E(G),
        (∀ i, G.IsPerfectMatching (M i)) ∧ ∀ e : E(G), {i : Fin 6 | e ∈ M i}.ncard = 2 := Iff.rfl

/-- Universe-polymorphic eliminator for `Graph.BergeFulkersonConjecture`. -/
theorem BergeFulkersonConjecture.exists_six_perfectMatchings (h : BergeFulkersonConjecture)
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [G.Loopless]
    (hcub : G.IsRegularOfDegree 3) (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ M : Fin 6 → Set E(G),
      (∀ i, G.IsPerfectMatching (M i)) ∧ ∀ e : E(G), {i : Fin 6 | e ∈ M i}.ncard = 2 := by
  have _ : Finite E(G) := hcub.finite_edgeSet.to_subtype
  obtain ⟨_, _, H, _, ⟨Φ⟩⟩ := exists_typeZero_iso G
  have hH_cub : H.IsRegularOfDegree 3 := iso_isRegularOfDegree Φ hcub
  obtain ⟨MH, hMH, hMH2⟩ := h H hH_cub (iso_not_isBridge Φ hbr)
  exact ⟨fun i ↦ Φ.edgeEquiv ⁻¹' MH i,
    fun i ↦ (iso_isHColoring Φ).preimage_isPerfectMatching hcub hH_cub (hMH i),
    fun e ↦ hMH2 (Φ.edgeEquiv e)⟩

/-- **Jaeger's Implication**: `Graph.PetersenColoringConjecture` implies
`Graph.BergeFulkersonConjecture` by pulling back the six perfect matchings of `Graph.petersenGraph`.
-/
theorem PetersenColoringConjecture.bergeFulkersonConjecture
    (h : PetersenColoringConjecture) : BergeFulkersonConjecture := by
  intro α β G _ _ hcub hbr
  obtain ⟨φ, hφ⟩ := admitsHColoring_iff.mp (h G hcub hbr)
  obtain ⟨MP, hMP, hMP2⟩ := exists_six_perfectMatchings_petersenGraph
  exact ⟨fun i ↦ φ ⁻¹' MP i,
    fun i ↦ hφ.preimage_isPerfectMatching hcub isRegularOfDegree_petersenGraph (hMP i),
    fun e ↦ hMP2 (φ e)⟩

/-- **$5$-Cycle Double Cover Conjecture** (Celmins 1984; Preissmann 1981): every finite bridgeless
loopless multigraph admits a $5$-cycle double cover. -/
def FiveCycleDoubleCoverConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
    (∀ e, ¬ G.IsBridge e) → G.HasKCycleDoubleCover 5
/-- Unfolding characterization of `Graph.FiveCycleDoubleCoverConjecture`. -/
theorem fiveCycleDoubleCoverConjecture_def : FiveCycleDoubleCoverConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
      (∀ e, ¬ G.IsBridge e) → G.HasKCycleDoubleCover 5 := Iff.rfl
@[simp, grind =] theorem fiveCycleDoubleCoverConjecture_iff : FiveCycleDoubleCoverConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
      (∀ e, ¬ G.IsBridge e) → G.HasKCycleDoubleCover 5 := Iff.rfl

/-- Universe-polymorphic eliminator for `Graph.FiveCycleDoubleCoverConjecture`. -/
theorem FiveCycleDoubleCoverConjecture.hasKCycleDoubleCover (h : FiveCycleDoubleCoverConjecture)
    {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hbr : ∀ e, ¬ G.IsBridge e) : G.HasKCycleDoubleCover 5 := by
  obtain ⟨_, _, H, _, ⟨Φ⟩⟩ := exists_typeZero_iso G
  obtain ⟨CH, hCH⟩ := hasKCycleDoubleCover_iff.mp (h H (iso_not_isBridge Φ hbr))
  obtain ⟨hcyc, hcov⟩ := isKCycleDoubleCover_iff.mp hCH
  refine hasKCycleDoubleCover_iff.mpr ⟨fun i ↦ G.cycleSubgraphOfEdgeSet (Φ.symm.mapEdgeSet E(CH i)),
    isKCycleDoubleCover_iff.mpr
      ⟨fun i ↦ (mapCycleSubgraph_props Φ.symm (hcyc i)).1, fun e he ↦ ?_⟩⟩
  have hmem : ∀ i : Fin 5, e ∈ E(G.cycleSubgraphOfEdgeSet (Φ.symm.mapEdgeSet E(CH i))) ↔
      (Φ.edgeEquiv ⟨e, he⟩).1 ∈ E(CH i) := fun i ↦ by
    rw [(mapCycleSubgraph_props Φ.symm (hcyc i)).2.1]
    exact (Φ.symm.mem_mapEdgeSet_iff E(CH i) ⟨e, he⟩).trans (by rw [symm_edgeEquiv_symm])
  simp_rw [hmem]; exact hcov _ (Φ.edgeEquiv ⟨e, he⟩).2

/-- **Shortest Cycle Cover Conjecture** (Alon--Tarsi 1985; Jamshy--Tarsi 1992; Zhang 1997): every
finite bridgeless loopless multigraph `G` satisfies
`5 * G.shortestCycleCoverLength ≤ 7 * E(G).ncard`. -/
def ShortestCycleCoverConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
    (∀ e, ¬ G.IsBridge e) → 5 * G.shortestCycleCoverLength ≤ 7 * E(G).ncard
/-- Unfolding characterization of `Graph.ShortestCycleCoverConjecture`. -/
theorem shortestCycleCoverConjecture_def : ShortestCycleCoverConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
      (∀ e, ¬ G.IsBridge e) → 5 * G.shortestCycleCoverLength ≤ 7 * E(G).ncard := Iff.rfl
@[simp, grind =] theorem shortestCycleCoverConjecture_iff : ShortestCycleCoverConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
      (∀ e, ¬ G.IsBridge e) → 5 * G.shortestCycleCoverLength ≤ 7 * E(G).ncard := Iff.rfl

/-- Universe-polymorphic eliminator for `Graph.ShortestCycleCoverConjecture`. -/
theorem ShortestCycleCoverConjecture.five_mul_shortestCycleCoverLength_le
    (h : ShortestCycleCoverConjecture) {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hbr : ∀ e, ¬ G.IsBridge e) :
    5 * G.shortestCycleCoverLength ≤ 7 * E(G).ncard := by
  obtain ⟨_, _, H, _, ⟨Φ⟩⟩ := exists_typeZero_iso G
  have hcard : E(G).ncard = E(H).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr Φ.edgeEquiv
  rw [iso_shortestCycleCoverLength_eq Φ, hcard]; exact h H (iso_not_isBridge Φ hbr)

/-- **Zhang's Depth-$2$ Shortest Cycle Cover Conjecture** (Zhang 1997, Conjecture 8.11.6): every
finite $3$-edge-connected loopless multigraph admits a shortest cycle cover of depth at most `2`. -/
def ZhangDepthTwoCycleCoverConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
    G.IsEdgeConnected 3 → ∃ L, G.IsCycleCover L ∧
      cycleCoverLength L = G.shortestCycleCoverLength ∧ G.cycleCoverDepth L ≤ 2
/-- Unfolding characterization of `Graph.ZhangDepthTwoCycleCoverConjecture`. -/
theorem zhangDepthTwoCycleCoverConjecture_def : ZhangDepthTwoCycleCoverConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
      G.IsEdgeConnected 3 → ∃ L, G.IsCycleCover L ∧
        cycleCoverLength L = G.shortestCycleCoverLength ∧ G.cycleCoverDepth L ≤ 2 := Iff.rfl
@[simp, grind =] theorem zhangDepthTwoCycleCoverConjecture_iff :
    ZhangDepthTwoCycleCoverConjecture ↔
      ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
        G.IsEdgeConnected 3 → ∃ L, G.IsCycleCover L ∧
          cycleCoverLength L = G.shortestCycleCoverLength ∧ G.cycleCoverDepth L ≤ 2 := Iff.rfl

/-- Universe-polymorphic eliminator for `Graph.ZhangDepthTwoCycleCoverConjecture`. -/
theorem ZhangDepthTwoCycleCoverConjecture.exists_isCycleCover_depth_le_two
    (h : ZhangDepthTwoCycleCoverConjecture) {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hec : G.IsEdgeConnected 3) :
    ∃ L, G.IsCycleCover L ∧
      cycleCoverLength L = G.shortestCycleCoverLength ∧ G.cycleCoverDepth L ≤ 2 := by
  obtain ⟨_, _, H, _, ⟨Φ⟩⟩ := exists_typeZero_iso G
  obtain ⟨LH, hLHcov, hLHlen, hLHdep⟩ := h H (iso_isEdgeConnected Φ hec)
  have hLHcyc := (isCycleCover_iff.mp hLHcov).1
  refine ⟨LH.map fun C ↦ G.cycleSubgraphOfEdgeSet (Φ.symm.mapEdgeSet E(C)),
    iso_isCycleCover_mapCycle Φ.symm hLHcov,
    (iso_cycleCoverLength_mapCycle Φ.symm hLHcyc).trans
      (hLHlen.trans (iso_shortestCycleCoverLength_eq Φ).symm),
    G.cycleCoverDepth_le_iff.mpr fun e he ↦ ?_⟩
  rw [iso_edgeDepth_mapCycle Φ.symm hLHcyc ⟨e, he⟩]
  exact H.cycleCoverDepth_le_iff.mp hLHdep _ (Φ.symm.edgeEquiv.symm ⟨e, he⟩).2

/-- **Claw-Free $4$-Perfect-Matching Cover Conjecture** (Hakobyan--Mkrtchyan 2019): every finite
claw-free bridgeless loopless $3$-regular multigraph is coverable by four perfect matchings. -/
def ClawFreeFourMatchingCoverConjecture : Prop :=
  ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
    G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → G.toSimpleGraph.IsClawFree →
      G.IsCoverableByPerfectMatchings 4
/-- Unfolding characterization of `Graph.ClawFreeFourMatchingCoverConjecture`. -/
theorem clawFreeFourMatchingCoverConjecture_def : ClawFreeFourMatchingCoverConjecture ↔
    ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
      G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → G.toSimpleGraph.IsClawFree →
        G.IsCoverableByPerfectMatchings 4 := Iff.rfl
@[simp, grind =] theorem clawFreeFourMatchingCoverConjecture_iff :
    ClawFreeFourMatchingCoverConjecture ↔
      ∀ {α β : Type} (G : Graph α β) [Finite V(G)] [G.Loopless],
        G.IsRegularOfDegree 3 → (∀ e, ¬ G.IsBridge e) → G.toSimpleGraph.IsClawFree →
          G.IsCoverableByPerfectMatchings 4 := Iff.rfl

/-- Universe-polymorphic eliminator for `Graph.ClawFreeFourMatchingCoverConjecture`. -/
theorem ClawFreeFourMatchingCoverConjecture.isCoverableByPerfectMatchings
    (h : ClawFreeFourMatchingCoverConjecture) {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [G.Loopless] (hcub : G.IsRegularOfDegree 3) (hbr : ∀ e, ¬ G.IsBridge e)
    (hcf : G.toSimpleGraph.IsClawFree) : G.IsCoverableByPerfectMatchings 4 := by
  have _ : Finite E(G) := hcub.finite_edgeSet.to_subtype
  obtain ⟨_, _, H, _, ⟨Φ⟩⟩ := exists_typeZero_iso G
  have hH_cub : H.IsRegularOfDegree 3 := iso_isRegularOfDegree Φ hcub
  obtain ⟨MH, hMH, hMHcov⟩ := isCoverableByPerfectMatchings_iff.mp
    (h H hH_cub (iso_not_isBridge Φ hbr) (iso_toSimpleGraph_isClawFree Φ hcf))
  refine isCoverableByPerfectMatchings_iff.mpr
    ⟨fun i ↦ Φ.edgeEquiv ⁻¹' MH i,
      fun i ↦ (iso_isHColoring Φ).preimage_isPerfectMatching hcub hH_cub (hMH i), ?_⟩
  ext e; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
  exact Set.mem_iUnion.mp (hMHcov.symm ▸ Set.mem_univ (Φ.edgeEquiv e))

end CubicConjectures

end Graph
