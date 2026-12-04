/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Domination.Basic
public import TauCeti.Combinatorics.Graph.Matching.VertexCover
public import TauCeti.Combinatorics.Graph.Matching.OfSimpleGraph

import TauCeti.Combinatorics.Graph.Matching.Hall
import TauCeti.Combinatorics.Graph.Matching.OrdinaryHall
import TauCeti.Combinatorics.Graph.Matching.Regular
import TauCeti.Combinatorics.Graph.Matching.Coloring
import TauCeti.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.Graph.Regular
import TauCeti.Combinatorics.Graph.LineGraph
import TauCeti.Combinatorics.Graph.Delete
import TauCeti.Combinatorics.Hall.Deficiency
import PaperLib.Combinatorics.Hall.BipartiteMatching
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Capacitated Matching, König–Egerváry, and Vertex-Blowing Interop

Reusable interoperability theorems linking `SimpleGraph` matchings and vertex covers,
multigraph matchings and unit/weighted capacitated matchings, vertex-blowing reductions from
`b`-capacitated matchings to `1`-matchings, König–Egerváry attainment, and fractional
capacitated matchings under standard Lean axioms.

## Main definitions

- Matching equivalences between `SimpleGraph` and `Graph`:
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.simpleGraphMatchingToGraphIsMatchingEquiv`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.matchingFinsetsToGraphIsMatchingEquiv`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.simpleGraphMatchingToSubgraphIsMatchingEquiv`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.simpleGraphMatchingToUnitCapacitatedEquiv`,
  and the finite-set matching equivalence
`PaperLib.Combinatorics.GraphMatchingKonigInterop.simpleGraphMatchingFinsetToGraphIsMatchingEquiv`.
- Vertex-blowing reduction:
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.blowupGraph`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.blowupSide`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.blowupMatchingProj`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.blowupCoverLift`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.blowupCoverProj`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.blowupCoverProjFinset`.
- Fractional matchings:
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.IsFractionalCapacitatedMatching`.

## Main results

- Cardinality and support bridges:
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.matchingEquivUnitCapacitated_card_eq`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.matchingEquivUnitCapacitated_encard_eq`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.matchingEquivUnitCapacitated_symm_ncard_eq`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.matchingEquivUnitCapacitated_symm_encard_eq`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.matchingEquivUnitCapacitated_finset_card_eq`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.perfectMatching_matchingSupport_eq_univ`.
- Weak duality, König–Egerváry attainment, and Hall's condition:
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.capacitatedMatching_vertexCover_capBound`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.isMatchingSet_encard_le_vertexCoverNum`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.konig_ore_deficiency_eq_vertexCoverNum`,
  together with bipartite König–Egerváry and Hall saturation bridges for simple graphs and
  multigraphs.
- Vertex-blowing reductions:
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.blowupMatchingProj_isCapacitatedMatching`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.blowupGraph_capacitatedHall_saturating_iff`,
  and weighted König–Egerváry via vertex blowing.
- Fractional capacitated matchings:
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.isFractionalCapacitatedMatching_div_iff`,
  `PaperLib.Combinatorics.GraphMatchingKonigInterop.deleteEdges_perfectMatching_fractional`,
  fractional weak duality against vertex covers, and regular bipartite saturation.

## References

- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  DOI: `10.1090/chel/367`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*,
  John Wiley & Sons, 1988, DOI: `10.1002/9781118627372`.
- P. Hall, *On Representatives of Subsets*, J. London Math. Soc. 10 (1935), 26–30,
  DOI: `10.1112/jlms/s1-10.37.26`.
- A. L. Dulmage and N. S. Mendelsohn, *Coverings of Bipartite Graphs*,
  Canad. J. Math. 10 (1958), 517–534, DOI: `10.4153/cjm-1958-052-0`.
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace PaperLib.Combinatorics.GraphMatchingKonigInterop

/-! ### 1. Simple-Graph Matchings, Multigraph Matchings, and Unit-Capacitated Matchings -/

section MatchingEquiv

variable {V : Type u}

/-- Edge-set matchings in `Graph.ofSimpleGraph H` correspond to matching sets of `H`. -/
theorem isMatching_ofSimpleGraph_iff_isMatchingSet {H : SimpleGraph V}
    (M : Set E(Graph.ofSimpleGraph H)) :
    (Graph.ofSimpleGraph H).IsMatching M ↔ H.IsMatchingSet (Subtype.val '' M) := by
  rw [Graph.isMatching_def, SimpleGraph.isMatchingSet_iff]
  constructor
  · rintro ⟨_, hdisj⟩
    refine ⟨by rintro _ ⟨e, -, rfl⟩; exact e.2, ?_⟩
    rintro _ ⟨e, heM, rfl⟩ _ ⟨f, hfM, rfl⟩ hef
    rw [Set.disjoint_left]
    intro x hxe hxf
    exact hdisj e heM f hfM (fun h ↦ hef (congrArg Subtype.val h)) x
      ⟨(Graph.inc_ofSimpleGraph H).mpr ⟨e.2, hxe⟩, (Graph.inc_ofSimpleGraph H).mpr ⟨f.2, hxf⟩⟩
  · rintro ⟨_, hpair⟩
    refine ⟨fun e _ x ↦ (Graph.ofSimpleGraph H).not_isLoopAt e x, ?_⟩
    rintro e heM f hfM hef x ⟨hex, hfx⟩
    exact Set.disjoint_left.mp (hpair ⟨e, heM, rfl⟩ ⟨f, hfM, rfl⟩ (fun h ↦ hef (Subtype.ext h)))
      ((Graph.inc_ofSimpleGraph H).mp hex).2 ((Graph.inc_ofSimpleGraph H).mp hfx).2

/-- A set `M : Set (Sym2 V)` is a matching set of `H` iff `M ⊆ H.edgeSet` and its preimage in
`E(Graph.ofSimpleGraph H)` is a multigraph matching. -/
theorem isMatchingSet_iff_ofSimpleGraph_isMatching {H : SimpleGraph V} (M : Set (Sym2 V)) :
    H.IsMatchingSet M ↔ M ⊆ H.edgeSet ∧ (Graph.ofSimpleGraph H).IsMatching (Subtype.val ⁻¹' M) := by
  rw [isMatching_ofSimpleGraph_iff_isMatchingSet, Subtype.image_preimage_coe,
    Graph.edgeSet_ofSimpleGraph]
  exact ⟨fun hM ↦ ⟨hM.1, by rwa [Set.inter_eq_right.mpr hM.1]⟩,
    fun ⟨hs, hM⟩ ↦ by rwa [Set.inter_eq_right.mpr hs] at hM⟩

/-- Equivalence between matching sets of `H` and matchings of `Graph.ofSimpleGraph H`. -/
def simpleGraphMatchingToGraphIsMatchingEquiv (H : SimpleGraph V) :
    {M : Set (Sym2 V) // H.IsMatchingSet M} ≃
      {M : Set E(Graph.ofSimpleGraph H) // (Graph.ofSimpleGraph H).IsMatching M} where
  toFun M := ⟨Subtype.val ⁻¹' M.1, (isMatchingSet_iff_ofSimpleGraph_isMatching M.1).mp M.2 |>.2⟩
  invFun M := ⟨Subtype.val '' M.1, (isMatching_ofSimpleGraph_iff_isMatchingSet M.1).mp M.2⟩
  left_inv M := Subtype.ext <| by
    dsimp only; rw [Subtype.image_preimage_coe, Graph.edgeSet_ofSimpleGraph,
      Set.inter_eq_right.mpr M.2.1]
  right_inv M := Subtype.ext <| Set.preimage_image_eq _ Subtype.val_injective

/-- Forward application of `simpleGraphMatchingToGraphIsMatchingEquiv` is `Subtype.val ⁻¹'`. -/
@[simp]
theorem simpleGraphMatchingToGraphIsMatchingEquiv_apply (H : SimpleGraph V)
    (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    (simpleGraphMatchingToGraphIsMatchingEquiv H M).1 = Subtype.val ⁻¹' M.1 := (rfl)

/-- Inverse application of `simpleGraphMatchingToGraphIsMatchingEquiv` is `Subtype.val ''`. -/
@[simp]
theorem simpleGraphMatchingToGraphIsMatchingEquiv_symm_apply (H : SimpleGraph V)
    (M : {M : Set E(Graph.ofSimpleGraph H) // (Graph.ofSimpleGraph H).IsMatching M}) :
    ((simpleGraphMatchingToGraphIsMatchingEquiv H).symm M).1 = Subtype.val '' M.1 := (rfl)

/-- `simpleGraphMatchingToGraphIsMatchingEquiv` preserves `Set.encard`. -/
theorem encard_simpleGraphMatchingToGraphIsMatchingEquiv (H : SimpleGraph V)
    (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    (simpleGraphMatchingToGraphIsMatchingEquiv H M).1.encard = M.1.encard := by
  have himg : Subtype.val '' (simpleGraphMatchingToGraphIsMatchingEquiv H M).1 = M.1 := by
    rw [simpleGraphMatchingToGraphIsMatchingEquiv_apply, Subtype.image_preimage_coe,
      Graph.edgeSet_ofSimpleGraph, Set.inter_eq_right.mpr M.2.1]
  rw [← himg]
  exact Set.encard_congr (Equiv.Set.image _ _ Subtype.val_injective)

/-- `simpleGraphMatchingToGraphIsMatchingEquiv` preserves `Set.ncard`. -/
theorem ncard_simpleGraphMatchingToGraphIsMatchingEquiv (H : SimpleGraph V)
    (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    (simpleGraphMatchingToGraphIsMatchingEquiv H M).1.ncard = M.1.ncard := by
  rw [Set.ncard_def, Set.ncard_def, encard_simpleGraphMatchingToGraphIsMatchingEquiv]

/-- The inverse of `simpleGraphMatchingToGraphIsMatchingEquiv` preserves `Set.encard`. -/
theorem encard_simpleGraphMatchingToGraphIsMatchingEquiv_symm (H : SimpleGraph V)
    (M : {M : Set E(Graph.ofSimpleGraph H) // (Graph.ofSimpleGraph H).IsMatching M}) :
    ((simpleGraphMatchingToGraphIsMatchingEquiv H).symm M).1.encard = M.1.encard := by
  rw [simpleGraphMatchingToGraphIsMatchingEquiv_symm_apply]
  exact (Set.encard_congr (Equiv.Set.image Subtype.val M.1 Subtype.val_injective)).symm

/-- The inverse of `simpleGraphMatchingToGraphIsMatchingEquiv` preserves `Set.ncard`. -/
theorem ncard_simpleGraphMatchingToGraphIsMatchingEquiv_symm (H : SimpleGraph V)
    (M : {M : Set E(Graph.ofSimpleGraph H) // (Graph.ofSimpleGraph H).IsMatching M}) :
    ((simpleGraphMatchingToGraphIsMatchingEquiv H).symm M).1.ncard = M.1.ncard := by
  rw [Set.ncard_def, Set.ncard_def, encard_simpleGraphMatchingToGraphIsMatchingEquiv_symm]

private def finsetMatchingToGraphMap {H : SimpleGraph V}
    (M : {M : Finset (Sym2 V) // H.IsMatchingSet (M : Set (Sym2 V))}) :
    Finset E(Graph.ofSimpleGraph H) :=
  M.1.attach.map ⟨fun x ↦ ⟨x.1, M.2.1 x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma coe_finsetMatchingToGraphMap {H : SimpleGraph V}
    (M : {M : Finset (Sym2 V) // H.IsMatchingSet (M : Set (Sym2 V))}) :
    (finsetMatchingToGraphMap M : Set E(Graph.ofSimpleGraph H)) =
      Subtype.val ⁻¹' (M.1 : Set (Sym2 V)) := by
  ext e
  simp only [finsetMatchingToGraphMap, Finset.mem_coe, Finset.mem_map, Finset.mem_attach,
    true_and, Set.mem_preimage]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun he ↦ ⟨⟨e.1, he⟩, Subtype.ext rfl⟩⟩

/-- Finset equivalence between matching sets of `H` and edge-set matchings of
`Graph.ofSimpleGraph H`. -/
def simpleGraphMatchingFinsetToGraphIsMatchingEquiv (H : SimpleGraph V) :
    {M : Finset (Sym2 V) // H.IsMatchingSet (M : Set (Sym2 V))} ≃
      {M : Finset E(Graph.ofSimpleGraph H) //
        (Graph.ofSimpleGraph H).IsMatching (M : Set E(Graph.ofSimpleGraph H))} where
  toFun M := ⟨finsetMatchingToGraphMap M, by
    rw [coe_finsetMatchingToGraphMap]
    exact (isMatchingSet_iff_ofSimpleGraph_isMatching (M.1 : Set (Sym2 V))).mp M.2 |>.2⟩
  invFun M := ⟨M.1.map (Function.Embedding.subtype _), by
    rw [Finset.coe_map]
    exact (isMatching_ofSimpleGraph_iff_isMatchingSet (M.1 : Set E(Graph.ofSimpleGraph H))).mp M.2⟩
  left_inv M := Subtype.ext <| Finset.coe_inj.mp <| by
    rw [Finset.coe_map, Function.Embedding.coe_subtype, coe_finsetMatchingToGraphMap,
      Subtype.image_preimage_coe, Graph.edgeSet_ofSimpleGraph, Set.inter_eq_right.mpr M.2.1]
  right_inv M := Subtype.ext <| Finset.coe_inj.mp <| by
    rw [coe_finsetMatchingToGraphMap, Finset.coe_map, Function.Embedding.coe_subtype,
      Set.preimage_image_eq _ Subtype.val_injective]

/-- The inverse finset matching equivalence forgets the edge-set subtype embedding. -/
@[simp]
theorem simpleGraphMatchingFinsetToGraphIsMatchingEquiv_symm_apply (H : SimpleGraph V)
    (M : {M : Finset E(Graph.ofSimpleGraph H) //
      (Graph.ofSimpleGraph H).IsMatching (M : Set E(Graph.ofSimpleGraph H))}) :
    ((simpleGraphMatchingFinsetToGraphIsMatchingEquiv H).symm M).1 =
      M.1.map (Function.Embedding.subtype _) := (rfl)

/-- Membership in `simpleGraphMatchingFinsetToGraphIsMatchingEquiv H M` reduces to `e.1 ∈ M`. -/
@[simp]
theorem mem_simpleGraphMatchingFinsetToGraphIsMatchingEquiv (H : SimpleGraph V)
    (M : {M : Finset (Sym2 V) // H.IsMatchingSet (M : Set (Sym2 V))})
    (e : E(Graph.ofSimpleGraph H)) :
    e ∈ (simpleGraphMatchingFinsetToGraphIsMatchingEquiv H M).1 ↔ e.1 ∈ M.1 := by
  rw [← Finset.mem_coe]
  simp only [simpleGraphMatchingFinsetToGraphIsMatchingEquiv, Equiv.coe_fn_mk,
    coe_finsetMatchingToGraphMap, Set.mem_preimage, Finset.mem_coe]

/-- `simpleGraphMatchingFinsetToGraphIsMatchingEquiv` preserves finset cardinality. -/
theorem card_simpleGraphMatchingFinsetToGraphIsMatchingEquiv (H : SimpleGraph V)
    (M : {M : Finset (Sym2 V) // H.IsMatchingSet (M : Set (Sym2 V))}) :
    (simpleGraphMatchingFinsetToGraphIsMatchingEquiv H M).1.card = M.1.card := by
  simp only [simpleGraphMatchingFinsetToGraphIsMatchingEquiv, finsetMatchingToGraphMap,
    Equiv.coe_fn_mk, Finset.card_map, Finset.card_attach]

/-- The inverse of `simpleGraphMatchingFinsetToGraphIsMatchingEquiv` preserves cardinality. -/
theorem card_simpleGraphMatchingFinsetToGraphIsMatchingEquiv_symm (H : SimpleGraph V)
    (M : {M : Finset E(Graph.ofSimpleGraph H) //
      (Graph.ofSimpleGraph H).IsMatching (M : Set E(Graph.ofSimpleGraph H))}) :
    ((simpleGraphMatchingFinsetToGraphIsMatchingEquiv H).symm M).1.card = M.1.card := by
  rw [simpleGraphMatchingFinsetToGraphIsMatchingEquiv_symm_apply, Finset.card_map]

/-- On finite graphs, `H.matchingFinsets` is equivalent to finite matchings of
`Graph.ofSimpleGraph H`. -/
noncomputable def matchingFinsetsToGraphIsMatchingEquiv [Fintype V] (H : SimpleGraph V) :
    H.matchingFinsets ≃
      {M : Finset E(Graph.ofSimpleGraph H) //
        (Graph.ofSimpleGraph H).IsMatching (M : Set E(Graph.ofSimpleGraph H))} :=
  (Equiv.subtypeEquivRight (fun M ↦ H.mem_matchingFinsets M)).trans
    (simpleGraphMatchingFinsetToGraphIsMatchingEquiv H)

/-- Forward evaluation of `matchingFinsetsToGraphIsMatchingEquiv`. -/
@[simp]
theorem matchingFinsetsToGraphIsMatchingEquiv_apply [Fintype V] (H : SimpleGraph V)
    (M : H.matchingFinsets) :
    (matchingFinsetsToGraphIsMatchingEquiv H M).1 =
      (simpleGraphMatchingFinsetToGraphIsMatchingEquiv H
        ⟨M.1, (H.mem_matchingFinsets M.1).mp M.2⟩).1 :=
  (rfl)

/-- Inverse evaluation of `matchingFinsetsToGraphIsMatchingEquiv` forgets the edge subtype. -/
@[simp]
theorem matchingFinsetsToGraphIsMatchingEquiv_symm_apply [Fintype V] (H : SimpleGraph V)
    (M : {M : Finset E(Graph.ofSimpleGraph H) //
      (Graph.ofSimpleGraph H).IsMatching (M : Set E(Graph.ofSimpleGraph H))}) :
    ((matchingFinsetsToGraphIsMatchingEquiv H).symm M).1 =
      M.1.map (Function.Embedding.subtype _) := (rfl)

/-- Equivalence between `SimpleGraph.IsMatchingSet` and `SimpleGraph.Subgraph.IsMatching`. -/
def simpleGraphMatchingToSubgraphIsMatchingEquiv (H : SimpleGraph V) :
    {M : Set (Sym2 V) // H.IsMatchingSet M} ≃ {S : H.Subgraph // S.IsMatching} :=
  (simpleGraphMatchingToGraphIsMatchingEquiv H).trans (SimpleGraph.matchingEquiv H)

/-- Explicit subgraph formula for `simpleGraphMatchingToSubgraphIsMatchingEquiv`. -/
theorem simpleGraphMatchingToSubgraphIsMatchingEquiv_eq (H : SimpleGraph V)
    (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    (simpleGraphMatchingToSubgraphIsMatchingEquiv H M).1 =
      H.matchingSubgraph (simpleGraphMatchingToGraphIsMatchingEquiv H M).1 := by
  rw [simpleGraphMatchingToSubgraphIsMatchingEquiv, Equiv.trans_apply,
    SimpleGraph.matchingEquiv_apply]

/-- The edge set of `simpleGraphMatchingToSubgraphIsMatchingEquiv H M` recovers `M.1`. -/
theorem edgeSet_simpleGraphMatchingToSubgraphIsMatchingEquiv (H : SimpleGraph V)
    (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    (simpleGraphMatchingToSubgraphIsMatchingEquiv H M).1.edgeSet = M.1 := by
  rw [simpleGraphMatchingToSubgraphIsMatchingEquiv_eq, SimpleGraph.edgeSet_matchingSubgraph,
    simpleGraphMatchingToGraphIsMatchingEquiv_apply, Subtype.image_preimage_coe,
    Graph.edgeSet_ofSimpleGraph, Set.inter_eq_right.mpr M.2.1]

/-- The inverse of `simpleGraphMatchingToSubgraphIsMatchingEquiv` extracts `S.edgeSet`. -/
@[simp]
theorem simpleGraphMatchingToSubgraphIsMatchingEquiv_symm_apply (H : SimpleGraph V)
    (S : {S : H.Subgraph // S.IsMatching}) :
    ((simpleGraphMatchingToSubgraphIsMatchingEquiv H).symm S).1 = S.1.edgeSet := by
  rw [simpleGraphMatchingToSubgraphIsMatchingEquiv, Equiv.symm_trans_apply,
    simpleGraphMatchingToGraphIsMatchingEquiv_symm_apply, SimpleGraph.matchingEquiv_symm_apply,
    ← SimpleGraph.edgeSet_matchingSubgraph, S.1.edgeSet_matchingSubgraph_toGraphEdgeSet]

/-- Equivalence between matching sets of `H` and unit-capacitated matchings on
`Graph.ofSimpleGraph H`. -/
noncomputable def simpleGraphMatchingToUnitCapacitatedEquiv (H : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph H)] :
    {M : Set (Sym2 V) // H.IsMatchingSet M} ≃
      {x : E(Graph.ofSimpleGraph H) → ℕ // (Graph.ofSimpleGraph H).IsCapacitatedMatching 1 x} :=
  (simpleGraphMatchingToGraphIsMatchingEquiv H).trans
    (Graph.ofSimpleGraph H).matchingEquivUnitCapacitated

/-- Forward application of `simpleGraphMatchingToUnitCapacitatedEquiv` is an indicator. -/
@[simp]
theorem simpleGraphMatchingToUnitCapacitatedEquiv_apply (H : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph H)] (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    (simpleGraphMatchingToUnitCapacitatedEquiv H M).1 =
      (Subtype.val ⁻¹' M.1 : Set E(Graph.ofSimpleGraph H)).indicator 1 := by
  rw [simpleGraphMatchingToUnitCapacitatedEquiv, Equiv.trans_apply,
    Graph.matchingEquivUnitCapacitated_apply, simpleGraphMatchingToGraphIsMatchingEquiv_apply]

/-- Inverse application of `simpleGraphMatchingToUnitCapacitatedEquiv` takes the `1`-fiber. -/
@[simp]
theorem simpleGraphMatchingToUnitCapacitatedEquiv_symm_apply (H : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph H)]
    (x : {x : E(Graph.ofSimpleGraph H) → ℕ // (Graph.ofSimpleGraph H).IsCapacitatedMatching 1 x}) :
    ((simpleGraphMatchingToUnitCapacitatedEquiv H).symm x).1 =
      Subtype.val '' {e : E(Graph.ofSimpleGraph H) | x.1 e = 1} := by
  rw [simpleGraphMatchingToUnitCapacitatedEquiv, Equiv.symm_trans_apply,
    simpleGraphMatchingToGraphIsMatchingEquiv_symm_apply,
    Graph.matchingEquivUnitCapacitated_symm_apply]

end MatchingEquiv

/-! ### 2. Cardinality Preservation under `matchingEquivUnitCapacitated` -/

section UnitCapCard

/-- The number of edges of multiplicity `1` in a unit-capacitated matching equals its sum. -/
theorem isCapacitatedMatching_unit_filter_eq_one_card {α : Type u} {β : Type v} {G : Graph α β}
    [Fintype E(G)] {x : E(G) → ℕ} (hx : G.IsCapacitatedMatching 1 x) :
    (Finset.univ.filter fun e : E(G) ↦ x e = 1).card = ∑ e : E(G), x e := by
  rw [hx.sum_eq_card_support]; congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hle := hx.apply_le_one e; omega

variable {α : Type u} {β : Type v} {G : Graph α β} [Fintype E(G)] [G.Loopless]

/-- The total multiplicity of `G.matchingEquivUnitCapacitated M` equals `M.1.ncard`. -/
theorem matchingEquivUnitCapacitated_card_eq (M : {M : Set E(G) // G.IsMatching M}) :
    ∑ e : E(G), (G.matchingEquivUnitCapacitated M).1 e = M.1.ncard := by
  classical
  rw [Graph.matchingEquivUnitCapacitated_apply, Set.ncard_eq_toFinset_card M.1 (Set.toFinite M.1)]
  have hsum : ∑ e : E(G), M.1.indicator (1 : E(G) → ℕ) e =
      (Finset.univ.filter fun e : E(G) ↦ e ∈ M.1).card := by
    calc ∑ e : E(G), M.1.indicator (1 : E(G) → ℕ) e
        = ∑ e : E(G), if e ∈ M.1 then 1 else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by simp [Set.indicator_apply]
      _ = (Finset.univ.filter fun e : E(G) ↦ e ∈ M.1).card := Finset.sum_boole ..
  rw [hsum]; congr 1; ext e; simp

/-- The total multiplicity of `G.matchingEquivUnitCapacitated M` in `ℕ∞` equals `M.1.encard`. -/
theorem matchingEquivUnitCapacitated_encard_eq (M : {M : Set E(G) // G.IsMatching M}) :
    ((∑ e : E(G), (G.matchingEquivUnitCapacitated M).1 e : ℕ) : ℕ∞) = M.1.encard := by
  rw [matchingEquivUnitCapacitated_card_eq, (Set.toFinite M.1).cast_ncard_eq]

/-- Recovering a matching via `matchingEquivUnitCapacitated.symm` preserves `Set.ncard`. -/
theorem matchingEquivUnitCapacitated_symm_ncard_eq
    (x : {x : E(G) → ℕ // G.IsCapacitatedMatching 1 x}) :
    (G.matchingEquivUnitCapacitated.symm x).1.ncard = ∑ e : E(G), x.1 e := by
  simpa using (matchingEquivUnitCapacitated_card_eq (G.matchingEquivUnitCapacitated.symm x)).symm

/-- Recovering a matching via `matchingEquivUnitCapacitated.symm` preserves `Set.encard`. -/
theorem matchingEquivUnitCapacitated_symm_encard_eq
    (x : {x : E(G) → ℕ // G.IsCapacitatedMatching 1 x}) :
    (G.matchingEquivUnitCapacitated.symm x).1.encard = ((∑ e : E(G), x.1 e : ℕ) : ℕ∞) := by
  rw [← (Set.toFinite _).cast_ncard_eq, matchingEquivUnitCapacitated_symm_ncard_eq]

/-- Finset-matching cardinality under `matchingEquivUnitCapacitated`. -/
theorem matchingEquivUnitCapacitated_finset_card_eq (M : Finset E(G))
    (hM : G.IsMatching (M : Set E(G))) :
    ∑ e : E(G), (G.matchingEquivUnitCapacitated ⟨(M : Set E(G)), hM⟩).1 e = M.card := by
  rw [matchingEquivUnitCapacitated_card_eq, Set.ncard_coe_finset]

/-- Finset cardinality of the matching returned by `matchingEquivUnitCapacitated.symm`. -/
theorem matchingEquivUnitCapacitated_symm_finset_card_eq
    (x : {x : E(G) → ℕ // G.IsCapacitatedMatching 1 x})
    [DecidablePred (fun e : E(G) ↦ e ∈ (G.matchingEquivUnitCapacitated.symm x).1)] :
    (Finset.univ.filter fun e : E(G) ↦
      e ∈ (G.matchingEquivUnitCapacitated.symm x).1).card = ∑ e : E(G), x.1 e := by
  rw [← isCapacitatedMatching_unit_filter_eq_one_card x.2]
  congr 1; ext e; simp [Graph.matchingEquivUnitCapacitated_symm_apply]

/-- Total multiplicity under `simpleGraphMatchingToUnitCapacitatedEquiv` equals `M.1.ncard`. -/
theorem sum_simpleGraphMatchingToUnitCapacitatedEquiv {V : Type u} (H : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph H)] (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    ∑ e : E(Graph.ofSimpleGraph H), (simpleGraphMatchingToUnitCapacitatedEquiv H M).1 e =
      M.1.ncard := by
  rw [simpleGraphMatchingToUnitCapacitatedEquiv, Equiv.trans_apply,
    matchingEquivUnitCapacitated_card_eq, ncard_simpleGraphMatchingToGraphIsMatchingEquiv]

end UnitCapCard

/-! ### 3. Perfect Matching Support and Simple-Graph / Subgraph Characterizations -/

section PerfectSupport

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A multigraph matching `M` is perfect if and only if its vertex support equals `V(G)`. -/
theorem isPerfectMatching_iff_matchingSupport_eq_vertexSet {M : Set E(G)} :
    G.IsPerfectMatching M ↔ G.IsMatching M ∧ G.matchingSupport M = V(G) := by
  rw [Graph.isPerfectMatching_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.Subset.antisymm G.matchingSupport_subset_vertexSet
    fun x hx ↦ (Graph.mem_matchingSupport).mpr (h ⟨x, hx⟩), fun h x ↦ ?_⟩
  have hx : (x : α) ∈ G.matchingSupport M := by rw [h]; exact x.2
  rwa [Graph.mem_matchingSupport] at hx

/-- If `V(G) = Set.univ`, any perfect matching has full support `Set.univ`. -/
theorem perfectMatching_matchingSupport_eq_univ (hV : V(G) = Set.univ) {M : Set E(G)}
    (hM : G.IsPerfectMatching M) : G.matchingSupport M = Set.univ := by
  rw [(isPerfectMatching_iff_matchingSupport_eq_vertexSet.mp hM).2, hV]

/-- In `Graph.ofSimpleGraph H`, `M` is perfect iff it is a matching with support `Set.univ`. -/
theorem isPerfectMatching_ofSimpleGraph_iff_matchingSupport_eq_univ {V : Type u}
    {H : SimpleGraph V} {M : Set E(Graph.ofSimpleGraph H)} :
    (Graph.ofSimpleGraph H).IsPerfectMatching M ↔
      (Graph.ofSimpleGraph H).IsMatching M ∧
        (Graph.ofSimpleGraph H).matchingSupport M = Set.univ := by
  rw [isPerfectMatching_iff_matchingSupport_eq_vertexSet, Graph.vertexSet_ofSimpleGraph]

/-- The matching support of `M` in `Graph.ofSimpleGraph H` is the union of its edge endpoints. -/
theorem matchingSupport_ofSimpleGraph_eq_iUnion {V : Type u} {H : SimpleGraph V}
    (M : Set E(Graph.ofSimpleGraph H)) :
    (Graph.ofSimpleGraph H).matchingSupport M = ⋃ e ∈ M, (e.1 : Set V) := by
  ext x; simp only [Graph.mem_matchingSupport, Graph.inc_ofSimpleGraph, Set.mem_iUnion,
    SetLike.mem_coe, exists_prop]
  exact ⟨fun ⟨e, he, _, hxe⟩ ↦ ⟨e, he, hxe⟩, fun ⟨e, he, hxe⟩ ↦ ⟨e, he, e.2, hxe⟩⟩

/-- A `SimpleGraph.IsMatchingSet` yields a `Subgraph.IsPerfectMatching` iff its image in
`Graph.ofSimpleGraph H` is a `Graph.IsPerfectMatching`. -/
theorem simpleGraphMatching_isPerfectMatching_iff_subgraph {V : Type u} {H : SimpleGraph V}
    (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    (simpleGraphMatchingToSubgraphIsMatchingEquiv H M).1.IsPerfectMatching ↔
      (Graph.ofSimpleGraph H).IsPerfectMatching
        (simpleGraphMatchingToGraphIsMatchingEquiv H M).1 := by
  rw [simpleGraphMatchingToSubgraphIsMatchingEquiv_eq,
    SimpleGraph.matchingSubgraph_isPerfectMatching_iff]

/-- A `SimpleGraph.IsMatchingSet` yields a `Subgraph.IsPerfectMatching` iff its pairs cover `V`. -/
theorem simpleGraphMatching_isPerfectMatching_iff_biUnion_eq_univ {V : Type u} {H : SimpleGraph V}
    (M : {M : Set (Sym2 V) // H.IsMatchingSet M}) :
    (simpleGraphMatchingToSubgraphIsMatchingEquiv H M).1.IsPerfectMatching ↔
      (⋃ e ∈ M.1, (e : Set V)) = Set.univ := by
  rw [simpleGraphMatching_isPerfectMatching_iff_subgraph,
    isPerfectMatching_ofSimpleGraph_iff_matchingSupport_eq_univ,
    and_iff_right (simpleGraphMatchingToGraphIsMatchingEquiv H M).2,
    matchingSupport_ofSimpleGraph_eq_iUnion, simpleGraphMatchingToGraphIsMatchingEquiv_apply]
  have heq : (⋃ e ∈ (Subtype.val ⁻¹' M.1 : Set E(Graph.ofSimpleGraph H)), (e.1 : Set V)) =
      ⋃ e ∈ M.1, (e : Set V) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe, exists_prop]
    exact ⟨fun ⟨e, he, hx⟩ ↦ ⟨e.1, he, hx⟩, fun ⟨e, he, hx⟩ ↦ ⟨⟨e, M.2.1 he⟩, he, hx⟩⟩
  rw [heq]

/-- A unit-capacitated matching saturating every actual vertex corresponds to a perfect matching. -/
theorem isPerfectMatching_of_unitCapacitated_saturating [Fintype E(G)] [G.Loopless]
    {x : {x : E(G) → ℕ // G.IsCapacitatedMatching 1 x}}
    (hsat : ∀ v : V(G), ∑ e ∈ G.incidentEdges {v}, x.1 e = 1) :
    G.IsPerfectMatching (G.matchingEquivUnitCapacitated.symm x).1 := by
  have hperf := Graph.isPerfectMatching_of_sum_incidentEdges_eq_one hsat
  have hset : {e : E(G) | x.1 e ≠ 0} = (G.matchingEquivUnitCapacitated.symm x).1 := by
    rw [Graph.matchingEquivUnitCapacitated_symm_apply]
    ext e; have hle := x.2.apply_le_one e; simp only [Set.mem_ofPred_eq]; omega
  rwa [hset] at hperf

end PerfectSupport

/-! ### 4. Weak Duality and König–Egerváry Attainment -/

section WeakDualityAndKonig

private lemma exists_sym2_of_isLink {α : Type u} {β : Type v} {G : Graph α β} (e : E(G)) :
    ∃ x y : V(G), G.IsLink e.1 x.1 y.1 := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
  exact ⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy⟩

/-- If `G` has finitely many actual edges, then `G.toSimpleGraph` has finitely many edges. -/
theorem finite_edgeSet_toSimpleGraph {α : Type u} {β : Type v} {G : Graph α β} [Finite E(G)] :
    G.toSimpleGraph.edgeSet.Finite := by
  classical
  let f : E(G) → Sym2 V(G) := fun e ↦
    s((exists_sym2_of_isLink e).choose, (exists_sym2_of_isLink e).choose_spec.choose)
  refine (Set.finite_range f).subset fun p hp ↦ ?_
  induction p using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, Graph.toSimpleGraph_adj] at hp
    obtain ⟨e, he⟩ := hp.2; refine ⟨⟨e, he.edge_mem⟩, ?_⟩; dsimp only [f]
    have hxy := (exists_sym2_of_isLink ⟨e, he.edge_mem⟩).choose_spec.choose_spec
    rcases he.eq_and_eq_or_eq_and_eq hxy with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hux.symm, Subtype.ext hvy.symm⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hvx.symm, Subtype.ext huy.symm⟩)

private lemma exists_minVertexCover_toSimpleGraph {α : Type u} {β : Type v} {G : Graph α β}
    [Finite E(G)] :
    ∃ C : Finset V(G), G.toSimpleGraph.IsVertexCover (C : Set V(G)) ∧
      C.card = G.toSimpleGraph.vertexCoverNum.toNat := by
  obtain ⟨C, hCnum, hC⟩ := G.toSimpleGraph.vertexCoverNum_exists
  have hne : G.toSimpleGraph.vertexCoverNum ≠ ⊤ :=
    SimpleGraph.vertexCoverNum_ne_top_of_finite_edgeSet finite_edgeSet_toSimpleGraph
  have hCf : C.Finite := Set.encard_ne_top_iff.mp (hCnum ▸ hne)
  exact ⟨hCf.toFinset, by simpa [hCf.coe_toFinset] using hC, by
    rw [← ENat.natCast_inj, ← Set.ncard_coe_finset, hCf.coe_toFinset,
      hCf.cast_ncard_eq, hCnum, ENat.natCast_toNat hne]⟩

/-- Weighted weak duality for `IsCapacitatedMatching` against `G.toSimpleGraph.IsVertexCover`. -/
theorem capacitatedMatching_vertexCover_capBound {α : Type u} {β : Type v} {G : Graph α β}
    [Fintype E(G)] [G.Loopless] {b : V(G) → ℕ} {x : E(G) → ℕ}
    (hx : G.IsCapacitatedMatching b x) {C : Finset V(G)}
    (hC : G.toSimpleGraph.IsVertexCover (C : Set V(G))) :
    ∑ e : E(G), x e ≤ ∑ v ∈ C, b v :=
  hx.sum_le_sum_of_isVertexCover (Graph.isVertexCover_toSimpleGraph_iff.mp hC)

/-- Uniform capacity `k` weak duality against `G.toSimpleGraph.vertexCoverNum.toNat`. -/
theorem capacitatedMatching_const_le_mul_vertexCoverNum {α : Type u} {β : Type v} {G : Graph α β}
    [Fintype E(G)] [G.Loopless] (k : ℕ) {x : E(G) → ℕ}
    (hx : G.IsCapacitatedMatching (fun _ ↦ k) x) :
    ∑ e : E(G), x e ≤ k * G.toSimpleGraph.vertexCoverNum.toNat := by
  obtain ⟨C, hC, hcard⟩ := @exists_minVertexCover_toSimpleGraph _ _ G _
  simpa [Finset.sum_const, smul_eq_mul, hcard, Nat.mul_comm] using
    capacitatedMatching_vertexCover_capBound hx hC

/-- Weighted weak duality on `Graph.ofSimpleGraph H` against `H.IsVertexCover`. -/
theorem capacitatedMatching_ofSimpleGraph_vertexCover_capBound {V : Type u} {H : SimpleGraph V}
    [Fintype E(Graph.ofSimpleGraph H)] {b : V → ℕ} {x : E(Graph.ofSimpleGraph H) → ℕ}
    (hx : (Graph.ofSimpleGraph H).IsCapacitatedMatching (fun v ↦ b v.1) x) {C : Finset V}
    (hC : H.IsVertexCover (C : Set V)) :
    ∑ e : E(Graph.ofSimpleGraph H), x e ≤ ∑ v ∈ C, b v := by
  let C' : Finset V(Graph.ofSimpleGraph H) :=
    C.map ⟨fun v ↦ ⟨v, Set.mem_univ v⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  have hC'_coe : (C' : Set V(Graph.ofSimpleGraph H)) = Subtype.val ⁻¹' (C : Set V) := by
    ext v; simp only [C', Finset.mem_coe, Finset.mem_map, Set.mem_preimage]
    exact ⟨fun ⟨_, hw, hwv⟩ ↦ hwv ▸ hw, fun hv ↦ ⟨v.1, hv, Subtype.ext rfl⟩⟩
  have hC' : (Graph.ofSimpleGraph H).IsVertexCover (C' : Set V(Graph.ofSimpleGraph H)) := by
    rw [hC'_coe]; exact SimpleGraph.isVertexCover_ofSimpleGraph_preimage_iff.mpr hC
  exact (hx.sum_le_sum_of_isVertexCover hC').trans_eq (by dsimp only [C']; rw [Finset.sum_map]; rfl)

/-- Weak duality for `SimpleGraph.IsMatchingSet` against `SimpleGraph.IsVertexCover` in `ℕ∞`. -/
theorem isMatchingSet_encard_le_vertexCover {V : Type u} {H : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : H.IsMatchingSet M) {C : Set V} (hC : H.IsVertexCover C) : M.encard ≤ C.encard := by
  have hchoose : ∀ e : M, ∃ v : C, v.1 ∈ (e.1 : Set V) := fun e ↦ by
    have he : e.1 ∈ H.edgeSet := hM.1 e.2
    induction he_eq : e.1 using Sym2.inductionOn with
    | _ x y =>
      rcases hC (by simpa [he_eq] using he) with hx | hy
      · exact ⟨⟨x, hx⟩, by simp⟩
      · exact ⟨⟨y, hy⟩, by simp⟩
  choose f hf using hchoose
  have hinj : Function.Injective f := fun e₁ e₂ hfe ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hM.2 e₁.2 e₂.2 (fun h ↦ hne (Subtype.ext h)))
      (hf e₁) (hfe ▸ hf e₂)
  simpa using Function.Embedding.encard_le ⟨f, hinj⟩

/-- Weak duality for `SimpleGraph.IsMatchingSet` against `SimpleGraph.vertexCoverNum`. -/
theorem isMatchingSet_encard_le_vertexCoverNum {V : Type u} {H : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : H.IsMatchingSet M) : M.encard ≤ H.vertexCoverNum := by
  obtain ⟨C, hCnum, hC⟩ := H.vertexCoverNum_exists
  exact (isMatchingSet_encard_le_vertexCover hM hC).trans_eq hCnum

/-- Weak duality for `SimpleGraph.IsMatchingSet` against a finite vertex cover in `ℕ`. -/
theorem isMatchingSet_ncard_le_vertexCover_card {V : Type u} {H : SimpleGraph V}
    {M : Set (Sym2 V)} (hM : H.IsMatchingSet M) {C : Finset V} (hC : H.IsVertexCover (C : Set V)) :
    M.ncard ≤ C.card := by
  have hle : M.encard ≤ (C.card : ℕ∞) := by
    rw [← Set.ncard_coe_finset C, (Finset.finite_toSet C).cast_ncard_eq]
    exact isMatchingSet_encard_le_vertexCover hM hC
  have hfin : M.Finite := Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  rwa [← ENat.natCast_le_natCast, hfin.cast_ncard_eq]

/-- Weak duality for `SimpleGraph.IsMatchingSet` against `SimpleGraph.vertexCoverNum.toNat`. -/
theorem isMatchingSet_ncard_le_vertexCoverNum_toNat {V : Type u} {H : SimpleGraph V}
    (hfin : H.edgeSet.Finite) {M : Set (Sym2 V)} (hM : H.IsMatchingSet M) :
    M.ncard ≤ H.vertexCoverNum.toNat := by
  have hne : H.vertexCoverNum ≠ ⊤ := SimpleGraph.vertexCoverNum_ne_top_of_finite_edgeSet hfin
  have hle := isMatchingSet_encard_le_vertexCoverNum hM
  have hMf : M.Finite := Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top hne hle)
  rwa [← ENat.natCast_le_natCast, hMf.cast_ncard_eq, ENat.natCast_toNat hne]

/-- König–Egerváry on a bipartite multigraph `G` against `G.toSimpleGraph.vertexCoverNum`. -/
theorem graph_isBipartition_konig_isMatching_vertexCoverNum {α : Type u} {β : Type v}
    {G : Graph α β} [Finite E(G)] {L R : Finset V(G)} (hLR : G.IsBipartition L R) :
    ∃ M : Set E(G), G.IsMatching M ∧ M.encard = G.toSimpleGraph.vertexCoverNum := by
  have := Fintype.ofFinite E(G); have := hLR.loopless
  obtain ⟨x, hx, hsum⟩ := hLR.exists_isCapacitatedMatching_sum_eq_vertexCoverNum
  exact ⟨_, (G.matchingEquivUnitCapacitated.symm ⟨x, hx⟩).2,
    (matchingEquivUnitCapacitated_symm_encard_eq ⟨x, hx⟩).trans hsum⟩

/-- König–Egerváry on a bipartite multigraph `G` producing matching and vertex cover of equal
cardinality. -/
theorem graph_isBipartition_konig_isMatching_isVertexCover {α : Type u} {β : Type v}
    {G : Graph α β} [Finite E(G)] {L R : Finset V(G)} (hLR : G.IsBipartition L R) :
    ∃ (M : Set E(G)) (C : Finset V(G)),
      G.IsMatching M ∧ G.toSimpleGraph.IsVertexCover (C : Set V(G)) ∧ M.ncard = C.card := by
  have := Fintype.ofFinite E(G); have := hLR.loopless
  obtain ⟨x, C, hx, hC, hxC⟩ := hLR.exists_isCapacitatedMatching_isVertexCover_sum_eq (fun _ ↦ 1)
  exact ⟨_, C, (G.matchingEquivUnitCapacitated.symm ⟨x, hx⟩).2, hC.toSimpleGraph, by
    rw [matchingEquivUnitCapacitated_symm_ncard_eq, hxC]; simp⟩

/-- König–Egerváry theorem on a finite bipartite `SimpleGraph H` in `IsMatchingSet` form. -/
theorem simpleGraph_isBipartite_konig_isMatchingSet_vertexCoverNum {V : Type u} [Finite V]
    {H : SimpleGraph V} (hH : H.IsBipartite) :
    ∃ M : Set (Sym2 V), H.IsMatchingSet M ∧ M.encard = H.vertexCoverNum := by
  classical
  have := Fintype.ofFinite V; have := Fintype.ofFinite E(Graph.ofSimpleGraph H)
  obtain ⟨L, R, hLR⟩ := hH.exists_isBipartition_ofSimpleGraph
  obtain ⟨M, hM, hcard⟩ := graph_isBipartition_konig_isMatching_vertexCoverNum hLR
  let M' := (simpleGraphMatchingToGraphIsMatchingEquiv H).symm ⟨M, hM⟩
  exact ⟨M'.1, M'.2, (encard_simpleGraphMatchingToGraphIsMatchingEquiv_symm H ⟨M, hM⟩).trans
    (hcard.trans (SimpleGraph.vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso H)))⟩

/-- König–Egerváry on a finite bipartite `SimpleGraph H` in `Subgraph.IsMatching` form. -/
theorem simpleGraph_isBipartite_konig_subgraph_vertexCoverNum {V : Type u} [Finite V]
    {H : SimpleGraph V} (hH : H.IsBipartite) :
    ∃ S : H.Subgraph, S.IsMatching ∧ S.edgeSet.encard = H.vertexCoverNum := by
  obtain ⟨M, hM, hcard⟩ := simpleGraph_isBipartite_konig_isMatchingSet_vertexCoverNum hH
  let S := simpleGraphMatchingToSubgraphIsMatchingEquiv H ⟨M, hM⟩
  exact ⟨S.1, S.2, by rw [edgeSet_simpleGraphMatchingToSubgraphIsMatchingEquiv, hcard]⟩

/-- König–Egerváry on a finite bipartite `SimpleGraph H` producing a finite matching set and a
finite vertex cover of equal cardinality attaining `H.vertexCoverNum`. -/
theorem simpleGraph_isBipartite_konig_isMatchingSet_isVertexCover {V : Type u} [Finite V]
    {H : SimpleGraph V} (hH : H.IsBipartite) :
    ∃ (M : Finset (Sym2 V)) (C : Finset V),
      H.IsMatchingSet (M : Set (Sym2 V)) ∧ H.IsVertexCover (C : Set V) ∧
      M.card = C.card ∧ (C.card : ℕ∞) = H.vertexCoverNum := by
  classical
  have := Fintype.ofFinite V; have := Fintype.ofFinite E(Graph.ofSimpleGraph H)
  obtain ⟨L, R, hLR⟩ := hH.exists_isBipartition_ofSimpleGraph
  obtain ⟨M₀, C₀, hM₀, hC₀, hcard⟩ := graph_isBipartition_konig_isMatching_isVertexCover hLR
  let M' := (simpleGraphMatchingToGraphIsMatchingEquiv H).symm ⟨M₀, hM₀⟩
  let M : Finset (Sym2 V) := (Set.toFinite M'.1).toFinset
  let C : Finset V := C₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hMcoe : (M : Set (Sym2 V)) = M'.1 := (Set.toFinite M'.1).coe_toFinset
  have hCcoe : (C : Set V) = Subtype.val '' (C₀ : Set V(Graph.ofSimpleGraph H)) := by
    ext v; simp [C]
  have hCvc : H.IsVertexCover (C : Set V) := by
    rw [hCcoe]; exact SimpleGraph.isVertexCover_ofSimpleGraph_image_iff.mpr
      (Graph.isVertexCover_toSimpleGraph_iff.mp hC₀)
  have hMcard : M.card = C.card := by
    rw [← Set.ncard_coe_finset, hMcoe, ncard_simpleGraphMatchingToGraphIsMatchingEquiv_symm,
      hcard, Finset.card_map]
  have hCnum : (C.card : ℕ∞) = H.vertexCoverNum := by
    have hMle : (M.card : ℕ∞) ≤ H.vertexCoverNum := by
      rw [← Set.ncard_coe_finset M, (Finset.finite_toSet M).cast_ncard_eq]
      exact isMatchingSet_encard_le_vertexCoverNum (hMcoe ▸ M'.2)
    have hCle : H.vertexCoverNum ≤ (C.card : ℕ∞) := by
      rw [← Set.ncard_coe_finset C, (Finset.finite_toSet C).cast_ncard_eq]
      exact hCvc.vertexCoverNum_le
    exact le_antisymm (hMcard ▸ hMle) hCle
  exact ⟨M, C, hMcoe ▸ M'.2, hCvc, hMcard, hCnum⟩

/-- `IsGreatest` formulation of König–Egerváry on a bipartite multigraph `G`. -/
theorem graph_isBipartition_isGreatest_card_isMatching_eq_vertexCoverNum {α : Type u} {β : Type v}
    {G : Graph α β} [Finite E(G)] {L R : Finset V(G)} (hLR : G.IsBipartition L R) :
    IsGreatest {n : ℕ | ∃ M : Finset E(G), G.IsMatching (M : Set E(G)) ∧ M.card = n}
      G.toSimpleGraph.vertexCoverNum.toNat := by
  classical
  have := Fintype.ofFinite E(G); have := hLR.loopless
  refine ⟨?_, fun n ⟨M, hM, hMn⟩ ↦ ?_⟩
  · obtain ⟨M, hM, hcard⟩ := graph_isBipartition_konig_isMatching_vertexCoverNum hLR
    let Mf : Finset E(G) := (Set.toFinite M).toFinset
    have hMf : (Mf : Set E(G)) = M := (Set.toFinite M).coe_toFinset
    exact ⟨Mf, hMf ▸ hM, by rw [← Set.ncard_coe_finset, hMf, Set.ncard_def, hcard]⟩
  · subst hMn
    simpa [Set.indicator_apply] using capacitatedMatching_const_le_mul_vertexCoverNum 1
      (Graph.IsMatching.isCapacitatedMatching_indicator hM)

/-- König–Ore deficiency equals `L.card - vertexCoverNum.toNat` in a finite bipartite multigraph. -/
theorem konig_ore_deficiency_eq_vertexCoverNum {α : Type u} {β : Type v} {G : Graph α β}
    [Finite E(G)] {L R : Finset V(G)} (hLR : G.IsBipartition L R) :
    L.card - L.powerset.sup (fun S ↦ S.card - (G.neighborsIn S R).card) =
      G.toSimpleGraph.vertexCoverNum.toNat :=
  (hLR.isGreatest_card_isMatching).unique
    (graph_isBipartition_isGreatest_card_isMatching_eq_vertexCoverNum hLR)

/-- Bridge between Hall's condition on a `SimpleGraph` bipartition `(U, W)` and matchings
saturating `U`. -/
theorem simpleGraph_isBipartiteWith_hall_iff_exists_isMatchingSet_saturating {V : Type u}
    {H : SimpleGraph V} [DecidableEq V] [DecidableRel H.Adj] {U W : Finset V}
    (hbip : H.IsBipartiteWith (U : Set V) (W : Set V)) :
    (∃ M : Set (Sym2 V), H.IsMatchingSet M ∧ ∀ u ∈ U, ∃ e ∈ M, u ∈ (e : Set V)) ↔
      ∀ S : Finset U, S.card ≤ (S.biUnion fun u : U ↦ W.filter fun w ↦ H.Adj u.1 w).card := by
  let t : U → Finset V := fun u ↦ W.filter fun w ↦ H.Adj u.1 w
  classical
  have hHall_def : (∀ S : Finset U, S.card ≤ (S.biUnion t).card) ↔
      ∃ m : V → V, (∀ u ∈ U, m u ∈ W ∧ H.Adj u (m u)) ∧ Set.InjOn m (U : Set V) := by
    rw [← Finset.hallDeficiency_eq_zero_iff t, Finset.hallDeficiency_eq_zero_iff_existsInjective t]
    refine ⟨fun ⟨f, hfinj, hft⟩ ↦ ⟨fun u ↦ if hu : u ∈ U then f ⟨u, hu⟩ else u,
      fun u hu ↦ by simpa [t, hu] using hft ⟨u, hu⟩, fun u₁ hu₁ u₂ hu₂ heq ↦ by
        dsimp only at heq; simp only [Finset.mem_coe] at hu₁ hu₂; split_ifs at heq
        exact congrArg Subtype.val (hfinj heq)⟩,
      fun ⟨m, hmap, hinj⟩ ↦ ⟨fun u ↦ m u.1, fun u₁ u₂ h ↦ Subtype.ext (hinj u₁.2 u₂.2 h),
        fun u ↦ by simpa [t] using hmap u.1 u.2⟩⟩
  rw [hHall_def]; simp_rw [← SimpleGraph.isOneToRMasterMap_one_iff]
  rw [← hbip.exists_isMatching_iff_exists_isOneToRMasterMap_one]
  refine ⟨fun ⟨M, hM, hsat⟩ ↦ ⟨_, (simpleGraphMatchingToSubgraphIsMatchingEquiv H ⟨M, hM⟩).2,
    fun u hu ↦ ?_⟩, fun ⟨S, hS, hU⟩ ↦ ⟨_, ((simpleGraphMatchingToSubgraphIsMatchingEquiv H).symm
      ⟨S, hS⟩).2, fun u hu ↦ ?_⟩⟩
  · obtain ⟨e, heM, hue⟩ := hsat u hu
    rw [simpleGraphMatchingToSubgraphIsMatchingEquiv_eq]
    exact SimpleGraph.mem_matchingSubgraph_verts.mpr
      ⟨⟨e, hM.1 heM⟩, by rw [simpleGraphMatchingToGraphIsMatchingEquiv_apply]; exact heM, hue⟩
  · obtain ⟨w, hwu⟩ := hS (hU hu)
    exact ⟨s(u, w), by rw [simpleGraphMatchingToSubgraphIsMatchingEquiv_symm_apply]; exact hwu.1,
      by simp⟩

end WeakDualityAndKonig

/-! ### 5. Vertex-Blowing Reduction of Capacitated Matchings -/

section BlowupReduction

variable {α : Type u} {β : Type v}

/-- The vertex-blowing multigraph `blowupGraph G b` replaces each actual vertex `v : V(G)` by
`b v` independent copies `(v, i)` (`i : Fin (b v)`). -/
@[expose] def blowupGraph (G : Graph α β) (b : V(G) → ℕ) :
    Graph (Σ v : V(G), Fin (b v)) (E(G) × Sym2 (Σ v : V(G), Fin (b v))) where
  vertexSet := Set.univ
  IsLink m x y := x ≠ y ∧ m.2 = s(x, y) ∧ G.IsLink m.1.1 x.1.1 y.1.1
  isLink_symm m _ := ⟨fun x y ⟨hne, hp, hlink⟩ ↦
    ⟨hne.symm, hp.trans Sym2.eq_swap, hlink.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink m x y v w hxy hvw :=
    (Sym2.eq_iff.mp (hxy.2.1.symm.trans hvw.2.1)).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)

/-- The vertex set of `blowupGraph G b` is `Set.univ`. -/
@[simp]
theorem vertexSet_blowupGraph (G : Graph α β) (b : V(G) → ℕ) :
    V(blowupGraph G b) = Set.univ := (rfl)

/-- Binary incidence characterization for `blowupGraph G b`. -/
@[simp]
theorem blowupGraph_isLink (G : Graph α β) (b : V(G) → ℕ)
    {m : E(G) × Sym2 (Σ v : V(G), Fin (b v))} {x y : Σ v : V(G), Fin (b v)} :
    (blowupGraph G b).IsLink m x y ↔ x ≠ y ∧ m.2 = s(x, y) ∧ G.IsLink m.1.1 x.1.1 y.1.1 :=
  Iff.rfl

/-- `blowupGraph G b` is always loopless. -/
theorem blowupGraph_loopless (G : Graph α β) (b : V(G) → ℕ) : (blowupGraph G b).Loopless :=
  ⟨fun _ _ h ↦ h.1 rfl⟩

/-- If `G` has finitely many actual edges, then `blowupGraph G b` has finitely many edges. -/
theorem finite_edgeSet_blowupGraph {G : Graph α β} [Finite E(G)] (b : V(G) → ℕ) :
    Finite E(blowupGraph G b) := by
  classical
  let ends (e : E(G)) : V(G) × V(G) :=
    ((exists_sym2_of_isLink e).choose, (exists_sym2_of_isLink e).choose_spec.choose)
  have hends (e : E(G)) : G.IsLink e.1 (ends e).1.1 (ends e).2.1 :=
    (exists_sym2_of_isLink e).choose_spec.choose_spec
  let f : (Σ e : E(G), Fin (b (ends e).1) × Fin (b (ends e).2)) →
      E(G) × Sym2 (Σ v : V(G), Fin (b v)) :=
    fun z ↦ (z.1, s(⟨(ends z.1).1, z.2.1⟩, ⟨(ends z.1).2, z.2.2⟩))
  refine (Set.finite_range f).subset fun m hm ↦ ?_
  obtain ⟨⟨x1, xi⟩, ⟨y1, yi⟩, -, hmp, hlink⟩ := hm
  rcases hlink.eq_and_eq_or_eq_and_eq (hends m.1) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain rfl : x1 = (ends m.1).1 := Subtype.ext hx
    obtain rfl : y1 = (ends m.1).2 := Subtype.ext hy
    exact ⟨⟨m.1, (xi, yi)⟩, Prod.ext rfl hmp.symm⟩
  · obtain rfl : x1 = (ends m.1).2 := Subtype.ext hx
    obtain rfl : y1 = (ends m.1).1 := Subtype.ext hy
    exact ⟨⟨m.1, (yi, xi)⟩, Prod.ext rfl (hmp.trans Sym2.eq_swap).symm⟩

/-- The blown-up finset of vertices over a vertex finset `S : Finset V(G)`. -/
def blowupSide (G : Graph α β) (b : V(G) → ℕ) (S : Finset V(G)) :
    Finset V(blowupGraph G b) :=
  (S.sigma fun v ↦ (Finset.univ : Finset (Fin (b v)))).map
    ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, fun _ _ h ↦ congrArg Subtype.val h⟩

/-- Membership in `blowupSide G b S` reduces to `x.1.1 ∈ S`. -/
@[simp]
theorem mem_blowupSide (G : Graph α β) (b : V(G) → ℕ) (S : Finset V(G)) {x : V(blowupGraph G b)} :
    x ∈ blowupSide G b S ↔ x.1.1 ∈ S := by
  simp only [blowupSide, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, and_true]
  exact ⟨fun ⟨_, hz, hzx⟩ ↦ hzx ▸ hz, fun hx ↦ ⟨x.1, hx, Subtype.ext rfl⟩⟩

/-- Cardinality of `blowupSide G b S` equals `∑ v ∈ S, b v`. -/
theorem card_blowupSide (G : Graph α β) (b : V(G) → ℕ) (S : Finset V(G)) :
    (blowupSide G b S).card = ∑ v ∈ S, b v := by simp [blowupSide]

/-- Bipartitions lift along vertex blowing. -/
theorem IsBipartition.blowupGraph {G : Graph α β} {L R : Finset V(G)}
    (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    (blowupGraph G b).IsBipartition (blowupSide G b L) (blowupSide G b R) where
  disjoint := Finset.disjoint_left.mpr fun x hxL hxR ↦
    Finset.disjoint_left.mp hLR.disjoint ((mem_blowupSide G b L).mp hxL)
      ((mem_blowupSide G b R).mp hxR)
  mem_or_mem x := by simpa [mem_blowupSide] using hLR.mem_or_mem x.1.1
  isLink {m x y} h := by
    rcases hLR.isLink ((blowupGraph_isLink G b).mp h).2.2 with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
    · exact Or.inl ⟨(mem_blowupSide G b L).mpr hxL, (mem_blowupSide G b R).mpr hyR⟩
    · exact Or.inr ⟨(mem_blowupSide G b R).mpr hxR, (mem_blowupSide G b L).mpr hyL⟩

/-- Project a matching `M` of `blowupGraph G b` down to edge multiplicities on `G`. -/
noncomputable def blowupMatchingProj (G : Graph α β) (b : V(G) → ℕ)
    (M : Set E(blowupGraph G b)) (e : E(G)) : ℕ :=
  ({m : E(blowupGraph G b) | m ∈ M ∧ m.1.1 = e}).ncard

/-- Definitional formula for `blowupMatchingProj`. -/
theorem blowupMatchingProj_def (G : Graph α β) (b : V(G) → ℕ)
    (M : Set E(blowupGraph G b)) (e : E(G)) :
    blowupMatchingProj G b M e = ({m : E(blowupGraph G b) | m ∈ M ∧ m.1.1 = e}).ncard := (rfl)

private lemma blowupMatchingProj_eq_card_filter {G : Graph α β} (b : V(G) → ℕ)
    [Fintype E(blowupGraph G b)] (M : Set E(blowupGraph G b)) (e : E(G))
    [DecidablePred fun m : E(blowupGraph G b) ↦ m ∈ M ∧ m.1.1 = e] :
    blowupMatchingProj G b M e =
      (Finset.univ.filter fun m : E(blowupGraph G b) ↦ m ∈ M ∧ m.1.1 = e).card := by
  rw [blowupMatchingProj_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1; ext m; simp

/-- Total multiplicity of `blowupMatchingProj G b M` equals `M.ncard`. -/
theorem sum_blowupMatchingProj {G : Graph α β} [Fintype E(G)] (b : V(G) → ℕ)
    (M : Set E(blowupGraph G b)) :
    ∑ e : E(G), blowupMatchingProj G b M e = M.ncard := by
  classical
  have hfinE : Finite E(blowupGraph G b) := finite_edgeSet_blowupGraph b
  let : Fintype E(blowupGraph G b) := Fintype.ofFinite _
  simp_rw [blowupMatchingProj_eq_card_filter]
  have hpart : (Finset.univ.filter fun m : E(blowupGraph G b) ↦ m ∈ M) =
      (Finset.univ : Finset E(G)).biUnion fun e ↦
        Finset.univ.filter fun m : E(blowupGraph G b) ↦ m ∈ M ∧ m.1.1 = e := by ext m; simp
  rw [← Finset.card_biUnion (fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    exact hne (hm₁.2.symm.trans hm₂.2)), ← hpart, Set.ncard_eq_toFinset_card M (Set.toFinite M)]
  congr 1; ext m; simp

private lemma blowupGraph_inc_of_graph_inc {G : Graph α β} {b : V(G) → ℕ}
    {m : E(blowupGraph G b)} {v : V(G)} (hv : G.Inc m.1.1.1 v.1) :
    ∃ i : Fin (b v), (blowupGraph G b).Inc m.1 ⟨v, i⟩ := by
  obtain ⟨⟨x1, xi⟩, ⟨y1, yi⟩, hne, hmp, hlink⟩ := m.2
  rcases hv.eq_or_eq_of_isLink hlink with hvx | hvy
  · obtain rfl : v = x1 := Subtype.ext hvx; exact ⟨xi, ⟨y1, yi⟩, hne, hmp, hlink⟩
  · obtain rfl : v = y1 := Subtype.ext hvy
    exact ⟨yi, ⟨x1, xi⟩, hne.symm, hmp.trans Sym2.eq_swap, hlink.symm⟩

/-- Projecting a `1`-matching `M` of `blowupGraph G b` yields a `b`-capacitated matching on `G`. -/
theorem blowupMatchingProj_isCapacitatedMatching {G : Graph α β} [Fintype E(G)] (b : V(G) → ℕ)
    {M : Set E(blowupGraph G b)} (hM : (blowupGraph G b).IsMatching M) :
    G.IsCapacitatedMatching b (blowupMatchingProj G b M) := by
  classical
  have hfinE : Finite E(blowupGraph G b) := finite_edgeSet_blowupGraph b
  let : Fintype E(blowupGraph G b) := Fintype.ofFinite _
  rw [Graph.isCapacitatedMatching_def]; intro v
  let S : Finset E(blowupGraph G b) :=
    Finset.univ.filter fun m : E(blowupGraph G b) ↦ m ∈ M ∧ m.1.1 ∈ G.incidentEdges {v}
  have hsum : ∑ e ∈ G.incidentEdges {v}, blowupMatchingProj G b M e = S.card := by
    simp_rw [blowupMatchingProj_eq_card_filter]
    rw [← Finset.card_biUnion (fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      exact hne (hm₁.2.symm.trans hm₂.2))]
    congr 1; ext m; simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hev, hmM, hme⟩ ↦ ⟨hmM, hme ▸ hev⟩, fun ⟨hmM, hmv⟩ ↦ ⟨m.1.1, hmv, hmM, rfl⟩⟩
  rw [hsum]
  have hinc : ∀ m : S, ∃ i : Fin (b v), (blowupGraph G b).Inc m.1.1 ⟨v, i⟩ := fun m ↦ by
    obtain ⟨w, hw, hinc⟩ := (Graph.mem_incidentEdges G).mp (Finset.mem_filter.mp m.2).2.2
    exact blowupGraph_inc_of_graph_inc (Finset.mem_singleton.mp hw ▸ hinc)
  choose f hf using hinc
  have hinj : Function.Injective f := fun m₁ m₂ hf_eq ↦ Subtype.ext (hM.eq_of_inc
    (Finset.mem_filter.mp m₁.2).2.1 (Finset.mem_filter.mp m₂.2).2.1 (hf m₁) (hf_eq ▸ hf m₂))
  simpa using Fintype.card_le_of_injective f hinj

/-- Lifting a `b`-capacitated matching on `G` to a `1`-matching of equal size on `blowupGraph`. -/
theorem exists_blowupMatching_of_isCapacitatedMatching {G : Graph α β} [Fintype E(G)] [G.Loopless]
    {b : V(G) → ℕ} {x : E(G) → ℕ} (hx : G.IsCapacitatedMatching b x) :
    ∃ M : Set E(blowupGraph G b), (blowupGraph G b).IsMatching M ∧ M.ncard = ∑ e : E(G), x e := by
  classical
  let slotType (w : V(G)) := Σ e : {e : E(G) // e ∈ G.incidentEdges {w}}, Fin (x e.1)
  have hcard (w : V(G)) : Fintype.card (slotType w) ≤ b w := by
    dsimp only [slotType]; rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]
    rw [Finset.sum_coe_sort (G.incidentEdges {w}) x]
    exact (Graph.isCapacitatedMatching_def.mp hx) w
  let slot (w : V(G)) : slotType w → Fin (b w) :=
    fun s ↦ Fin.castLE (hcard w) (Fintype.equivFin (slotType w) s)
  have hslot_inj (w : V(G)) : Function.Injective (slot w) :=
    (Fin.castLE_injective (hcard w)).comp (Fintype.equivFin (slotType w)).injective
  let u (e : E(G)) : V(G) := (exists_sym2_of_isLink e).choose
  let v (e : E(G)) : V(G) := (exists_sym2_of_isLink e).choose_spec.choose
  have huv_link (e : E(G)) : G.IsLink e.1 (u e).1 (v e).1 :=
    (exists_sym2_of_isLink e).choose_spec.choose_spec
  have huv_ne (e : E(G)) : u e ≠ v e := fun h ↦ (huv_link e).ne (congrArg Subtype.val h)
  have heu (e : E(G)) : e ∈ G.incidentEdges {u e} :=
    (Graph.mem_incidentEdges G).mpr ⟨u e, Finset.mem_singleton_self _, (huv_link e).inc_left⟩
  have hev (e : E(G)) : e ∈ G.incidentEdges {v e} :=
    (Graph.mem_incidentEdges G).mpr ⟨v e, Finset.mem_singleton_self _, (huv_link e).inc_right⟩
  let leftPt (z : Σ e : E(G), Fin (x e)) : Σ w : V(G), Fin (b w) :=
    ⟨u z.1, slot (u z.1) ⟨⟨z.1, heu z.1⟩, z.2⟩⟩
  let rightPt (z : Σ e : E(G), Fin (x e)) : Σ w : V(G), Fin (b w) :=
    ⟨v z.1, slot (v z.1) ⟨⟨z.1, hev z.1⟩, z.2⟩⟩
  let emb (z : Σ e : E(G), Fin (x e)) : E(blowupGraph G b) :=
    ⟨(z.1, s(leftPt z, rightPt z)),
      ⟨leftPt z, rightPt z, fun h ↦ huv_ne z.1 (congrArg Sigma.fst h), rfl, huv_link z.1⟩⟩
  have hemb_inj : Function.Injective emb := fun ⟨e₁, t₁⟩ ⟨e₂, t₂⟩ hz ↦ by
    obtain rfl : e₁ = e₂ := congrArg (fun m : E(blowupGraph G b) ↦ m.1.1) hz
    rcases Sym2.eq_iff.mp (congrArg (fun m : E(blowupGraph G b) ↦ m.1.2) hz) with
      ⟨hl, _⟩ | ⟨hl, _⟩
    · have ht := hslot_inj (u e₁) (eq_of_heq (Sigma.ext_iff.mp hl).2)
      obtain rfl : t₁ = t₂ := eq_of_heq (Sigma.ext_iff.mp ht).2; rfl
    · exact (huv_ne e₁ (congrArg Sigma.fst hl)).elim
  refine ⟨Set.range emb, ?_, ?_⟩
  · rw [Graph.isMatching_def]
    refine ⟨fun m _ w ↦ (blowupGraph_loopless G b).not_isLoopAt m w, ?_⟩
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne ⟨w, r⟩ ⟨hinc₁, hinc₂⟩
    have hslot_of_inc : ∀ z : Σ e : E(G), Fin (x e), (blowupGraph G b).Inc (emb z).1 ⟨w, r⟩ →
        ∃ he : z.1 ∈ G.incidentEdges {w}, r = slot w ⟨⟨z.1, he⟩, z.2⟩ := fun z ⟨_, hy⟩ ↦ by
      rcases Sym2.eq_iff.mp ((blowupGraph_isLink G b).mp hy).2.1.symm with ⟨hwl, _⟩ | ⟨hwr, _⟩
      · obtain rfl : w = u z.1 := congrArg Sigma.fst hwl
        exact ⟨heu z.1, eq_of_heq (Sigma.ext_iff.mp hwl).2⟩
      · obtain rfl : w = v z.1 := congrArg Sigma.fst hwr
        exact ⟨hev z.1, eq_of_heq (Sigma.ext_iff.mp hwr).2⟩
    obtain ⟨_, hr₁⟩ := hslot_of_inc z₁ hinc₁; obtain ⟨_, hr₂⟩ := hslot_of_inc z₂ hinc₂
    have hs := hslot_inj w (hr₁.symm.trans hr₂)
    obtain ⟨e₁, t₁⟩ := z₁; obtain ⟨e₂, t₂⟩ := z₂
    obtain rfl : e₁ = e₂ := congrArg Subtype.val (congrArg Sigma.fst hs)
    obtain rfl : t₁ = t₂ := eq_of_heq (Sigma.ext_iff.mp hs).2; exact hne rfl
  · rw [Set.ncard_range_of_injective hemb_inj, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]

/-- Existence of a size-`k` `b`-matching in `G` iff existence of a size-`k` `1`-matching in
`blowupGraph G b`. -/
theorem exists_isCapacitatedMatching_iff_exists_blowupMatching {G : Graph α β} [Fintype E(G)]
    [G.Loopless] (b : V(G) → ℕ) (k : ℕ) :
    (∃ x : E(G) → ℕ, G.IsCapacitatedMatching b x ∧ ∑ e : E(G), x e = k) ↔
      ∃ M : Set E(blowupGraph G b), (blowupGraph G b).IsMatching M ∧ M.ncard = k :=
  ⟨fun ⟨_, hx, hk⟩ ↦ hk ▸ exists_blowupMatching_of_isCapacitatedMatching hx,
   fun ⟨M, hM, hk⟩ ↦ ⟨blowupMatchingProj G b M, blowupMatchingProj_isCapacitatedMatching b hM,
     (sum_blowupMatchingProj b M).trans hk⟩⟩

/-- Lift a vertex cover `C` of `G` to a vertex cover of `blowupGraph G b`. -/
def blowupCoverLift (G : Graph α β) (b : V(G) → ℕ) (C : Finset V(G)) :
    Finset V(blowupGraph G b) :=
  blowupSide G b C

/-- Definitional formula for `blowupCoverLift`. -/
theorem blowupCoverLift_def (G : Graph α β) (b : V(G) → ℕ) (C : Finset V(G)) :
    blowupCoverLift G b C = blowupSide G b C := (rfl)

/-- Membership in `blowupCoverLift G b C` iff the base vertex lies in `C`. -/
@[simp]
theorem mem_blowupCoverLift (G : Graph α β) (b : V(G) → ℕ) (C : Finset V(G))
    {x : V(blowupGraph G b)} :
    x ∈ blowupCoverLift G b C ↔ x.1.1 ∈ C := by
  rw [blowupCoverLift_def, mem_blowupSide]

/-- `blowupCoverLift G b C` is a vertex cover of `blowupGraph G b` whenever `C` covers `G`. -/
theorem blowupCoverLift_isVertexCover (G : Graph α β) (b : V(G) → ℕ) {C : Finset V(G)}
    (hC : G.IsVertexCover (C : Set V(G))) :
    (blowupGraph G b).IsVertexCover ((blowupCoverLift G b C : Finset V(blowupGraph G b)) :
      Set V(blowupGraph G b)) := by
  rw [Graph.isVertexCover_def]
  intro m x y hm
  rcases Graph.isVertexCover_def.mp hC ((blowupGraph_isLink G b).mp hm).2.2 with hxC | hyC
  · exact Or.inl (Finset.mem_coe.mpr ((mem_blowupCoverLift G b C).mpr hxC))
  · exact Or.inr (Finset.mem_coe.mpr ((mem_blowupCoverLift G b C).mpr hyC))

/-- Cardinality of `blowupCoverLift G b C` equals `∑ v ∈ C, b v`. -/
theorem card_blowupCoverLift (G : Graph α β) (b : V(G) → ℕ) (C : Finset V(G)) :
    (blowupCoverLift G b C).card = ∑ v ∈ C, b v := card_blowupSide G b C

/-- Project a vertex cover `C'` of `blowupGraph G b` to vertices whose copies all lie in `C'`. -/
def blowupCoverProj (G : Graph α β) (b : V(G) → ℕ) (C' : Set V(blowupGraph G b)) : Set V(G) :=
  {v : V(G) | ∀ i : Fin (b v), (⟨⟨v, i⟩, Set.mem_univ _⟩ : V(blowupGraph G b)) ∈ C'}

/-- Definitional formula for `blowupCoverProj`. -/
theorem blowupCoverProj_def (G : Graph α β) (b : V(G) → ℕ) (C' : Set V(blowupGraph G b)) :
    blowupCoverProj G b C' =
      {v : V(G) | ∀ i : Fin (b v), (⟨⟨v, i⟩, Set.mem_univ _⟩ : V(blowupGraph G b)) ∈ C'} := (rfl)

/-- Membership in `blowupCoverProj G b C'` iff every blown-up copy of `v` lies in `C'`. -/
@[simp]
theorem mem_blowupCoverProj (G : Graph α β) (b : V(G) → ℕ) (C' : Set V(blowupGraph G b))
    {v : V(G)} :
    v ∈ blowupCoverProj G b C' ↔
      ∀ i : Fin (b v), (⟨⟨v, i⟩, Set.mem_univ _⟩ : V(blowupGraph G b)) ∈ C' :=
  Iff.rfl

/-- `blowupCoverProj G b C'` is a vertex cover of `G` when `G` is loopless and `C'` covers
`blowupGraph G b`. -/
theorem blowupCoverProj_isVertexCover {G : Graph α β} [G.Loopless] (b : V(G) → ℕ)
    {C' : Set V(blowupGraph G b)} (hC' : (blowupGraph G b).IsVertexCover C') :
    G.IsVertexCover (blowupCoverProj G b C') := by
  rw [Graph.isVertexCover_def]; intro e u v huv; by_contra hnot
  push Not at hnot; obtain ⟨hu, hv⟩ := hnot
  rw [mem_blowupCoverProj] at hu hv; push Not at hu hv
  obtain ⟨i, hi⟩ := hu; obtain ⟨j, hj⟩ := hv
  have hlink : (blowupGraph G b).IsLink (⟨e, huv.edge_mem⟩, s(⟨u, i⟩, ⟨v, j⟩))
      (⟨⟨u, i⟩, Set.mem_univ _⟩ : V(blowupGraph G b))
      (⟨⟨v, j⟩, Set.mem_univ _⟩ : V(blowupGraph G b)) :=
    ⟨fun h ↦ huv.ne (congrArg Subtype.val (congrArg Sigma.fst h)), rfl, huv⟩
  exact (Graph.isVertexCover_def.mp hC' hlink).elim hi hj

/-- Finset projection of a finite vertex cover `C'` of `blowupGraph G b`. -/
noncomputable def blowupCoverProjFinset (G : Graph α β) (b : V(G) → ℕ) [Fintype V(G)]
    (C' : Finset V(blowupGraph G b)) : Finset V(G) :=
  @Finset.filter V(G)
    (fun v : V(G) ↦ ∀ i : Fin (b v), (⟨⟨v, i⟩, Set.mem_univ _⟩ : V(blowupGraph G b)) ∈ C')
    (Classical.decPred _) Finset.univ

/-- Membership in `blowupCoverProjFinset` iff all blown-up copies of `v` belong to `C'`. -/
@[simp]
theorem mem_blowupCoverProjFinset (G : Graph α β) (b : V(G) → ℕ) [Fintype V(G)]
    (C' : Finset V(blowupGraph G b)) (v : V(G)) :
    v ∈ blowupCoverProjFinset G b C' ↔
      ∀ i : Fin (b v), (⟨⟨v, i⟩, Set.mem_univ _⟩ : V(blowupGraph G b)) ∈ C' := by
  dsimp only [blowupCoverProjFinset]; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- The capacity weight of `blowupCoverProjFinset G b C'` is at most `C'.card`. -/
theorem sum_blowupCoverProjFinset_le (G : Graph α β) (b : V(G) → ℕ) [Fintype V(G)]
    (C' : Finset V(blowupGraph G b)) :
    ∑ v ∈ blowupCoverProjFinset G b C', b v ≤ C'.card := by
  have hsub : blowupSide G b (blowupCoverProjFinset G b C') ⊆ C' := fun x hx ↦ by
    rw [mem_blowupSide] at hx; exact (mem_blowupCoverProjFinset G b C' x.1.1).mp hx x.1.2
  exact (card_blowupSide G b _).symm.trans_le (Finset.card_le_card hsub)

/-- Weighted `b`-capacitated König–Egerváry deduced from unweighted `1`-König on `blowupGraph`. -/
theorem exists_isCapacitatedMatching_isVertexCover_sum_eq_via_blowup {G : Graph α β} [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    ∃ (x : E(G) → ℕ) (C : Finset V(G)),
      G.IsCapacitatedMatching b x ∧ G.IsVertexCover (C : Set V(G)) ∧
        ∑ e : E(G), x e = ∑ v ∈ C, b v := by
  have := hLR.loopless; have := hLR.finite; have : Fintype V(G) := Fintype.ofFinite V(G)
  have : Finite E(blowupGraph G b) := finite_edgeSet_blowupGraph b; have := blowupGraph_loopless G b
  obtain ⟨M, C', hM, hC', hcard⟩ :=
    graph_isBipartition_konig_isMatching_isVertexCover (IsBipartition.blowupGraph hLR b)
  let x := blowupMatchingProj G b M; let C := blowupCoverProjFinset G b C'
  have hx := blowupMatchingProj_isCapacitatedMatching b hM
  have hC : G.IsVertexCover (C : Set V(G)) := by
    have hcoe : (C : Set V(G)) = blowupCoverProj G b (C' : Set V(blowupGraph G b)) := by
      ext v; simp [C, blowupCoverProj]
    rw [hcoe]; exact blowupCoverProj_isVertexCover b (Graph.isVertexCover_toSimpleGraph_iff.mp hC')
  refine ⟨x, C, hx, hC, le_antisymm (hx.sum_le_sum_of_isVertexCover hC) ?_⟩
  calc ∑ v ∈ C, b v ≤ C'.card := sum_blowupCoverProjFinset_le G b C'
    _ = M.ncard := hcard.symm
    _ = ∑ e : E(G), x e := (sum_blowupMatchingProj b M).symm

/-- Weighted capacitated Hall saturation via `blowupGraph`. -/
theorem blowupGraph_capacitatedHall_saturating_iff {G : Graph α β} [Finite E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    (∃ M : Set E(blowupGraph G b), (blowupGraph G b).IsMatching M ∧
        M.ncard = ∑ v ∈ L, b v ∧ M.ncard = ∑ v ∈ R, b v) ↔
      ∑ v ∈ L, b v = ∑ v ∈ R, b v ∧ ∀ S ⊆ L, ∑ v ∈ S, b v ≤ ∑ v ∈ G.neighborsIn S R, b v := by
  have := Fintype.ofFinite E(G); have := hLR.loopless
  constructor
  · rintro ⟨M, hM, hL, hR⟩
    refine ⟨hL.symm.trans hR, fun S hS ↦ ?_⟩
    have hle := (blowupMatchingProj_isCapacitatedMatching b hM).sum_add_sum_le hLR hS
    rw [sum_blowupMatchingProj b M, hL] at hle; omega
  · rintro ⟨hLR_eq, hHall⟩
    obtain ⟨x, hx, hsat⟩ := (hLR.exists_isCapacitatedMatching_saturating_iff b).mpr ⟨hLR_eq, hHall⟩
    obtain ⟨M, hM, hcard⟩ := exists_blowupMatching_of_isCapacitatedMatching hx
    have hsum := (hx.sum_eq_sum_left_iff hLR).mpr fun v _ ↦ hsat v
    exact ⟨M, hM, hcard.trans hsum, hcard.trans (hsum.trans hLR_eq)⟩

end BlowupReduction

/-! ### 6. Fractional Capacitated Matchings and Positive / Sharpness Witnesses -/

section FractionalMatchings

variable {α : Type u} {β : Type v}

/-- A rational edge weighting `x : E(G) → ℚ` is a **fractional `b`-capacitated matching** if
edge weights are nonnegative and the weight sum incident to each vertex `v` is `≤ b v`. -/
def IsFractionalCapacitatedMatching (G : Graph α β) [Fintype E(G)]
    (b : V(G) → ℚ) (x : E(G) → ℚ) : Prop :=
  (∀ e : E(G), 0 ≤ x e) ∧ ∀ v : V(G), ∑ e ∈ G.incidentEdges {v}, x e ≤ b v

/-- Definitional characterization of `IsFractionalCapacitatedMatching`. -/
theorem isFractionalCapacitatedMatching_def (G : Graph α β) [Fintype E(G)]
    (b : V(G) → ℚ) (x : E(G) → ℚ) :
    IsFractionalCapacitatedMatching G b x ↔
      (∀ e : E(G), 0 ≤ x e) ∧ ∀ v : V(G), ∑ e ∈ G.incidentEdges {v}, x e ≤ b v :=
  Iff.rfl

/-- The zero edge weighting is a fractional `b`-matching iff `b` is nonnegative everywhere. -/
theorem isFractionalCapacitatedMatching_zero_iff (G : Graph α β) [Fintype E(G)]
    (b : V(G) → ℚ) :
    IsFractionalCapacitatedMatching G b 0 ↔ ∀ v : V(G), 0 ≤ b v := by
  simp [isFractionalCapacitatedMatching_def]

/-- Monotonicity of fractional capacitated matchings. -/
theorem IsFractionalCapacitatedMatching.mono {G : Graph α β} [Fintype E(G)]
    {b b' : V(G) → ℚ} {x y : E(G) → ℚ} (hx : IsFractionalCapacitatedMatching G b x)
    (hy0 : ∀ e : E(G), 0 ≤ y e) (hyx : y ≤ x) (hb : b ≤ b') :
    IsFractionalCapacitatedMatching G b' y :=
  ⟨hy0, fun v ↦ ((Finset.sum_le_sum fun e _ ↦ hyx e).trans (hx.2 v)).trans (hb v)⟩

/-- Pointwise sum of two fractional capacitated matchings. -/
theorem IsFractionalCapacitatedMatching.add {G : Graph α β} [Fintype E(G)]
    {b b' : V(G) → ℚ} {x y : E(G) → ℚ} (hx : IsFractionalCapacitatedMatching G b x)
    (hy : IsFractionalCapacitatedMatching G b' y) :
    IsFractionalCapacitatedMatching G (b + b') (x + y) :=
  ⟨fun e ↦ add_nonneg (hx.1 e) (hy.1 e), fun v ↦ by
    simpa [Finset.sum_add_distrib] using add_le_add (hx.2 v) (hy.2 v)⟩

/-- Nonnegative scalar multiplication of a fractional capacitated matching. -/
theorem IsFractionalCapacitatedMatching.smul {G : Graph α β} [Fintype E(G)]
    {b : V(G) → ℚ} {x : E(G) → ℚ} {c : ℚ} (hc : 0 ≤ c)
    (hx : IsFractionalCapacitatedMatching G b x) :
    IsFractionalCapacitatedMatching G (c • b) (c • x) :=
  ⟨fun e ↦ mul_nonneg hc (hx.1 e), fun v ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hx.2 v) hc⟩

/-- **Fractional weak duality** against any finite `Graph.IsVertexCover`. -/
theorem IsFractionalCapacitatedMatching.sum_le_sum_of_isVertexCover {G : Graph α β} [Fintype E(G)]
    {b : V(G) → ℚ} {x : E(G) → ℚ} (hx : IsFractionalCapacitatedMatching G b x)
    {C : Finset V(G)} (hC : G.IsVertexCover (C : Set V(G))) :
    ∑ e : E(G), x e ≤ ∑ v ∈ C, b v := by
  classical
  calc ∑ e : E(G), x e
      ≤ ∑ e : E(G), ∑ v ∈ C with G.Inc e.1 v.1, x e := Finset.sum_le_sum fun e _ ↦ by
        obtain ⟨v, hv, hev⟩ := hC.exists_mem_inc e
        exact Finset.single_le_sum (fun _ _ ↦ hx.1 e) (Finset.mem_filter.mpr ⟨hv, hev⟩)
    _ = ∑ v ∈ C, ∑ e ∈ G.incidentEdges {v}, x e :=
        (G.sum_sum_incidentEdges_eq_sum_sum_filter_inc C x).symm
    _ ≤ ∑ v ∈ C, b v := Finset.sum_le_sum fun v _ ↦ hx.2 v

/-- **Fractional weak duality** against `SimpleGraph.IsVertexCover` on `G.toSimpleGraph`. -/
theorem IsFractionalCapacitatedMatching.sum_le_sum_of_simpleGraph_isVertexCover {G : Graph α β}
    [Fintype E(G)] [G.Loopless] {b : V(G) → ℚ} {x : E(G) → ℚ}
    (hx : IsFractionalCapacitatedMatching G b x) {C : Finset V(G)}
    (hC : G.toSimpleGraph.IsVertexCover (C : Set V(G))) :
    ∑ e : E(G), x e ≤ ∑ v ∈ C, b v :=
  hx.sum_le_sum_of_isVertexCover (Graph.isVertexCover_toSimpleGraph_iff.mp hC)

/-- **Fractional weak duality** against `G.toSimpleGraph.vertexCoverNum.toNat`. -/
theorem IsFractionalCapacitatedMatching.sum_le_vertexCoverNum {G : Graph α β} [Fintype E(G)]
    [G.Loopless] {x : E(G) → ℚ} (hx : IsFractionalCapacitatedMatching G (fun _ ↦ 1) x) :
    ∑ e : E(G), x e ≤ (G.toSimpleGraph.vertexCoverNum.toNat : ℚ) := by
  obtain ⟨C, hC, hcard⟩ := @exists_minVertexCover_toSimpleGraph _ _ G _
  simpa [hcard] using hx.sum_le_sum_of_simpleGraph_isVertexCover hC

/-- Embedding an integral `IsCapacitatedMatching` into `IsFractionalCapacitatedMatching`. -/
theorem isFractionalCapacitatedMatching_of_isCapacitatedMatching {G : Graph α β} [Fintype E(G)]
    {b : V(G) → ℕ} {x : E(G) → ℕ} (hx : G.IsCapacitatedMatching b x) :
    IsFractionalCapacitatedMatching G (fun v ↦ (b v : ℚ)) (fun e ↦ (x e : ℚ)) :=
  ⟨fun _ ↦ Nat.cast_nonneg _, fun v ↦ by
    simpa only [Nat.cast_sum] using
      (Nat.cast_le (α := ℚ)).mpr ((Graph.isCapacitatedMatching_def.mp hx) v)⟩

/-- Integral `d`-scaling equivalence between rational and natural capacitated matchings. -/
theorem isFractionalCapacitatedMatching_div_iff {G : Graph α β} [Fintype E(G)]
    {d : ℕ} (hd : 0 < d) (b : V(G) → ℕ) (x : E(G) → ℕ) :
    IsFractionalCapacitatedMatching G (fun v ↦ (b v : ℚ) / d) (fun e ↦ (x e : ℚ) / d) ↔
      G.IsCapacitatedMatching b x := by
  have hdpos : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  rw [isFractionalCapacitatedMatching_def, Graph.isCapacitatedMatching_def]
  refine ⟨fun ⟨_, hv⟩ v ↦ ?_, fun hx ↦ ⟨fun _ ↦ by positivity, fun v ↦ ?_⟩⟩
  · have hle := hv v; rw [← Finset.sum_div, div_le_div_iff_of_pos_right hdpos] at hle
    exact_mod_cast hle
  · rw [← Finset.sum_div, div_le_div_iff_of_pos_right hdpos]; exact_mod_cast hx v

/-- Any `k`-regular multigraph (`k ≠ 0`) admits the saturating fractional matching `1 / k`. -/
theorem isFractionalCapacitatedMatching_const_div_of_regular {G : Graph α β} [Fintype E(G)]
    {k : ℕ} (hk : k ≠ 0) (hreg : ∀ v : V(G), (G.incidentEdges {v}).card = k) :
    IsFractionalCapacitatedMatching G (fun _ ↦ 1) (fun _ ↦ (1 : ℚ) / k) ∧
      ∀ v : V(G), ∑ _ ∈ G.incidentEdges {v}, ((1 : ℚ) / k) = 1 := by
  have hkpos : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hsat : ∀ v : V(G), ∑ _ ∈ G.incidentEdges {v}, ((1 : ℚ) / k) = 1 := fun v ↦ by
    rw [Finset.sum_const, hreg v, nsmul_eq_mul, mul_one_div, div_self hkpos]
  exact ⟨⟨fun _ ↦ by positivity, fun v ↦ (hsat v).le⟩, hsat⟩

/-- Any `k`-regular bipartite multigraph (`k ≠ 0`) admits a saturating fractional matching of
weight `L.card` and decomposes into `k` perfect matchings. -/
theorem isFractionalCapacitatedMatching_bipartite_regular_saturation {G : Graph α β} [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) {k : ℕ} (hk : k ≠ 0)
    (hreg : ∀ v : V(G), (G.incidentEdges {v}).card = k) :
    ∃ x : E(G) → ℚ, IsFractionalCapacitatedMatching G (fun _ ↦ 1) x ∧
      (∀ v : V(G), ∑ e ∈ G.incidentEdges {v}, x e = 1) ∧ ∑ e : E(G), x e = (L.card : ℚ) ∧
      (∃ M : Fin k → Set E(G), (∀ i, G.IsPerfectMatching (M i)) ∧
        Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧ ⋃ i, M i = Set.univ) := by
  obtain ⟨hfrac, hsat⟩ := isFractionalCapacitatedMatching_const_div_of_regular hk hreg
  have hsum_eq : ∑ _ : E(G), ((1 : ℚ) / k) = (L.card : ℚ) := by
    calc ∑ _ : E(G), ((1 : ℚ) / k)
        = ∑ v ∈ L, ∑ _ ∈ G.incidentEdges {v}, ((1 : ℚ) / k) :=
          (hLR.sum_sum_incidentEdges_left _).symm
      _ = ∑ _ ∈ L, (1 : ℚ) := Finset.sum_congr rfl fun v _ ↦ hsat v
      _ = (L.card : ℚ) := by simp
  have hreg_deg : G.IsRegularOfDegree k :=
    (Graph.isRegularOfDegree_iff_incidenceCount_eq fun x _ ↦ G.finite_incidenceSet x).mpr
      fun x hx ↦ by simpa [Graph.card_incidentEdges_singleton] using hreg ⟨x, hx⟩
  obtain ⟨M, hM, hdisj, hunion⟩ := hLR.exists_perfectMatching_decomposition hreg_deg
  exact ⟨fun _ ↦ (1 : ℚ) / k, hfrac, hsat, hsum_eq, ⟨M, hM, hdisj, hunion⟩⟩

/-- Any proper `k`-edge-coloring (`k ≠ 0`) induces a fractional matching `1 / k`. -/
theorem isFractionalCapacitatedMatching_of_nonempty_edgeColoring {G : Graph α β} [Fintype E(G)]
    [G.Loopless] {k : ℕ} (hk : k ≠ 0)
    (hcol : ∃ M : Fin k → Set E(G),
      (∀ i, G.IsMatching (M i)) ∧ (Pairwise fun i j ↦ Disjoint (M i) (M j)) ∧
        ⋃ i, M i = Set.univ) :
    IsFractionalCapacitatedMatching G (fun _ ↦ 1) (fun _ ↦ (1 : ℚ) / k) := by
  classical
  obtain ⟨M, hM, hdisj, hunion⟩ := hcol
  have hpart_ex : ∀ e : E(G), ∃! i : Fin k, e ∈ M i := fun e ↦ by
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ e)
    exact ⟨i₀, hi₀, fun j hj ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hj hi₀⟩
  let c : G.EdgeColoring (Fin k) := Graph.EdgeColoring.ofMatchings M hM hpart_ex
  have hc_ind (e : E(G)) :
      (∑ i : Fin k, if e ∈ c.colorClass i then (1 : ℚ) / k else 0) = (1 : ℚ) / k := by
    have huniq : ∀ i : Fin k, e ∈ c.colorClass i ↔ i = c e := fun i ↦ by
      dsimp only [c]; rw [Graph.EdgeColoring.colorClass_ofMatchings, eq_comm,
        Graph.EdgeColoring.ofMatchings_apply_eq_iff]
    simp [huniq]
  have hpart (i : Fin k) : IsFractionalCapacitatedMatching G (fun _ ↦ (1 : ℚ) / k)
      (fun e ↦ if e ∈ c.colorClass i then (1 : ℚ) / k else 0) := by
    have hMi := Graph.isMatching_of_isIndepSet_lineGraph (c.isIndepSet_colorClass i)
    have hscale := (isFractionalCapacitatedMatching_of_isCapacitatedMatching
      ((Graph.isMatching_iff_isCapacitatedMatching_indicator (c.colorClass i)).mp hMi)).smul
      (c := (1 : ℚ) / k) (by positivity)
    exact ⟨fun e ↦ by dsimp only; split_ifs <;> positivity,
      fun v ↦ by simpa [Set.indicator_apply] using hscale.2 v⟩
  have hcomb : IsFractionalCapacitatedMatching G (fun _ ↦ ∑ _ : Fin k, (1 : ℚ) / k)
      (fun e ↦ ∑ i : Fin k, if e ∈ c.colorClass i then (1 : ℚ) / k else 0) :=
    ⟨fun e ↦ Finset.sum_nonneg fun i _ ↦ (hpart i).1 e, fun v ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ ↦ (hpart i).2 v⟩
  have hkpos : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hcap : (fun _ : V(G) ↦ ∑ _ : Fin k, (1 : ℚ) / k) = fun _ ↦ (1 : ℚ) := by
    funext _; simp [Finset.sum_const, mul_inv_cancel₀ hkpos]
  rwa [hcap, funext hc_ind] at hcomb

/-- Deleting a perfect matching from a `(k + 1)`-regular bipartite multigraph yields a `k`-regular
bipartite multigraph with uniform fractional matching `1 / k`. -/
theorem deleteEdges_perfectMatching_fractional {G : Graph α β} [Fintype E(G)] {L R : Finset V(G)}
    (hLR : G.IsBipartition L R) {k : ℕ} (hk : k ≠ 0)
    (hreg : ∀ v : V(G), (G.incidentEdges {v}).card = k + 1) {M : Set E(G)}
    (hM : G.IsPerfectMatching M) :
    ∃ (G' : Graph α β) (inst : Fintype E(G')) (L' R' : Finset V(G')),
      G' = G.deleteEdges (Subtype.val '' M) ∧ E(G') = E(G) \ (Subtype.val '' M) ∧
      G' ≤s G ∧ G'.IsBipartition L' R' ∧ (∀ v : V(G'), (G'.incidentEdges {v}).card = k) ∧
      @IsFractionalCapacitatedMatching _ _ G' inst (fun _ ↦ 1) (fun _ ↦ (1 : ℚ) / k) := by
  classical
  let G' := G.deleteEdges (Subtype.val '' M)
  have hspan : G' ≤s G := G.deleteEdges_isSpanningSubgraph (Subtype.val '' M)
  have : Finite E(G') := (Set.toFinite E(G)).subset hspan.le.edgeSet_mono
  have instFin : Fintype E(G') := Fintype.ofFinite _
  have hreg' := hM.isRegularOfDegree_deleteEdges
    ((Graph.isRegularOfDegree_iff_incidenceCount_eq fun x _ ↦ G.finite_incidenceSet x).mpr
      fun x hx ↦ by simpa [Graph.card_incidentEdges_singleton] using hreg ⟨x, hx⟩)
  have hreg_card : ∀ v : V(G'), (G'.incidentEdges {v}).card = k := fun v ↦ by
    rw [Graph.card_incidentEdges_singleton]; exact hreg'.incidenceCount_eq v.2
  have hE : E(G') = E(G) \ (Subtype.val '' M) := by
    ext e; constructor
    · intro he; obtain ⟨_, _, hxy⟩ := G'.exists_isLink_of_mem_edgeSet he
      exact ⟨(hxy.mono hspan.le).edge_mem, (G.deleteEdges_inc.mp hxy.inc_left).2⟩
    · rintro ⟨heG, hnM⟩; obtain ⟨_, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
      exact (G.deleteEdges_inc.mpr ⟨hxy.inc_left, hnM⟩).edge_mem
  exact ⟨G', instFin, L, R, rfl, hE, hspan,
    hLR.deleteEdges (Subtype.val '' M), hreg_card,
    (@isFractionalCapacitatedMatching_const_div_of_regular _ _ G' instFin k hk hreg_card).1⟩

/-- **Positive witness**: concrete `2`-regular bipartite graph (`C₄` on `Fin 4`) with a saturating
fractional matching `1/2` of value `2 = vertexCoverNum`, and a `2`-regular `Graph.banana`. -/
private theorem regularBipartite_fractionalCapacitated_witness :
    (∃ (G : Graph (Fin 4) (Sym2 (Fin 4))) (inst : Fintype E(G)) (L R : Finset V(G))
        (x : E(G) → ℚ),
          V(G) = Set.univ ∧ E(G) = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} ∧
          (∀ i j : Fin 4, G.Adj i j ↔ i - j = 1 ∨ j - i = 1) ∧
          G.Loopless ∧ G.IsBipartition L R ∧
          (∀ v : V(G), (G.incidentEdges {v}).card = 2) ∧
          @IsFractionalCapacitatedMatching _ _ G inst (fun _ ↦ 1) x ∧
          (∀ e : E(G), x e = (1 : ℚ) / 2) ∧
          (∀ v : V(G), ∑ e ∈ G.incidentEdges {v}, x e = 1) ∧ ∑ e : E(G), x e = 2 ∧
          G.toSimpleGraph.vertexCoverNum = 2) ∧
    (∃ (instB : Fintype E(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))))
        (x : E(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))) → ℚ)
        (L R : Finset V(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2)))),
        (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).IsBipartition L R ∧
        (∀ v, ((Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).incidentEdges {v}).card = 2) ∧
        @IsFractionalCapacitatedMatching _ _
          (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))) instB (fun _ ↦ 1) x ∧
        (∀ e, x e = (1 : ℚ) / 2) ∧
        (∀ v, ∑ e ∈ (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).incidentEdges {v},
          x e = 1) ∧
        ∑ e : E(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))), x e = 1) := by
  classical
  refine ⟨?_, ?_⟩
  · let H := SimpleGraph.cycleGraph 4; let G := Graph.ofSimpleGraph H
    have instFin : Fintype E(G) := Fintype.ofFinite _
    let L : Finset V(G) := {⟨0, Set.mem_univ _⟩, ⟨2, Set.mem_univ _⟩}
    let R : Finset V(G) := {⟨1, Set.mem_univ _⟩, ⟨3, Set.mem_univ _⟩}
    have hc4 : ∀ i j : Fin 4, H.Adj i j →
        (i = 0 ∨ i = 2) ∧ (j = 1 ∨ j = 3) ∨ (i = 1 ∨ i = 3) ∧ (j = 0 ∨ j = 2) := by
      dsimp only [H]; decide
    let hLR : G.IsBipartition L R := ⟨by decide, fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [L, R],
      fun {e} {x y} h ↦ by
        have hadj := hc4 x.1 y.1 ((Graph.ofSimpleGraph_adj_iff x.1 y.1).mp ⟨e, h⟩)
        rcases x with ⟨i, _⟩; rcases y with ⟨j, _⟩
        rcases hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · left; exact ⟨by rcases hi with rfl | rfl <;> simp [L],
            by rcases hj with rfl | rfl <;> simp [R]⟩
        · right; exact ⟨by rcases hi with rfl | rfl <;> simp [R],
            by rcases hj with rfl | rfl <;> simp [L]⟩⟩
    have hreg : ∀ v : V(G), (G.incidentEdges {v}).card = 2 := fun v ↦ by
      rw [Graph.card_incidentEdges_singleton, Graph.incidenceCount_ofSimpleGraph]
      exact SimpleGraph.cycleGraph_degree_three_le (n := 1)
    have hG_edges : E(G) = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
      rw [Graph.edgeSet_ofSimpleGraph]; ext p
      induction p using Sym2.inductionOn with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_iff, H, SimpleGraph.cycleGraph_adj]
        fin_cases a <;> fin_cases b <;> decide
    have hG_adj : ∀ i j : Fin 4, G.Adj i j ↔ i - j = 1 ∨ j - i = 1 := fun i j ↦ by
      rw [Graph.ofSimpleGraph_adj_iff]
      fin_cases i <;> fin_cases j <;> decide
    obtain ⟨x, hx_val⟩ : ∃ x : E(G) → ℚ, x = fun _ ↦ (1 : ℚ) / 2 := ⟨_, rfl⟩
    obtain ⟨hfrac, hsat⟩ := hx_val ▸
      @isFractionalCapacitatedMatching_const_div_of_regular _ _ G instFin 2 (by decide) hreg
    have hL2 : L.card = 2 := by decide
    have hsum : ∑ e : E(G), x e = 2 := by
      calc ∑ e : E(G), x e
          = ∑ v ∈ L, ∑ e ∈ G.incidentEdges {v}, x e := (hLR.sum_sum_incidentEdges_left _).symm
        _ = ∑ _ ∈ L, (1 : ℚ) := Finset.sum_congr rfl fun v _ ↦ hsat v
        _ = (L.card : ℚ) := by simp
        _ = 2 := by rw [hL2]; norm_num
    have hvc : G.toSimpleGraph.vertexCoverNum = 2 := by
      rw [SimpleGraph.vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso H)]
      refine le_antisymm ?_ ?_
      · let Cf : Finset (Fin 4) := {0, 2}
        have hcov : H.IsVertexCover (Cf : Set (Fin 4)) := fun a b hab ↦ by
          rcases hc4 a b hab with ⟨rfl | rfl, _⟩ | ⟨_, rfl | rfl⟩ <;> simp [Cf]
        have h2 : (Cf : Set (Fin 4)).encard = 2 := by
          rw [← (Finset.finite_toSet Cf).cast_ncard_eq, Set.ncard_coe_finset]; decide
        exact hcov.vertexCoverNum_le.trans_eq h2
      · let Mf : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
        have hM : H.IsMatchingSet (Mf : Set (Sym2 (Fin 4))) := by
          rw [SimpleGraph.isMatchingSet_iff]
          refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
          · rcases (by simpa [Mf] using he : e = s(0, 1) ∨ e = s(2, 3)) with rfl | rfl <;>
              simp [H, SimpleGraph.cycleGraph_adj]
          · rcases (by simpa [Mf] using he₁ : e₁ = s(0, 1) ∨ e₁ = s(2, 3)) with rfl | rfl <;>
              rcases (by simpa [Mf] using he₂ : e₂ = s(0, 1) ∨ e₂ = s(2, 3)) with rfl | rfl <;>
              first | exact (hne rfl).elim |
                (rw [Set.disjoint_left]; intro z hz₁ hz₂; fin_cases z <;> simp_all)
        have h2 : (Mf : Set (Sym2 (Fin 4))).encard = 2 := by
          rw [← (Finset.finite_toSet Mf).cast_ncard_eq, Set.ncard_coe_finset]; decide
        exact h2.symm.trans_le (isMatchingSet_encard_le_vertexCoverNum hM)
    exact ⟨G, instFin, L, R, x, Graph.vertexSet_ofSimpleGraph H, hG_edges, hG_adj, hLR.loopless,
      hLR, hreg, hfrac, fun e ↦ congrFun hx_val e, hsat, hsum, hvc⟩
  · let B := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
    have instB : Fintype E(B) := Fintype.ofFinite _
    let L : Finset V(B) := {⟨0, by simp [B]⟩}; let R : Finset V(B) := {⟨1, by simp [B]⟩}
    let hLR : B.IsBipartition L R := ⟨Finset.disjoint_singleton.mpr (fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val h)),
      fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [L, R],
      fun h ↦ by
        simp only [B, Graph.banana_isLink, Set.mem_univ, true_and] at h
        rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          [left; right] <;> exact ⟨Finset.mem_singleton.mpr (Subtype.ext hx),
            Finset.mem_singleton.mpr (Subtype.ext hy)⟩⟩
    have hreg : ∀ v : V(B), (B.incidentEdges {v}).card = 2 := fun ⟨i, _⟩ ↦ by
      rw [Graph.card_incidentEdges_singleton, Graph.incidenceCount_def]
      have hinc : B.incidenceSet i = Set.univ := by
        ext e; simp only [Graph.mem_incidenceSet, B, Graph.banana_inc, Set.mem_univ, true_and,
          iff_true]; fin_cases i <;> simp
      rw [hinc, Set.ncard_univ, Nat.card_fin]
    obtain ⟨hfrac, hsat⟩ :=
      @isFractionalCapacitatedMatching_const_div_of_regular _ _ B instB 2 (by decide) hreg
    have hsum : ∑ _ : E(B), ((1 : ℚ) / 2) = 1 := by
      calc ∑ _ : E(B), ((1 : ℚ) / 2)
          = ∑ v ∈ L, ∑ _ ∈ B.incidentEdges {v}, ((1 : ℚ) / 2) :=
            (hLR.sum_sum_incidentEdges_left _).symm
        _ = ∑ _ ∈ L, (1 : ℚ) := Finset.sum_congr rfl fun v _ ↦ hsat v
        _ = 1 := by simp [L]
    exact ⟨instB, fun _ ↦ (1 : ℚ) / 2, L, R, hLR, hreg, hfrac, fun _ ↦ rfl, hsat, hsum⟩

/-- **Negative / sharpness witness** on `K₃ = (⊤ : SimpleGraph (Fin 3))`: integrality gap
`1 < 3/2 < 2` between integral matching (`≤ 1`), fractional matching (`3/2`), and
`K₃.vertexCoverNum = 2`. -/
private theorem completeThree_fractional_integrality_gap_witness :
    ∃ (inst : Fintype E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))))
      (x : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) → ℚ),
      @IsFractionalCapacitatedMatching _ _
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) inst (fun _ ↦ 1) x ∧
      ∑ e : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))), x e = (3 : ℚ) / 2 ∧
      (∀ y : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) → ℕ,
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsCapacitatedMatching (fun _ ↦ 1) y →
        ∑ e : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))), y e ≤ 1) ∧
      (∀ M : Set (Sym2 (Fin 3)), (⊤ : SimpleGraph (Fin 3)).IsMatchingSet M → M.ncard ≤ 1) ∧
      (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 := by
  classical
  let K3 : SimpleGraph (Fin 3) := ⊤; let G := Graph.ofSimpleGraph K3
  have instFin : Fintype E(G) := Fintype.ofFinite _
  have hreg : ∀ v : V(G), (G.incidentEdges {v}).card = 2 := fun v ↦ by
    rw [Graph.card_incidentEdges_singleton, Graph.incidenceCount_ofSimpleGraph]
    exact (by decide : ∀ i : Fin 3, K3.degree i = 2) v.1
  obtain ⟨hfrac, -⟩ := @isFractionalCapacitatedMatching_const_div_of_regular _ _ G instFin 2
    (by decide) hreg
  have hcardE : @Fintype.card E(G) instFin = 3 := by
    rw [@Fintype.card_congr _ _ instFin _ (Graph.ofSimpleGraphEdgeSetEquiv K3),
      Fintype.card_subtype]
    exact (by decide : (Finset.univ.filter fun e : Sym2 (Fin 3) ↦ e ∈ K3.edgeSet).card = 3)
  have hsum : ∑ _ : E(G), ((1 : ℚ) / 2) = (3 : ℚ) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, hcardE, nsmul_eq_mul]; norm_num
  have hM_le : ∀ M : Set (Sym2 (Fin 3)), K3.IsMatchingSet M → M.ncard ≤ 1 := fun M hM ↦ by
    by_contra! hgt
    let Mf := (Set.toFinite M).toFinset
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp
      (by simpa [Mf, Set.ncard_eq_toFinset_card M (Set.toFinite M)] using hgt)
    have h1 : e₁ ∈ M := by simpa [Mf] using he₁
    have h2 : e₂ ∈ M := by simpa [Mf] using he₂
    induction e₁ using Sym2.inductionOn with
    | _ a₁ b₁ => induction e₂ using Sym2.inductionOn with
      | _ a₂ b₂ =>
        have hne₁ : a₁ ≠ b₁ := by simpa [K3] using hM.1 h1
        have hne₂ : a₂ ≠ b₂ := by simpa [K3] using hM.1 h2
        have hd := Set.disjoint_left.mp (hM.2 h1 h2 hne)
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp_all
  have hy_le : ∀ y : E(G) → ℕ, G.IsCapacitatedMatching (fun _ ↦ 1) y → ∑ e : E(G), y e ≤ 1 := by
    intro y hy
    let M := (@simpleGraphMatchingToUnitCapacitatedEquiv (Fin 3) K3 instFin).symm ⟨y, hy⟩
    have h := @sum_simpleGraphMatchingToUnitCapacitatedEquiv (Fin 3) K3 instFin M
    rw [Equiv.apply_symm_apply] at h; exact h ▸ hM_le M.1 M.2
  have hvc : K3.vertexCoverNum = 2 := by
    rw [show K3 = SimpleGraph.completeGraph (Fin 3) from rfl, SimpleGraph.vertexCoverNum_top,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
  exact ⟨instFin, fun _ ↦ (1 : ℚ) / 2, hfrac, hsum, hy_le, hM_le, hvc⟩

end FractionalMatchings

end PaperLib.Combinatorics.GraphMatchingKonigInterop
