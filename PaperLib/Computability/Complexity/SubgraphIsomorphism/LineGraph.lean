module

public import PaperLib.Computability.Complexity.SubgraphIsomorphism.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases

/-!
# Line Graph Functoriality and Obstructions for Subgraph Isomorphism

Establishes positive transfer of node-induced subgraph isomorphism under the line graph functor
(`PaperLib.SimpleGraph.IsNodeInducedSubgraphIso.lineGraph` and
`PaperLib.SimpleGraph.IsNodeInducedSubgraphIso.lineGraph_edgeInduced` when the pattern has no
isolated edges), together with three concrete finite counterexamples showing that the unguarded
equivalence between `PaperLib.SimpleGraph.IsNodeInducedSubgraphIso H' H` and
`PaperLib.SimpleGraph.IsEdgeInducedSubgraphIso H'.lineGraph H.lineGraph` fails in both directions
even on connected graphs without isolated vertices:

1. `PaperLib.SimpleGraph.exists_lineGraph_edgeInduced_not_nodeInduced_triangle_path3`
   ($H = K_3$, $H' = P_3$);
2. `PaperLib.SimpleGraph.exists_lineGraph_iso_not_nodeInduced_claw_triangle`
   ($H = K_{1,3}$, $H' = K_3$, Whitney's exception where even $L(H') \simeq_g L(H)$ holds);
3. `PaperLib.SimpleGraph.exists_nodeInduced_not_lineGraph_edgeInduced_path5_twoK2`
   ($H = P_5$, $H' = 2K_2$, demonstrating sharpness of the no-isolated-edges hypothesis).

## Main results

- **Positive line-graph transfer**: `PaperLib.SimpleGraph.IsNodeInducedSubgraphIso.lineGraph`,
  `PaperLib.SimpleGraph.IsNodeInducedSubgraphIso.lineGraph_edgeInduced`.
- **Counterexamples & sharpness**:
  `PaperLib.SimpleGraph.exists_lineGraph_edgeInduced_not_nodeInduced_triangle_path3`,
  `PaperLib.SimpleGraph.exists_lineGraph_iso_not_nodeInduced_claw_triangle`,
  `PaperLib.SimpleGraph.exists_nodeInduced_not_lineGraph_edgeInduced_path5_twoK2`.

## References

- H. Whitney, *Congruent Graphs and the Connectivity of Graphs*, American Journal of Mathematics
  (1932), DOI `10.2307/2371086`.
- F. Harary, *Graph Theory*, Addison-Wesley, Reading, MA (1969), ISBN `0-201-02787-9`.
- R. Diestel, *Graph Theory*, Springer, Berlin (2025), DOI `10.1007/978-3-662-70107-2`.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Section 1: Positive Transfer Under the Line Graph Functor -/

/-- Node-induced subgraph isomorphism transfers functorially to line graphs: if `H'` is
isomorphic to a node-induced subgraph of `H`, then `H'.lineGraph` is isomorphic to a node-induced
subgraph of `H.lineGraph`. -/
theorem IsNodeInducedSubgraphIso.lineGraph {V V' : Type*}
    {H' : _root_.SimpleGraph V'} {H : _root_.SimpleGraph V}
    (h : IsNodeInducedSubgraphIso H' H) :
    IsNodeInducedSubgraphIso H'.lineGraph H.lineGraph := by
  rw [isNodeInducedSubgraphIso_iff_isIndContained] at h ⊢
  exact h.lineGraph

/-- If `H'` is isomorphic to a node-induced subgraph of `H` and every edge of `H'` shares a
vertex with another edge of `H'`, then `H'.lineGraph` is isomorphic to an edge-induced subgraph of
`H.lineGraph`. -/
theorem IsNodeInducedSubgraphIso.lineGraph_edgeInduced {V V' : Type*}
    {H' : _root_.SimpleGraph V'} {H : _root_.SimpleGraph V}
    (h : IsNodeInducedSubgraphIso H' H)
    (hnoiso : ∀ e : H'.edgeSet, ∃ e' : H'.edgeSet, H'.lineGraph.Adj e e') :
    IsEdgeInducedSubgraphIso H'.lineGraph H.lineGraph := by
  rw [isEdgeInducedSubgraphIso_iff]
  exact ⟨hnoiso, ((isNodeInducedSubgraphIso_iff_isIndContained H' H).mp h).lineGraph.isContained⟩

/-! ### Section 2: Concrete Finite Obstructions in Both Directions -/

private def k3EdgeEquivFin3 : (⊤ : _root_.SimpleGraph (Fin 3)).edgeSet ≃ Fin 3 where
  toFun e :=
    if (0 : Fin 3) ∉ (e : Sym2 (Fin 3)) then 0
    else if (1 : Fin 3) ∉ (e : Sym2 (Fin 3)) then 1
    else 2
  invFun k := ⟨s(k + 1, k + 2), by fin_cases k <;> decide⟩
  left_inv e := by
    rcases e with ⟨x, hx⟩
    induction x using Sym2.ind with | h a b =>
    fin_cases a <;> fin_cases b <;> first | exact absurd hx (by decide) | simp [Sym2.eq_swap]
  right_inv k := by fin_cases k <;> decide

private lemma k3_edgeSet_inter_nonempty (e₁ e₂ : (⊤ : _root_.SimpleGraph (Fin 3)).edgeSet) :
    (e₁ ∩ e₂ : Set (Fin 3)).Nonempty := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, k3EdgeEquivFin3 e₁ = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, k3EdgeEquivFin3 e₂ = j := ⟨_, rfl⟩
  have he₁ : e₁ = k3EdgeEquivFin3.symm i := (k3EdgeEquivFin3.symm_apply_eq.mpr hi.symm).symm
  have he₂ : e₂ = k3EdgeEquivFin3.symm j := (k3EdgeEquivFin3.symm_apply_eq.mpr hj.symm).symm
  rw [he₁, he₂]
  fin_cases i <;> fin_cases j <;> simp [k3EdgeEquivFin3, Set.Nonempty]

private def k3LineGraphIsoK3 :
    (⊤ : _root_.SimpleGraph (Fin 3)).lineGraph ≃g (⊤ : _root_.SimpleGraph (Fin 3)) where
  toEquiv := k3EdgeEquivFin3
  map_rel_iff' := by
    intro e₁ e₂
    simp only [lineGraph, top_adj, k3_edgeSet_inter_nonempty e₁ e₂, and_true]
    exact k3EdgeEquivFin3.injective.eq_iff.not

private lemma mem_claw_edgeSet (e : (completeBipartiteGraph (Fin 1) (Fin 3)).edgeSet) :
    (Sum.inl 0 : Fin 1 ⊕ Fin 3) ∈ (e : Sym2 (Fin 1 ⊕ Fin 3)) := by
  rcases e with ⟨x, hx⟩
  induction x using Sym2.ind with | h a b =>
  rcases a with a | a <;> rcases b with b | b
  · simp at hx
  · fin_cases a; simp
  · fin_cases b; simp
  · simp at hx

private def clawEdgeEquivFin3 :
    (completeBipartiteGraph (Fin 1) (Fin 3)).edgeSet ≃ Fin 3 where
  toFun e :=
    if s(Sum.inl 0, Sum.inr 0) = (e : Sym2 (Fin 1 ⊕ Fin 3)) then 0
    else if s(Sum.inl 0, Sum.inr 1) = (e : Sym2 (Fin 1 ⊕ Fin 3)) then 1
    else 2
  invFun j := ⟨s(Sum.inl 0, Sum.inr j), by simp⟩
  left_inv e := by
    rcases e with ⟨x, hx⟩
    induction x using Sym2.ind with | h a b =>
    rcases a with a | a <;> rcases b with b | b
    · simp at hx
    · fin_cases a; fin_cases b <;> simp
    · fin_cases b; fin_cases a <;> simp [Sym2.eq_swap]
    · simp at hx
  right_inv j := by fin_cases j <;> decide

private def clawLineGraphIsoK3 :
    (completeBipartiteGraph (Fin 1) (Fin 3)).lineGraph ≃g (⊤ : _root_.SimpleGraph (Fin 3)) where
  toEquiv := clawEdgeEquivFin3
  map_rel_iff' := by
    intro e₁ e₂
    have hinter : (e₁ ∩ e₂ : Set (Fin 1 ⊕ Fin 3)).Nonempty :=
      ⟨Sum.inl 0, mem_claw_edgeSet e₁, mem_claw_edgeSet e₂⟩
    simp only [lineGraph, top_adj, hinter, and_true]
    exact clawEdgeEquivFin3.injective.eq_iff.not

/-- Counterexample in the reverse direction: for $H = K_3$ (`⊤ : SimpleGraph (Fin 3)`) and
$H' = P_3$ (`SimpleGraph.pathGraph 3`), `H'.lineGraph` ($K_2$) is isomorphic to an edge-induced
subgraph of `H.lineGraph` ($K_3$), yet `H'` is not isomorphic to a node-induced subgraph of `H`.
-/
theorem exists_lineGraph_edgeInduced_not_nodeInduced_triangle_path3 :
    ∃ (H : _root_.SimpleGraph (Fin 3)) (H' : _root_.SimpleGraph (Fin 3)),
      IsEdgeInducedSubgraphIso H'.lineGraph H.lineGraph ∧ ¬ IsNodeInducedSubgraphIso H' H := by
  refine ⟨⊤, pathGraph 3, ?_, ?_⟩
  · rw [isEdgeInducedSubgraphIso_iff]
    refine ⟨?_, ⟨(Copy.ofLE (pathGraph 3) ⊤ le_top).lineGraph⟩⟩
    rintro ⟨x, hx⟩
    induction x using Sym2.ind with | h a b =>
    fin_cases a <;> fin_cases b <;> dsimp at hx ⊢
    · exact absurd hx (by decide)
    · refine ⟨⟨s(1, 2), by decide⟩, lineGraph_adj_iff_exists.mpr ⟨?_, 1, by simp, by simp⟩⟩
      intro heq; simp at heq
    · exact absurd hx (by decide)
    · refine ⟨⟨s(1, 2), by decide⟩, lineGraph_adj_iff_exists.mpr ⟨?_, 1, by simp, by simp⟩⟩
      intro heq; simp at heq
    · exact absurd hx (by decide)
    · refine ⟨⟨s(0, 1), by decide⟩, lineGraph_adj_iff_exists.mpr ⟨?_, 1, by simp, by simp⟩⟩
      intro heq; simp at heq
    · exact absurd hx (by decide)
    · refine ⟨⟨s(0, 1), by decide⟩, lineGraph_adj_iff_exists.mpr ⟨?_, 1, by simp, by simp⟩⟩
      intro heq; simp at heq
    · exact absurd hx (by decide)
  · rw [isNodeInducedSubgraphIso_iff_isIndContained]
    rintro ⟨f⟩
    have hadj : (⊤ : _root_.SimpleGraph (Fin 3)).Adj (f 0) (f 2) := f.injective.ne (by decide)
    exact absurd (f.map_rel_iff.mp hadj) (by decide)

/-- Whitney counterexample: for the claw $H = K_{1,3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`)
and the triangle $H' = K_3$ (`⊤ : SimpleGraph (Fin 3)`), their line graphs are isomorphic
(`Nonempty (H'.lineGraph ≃g H.lineGraph)`) and `H'.lineGraph` is an edge-induced subgraph of
`H.lineGraph`, yet `H'` is not isomorphic to a node-induced subgraph of `H`. -/
theorem exists_lineGraph_iso_not_nodeInduced_claw_triangle :
    ∃ (H : _root_.SimpleGraph (Fin 1 ⊕ Fin 3)) (H' : _root_.SimpleGraph (Fin 3)),
      Nonempty (H'.lineGraph ≃g H.lineGraph) ∧
        IsEdgeInducedSubgraphIso H'.lineGraph H.lineGraph ∧
        ¬ IsNodeInducedSubgraphIso H' H := by
  let iso : (⊤ : _root_.SimpleGraph (Fin 3)).lineGraph ≃g
      (completeBipartiteGraph (Fin 1) (Fin 3)).lineGraph :=
    k3LineGraphIsoK3.trans clawLineGraphIsoK3.symm
  refine ⟨completeBipartiteGraph (Fin 1) (Fin 3), ⊤, ⟨iso⟩, ?_, ?_⟩
  · rw [isEdgeInducedSubgraphIso_iff]
    refine ⟨fun e ↦ ?_, ⟨iso.toCopy⟩⟩
    refine ⟨k3LineGraphIsoK3.symm (k3LineGraphIsoK3 e + 1), ?_⟩
    rw [← k3LineGraphIsoK3.map_rel_iff, k3LineGraphIsoK3.apply_symm_apply]
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, k3LineGraphIsoK3 e = k := ⟨_, rfl⟩
    rw [hk]
    fin_cases k <;> decide
  · rw [isNodeInducedSubgraphIso_iff_isIndContained]
    rintro ⟨f⟩
    have hadj01 : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (f 0) (f 1) :=
      f.map_rel_iff.mpr (by decide)
    have hadj02 : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (f 0) (f 2) :=
      f.map_rel_iff.mpr (by decide)
    have hadj12 : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (f 1) (f 2) :=
      f.map_rel_iff.mpr (by decide)
    rcases h0 : f 0 with a0 | b0 <;> rcases h1 : f 1 with a1 | b1 <;>
      rcases h2 : f 2 with a2 | b2 <;> simp_all

private def twoK2Graph : _root_.SimpleGraph (Fin 4) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
      (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h2, h3⟩ | ⟨h3, h2⟩ <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h2, h3⟩ | ⟨h3, h2⟩ <;> omega⟩

private instance instDecidableRelTwoK2GraphAdj : DecidableRel twoK2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2)))

/-- Sharpness counterexample for isolated edges: for $H = P_5$ (`SimpleGraph.pathGraph 5`) and
$H' = 2K_2$ on `Fin 4` (which has no isolated vertices, but consists of two isolated edges),
`H'` is isomorphic to a node-induced subgraph of `H` (via vertices `{0, 1, 3, 4}`), yet
`H'.lineGraph` ($2K_1$) has isolated vertices and is not isomorphic to an edge-induced subgraph of
`H.lineGraph`. -/
theorem exists_nodeInduced_not_lineGraph_edgeInduced_path5_twoK2 :
    ∃ (H : _root_.SimpleGraph (Fin 5)) (H' : _root_.SimpleGraph (Fin 4)),
      IsNodeInducedSubgraphIso H' H ∧ ¬ IsEdgeInducedSubgraphIso H'.lineGraph H.lineGraph := by
  refine ⟨pathGraph 5, twoK2Graph, ?_, ?_⟩
  · rw [isNodeInducedSubgraphIso_iff_isIndContained]
    let embFn : Fin 4 → Fin 5 := ![0, 1, 3, 4]
    have hinj : Function.Injective embFn := by decide
    refine ⟨⟨⟨embFn, hinj⟩, ?_⟩⟩
    intro u v
    fin_cases u <;> fin_cases v <;> simp [embFn, twoK2Graph, pathGraph_adj]
  · rw [isEdgeInducedSubgraphIso_iff]
    rintro ⟨hnoiso, _⟩
    obtain ⟨⟨x, hx⟩, hadj⟩ := hnoiso ⟨s(0, 1), by decide⟩
    rw [lineGraph_adj_iff_exists] at hadj
    induction x using Sym2.ind with | h a b =>
    fin_cases a <;> fin_cases b <;> dsimp at hx hadj
    · simp [twoK2Graph] at hx
    · exact hadj.1 rfl
    · simp [twoK2Graph] at hx
    · simp [twoK2Graph] at hx
    · exact hadj.1 (Subtype.ext (Sym2.eq_swap))
    · simp [twoK2Graph] at hx
    · simp [twoK2Graph] at hx
    · simp [twoK2Graph] at hx
    · simp [twoK2Graph] at hx
    · simp [twoK2Graph] at hx
    · simp [twoK2Graph] at hx
    · obtain ⟨v, hv1, hv2⟩ := hadj.2
      fin_cases v <;> simp at hv1 hv2
    · simp [twoK2Graph] at hx
    · simp [twoK2Graph] at hx
    · obtain ⟨v, hv1, hv2⟩ := hadj.2
      fin_cases v <;> simp at hv1 hv2
    · simp [twoK2Graph] at hx

end PaperLib.SimpleGraph
