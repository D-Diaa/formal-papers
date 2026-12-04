module

public import PaperLib.Computability.Complexity.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Tactic.FinCases

/-!
# Subgraph Isomorphism: Edge-Induced Subgraphs, Canonical Equivalences, and Encodings

Defines edge-induced subgraphs (`PaperLib.SimpleGraph.Subgraph.IsEdgeInduced`,
`PaperLib.SimpleGraph.edgeSpanSubgraph`), node-induced and edge-induced subgraph isomorphism
relations (`PaperLib.SimpleGraph.IsNodeInducedSubgraphIso`,
`PaperLib.SimpleGraph.IsEdgeInducedSubgraphIso`), proves their canonical characterizations
(`PaperLib.SimpleGraph.isNodeInducedSubgraphIso_iff_isIndContained` and
`PaperLib.SimpleGraph.isEdgeInducedSubgraphIso_iff`) via `SimpleGraph.IsIndContained` (`⊴`) and
`SimpleGraph.IsContained` (`⊑`), defines the canonical finite decision carrier
`PaperLib.Computability.SGIInstance`, its injective prefix-free encoding
`PaperLib.Computability.encodeSGI`, the decision languages
`PaperLib.Computability.nodeInducedSGILanguage` and
`PaperLib.Computability.edgeInducedSGILanguage`, and establishes nontriviality of both languages
under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.Subgraph.IsEdgeInduced`: edge-induced (isolated-vertex-free) subgraph
  predicate.
- `PaperLib.SimpleGraph.edgeSpanSubgraph`: subgraph spanned by a subset of edges.
- `PaperLib.SimpleGraph.IsNodeInducedSubgraphIso`: node-induced subgraph isomorphism relation.
- `PaperLib.SimpleGraph.IsEdgeInducedSubgraphIso`: edge-induced subgraph isomorphism relation.
- `PaperLib.Computability.SGIInstance`: canonical finite decision-problem carrier for Subgraph
  Isomorphism.
- `PaperLib.Computability.encodeSGI`: disjoint-sum adjacency-matrix bit-string encoding of
  `SGIInstance`.
- `PaperLib.Computability.nodeInducedSGILanguage`,
  `PaperLib.Computability.edgeInducedSGILanguage`: canonical decision languages for node-induced
  and edge-induced subgraph isomorphism.

## Main results

- `PaperLib.SimpleGraph.Subgraph.isEdgeInduced_iff_forall`: pointwise incidence characterization
  of edge-induced subgraphs.
- `PaperLib.SimpleGraph.isEdgeInduced_edgeSpanSubgraph`: every edge-spanned subgraph is
  edge-induced.
- `PaperLib.SimpleGraph.isNodeInducedSubgraphIso_iff_isIndContained`: node-induced subgraph
  isomorphism is equivalent to induced containment (`⊴`).
- `PaperLib.SimpleGraph.isEdgeInducedSubgraphIso_iff`: edge-induced subgraph isomorphism is
  equivalent to having no isolated vertices together with subgraph containment (`⊑`).
- `PaperLib.Computability.encodeSGI_injective`: injectivity of `encodeSGI`.
- `PaperLib.Computability.exists_mem_and_not_mem_nodeInducedSGILanguage`,
  `PaperLib.Computability.exists_mem_and_not_mem_edgeInducedSGILanguage`: nontriviality of both
  decision languages.

## References

- R. Diestel, *Graph Theory*, Springer, Berlin (2025), DOI `10.1007/978-3-662-70107-2`.
- F. Harary, *Graph Theory*, Addison-Wesley, Reading, MA (1969), ISBN `0-201-02787-9`.
- J. R. Ullmann, *An algorithm for subgraph isomorphism*, J. Assoc. Comput. Mach. 23 (1976),
  31–42, DOI `10.1145/321921.321925`.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman and Company (1979), ISBN `0-7167-1045-5`.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Section 1: Edge-Induced Subgraphs and Subgraph Isomorphism Relations -/

/-- A subgraph `F : G.Subgraph` is *edge-induced* if it has no isolated vertices, that is, its
vertex set coincides with the set of endpoints of its edges `{v : V | ∃ w : V, F.Adj v w}`. -/
def Subgraph.IsEdgeInduced {V : Type*} {G : _root_.SimpleGraph V} (F : G.Subgraph) : Prop :=
  F.verts = {v : V | ∃ w : V, F.Adj v w}

/-- Equivalence characterization of `PaperLib.SimpleGraph.Subgraph.IsEdgeInduced`. -/
@[grind =]
lemma Subgraph.isEdgeInduced_iff {V : Type*} {G : _root_.SimpleGraph V} {F : G.Subgraph} :
    Subgraph.IsEdgeInduced F ↔ F.verts = {v : V | ∃ w : V, F.Adj v w} := by
  rfl

/-- Pointwise vertex-incidence characterization of
`PaperLib.SimpleGraph.Subgraph.IsEdgeInduced`. -/
theorem Subgraph.isEdgeInduced_iff_forall {V : Type*} {G : _root_.SimpleGraph V}
    {F : G.Subgraph} :
    Subgraph.IsEdgeInduced F ↔ ∀ v : V, v ∈ F.verts → ∃ w : V, F.Adj v w := by
  rw [Subgraph.isEdgeInduced_iff, Set.ext_iff]
  exact ⟨fun h v hv ↦ (h v).mp hv, fun h v ↦ ⟨h v, fun ⟨w, hw⟩ ↦ F.edge_vert hw⟩⟩

/-- The edge-induced subgraph of `G` spanned by a subset of edges `E' ⊆ G.edgeSet`. -/
def edgeSpanSubgraph {V : Type*} (G : _root_.SimpleGraph V) (E' : Set (Sym2 V))
    (hE : E' ⊆ G.edgeSet) : G.Subgraph where
  verts := {v | ∃ e ∈ E', v ∈ e}
  Adj u v := s(u, v) ∈ E'
  adj_sub h := G.mem_edgeSet.mp (hE h)
  edge_vert h := ⟨_, h, Sym2.mem_mk_left _ _⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

/-- Vertex set of `PaperLib.SimpleGraph.edgeSpanSubgraph`. -/
@[simp, grind =]
lemma edgeSpanSubgraph_verts {V : Type*} (G : _root_.SimpleGraph V) (E' : Set (Sym2 V))
    (hE : E' ⊆ G.edgeSet) :
    (edgeSpanSubgraph G E' hE).verts = {v | ∃ e ∈ E', v ∈ e} := by
  rfl

/-- Adjacency relation of `PaperLib.SimpleGraph.edgeSpanSubgraph`. -/
@[simp, grind =]
lemma edgeSpanSubgraph_adj {V : Type*} (G : _root_.SimpleGraph V) (E' : Set (Sym2 V))
    (hE : E' ⊆ G.edgeSet) (u v : V) :
    (edgeSpanSubgraph G E' hE).Adj u v ↔ s(u, v) ∈ E' := by
  rfl

/-- Every subgraph constructed via `PaperLib.SimpleGraph.edgeSpanSubgraph` is edge-induced. -/
theorem isEdgeInduced_edgeSpanSubgraph {V : Type*} (G : _root_.SimpleGraph V) (E' : Set (Sym2 V))
    (hE : E' ⊆ G.edgeSet) : Subgraph.IsEdgeInduced (edgeSpanSubgraph G E' hE) := by
  rw [Subgraph.isEdgeInduced_iff_forall]
  rintro v ⟨e, he, hv⟩
  induction e using Sym2.ind with | h a b =>
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨b, he⟩
  · exact ⟨a, by rwa [edgeSpanSubgraph_adj, Sym2.eq_swap]⟩

/-- `H'` is isomorphic to a node-induced subgraph of `H`. -/
def IsNodeInducedSubgraphIso {V V' : Type*} (H' : _root_.SimpleGraph V')
    (H : _root_.SimpleGraph V) : Prop :=
  ∃ F : H.Subgraph, F.IsInduced ∧ Nonempty (F.coe ≃g H')

/-- Equivalence characterization of `PaperLib.SimpleGraph.IsNodeInducedSubgraphIso`. -/
@[grind =]
lemma isNodeInducedSubgraphIso_iff {V V' : Type*} (H' : _root_.SimpleGraph V')
    (H : _root_.SimpleGraph V) :
    IsNodeInducedSubgraphIso H' H ↔
      ∃ F : H.Subgraph, F.IsInduced ∧ Nonempty (F.coe ≃g H') := by
  rfl

/-- Node-induced subgraph isomorphism `IsNodeInducedSubgraphIso H' H` holds if and only if
`H' ⊴ H` (there exists a graph embedding `H' ↪g H`). -/
theorem isNodeInducedSubgraphIso_iff_isIndContained {V V' : Type*}
    (H' : _root_.SimpleGraph V') (H : _root_.SimpleGraph V) :
    IsNodeInducedSubgraphIso H' H ↔ H' ⊴ H := by
  rw [isNodeInducedSubgraphIso_iff, isIndContained_iff_exists_iso_subgraph]
  exact ⟨fun ⟨F, hF, ⟨e⟩⟩ ↦ ⟨F, e.symm, hF⟩, fun ⟨F, e, hF⟩ ↦ ⟨F, hF, ⟨e.symm⟩⟩⟩

/-- `H'` is isomorphic to an edge-induced subgraph of `H`. -/
def IsEdgeInducedSubgraphIso {V V' : Type*} (H' : _root_.SimpleGraph V')
    (H : _root_.SimpleGraph V) : Prop :=
  ∃ F : H.Subgraph, Subgraph.IsEdgeInduced F ∧ Nonempty (F.coe ≃g H')

/-- Edge-induced subgraph isomorphism `IsEdgeInducedSubgraphIso H' H` holds if and only if `H'`
has no isolated vertices (`∀ u : V', ∃ v : V', H'.Adj u v`) and `H' ⊑ H` (`Nonempty (Copy H' H)`).
-/
theorem isEdgeInducedSubgraphIso_iff {V V' : Type*}
    (H' : _root_.SimpleGraph V') (H : _root_.SimpleGraph V) :
    IsEdgeInducedSubgraphIso H' H ↔ (∀ u : V', ∃ v : V', H'.Adj u v) ∧ H' ⊑ H := by
  constructor
  · rintro ⟨F, hF, ⟨e⟩⟩
    refine ⟨fun u ↦ ?_, ⟨F.coeCopy.comp e.symm.toCopy⟩⟩
    obtain ⟨w, hw⟩ := (Subgraph.isEdgeInduced_iff_forall.mp hF) (e.symm u).1 (e.symm u).2
    refine ⟨e ⟨w, F.edge_vert hw.symm⟩, ?_⟩
    have hadj : H'.Adj (e (e.symm u)) (e ⟨w, F.edge_vert hw.symm⟩) := e.map_rel_iff.mpr hw
    simpa using hadj
  · rintro ⟨hnoiso, ⟨f⟩⟩
    refine ⟨f.toSubgraph, ?_, ⟨f.isoToSubgraph.symm⟩⟩
    rw [Subgraph.isEdgeInduced_iff_forall]
    rintro v ⟨u, _, rfl⟩
    obtain ⟨w, huw⟩ := hnoiso u
    exact ⟨f w, u, w, huw, rfl, rfl⟩

end PaperLib.SimpleGraph

open Computability

namespace PaperLib.Computability

/-! ### Section 2: Canonical SGI Carrier, Prefix-Free Encoding, Languages, and Witnesses -/

/-- Canonical carrier for Subgraph Isomorphism decision problems: a pair `(G, H)` of finite
simple graphs where `G` is the host graph and `H` is the pattern graph. -/
abbrev SGIInstance : Type := _root_.SimpleGraph.FinGraph × _root_.SimpleGraph.FinGraph

/-- Canonical disjoint-sum bit-string encoding of `SGIInstance`, pairing the row-major
adjacency-matrix bit-strings of the host graph and pattern graph. -/
noncomputable def encodeSGI : SGIInstance → List (Bool ⊕ Bool) :=
  encodeProdList _root_.SimpleGraph.encodeFinGraph _root_.SimpleGraph.encodeFinGraph

/-- Pair evaluation of `PaperLib.Computability.encodeSGI`. -/
@[simp, grind =]
lemma encodeSGI_apply (G H : _root_.SimpleGraph.FinGraph) :
    encodeSGI (G, H) =
      (_root_.SimpleGraph.encodeFinGraph G).map Sum.inl ++
        (_root_.SimpleGraph.encodeFinGraph H).map Sum.inr := by
  exact encodeProdList_apply _root_.SimpleGraph.encodeFinGraph _root_.SimpleGraph.encodeFinGraph G H

/-- Bit-length of `PaperLib.Computability.encodeSGI I`. -/
@[simp, grind =]
lemma length_encodeSGI (I : SGIInstance) :
    (encodeSGI I).length = I.1.1 * I.1.1 + I.2.1 * I.2.1 := by
  simp [encodeSGI]

/-- `PaperLib.Computability.encodeSGI` is injective on `SGIInstance`. -/
theorem encodeSGI_injective : Function.Injective encodeSGI := by
  rintro ⟨G₁, H₁⟩ ⟨G₂, H₂⟩ h
  have hG : _root_.SimpleGraph.encodeFinGraph G₁ = _root_.SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeSGI_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hH : _root_.SimpleGraph.encodeFinGraph H₁ = _root_.SimpleGraph.encodeFinGraph H₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeSGI_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (_root_.SimpleGraph.encodeFinGraph_injective hG)
    (_root_.SimpleGraph.encodeFinGraph_injective hH)

/-- The canonical Node-Induced Subgraph Isomorphism decision language: pairs `(G, H)` such that
`H` is isomorphic to a node-induced subgraph of `G`. -/
def nodeInducedSGILanguage : Set SGIInstance :=
  {I | PaperLib.SimpleGraph.IsNodeInducedSubgraphIso I.2.2 I.1.2}

/-- Membership characterization for `PaperLib.Computability.nodeInducedSGILanguage`. -/
@[simp, grind =]
lemma mem_nodeInducedSGILanguage_iff {I : SGIInstance} :
    I ∈ nodeInducedSGILanguage ↔
      PaperLib.SimpleGraph.IsNodeInducedSubgraphIso I.2.2 I.1.2 := by
  rfl

/-- The canonical Edge-Induced Subgraph Isomorphism decision language: pairs `(G, H)` such that
`H` is isomorphic to an edge-induced subgraph of `G`. -/
def edgeInducedSGILanguage : Set SGIInstance :=
  {I | PaperLib.SimpleGraph.IsEdgeInducedSubgraphIso I.2.2 I.1.2}

/-- Membership characterization for `PaperLib.Computability.edgeInducedSGILanguage`. -/
@[simp, grind =]
lemma mem_edgeInducedSGILanguage_iff {I : SGIInstance} :
    I ∈ edgeInducedSGILanguage ↔
      PaperLib.SimpleGraph.IsEdgeInducedSubgraphIso I.2.2 I.1.2 := by
  rfl

private def yesWitnessNodeSGI : SGIInstance := (⟨3, ⊤⟩, ⟨2, ⊤⟩)

private def noWitnessNodeSGI : SGIInstance := (⟨2, ⊤⟩, ⟨3, ⊤⟩)

private lemma yesWitnessNodeSGI_mem : yesWitnessNodeSGI ∈ nodeInducedSGILanguage := by
  rw [mem_nodeInducedSGILanguage_iff,
    PaperLib.SimpleGraph.isNodeInducedSubgraphIso_iff_isIndContained]
  dsimp only [yesWitnessNodeSGI]
  exact ⟨_root_.SimpleGraph.Embedding.completeGraph ⟨Fin.castSucc, Fin.castSucc_injective 2⟩⟩

private lemma noWitnessNodeSGI_not_mem : noWitnessNodeSGI ∉ nodeInducedSGILanguage := by
  rw [mem_nodeInducedSGILanguage_iff,
    PaperLib.SimpleGraph.isNodeInducedSubgraphIso_iff_isIndContained]
  rintro ⟨f⟩
  have hcard := Fintype.card_le_of_embedding f.toEmbedding
  change Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) at hcard
  simp at hcard

/-- Non-vacuity: `nodeInducedSGILanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_nodeInducedSGILanguage :
    ∃ I₁ I₂ : SGIInstance, I₁ ∈ nodeInducedSGILanguage ∧ I₂ ∉ nodeInducedSGILanguage :=
  ⟨yesWitnessNodeSGI, noWitnessNodeSGI, yesWitnessNodeSGI_mem, noWitnessNodeSGI_not_mem⟩

private def yesWitnessEdgeSGI : SGIInstance := (⟨3, ⊤⟩, ⟨2, ⊤⟩)

private def noWitnessEdgeSGI : SGIInstance := (⟨2, ⊤⟩, ⟨3, ⊤⟩)

private lemma yesWitnessEdgeSGI_mem : yesWitnessEdgeSGI ∈ edgeInducedSGILanguage := by
  rw [mem_edgeInducedSGILanguage_iff, PaperLib.SimpleGraph.isEdgeInducedSubgraphIso_iff]
  dsimp only [yesWitnessEdgeSGI]
  refine ⟨fun u ↦ ⟨1 - u, by fin_cases u <;> decide⟩, ?_⟩
  exact ⟨(_root_.SimpleGraph.Embedding.completeGraph
    ⟨Fin.castSucc, Fin.castSucc_injective 2⟩).toCopy⟩

private lemma noWitnessEdgeSGI_not_mem : noWitnessEdgeSGI ∉ edgeInducedSGILanguage := by
  rw [mem_edgeInducedSGILanguage_iff, PaperLib.SimpleGraph.isEdgeInducedSubgraphIso_iff]
  rintro ⟨_, ⟨f⟩⟩
  have hcard := Fintype.card_le_of_embedding f.toEmbedding
  change Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) at hcard
  simp at hcard

/-- Non-vacuity: `edgeInducedSGILanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_edgeInducedSGILanguage :
    ∃ I₁ I₂ : SGIInstance, I₁ ∈ edgeInducedSGILanguage ∧ I₂ ∉ edgeInducedSGILanguage :=
  ⟨yesWitnessEdgeSGI, noWitnessEdgeSGI, yesWitnessEdgeSGI_mem, noWitnessEdgeSGI_not_mem⟩

end PaperLib.Computability
