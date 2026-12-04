module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.ThresholdSigned

import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.DifferenceWeights
import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension.VicinalComponents

/-!
# Benzaken–Hammer–de Werra Theorem on Threshold Signed and Dilworth-$2$ Graphs

This module proves the **Benzaken–Hammer–de Werra theorem**
(`PaperLib.SimpleGraph.IsDilworth2Graph.isThresholdSignedGraph`) and its full equivalence
(`PaperLib.SimpleGraph.isThresholdSignedGraph_iff_isDilworth2Graph`) on canonical `SimpleGraph`
carriers, together with base cases and separation witnesses, unconditionally under standard Lean
axioms: a finite simple graph admits a bounded-weight threshold signed representation `(a, S, T)`
with `|a v| < min S T` if and only if its vertex set can be partitioned into at most two vicinal
chains.

## Main results

* `PaperLib.SimpleGraph.isThresholdSignedGraph_iff_isDilworth2Graph_of_isThresholdGraph`: on any
  finite threshold graph, the threshold signed and Dilworth-$2$ properties coincide directly.
* `PaperLib.SimpleGraph.isThresholdSignedGraph_and_not_isThresholdGraph_pathGraph_four`:
  `pathGraph 4` is a threshold signed Dilworth-$2$ graph that is not a threshold graph.
* `PaperLib.SimpleGraph.not_isThresholdSignedGraph_of_not_isDilworth2Graph`: any finite graph
  failing to be Dilworth-$2$ fails to be threshold signed.
* `PaperLib.SimpleGraph.not_isThresholdSignedGraph_and_not_isDilworth2Graph_octahedralGraph_three`:
  the $3$-octahedron `octahedralGraph 3` is neither threshold signed nor Dilworth-$2$.
* `PaperLib.SimpleGraph.IsDilworth2Graph.isThresholdSignedGraph`: every finite Dilworth-$2$ graph
  admits a bounded-weight threshold signed representation.
* `PaperLib.SimpleGraph.isThresholdSignedGraph_iff_isDilworth2Graph`: exact equivalence between
  finite threshold signed graphs and Dilworth-$2$ graphs.

## References

* C. Benzaken, P. L. Hammer, and D. de Werra, *Threshold characterization of graphs with Dilworth
  number two*, J. Graph Theory **9** (1985), no. 2, 245–267, doi:10.1002/jgt.3190090207.
* S. Foldes and P. L. Hammer, *The Dilworth number of a graph*, in *Advances in Graph Theory*,
  Annals of Discrete Mathematics **3**, North-Holland, Amsterdam, 1978, pp. 211–219.
* N. V. R. Mahadev and U. N. Peled, *Threshold Graphs and Related Topics*, Annals of Discrete
  Mathematics **56**, North-Holland, Amsterdam, 1995, ISBN 978-0-444-89287-4.

## Tags

simple graph, threshold signed graph, Dilworth number, vicinal preorder, Benzaken-Hammer-de Werra
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Base Cases and Separation Witnesses -/

section BaseAndWitnesses

/-- On any finite threshold graph, being threshold signed and being a Dilworth-$2$ graph are
equivalent directly. -/
theorem isThresholdSignedGraph_iff_isDilworth2Graph_of_isThresholdGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    G.IsThresholdSignedGraph ↔ G.IsDilworth2Graph :=
  ⟨fun _ ↦ hG.isDilworth2Graph, fun _ ↦ hG.isThresholdSignedGraph⟩

/-- Separation witness beyond threshold graphs: `pathGraph 4` is a threshold signed graph and a
Dilworth-$2$ graph, yet is not a threshold graph. -/
theorem isThresholdSignedGraph_and_not_isThresholdGraph_pathGraph_four :
    (pathGraph 4).IsThresholdSignedGraph ∧ (pathGraph 4).IsDilworth2Graph ∧
      ¬ (pathGraph 4).IsThresholdGraph :=
  ⟨isThresholdSignedGraph_pathGraph_four, isThresholdSignedGraph_pathGraph_four.isDilworth2Graph,
    isSplit_and_c4Free_twoK2Free_not_isThresholdGraph_pathGraph_four.2.2.2⟩

/-- Contrapositive obstruction: any finite simple graph that is not a Dilworth-$2$ graph fails to
be a threshold signed graph. -/
theorem not_isThresholdSignedGraph_of_not_isDilworth2Graph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : ¬ G.IsDilworth2Graph) : ¬ G.IsThresholdSignedGraph :=
  mt IsThresholdSignedGraph.isDilworth2Graph hG

/-- Concrete obstruction witness: the 3-octahedron graph `octahedralGraph 3` is neither a
threshold signed graph nor a Dilworth-$2$ graph. -/
theorem not_isThresholdSignedGraph_and_not_isDilworth2Graph_octahedralGraph_three :
    ¬ (octahedralGraph 3).IsThresholdSignedGraph ∧ ¬ (octahedralGraph 3).IsDilworth2Graph :=
  ⟨not_isThresholdSignedGraph_octahedralGraph_three, not_isDilworth2Graph_octahedralGraph_three⟩

end BaseAndWitnesses

/-! ### 2. Benzaken–Hammer–de Werra Theorem and Characterization -/

section BenzakenDeWerra

/-- **Benzaken–Hammer–de Werra Theorem (1985)**:
Every finite simple graph with Dilworth number at most two admits a bounded-weight threshold
signed representation (`|a v| < min S T`).

Citation: C. Benzaken, P. L. Hammer, and D. de Werra, "Threshold characterization of graphs
with Dilworth number two", *Journal of Graph Theory* **9** (1985), no. 2, 245–267, Theorem 1. -/
theorem IsDilworth2Graph.isThresholdSignedGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsDilworth2Graph) : G.IsThresholdSignedGraph := by
  rcases isEmpty_cycleGraph_four_or_twoK2Graph_of_isDilworth2Graph hG with hc4 | h2k2
  · obtain ⟨L₁, L₂, p, hL₁, hL₂, hp₁, hp₂, hno⟩ :=
      exists_two_vicinalChains_no_crossingQuad_of_c4Free hG hc4
    obtain ⟨y, hSame, hCross⟩ :=
      exists_strict_bipartite_weights_of_no_crossingQuad hL₁ hL₂ hp₁ hp₂
        (fun h ↦ hno (hasCrossingNonEdgeQuad_iff.mpr h))
    exact isThresholdSignedGraph_of_strict_bipartite_weights p y 0 1 hSame hCross
  · have hc4' : IsEmpty (cycleGraph 4 ↪g Gᶜ) :=
      isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mp h2k2
    have hG' : Gᶜ.IsDilworth2Graph := isDilworth2Graph_compl_iff.mpr hG
    obtain ⟨L₁, L₂, p, hL₁, hL₂, hp₁, hp₂, hno⟩ :=
      exists_two_vicinalChains_no_crossingQuad_of_c4Free hG' hc4'
    obtain ⟨y, hSame, hCross⟩ :=
      exists_strict_bipartite_weights_of_no_crossingQuad hL₁ hL₂ hp₁ hp₂
        (fun h ↦ hno (hasCrossingNonEdgeQuad_iff.mpr h))
    exact isThresholdSignedGraph_compl_of_strict_bipartite_weights p y 0 1 hSame hCross

/-- **Characterization of Threshold Signed Graphs (Benzaken–Hammer–de Werra 1985)**:
A finite simple graph is threshold signed if and only if it is a Dilworth-2 graph. -/
theorem isThresholdSignedGraph_iff_isDilworth2Graph {V : Type*} [Finite V]
    {G : SimpleGraph V} : G.IsThresholdSignedGraph ↔ G.IsDilworth2Graph :=
  ⟨IsThresholdSignedGraph.isDilworth2Graph, IsDilworth2Graph.isThresholdSignedGraph⟩

end BenzakenDeWerra

end PaperLib.SimpleGraph
