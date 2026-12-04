module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Probability.UniformOn

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Probability.UniformSampling

/-!
# 1-Out-Directed Choices, Source Leaves, Tree Fibers, and Kostochka's Bound

Given a simple graph `G : SimpleGraph V`, a *1-out-directed choice*
(`PaperLib.SimpleGraph.OneOutChoice`) selects for every vertex `v : V` an outgoing neighbor
`D.outNeighbor v : G.neighborSet v`. Under standard Lean axioms, this module develops the
combinatorics and finite uniform probability theory of `OneOutChoice G`:

1. **1-out-directed choices and product structure (`PaperLib.SimpleGraph.OneOutChoice`,
   `PaperLib.SimpleGraph.oneOutChoiceEquivPi`)**: the extensional structure `OneOutChoice G`, its
   target map `PaperLib.SimpleGraph.OneOutChoice.target`, equivalence with the dependent product
   `∀ v : V, G.neighborSet v`, discrete measurable and finiteness instances, exact cardinality
   formulas `∏ v : V, (G.neighborSet v).ncard` (without `[DecidableRel G.Adj]` or
   `[DecidableEq V]`), and nonemptiness on nontrivial connected graphs
   (`PaperLib.SimpleGraph.Connected.nonempty_oneOutChoice`).
2. **Underlying digraph and simple graph (`PaperLib.SimpleGraph.OneOutChoice.toDigraph`,
   `PaperLib.SimpleGraph.OneOutChoice.toSimpleGraph`)**: the loopless functional digraph
   `u ↦ D.target u` and its symmetric loopless underlying subgraph `D.toSimpleGraph ≤ G`.
3. **Zero-indegree source leaves and oscillation
   (`PaperLib.SimpleGraph.OneOutChoice.inDegZeroSet`)**: vertices outside the image of `D.target`
   have neighbor set `{D.target v}` (hence degree `1`) in `D.toSimpleGraph`, and modifying
   `D.target` at a single vertex changes `D.inDegZeroSet.ncard` by at most `1`
   (`PaperLib.SimpleGraph.OneOutChoice.abs_ncard_inDegZeroSet_sub_le_one`).
4. **Exact `(n - 1)`-to-1 tree fiber bijection, Kostochka's upper bound, and uniform conditioning
   (`PaperLib.SimpleGraph.OneOutChoice.fiberEquivEdgeSet`,
   `PaperLib.SimpleGraph.OneOutChoice.isTreeSet`)**: for every spanning tree `T : G.SpanningTree`
   on a finite vertex type `V`, the fiber
   `{D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph}` is in canonical bijection with
   `T.toSimpleGraph.edgeSet` (associating to each unordered edge `e` of `T` the unique 1-out choice
   that bidirects `e` and orients every other edge of `T` toward `e`). Summing over spanning trees
   gives `Nat.card (OneOutChoice.isTreeSet G) = Nat.card G.SpanningTree * (Fintype.card V - 1)`,
   Kostochka's upper bound `Nat.card G.SpanningTree ≤ (∏ v, d(v)) / (|V| - 1)` for `2 ≤ |V|`,
   product-measure and tree-conditioning identities for `ProbabilityTheory.uniformOn`, and concrete
   benchmark counts (`8` choices, `6` tree-inducing choices, `3` spanning trees) on `K₃`.

### Boundary regimes
On vertex types of cardinality at most `1`, `D.target_ne` forces `OneOutChoice G` and
`OneOutChoice.isTreeSet G` to be empty on singleton types (while on an empty vertex type
`OneOutChoice G` is a singleton and `G.SpanningTree` is empty); conditioning identities on
`OneOutChoice.isTreeSet G` therefore assume `2 ≤ Fintype.card V` (and `G.Connected` where strict
positivity of the tree-event probability is required).

## Main declarations

- `PaperLib.SimpleGraph.OneOutChoice`, `PaperLib.SimpleGraph.OneOutChoice.target`,
  `PaperLib.SimpleGraph.OneOutChoice.ext_target`, `PaperLib.SimpleGraph.oneOutChoiceEquivPi`,
  `PaperLib.SimpleGraph.natCard_oneOutChoice`, `PaperLib.SimpleGraph.fintypeCard_oneOutChoice`,
  `PaperLib.SimpleGraph.Connected.nonempty_oneOutChoice`
- `PaperLib.SimpleGraph.OneOutChoice.toDigraph`,
  `PaperLib.SimpleGraph.OneOutChoice.isLoopless_toDigraph`,
  `PaperLib.SimpleGraph.OneOutChoice.toSimpleGraph`,
  `PaperLib.SimpleGraph.OneOutChoice.toSimpleGraph_le`,
  `PaperLib.SimpleGraph.OneOutChoice.toSimpleGraphInclusive_toDigraph`
- `PaperLib.SimpleGraph.OneOutChoice.inDegZeroSet`,
  `PaperLib.SimpleGraph.OneOutChoice.neighborSet_toSimpleGraph_of_mem_inDegZeroSet`,
  `PaperLib.SimpleGraph.OneOutChoice.ncard_neighborSet_toSimpleGraph_of_mem_inDegZeroSet`,
  `PaperLib.SimpleGraph.OneOutChoice.abs_ncard_inDegZeroSet_sub_le_one`
- `PaperLib.SimpleGraph.OneOutChoice.fiberEquivEdgeSet`,
  `PaperLib.SimpleGraph.OneOutChoice.natCard_toSimpleGraph_eq_spanningTree`,
  `PaperLib.SimpleGraph.OneOutChoice.isTreeSet`,
  `PaperLib.SimpleGraph.OneOutChoice.toSpanningTreeOfMem`,
  `PaperLib.SimpleGraph.OneOutChoice.isTreeSetEquivSigma`,
  `PaperLib.SimpleGraph.OneOutChoice.natCard_isTreeSet`,
  `PaperLib.SimpleGraph.natCard_spanningTree_mul_pred_le_prod`,
  `PaperLib.SimpleGraph.natCard_spanningTree_le_prod_div_pred`
- `PaperLib.SimpleGraph.OneOutChoice.map_pi_uniformOn_eq`,
  `PaperLib.SimpleGraph.OneOutChoice.uniformOn_univ_isTreeSet`,
  `PaperLib.SimpleGraph.OneOutChoice.uniformOn_univ_isTreeSet_toReal`,
  `PaperLib.SimpleGraph.OneOutChoice.uniformOn_spanningTree_eq_cond_isTreeSet`,
  `PaperLib.SimpleGraph.OneOutChoice.uniformOn_spanningTree_le_div`,
  `PaperLib.SimpleGraph.OneOutChoice.uniformOn_spanningTree_le_div_toReal`
- `PaperLib.SimpleGraph.natCard_oneOutChoice_top_fin_three`,
  `PaperLib.SimpleGraph.natCard_isTreeSet_top_fin_three`,
  `PaperLib.SimpleGraph.natCard_spanningTree_top_fin_three`

## References

- B. Bollobás, *Modern Graph Theory*, Springer, 1998, `doi:10.1007/978-1-4612-0619-4`.
- P. Dankelmann and R. C. Entringer, "Average distance, minimum degree, and spanning trees,"
  *Journal of Graph Theory*, Wiley, 2000,
  `doi:10.1002/(sici)1097-0118(200001)33:1<1::aid-jgt1>3.0.co;2-l`.
- R. Diestel, *Graph Theory*, Springer, 2025, `doi:10.1007/978-3-662-70107-2`.
- J. R. Griggs and M. Wu, "Spanning trees in graphs of minimum degree 4 or 5,"
  *Discrete Mathematics*, Elsevier, 1992, `doi:10.1016/0012-365x(92)90331-9`.
- A. V. Kostochka, "The number of spanning trees in graphs with a given degree sequence,"
  *Random Structures and Algorithms*, Wiley, 1995, `doi:10.1002/rsa.3240060214`.
-/

public section

open scoped BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1-Out-Directed Choices and Product Structure -/

section OneOutChoice
variable {V : Type*}

/-- A *1-out-directed choice* in a simple graph `G`: an assignment to each vertex `v : V` of a
chosen neighbor `outNeighbor v : G.neighborSet v`. -/
@[ext]
structure OneOutChoice (G : SimpleGraph V) where
  /-- The chosen outgoing neighbor of each vertex `v` in `G`. -/
  outNeighbor : ∀ v : V, G.neighborSet v

namespace OneOutChoice
variable {G : SimpleGraph V}

/-- The chosen outgoing target vertex `D.target v : V` of `v` under `D : OneOutChoice G`. -/
def target (D : OneOutChoice G) (v : V) : V := (D.outNeighbor v).1

/-- Definitional expansion of `PaperLib.SimpleGraph.OneOutChoice.target`. -/
theorem target_def (D : OneOutChoice G) (v : V) : D.target v = (D.outNeighbor v).1 := by rfl

/-- Every vertex is adjacent in `G` to its chosen target `D.target v`. -/
@[simp, grind .]
theorem adj_target (D : OneOutChoice G) (v : V) : G.Adj v (D.target v) := (D.outNeighbor v).2

/-- The chosen target `D.target v` belongs to `G.neighborSet v`. -/
theorem target_mem_neighborSet (D : OneOutChoice G) (v : V) :
    D.target v ∈ G.neighborSet v := (D.outNeighbor v).2

/-- No vertex can choose itself as its outgoing target in a loopless simple graph `G`. -/
@[simp, grind .]
theorem target_ne (D : OneOutChoice G) (v : V) : D.target v ≠ v := (D.adj_target v).ne'

/-- Two 1-out-directed choices coincide if and only if they have the same target at every
vertex. -/
theorem ext_target {D₁ D₂ : OneOutChoice G} (h : ∀ v, D₁.target v = D₂.target v) : D₁ = D₂ := by
  ext v; exact h v

end OneOutChoice

/-- Canonical equivalence between `OneOutChoice G` and the dependent product
`∀ v : V, G.neighborSet v`. -/
def oneOutChoiceEquivPi (G : SimpleGraph V) : OneOutChoice G ≃ ∀ v : V, G.neighborSet v where
  toFun D := D.outNeighbor
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem oneOutChoiceEquivPi_apply (G : SimpleGraph V) (D : OneOutChoice G) :
    oneOutChoiceEquivPi G D = D.outNeighbor := by rfl

@[simp, grind =]
theorem oneOutChoiceEquivPi_symm_apply (G : SimpleGraph V) (f : ∀ v : V, G.neighborSet v) :
    (oneOutChoiceEquivPi G).symm f = ⟨f⟩ := by rfl

/-- Discrete measurable space (`⊤`) on `OneOutChoice G`. -/
instance instMeasurableSpaceOneOutChoice (G : SimpleGraph V) :
    MeasurableSpace (OneOutChoice G) := ⊤

/-- Every subset of `OneOutChoice G` is measurable under the discrete sigma-algebra `⊤`. -/
instance instDiscreteMeasurableSpaceOneOutChoice (G : SimpleGraph V) :
    DiscreteMeasurableSpace (OneOutChoice G) := ⟨fun _ ↦ trivial⟩

/-- On a finite vertex type `V`, the type `OneOutChoice G` is finite. -/
instance instFiniteOneOutChoice [Finite V] (G : SimpleGraph V) : Finite (OneOutChoice G) :=
  Finite.of_equiv (∀ v : V, G.neighborSet v) (oneOutChoiceEquivPi G).symm

/-- Noncomputable `Fintype` instance on `OneOutChoice G` for finite `V`, avoiding any
`[DecidableRel G.Adj]` or `[DecidableEq V]` assumptions. -/
noncomputable instance instFintypeOneOutChoice [Fintype V] (G : SimpleGraph V) :
    Fintype (OneOutChoice G) :=
  Fintype.ofFinite (OneOutChoice G)

/-- On a finite vertex type `V`, `Fintype.card (OneOutChoice G)` equals the product of vertex
degrees `∏ v : V, (G.neighborSet v).ncard`. -/
theorem fintypeCard_oneOutChoice [Fintype V] (G : SimpleGraph V) :
    Fintype.card (OneOutChoice G) = ∏ v : V, (G.neighborSet v).ncard := by
  classical
  rw [Fintype.card_congr (oneOutChoiceEquivPi G), Fintype.card_pi]
  exact Finset.prod_congr rfl fun v _ ↦ Set.fintypeCard_eq_ncard (G.neighborSet v)

/-- On a finite vertex type `V`, `Nat.card (OneOutChoice G)` equals the product of vertex degrees
`∏ v : V, (G.neighborSet v).ncard`. -/
theorem natCard_oneOutChoice [Fintype V] (G : SimpleGraph V) :
    Nat.card (OneOutChoice G) = ∏ v : V, (G.neighborSet v).ncard := by
  rw [Nat.card_eq_fintype_card, fintypeCard_oneOutChoice]

/-- Every connected simple graph on a vertex type with at least two vertices admits a
1-out-directed choice. -/
theorem Connected.nonempty_oneOutChoice {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V] :
    Nonempty (OneOutChoice G) := by
  have hne : ∀ v : V, Nonempty (G.neighborSet v) := fun v ↦ by
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hG v w
    exact ⟨⟨p.snd, p.adj_snd (Walk.not_nil_of_ne hw.symm)⟩⟩
  exact ⟨⟨fun v ↦ Classical.choice (hne v)⟩⟩

end OneOutChoice

/-! ### Underlying Digraph and Simple Graph -/

section UnderlyingGraphs
variable {V : Type*} {G : SimpleGraph V}

namespace OneOutChoice

/-- The functional digraph on `V` associated to `D : OneOutChoice G`, with a single outgoing arc
from each vertex `u` to `D.target u`. -/
def toDigraph (D : OneOutChoice G) : Digraph V where
  Adj u v := D.target u = v

/-- Definitional expansion of `PaperLib.SimpleGraph.OneOutChoice.toDigraph`. -/
theorem toDigraph_def (D : OneOutChoice G) : D.toDigraph = ⟨fun u v ↦ D.target u = v⟩ := by rfl

@[simp, grind =]
theorem toDigraph_adj (D : OneOutChoice G) (u v : V) :
    D.toDigraph.Adj u v ↔ D.target u = v := Iff.rfl

/-- The functional digraph `D.toDigraph` of any 1-out-directed choice is loopless. -/
theorem isLoopless_toDigraph (D : OneOutChoice G) : D.toDigraph.IsLoopless :=
  fun v hv ↦ D.target_ne v hv

/-- The underlying undirected simple graph of `D : OneOutChoice G`, joining `u` and `v` whenever
`D.target u = v` or `D.target v = u`. -/
def toSimpleGraph (D : OneOutChoice G) : SimpleGraph V where
  Adj u v := D.target u = v ∨ D.target v = u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ h.elim (D.target_ne v) (D.target_ne v)⟩

/-- Definitional expansion of adjacency in `PaperLib.SimpleGraph.OneOutChoice.toSimpleGraph`. -/
theorem toSimpleGraph_def (D : OneOutChoice G) (u v : V) :
    D.toSimpleGraph.Adj u v = (D.target u = v ∨ D.target v = u) := by rfl

@[simp, grind =]
theorem toSimpleGraph_adj (D : OneOutChoice G) (u v : V) :
    D.toSimpleGraph.Adj u v ↔ D.target u = v ∨ D.target v = u := Iff.rfl

/-- The underlying simple graph `D.toSimpleGraph` is a spanning subgraph of `G`. -/
theorem toSimpleGraph_le (D : OneOutChoice G) : D.toSimpleGraph ≤ G := by
  intro u v h
  rcases h with rfl | rfl
  · exact D.adj_target u
  · exact (D.adj_target v).symm

/-- `D.toSimpleGraph` agrees with the inclusive underlying simple graph of `D.toDigraph`. -/
@[simp]
theorem toSimpleGraphInclusive_toDigraph (D : OneOutChoice G) :
    D.toDigraph.toSimpleGraphInclusive = D.toSimpleGraph := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, toDigraph_adj, toSimpleGraph_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with rfl | rfl
  · exact (D.target_ne u).symm
  · exact D.target_ne v

end OneOutChoice
end UnderlyingGraphs

/-! ### Zero-Indegree Source Leaves and Bounded-Difference Oscillation -/

section InDegZero
variable {V : Type*} {G : SimpleGraph V}

namespace OneOutChoice

/-- The set of vertices of indegree `0` in `D` (vertices chosen as `D.target u` by no `u : V`). -/
def inDegZeroSet (D : OneOutChoice G) : Set V := {v : V | ∀ u : V, D.target u ≠ v}

/-- Definitional expansion of `PaperLib.SimpleGraph.OneOutChoice.inDegZeroSet`. -/
theorem inDegZeroSet_def (D : OneOutChoice G) :
    D.inDegZeroSet = {v : V | ∀ u : V, D.target u ≠ v} := by rfl

@[grind =]
theorem mem_inDegZeroSet (D : OneOutChoice G) (v : V) :
    v ∈ D.inDegZeroSet ↔ ∀ u : V, D.target u ≠ v := Iff.rfl

/-- `D.inDegZeroSet` is the complement of `Set.range D.target`. -/
theorem inDegZeroSet_eq_compl_range_target (D : OneOutChoice G) :
    D.inDegZeroSet = (Set.range D.target)ᶜ := by
  ext v; simp [inDegZeroSet_def]

/-- Every vertex `v ∈ D.inDegZeroSet` has `D.target v` as its unique neighbor in
`D.toSimpleGraph`. -/
theorem neighborSet_toSimpleGraph_of_mem_inDegZeroSet {D : OneOutChoice G} {v : V}
    (hv : v ∈ D.inDegZeroSet) : D.toSimpleGraph.neighborSet v = {D.target v} := by
  ext w
  simp only [mem_neighborSet, toSimpleGraph_adj, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ Or.inl h.symm⟩
  rintro (rfl | rfl)
  · rfl
  · exact absurd rfl (hv w)

/-- Every zero-indegree vertex of `D` has degree `1` in `D.toSimpleGraph`. -/
theorem ncard_neighborSet_toSimpleGraph_of_mem_inDegZeroSet {D : OneOutChoice G} {v : V}
    (hv : v ∈ D.inDegZeroSet) : (D.toSimpleGraph.neighborSet v).ncard = 1 := by
  rw [D.neighborSet_toSimpleGraph_of_mem_inDegZeroSet hv, Set.ncard_singleton]

private theorem ncard_sdiff_singleton_bounds [Finite V] (S : Set V) (a : V) :
    (S \ {a}).ncard ≤ S.ncard ∧ S.ncard ≤ (S \ {a}).ncard + 1 := by
  refine ⟨Set.ncard_le_ncard Set.sdiff_subset S.toFinite, ?_⟩
  by_cases ha : a ∈ S
  · rw [Set.ncard_sdiff_singleton_add_one ha S.toFinite]
  · rw [Set.sdiff_singleton_eq_self ha]
    exact Nat.le_succ _

/-- **Bounded-difference oscillation**: changing the outgoing choice at a single vertex `u`
changes the number of zero-indegree vertices `D.inDegZeroSet.ncard` by at most `1`. -/
theorem abs_ncard_inDegZeroSet_sub_le_one [Finite V] {D₁ D₂ : OneOutChoice G} (u : V)
    (h : ∀ w, w ≠ u → D₁.target w = D₂.target w) :
    |(D₁.inDegZeroSet.ncard : ℝ) - (D₂.inDegZeroSet.ncard : ℝ)| ≤ 1 := by
  let S : Set V := {v : V | ∀ w, w ≠ u → D₁.target w ≠ v}
  have hS₁ : D₁.inDegZeroSet = S \ {D₁.target u} := by
    ext v
    rw [mem_inDegZeroSet, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ⟨fun w _ ↦ hv w, (hv u).symm⟩, fun ⟨hS, hne⟩ w ↦ ?_⟩
    by_cases hwu : w = u
    · exact hwu ▸ Ne.symm hne
    · exact hS w hwu
  have hS₂ : D₂.inDegZeroSet = S \ {D₂.target u} := by
    ext v
    rw [mem_inDegZeroSet, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ⟨fun w hwu ↦ h w hwu ▸ hv w, (hv u).symm⟩, fun ⟨hS, hne⟩ w ↦ ?_⟩
    by_cases hwu : w = u
    · exact hwu ▸ Ne.symm hne
    · rw [← h w hwu]; exact hS w hwu
  have hb₁ := ncard_sdiff_singleton_bounds S (D₁.target u)
  have hb₂ := ncard_sdiff_singleton_bounds S (D₂.target u)
  rw [← hS₁] at hb₁
  rw [← hS₂] at hb₂
  have hle₁ : D₁.inDegZeroSet.ncard ≤ D₂.inDegZeroSet.ncard + 1 := hb₁.1.trans hb₂.2
  have hle₂ : D₂.inDegZeroSet.ncard ≤ D₁.inDegZeroSet.ncard + 1 := hb₂.1.trans hb₁.2
  have hreal₁ : (D₁.inDegZeroSet.ncard : ℝ) ≤ (D₂.inDegZeroSet.ncard : ℝ) + 1 := by
    exact_mod_cast hle₁
  have hreal₂ : (D₂.inDegZeroSet.ncard : ℝ) ≤ (D₁.inDegZeroSet.ncard : ℝ) + 1 := by
    exact_mod_cast hle₂
  rw [abs_le]
  constructor <;> linarith

/-- The event of 1-out-directed choices in `G` whose underlying simple graph is a tree. -/
@[expose]
def isTreeSet (G : SimpleGraph V) : Set (OneOutChoice G) := {D | D.toSimpleGraph.IsTree}

/-- Definitional expansion of `PaperLib.SimpleGraph.OneOutChoice.isTreeSet`. -/
theorem isTreeSet_def (G : SimpleGraph V) :
    isTreeSet G = {D : OneOutChoice G | D.toSimpleGraph.IsTree} := by rfl

@[simp, grind =]
theorem mem_isTreeSet {G : SimpleGraph V} {D : OneOutChoice G} :
    D ∈ isTreeSet G ↔ D.toSimpleGraph.IsTree := Iff.rfl

/-- Bundle a 1-out-directed choice `D ∈ isTreeSet G` as a spanning tree `G.SpanningTree`. -/
@[expose]
def toSpanningTreeOfMem {G : SimpleGraph V} {D : OneOutChoice G} (hD : D ∈ isTreeSet G) :
    G.SpanningTree :=
  ⟨D.toSimpleGraph, D.toSimpleGraph_le, hD⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.OneOutChoice.toSpanningTreeOfMem`. -/
theorem toSpanningTreeOfMem_def {G : SimpleGraph V} {D : OneOutChoice G}
    (hD : D ∈ isTreeSet G) :
    toSpanningTreeOfMem hD = ⟨D.toSimpleGraph, D.toSimpleGraph_le, hD⟩ := by rfl

@[simp, grind =]
theorem toSimpleGraph_toSpanningTreeOfMem {G : SimpleGraph V} {D : OneOutChoice G}
    (hD : D ∈ isTreeSet G) :
    (toSpanningTreeOfMem hD).toSimpleGraph = D.toSimpleGraph := by rfl

/-- Partition equivalence decomposing `PaperLib.SimpleGraph.OneOutChoice.isTreeSet G` into
fibers over `T : G.SpanningTree`. -/
def isTreeSetEquivSigma (G : SimpleGraph V) :
    isTreeSet G ≃
      Σ T : G.SpanningTree, {D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph} where
  toFun D := ⟨toSpanningTreeOfMem D.2, ⟨D.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [mem_isTreeSet, p.2.2]; exact p.1.isTree⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨H, _, _⟩, ⟨_, hDT⟩⟩
    change _ = H at hDT
    subst hDT
    rfl

@[simp]
theorem isTreeSetEquivSigma_apply (G : SimpleGraph V) (D : isTreeSet G) :
    isTreeSetEquivSigma G D = ⟨toSpanningTreeOfMem D.2, ⟨D.1, rfl⟩⟩ := by rfl

@[simp]
theorem isTreeSetEquivSigma_symm_apply_coe (G : SimpleGraph V)
    (p : Σ T : G.SpanningTree, {D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph}) :
    ((isTreeSetEquivSigma G).symm p).1 = p.2.1 := by rfl

end OneOutChoice
end InDegZero

/-! ### Exact `(n - 1)`-to-1 Tree Fiber Bijection and Kostochka's Bound -/

section TreeFiber
variable {V : Type*}

namespace OneOutChoice

/-- Given a spanning tree `T : G.SpanningTree` and an ordered adjacent pair `a, b` in `T`,
construct the 1-out choice sending `a ↦ b` and sending every `v ≠ a` to its parent in `(T, a)`. -/
private noncomputable def ofOrderedTreeEdge {G : SimpleGraph V} (T : G.SpanningTree) {a b : V}
    (hab : T.toSimpleGraph.Adj a b) : OneOutChoice G where
  outNeighbor v := by
    classical
    exact if hv : v = a then ⟨b, T.le (hv ▸ hab)⟩
      else ⟨T.isTree.treeParent a v, T.le (T.isTree.adj_treeParent hv).symm⟩

private theorem target_ofOrderedTreeEdge_self {G : SimpleGraph V} (T : G.SpanningTree) {a b : V}
    (hab : T.toSimpleGraph.Adj a b) : (ofOrderedTreeEdge T hab).target a = b := by
  classical simp [target, ofOrderedTreeEdge]

private theorem target_ofOrderedTreeEdge_of_ne {G : SimpleGraph V} (T : G.SpanningTree) {a b v : V}
    (hab : T.toSimpleGraph.Adj a b) (hv : v ≠ a) :
    (ofOrderedTreeEdge T hab).target v = T.isTree.treeParent a v := by
  classical simp [target, ofOrderedTreeEdge, hv]

private theorem target_ofOrderedTreeEdge_snd {G : SimpleGraph V} (T : G.SpanningTree) {a b : V}
    (hab : T.toSimpleGraph.Adj a b) : (ofOrderedTreeEdge T hab).target b = a := by
  rw [target_ofOrderedTreeEdge_of_ne T hab hab.ne.symm]
  exact T.isTree.isAncestor_treeParent_of_isChild ⟨hab, T.isTree.isAncestor_root a b⟩

private theorem toSimpleGraph_ofOrderedTreeEdge {G : SimpleGraph V} (T : G.SpanningTree) {a b : V}
    (hab : T.toSimpleGraph.Adj a b) :
    (ofOrderedTreeEdge T hab).toSimpleGraph = T.toSimpleGraph := by
  ext u w
  rw [toSimpleGraph_adj]
  constructor
  · rintro (rfl | rfl)
    · by_cases hu : u = a
      · subst hu; rw [target_ofOrderedTreeEdge_self]; exact hab
      · rw [target_ofOrderedTreeEdge_of_ne T hab hu]; exact (T.isTree.adj_treeParent hu).symm
    · by_cases hw : w = a
      · subst hw; rw [target_ofOrderedTreeEdge_self]; exact hab.symm
      · rw [target_ofOrderedTreeEdge_of_ne T hab hw]; exact T.isTree.adj_treeParent hw
  · intro huw
    rcases (T.isTree.adj_iff_isChild_or_isChild (o := a)).mp huw with h | h
    · right
      rw [target_ofOrderedTreeEdge_of_ne T hab h.ne_root]
      exact T.isTree.isAncestor_treeParent_of_isChild h
    · left
      rw [target_ofOrderedTreeEdge_of_ne T hab h.ne_root]
      exact T.isTree.isAncestor_treeParent_of_isChild h

/-- Uniqueness of a 1-out choice realizing a tree `T` with a given bidirected pair `(a, b)`: every
vertex `v ≠ a` must point to its parent `T.isTree.treeParent a v`. -/
private theorem target_eq_treeParent_of_bidirected {G : SimpleGraph V} (T : G.SpanningTree)
    {D : OneOutChoice G} (hD : D.toSimpleGraph = T.toSimpleGraph) {a b : V}
    (hab : D.target a = b) (hba : D.target b = a) :
    ∀ {v : V}, v ≠ a → D.target v = T.isTree.treeParent a v := by
  suffices ∀ n (v : V), T.toSimpleGraph.dist a v = n → v ≠ a →
      D.target v = T.isTree.treeParent a v from fun {v} hv ↦ this _ v rfl hv
  intro n
  induction n with
  | zero =>
    intro v hdist hva
    exact absurd (T.isTree.connected.dist_eq_zero_iff.mp hdist).symm hva
  | succ k ih =>
    intro v hdist hva
    set p := T.isTree.treeParent a v
    have hp_adj : T.toSimpleGraph.Adj p v := T.isTree.adj_treeParent hva
    have hp_dist : T.toSimpleGraph.dist a p = k := by
      have hlen := T.isTree.vertexLength_treeParent_add_one hva
      change T.toSimpleGraph.dist a p + 1 = T.toSimpleGraph.dist a v at hlen
      omega
    have hor : D.target p = v ∨ D.target v = p := by
      rw [← D.toSimpleGraph_adj, hD]; exact hp_adj
    rcases hor with hpv | hvp
    · by_cases hpa : p = a
      · have hvb : v = b := by rw [← hpv, hpa, hab]
        rw [hvb, hba, hpa]
      · have htp : D.target p = T.isTree.treeParent a p := ih p hp_dist hpa
        have hlen := T.isTree.vertexLength_treeParent_add_one hpa
        change T.toSimpleGraph.dist a (T.isTree.treeParent a p) + 1 =
          T.toSimpleGraph.dist a p at hlen
        rw [← htp, hpv, hdist] at hlen
        omega
    · exact hvp

private theorem adj_out_of_mem_edgeSet {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj e.1.out.1 e.1.out.2 := by
  have hout : s(e.1.out.1, e.1.out.2) = e.1 := Sym2.mk_fst_out_snd_out e.1
  exact G.mem_edgeSet.mp (by rw [hout]; exact e.2)

private noncomputable def ofTreeEdge {G : SimpleGraph V} (T : G.SpanningTree)
    (e : T.toSimpleGraph.edgeSet) :
    {D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph} :=
  ⟨ofOrderedTreeEdge T (adj_out_of_mem_edgeSet e),
    toSimpleGraph_ofOrderedTreeEdge T (adj_out_of_mem_edgeSet e)⟩

private theorem ofTreeEdge_bidirected {G : SimpleGraph V} (T : G.SpanningTree)
    (e : T.toSimpleGraph.edgeSet) {a b : V} (he : e.1 = s(a, b)) :
    (ofTreeEdge T e).1.target a = b ∧ (ofTreeEdge T e).1.target b = a := by
  have hab := adj_out_of_mem_edgeSet e
  have hout : s(e.1.out.1, e.1.out.2) = s(a, b) := (Sym2.mk_fst_out_snd_out e.1).trans he
  rcases Sym2.eq_iff.mp hout with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨target_ofOrderedTreeEdge_self T hab, target_ofOrderedTreeEdge_snd T hab⟩
  · exact ⟨target_ofOrderedTreeEdge_snd T hab, target_ofOrderedTreeEdge_self T hab⟩

private theorem eq_ofTreeEdge_of_bidirected {G : SimpleGraph V} (T : G.SpanningTree)
    (D : {D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph})
    (e : T.toSimpleGraph.edgeSet) {a b : V} (he : e.1 = s(a, b))
    (hab : D.1.target a = b) (hba : D.1.target b = a) :
    D = ofTreeEdge T e := by
  obtain ⟨hab', hba'⟩ := ofTreeEdge_bidirected T e he
  apply Subtype.ext; apply ext_target; intro v
  by_cases hva : v = a
  · rw [hva, hab, hab']
  · rw [target_eq_treeParent_of_bidirected T D.2 hab hba hva,
      target_eq_treeParent_of_bidirected T (ofTreeEdge T e).2 hab' hba' hva]

private theorem ofTreeEdge_bijective [Finite V] {G : SimpleGraph V} (T : G.SpanningTree) :
    Function.Bijective (ofTreeEdge T) := by
  constructor
  · intro e₁ e₂ h
    induction h₁ : e₁.1 using Sym2.ind with
    | _ a b =>
      induction h₂ : e₂.1 using Sym2.ind with
      | _ x y =>
        obtain ⟨hab, hba⟩ := ofTreeEdge_bidirected T e₁ h₁
        obtain ⟨hxy, hyx⟩ := ofTreeEdge_bidirected T e₂ h₂
        rw [← h] at hxy hyx
        apply Subtype.ext
        rw [h₁, h₂]
        by_cases hxa : x = a
        · subst hxa; rw [← hab, hxy]
        · by_cases hya : y = a
          · subst hya; rw [← hab, hyx, Sym2.eq_swap]
          · have hx_par := target_eq_treeParent_of_bidirected T (ofTreeEdge T e₁).2 hab hba hxa
            have hy_par := target_eq_treeParent_of_bidirected T (ofTreeEdge T e₁).2 hab hba hya
            have hdx := T.isTree.vertexLength_treeParent_add_one hxa
            have hdy := T.isTree.vertexLength_treeParent_add_one hya
            rw [← hx_par, hxy] at hdx
            rw [← hy_par, hyx] at hdy
            omega
  · rintro ⟨D, hD⟩
    classical
    cases nonempty_fintype V
    have hmem : ∀ u : V, s(u, D.target u) ∈ T.toSimpleGraph.edgeSet := fun u ↦ by
      rw [mem_edgeSet, ← hD, toSimpleGraph_adj]; exact .inl rfl
    let φ : V → T.toSimpleGraph.edgeSet := fun u ↦ ⟨s(u, D.target u), hmem u⟩
    have hnot_inj : ¬ Function.Injective φ := by
      intro hinj
      have hle : Fintype.card V ≤ Fintype.card T.toSimpleGraph.edgeSet :=
        Fintype.card_le_of_injective φ hinj
      have htree := T.isTree.card_edgeFinset
      rw [edgeFinset, Set.toFinset_card] at htree
      omega
    obtain ⟨a, b, hφ, hne⟩ := Function.not_injective_iff.mp hnot_inj
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hφ) with ⟨hab_eq, _⟩ | ⟨hba, hab⟩
    · exact absurd hab_eq hne
    · have he_mem : s(a, b) ∈ T.toSimpleGraph.edgeSet := by
        rw [mem_edgeSet, ← hD, toSimpleGraph_adj]; exact .inl hab
      let e : T.toSimpleGraph.edgeSet := ⟨s(a, b), he_mem⟩
      exact ⟨e, (eq_ofTreeEdge_of_bidirected T ⟨D, hD⟩ e rfl hab hba.symm).symm⟩

/-- **Exact `(n - 1)`-to-1 tree fiber bijection**: for any spanning tree `T : G.SpanningTree` on a
finite vertex type `V`, 1-out-directed choices `D` whose underlying simple graph equals `T` are in
bijection with the edges of `T`, sending `D` to its unique bidirected edge. -/
noncomputable def fiberEquivEdgeSet [Fintype V] {G : SimpleGraph V} (T : G.SpanningTree) :
    {D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph} ≃ T.toSimpleGraph.edgeSet :=
  (Equiv.ofBijective (ofTreeEdge T) (ofTreeEdge_bijective T)).symm

/-- `fiberEquivEdgeSet T D = e` holds if and only if `e` is bidirected in `D`. -/
theorem fiberEquivEdgeSet_eq_iff [Fintype V] {G : SimpleGraph V} (T : G.SpanningTree)
    (D : {D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph})
    (e : T.toSimpleGraph.edgeSet) {a b : V} (he : e.1 = s(a, b)) :
    fiberEquivEdgeSet T D = e ↔ D.1.target a = b ∧ D.1.target b = a := by
  rw [← (fiberEquivEdgeSet T).eq_symm_apply]
  change D = ofTreeEdge T e ↔ D.1.target a = b ∧ D.1.target b = a
  exact ⟨fun h ↦ h ▸ ofTreeEdge_bidirected T e he,
    fun ⟨hab, hba⟩ ↦ eq_ofTreeEdge_of_bidirected T D e he hab hba⟩

/-- For `e = s(a, b)` in `T.toSimpleGraph.edgeSet`, `(fiberEquivEdgeSet T).symm e` bidirects `a`
and `b`. -/
theorem fiberEquivEdgeSet_symm_bidirected [Fintype V] {G : SimpleGraph V} (T : G.SpanningTree)
    (e : T.toSimpleGraph.edgeSet) {a b : V} (he : e.1 = s(a, b)) :
    ((fiberEquivEdgeSet T).symm e).1.target a = b ∧
      ((fiberEquivEdgeSet T).symm e).1.target b = a :=
  ofTreeEdge_bidirected T e he

/-- Every spanning tree `T : G.SpanningTree` on finite `V` is realized by exactly
`Fintype.card V - 1` 1-out-directed choices in `G`. -/
theorem natCard_toSimpleGraph_eq_spanningTree [Fintype V] {G : SimpleGraph V}
    (T : G.SpanningTree) :
    Nat.card {D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph} =
      Fintype.card V - 1 := by
  classical
  rw [Nat.card_congr (fiberEquivEdgeSet T), Nat.card_eq_fintype_card]
  have htree := T.isTree.card_edgeFinset
  rw [edgeFinset, Set.toFinset_card] at htree
  omega

/-- **Exact tree-choice count**: the number of 1-out-directed choices in `G` whose underlying
simple graph is a tree equals `Nat.card G.SpanningTree * (Fintype.card V - 1)`. -/
theorem natCard_isTreeSet [Fintype V] (G : SimpleGraph V) :
    Nat.card (isTreeSet G) = Nat.card G.SpanningTree * (Fintype.card V - 1) := by
  classical
  rw [Nat.card_congr (isTreeSetEquivSigma G), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ T : G.SpanningTree,
      Fintype.card {D : OneOutChoice G // D.toSimpleGraph = T.toSimpleGraph} =
        Fintype.card V - 1 := fun T ↦ by
    rw [← Nat.card_eq_fintype_card, natCard_toSimpleGraph_eq_spanningTree]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- On any nontrivial connected graph `G`, `PaperLib.SimpleGraph.OneOutChoice.isTreeSet G` is
nonempty. -/
theorem nonempty_isTreeSet {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V] :
    (isTreeSet G).Nonempty := by
  obtain ⟨T⟩ := hG.nonempty_spanningTree
  obtain ⟨u, w, huw⟩ := exists_pair_ne V
  obtain ⟨p⟩ := T.isTree.connected u w
  have hadj : T.toSimpleGraph.Adj u p.snd := p.adj_snd (Walk.not_nil_of_ne huw)
  exact ⟨ofOrderedTreeEdge T hadj, by
    rw [mem_isTreeSet, toSimpleGraph_ofOrderedTreeEdge]; exact T.isTree⟩

end OneOutChoice

/-- **Kostochka's upper bound** (multiplicative `ℕ` form): for any finite simple graph `G`,
`Nat.card G.SpanningTree * (Fintype.card V - 1) ≤ ∏ v : V, (G.neighborSet v).ncard`. -/
theorem natCard_spanningTree_mul_pred_le_prod [Fintype V] (G : SimpleGraph V) :
    Nat.card G.SpanningTree * (Fintype.card V - 1) ≤ ∏ v : V, (G.neighborSet v).ncard := by
  classical
  rw [← OneOutChoice.natCard_isTreeSet G, ← natCard_oneOutChoice G,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

/-- **Kostochka's upper bound** (real ratio form): for any simple graph `G` on `2 ≤ Fintype.card V`
vertices, `(Nat.card G.SpanningTree : ℝ) ≤ (∏ v, d_G(v)) / (|V| - 1)`. -/
theorem natCard_spanningTree_le_prod_div_pred [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    (Nat.card G.SpanningTree : ℝ) ≤
      (∏ v : V, ((G.neighborSet v).ncard : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
    linarith
  rw [le_div_iff₀ hpos]
  have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ Fintype.card V)
  rw [← hsub]
  exact_mod_cast natCard_spanningTree_mul_pred_le_prod G

end TreeFiber

/-! ### Uniform Probability and Conditioning on `OneOutChoice.isTreeSet` -/

section UniformConditioning
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {V : Type*}

namespace OneOutChoice

/-- Pushing forward the independent product of uniform neighbor measures along
`(oneOutChoiceEquivPi G).symm` recovers the uniform measure on `OneOutChoice G`. -/
theorem map_pi_uniformOn_eq [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) :
    (Measure.pi fun v : V ↦ uniformOn (Set.univ : Set (G.neighborSet v))).map
      (oneOutChoiceEquivPi G).symm = uniformOn (Set.univ : Set (OneOutChoice G)) := by
  classical
  cases isEmpty_or_nonempty (OneOutChoice G) with
  | inl => exact Subsingleton.elim _ _
  | inr =>
    refine Measure.ext_of_singleton fun D ↦ ?_
    rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton D)]
    have hpre : (oneOutChoiceEquivPi G).symm ⁻¹' ({D} : Set (OneOutChoice G)) =
        Set.univ.pi fun v : V ↦ ({D.outNeighbor v} : Set (G.neighborSet v)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.symm_apply_eq,
        oneOutChoiceEquivPi_apply, Set.mem_pi, Set.mem_univ, forall_true_left, funext_iff]
    rw [hpre, Measure.pi_pi, uniformOn_univ, Measure.count_singleton]
    have hcard : (Fintype.card (OneOutChoice G) : ℝ≥0∞) =
        ∏ v : V, (Fintype.card (G.neighborSet v) : ℝ≥0∞) := by
      rw [Fintype.card_congr (oneOutChoiceEquivPi G), Fintype.card_pi, Nat.cast_prod]
    rw [hcard, ← Finset.prod_const_one (s := (Finset.univ : Finset V)),
      ← ENNReal.prod_div_distrib_of_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [uniformOn_univ, Measure.count_singleton]

/-- Exact `ℝ≥0∞` uniform probability that a random 1-out-directed choice in `G` induces a tree. -/
theorem uniformOn_univ_isTreeSet [Fintype V] (G : SimpleGraph V) :
    uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G) =
      ((Nat.card G.SpanningTree : ℝ≥0∞) * (Fintype.card V - 1 : ℕ)) /
        ∏ v : V, ((G.neighborSet v).ncard : ℝ≥0∞) := by
  classical
  rw [uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Set.fintypeCard_eq_ncard,
    ← Nat.card_eq_fintype_card, natCard_isTreeSet, fintypeCard_oneOutChoice,
    Nat.cast_mul, Nat.cast_prod]

/-- Exact real-valued uniform probability that a random 1-out-directed choice in `G` induces a
spanning tree. -/
theorem uniformOn_univ_isTreeSet_toReal [Fintype V] (G : SimpleGraph V) :
    (uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G)).toReal =
      (Nat.card G.SpanningTree : ℝ) * ((Fintype.card V : ℝ) - 1) /
        ∏ v : V, ((G.neighborSet v).ncard : ℝ) := by
  rw [TauCeti.Probability.uniformOn_toReal]
  have hinter : (Set.univ : Set (OneOutChoice G)) ∩ isTreeSet G = isTreeSet G :=
    Set.univ_inter _
  have huniv : Nat.card {D : OneOutChoice G // D ∈ (Set.univ : Set (OneOutChoice G))} =
      Nat.card (OneOutChoice G) := Nat.card_congr (Equiv.Set.univ (OneOutChoice G))
  rw [hinter, huniv, natCard_isTreeSet, natCard_oneOutChoice, Nat.cast_mul, Nat.cast_prod]
  congr 1
  cases isEmpty_or_nonempty V with
  | inl =>
    have : IsEmpty G.SpanningTree := ⟨fun T ↦ isEmptyElim (Classical.choice T.nonempty)⟩
    simp
  | inr =>
    rw [Nat.cast_sub Fintype.card_pos]
    simp

/-- On a connected graph with `2 ≤ Fintype.card V`, the uniform probability of `isTreeSet G` is
nonzero in `ℝ≥0∞`. -/
theorem uniformOn_univ_isTreeSet_ne_zero [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G) ≠ 0 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [ne_eq, uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter,
    Set.eq_empty_iff_forall_notMem]
  obtain ⟨D, hD⟩ := nonempty_isTreeSet hG
  exact fun h ↦ h D hD

/-- On a connected graph with `2 ≤ Fintype.card V`, the real-valued uniform probability of
`isTreeSet G` is strictly positive. -/
theorem uniformOn_univ_isTreeSet_toReal_pos [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) :
    0 < (uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G)).toReal :=
  ENNReal.toReal_pos (uniformOn_univ_isTreeSet_ne_zero hG hV)
    (prob_le_one.trans_lt ENNReal.one_lt_top).ne

private def treeEventPreimageEquivSigma {G : SimpleGraph V} (A : Set G.SpanningTree) :
    {D : OneOutChoice G // ∃ hD : D ∈ isTreeSet G, toSpanningTreeOfMem hD ∈ A} ≃
      Σ T : A, {D : OneOutChoice G // D.toSimpleGraph = T.1.toSimpleGraph} where
  toFun D := ⟨⟨toSpanningTreeOfMem D.2.choose, D.2.choose_spec⟩, ⟨D.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [mem_isTreeSet, p.2.2]; exact p.1.1.isTree, by
    have hT : toSpanningTreeOfMem (by rw [mem_isTreeSet, p.2.2]; exact p.1.1.isTree) = p.1.1 :=
      SpanningTree.ext p.2.2
    exact hT.symm ▸ p.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨H, _, _⟩, _⟩, ⟨_, hDT⟩⟩
    change _ = H at hDT
    subst hDT
    rfl

/-- **Tree-conditioning identity**: for `2 ≤ Fintype.card V`, conditioning a uniformly random
1-out-directed choice `D` on `D ∈ isTreeSet G` induces the uniform distribution on
`G.SpanningTree`. -/
theorem uniformOn_spanningTree_eq_cond_isTreeSet [Fintype V] {G : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) (A : Set G.SpanningTree) :
    uniformOn (Set.univ : Set G.SpanningTree) A =
      uniformOn (isTreeSet G)
        {D : OneOutChoice G | ∃ hD : D ∈ isTreeSet G, toSpanningTreeOfMem hD ∈ A} := by
  classical
  set E : Set (OneOutChoice G) :=
    {D : OneOutChoice G | ∃ hD : D ∈ isTreeSet G, toSpanningTreeOfMem hD ∈ A}
  have hsub : E ⊆ isTreeSet G := fun _ ⟨hD, _⟩ ↦ hD
  have hcardE : E.toFinset.card = A.toFinset.card * (Fintype.card V - 1) := by
    rw [Set.toFinset_card, Set.toFinset_card]
    change Fintype.card
        {D : OneOutChoice G // ∃ hD : D ∈ isTreeSet G, toSpanningTreeOfMem hD ∈ A} =
      Fintype.card A * (Fintype.card V - 1)
    rw [Fintype.card_congr (treeEventPreimageEquivSigma A), Fintype.card_sigma]
    have hfib : ∀ T : A,
        Fintype.card {D : OneOutChoice G // D.toSimpleGraph = T.1.toSimpleGraph} =
          Fintype.card V - 1 := fun T ↦ by
      rw [← Nat.card_eq_fintype_card, natCard_toSimpleGraph_eq_spanningTree]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcardTree : (isTreeSet G).toFinset.card =
      Fintype.card G.SpanningTree * (Fintype.card V - 1) := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, natCard_isTreeSet, Nat.card_eq_fintype_card]
  have hinter : (isTreeSet G).toFinset ∩ E.toFinset = E.toFinset :=
    Finset.inter_eq_right.mpr (Set.toFinset_subset_toFinset.mpr hsub)
  have hlhs : uniformOn (Set.univ : Set G.SpanningTree) A =
      (A.toFinset.card : ℝ≥0∞) / (Fintype.card G.SpanningTree : ℝ≥0∞) := by
    conv_lhs => rw [← Finset.coe_univ, ← Set.coe_toFinset A]
    rw [uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ]
  have hrhs : uniformOn (isTreeSet G) E =
      (E.toFinset.card : ℝ≥0∞) / ((isTreeSet G).toFinset.card : ℝ≥0∞) := by
    conv_lhs => rw [← Set.coe_toFinset (isTreeSet G), ← Set.coe_toFinset E]
    rw [uniformOn_apply_finset, hinter]
  rw [hlhs, hrhs, hcardE, hcardTree, Nat.cast_mul, Nat.cast_mul]
  have hc_ne_zero : ((Fintype.card V - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card V - 1 ≠ 0)
  exact (ENNReal.mul_div_mul_right _ _ hc_ne_zero (ENNReal.natCast_ne_top _)).symm

/-- Real-valued form of
`PaperLib.SimpleGraph.OneOutChoice.uniformOn_spanningTree_eq_cond_isTreeSet`. -/
theorem uniformOn_spanningTree_eq_cond_isTreeSet_toReal [Fintype V] {G : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) (A : Set G.SpanningTree) :
    (uniformOn (Set.univ : Set G.SpanningTree) A).toReal =
      (uniformOn (isTreeSet G)
        {D : OneOutChoice G | ∃ hD : D ∈ isTreeSet G, toSpanningTreeOfMem hD ∈ A}).toReal :=
  congrArg ENNReal.toReal (uniformOn_spanningTree_eq_cond_isTreeSet hV A)

/-- **Conditioning upper bound** (`ℝ≥0∞` form): on a connected graph with `2 ≤ Fintype.card V`, if
every tree-inducing 1-out choice `D` whose spanning tree lies in `A` belongs to `E`, then
`uniformOn Set.univ A ≤ uniformOn Set.univ E / uniformOn Set.univ (isTreeSet G)`. -/
theorem uniformOn_spanningTree_le_div [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {A : Set G.SpanningTree} {E : Set (OneOutChoice G)}
    (hAE : ∀ D (hD : D ∈ isTreeSet G), toSpanningTreeOfMem hD ∈ A → D ∈ E) :
    uniformOn (Set.univ : Set G.SpanningTree) A ≤
      uniformOn (Set.univ : Set (OneOutChoice G)) E /
        uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G) := by
  rw [uniformOn_spanningTree_eq_cond_isTreeSet hV A]
  have hmono : uniformOn (isTreeSet G)
        {D : OneOutChoice G | ∃ hD : D ∈ isTreeSet G, toSpanningTreeOfMem hD ∈ A} ≤
      uniformOn (isTreeSet G) E :=
    measure_mono fun D ⟨hD, hDA⟩ ↦ hAE D hD hDA
  refine hmono.trans ?_
  have hp0 : uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G) ≠ 0 :=
    uniformOn_univ_isTreeSet_ne_zero hG hV
  have hptop : uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G) ≠ ⊤ :=
    (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.le_div_iff_mul_le (Or.inl hp0) (Or.inl hptop)]
  have hfactor : uniformOn (Set.univ : Set (OneOutChoice G)) (E ∩ isTreeSet G) =
      uniformOn (isTreeSet G) E * uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G) := by
    simpa only [Set.univ_inter] using
      uniformOn_inter' (s := (Set.univ : Set (OneOutChoice G))) (t := E) (u := isTreeSet G)
        Set.finite_univ
  rw [← hfactor]
  exact measure_mono Set.inter_subset_left

/-- Real-valued conditioning upper bound corresponding to
`PaperLib.SimpleGraph.OneOutChoice.uniformOn_spanningTree_le_div`. -/
theorem uniformOn_spanningTree_le_div_toReal [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V)
    {A : Set G.SpanningTree} {E : Set (OneOutChoice G)}
    (hAE : ∀ D (hD : D ∈ isTreeSet G), toSpanningTreeOfMem hD ∈ A → D ∈ E) :
    (uniformOn (Set.univ : Set G.SpanningTree) A).toReal ≤
      (uniformOn (Set.univ : Set (OneOutChoice G)) E).toReal /
        (uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G)).toReal := by
  rw [← ENNReal.toReal_div]
  have hdiv_ne_top : uniformOn (Set.univ : Set (OneOutChoice G)) E /
      uniformOn (Set.univ : Set (OneOutChoice G)) (isTreeSet G) ≠ ⊤ :=
    ENNReal.div_ne_top (prob_le_one.trans_lt ENNReal.one_lt_top).ne
      (uniformOn_univ_isTreeSet_ne_zero hG hV)
  exact ENNReal.toReal_mono hdiv_ne_top (uniformOn_spanningTree_le_div hG hV hAE)

end OneOutChoice
end UniformConditioning

/-! ### Concrete Benchmark Witnesses on `K₃` -/

section BenchmarkFinThree

/-- The complete graph `⊤` on `Fin 3` admits `2³ = 8` 1-out-directed choices. -/
theorem natCard_oneOutChoice_top_fin_three :
    Nat.card (OneOutChoice (⊤ : SimpleGraph (Fin 3))) = 8 := by
  rw [natCard_oneOutChoice]
  have hdeg : ∀ v : Fin 3, ((⊤ : SimpleGraph (Fin 3)).neighborSet v).ncard = 2 := fun v ↦ by
    rw [neighborSet_top, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  simp_rw [hdeg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private def cyclePlusOneFinThree : OneOutChoice (⊤ : SimpleGraph (Fin 3)) where
  outNeighbor v := ⟨v + 1, by fin_cases v <;> decide⟩

private def cyclePlusTwoFinThree : OneOutChoice (⊤ : SimpleGraph (Fin 3)) where
  outNeighbor v := ⟨v + 2, by fin_cases v <;> decide⟩

private theorem not_isTree_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsTree := by
  intro hT
  have hcard := hT.card_edgeFinset
  have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [hedge, Fintype.card_fin] at hcard
  omega

private theorem isAcyclic_of_ne_top_fin_three {H : SimpleGraph (Fin 3)}
    (hH : H ≠ ⊤) : H.IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro u c hc
  have hsub : H.edgeFinset ⊂ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨edgeFinset_mono le_top, fun heq ↦ hH ?_⟩
    exact edgeSet_injective (by rw [← coe_edgeFinset H, ← coe_edgeFinset ⊤, heq])
  have htop : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hlt : H.edgeFinset.card < 3 := (Finset.card_lt_card hsub).trans_eq htop
  have hsub_edges : c.edges.toFinset ⊆ H.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hlen1 : c.edges.length ≤ H.edgeFinset.card := by
    rw [← List.toFinset_card_of_nodup hc.edges_nodup]
    exact Finset.card_le_card hsub_edges
  have hlen2 : 3 ≤ c.edges.length := by
    rw [Walk.length_edges]
    exact hc.three_le_length
  omega

private theorem fin_three_eq_of_ne {x a b : Fin 3} (ha : x ≠ a) (hb : x ≠ b) (hab : a ≠ b) :
    x = -(a + b) := by
  revert x a b ha hb hab; decide

private theorem fin_three_third {a b : Fin 3} (hab : a ≠ b) :
    -(a + b) ≠ a ∧ -(a + b) ≠ b := by
  revert a b hab; decide

private theorem mem_isTreeSet_top_fin_three_iff
    (D : OneOutChoice (⊤ : SimpleGraph (Fin 3))) :
    D ∈ OneOutChoice.isTreeSet (⊤ : SimpleGraph (Fin 3)) ↔
      D ≠ cyclePlusOneFinThree ∧ D ≠ cyclePlusTwoFinThree := by
  constructor
  · intro hD
    rw [OneOutChoice.mem_isTreeSet] at hD
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> apply not_isTree_top_fin_three
    · have htop : cyclePlusOneFinThree.toSimpleGraph = ⊤ := by
        ext u v; simp only [OneOutChoice.toSimpleGraph_adj, OneOutChoice.target,
          cyclePlusOneFinThree, top_adj]; fin_cases u <;> fin_cases v <;> decide
      rwa [htop] at hD
    · have htop : cyclePlusTwoFinThree.toSimpleGraph = ⊤ := by
        ext u v; simp only [OneOutChoice.toSimpleGraph_adj, OneOutChoice.target,
          cyclePlusTwoFinThree, top_adj]; fin_cases u <;> fin_cases v <;> decide
      rwa [htop] at hD
  · rintro ⟨hne1, hne2⟩
    have hbidir : ∃ a b : Fin 3, D.target a = b ∧ D.target b = a := by
      by_contra hno; push Not at hno
      have h0 : D.target 0 = 1 ∨ D.target 0 = 2 := by
        match h : D.target 0 with
        | 0 => exact absurd h (D.target_ne 0) | 1 => exact .inl rfl | 2 => exact .inr rfl
      rcases h0 with h01 | h02
      · have h12 : D.target 1 = 2 := fin_three_eq_of_ne (D.target_ne 1) (hno 0 1 h01) (by decide)
        have h20 : D.target 2 = 0 := fin_three_eq_of_ne (D.target_ne 2) (hno 1 2 h12) (by decide)
        apply hne1; apply OneOutChoice.ext_target; intro v; fin_cases v <;> assumption
      · have h21 : D.target 2 = 1 := fin_three_eq_of_ne (D.target_ne 2) (hno 0 2 h02) (by decide)
        have h10 : D.target 1 = 0 := fin_three_eq_of_ne (D.target_ne 1) (hno 2 1 h21) (by decide)
        apply hne2; apply OneOutChoice.ext_target; intro v; fin_cases v <;> assumption
    obtain ⟨a, b, hab, hba⟩ := hbidir
    have hab_ne : a ≠ b := hab ▸ (D.target_ne a).symm
    have hconn : D.toSimpleGraph.Connected := by
      have hreach_a : ∀ v : Fin 3, D.toSimpleGraph.Reachable a v := fun v ↦ by
        by_cases hva : v = a
        · rw [hva]
        · by_cases hvb : v = b
          · rw [hvb]; exact Adj.reachable ((D.toSimpleGraph_adj a b).mpr (.inl hab))
          · have htv : D.target v = a ∨ D.target v = b := by
              by_contra hnot; push Not at hnot
              exact D.target_ne v
                ((fin_three_eq_of_ne hnot.1 hnot.2 hab_ne).trans
                  (fin_three_eq_of_ne hva hvb hab_ne).symm)
            rcases htv with hta | htb
            · exact Adj.reachable ((D.toSimpleGraph_adj a v).mpr (.inr hta))
            · exact (Adj.reachable ((D.toSimpleGraph_adj a b).mpr (.inl hab))).trans
                (Adj.reachable ((D.toSimpleGraph_adj b v).mpr (.inr htb)))
      exact ⟨fun u v ↦ (hreach_a u).symm.trans (hreach_a v)⟩
    have hne_top : D.toSimpleGraph ≠ ⊤ := by
      let c : Fin 3 := -(a + b)
      obtain ⟨hca, hcb⟩ := fin_three_third hab_ne
      intro htop
      have hac : D.toSimpleGraph.Adj a c := by rw [htop]; exact hca.symm
      have hbc : D.toSimpleGraph.Adj b c := by rw [htop]; exact hcb.symm
      rw [OneOutChoice.toSimpleGraph_adj] at hac hbc
      exact hab_ne ((hac.resolve_left (hab ▸ hcb.symm)).symm.trans
        (hbc.resolve_left (hba ▸ hca.symm)))
    exact ⟨hconn, isAcyclic_of_ne_top_fin_three hne_top⟩

/-- Exactly `6` of the `8` 1-out-directed choices on `(⊤ : SimpleGraph (Fin 3))` induce a tree
(excluding the two directed 3-cycles). -/
theorem natCard_isTreeSet_top_fin_three :
    Nat.card (OneOutChoice.isTreeSet (⊤ : SimpleGraph (Fin 3))) = 6 := by
  classical
  have heq : OneOutChoice.isTreeSet (⊤ : SimpleGraph (Fin 3)) =
      ({cyclePlusOneFinThree, cyclePlusTwoFinThree} :
        Set (OneOutChoice (⊤ : SimpleGraph (Fin 3))))ᶜ := by
    ext D; rw [mem_isTreeSet_top_fin_three_iff]; simp [not_or]
  have hne : cyclePlusOneFinThree ≠ cyclePlusTwoFinThree := by
    intro h; have h0 := congrArg (fun D ↦ D.target 0) h; revert h0; decide
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, heq,
    Set.ncard_compl, Set.ncard_pair hne, natCard_oneOutChoice_top_fin_three]

/-- Consequently, `(⊤ : SimpleGraph (Fin 3))` has `6 / 2 = 3` spanning trees
(Cayley's formula `3 ^ (3 - 2)`). -/
theorem natCard_spanningTree_top_fin_three :
    Nat.card (⊤ : SimpleGraph (Fin 3)).SpanningTree = 3 := by
  have h := OneOutChoice.natCard_isTreeSet (⊤ : SimpleGraph (Fin 3))
  rw [natCard_isTreeSet_top_fin_three, Fintype.card_fin] at h
  omega

end BenchmarkFinThree

end PaperLib.SimpleGraph
