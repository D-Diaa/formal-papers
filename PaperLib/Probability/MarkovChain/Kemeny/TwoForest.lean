module

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.MatrixTree.ConeGraph

import PaperLib.Combinatorics.MatrixTree.Laplacian

/-!
# Weighted Spanning 2-Forests and Grounded Cofactor Identities

Combinatorial invariants of spanning 2-forests on finite simple graphs, the tree edge-deletion
bijection, and the single-vertex grounded Laplacian determinant and Chaiken–Abdesselam
single-cofactor two-forest identity over an arbitrary commutative ring.

## Main declarations

- `PaperLib.SimpleGraph.SpanningTwoForest`, `PaperLib.SimpleGraph.spanningTwoForestEquivSubtype`,
  `PaperLib.SimpleGraph.SpanningTwoForest.nontrivial`,
  `PaperLib.SimpleGraph.SpanningTwoForest.two_le_card`,
  `PaperLib.SimpleGraph.SpanningTwoForest.ncard_edgeSet_add_two`,
  `PaperLib.SimpleGraph.SpanningTwoForest.card_edgeSet_toFinset`: bundled spanning 2-forests and
  vertex-edge-component counting.
- `PaperLib.SimpleGraph.subgraphWeight`, `PaperLib.SimpleGraph.spanningTreeSum`,
  `PaperLib.SimpleGraph.edgeWeightDegree`, `PaperLib.SimpleGraph.edgeWeightVolume`,
  `PaperLib.SimpleGraph.totalEdgeWeightVolume`,
  `PaperLib.SimpleGraph.totalEdgeWeightVolume_eq_two_nsmul`,
  `PaperLib.SimpleGraph.totalEdgeWeightVolume_eq_two_mul`: symmetric subgraph weights, tree
  partition function, weighted degrees, volumes, and handshake identities.
- `PaperLib.SimpleGraph.componentFinset`,
  `PaperLib.SimpleGraph.componentFinset_compl_of_not_reachable`,
  `PaperLib.SimpleGraph.componentSizeProd`, `PaperLib.SimpleGraph.componentVolumeProd`,
  `PaperLib.SimpleGraph.IsTree.deleteEdgeSpanningTwoForest`,
  `PaperLib.SimpleGraph.IsTree.edgeEquivSpanningTwoForest`: 2-forest component partition, canonical
  component invariants $S(F)$ and $V_G(F)$, and the tree edge-deletion bijection.
- `PaperLib.SimpleGraph.weightLapMatrix`, `PaperLib.SimpleGraph.vertexGroundedLapMatrix`,
  `PaperLib.SimpleGraph.det_vertexGroundedLapMatrix`,
  `PaperLib.SimpleGraph.det_vertexGroundedLapMatrix_sym2`,
  `PaperLib.SimpleGraph.adjugate_vertexGroundedLapMatrix`,
  `PaperLib.SimpleGraph.adjugate_vertexGroundedLapMatrix_of_symm`: grounded Laplacian determinant
  and Chaiken–Abdesselam single-cofactor two-forest formula.
- `PaperLib.SimpleGraph.weightedResistorNetwork`,
  `PaperLib.SimpleGraph.weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix`,
  `PaperLib.SimpleGraph.connected_weightedResistorNetwork_iff`: bridge to
  `ElectricalNetwork.ResistorNetwork`.
- `PaperLib.SimpleGraph.spanningTwoForest_top_fin_two`,
  `PaperLib.SimpleGraph.spanningTwoForest_pathGraph_three`: concrete evaluations on $K_2$ and $P_3$.

## References

- R. B. Bapat, *Graphs and Matrices*, Springer, 2010, DOI `10.1007/978-1-4471-6569-9`.
- S. Chaiken, *A Combinatorial Proof of the All Minors Matrix Tree Theorem*, SIAM J. Alg. Disc.
  Meth. **3** (1982), 319–329, DOI `10.1137/0603033`.
- A. Abdesselam, *The Grassmann–Berezin calculus and theorems of the matrix-tree type*, Adv. Appl.
  Math. **33** (2004), 51–70, DOI `10.1016/j.aam.2003.07.002`.
- J. Pitman and W. Tang, *Tree formulas, mean first passage times and Kemeny's constant of a Markov
  chain*, Bernoulli **24** (2018), 1942–1972, DOI `10.3150/16-bej916`.
-/

public section

open Matrix SimpleGraph
open scoped BigOperators Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Bundled Spanning Two-Forests (`SpanningTwoForest`) -/

section SpanningTwoForest
variable {V : Type*}

/-- A spanning 2-forest of `G : SimpleGraph V`: an acyclic spanning subgraph `toSimpleGraph ≤ G`
having exactly two connected components. -/
@[ext]
structure SpanningTwoForest (G : SimpleGraph V) where
  /-- The underlying acyclic 2-component simple graph. -/
  toSimpleGraph : SimpleGraph V
  /-- Containment in the ambient graph `G`. -/
  le : toSimpleGraph ≤ G
  /-- The underlying graph is acyclic (a forest). -/
  isAcyclic : toSimpleGraph.IsAcyclic
  /-- The underlying graph has exactly two connected components. -/
  card_connectedComponent : Nat.card toSimpleGraph.ConnectedComponent = 2

/-- Coercion from a bundled spanning 2-forest to its underlying `SimpleGraph V`. -/
instance instCoeOutSpanningTwoForest {G : SimpleGraph V} :
    CoeOut (SpanningTwoForest G) (SimpleGraph V) where
  coe := SpanningTwoForest.toSimpleGraph

/-- Equivalence between `(SpanningTwoForest G)` and `{H : SimpleGraph V // H ≤ G ∧ H.IsAcyclic ∧
Nat.card H.ConnectedComponent = 2}`. -/
def spanningTwoForestEquivSubtype (G : SimpleGraph V) :
    (SpanningTwoForest G) ≃
      {H : SimpleGraph V // H ≤ G ∧ H.IsAcyclic ∧ Nat.card H.ConnectedComponent = 2} where
  toFun F := ⟨F.toSimpleGraph, F.le, F.isAcyclic, F.card_connectedComponent⟩
  invFun H := ⟨H.1, H.2.1, H.2.2.1, H.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem spanningTwoForestEquivSubtype_apply {G : SimpleGraph V}
    (F : SpanningTwoForest G) :
    spanningTwoForestEquivSubtype G F =
      ⟨F.toSimpleGraph, F.le, F.isAcyclic, F.card_connectedComponent⟩ := by rfl

@[simp] theorem spanningTwoForestEquivSubtype_symm_apply {G : SimpleGraph V}
    (H : {H : SimpleGraph V // H ≤ G ∧ H.IsAcyclic ∧ Nat.card H.ConnectedComponent = 2}) :
    (spanningTwoForestEquivSubtype G).symm H = ⟨H.1, H.2.1, H.2.2.1, H.2.2.2⟩ := by rfl

/-- The type of spanning 2-forests of a graph on a finite vertex type is finite. -/
noncomputable instance instFintypeSpanningTwoForest [Fintype V] (G : SimpleGraph V) :
    Fintype (SpanningTwoForest G) := by
  classical
  have : Finite (SimpleGraph V) :=
    Finite.of_injective (fun H : SimpleGraph V ↦ H.edgeSet) edgeSet_injective
  have : Finite (SpanningTwoForest G) :=
    Finite.of_equiv _ (spanningTwoForestEquivSubtype G).symm
  exact Fintype.ofFinite (SpanningTwoForest G)

/-- Any spanning 2-forest witnesses nontriviality (`|V| ≥ 2`) of the vertex type `V`. -/
theorem SpanningTwoForest.nontrivial {G : SimpleGraph V} (F : SpanningTwoForest G) :
    Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hle : Nat.card F.toSimpleGraph.ConnectedComponent ≤ 1 := by
    by_cases hne : Nonempty F.toSimpleGraph.ConnectedComponent
    · have : Unique F.toSimpleGraph.ConnectedComponent :=
        ⟨⟨hne.some⟩, fun _ ↦ Subsingleton.elim _ _⟩
      simp
    · rw [not_nonempty_iff] at hne; simp
  rw [F.card_connectedComponent] at hle
  omega

/-- Any spanning 2-forest witnesses nonemptiness of the vertex type `V`. -/
theorem SpanningTwoForest.nonempty {G : SimpleGraph V} (F : SpanningTwoForest G) : Nonempty V :=
  F.nontrivial.to_nonempty

/-- Any spanning 2-forest on a finite vertex type forces `2 ≤ Fintype.card V`. -/
theorem SpanningTwoForest.two_le_card [Fintype V] {G : SimpleGraph V} (F : SpanningTwoForest G) :
    2 ≤ Fintype.card V := by
  have := F.nontrivial
  exact Fintype.one_lt_card

/-- Every spanning 2-forest `F` on a finite vertex set satisfies `|E(F)| + 2 = |V|`. -/
theorem SpanningTwoForest.ncard_edgeSet_add_two [Fintype V] {G : SimpleGraph V}
    (F : SpanningTwoForest G) : F.toSimpleGraph.edgeSet.ncard + 2 = Fintype.card V := by
  have h := F.isAcyclic.ncard_edgeSet_add_card_connectedComponent
  rwa [F.card_connectedComponent, Nat.card_eq_fintype_card] at h

/-- Finset-cardinality form of `SpanningTwoForest.ncard_edgeSet_add_two`: `|E(F)| + 2 = |V|`. -/
theorem SpanningTwoForest.card_edgeSet_toFinset [Fintype V] {G : SimpleGraph V}
    (F : SpanningTwoForest G) [Fintype F.toSimpleGraph.edgeSet] :
    F.toSimpleGraph.edgeSet.toFinset.card + 2 = Fintype.card V := by
  rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  exact F.ncard_edgeSet_add_two

end SpanningTwoForest

/-! ### 2. Subgraph Weights, Tree Partition Function, Weighted Degrees & Volumes -/

section SubgraphWeights
variable {V R : Type*}

/-- Multiplicative weight `∏ e ∈ E(H), ω e` of a simple graph `H` on a finite vertex set `V`. -/
noncomputable def subgraphWeight [Fintype V] [CommMonoid R] (H : SimpleGraph V)
    (ω : Sym2 V → R) : R := by
  classical exact ∏ e ∈ H.edgeSet.toFinset, ω e

/-- Definitional expansion of `SimpleGraph.subgraphWeight`. -/
theorem subgraphWeight_def [Fintype V] [CommMonoid R] (H : SimpleGraph V) [Fintype H.edgeSet]
    (ω : Sym2 V → R) : subgraphWeight H ω = ∏ e ∈ H.edgeSet.toFinset, ω e := by
  classical exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl

/-- `subgraphWeight H ω` equals the product over `H.edgeFinset`. -/
theorem subgraphWeight_eq_prod_edgeFinset [Fintype V] [CommMonoid R] (H : SimpleGraph V)
    [Fintype H.edgeSet] (ω : Sym2 V → R) : subgraphWeight H ω = ∏ e ∈ H.edgeFinset, ω e :=
  subgraphWeight_def H ω

@[simp, grind =] theorem subgraphWeight_one [Fintype V] [CommMonoid R] (H : SimpleGraph V) :
    subgraphWeight H (fun _ ↦ (1 : R)) = 1 := by
  classical simp [subgraphWeight_def]

@[simp, grind =] theorem subgraphWeight_bot [Fintype V] [CommMonoid R] (ω : Sym2 V → R) :
    subgraphWeight (⊥ : SimpleGraph V) ω = 1 := by
  classical simp [subgraphWeight_def]

/-- Nonnegativity of `subgraphWeight H ω` when `0 ≤ ω e` on `H.edgeSet`. -/
theorem subgraphWeight_nonneg [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {H : SimpleGraph V} {ω : Sym2 V → R} (hω : ∀ e ∈ H.edgeSet, 0 ≤ ω e) :
    0 ≤ subgraphWeight H ω := by
  classical rw [subgraphWeight_def]; exact Finset.prod_nonneg fun e he ↦ hω e (by simpa using he)

/-- Strict positivity of `subgraphWeight H ω` when `0 < ω e` on `H.edgeSet`. -/
theorem subgraphWeight_pos [Fintype V] [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {H : SimpleGraph V} {ω : Sym2 V → R} (hω : ∀ e ∈ H.edgeSet, 0 < ω e) :
    0 < subgraphWeight H ω := by
  classical rw [subgraphWeight_def]; exact Finset.prod_pos fun e he ↦ hω e (by simpa using he)

/-- Deleting an edge `e ∈ H.edgeSet` factors out `ω e` from `subgraphWeight H ω`. -/
theorem subgraphWeight_deleteEdges_mul [Fintype V] [CommMonoid R] (H : SimpleGraph V)
    (ω : Sym2 V → R) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    subgraphWeight (H.deleteEdges {e}) ω * ω e = subgraphWeight H ω := by
  classical
  rw [subgraphWeight_def, subgraphWeight_def]
  have hsub : (H.deleteEdges {e}).edgeSet.toFinset = H.edgeSet.toFinset.erase e := by
    ext x; simp [edgeSet_deleteEdges, and_comm]
  rw [hsub]
  exact Finset.prod_erase_mul H.edgeSet.toFinset ω (Set.mem_toFinset.mpr he)

/-- Over a field, deleting an edge `e ∈ H.edgeSet` of nonzero weight divides `subgraphWeight H ω`
by `ω e`. -/
theorem subgraphWeight_deleteEdges_eq_div [Fintype V] [Field R] (H : SimpleGraph V)
    (ω : Sym2 V → R) {e : Sym2 V} (he : e ∈ H.edgeSet) (hω : ω e ≠ 0) :
    subgraphWeight (H.deleteEdges {e}) ω = subgraphWeight H ω / ω e :=
  eq_div_of_mul_eq hω (subgraphWeight_deleteEdges_mul H ω he)

/-- Spanning-tree weight sum `τ(G, ω) = ∑ T ∈ F₁(G), ω(T)`. -/
noncomputable def spanningTreeSum [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (ω : Sym2 V → R) : R :=
  ∑ T : G.SpanningTree, subgraphWeight T.toSimpleGraph ω

/-- Definitional expansion of `PaperLib.SimpleGraph.spanningTreeSum`. -/
theorem spanningTreeSum_def [Fintype V] [CommSemiring R] (G : SimpleGraph V) (ω : Sym2 V → R) :
    spanningTreeSum G ω = ∑ T : G.SpanningTree, subgraphWeight T.toSimpleGraph ω := by rfl

/-- Nonnegativity of `spanningTreeSum G ω` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem spanningTreeSum_nonneg [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} {ω : Sym2 V → R} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) :
    0 ≤ spanningTreeSum G ω :=
  Finset.sum_nonneg fun T _ ↦ subgraphWeight_nonneg fun e he ↦ hω e (edgeSet_mono T.le he)

/-- Strict positivity of `spanningTreeSum G ω` when `G` is connected and `0 < ω e` on `G.edgeSet`.
-/
theorem spanningTreeSum_pos [Fintype V] [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {G : SimpleGraph V} (hG : G.Connected) {ω : Sym2 V → R} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) :
    0 < spanningTreeSum G ω := by
  have := hG.nonempty_spanningTree
  exact Finset.sum_pos
    (fun T _ ↦ subgraphWeight_pos fun e he ↦ hω e (edgeSet_mono T.le he)) Finset.univ_nonempty

/-- For a finite tree `G`, `spanningTreeSum G ω` equals `subgraphWeight G ω`. -/
theorem spanningTreeSum_isTree [Fintype V] [CommSemiring R] {G : SimpleGraph V} (hT : G.IsTree)
    (ω : Sym2 V → R) : spanningTreeSum G ω = subgraphWeight G ω := by
  let T₀ : G.SpanningTree := ⟨G, le_rfl, hT⟩
  rw [spanningTreeSum_def, Finset.sum_eq_single T₀]
  · intro T _ hne; exfalso; apply hne; ext u v
    have hle : G ≤ T.toSimpleGraph :=
      (isTree_iff_minimal_connected.mp hT).le_of_le T.isTree.connected T.le
    exact ⟨fun h ↦ T.le h, fun h ↦ hle h⟩
  · intro hm; exact absurd (Finset.mem_univ T₀) hm

/-- A disconnected graph has `spanningTreeSum G ω = 0`. -/
theorem spanningTreeSum_eq_zero_of_not_connected [Fintype V] [CommSemiring R] {G : SimpleGraph V}
    (hG : ¬G.Connected) (ω : Sym2 V → R) : spanningTreeSum G ω = 0 := by
  rw [spanningTreeSum_def]
  exact Finset.sum_eq_zero fun T _ ↦ absurd (T.isTree.connected.mono T.le) hG

end SubgraphWeights

section WeightedDegreesVolumes
variable {V R : Type*}

/-- Weighted vertex degree `d_G(u) = ∑ v, if G.Adj u v then ω s(u, v) else 0`. -/
noncomputable def edgeWeightDegree [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (ω : Sym2 V → R) (u : V) : R := by
  classical exact ∑ v : V, if G.Adj u v then ω s(u, v) else 0

/-- Definitional expansion of `SimpleGraph.edgeWeightDegree`. -/
theorem edgeWeightDegree_def [Fintype V] [CommSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → R) (u : V) :
    edgeWeightDegree G ω u = ∑ v : V, if G.Adj u v then ω s(u, v) else 0 := by
  classical
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : G.Adj u v <;> simp [h]

/-- Neighbor-finset sum form of `SimpleGraph.edgeWeightDegree`. -/
theorem edgeWeightDegree_eq_sum_neighborFinset [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : Sym2 V → R) (u : V) :
    edgeWeightDegree G ω u = ∑ v ∈ G.neighborFinset u, ω s(u, v) := by
  rw [edgeWeightDegree_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp [mem_neighborFinset]) fun _ _ ↦ rfl

/-- Nonnegativity of `edgeWeightDegree G ω u` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem edgeWeightDegree_nonneg [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} {ω : Sym2 V → R} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (u : V) :
    0 ≤ edgeWeightDegree G ω u := by
  classical
  rw [edgeWeightDegree_def]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs with h
  · exact hω _ (G.mem_edgeSet.mpr h)
  · exact le_rfl

/-- Strict positivity of `edgeWeightDegree G ω u` on a nontrivial connected graph with strictly
positive edge weights on `G.edgeSet`. -/
theorem edgeWeightDegree_pos [Fintype V] [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V] {ω : Sym2 V → R}
    (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (u : V) : 0 < edgeWeightDegree G ω u := by
  classical
  obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial u
  rw [edgeWeightDegree_def]
  have hv_pos : 0 < if G.Adj u v then ω s(u, v) else 0 := by
    simp [hv, hω _ (G.mem_edgeSet.mpr hv)]
  refine lt_of_lt_of_le hv_pos
    (Finset.single_le_sum (f := fun w ↦ if G.Adj u w then ω s(u, w) else 0)
      (fun w _ ↦ ?_) (Finset.mem_univ v))
  split_ifs with h
  · exact (hω _ (G.mem_edgeSet.mpr h)).le
  · exact le_rfl

/-- Weighted volume `vol_G(U) = ∑ u ∈ U, d_G(u)` of a vertex subset `U`. -/
noncomputable def edgeWeightVolume [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (ω : Sym2 V → R) (U : Finset V) : R :=
  ∑ u ∈ U, edgeWeightDegree G ω u

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeWeightVolume`. -/
theorem edgeWeightVolume_def [Fintype V] [CommSemiring R] (G : SimpleGraph V) (ω : Sym2 V → R)
    (U : Finset V) : edgeWeightVolume G ω U = ∑ u ∈ U, edgeWeightDegree G ω u := by rfl

@[simp, grind =] theorem edgeWeightVolume_empty [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (ω : Sym2 V → R) : edgeWeightVolume G ω ∅ = 0 := by
  simp [edgeWeightVolume_def]

/-- Nonnegativity of `edgeWeightVolume G ω U` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem edgeWeightVolume_nonneg [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} {ω : Sym2 V → R} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) (U : Finset V) :
    0 ≤ edgeWeightVolume G ω U :=
  Finset.sum_nonneg fun u _ ↦ edgeWeightDegree_nonneg hω u

/-- Total weighted volume `vol_G(G) = ∑ u, d_G(u)` over all vertices. -/
noncomputable def totalEdgeWeightVolume [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (ω : Sym2 V → R) : R :=
  edgeWeightVolume G ω Finset.univ

/-- Definitional expansion of `PaperLib.SimpleGraph.totalEdgeWeightVolume`. -/
theorem totalEdgeWeightVolume_def [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (ω : Sym2 V → R) : totalEdgeWeightVolume G ω = edgeWeightVolume G ω Finset.univ := by rfl

/-- Partitioning `totalEdgeWeightVolume` into `U` and `Uᶜ`. -/
theorem edgeWeightVolume_add_compl [Fintype V] [DecidableEq V] [CommSemiring R] (G : SimpleGraph V)
    (ω : Sym2 V → R) (U : Finset V) :
    edgeWeightVolume G ω U + edgeWeightVolume G ω Uᶜ = totalEdgeWeightVolume G ω := by
  rw [edgeWeightVolume_def, edgeWeightVolume_def, totalEdgeWeightVolume_def, edgeWeightVolume_def]
  exact Finset.sum_add_sum_compl U (edgeWeightDegree G ω)

/-- Weighted handshake identity (`nsmul` form): total weighted degree equals twice the sum of edge
weights over `G.edgeSet.toFinset`. -/
theorem totalEdgeWeightVolume_eq_two_nsmul [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    [Fintype G.edgeSet] (ω : Sym2 V → R) :
    totalEdgeWeightVolume G ω = 2 • ∑ e ∈ G.edgeSet.toFinset, ω e := by
  classical
  rw [totalEdgeWeightVolume_def, edgeWeightVolume_def]
  simp_rw [edgeWeightDegree_def]
  have hprod : (∑ u : V, ∑ v : V, if G.Adj u v then ω s(u, v) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), ω s(p.1, p.2) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [hprod]
  let S := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ G.edgeSet.toFinset := fun p hp ↦
    Set.mem_toFinset.mpr (G.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp (Set.mem_toFinset.mp he)
    have hfilt : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto,
        by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [⟨hadj, Or.inl ⟨rfl, rfl⟩⟩,
          ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩]⟩
    have hne : (u, v) ≠ (v, u) := fun h ↦ hadj.ne (congrArg Prod.fst h)
    rw [hfilt, Finset.sum_pair hne, Sym2.eq_swap, two_nsmul]

/-- Weighted handshake identity (`2 * ...` form). -/
theorem totalEdgeWeightVolume_eq_two_mul [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    [Fintype G.edgeSet] (ω : Sym2 V → R) :
    totalEdgeWeightVolume G ω = 2 * ∑ e ∈ G.edgeSet.toFinset, ω e := by
  rw [totalEdgeWeightVolume_eq_two_nsmul, two_nsmul, two_mul]

/-- Nonnegativity of `totalEdgeWeightVolume G ω` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem totalEdgeWeightVolume_nonneg [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} {ω : Sym2 V → R} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e) :
    0 ≤ totalEdgeWeightVolume G ω :=
  edgeWeightVolume_nonneg hω Finset.univ

/-- Strict positivity of `totalEdgeWeightVolume G ω` on a nontrivial connected graph with strictly
positive edge weights on `G.edgeSet`. -/
theorem totalEdgeWeightVolume_pos [Fintype V] [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V]
    {ω : Sym2 V → R} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) : 0 < totalEdgeWeightVolume G ω := by
  obtain ⟨u⟩ := hG.nonempty
  rw [totalEdgeWeightVolume_def, edgeWeightVolume_def]
  exact lt_of_lt_of_le (edgeWeightDegree_pos hG hω u)
    (Finset.single_le_sum (fun v _ ↦ edgeWeightDegree_nonneg (fun e he ↦ (hω e he).le) v)
      (Finset.mem_univ u))

end WeightedDegreesVolumes

/-! ### 3. Component Partition, `S(F)`, `V_G(F)`, and Tree Edge-Deletion Bijection -/

section ComponentInvariants
variable {V R : Type*}

/-- The finite set of vertices in the connected component of `u` in `H`. -/
noncomputable def componentFinset [Fintype V] (H : SimpleGraph V) (u : V) : Finset V := by
  classical exact Finset.univ.filter (H.Reachable u)

/-- Definitional expansion of `SimpleGraph.componentFinset`. -/
theorem componentFinset_def [Fintype V] (H : SimpleGraph V) (u : V)
    [DecidablePred (H.Reachable u)] :
    componentFinset H u = Finset.univ.filter (H.Reachable u) := by
  classical ext v; simp [componentFinset]

@[simp, grind =] theorem mem_componentFinset [Fintype V] (H : SimpleGraph V) (u v : V) :
    v ∈ componentFinset H u ↔ H.Reachable u v := by
  classical simp [componentFinset]

theorem self_mem_componentFinset [Fintype V] (H : SimpleGraph V) (u : V) :
    u ∈ componentFinset H u :=
  (mem_componentFinset H u u).mpr Reachable.rfl

/-- Two vertices determine the same `componentFinset` iff they are reachable from each other. -/
theorem componentFinset_eq_iff [Fintype V] (H : SimpleGraph V) (u v : V) :
    componentFinset H u = componentFinset H v ↔ H.Reachable u v := by
  refine ⟨fun h ↦ ((mem_componentFinset H v u).mp (h ▸ self_mem_componentFinset H u)).symm,
    fun h ↦ by ext w; simp only [mem_componentFinset]; exact ⟨(h.symm.trans ·), (h.trans ·)⟩⟩

/-- Set coercion of `componentFinset H u` equals `(H.connectedComponentMk u).supp`. -/
theorem coe_componentFinset [Fintype V] (H : SimpleGraph V) (u : V) :
    (componentFinset H u : Set V) = (H.connectedComponentMk u).supp := by
  ext v; simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]

private lemma two_connectedComponent_eq_pair {H : SimpleGraph V}
    (hcard : Nat.card H.ConnectedComponent = 2) {x y : V} (hxy : ¬H.Reachable x y)
    [Fintype H.ConnectedComponent] [DecidableEq H.ConnectedComponent] :
    ({H.connectedComponentMk x, H.connectedComponentMk y} : Finset H.ConnectedComponent) =
      Finset.univ := by
  have hne : H.connectedComponentMk x ≠ H.connectedComponentMk y := by
    simpa [ConnectedComponent.eq] using hxy
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_pair hne, Fintype.card_eq_nat_card, hcard]

private lemma exists_not_reachable_of_two_connectedComponent {H : SimpleGraph V}
    (hcard : Nat.card H.ConnectedComponent = 2) (u : V) :
    ∃ v : V, ¬H.Reachable u v := by
  by_contra h
  push Not at h
  have hconn : H.Connected :=
    { preconnected := fun a b ↦ (h a).symm.trans (h b), nonempty := ⟨u⟩ }
  have h1 := card_connectedComponent_eq_one_iff.mpr hconn
  omega

/-- For a spanning 2-forest `F`, if `x` and `y` lie in distinct components, then the complement
of `componentFinset x` equals `componentFinset y`. -/
theorem componentFinset_compl_of_not_reachable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : SpanningTwoForest G) {x y : V} (hxy : ¬F.toSimpleGraph.Reachable x y) :
    (componentFinset F.toSimpleGraph x)ᶜ = componentFinset F.toSimpleGraph y := by
  classical
  let _ := Fintype.ofFinite F.toSimpleGraph.ConnectedComponent
  have huniv := two_connectedComponent_eq_pair F.card_connectedComponent hxy
  ext z
  rw [Finset.mem_compl, mem_componentFinset, mem_componentFinset]
  have hz : F.toSimpleGraph.connectedComponentMk z ∈
      ({F.toSimpleGraph.connectedComponentMk x,
        F.toSimpleGraph.connectedComponentMk y} :
        Finset F.toSimpleGraph.ConnectedComponent) := huniv ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton, ConnectedComponent.eq,
    reachable_comm (u := z)] at hz
  exact ⟨fun hnx ↦ hz.resolve_left hnx, fun hyz hxz ↦ hxy (hxz.trans hyz.symm)⟩

/-- Component-size product `S(F) = |T₁| · |T₂|` of a spanning 2-forest `F`, defined canonically
as a product over `F.toSimpleGraph.ConnectedComponent`. -/
noncomputable def componentSizeProd [Fintype V] {G : SimpleGraph V} (F : SpanningTwoForest G) :
    ℕ :=
  let _ := Fintype.ofFinite F.toSimpleGraph.ConnectedComponent
  ∏ c : F.toSimpleGraph.ConnectedComponent, Nat.card c.supp

/-- Definitional expansion of `SimpleGraph.componentSizeProd`. -/
theorem componentSizeProd_def [Fintype V] {G : SimpleGraph V} (F : SpanningTwoForest G)
    [Fintype F.toSimpleGraph.ConnectedComponent] :
    componentSizeProd F = ∏ c : F.toSimpleGraph.ConnectedComponent, Nat.card c.supp := by
  dsimp only [componentSizeProd]; convert rfl

/-- Component-pair evaluation of `S(F)` relative to any base vertex `u : V`. -/
theorem componentSizeProd_eq_card_mul_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : SpanningTwoForest G) (u : V) :
    componentSizeProd F =
      (componentFinset F.toSimpleGraph u).card * (componentFinset F.toSimpleGraph u)ᶜ.card := by
  classical
  let _ := Fintype.ofFinite F.toSimpleGraph.ConnectedComponent
  obtain ⟨v, huv⟩ := exists_not_reachable_of_two_connectedComponent F.card_connectedComponent u
  have huniv := two_connectedComponent_eq_pair F.card_connectedComponent huv
  have hne : F.toSimpleGraph.connectedComponentMk u ≠ F.toSimpleGraph.connectedComponentMk v := by
    simpa [ConnectedComponent.eq] using huv
  rw [componentSizeProd_def, ← huniv, Finset.prod_pair hne]
  have hcard : ∀ w : V,
      Nat.card (F.toSimpleGraph.connectedComponentMk w).supp =
        (componentFinset F.toSimpleGraph w).card := fun w ↦ by
    rw [← coe_componentFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard u, hcard v, componentFinset_compl_of_not_reachable F huv]

/-- Every spanning 2-forest has strictly positive component-size product `S(F) > 0`. -/
theorem componentSizeProd_pos [Fintype V] {G : SimpleGraph V} (F : SpanningTwoForest G) :
    0 < componentSizeProd F := by
  classical
  let _ := Fintype.ofFinite F.toSimpleGraph.ConnectedComponent
  rw [componentSizeProd_def]
  refine Finset.prod_pos fun c _ ↦ ?_
  have := c.nonempty_supp.to_subtype
  have : Finite c.supp := Set.toFinite c.supp
  exact Nat.card_pos

/-- Component-volume product `V_G(F) = vol_G(T₁) · vol_G(T₂)` of a spanning 2-forest `F` in `G`,
defined canonically over `F.toSimpleGraph.ConnectedComponent`. -/
noncomputable def componentVolumeProd [Fintype V] [CommSemiring R] (G : SimpleGraph V)
    (ω : Sym2 V → R) (F : SpanningTwoForest G) : R := by
  classical
  let _ := Fintype.ofFinite F.toSimpleGraph.ConnectedComponent
  exact ∏ c : F.toSimpleGraph.ConnectedComponent,
    edgeWeightVolume G ω (Finset.univ.filter fun v ↦ F.toSimpleGraph.connectedComponentMk v = c)

/-- Definitional expansion of `SimpleGraph.componentVolumeProd`. -/
theorem componentVolumeProd_def [Fintype V] [CommSemiring R] (G : SimpleGraph V) (ω : Sym2 V → R)
    (F : SpanningTwoForest G) [Fintype F.toSimpleGraph.ConnectedComponent]
    [DecidableEq F.toSimpleGraph.ConnectedComponent] :
    componentVolumeProd G ω F = ∏ c : F.toSimpleGraph.ConnectedComponent,
      edgeWeightVolume G ω
        (Finset.univ.filter fun v ↦ F.toSimpleGraph.connectedComponentMk v = c) := by
  classical
  dsimp only [componentVolumeProd]
  refine Finset.prod_congr (by ext; simp) fun c _ ↦ ?_
  congr 1; ext v; simp

/-- Component-pair evaluation of `V_G(F)` relative to any base vertex `u : V`. -/
theorem componentVolumeProd_eq_volume_mul_compl [Fintype V] [DecidableEq V] [CommSemiring R]
    (G : SimpleGraph V) (ω : Sym2 V → R) (F : SpanningTwoForest G) (u : V) :
    componentVolumeProd G ω F =
      edgeWeightVolume G ω (componentFinset F.toSimpleGraph u) *
        edgeWeightVolume G ω (componentFinset F.toSimpleGraph u)ᶜ := by
  classical
  let _ := Fintype.ofFinite F.toSimpleGraph.ConnectedComponent
  obtain ⟨v, huv⟩ := exists_not_reachable_of_two_connectedComponent F.card_connectedComponent u
  have huniv := two_connectedComponent_eq_pair F.card_connectedComponent huv
  have hne : F.toSimpleGraph.connectedComponentMk u ≠ F.toSimpleGraph.connectedComponentMk v := by
    simpa [ConnectedComponent.eq] using huv
  rw [componentVolumeProd_def, ← huniv, Finset.prod_pair hne]
  have hfilt : ∀ w : V,
      (Finset.univ.filter fun z ↦
        F.toSimpleGraph.connectedComponentMk z = F.toSimpleGraph.connectedComponentMk w) =
      componentFinset F.toSimpleGraph w := fun w ↦ by
    ext z; simp [ConnectedComponent.eq, reachable_comm]
  rw [hfilt u, hfilt v, componentFinset_compl_of_not_reachable F huv]

/-- Nonnegativity of `componentVolumeProd G ω F` when `0 ≤ ω e` on `G.edgeSet`. -/
theorem componentVolumeProd_nonneg [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} {ω : Sym2 V → R} (hω : ∀ e ∈ G.edgeSet, 0 ≤ ω e)
    (F : SpanningTwoForest G) : 0 ≤ componentVolumeProd G ω F := by
  classical
  obtain ⟨u⟩ := F.nonempty
  rw [componentVolumeProd_eq_volume_mul_compl G ω F u]
  exact mul_nonneg (edgeWeightVolume_nonneg hω _) (edgeWeightVolume_nonneg hω _)

/-- Strict positivity of `componentVolumeProd G ω F` when `G` is connected and `0 < ω e` on
`G.edgeSet`. -/
theorem componentVolumeProd_pos [Fintype V] [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {G : SimpleGraph V} (hG : G.Connected)
    {ω : Sym2 V → R} (hω : ∀ e ∈ G.edgeSet, 0 < ω e) (F : SpanningTwoForest G) :
    0 < componentVolumeProd G ω F := by
  classical
  have := F.nontrivial
  obtain ⟨u⟩ := F.nonempty
  obtain ⟨v, huv⟩ := exists_not_reachable_of_two_connectedComponent F.card_connectedComponent u
  rw [componentVolumeProd_eq_volume_mul_compl G ω F u,
    componentFinset_compl_of_not_reachable F huv]
  have hpos : ∀ w : V, 0 < edgeWeightVolume G ω (componentFinset F.toSimpleGraph w) := fun w ↦ by
    rw [edgeWeightVolume_def]
    exact Finset.sum_pos (fun z _ ↦ edgeWeightDegree_pos hG hω z) ⟨w, self_mem_componentFinset _ w⟩
  exact mul_pos (hpos u) (hpos v)

end ComponentInvariants

/-! ### 4. Tree Edge-Deletion Bijection (`prop:kemeny-two-forest-counting`) -/

section TreeDeletionBijection
variable {V : Type*}

private lemma reachable_deleteEdges_or_of_connected {T : SimpleGraph V} (hT : T.Connected)
    (x y z : V) :
    (T.deleteEdges {s(x, y)}).Reachable x z ∨ (T.deleteEdges {s(x, y)}).Reachable y z := by
  obtain ⟨p⟩ := hT x z
  suffices key : ∀ {a b : V}, T.Walk a b →
      ((T.deleteEdges {s(x, y)}).Reachable x a ∨ (T.deleteEdges {s(x, y)}).Reachable y a) →
      ((T.deleteEdges {s(x, y)}).Reachable x b ∨ (T.deleteEdges {s(x, y)}).Reachable y b) from
    key p (Or.inl Reachable.rfl)
  intro a b q
  induction q with
  | nil => exact id
  | @cons a c b hac _ ih =>
    intro ha; apply ih
    by_cases he : s(a, c) = s(x, y)
    · rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr Reachable.rfl
      · exact Or.inl Reachable.rfl
    · have hadj : (T.deleteEdges {s(x, y)}).Adj a c := deleteEdges_adj.mpr ⟨hac, he⟩
      exact ha.imp (fun hx ↦ hx.trans hadj.reachable) (fun hy ↦ hy.trans hadj.reachable)

/-- Deleting any edge `e ∈ T.edgeSet` from a tree `T` leaves exactly `2` connected components. -/
theorem IsTree.card_connectedComponent_deleteEdge {T : SimpleGraph V} (hT : T.IsTree)
    {e : Sym2 V} (he : e ∈ T.edgeSet) :
    Nat.card (T.deleteEdges {e}).ConnectedComponent = 2 := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    have hnot : ¬(T.deleteEdges {s(x, y)}).Reachable x y :=
      isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hT.isAcyclic he)
    let H := T.deleteEdges {s(x, y)}
    have hnyx : H.connectedComponentMk y ≠ H.connectedComponentMk x := by
      simpa [ConnectedComponent.eq, reachable_comm] using hnot
    let φ : H.ConnectedComponent ≃ Bool :=
      { toFun := fun c ↦ if c = H.connectedComponentMk x then true else false
        invFun := fun b ↦ if b then H.connectedComponentMk x else H.connectedComponentMk y
        left_inv := fun c ↦ c.ind fun z ↦ by
          dsimp only
          rcases reachable_deleteEdges_or_of_connected hT.connected x y z with hxz | hyz
          · have hmk : H.connectedComponentMk z = H.connectedComponentMk x :=
              ConnectedComponent.sound hxz.symm
            rw [hmk]; simp
          · have hmk : H.connectedComponentMk z = H.connectedComponentMk y :=
              ConnectedComponent.sound hyz.symm
            rw [hmk]; simp [hnyx]
        right_inv := fun b ↦ by cases b <;> simp [hnyx] }
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Deleting any edge `e ∈ T.edgeSet` from a tree `T` produces a spanning 2-forest of `T`. -/
def IsTree.deleteEdgeSpanningTwoForest {T : SimpleGraph V} (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : SpanningTwoForest T where
  toSimpleGraph := T.deleteEdges {e}
  le := deleteEdges_le _
  isAcyclic := hT.isAcyclic.anti (deleteEdges_le _)
  card_connectedComponent := IsTree.card_connectedComponent_deleteEdge hT he

@[simp, grind =] theorem IsTree.deleteEdgeSpanningTwoForest_toSimpleGraph {T : SimpleGraph V}
    (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    (IsTree.deleteEdgeSpanningTwoForest hT he).toSimpleGraph = T.deleteEdges {e} := by rfl

@[simp, grind =] theorem componentFinset_deleteEdges [Fintype V] (T : SimpleGraph V) (x y : V) :
    componentFinset (T.deleteEdges {s(x, y)}) x = T.edgeSide x y := by
  ext z; simp [mem_componentFinset, mem_edgeSide]

theorem IsTree.componentFinset_deleteEdgeSpanningTwoForest [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {x y : V} (he : s(x, y) ∈ T.edgeSet) :
    componentFinset (IsTree.deleteEdgeSpanningTwoForest hT he).toSimpleGraph x =
      T.edgeSide x y := by
  simp

@[simp] theorem IsTree.componentSizeProd_deleteEdgeSpanningTwoForest [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {x y : V} (he : s(x, y) ∈ T.edgeSet) :
    componentSizeProd (IsTree.deleteEdgeSpanningTwoForest hT he) =
      (T.edgeSide x y).card * (T.edgeSide y x).card := by
  classical
  have hbr : T.IsBridge s(x, y) := isAcyclic_iff_forall_isBridge.mp hT.isAcyclic he
  rw [componentSizeProd_eq_card_mul_compl _ x,
    IsTree.componentFinset_deleteEdgeSpanningTwoForest hT he,
    hbr.compl_edgeSide hT.connected.preconnected]

@[simp] theorem IsTree.componentVolumeProd_deleteEdgeSpanningTwoForest [Fintype V]
    {R : Type*} [CommSemiring R] (ω : Sym2 V → R) {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (he : s(x, y) ∈ T.edgeSet) :
    componentVolumeProd T ω (IsTree.deleteEdgeSpanningTwoForest hT he) =
      edgeWeightVolume T ω (T.edgeSide x y) * edgeWeightVolume T ω (T.edgeSide y x) := by
  classical
  have hbr : T.IsBridge s(x, y) := isAcyclic_iff_forall_isBridge.mp hT.isAcyclic he
  rw [componentVolumeProd_eq_volume_mul_compl T ω _ x,
    IsTree.componentFinset_deleteEdgeSpanningTwoForest hT he,
    hbr.compl_edgeSide hT.connected.preconnected]

/-- Every spanning 2-forest `F` of a finite tree `T` omits a unique edge of `T`. -/
theorem IsTree.existsUnique_sdiff_edge [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (F : SpanningTwoForest T) :
    ∃! e : Sym2 V, e ∈ T.edgeSet ∧ e ∉ F.toSimpleGraph.edgeSet := by
  classical
  have := Fintype.ofFinite V
  have hsub : F.toSimpleGraph.edgeSet.toFinset ⊆ T.edgeSet.toFinset := fun e he ↦
    Set.mem_toFinset.mpr (edgeSet_mono F.le (Set.mem_toFinset.mp he))
  have hcardF := F.card_edgeSet_toFinset
  have hcardT : T.edgeSet.toFinset.card + 1 = Fintype.card V := by
    simpa [edgeFinset] using hT.card_edgeFinset
  have hdiff : (T.edgeSet.toFinset \ F.toSimpleGraph.edgeSet.toFinset).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card hsub; omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff
  refine ⟨e, ?_, fun e' he' ↦ ?_⟩
  · have hm : e ∈ T.edgeSet.toFinset \ F.toSimpleGraph.edgeSet.toFinset := by
      rw [he]; exact Finset.mem_singleton_self e
    simpa using hm
  · have hm : e' ∈ T.edgeSet.toFinset \ F.toSimpleGraph.edgeSet.toFinset := by simpa using he'
    rw [he, Finset.mem_singleton] at hm; exact hm

/-- **Tree edge-deletion bijection**: for a finite tree `T`, edge deletion `e ↦ T \ {e}` is a
bijection from `{e : Sym2 V // e ∈ T.edgeSet}` onto `(SpanningTwoForest T)`. -/
noncomputable def IsTree.edgeEquivSpanningTwoForest [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : {e : Sym2 V // e ∈ T.edgeSet} ≃ (SpanningTwoForest T) where
  toFun e := IsTree.deleteEdgeSpanningTwoForest hT e.2
  invFun F :=
    let h := IsTree.existsUnique_sdiff_edge hT F
    ⟨h.choose, h.choose_spec.1.1⟩
  left_inv e := by
    apply Subtype.ext
    have h := IsTree.existsUnique_sdiff_edge hT (IsTree.deleteEdgeSpanningTwoForest hT e.2)
    refine h.unique h.choose_spec.1 ⟨e.2, ?_⟩
    simp [edgeSet_deleteEdges]
  right_inv F := by
    apply SpanningTwoForest.ext; apply edgeSet_injective
    have h := IsTree.existsUnique_sdiff_edge hT F
    rw [IsTree.deleteEdgeSpanningTwoForest_toSimpleGraph, edgeSet_deleteEdges]
    ext e'
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨heT, hne⟩ ↦ by_contra fun hnot ↦ hne (h.unique ⟨heT, hnot⟩ h.choose_spec.1),
      fun heF ↦ ⟨edgeSet_mono F.le heF, fun heq ↦ h.choose_spec.1.2 (heq ▸ heF)⟩⟩

/-- Characterization of `IsTree.edgeEquivSpanningTwoForest` via `deleteEdgeSpanningTwoForest`. -/
theorem IsTree.edgeEquivSpanningTwoForest_eq [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (e : {e : Sym2 V // e ∈ T.edgeSet}) :
    IsTree.edgeEquivSpanningTwoForest hT e = IsTree.deleteEdgeSpanningTwoForest hT e.2 := by rfl

@[simp] theorem IsTree.edgeEquivSpanningTwoForest_apply [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (e : {e : Sym2 V // e ∈ T.edgeSet}) :
    (IsTree.edgeEquivSpanningTwoForest hT e).toSimpleGraph = T.deleteEdges {e.1} := by rfl

@[simp] theorem IsTree.componentSizeProd_edgeEquivSpanningTwoForest [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {x y : V} (he : s(x, y) ∈ T.edgeSet) :
    componentSizeProd (IsTree.edgeEquivSpanningTwoForest hT ⟨s(x, y), he⟩) =
      (T.edgeSide x y).card * (T.edgeSide y x).card := by
  rw [IsTree.edgeEquivSpanningTwoForest_eq]
  exact IsTree.componentSizeProd_deleteEdgeSpanningTwoForest hT he

@[simp] theorem IsTree.componentVolumeProd_edgeEquivSpanningTwoForest [Fintype V]
    {R : Type*} [CommSemiring R] (ω : Sym2 V → R) {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (he : s(x, y) ∈ T.edgeSet) :
    componentVolumeProd T ω (IsTree.edgeEquivSpanningTwoForest hT ⟨s(x, y), he⟩) =
      edgeWeightVolume T ω (T.edgeSide x y) * edgeWeightVolume T ω (T.edgeSide y x) := by
  rw [IsTree.edgeEquivSpanningTwoForest_eq]
  exact IsTree.componentVolumeProd_deleteEdgeSpanningTwoForest ω hT he

/-- Characterization of the inverse `(IsTree.edgeEquivSpanningTwoForest hT).symm F`: deleting that
unique edge from `T` recovers `F.toSimpleGraph`. -/
theorem IsTree.deleteEdges_edgeEquivSpanningTwoForest_symm [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (F : SpanningTwoForest T) :
    T.deleteEdges {((IsTree.edgeEquivSpanningTwoForest hT).symm F).1} = F.toSimpleGraph :=
  (IsTree.edgeEquivSpanningTwoForest_apply hT _).symm.trans
    (congrArg SpanningTwoForest.toSimpleGraph
      ((IsTree.edgeEquivSpanningTwoForest hT).apply_symm_apply F))

end TreeDeletionBijection

/-! ### 5. Grounded Laplacian Determinant and Chaiken–Abdesselam Two-Forest Identity -/

section GroundedLaplacian
variable {V R : Type*}

private lemma sym2Weight_mk_eq_self (ω : Sym2 V → R) :
    sym2Weight (fun i j : V ↦ ω s(i, j)) = ω := by
  funext e
  induction e using Sym2.ind with
  | _ i j => exact sym2Weight_mk_of_symm (fun a b ↦ congrArg ω Sym2.eq_swap) i j

private def extendAtTwoRoots (y v : V) (F : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some z => z = y ∨ z = v
    | some z, none => z = y ∨ z = v
    | some a', some b' => F.Adj a' b'
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a ↦ by cases a with | none => exact id | some a' => exact F.loopless.irrefl a'⟩

private lemma extendAtTwoRoots_le_coneGraph {G F : SimpleGraph V} (hFG : F ≤ G) (y v : V) :
    extendAtTwoRoots y v F ≤ coneGraph G := by
  intro a b h
  cases a <;> cases b <;> first | exact h | exact trivial | exact hFG h

private lemma not_mem_image_some_apex (E : Set (Sym2 V)) (z : V) :
    s(some z, (none : Option V)) ∉ Sym2.map Option.some '' E := by
  rintro ⟨e, _, he⟩
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h

private lemma edgeSet_extendAtTwoRoots {y v : V} {F : SimpleGraph V} :
    (extendAtTwoRoots y v F).edgeSet =
      Sym2.map Option.some '' F.edgeSet ∪
        {s(some y, (none : Option V)), s(some v, (none : Option V))} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · intro h
      cases a <;> cases b
      · exact False.elim h
      · rcases h with rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr Sym2.eq_swap)
      · rcases h with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨s(_, _), h, rfl⟩
    · rintro (⟨e', he', he⟩ | h | h)
      · induction e' using Sym2.ind with
        | _ p q => rw [Sym2.map_mk] at he; rw [← he]; exact he'
      · rw [h, mem_edgeSet]; exact Or.inl rfl
      · rw [Set.mem_singleton_iff.mp h, mem_edgeSet]; exact Or.inr rfl

private lemma isTree_extendAtTwoRoots [Finite V] {G : SimpleGraph V} (F : SpanningTwoForest G)
    {y v : V} (hyv : ¬F.toSimpleGraph.Reachable y v) :
    (extendAtTwoRoots y v F.toSimpleGraph).IsTree := by
  classical
  have := Fintype.ofFinite V
  let K := extendAtTwoRoots y v F.toSimpleGraph
  have hne_yv : y ≠ v := fun h ↦ hyv (h ▸ Reachable.rfl)
  have hconn : K.Connected := by
    have : Nonempty (Option V) := ⟨none⟩
    refine ⟨fun a b ↦ ?_⟩
    have hto : ∀ w : Option V, K.Reachable none w := fun w ↦ by
      cases w with
      | none => exact Reachable.rfl
      | some z =>
        let _ := Fintype.ofFinite F.toSimpleGraph.ConnectedComponent
        have huniv := two_connectedComponent_eq_pair F.card_connectedComponent hyv
        have hz : F.toSimpleGraph.connectedComponentMk z ∈
            ({F.toSimpleGraph.connectedComponentMk y,
              F.toSimpleGraph.connectedComponentMk v} :
              Finset F.toSimpleGraph.ConnectedComponent) := huniv ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton, ConnectedComponent.eq,
          reachable_comm (u := z)] at hz
        have hlift : ∀ {p q : V}, F.toSimpleGraph.Reachable p q →
            K.Reachable (some p) (some q) := fun ⟨w⟩ ↦ ⟨w.map ⟨Option.some, fun h ↦ h⟩⟩
        rcases hz with hyz | hvz
        · exact (Adj.reachable (show K.Adj none (some y) from Or.inl rfl)).trans (hlift hyz)
        · exact (Adj.reachable (show K.Adj none (some v) from Or.inr rfl)).trans (hlift hvz)
    exact (hto a).symm.trans (hto b)
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hdisj : Disjoint (Sym2.map Option.some '' F.toSimpleGraph.edgeSet)
      ({s(some y, (none : Option V)), s(some v, (none : Option V))} : Set (Sym2 (Option V))) := by
    rw [Set.disjoint_left]
    rintro _ h (rfl | rfl)
    · exact not_mem_image_some_apex _ y h
    · exact not_mem_image_some_apex _ v h
  have hne_pair : s(some y, (none : Option V)) ≠ s(some v, (none : Option V)) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_yv (Option.some.inj h1)
    · cases h1
  have hcardK : K.edgeSet.ncard = F.toSimpleGraph.edgeSet.ncard + 2 := by
    rw [edgeSet_extendAtTwoRoots, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective V)),
      Set.ncard_pair hne_pair]
  have hcardF := F.ncard_edgeSet_add_two
  rw [Nat.card_coe_set_eq]
  change K.edgeSet.ncard + 1 = Nat.card (Option V)
  rw [hcardK, Nat.card_eq_fintype_card, Fintype.card_option]
  omega

private lemma card_connectedComponent_coneForest_two_roots {G : SimpleGraph V}
    (T : (coneGraph G).SpanningTree) {y v : V} (hyv : y ≠ v) (hroots : coneRootSet T = {y, v}) :
    Nat.card (coneForest T).ConnectedComponent = 2 := by
  classical
  have hnyv : (coneForest T).connectedComponentMk v ≠ (coneForest T).connectedComponentMk y := by
    intro heq
    have hr : coneRoot T v = y :=
      (coneRoot_eq_iff T).mpr ⟨hroots ▸ Set.mem_insert y {v}, ConnectedComponent.exact heq⟩
    have hr' : coneRoot T v = v :=
      coneRoot_eq_self_of_mem (hroots ▸ Set.mem_insert_of_mem y rfl)
    exact hyv (hr.symm.trans hr')
  let φ : (coneForest T).ConnectedComponent ≃ Bool :=
    { toFun := fun c ↦ if c = (coneForest T).connectedComponentMk y then true else false
      invFun := fun b ↦
        if b then (coneForest T).connectedComponentMk y else (coneForest T).connectedComponentMk v
      left_inv := fun c ↦ c.ind fun z ↦ by
        have hz : coneRoot T z ∈ coneRootSet T := coneRoot_mem_coneRootSet T z
        rw [hroots, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hr | hr
        · have hmk : (coneForest T).connectedComponentMk z =
              (coneForest T).connectedComponentMk y :=
            ConnectedComponent.sound (hr ▸ reachable_coneRoot T z)
          rw [hmk]; simp
        · have hmk : (coneForest T).connectedComponentMk z =
              (coneForest T).connectedComponentMk v :=
            ConnectedComponent.sound (hr ▸ reachable_coneRoot T z)
          rw [hmk]; simp [hnyv]
      right_inv := fun b ↦ by cases b <;> simp [hnyv] }
  rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_bool]

variable [Fintype V] [DecidableEq V] [CommRing R]

/-- Weighted combinatorial Laplacian `L_{G, w} : Matrix V V R` of `G : SimpleGraph V` with
edge-weight matrix `w : V → V → R` (non-colliding definition over `[CommRing R]`). -/
noncomputable def weightLapMatrix (G : SimpleGraph V) (w : V → V → R) : Matrix V V R := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then ∑ k : V, if G.Adj k i then w k i else 0
    else if G.Adj i j then -w i j else 0

/-- Definitional formula for `SimpleGraph.weightLapMatrix`. -/
theorem weightLapMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → R) :
    weightLapMatrix G w = Matrix.of fun i j ↦
      if i = j then ∑ k : V, if G.Adj k i then w k i else 0
      else if G.Adj i j then -w i j else 0 := by
  ext i j
  simp only [weightLapMatrix, Matrix.of_apply]
  by_cases h : i = j
  · subst h; simp only [ite_true]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
  · simp only [h, ite_false]; split_ifs <;> rfl

@[simp, grind =] theorem weightLapMatrix_apply_same (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → R) (i : V) :
    weightLapMatrix G w i i = ∑ k : V, if G.Adj k i then w k i else 0 := by
  rw [weightLapMatrix_def]; simp

/-- Off-diagonal entry of `weightLapMatrix G w` with explicit decidable adjacency. -/
theorem weightLapMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → R) {i j : V} (hij : i ≠ j) :
    weightLapMatrix G w i j = if G.Adj i j then -w i j else 0 := by
  rw [weightLapMatrix_def]; simp [hij]

/-- Entry of `weightLapMatrix G w` at an adjacent pair `(i, j)`. -/
theorem weightLapMatrix_apply_of_adj (G : SimpleGraph V) (w : V → V → R) {i j : V}
    (h : G.Adj i j) : weightLapMatrix G w i j = -w i j := by
  classical rw [weightLapMatrix_apply_of_ne G w h.ne]; simp [h]

/-- Entry of `weightLapMatrix G w` at a non-adjacent distinct pair `(i, j)`. -/
theorem weightLapMatrix_apply_of_not_adj (G : SimpleGraph V) (w : V → V → R) {i j : V}
    (hij : i ≠ j) (h : ¬G.Adj i j) : weightLapMatrix G w i j = 0 := by
  classical rw [weightLapMatrix_apply_of_ne G w hij]; simp [h]

private lemma weightLapMatrix_eq_laplacianWeightedLapMatrix (G : SimpleGraph V) (w : V → V → R) :
    weightLapMatrix G w = weightedLapMatrix G w := by
  classical rw [weightLapMatrix_def, weightedLapMatrix_def]

/-- `weightLapMatrix G w` is symmetric whenever `w` is symmetric. -/
theorem isSymm_weightLapMatrix (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) : (weightLapMatrix G w).IsSymm := by
  rw [weightLapMatrix_eq_laplacianWeightedLapMatrix]
  exact isSymm_weightedLapMatrix G hw

/-- Every column of `weightLapMatrix G w` sums to `0`. -/
theorem sum_col_weightLapMatrix_eq_zero (G : SimpleGraph V) (w : V → V → R) (j : V) :
    ∑ i : V, weightLapMatrix G w i j = 0 := by
  rw [weightLapMatrix_eq_laplacianWeightedLapMatrix]
  exact sum_col_weightedLapMatrix_eq_zero G w j

/-- Every row of `weightLapMatrix G w` sums to `0` when `w` is symmetric. -/
theorem sum_row_weightLapMatrix_eq_zero (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (i : V) : ∑ j : V, weightLapMatrix G w i j = 0 := by
  rw [weightLapMatrix_eq_laplacianWeightedLapMatrix]
  exact sum_row_weightedLapMatrix_eq_zero G hw i

/-- Constant vectors lie in the kernel of `weightLapMatrix G w` when `w` is symmetric. -/
theorem weightLapMatrix_mulVec_const (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (c : R) :
    (weightLapMatrix G w).mulVec (fun _ ↦ c) = 0 := by
  funext i
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_row_weightLapMatrix_eq_zero G hw i,
    zero_mul, Pi.zero_apply]

/-- Rank-one single-vertex grounded Laplacian `M_v := L_{G, w} + e_v e_vᵀ`. -/
noncomputable def vertexGroundedLapMatrix (G : SimpleGraph V) (w : V → V → R) (v : V) :
    Matrix V V R :=
  weightLapMatrix G w + Matrix.diagonal (Pi.single v (1 : R))

/-- Definitional expansion of `PaperLib.SimpleGraph.vertexGroundedLapMatrix`. -/
theorem vertexGroundedLapMatrix_def (G : SimpleGraph V) (w : V → V → R) (v : V) :
    vertexGroundedLapMatrix G w v =
      weightLapMatrix G w + Matrix.diagonal (Pi.single v (1 : R)) := by rfl

@[simp, grind =] theorem vertexGroundedLapMatrix_apply_same_eq (G : SimpleGraph V)
    (w : V → V → R) (v i : V) :
    vertexGroundedLapMatrix G w v i i =
      weightLapMatrix G w i i + (Pi.single v (1 : R) : V → R) i := by
  simp [vertexGroundedLapMatrix_def]

/-- Diagonal entry of `vertexGroundedLapMatrix G w v` with explicit decidable adjacency. -/
theorem vertexGroundedLapMatrix_apply_same (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → R) (v i : V) :
    vertexGroundedLapMatrix G w v i i =
      (∑ k : V, if G.Adj k i then w k i else 0) + (if i = v then 1 else 0) := by
  rw [vertexGroundedLapMatrix_apply_same_eq, weightLapMatrix_apply_same, Pi.single_apply]

/-- Off-diagonal entry of `vertexGroundedLapMatrix G w v` coincides with `weightLapMatrix G w`. -/
theorem vertexGroundedLapMatrix_apply_of_ne (G : SimpleGraph V) (w : V → V → R) (v : V)
    {i j : V} (hij : i ≠ j) :
    vertexGroundedLapMatrix G w v i j = weightLapMatrix G w i j := by
  simp [vertexGroundedLapMatrix_def, Matrix.diagonal_apply_ne _ hij]

private lemma vertexGroundedLapMatrix_eq_groundedLapMatrix (G : SimpleGraph V) (w : V → V → R)
    (v : V) : vertexGroundedLapMatrix G w v = groundedLapMatrix G w (Pi.single v (1 : R)) := by
  rw [vertexGroundedLapMatrix_def, groundedLapMatrix_def,
    weightLapMatrix_eq_laplacianWeightedLapMatrix]

/-- `vertexGroundedLapMatrix G w v` is symmetric whenever `w` is symmetric. -/
theorem isSymm_vertexGroundedLapMatrix (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (v : V) : (vertexGroundedLapMatrix G w v).IsSymm :=
  (isSymm_weightLapMatrix G hw).add (Matrix.isSymm_diagonal _)

/-- Multiplying `M_v = L_{G, w} + e_v e_vᵀ` by the all-ones vector yields `e_v`. -/
theorem vertexGroundedLapMatrix_mulVec_const_one (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (v : V) :
    (vertexGroundedLapMatrix G w v).mulVec (fun _ ↦ 1) = Pi.single v (1 : R) := by
  rw [vertexGroundedLapMatrix_def, Matrix.add_mulVec, weightLapMatrix_mulVec_const G hw 1, zero_add]
  ext i
  simp [Matrix.mulVec_diagonal]

/-- **Grounded Laplacian determinant formula**: for any finite graph `G` and symmetric weights
`w : V → V → R`, `det(L_{G, w} + e_v e_vᵀ) = τ(G, sym2Weight w)`. -/
theorem det_vertexGroundedLapMatrix (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (v : V) :
    (vertexGroundedLapMatrix G w v).det = spanningTreeSum G (sym2Weight w) := by
  classical
  rw [vertexGroundedLapMatrix_eq_groundedLapMatrix,
    det_groundedLapMatrix_eq_sum_spanningTree G hw (Pi.single v (1 : R))]
  have hfilter :
      (∑ T : (coneGraph G).SpanningTree,
        (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) *
          (∏ i ∈ coneRoots T, (Pi.single v (1 : R) : V → R) i)) =
      ∑ T ∈ Finset.univ.filter (fun T : (coneGraph G).SpanningTree ↦ coneRootSet T = {v}),
        ∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hne_roots : (coneRoots T).Nonempty := by
      have : Nonempty V := ⟨v⟩; exact coneRoots_nonempty T
    by_cases hroot : coneRootSet T = {v}
    · have hroots : coneRoots T = {v} := by
        ext i; rw [Finset.mem_singleton, mem_coneRoots, ← mem_coneRootSet, hroot,
          Set.mem_singleton_iff]
      simp [hroot, hroots]
    · have hex : ∃ i ∈ coneRoots T, i ≠ v := by
        by_contra hall; push Not at hall; apply hroot; ext i
        rw [mem_coneRootSet, ← mem_coneRoots, Set.mem_singleton_iff]
        refine ⟨fun hi ↦ hall i hi, fun hi ↦ ?_⟩
        obtain ⟨r, hr⟩ := hne_roots; rwa [hi, ← hall r hr]
      obtain ⟨i, hi, hiv⟩ := hex
      rw [Finset.prod_eq_zero hi (Pi.single_eq_of_ne hiv 1), mul_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hroot)]
  rw [hfilter, spanningTreeSum_def]
  refine Finset.sum_bij
    (fun T hT ↦ coneSingleRootEquivSpanningTree G v ⟨T, (Finset.mem_filter.mp hT).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val ((coneSingleRootEquivSpanningTree G v).injective heq))
    (fun F _ ↦ let T := (coneSingleRootEquivSpanningTree G v).symm F
      ⟨T.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩,
        (coneSingleRootEquivSpanningTree G v).apply_symm_apply F⟩)
    (fun T _ ↦ by
      rw [coneSingleRootEquivSpanningTree_apply, subgraphWeight_def,
        edgeFinsetClassical_eq_edgeFinset]
      rfl)

/-- **Grounded Laplacian determinant formula (`Sym2` weight form)**: for any finite graph `G`
and edge weights `ω : Sym2 V → R`, `det(L_{G, ω} + e_v e_vᵀ) = τ(G, ω)`. -/
theorem det_vertexGroundedLapMatrix_sym2 (G : SimpleGraph V) (ω : Sym2 V → R) (v : V) :
    (vertexGroundedLapMatrix G (fun i j ↦ ω s(i, j)) v).det = spanningTreeSum G ω := by
  rw [det_vertexGroundedLapMatrix G (fun _ _ ↦ congrArg ω Sym2.eq_swap) v, sym2Weight_mk_eq_self]

private lemma coneRoots_erase_prod_single {G : SimpleGraph V} (T : (coneGraph G).SpanningTree)
    (v y : V) (hy : y ∈ coneRoots T) (f : R) :
    (∏ j ∈ (coneRoots T).erase y, (Pi.single v (1 : R) : V → R) j) * f =
      (if coneRootSet T = {y} then f else 0) +
        (if v ≠ y ∧ coneRootSet T = {y, v} then f else 0) := by
  classical
  by_cases h1 : coneRootSet T = {y}
  · have hne : ¬(v ≠ y ∧ coneRootSet T = {y, v}) := fun ⟨hvy, h2⟩ ↦ by
      have hv_mem : v ∈ coneRootSet T := h2 ▸ Set.mem_insert_of_mem y rfl
      rw [h1, Set.mem_singleton_iff] at hv_mem; exact hvy hv_mem
    have hempty : (coneRoots T).erase y = ∅ := by
      rw [Finset.erase_eq_empty_iff]; right; ext j
      rw [Finset.mem_singleton, mem_coneRoots, ← mem_coneRootSet, h1, Set.mem_singleton_iff]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hempty]
    simp
  · by_cases h2 : v ≠ y ∧ coneRootSet T = {y, v}
    · have herase : (coneRoots T).erase y = {v} := by
        ext j
        rw [Finset.mem_erase, Finset.mem_singleton, mem_coneRoots, ← mem_coneRootSet, h2.2,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hjy, hj⟩ ↦ hj.resolve_left hjy, fun hj ↦ ?_⟩
        rw [hj]; exact ⟨h2.1, Or.inr rfl⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), herase]
      simp
    · have hex : ∃ j ∈ (coneRoots T).erase y, j ≠ v := by
        by_contra hall; push Not at hall
        by_cases hv_mem : v ∈ (coneRoots T).erase y
        · apply h2; refine ⟨(Finset.mem_erase.mp hv_mem).1, ?_⟩; ext j
          rw [mem_coneRootSet, ← mem_coneRoots, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · intro hj
            by_cases hjy : j = y
            · exact Or.inl hjy
            · exact Or.inr (hall j (Finset.mem_erase.mpr ⟨hjy, hj⟩))
          · rintro (rfl | rfl)
            · exact hy
            · exact Finset.mem_of_mem_erase hv_mem
        · apply h1; ext j; rw [mem_coneRootSet, ← mem_coneRoots, Set.mem_singleton_iff]
          refine ⟨fun hj ↦ by_contra fun hjy ↦ ?_, (· ▸ hy)⟩
          exact hv_mem (hall j (Finset.mem_erase.mpr ⟨hjy, hj⟩) ▸ Finset.mem_erase.mpr ⟨hjy, hj⟩)
      obtain ⟨j, hj, hjv⟩ := hex
      rw [Finset.prod_eq_zero hj (Pi.single_eq_of_ne hjv 1), zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]

/-- **Chaiken–Abdesselam single-cofactor two-forest identity (symmetric weight form)**:
for any finite simple graph `G`, symmetric weights `w : V → V → R`, and vertices `v, u, y : V`,
`adj(L_{G, w} + e_v e_vᵀ)_{u, y}` equals `τ(G, sym2Weight w)` plus the sum of
`subgraphWeight F.toSimpleGraph (sym2Weight w)` over spanning 2-forests `F` of `G` with
`u ~_F y ≁_F v`. -/
theorem adjugate_vertexGroundedLapMatrix_of_symm (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (v u y : V)
    [DecidablePred fun F : SpanningTwoForest G ↦
      F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v] :
    (vertexGroundedLapMatrix G w v).adjugate u y =
      spanningTreeSum G (sym2Weight w) +
        ∑ F : SpanningTwoForest G with
            (F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v),
          subgraphWeight F.toSimpleGraph (sym2Weight w) := by
  classical
  rw [vertexGroundedLapMatrix_eq_groundedLapMatrix,
    adjugate_groundedLapMatrix_eq_sum_forestConnectedRootTrees G hw (Pi.single v (1 : R)) u y]
  have hsplit :
      (∑ T ∈ forestConnectedRootTrees G u y,
        (∏ j ∈ (coneRoots T).erase y, (Pi.single v (1 : R) : V → R) j) *
          (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e)) =
      (∑ T ∈ (forestConnectedRootTrees G u y).filter (fun T ↦ coneRootSet T = {y}),
        ∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) +
      ∑ T ∈ (forestConnectedRootTrees G u y).filter (fun T ↦ v ≠ y ∧ coneRootSet T = {y, v}),
        ∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T hT ↦ coneRoots_erase_prod_single T v y
      ((mem_forestConnectedRootTrees G u y T).mp hT).1 _
  rw [hsplit]
  congr 1
  · rw [spanningTreeSum_def]
    refine Finset.sum_bij
      (fun T hT ↦ coneSingleRootEquivSpanningTree G y ⟨T, (Finset.mem_filter.mp hT).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val ((coneSingleRootEquivSpanningTree G y).injective heq))
      (fun F _ ↦ by
        let T := (coneSingleRootEquivSpanningTree G y).symm F
        refine ⟨T.1, Finset.mem_filter.mpr ⟨?_, T.2⟩,
          (coneSingleRootEquivSpanningTree G y).apply_symm_apply F⟩
        rw [mem_forestConnectedRootTrees_iff_coneRoot_eq]
        have hr := coneRoot_mem_coneRootSet T.1 u
        rwa [T.2, Set.mem_singleton_iff] at hr)
      (fun T _ ↦ by
        rw [coneSingleRootEquivSpanningTree_apply, subgraphWeight_def,
          edgeFinsetClassical_eq_edgeFinset]
        rfl)
  · have hcongr :
        (Finset.univ.filter fun F : SpanningTwoForest G ↦
            F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v) =
        Finset.univ.filter (fun F : SpanningTwoForest G ↦
            F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v) := by
      ext F; simp
    rw [hcongr]
    refine Finset.sum_bij
      (fun T hT ↦
        have hT' := Finset.mem_filter.mp hT
        { toSimpleGraph := coneForest T, le := coneForest_le T, isAcyclic := isAcyclic_coneForest T
          card_connectedComponent :=
            card_connectedComponent_coneForest_two_roots T hT'.2.1.symm hT'.2.2 })
      (fun T hT ↦ by
        have hT' := Finset.mem_filter.mp hT
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((mem_forestConnectedRootTrees G u y T).mp hT'.1).2, fun hreach ↦ ?_⟩
        have hr1 : coneRoot T v = y :=
          (coneRoot_eq_iff T).mpr ⟨hT'.2.2 ▸ Set.mem_insert y {v}, hreach.symm⟩
        have hr2 : coneRoot T v = v :=
          coneRoot_eq_self_of_mem (hT'.2.2 ▸ Set.mem_insert_of_mem y rfl)
        exact hT'.2.1 (hr2.symm.trans hr1))
      (fun T₁ hT₁ T₂ hT₂ heq ↦ by
        have hT₁' := Finset.mem_filter.mp hT₁
        have hT₂' := Finset.mem_filter.mp hT₂
        have hcf : coneForest T₁ = coneForest T₂ := congrArg SpanningTwoForest.toSimpleGraph heq
        refine SpanningTree.ext ?_; ext a b; cases a <;> cases b
        · simp
        · rename_i z
          rw [T₁.toSimpleGraph.adj_comm, T₂.toSimpleGraph.adj_comm, ← mem_coneRootSet,
            ← mem_coneRootSet, hT₁'.2.2, hT₂'.2.2]
        · rename_i z
          rw [← mem_coneRootSet, ← mem_coneRootSet, hT₁'.2.2, hT₂'.2.2]
        · rename_i p q
          simpa [coneForest_adj] using congrArg (fun H : SimpleGraph V ↦ H.Adj p q) hcf)
      (fun F hF ↦ by
        have hF' := (Finset.mem_filter.mp hF).2
        let T : (coneGraph G).SpanningTree :=
          { toSimpleGraph := extendAtTwoRoots y v F.toSimpleGraph
            le := extendAtTwoRoots_le_coneGraph F.le y v
            isTree := isTree_extendAtTwoRoots F hF'.2 }
        have hroots : coneRootSet T = {y, v} := by
          ext z; change (z = y ∨ z = v) ↔ z ∈ ({y, v} : Set V); simp [Set.mem_insert_iff]
        have hcf : coneForest T = F.toSimpleGraph := by ext p q; rfl
        refine ⟨T, Finset.mem_filter.mpr ⟨?_, fun h ↦ hF'.2 (h ▸ Reachable.rfl), hroots⟩,
          SpanningTwoForest.ext hcf⟩
        rw [mem_forestConnectedRootTrees]
        refine ⟨(mem_coneRoots T y).mpr (Or.inl rfl), ?_⟩
        rw [isForestConnected_iff, hcf]; exact hF'.1)
      (fun T _ ↦ by rw [subgraphWeight_def, edgeFinsetClassical_eq_edgeFinset]; rfl)

/-- **Chaiken–Abdesselam single-cofactor two-forest identity (`Sym2` weight form)**:
for any finite simple graph `G`, edge weights `ω : Sym2 V → R`, and vertices `v, u, y : V`,
`adj(L_{G, ω} + e_v e_vᵀ)_{u, y}` equals `τ(G, ω)` plus the sum of
`subgraphWeight F.toSimpleGraph ω` over spanning 2-forests `F` of `G` with `u ~_F y ≁_F v`. -/
theorem adjugate_vertexGroundedLapMatrix (G : SimpleGraph V) (ω : Sym2 V → R) (v u y : V)
    [DecidablePred fun F : SpanningTwoForest G ↦
      F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v] :
    (vertexGroundedLapMatrix G (fun i j ↦ ω s(i, j)) v).adjugate u y =
      spanningTreeSum G ω +
        ∑ F : SpanningTwoForest G with
            (F.toSimpleGraph.Reachable u y ∧ ¬F.toSimpleGraph.Reachable y v),
          subgraphWeight F.toSimpleGraph ω := by
  have h := adjugate_vertexGroundedLapMatrix_of_symm G (w := fun i j ↦ ω s(i, j))
    (fun _ _ ↦ congrArg ω Sym2.eq_swap) v u y
  rwa [sym2Weight_mk_eq_self ω] at h

end GroundedLaplacian

/-! ### 6. Bridge to `ElectricalNetwork.ResistorNetwork` -/

section ResistorBridge
variable {V : Type*}

/-- Resistor network on `V` induced by a simple graph `G` with nonnegative-clamped symmetric
conductances `if G.Adj x y then max 0 (w s(x, y)) else 0`. -/
noncomputable def weightedResistorNetwork (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ElectricalNetwork.ResistorNetwork V where
  conductance x y := @ite ℝ (G.Adj x y) (Classical.propDecidable _) (max 0 (w s(x, y))) 0
  conductance_nonneg x y := by
    classical split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  conductance_symm x y := by
    classical
    by_cases h : G.Adj x y
    · simp [h, h.symm, Sym2.eq_swap]
    · simp [h, show ¬G.Adj y x from fun h' ↦ h h'.symm]
  conductance_self x := by classical simp

/-- Definitional expansion of `(weightedResistorNetwork G w).conductance`. -/
theorem weightedResistorNetwork_conductance (G : SimpleGraph V) (w : Sym2 V → ℝ) (x y : V) :
    (weightedResistorNetwork G w).conductance x y =
      @ite ℝ (G.Adj x y) (Classical.propDecidable _) (max 0 (w s(x, y))) 0 := by rfl

@[simp, grind =] theorem weightedResistorNetwork_conductance_of_adj {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {x y : V} (h : G.Adj x y) :
    (weightedResistorNetwork G w).conductance x y = max 0 (w s(x, y)) := by
  classical simp [weightedResistorNetwork_conductance, h]

@[simp, grind =] theorem weightedResistorNetwork_conductance_of_not_adj {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {x y : V} (h : ¬G.Adj x y) :
    (weightedResistorNetwork G w).conductance x y = 0 := by
  classical simp [weightedResistorNetwork_conductance, h]

/-- When `w` is strictly positive on `G.edgeSet`, the support graph of
`weightedResistorNetwork G w` equals `G`. -/
theorem supportGraph_weightedResistorNetwork_of_pos (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (weightedResistorNetwork G w).supportGraph = G := by
  ext x y
  rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj]
  by_cases h : G.Adj x y
  · rw [weightedResistorNetwork_conductance_of_adj h,
      max_eq_right (hw _ (G.mem_edgeSet.mpr h)).le]
    exact iff_of_true (hw _ (G.mem_edgeSet.mpr h)) h
  · rw [weightedResistorNetwork_conductance_of_not_adj w h]
    exact iff_of_false (lt_irrefl 0) h

/-- When `w` is strictly positive on `G.edgeSet`, `weightedResistorNetwork G w` is connected iff
`G` is connected. -/
theorem connected_weightedResistorNetwork_iff (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (weightedResistorNetwork G w).Connected ↔ G.Connected := by
  rw [ElectricalNetwork.ResistorNetwork.connected_iff,
    supportGraph_weightedResistorNetwork_of_pos G hw]

/-- For nonnegative weights on `G.edgeSet`, `weightLapMatrix G (fun i j ↦ w s(i, j))` coincides
with `(weightedResistorNetwork G w).laplacianMatrix`. -/
theorem weightLapMatrix_weightedResistorNetwork_eq_laplacianMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    weightLapMatrix G (fun i j ↦ w s(i, j)) = (weightedResistorNetwork G w).laplacianMatrix := by
  classical
  ext i j
  rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [weightLapMatrix_apply_same, ite_eq_left rfl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : G.Adj k i
    · rw [ite_eq_left h, weightedResistorNetwork_conductance_of_adj h.symm,
        max_eq_right (hw _ (G.mem_edgeSet.mpr h.symm)), Sym2.eq_swap]
    · rw [ite_eq_right h, weightedResistorNetwork_conductance_of_not_adj w fun h' ↦ h h'.symm]
  · rw [weightLapMatrix_apply_of_ne G _ hij, ite_eq_right hij]
    by_cases h : G.Adj i j
    · rw [ite_eq_left h, weightedResistorNetwork_conductance_of_adj h,
        max_eq_right (hw _ (G.mem_edgeSet.mpr h))]
    · rw [ite_eq_right h, weightedResistorNetwork_conductance_of_not_adj w h, neg_zero]

/-- Unconditionally, `weightLapMatrix G (weightedResistorNetwork G w).conductance` equals
`(weightedResistorNetwork G w).laplacianMatrix`. -/
theorem weightLapMatrix_conductance_eq_laplacianMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    weightLapMatrix G (weightedResistorNetwork G w).conductance =
      (weightedResistorNetwork G w).laplacianMatrix := by
  classical
  ext i j
  rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [weightLapMatrix_apply_same, ite_eq_left rfl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : G.Adj k i
    · rw [ite_eq_left h, (weightedResistorNetwork G w).conductance_symm]
    · rw [ite_eq_right h, weightedResistorNetwork_conductance_of_not_adj w fun h' ↦ h h'.symm]
  · rw [weightLapMatrix_apply_of_ne G _ hij, ite_eq_right hij]
    by_cases h : G.Adj i j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, weightedResistorNetwork_conductance_of_not_adj w h, neg_zero]

end ResistorBridge

/-! ### 7. Concrete Witnesses (`K_2`, `P_3`, and `⊥` on `Fin 2`) -/

section Witnesses

private lemma card_connectedComponent_bot_fin_two :
    Nat.card (⊥ : SimpleGraph (Fin 2)).ConnectedComponent = 2 := by
  let φ : (⊥ : SimpleGraph (Fin 2)).ConnectedComponent ≃ Fin 2 :=
    { toFun := Quot.lift id fun a b h ↦ reachable_bot.mp h
      invFun := (⊥ : SimpleGraph (Fin 2)).connectedComponentMk
      left_inv := fun c ↦ c.ind fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Concrete `K_2` (`⊤ : SimpleGraph (Fin 2)`) evaluation: `SpanningTwoForest` has cardinality `1`
(uniquely `⊥`), and grounded determinant and adjugate match the tree and 2-forest formulas. -/
theorem spanningTwoForest_top_fin_two {R : Type*} [CommRing R] (ω : Sym2 (Fin 2) → R) :
    Fintype.card (SpanningTwoForest (⊤ : SimpleGraph (Fin 2))) = 1 ∧
    (∀ F : SpanningTwoForest (⊤ : SimpleGraph (Fin 2)), F.toSimpleGraph = ⊥) ∧
    (vertexGroundedLapMatrix (⊤ : SimpleGraph (Fin 2)) (fun i j ↦ ω s(i, j)) 0).det = ω s(0, 1) ∧
    (vertexGroundedLapMatrix (⊤ : SimpleGraph (Fin 2)) (fun i j ↦ ω s(i, j)) 0).adjugate 1 1 =
      ω s(0, 1) + 1 := by
  classical
  let F₀ : SpanningTwoForest (⊤ : SimpleGraph (Fin 2)) :=
    { toSimpleGraph := ⊥, le := bot_le, isAcyclic := isAcyclic_bot
      card_connectedComponent := card_connectedComponent_bot_fin_two }
  have huniq : ∀ F : SpanningTwoForest (⊤ : SimpleGraph (Fin 2)), F = F₀ := fun F ↦ by
    apply SpanningTwoForest.ext
    have hcard := F.ncard_edgeSet_add_two
    rw [Fintype.card_fin] at hcard
    exact edgeSet_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega))
  have hcard1 : Fintype.card (SpanningTwoForest (⊤ : SimpleGraph (Fin 2))) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨F₀, huniq⟩
  have hM : vertexGroundedLapMatrix (⊤ : SimpleGraph (Fin 2)) (fun i j ↦ ω s(i, j)) 0 =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then ω s(0, 1) + 1 else ω s(0, 1)) else -ω s(0, 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vertexGroundedLapMatrix_def, weightLapMatrix_def, Fin.sum_univ_two, Sym2.eq_swap]
  have hdet : (vertexGroundedLapMatrix (⊤ : SimpleGraph (Fin 2))
      (fun i j ↦ ω s(i, j)) 0).det = ω s(0, 1) := by
    rw [hM, Matrix.det_fin_two]
    simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  have hadj : (vertexGroundedLapMatrix (⊤ : SimpleGraph (Fin 2))
      (fun i j ↦ ω s(i, j)) 0).adjugate 1 1 = ω s(0, 1) + 1 := by
    rw [hM, Matrix.adjugate_fin_two]; simp
  exact ⟨hcard1, fun F ↦ congrArg SpanningTwoForest.toSimpleGraph (huniq F), hdet, hadj⟩

/-- Concrete `P_3` (`pathGraph 3`) evaluation: `SpanningTwoForest (pathGraph 3)` has cardinality
`2`, with explicit `S(F)`, `V(F)`, grounded determinant `w₀₁ * w₁₂`, and adjugate entries. -/
theorem spanningTwoForest_pathGraph_three {R : Type*} [CommRing R] (w₀₁ w₁₂ : R) :
    let P3 := pathGraph 3
    let hT : P3.IsTree := isTree_pathGraph.mpr (by decide)
    let ω : Sym2 (Fin 3) → R := fun e ↦
      if e = s(0, 1) then w₀₁ else if e = s(1, 2) then w₁₂ else 0
    let F₁ := IsTree.deleteEdgeSpanningTwoForest hT (show s(0, 1) ∈ P3.edgeSet by decide)
    let F₂ := IsTree.deleteEdgeSpanningTwoForest hT (show s(1, 2) ∈ P3.edgeSet by decide)
    Fintype.card (SpanningTwoForest P3) = 2 ∧
    componentSizeProd F₁ = 2 ∧ componentSizeProd F₂ = 2 ∧
    componentVolumeProd P3 ω F₁ = w₀₁ * (w₀₁ + 2 * w₁₂) ∧
    componentVolumeProd P3 ω F₂ = (2 * w₀₁ + w₁₂) * w₁₂ ∧
    (vertexGroundedLapMatrix P3 (fun i j ↦ ω s(i, j)) 0).det = w₀₁ * w₁₂ ∧
    (vertexGroundedLapMatrix P3 (fun i j ↦ ω s(i, j)) 0).adjugate 1 2 = w₀₁ * w₁₂ + w₁₂ ∧
    (vertexGroundedLapMatrix P3 (fun i j ↦ ω s(i, j)) 0).adjugate 2 2 =
      w₀₁ * w₁₂ + w₀₁ + w₁₂ := by
  classical
  intro P3 hT ω F₁ F₂
  have hcard2 : Fintype.card (SpanningTwoForest P3) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (IsTree.edgeEquivSpanningTwoForest hT).symm,
      Nat.card_coe_set_eq]
    have h := hT.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  have he01 : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
  have he10 : s((1 : Fin 3), 0) = s(0, 1) := Sym2.eq_swap
  have he21 : s((2 : Fin 3), 1) = s(1, 2) := Sym2.eq_swap
  have he02 : ¬P3.Adj 0 2 := by decide
  have he20 : ¬P3.Adj 2 0 := by decide
  have he01_adj : P3.Adj 0 1 := by decide
  have he12_adj : P3.Adj 1 2 := by decide
  have hdeg0 : edgeWeightDegree P3 ω 0 = w₀₁ := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]; simp [P3, ω, he01_adj, he02]
  have hdeg1 : edgeWeightDegree P3 ω 1 = w₀₁ + w₁₂ := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]; simp [P3, ω, he01_adj.symm, he12_adj, he10]
  have hdeg2 : edgeWeightDegree P3 ω 2 = w₁₂ := by
    rw [edgeWeightDegree_def, Fin.sum_univ_three]
    simp [P3, ω, he12_adj.symm, he20, he21, he01.symm]
  have hside01 : P3.edgeSide 0 1 = {0} :=
    edgeSide_eq_singleton fun y hy ↦ by
      fin_cases y
      · exact absurd hy (P3.loopless.irrefl 0)
      · rfl
      · exact absurd hy he02
  have hside12 : P3.edgeSide 2 1 = {2} :=
    edgeSide_eq_singleton fun y hy ↦ by
      fin_cases y
      · exact absurd hy he20
      · rfl
      · exact absurd hy (P3.loopless.irrefl 2)
  have hbr01 : P3.IsBridge s(0, 1) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic he01_adj
  have hbr12 : P3.IsBridge s(2, 1) :=
    isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic he12_adj.symm
  have hside10 : P3.edgeSide 1 0 = {1, 2} := by
    rw [← hbr01.compl_edgeSide hT.connected.preconnected, hside01]; decide
  have hside21 : P3.edgeSide 1 2 = {0, 1} := by
    rw [← hbr12.compl_edgeSide hT.connected.preconnected, hside12]; decide
  have hF2' : F₂ = IsTree.deleteEdgeSpanningTwoForest hT (show s(2, 1) ∈ P3.edgeSet by decide) := by
    apply SpanningTwoForest.ext; simp [F₂, Sym2.eq_swap]
  have hS1 : componentSizeProd F₁ = 2 := by
    rw [IsTree.componentSizeProd_deleteEdgeSpanningTwoForest hT, hside01, hside10]; decide
  have hS2 : componentSizeProd F₂ = 2 := by
    rw [hF2', IsTree.componentSizeProd_deleteEdgeSpanningTwoForest hT, hside12, hside21]; decide
  have hV1 : componentVolumeProd P3 ω F₁ = w₀₁ * (w₀₁ + 2 * w₁₂) := by
    rw [IsTree.componentVolumeProd_deleteEdgeSpanningTwoForest ω hT, hside01, hside10,
      edgeWeightVolume_def, edgeWeightVolume_def, Finset.sum_singleton,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hdeg0, hdeg1, hdeg2]; ring
  have hV2 : componentVolumeProd P3 ω F₂ = (2 * w₀₁ + w₁₂) * w₁₂ := by
    rw [hF2', IsTree.componentVolumeProd_deleteEdgeSpanningTwoForest ω hT, hside12, hside21,
      edgeWeightVolume_def, edgeWeightVolume_def, Finset.sum_singleton,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hdeg0, hdeg1, hdeg2]; ring
  let M := vertexGroundedLapMatrix P3 (fun i j ↦ ω s(i, j)) 0
  have hM : ∀ i j : Fin 3, M i j =
      if i = 0 ∧ j = 0 then w₀₁ + 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -w₀₁
      else if i = 1 ∧ j = 1 then w₀₁ + w₁₂
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -w₁₂
      else if i = 2 ∧ j = 2 then w₁₂ else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [M, P3, ω, vertexGroundedLapMatrix_def, weightLapMatrix_def, Fin.sum_univ_three,
        pathGraph_adj]
  have hdet : M.det = w₀₁ * w₁₂ := by rw [Matrix.det_fin_three]; simp [hM]; ring
  have hadj12 : M.adjugate 1 2 = w₀₁ * w₁₂ + w₁₂ := by
    rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, hM]; ring
  have hadj22 : M.adjugate 2 2 = w₀₁ * w₁₂ + w₀₁ + w₁₂ := by
    rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, hM]; ring
  exact ⟨hcard2, hS1, hS2, hV1, hV2, hdet, hadj12, hadj22⟩

/-- Concrete disconnected witness on `⊥ : SimpleGraph (Fin 2)`: `spanningTreeSum = 0`,
grounded Laplacian determinant `0`, total weighted volume `0`, while `SpanningTwoForest` has
cardinality `1`. -/
private theorem witness_bot_fin_two {R : Type*} [CommRing R] (ω : Sym2 (Fin 2) → R) :
    spanningTreeSum (⊥ : SimpleGraph (Fin 2)) ω = 0 ∧
    (vertexGroundedLapMatrix (⊥ : SimpleGraph (Fin 2)) (fun i j ↦ ω s(i, j)) 0).det = 0 ∧
    totalEdgeWeightVolume (⊥ : SimpleGraph (Fin 2)) ω = 0 ∧
    Fintype.card (SpanningTwoForest (⊥ : SimpleGraph (Fin 2))) = 1 := by
  classical
  have hsum : spanningTreeSum (⊥ : SimpleGraph (Fin 2)) ω = 0 :=
    spanningTreeSum_eq_zero_of_not_connected not_connected_bot ω
  have hdet : (vertexGroundedLapMatrix (⊥ : SimpleGraph (Fin 2))
      (fun i j ↦ ω s(i, j)) 0).det = 0 := by
    rw [det_vertexGroundedLapMatrix_sym2, hsum]
  have hvol : totalEdgeWeightVolume (⊥ : SimpleGraph (Fin 2)) ω = 0 := by
    rw [totalEdgeWeightVolume_def, edgeWeightVolume_def]; simp [edgeWeightDegree_def]
  let F₀ : SpanningTwoForest (⊥ : SimpleGraph (Fin 2)) :=
    { toSimpleGraph := ⊥, le := le_rfl, isAcyclic := isAcyclic_bot
      card_connectedComponent := card_connectedComponent_bot_fin_two }
  have hcard1 : Fintype.card (SpanningTwoForest (⊥ : SimpleGraph (Fin 2))) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨F₀, fun F ↦ SpanningTwoForest.ext (le_antisymm F.le bot_le)⟩
  exact ⟨hsum, hdet, hvol, hcard1⟩

end Witnesses

end PaperLib.SimpleGraph

end
