module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SimpleGraph.IndependentTrees.Hasunuma
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Araki's Bipartite Cut Partition Criterion and Multi-Slice Lifting

This module develops Araki's partition characterization (2014) of finite nontrivial simple graphs
admitting two completely independent spanning trees (CIST) on top of
`PaperLib.Combinatorics.SimpleGraph.IndependentTrees.Hasunuma`, together with internal-vertex set
bridges, the parent-depth tree criterion, functional cut orientations, the 5-vertex ear-graph
sharpness counterexample to exact internal-set realization, and multi-slice / Cartesian-product
CIST lifting:

1. **Internal-vertex sets, CIST pair bridges, and the parent-depth criterion**:
   `PaperLib.SimpleGraph.internalVertexSet`, `PaperLib.SimpleGraph.areCIST_pair_iff`,
   `PaperLib.SimpleGraph.HasCIST.hasSpanningTreePacking`,
   `PaperLib.SimpleGraph.AreCIST.add_one_le_degree_of_isInternalVertex`,
   `PaperLib.SimpleGraph.AreCIST.isInternalVertex_isLeafVertex_dichotomy`, and
   `PaperLib.SimpleGraph.isTree_of_parent_depth`.
2. **Spanning bipartite cuts, tree components, functional orientations, and Araki partitions**:
   `PaperLib.SimpleGraph.bipartiteCut`, `PaperLib.SimpleGraph.HasTreeComponent`,
   `PaperLib.SimpleGraph.IsFunctionalCutOrientation`, and `PaperLib.SimpleGraph.IsArakiPartition`,
   with bipartiteness, symmetry, global connectivity, and acyclicity / edge-count criteria.
3. **Functional cut orientations and CIST assembly**: characterizes finite graphs without tree
   components by the existence of edge-injective functional orientations
   (`PaperLib.SimpleGraph.not_hasTreeComponent_iff_exists_isFunctionalCutOrientation`), defines
   `PaperLib.SimpleGraph.extendSpanningTreeByOut`, and proves that extending spanning trees of
   `G[V₁]` and `G[V₂]` along a functional cut orientation yields two CIST `T₁, T₂` with
   `internalVertexSet T₁ ⊆ V₁` and `internalVertexSet T₂ ⊆ V₂` (plus exact-equality criteria).
4. **Araki's Theorem (2014) and internal-set sharpness**: proves
   `PaperLib.SimpleGraph.hasCIST_two_iff_exists_isArakiPartition` on finite nontrivial graphs, and
   constructs `PaperLib.SimpleGraph.arakiEarGraph` on `Fin 5` (`K₄` with an ear of length `2` at
   `0` and `2`), which is `2`-vertex-connected and admits an Araki partition `({0, 1, 4}, {2, 3})`
   yet has `¬ (IsInternalVertex T₁ 4 ∨ IsInternalVertex T₂ 4)` for every CIST pair `(T₁, T₂)`.
5. **Multi-slice and Cartesian-product lifting**: proves
   `PaperLib.SimpleGraph.IsArakiPartition.preimage_of_slices` for graphs decomposed into isomorphic
   slices linked inside each part, deducing that `K □ G` admits `2` CIST whenever `K` is finite
   connected and `G` is finite nontrivial with `2` CIST
   (`PaperLib.SimpleGraph.HasCIST.boxProd_two`).

## Main definitions

- `PaperLib.SimpleGraph.internalVertexSet`
- `PaperLib.SimpleGraph.bipartiteCut`, `PaperLib.SimpleGraph.HasTreeComponent`,
  `PaperLib.SimpleGraph.IsFunctionalCutOrientation`, `PaperLib.SimpleGraph.IsArakiPartition`
- `PaperLib.SimpleGraph.extendSpanningTreeByOut`
- `PaperLib.SimpleGraph.arakiEarGraph`

## Main results

- `PaperLib.SimpleGraph.internalVertexSet_def`, `PaperLib.SimpleGraph.mem_internalVertexSet_iff`,
  `PaperLib.SimpleGraph.internalVertexSet_eq_setOf_isNonLeaf`,
  `PaperLib.SimpleGraph.areCIST_pair_iff`,
  `PaperLib.SimpleGraph.HasCIST.hasSpanningTreePacking`,
  `PaperLib.SimpleGraph.AreCIST.add_one_le_degree_of_isInternalVertex`,
  `PaperLib.SimpleGraph.AreCIST.isInternalVertex_isLeafVertex_dichotomy`,
  `PaperLib.SimpleGraph.isTree_of_parent_depth`.
- `PaperLib.SimpleGraph.bipartiteCut_def`, `PaperLib.SimpleGraph.bipartiteCut_adj`,
  `PaperLib.SimpleGraph.bipartiteCut_le`, `PaperLib.SimpleGraph.bipartiteCut_symm`,
  `PaperLib.SimpleGraph.instDecidableRelBipartiteCutAdj`,
  `PaperLib.SimpleGraph.isBipartiteWith_bipartiteCut`,
  `PaperLib.SimpleGraph.isBipartite_bipartiteCut`.
- `PaperLib.SimpleGraph.hasTreeComponent_def`, `PaperLib.SimpleGraph.hasTreeComponent_iff`,
  `PaperLib.SimpleGraph.hasTreeComponent_iff_exists_isAcyclic`,
  `PaperLib.SimpleGraph.HasTreeComponent.anti`,
  `PaperLib.SimpleGraph.not_hasTreeComponent_of_forall_connectedComponent_not_isAcyclic`,
  `PaperLib.SimpleGraph.not_hasTreeComponent_of_forall_connectedComponent_card_le_edgeFinset`.
- `PaperLib.SimpleGraph.isFunctionalCutOrientation_def`,
  `PaperLib.SimpleGraph.isFunctionalCutOrientation_iff`,
  `PaperLib.SimpleGraph.isFunctionalCutOrientation_iff_adj_and_out_out_ne`,
  `PaperLib.SimpleGraph.not_hasTreeComponent_iff_exists_isFunctionalCutOrientation`.
- `PaperLib.SimpleGraph.isArakiPartition_def`, `PaperLib.SimpleGraph.isArakiPartition_iff`,
  `PaperLib.SimpleGraph.IsArakiPartition.symm`,
  `PaperLib.SimpleGraph.IsArakiPartition.nonempty_left`,
  `PaperLib.SimpleGraph.IsArakiPartition.nonempty_right`,
  `PaperLib.SimpleGraph.IsArakiPartition.nontrivial`,
  `PaperLib.SimpleGraph.IsArakiPartition.connected`.
- `PaperLib.SimpleGraph.extendSpanningTreeByOut_def`,
  `PaperLib.SimpleGraph.extendSpanningTreeByOut_adj`,
  `PaperLib.SimpleGraph.instDecidableRelExtendSpanningTreeByOutAdj`,
  `PaperLib.SimpleGraph.extendSpanningTreeByOut_le`,
  `PaperLib.SimpleGraph.isTree_extendSpanningTreeByOut`,
  `PaperLib.SimpleGraph.extendSpanningTreeByOut_le_and_isTree`,
  `PaperLib.SimpleGraph.isLeafVertex_extendSpanningTreeByOut_of_mem_right`,
  `PaperLib.SimpleGraph.internalVertexSet_extendSpanningTreeByOut_subset`,
  `PaperLib.SimpleGraph.areCIST_extendSpanningTreeByOut`,
  `PaperLib.SimpleGraph.internalVertexSet_extendSpanningTreeByOut_eq_iff`,
  `PaperLib.SimpleGraph.internalVertexSet_extendSpanningTreeByOut_eq_of_nontrivial`.
- `PaperLib.SimpleGraph.IsArakiPartition.exists_areCIST_internalVertexSet_subset`,
  `PaperLib.SimpleGraph.hasCIST_two_iff_exists_isArakiPartition`.
- `PaperLib.SimpleGraph.arakiEarGraph_def`, `PaperLib.SimpleGraph.arakiEarGraph_adj`,
  `PaperLib.SimpleGraph.instDecidableRelArakiEarGraphAdj`,
  `PaperLib.SimpleGraph.connected_arakiEarGraph`,
  `PaperLib.SimpleGraph.connected_induce_compl_singleton_arakiEarGraph`,
  `PaperLib.SimpleGraph.isArakiPartition_arakiEarGraph`,
  `PaperLib.SimpleGraph.hasCIST_arakiEarGraph_two`,
  `PaperLib.SimpleGraph.not_isInternalVertex_four_of_areCIST_arakiEarGraph`,
  `PaperLib.SimpleGraph.internalVertexSet_union_ne_univ_of_areCIST_arakiEarGraph`,
  `PaperLib.SimpleGraph.not_internalVertexSet_eq_parts_of_areCIST_arakiEarGraph`,
  `PaperLib.SimpleGraph.not_exists_partition_internalVertexSet_eq_of_areCIST_arakiEarGraph`.
- `PaperLib.SimpleGraph.IsArakiPartition.preimage_of_slices`,
  `PaperLib.SimpleGraph.IsArakiPartition.boxProd`, `PaperLib.SimpleGraph.HasCIST.boxProd_two`,
  `PaperLib.SimpleGraph.hasCIST_boxProd_top_fin_four_two`.

## References

- T. Araki, *Dirac's Condition for Completely Independent Spanning Trees*, Journal of Graph Theory
  77 (2014), 171–179.
- T. Hasunuma, *Completely independent spanning trees in the underlying graph of a line digraph*,
  Discrete Mathematics 234 (2001), 149–157.
- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011.
- R. Diestel, *Graph Theory*, 5th ed., Springer, 2017.
-/

public section

open Function

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Internal-Vertex Sets, CIST Pair Bridges, and the Parent-Depth Criterion -/

section InternalSetAndParentDepth

variable {V ι : Type*}

/-- The set of all internal vertices of `T : SimpleGraph V` (vertices with at least two distinct
neighbors in `T`). -/
def internalVertexSet (T : SimpleGraph V) : Set V :=
  {x | IsInternalVertex T x}

/-- Definitional expansion of `PaperLib.SimpleGraph.internalVertexSet`. -/
theorem internalVertexSet_def (T : SimpleGraph V) :
    internalVertexSet T = {x | IsInternalVertex T x} := by rfl

@[simp, grind =]
theorem mem_internalVertexSet_iff {T : SimpleGraph V} {x : V} :
    x ∈ internalVertexSet T ↔ IsInternalVertex T x := Iff.rfl

private lemma isInternalVertex_iff_isNonLeaf {T : SimpleGraph V} {x : V} :
    IsInternalVertex T x ↔ T.IsNonLeaf x := by
  rw [isInternalVertex_iff, isNonLeaf_iff, Set.Nontrivial]
  exact ⟨fun ⟨u, v, huv, hxu, hxv⟩ ↦ ⟨u, hxu, v, hxv, huv⟩,
    fun ⟨u, hxu, v, hxv, huv⟩ ↦ ⟨u, v, huv, hxu, hxv⟩⟩

/-- `internalVertexSet T` coincides with `{x | T.IsNonLeaf x}`. -/
theorem internalVertexSet_eq_setOf_isNonLeaf (T : SimpleGraph V) :
    internalVertexSet T = {x | T.IsNonLeaf x} := by
  ext x
  exact isInternalVertex_iff_isNonLeaf

private lemma isLeafVertex_iff_isLeaf_of_connected {T : SimpleGraph V} [Nontrivial V]
    (hT : T.Connected) {x : V} : IsLeafVertex T x ↔ T.IsLeaf x := by
  rw [isLeafVertex_iff, isInternalVertex_iff_isNonLeaf, isNonLeaf_iff_not_isLeaf hT, not_not]

/-- Two-tree specialization of Hasunuma's theorem: `![T₁, T₂]` is a pair of completely independent
spanning trees of `G` if and only if `T₁` and `T₂` are edge-disjoint spanning trees of `G` with
disjoint internal-vertex sets. -/
theorem areCIST_pair_iff {G T₁ T₂ : SimpleGraph V} :
    AreCIST G ![T₁, T₂] ↔
      T₁ ≤ G ∧ T₁.IsTree ∧ T₂ ≤ G ∧ T₂.IsTree ∧
        Disjoint T₁ T₂ ∧ Disjoint (internalVertexSet T₁) (internalVertexSet T₂) := by
  rw [areCIST_iff_edgeDisjoint_and_subsingleton_internal]
  refine ⟨fun ⟨hT, hdisj, hsub⟩ ↦ ?_, fun ⟨hle₁, htr₁, hle₂, htr₂, hdisj, hint⟩ ↦ ?_⟩
  · refine ⟨(hT 0).1, (hT 0).2, (hT 1).1, (hT 1).2,
      disjoint_edgeSet.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)),
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    have h01 : (0 : Fin 2) = 1 := hsub x (by simpa using hx₁) (by simpa using hx₂)
    exact absurd h01 (by decide)
  · refine ⟨Fin.forall_fin_two.mpr ⟨⟨hle₁, htr₁⟩, ⟨hle₂, htr₂⟩⟩, fun i j hij ↦ ?_,
      fun x i hi j hj ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact disjoint_edgeSet.mpr hdisj
      · exact disjoint_edgeSet.mpr hdisj.symm
      · exact (hij rfl).elim
    · fin_cases i <;> fin_cases j
      · rfl
      · exact (Set.disjoint_left.mp hint (by simpa using hi) (by simpa using hj)).elim
      · exact (Set.disjoint_left.mp hint (by simpa using hj) (by simpa using hi)).elim
      · rfl

/-- Every family of `k` completely independent spanning trees of `G` forms a `k`-spanning-tree
packing of `G`. -/
theorem HasCIST.hasSpanningTreePacking {G : SimpleGraph V} {k : ℕ} (h : HasCIST G k) :
    G.HasSpanningTreePacking k := by
  obtain ⟨T, hT⟩ := hasCIST_iff.mp h
  obtain ⟨hspan, hdisj, -⟩ := areCIST_iff_edgeDisjoint_and_subsingleton_internal.mp hT
  rw [hasSpanningTreePacking_def]
  exact ⟨T, hspan, hdisj⟩

private lemma sum_degree_le_degree_of_pairwise_disjoint_cist [Fintype V] {k : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Fin k → SimpleGraph V}
    [∀ i, DecidableRel (T i).Adj] (hle : ∀ i, T i ≤ G)
    (hdisj : Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) (x : V) :
    ∑ i : Fin k, (T i).degree x ≤ G.degree x := by
  classical
  have hsub : ∀ i, (T i).neighborFinset x ⊆ G.neighborFinset x := fun i y hy ↦
    (mem_neighborFinset G x y).mpr (hle i ((mem_neighborFinset (T i) x y).mp hy))
  have hpw : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ (T i).neighborFinset x) := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyi hyj
    have hei : s(x, y) ∈ (T i).edgeSet := (mem_neighborFinset (T i) x y).mp hyi
    have hej : s(x, y) ∈ (T j).edgeSet := (mem_neighborFinset (T j) x y).mp hyj
    exact Set.disjoint_left.mp (hdisj hij) hei hej
  calc
    ∑ i : Fin k, (T i).degree x = ∑ i : Fin k, ((T i).neighborFinset x).card := by
      simp_rw [card_neighborFinset_eq_degree]
    _ = (Finset.univ.biUnion fun i ↦ (T i).neighborFinset x).card :=
      (Finset.card_biUnion hpw).symm
    _ ≤ (G.neighborFinset x).card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ hsub i)
    _ = G.degree x := G.card_neighborFinset_eq_degree x

private lemma one_le_degree_of_connected_cist [Fintype V] [Nontrivial V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.Connected) (x : V) : 1 ≤ H.degree x := by
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨p⟩ := hH x y
  cases p with
  | nil => exact (hyx rfl).elim
  | @cons _ w _ hxw _ =>
    rw [← H.card_neighborFinset_eq_degree x]
    exact Finset.one_le_card.mpr ⟨w, (mem_neighborFinset H x w).mpr hxw⟩

/-- On a finite graph admitting a CIST family `T : Fin k → SimpleGraph V`, any vertex `x` that is
internal in some `T i₀` has degree at least `k + 1` in `G`. -/
theorem AreCIST.add_one_le_degree_of_isInternalVertex [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {T : Fin k → SimpleGraph V} (h : AreCIST G T) {i₀ : Fin k}
    {x : V} (hx : IsInternalVertex (T i₀) x) : k + 1 ≤ G.degree x := by
  classical
  have hdeg_i₀ : 2 ≤ (T i₀).degree x := isInternalVertex_iff_one_lt_degree.mp hx
  obtain ⟨a, _, _, hxa, -⟩ := isInternalVertex_iff.mp hx
  have : Nontrivial V := ⟨⟨x, a, hxa.ne⟩⟩
  obtain ⟨hspan, hdisj, -⟩ := areCIST_iff_edgeDisjoint_and_subsingleton_internal.mp h
  have hsum_le := sum_degree_le_degree_of_pairwise_disjoint_cist
    (fun i ↦ (hspan i).1) hdisj x
  have hlow : k + 1 ≤ ∑ i : Fin k, (T i).degree x := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (T i).degree x) (Finset.mem_univ i₀)]
    have herase : (Finset.univ.erase i₀).card ≤
        ∑ i ∈ Finset.univ.erase i₀, (T i).degree x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i _ ↦
        one_le_degree_of_connected_cist (hspan i).2.connected x
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      at herase
    have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 i₀
    omega
  exact hlow.trans hsum_le

/-- **Leaf/internal dichotomy for two CIST**: if `AreCIST G ![T₁, T₂]`, then every vertex `x : V`
is either internal in `T₁` and a leaf in `T₂`, internal in `T₂` and a leaf in `T₁`, or a leaf in
both `T₁` and `T₂`. -/
theorem AreCIST.isInternalVertex_isLeafVertex_dichotomy {G T₁ T₂ : SimpleGraph V}
    (h : AreCIST G ![T₁, T₂]) (x : V) :
    (IsInternalVertex T₁ x ∧ IsLeafVertex T₂ x) ∨
      (IsInternalVertex T₂ x ∧ IsLeafVertex T₁ x) ∨
      (IsLeafVertex T₁ x ∧ IsLeafVertex T₂ x) := by
  obtain ⟨-, -, -, -, -, hint⟩ := areCIST_pair_iff.mp h
  by_cases hl₁ : IsLeafVertex T₁ x
  · by_cases hl₂ : IsLeafVertex T₂ x
    · exact Or.inr (Or.inr ⟨hl₁, hl₂⟩)
    · exact Or.inr (Or.inl ⟨not_not.mp (isLeafVertex_iff.not.mp hl₂), hl₁⟩)
  · have hi₁ : IsInternalVertex T₁ x := not_not.mp (isLeafVertex_iff.not.mp hl₁)
    by_cases hl₂ : IsLeafVertex T₂ x
    · exact Or.inl ⟨hi₁, hl₂⟩
    · have hi₂ : IsInternalVertex T₂ x := not_not.mp (isLeafVertex_iff.not.mp hl₂)
      exact (Set.disjoint_left.mp hint hi₁ hi₂).elim

/-- **Parent-depth tree criterion**: if a root `r : V`, parent map `par : V → V`, and depth map
`dep : V → ℕ` satisfy `dep (par u) < dep u` for every `u ≠ r`, and `T` has edges precisely
between each non-root vertex `u ≠ r` and `par u`, then `T` is a tree. -/
theorem isTree_of_parent_depth {T : SimpleGraph V} (r : V) (par : V → V) (dep : V → ℕ)
    (hdep : ∀ u, u ≠ r → dep (par u) < dep u)
    (hadj : ∀ u v, T.Adj u v ↔ (u ≠ r ∧ v = par u) ∨ (v ≠ r ∧ u = par v)) : T.IsTree := by
  have hreach : ∀ u : V, T.Reachable u r := fun u ↦ by
    induction hn : dep u using Nat.strongRec generalizing u with
    | ind n ih =>
      by_cases hur : u = r
      · exact hur ▸ .rfl
      · have hstep : T.Adj u (par u) := (hadj u (par u)).mpr (Or.inl ⟨hur, rfl⟩)
        exact hstep.reachable.trans (ih (dep (par u)) (hn ▸ hdep u hur) (par u) rfl)
  have hconn : T.Connected := by
    have : Nonempty V := ⟨r⟩
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
  refine ⟨hconn, isAcyclic_of_forall_adj_le_eq dep fun v u w hvu hvw hdu hdw ↦ ?_⟩
  have hu : u = par v := by
    rcases (hadj v u).mp hvu with ⟨-, hpar⟩ | ⟨hur, hpar⟩
    · exact hpar
    · subst hpar
      exact absurd (hdep u hur) (not_lt_of_ge hdu)
  have hw : w = par v := by
    rcases (hadj v w).mp hvw with ⟨-, hpar⟩ | ⟨hwr, hpar⟩
    · exact hpar
    · subst hpar
      exact absurd (hdep w hwr) (not_lt_of_ge hdw)
  exact hu.trans hw.symm

end InternalSetAndParentDepth

/-! ### 2. Bipartite Cuts, Tree Components, Functional Orientations, and Araki Partitions -/

section BipartiteCutAndDefs

variable {V : Type*}

/-- The **spanning bipartite cut subgraph** of `G` across vertex sets `V₁, V₂ : Set V`, retaining
precisely those edges of `G` with one endpoint in `V₁` and the other in `V₂`. -/
def bipartiteCut (G : SimpleGraph V) (V₁ V₂ : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁))
  symm := ⟨fun _ _ ⟨h, hmem⟩ ↦
    ⟨h.symm, hmem.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.bipartiteCut`. -/
theorem bipartiteCut_def (G : SimpleGraph V) (V₁ V₂ : Set V) (u v : V) :
    (bipartiteCut G V₁ V₂).Adj u v =
      (G.Adj u v ∧ ((u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁))) := by rfl

@[simp, grind =]
theorem bipartiteCut_adj {G : SimpleGraph V} {V₁ V₂ : Set V} {u v : V} :
    (bipartiteCut G V₁ V₂).Adj u v ↔
      G.Adj u v ∧ ((u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁)) := Iff.rfl

/-- `bipartiteCut G V₁ V₂` is a spanning subgraph of `G`. -/
theorem bipartiteCut_le (G : SimpleGraph V) (V₁ V₂ : Set V) : bipartiteCut G V₁ V₂ ≤ G :=
  fun _ _ h ↦ h.1

/-- Symmetry of `PaperLib.SimpleGraph.bipartiteCut` in the two vertex sets. -/
theorem bipartiteCut_symm (G : SimpleGraph V) (V₁ V₂ : Set V) :
    bipartiteCut G V₁ V₂ = bipartiteCut G V₂ V₁ := by ext u v; simp [or_comm]

/-- Decidable adjacency instance for `bipartiteCut G V₁ V₂`. -/
instance instDecidableRelBipartiteCutAdj (G : SimpleGraph V) (V₁ V₂ : Set V)
    [DecidableRel G.Adj] [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)] :
    DecidableRel (bipartiteCut G V₁ V₂).Adj :=
  fun u v ↦ decidable_of_iff
    (G.Adj u v ∧ ((u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁))) bipartiteCut_adj.symm

/-- When `V₁` and `V₂` are disjoint, `bipartiteCut G V₁ V₂` is bipartite with parts `V₁` and
`V₂`. -/
theorem isBipartiteWith_bipartiteCut (G : SimpleGraph V) {V₁ V₂ : Set V}
    (hdisj : Disjoint V₁ V₂) : (bipartiteCut G V₁ V₂).IsBipartiteWith V₁ V₂ :=
  ⟨hdisj, fun _ _ h ↦ (bipartiteCut_adj.mp h).2⟩

/-- When `V₁` and `V₂` are disjoint, `bipartiteCut G V₁ V₂` is a bipartite graph. -/
theorem isBipartite_bipartiteCut (G : SimpleGraph V) {V₁ V₂ : Set V}
    (hdisj : Disjoint V₁ V₂) : (bipartiteCut G V₁ V₂).IsBipartite :=
  (isBipartiteWith_bipartiteCut G hdisj).isBipartite

/-- A simple graph `H` **has a tree component** if some connected component `C` of `H` induces a
tree `H.induce C.supp` (in particular, any isolated vertex forms a singleton tree component). -/
def HasTreeComponent (H : SimpleGraph V) : Prop :=
  ∃ C : H.ConnectedComponent, (H.induce C.supp).IsTree

/-- Definitional expansion of `PaperLib.SimpleGraph.HasTreeComponent`. -/
theorem hasTreeComponent_def (H : SimpleGraph V) :
    HasTreeComponent H = ∃ C : H.ConnectedComponent, (H.induce C.supp).IsTree := by rfl

@[grind =]
theorem hasTreeComponent_iff {H : SimpleGraph V} :
    HasTreeComponent H ↔ ∃ C : H.ConnectedComponent, (H.induce C.supp).IsTree := Iff.rfl

/-- Since every connected component induces a connected graph, `HasTreeComponent H` holds iff some
connected component `C` induces an acyclic graph `H.induce C.supp`. -/
theorem hasTreeComponent_iff_exists_isAcyclic {H : SimpleGraph V} :
    HasTreeComponent H ↔ ∃ C : H.ConnectedComponent, (H.induce C.supp).IsAcyclic :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, hC.isAcyclic⟩, fun ⟨C, hC⟩ ↦ ⟨C, C.connected_toSimpleGraph, hC⟩⟩

/-- If `H₀ ≤ H` and `H` has a tree component, then `H₀` also has a tree component (equivalently,
absence of tree components is preserved under adding edges). -/
theorem HasTreeComponent.anti {H₀ H : SimpleGraph V} (hle : H₀ ≤ H)
    (h : HasTreeComponent H) : HasTreeComponent H₀ := by
  obtain ⟨C, hC⟩ := hasTreeComponent_iff_exists_isAcyclic.mp h
  obtain ⟨v, hv⟩ := C.nonempty_supp
  let C₀ := H₀.connectedComponentMk v
  have hsub : C₀.supp ⊆ C.supp := C.connectedComponentMk_supp_subset_supp hle hv
  let emb : H₀.induce C₀.supp →g H.induce C.supp :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun hadj ↦ hle hadj⟩
  have hinj : Injective emb := fun _ _ hEq ↦
    Subtype.ext (congrArg (fun z : C.supp ↦ z.1) hEq)
  exact hasTreeComponent_iff_exists_isAcyclic.mpr ⟨C₀, fun _ c hc ↦ hC (c.map emb) (hc.map hinj)⟩

/-- Criterion for absence of tree components: every connected component induces a non-acyclic
subgraph. -/
theorem not_hasTreeComponent_of_forall_connectedComponent_not_isAcyclic {H : SimpleGraph V}
    (h : ∀ C : H.ConnectedComponent, ¬ (H.induce C.supp).IsAcyclic) : ¬ HasTreeComponent H :=
  fun htree ↦ let ⟨C, hC⟩ := hasTreeComponent_iff_exists_isAcyclic.mp htree; h C hC

/-- Finite edge-count criterion for absence of tree components: if every connected component `C`
of `H` has at least as many edges as vertices, then `H` has no tree component. -/
theorem not_hasTreeComponent_of_forall_connectedComponent_card_le_edgeFinset [Finite V]
    {H : SimpleGraph V}
    (h : ∀ (C : H.ConnectedComponent) [Fintype C.supp] [Fintype (H.induce C.supp).edgeSet],
      Fintype.card C.supp ≤ (H.induce C.supp).edgeFinset.card) :
    ¬ HasTreeComponent H := by
  rintro ⟨C, htree⟩
  classical
  let _ : Fintype C.supp := Fintype.ofFinite C.supp
  let _ : Fintype (H.induce C.supp).edgeSet := Fintype.ofFinite _
  have hcard := htree.card_edgeFinset
  have hle := h C
  omega

/-- A map `out : V → V` is an **edge-injective functional orientation** (or **functional cut
orientation** when `H = bipartiteCut G V₁ V₂`) of `H` if `{u, out u}` is an edge of `H` for every
`u : V` and the map `u ↦ s(u, out u)` is injective. -/
def IsFunctionalCutOrientation (H : SimpleGraph V) (out : V → V) : Prop :=
  (∀ u, H.Adj u (out u)) ∧ Injective fun u ↦ s(u, out u)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsFunctionalCutOrientation`. -/
theorem isFunctionalCutOrientation_def (H : SimpleGraph V) (out : V → V) :
    IsFunctionalCutOrientation H out =
      ((∀ u, H.Adj u (out u)) ∧ Injective fun u ↦ s(u, out u)) := by rfl

@[grind =]
theorem isFunctionalCutOrientation_iff {H : SimpleGraph V} {out : V → V} :
    IsFunctionalCutOrientation H out ↔
      (∀ u, H.Adj u (out u)) ∧ Injective fun u ↦ s(u, out u) := Iff.rfl

/-- Characterization of `IsFunctionalCutOrientation` via absence of mutual `2`-cycles
`out (out u) = u`. -/
theorem isFunctionalCutOrientation_iff_adj_and_out_out_ne {H : SimpleGraph V} {out : V → V} :
    IsFunctionalCutOrientation H out ↔
      (∀ u, H.Adj u (out u)) ∧ ∀ u, out (out u) ≠ u := by
  rw [isFunctionalCutOrientation_iff]
  refine and_congr_right fun hadj ↦ ⟨fun hinj u hEq ↦ ?_, fun hne u v hEq ↦ ?_⟩
  · have hsym : s(u, out u) = s(out u, out (out u)) := by rw [hEq, Sym2.eq_swap]
    exact (hadj u).ne (hinj hsym)
  · exact (Sym2.eq_iff.mp hEq).elim And.left fun ⟨hu, hv⟩ ↦ (hne v (hu ▸ hv)).elim

/-- An **Araki partition** of `G` is a vertex partition `V = V₁ ⊔ V₂` such that `G[V₁]` and
`G[V₂]` are both connected and the spanning bipartite cut subgraph `bipartiteCut G V₁ V₂` has no
tree component. -/
def IsArakiPartition (G : SimpleGraph V) (V₁ V₂ : Set V) : Prop :=
  Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧ (G.induce V₁).Connected ∧ (G.induce V₂).Connected ∧
    ¬ HasTreeComponent (bipartiteCut G V₁ V₂)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsArakiPartition`. -/
theorem isArakiPartition_def (G : SimpleGraph V) (V₁ V₂ : Set V) :
    IsArakiPartition G V₁ V₂ =
      (Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧ (G.induce V₁).Connected ∧ (G.induce V₂).Connected ∧
        ¬ HasTreeComponent (bipartiteCut G V₁ V₂)) := by rfl

@[grind =]
theorem isArakiPartition_iff {G : SimpleGraph V} {V₁ V₂ : Set V} :
    IsArakiPartition G V₁ V₂ ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧ (G.induce V₁).Connected ∧ (G.induce V₂).Connected ∧
        ¬ HasTreeComponent (bipartiteCut G V₁ V₂) := Iff.rfl

/-- Symmetry of `PaperLib.SimpleGraph.IsArakiPartition` under swapping `V₁` and `V₂`. -/
theorem IsArakiPartition.symm {G : SimpleGraph V} {V₁ V₂ : Set V}
    (h : IsArakiPartition G V₁ V₂) : IsArakiPartition G V₂ V₁ := by
  rw [isArakiPartition_iff] at h ⊢
  exact ⟨h.1.symm, Set.union_comm V₁ V₂ ▸ h.2.1, h.2.2.2.1, h.2.2.1,
    bipartiteCut_symm G V₁ V₂ ▸ h.2.2.2.2⟩

/-- In any Araki partition `(V₁, V₂)` of `G`, the left part `V₁` is nonempty. -/
theorem IsArakiPartition.nonempty_left {G : SimpleGraph V} {V₁ V₂ : Set V}
    (h : IsArakiPartition G V₁ V₂) : V₁.Nonempty :=
  let ⟨x⟩ := (isArakiPartition_iff.mp h).2.2.1.nonempty; ⟨x.1, x.2⟩

/-- In any Araki partition `(V₁, V₂)` of `G`, the right part `V₂` is nonempty. -/
theorem IsArakiPartition.nonempty_right {G : SimpleGraph V} {V₁ V₂ : Set V}
    (h : IsArakiPartition G V₁ V₂) : V₂.Nonempty :=
  h.symm.nonempty_left

/-- Any graph admitting an Araki partition has a nontrivial vertex type. -/
theorem IsArakiPartition.nontrivial {G : SimpleGraph V} {V₁ V₂ : Set V}
    (h : IsArakiPartition G V₁ V₂) : Nontrivial V := by
  obtain ⟨u, hu⟩ := h.nonempty_left
  obtain ⟨v, hv⟩ := h.nonempty_right
  exact ⟨⟨u, v, fun hEq ↦ Set.disjoint_left.mp (isArakiPartition_iff.mp h).1 hu (hEq ▸ hv)⟩⟩

private lemma exists_adj_of_not_hasTreeComponent {H : SimpleGraph V}
    (hnot : ¬ HasTreeComponent H) (u : V) : ∃ v, H.Adj u v := by
  by_contra hno
  push Not at hno
  let C := H.connectedComponentMk u
  have hsupp : C.supp ⊆ {u} := fun w hw ↦ by
    obtain ⟨p⟩ := C.reachable_of_mem_supp ((C.mem_supp_iff u).mpr rfl) hw
    cases p with
    | nil => rfl
    | @cons _ z _ huz _ => exact (hno z huz).elim
  have hss : Subsingleton C.supp :=
    ⟨fun a b ↦ Subtype.ext ((Set.mem_singleton_iff.mp (hsupp a.2)).trans
      (Set.mem_singleton_iff.mp (hsupp b.2)).symm)⟩
  refine hnot (hasTreeComponent_iff_exists_isAcyclic.mpr ⟨C, fun _ c hc ↦ ?_⟩)
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons hadj _ => exact hadj.ne (Subsingleton.elim _ _)

/-- Any simple graph `G` admitting an Araki partition `(V₁, V₂)` is connected. -/
theorem IsArakiPartition.connected {G : SimpleGraph V} {V₁ V₂ : Set V}
    (h : IsArakiPartition G V₁ V₂) : G.Connected := by
  have hp := isArakiPartition_iff.mp h
  obtain ⟨u₀, hu₀⟩ := h.nonempty_left
  obtain ⟨v₀, hadj₀⟩ := exists_adj_of_not_hasTreeComponent hp.2.2.2.2 u₀
  have hadj₀' := bipartiteCut_adj.mp hadj₀
  have hv₀ : v₀ ∈ V₂ :=
    hadj₀'.2.elim And.right fun ⟨hu₀', _⟩ ↦ (Set.disjoint_left.mp hp.1 hu₀ hu₀').elim
  have hr₁ : ∀ u (hu : u ∈ V₁), G.Reachable u u₀ := fun u hu ↦
    (hp.2.2.1 ⟨u, hu⟩ ⟨u₀, hu₀⟩).map (Embedding.induce V₁).toHom
  have hr₂ : ∀ v (hv : v ∈ V₂), G.Reachable v u₀ := fun v hv ↦
    ((hp.2.2.2.1 ⟨v, hv⟩ ⟨v₀, hv₀⟩).map (Embedding.induce V₂).toHom).trans hadj₀'.1.symm.reachable
  have hr : ∀ x : V, G.Reachable x u₀ := fun x ↦
    (hp.2.1 ▸ Set.mem_univ x).elim (hr₁ x) (hr₂ x)
  have : Nonempty V := ⟨u₀⟩
  exact ⟨fun x y ↦ (hr x).trans (hr y).symm⟩

end BipartiteCutAndDefs

/-! ### 3. Functional Cut Orientations and CIST Assembly -/

section FunctionalCutAndAssembly

variable {V : Type*}

private lemma exists_isFunctionalCutOrientation_of_connected_not_isAcyclic {α : Type*}
    {K : SimpleGraph α} (hconn : K.Connected) (hcyc : ¬ K.IsAcyclic) :
    ∃ out : α → α, IsFunctionalCutOrientation K out := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle] at hcyc
  push Not at hcyc
  obtain ⟨r, c, hc⟩ := hcyc
  have h3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨m, hm⟩ : ∃ m, c.length = m + 3 := ⟨c.length - 3, by omega⟩
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (n := m + 3) (by omega)).mpr ⟨r, c, hc, hm⟩
  let W₀ : Set α := Set.range f
  have hreach_W₀ : ∀ x : α, ∃ k : ℕ, ∃ w ∈ W₀, ∃ p : K.Walk x w, p.length = k := fun x ↦
    let ⟨p⟩ := hconn x (f 0); ⟨p.length, f 0, ⟨0, rfl⟩, p, rfl⟩
  let dist (x : α) : ℕ := Nat.find (hreach_W₀ x)
  have dist_eq_zero_iff : ∀ x : α, dist x = 0 ↔ x ∈ W₀ := fun x ↦ by
    refine ⟨fun h0 ↦ ?_, fun hx ↦ Nat.eq_zero_of_le_zero
      (Nat.find_min' (hreach_W₀ x) ⟨x, hx, .nil, rfl⟩)⟩
    obtain ⟨w, hw, p, hp⟩ := Nat.find_spec (hreach_W₀ x)
    change p.length = dist x at hp
    rw [h0] at hp
    exact (_root_.SimpleGraph.Walk.eq_of_length_eq_zero hp).symm ▸ hw
  have hstep_out : ∀ x : α, x ∉ W₀ → ∃ y : α, K.Adj x y ∧ dist y < dist x := fun x hx ↦ by
    have hne : dist x ≠ 0 := fun h0 ↦ hx ((dist_eq_zero_iff x).mp h0)
    obtain ⟨w, hw, p, hp⟩ := Nat.find_spec (hreach_W₀ x)
    change p.length = dist x at hp
    cases p with
    | nil => exact (hne hp.symm).elim
    | @cons _ y _ hxy q =>
      have hdy : dist y ≤ q.length := Nat.find_min' (hreach_W₀ y) ⟨w, hw, q, rfl⟩
      rw [_root_.SimpleGraph.Walk.length_cons] at hp
      exact ⟨y, hxy, by omega⟩
  let out (x : α) : α :=
    if hx : x ∈ W₀ then f (hx.choose + 1) else (hstep_out x hx).choose
  have hout_mem_W₀ : ∀ i : Fin (m + 3), out (f i) = f (i + 1) := fun i ↦ by
    have hi : f i ∈ W₀ := ⟨i, rfl⟩
    have hch : hi.choose = i := f.injective hi.choose_spec
    simp only [out, hi, ↓reduceDIte, hch]
  have hcyc_adj : ∀ i : Fin (m + 3), (cycleGraph (m + 3)).Adj i (i + 1) := fun i ↦ by
    have hmem : i + 1 ∈ (cycleGraph ((m + 1) + 2)).neighborSet i := by
      rw [cycleGraph_neighborSet]; exact Set.mem_insert_of_mem _ rfl
    exact hmem
  refine ⟨out, isFunctionalCutOrientation_iff_adj_and_out_out_ne.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · by_cases hx : x ∈ W₀
    · obtain ⟨i, rfl⟩ := hx
      rw [hout_mem_W₀ i]
      exact f.toHom.map_rel (hcyc_adj i)
    · simp only [out, hx, ↓reduceDIte]
      exact (hstep_out x hx).choose_spec.1
  · by_cases hx : x ∈ W₀
    · obtain ⟨i, rfl⟩ := hx
      rw [hout_mem_W₀ i, hout_mem_W₀ (i + 1)]
      intro hEq
      have h20 : (1 : Fin (m + 3)) + 1 = 0 :=
        add_left_cancel (a := i) (by simpa [add_assoc] using f.injective hEq)
      have hval := congrArg Fin.val h20
      simp only [Fin.val_add, Fin.val_one, Fin.val_zero] at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have hspec : K.Adj x (out x) ∧ dist (out x) < dist x := by
        simpa only [out, hx, ↓reduceDIte] using (hstep_out x hx).choose_spec
      by_cases hy : out x ∈ W₀
      · obtain ⟨i, hi⟩ := hy
        rw [← hi, hout_mem_W₀ i]
        exact fun hEq ↦ hx (hEq ▸ ⟨i + 1, rfl⟩)
      · have hspec₂ : K.Adj (out x) (out (out x)) ∧ dist (out (out x)) < dist (out x) := by
          simpa only [out, hy, ↓reduceDIte] using (hstep_out (out x) hy).choose_spec
        intro hEq
        rw [hEq] at hspec₂
        omega

/-- **Functional cut orientation characterization**: a finite simple graph `H` has no tree
component if and only if `H` admits an edge-injective functional orientation `out : V → V`. -/
theorem not_hasTreeComponent_iff_exists_isFunctionalCutOrientation [Finite V]
    {H : SimpleGraph V} :
    ¬ HasTreeComponent H ↔ ∃ out : V → V, IsFunctionalCutOrientation H out := by
  classical
  constructor
  · intro hnot
    choose outC houtC using fun C : H.ConnectedComponent ↦
      exists_isFunctionalCutOrientation_of_connected_not_isAcyclic C.connected_toSimpleGraph
        fun hacyc ↦ hnot (hasTreeComponent_iff_exists_isAcyclic.mpr ⟨C, hacyc⟩)
    let out (u : V) : V := (outC (H.connectedComponentMk u) ⟨u, rfl⟩).1
    have hout_eq : ∀ (C : H.ConnectedComponent) (x : V) (hx : x ∈ C.supp),
        out x = (outC C ⟨x, hx⟩).1 := fun C x hx ↦ by
      have hEq : H.connectedComponentMk x = C := (C.mem_supp_iff x).mp hx
      cases hEq; rfl
    refine ⟨out, isFunctionalCutOrientation_iff_adj_and_out_out_ne.mpr ⟨fun u ↦ ?_, fun u ↦ ?_⟩⟩
    · exact ((isFunctionalCutOrientation_iff.mp (houtC (H.connectedComponentMk u))).1 ⟨u, rfl⟩)
    · let C := H.connectedComponentMk u
      have hu : u ∈ C.supp := (C.mem_supp_iff u).mpr rfl
      have hy : (outC C ⟨u, hu⟩).1 ∈ C.supp := (outC C ⟨u, hu⟩).2
      rw [hout_eq C u hu, hout_eq C _ hy]
      exact fun hEq ↦ (isFunctionalCutOrientation_iff_adj_and_out_out_ne.mp (houtC C)).2 ⟨u, hu⟩
        (Subtype.ext hEq)
  · rintro ⟨out, hout⟩
    have hout' := isFunctionalCutOrientation_iff.mp hout
    refine not_hasTreeComponent_of_forall_connectedComponent_card_le_edgeFinset ?_
    intro C _ _
    let edgeOf (x : C.supp) : (H.induce C.supp).edgeFinset :=
      ⟨s(x, ⟨out x.1, C.mem_supp_of_adj_mem_supp x.2 (hout'.1 x.1)⟩),
        mem_edgeFinset.mpr (hout'.1 x.1)⟩
    have hinj : Injective edgeOf := fun x y hEq ↦ by
      have hsym : Sym2.map Subtype.val (edgeOf x).1 = Sym2.map Subtype.val (edgeOf y).1 :=
        congrArg (Sym2.map Subtype.val ∘ Subtype.val) hEq
      simp only [edgeOf, Sym2.map_mk] at hsym
      exact Subtype.ext (hout'.2 hsym)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective edgeOf hinj

/-- Extend a subgraph `S : SimpleGraph V` on `U : Set V` to all of `V` by attaching each vertex
`v ∉ U` as a pendant edge `{v, out v}` along `out : V → V`. -/
def extendSpanningTreeByOut (S : SimpleGraph V) (U : Set V) (out : V → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ U ∧ v ∈ U ∧ S.Adj u v) ∨ (u ∉ U ∧ v = out u) ∨ (v ∉ U ∧ u = out v))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hu, hv, hadj⟩ | h | h
    · exact Or.inl ⟨hv, hu, hadj.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.extendSpanningTreeByOut`. -/
theorem extendSpanningTreeByOut_def (S : SimpleGraph V) (U : Set V) (out : V → V) (u v : V) :
    (extendSpanningTreeByOut S U out).Adj u v =
      (u ≠ v ∧
        ((u ∈ U ∧ v ∈ U ∧ S.Adj u v) ∨ (u ∉ U ∧ v = out u) ∨ (v ∉ U ∧ u = out v))) := by rfl

@[simp, grind =]
theorem extendSpanningTreeByOut_adj {S : SimpleGraph V} {U : Set V} {out : V → V} {u v : V} :
    (extendSpanningTreeByOut S U out).Adj u v ↔
      u ≠ v ∧ ((u ∈ U ∧ v ∈ U ∧ S.Adj u v) ∨ (u ∉ U ∧ v = out u) ∨ (v ∉ U ∧ u = out v)) :=
  Iff.rfl

/-- Decidable adjacency instance for `extendSpanningTreeByOut S U out`. -/
instance instDecidableRelExtendSpanningTreeByOutAdj (S : SimpleGraph V) (U : Set V)
    (out : V → V) [DecidableEq V] [DecidableRel S.Adj] [DecidablePred (· ∈ U)] :
    DecidableRel (extendSpanningTreeByOut S U out).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ((u ∈ U ∧ v ∈ U ∧ S.Adj u v) ∨ (u ∉ U ∧ v = out u) ∨ (v ∉ U ∧ u = out v)))
    extendSpanningTreeByOut_adj.symm

private lemma out_mem_left_of_notMem {G : SimpleGraph V} {V₁ V₂ : Set V} {out : V → V}
    (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) {v : V} (hv : v ∉ V₁) :
    out v ∈ V₁ :=
  (bipartiteCut_adj.mp ((isFunctionalCutOrientation_iff.mp hout).1 v)).2.elim
    (fun ⟨hv₁, _⟩ ↦ (hv hv₁).elim) And.right

/-- If `S₁ ≤ G` and `out` is a functional cut orientation of `bipartiteCut G V₁ V₂`, then
`extendSpanningTreeByOut S₁ V₁ out ≤ G`. -/
theorem extendSpanningTreeByOut_le {G S₁ : SimpleGraph V} {V₁ V₂ : Set V} {out : V → V}
    (hS₁_le : S₁ ≤ G) (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) :
    extendSpanningTreeByOut S₁ V₁ out ≤ G := by
  have hout' := isFunctionalCutOrientation_iff.mp hout
  intro u v huv
  rcases (extendSpanningTreeByOut_adj.mp huv).2 with ⟨-, -, hadj⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hS₁_le hadj
  · exact (bipartiteCut_adj.mp (hout'.1 u)).1
  · exact (bipartiteCut_adj.mp (hout'.1 v)).1.symm

/-- Every vertex `v ∈ V₂` is a leaf vertex of `extendSpanningTreeByOut S₁ V₁ out` (with unique
neighbor `out v ∈ V₁`). -/
theorem isLeafVertex_extendSpanningTreeByOut_of_mem_right {G S₁ : SimpleGraph V} {V₁ V₂ : Set V}
    {out : V → V} (hdisj : Disjoint V₁ V₂)
    (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) {v : V} (hv : v ∈ V₂) :
    IsLeafVertex (extendSpanningTreeByOut S₁ V₁ out) v := by
  have hv₁ : v ∉ V₁ := Set.disjoint_right.mp hdisj hv
  rw [isLeafVertex_iff, isInternalVertex_iff]
  rintro ⟨w₁, w₂, hne, hw₁, hw₂⟩
  have hEq₁ : w₁ = out v := by
    rcases (extendSpanningTreeByOut_adj.mp hw₁).2 with ⟨hv₁', -⟩ | ⟨-, rfl⟩ | ⟨hw₁', hv_eq⟩
    · exact (hv₁ hv₁').elim
    · rfl
    · exact (hv₁ (hv_eq ▸ out_mem_left_of_notMem hout hw₁')).elim
  have hEq₂ : w₂ = out v := by
    rcases (extendSpanningTreeByOut_adj.mp hw₂).2 with ⟨hv₁', -⟩ | ⟨-, rfl⟩ | ⟨hw₁', hv_eq⟩
    · exact (hv₁ hv₁').elim
    · rfl
    · exact (hv₁ (hv_eq ▸ out_mem_left_of_notMem hout hw₁')).elim
  exact hne (hEq₁.trans hEq₂.symm)

/-- Every internal vertex of `extendSpanningTreeByOut S₁ V₁ out` lies in `V₁`. -/
theorem internalVertexSet_extendSpanningTreeByOut_subset {G S₁ : SimpleGraph V} {V₁ V₂ : Set V}
    {out : V → V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = Set.univ)
    (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) :
    internalVertexSet (extendSpanningTreeByOut S₁ V₁ out) ⊆ V₁ := fun x hx ↦ by
  rw [mem_internalVertexSet_iff] at hx
  by_contra hx₁
  exact (isLeafVertex_iff.mp (isLeafVertex_extendSpanningTreeByOut_of_mem_right hdisj hout
    ((hunion ▸ Set.mem_univ x).resolve_left hx₁))) hx

private lemma walk_eq_cons_of_ne {α : Type*} {K : SimpleGraph α} {a b : α} (p : K.Walk a b)
    (hab : a ≠ b) : ∃ (y : α) (h : K.Adj a y) (q : K.Walk y b), p = .cons h q := by
  cases p with
  | nil => exact (hab rfl).elim
  | cons h q => exact ⟨_, h, q, rfl⟩

/-- Extending a tree `S₁.induce V₁` by attaching `V₂` along a functional cut orientation `out`
produces a tree on `V`. -/
theorem isTree_extendSpanningTreeByOut {G S₁ : SimpleGraph V} {V₁ V₂ : Set V} {out : V → V}
    (hS₁ : (S₁.induce V₁).IsTree)
    (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) :
    (extendSpanningTreeByOut S₁ V₁ out).IsTree := by
  classical
  obtain ⟨r₀⟩ := hS₁.connected.nonempty
  choose pS hpS hpS_uniq using fun x : V₁ ↦ hS₁.existsUnique_path x r₀
  let depS (x : V₁) : ℕ := (pS x).length
  let parS (x : V₁) : V₁ := (pS x).snd
  have hstepS : ∀ (x : V₁), x ≠ r₀ →
      (S₁.induce V₁).Adj x (parS x) ∧ depS (parS x) + 1 = depS x := fun x hxr ↦ by
    obtain ⟨y, hxy, q, hpx⟩ := walk_eq_cons_of_ne (pS x) hxr
    have hpar : parS x = y := by simp [parS, hpx]
    have hq_eq : q = pS y := hpS_uniq y q (hpx ▸ hpS x).of_cons
    refine ⟨hpar ▸ hxy, ?_⟩
    simp only [depS, hpar, ← hq_eq, hpx, _root_.SimpleGraph.Walk.length_cons]
  have hadjS_imp : ∀ {x y : V₁}, (S₁.induce V₁).Adj x y → depS y ≤ depS x →
      x ≠ r₀ ∧ y = parS x := fun {x y} hxy hle ↦ by
    have hy_mem : y ∈ (pS x).support := by
      by_contra hy_not
      have hc_eq := hpS_uniq y (_root_.SimpleGraph.Walk.cons hxy.symm (pS x)) ((hpS x).cons hy_not)
      have hlen : depS y = depS x + 1 := by simp [depS, ← hc_eq]
      omega
    have hxr : x ≠ r₀ := by
      rintro rfl
      rw [_root_.SimpleGraph.Walk.nil_iff_support_eq.mp
          (_root_.SimpleGraph.Walk.isPath_iff_nil.mp (hpS x)), List.mem_singleton] at hy_mem
      exact hxy.ne hy_mem.symm
    exact ⟨hxr, hS₁.isAcyclic.eq_snd_of_adj_start (hpS x) hxy hy_mem⟩
  have hadjS_iff : ∀ x y : V₁, (S₁.induce V₁).Adj x y ↔
      (x ≠ r₀ ∧ y = parS x) ∨ (y ≠ r₀ ∧ x = parS y) := fun x y ↦
    ⟨fun hxy ↦ if hle : depS y ≤ depS x then Or.inl (hadjS_imp hxy hle)
      else Or.inr (hadjS_imp hxy.symm (by omega)),
      fun h ↦ h.elim (fun ⟨hx, hEq⟩ ↦ hEq ▸ (hstepS x hx).1)
        fun ⟨hy, hEq⟩ ↦ hEq ▸ (hstepS y hy).1.symm⟩
  let par (u : V) : V := if hu : u ∈ V₁ then (parS ⟨u, hu⟩).1 else out u
  let dep (u : V) : ℕ :=
    if hu : u ∈ V₁ then depS ⟨u, hu⟩
    else depS ⟨out u, out_mem_left_of_notMem hout hu⟩ + 1
  refine isTree_of_parent_depth r₀.1 par dep (fun u hur ↦ ?_) (fun u v ↦ ?_)
  · by_cases hu : u ∈ V₁
    · have hur' : (⟨u, hu⟩ : V₁) ≠ r₀ := fun hEq ↦ hur (congrArg Subtype.val hEq)
      have hpar_mem : par u ∈ V₁ := by simp only [par, hu, ↓reduceDIte]; exact (parS ⟨u, hu⟩).2
      have hpar_eq : (⟨par u, hpar_mem⟩ : V₁) = parS ⟨u, hu⟩ :=
        Subtype.ext (by simp [par, hu])
      simp only [dep, hu, hpar_mem, ↓reduceDIte, hpar_eq]
      have hlen := (hstepS ⟨u, hu⟩ hur').2
      omega
    · have hout₁ : out u ∈ V₁ := out_mem_left_of_notMem hout hu
      have hpar_eq : par u = out u := by simp [par, hu]
      simp only [dep, hu, ↓reduceDIte, hpar_eq, hout₁]
      omega
  · by_cases hu : u ∈ V₁ <;> by_cases hv : v ∈ V₁
    · have hiff := hadjS_iff ⟨u, hu⟩ ⟨v, hv⟩
      simp only [extendSpanningTreeByOut_adj, hu, hv, true_and, not_true_eq_false, false_and,
        or_false, par, ↓reduceDIte]
      refine ⟨fun ⟨_, hadj⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact (hiff.mp hadj).imp
          (fun ⟨hne, hEq⟩ ↦ ⟨fun hr ↦ hne (Subtype.ext hr), congrArg Subtype.val hEq⟩)
          (fun ⟨hne, hEq⟩ ↦ ⟨fun hr ↦ hne (Subtype.ext hr), congrArg Subtype.val hEq⟩)
      · have hadj : (S₁.induce V₁).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hiff.mpr (h.imp
          (fun ⟨hne, hEq⟩ ↦ ⟨fun hr ↦ hne (congrArg Subtype.val hr), Subtype.ext hEq⟩)
          (fun ⟨hne, hEq⟩ ↦ ⟨fun hr ↦ hne (congrArg Subtype.val hr), Subtype.ext hEq⟩))
        exact ⟨(show S₁.Adj u v from hadj).ne, hadj⟩
    · have hpar_u_mem : par u ∈ V₁ := by simp only [par, hu, ↓reduceDIte]; exact (parS ⟨u, hu⟩).2
      simp only [extendSpanningTreeByOut_adj, hu, hv, true_and, false_and, not_true_eq_false,
        not_false_eq_true, false_or]
      refine ⟨fun ⟨_, hEq⟩ ↦ Or.inr ⟨fun hr ↦ hv (hr ▸ r₀.2), by simp [par, hv, hEq]⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · exact (hv (hEq ▸ hpar_u_mem)).elim
      · simp only [par, hv, ↓reduceDIte] at hEq
        exact ⟨fun huv ↦ hv (huv ▸ hu), hEq⟩
    · have hpar_v_mem : par v ∈ V₁ := by simp only [par, hv, ↓reduceDIte]; exact (parS ⟨v, hv⟩).2
      simp only [extendSpanningTreeByOut_adj, hu, hv, false_and, not_false_eq_true,
        not_true_eq_false, true_and, or_false, false_or]
      refine ⟨fun ⟨_, hEq⟩ ↦ Or.inl ⟨fun hr ↦ hu (hr ▸ r₀.2), by simp [par, hu, hEq]⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · simp only [par, hu, ↓reduceDIte] at hEq
        exact ⟨fun huv ↦ hu (huv ▸ hv), hEq⟩
      · exact (hu (hEq ▸ hpar_v_mem)).elim
    · have hout_u : out u ∈ V₁ := out_mem_left_of_notMem hout hu
      have hout_v : out v ∈ V₁ := out_mem_left_of_notMem hout hv
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases (extendSpanningTreeByOut_adj.mp h).2 with ⟨hu', -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact (hu hu').elim
        · exact (hv hout_u).elim
        · exact (hu hout_v).elim
      · rcases h with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · simp only [par, hu, ↓reduceDIte] at hEq; exact (hv (hEq ▸ hout_u)).elim
        · simp only [par, hv, ↓reduceDIte] at hEq; exact (hu (hEq ▸ hout_v)).elim

/-- Combined spanning-tree property `T₁ ≤ G ∧ T₁.IsTree` for `extendSpanningTreeByOut S₁ V₁ out`.
-/
theorem extendSpanningTreeByOut_le_and_isTree {G S₁ : SimpleGraph V} {V₁ V₂ : Set V}
    {out : V → V} (hS₁_le : S₁ ≤ G) (hS₁ : (S₁.induce V₁).IsTree)
    (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) :
    extendSpanningTreeByOut S₁ V₁ out ≤ G ∧ (extendSpanningTreeByOut S₁ V₁ out).IsTree :=
  ⟨extendSpanningTreeByOut_le hS₁_le hout, isTree_extendSpanningTreeByOut hS₁ hout⟩

/-- **CIST assembly from a functional cut orientation**: extending spanning trees `S₁` of `G[V₁]`
and `S₂` of `G[V₂]` by a functional cut orientation `out` of `bipartiteCut G V₁ V₂` produces two
completely independent spanning trees of `G`. -/
theorem areCIST_extendSpanningTreeByOut {G S₁ S₂ : SimpleGraph V} {V₁ V₂ : Set V} {out : V → V}
    (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = Set.univ) (hS₁_le : S₁ ≤ G)
    (hS₁ : (S₁.induce V₁).IsTree) (hS₂_le : S₂ ≤ G) (hS₂ : (S₂.induce V₂).IsTree)
    (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) :
    AreCIST G ![extendSpanningTreeByOut S₁ V₁ out, extendSpanningTreeByOut S₂ V₂ out] := by
  have hunion' : V₂ ∪ V₁ = Set.univ := Set.union_comm V₁ V₂ ▸ hunion
  have hout' : IsFunctionalCutOrientation (bipartiteCut G V₂ V₁) out :=
    bipartiteCut_symm G V₁ V₂ ▸ hout
  refine areCIST_pair_iff.mpr
    ⟨extendSpanningTreeByOut_le hS₁_le hout, isTree_extendSpanningTreeByOut hS₁ hout,
      extendSpanningTreeByOut_le hS₂_le hout', isTree_extendSpanningTreeByOut hS₂ hout', ?_,
      hdisj.mono (internalVertexSet_extendSpanningTreeByOut_subset hdisj hunion hout)
        (internalVertexSet_extendSpanningTreeByOut_subset hdisj.symm hunion' hout')⟩
  rw [← disjoint_edgeSet, Set.disjoint_left, Sym2.forall]
  intro u v h₁ h₂
  rw [mem_edgeSet] at h₁ h₂
  have hcross : ∀ {a b : V}, a ∉ V₁ → b = out a →
      (extendSpanningTreeByOut S₂ V₂ out).Adj a b → False := fun {a b} ha₁ hb h₂' ↦ by
    subst hb
    have ha₂ : a ∈ V₂ := (hunion ▸ Set.mem_univ a).resolve_left ha₁
    have hout_a₁ : out a ∈ V₁ := out_mem_left_of_notMem hout ha₁
    have hout_a_not₂ : out a ∉ V₂ := Set.disjoint_left.mp hdisj hout_a₁
    rcases (extendSpanningTreeByOut_adj.mp h₂').2 with ⟨_, hb₂, -⟩ | ⟨ha_not₂, -⟩ | ⟨_, ha_eq⟩
    · exact hout_a_not₂ hb₂
    · exact ha_not₂ ha₂
    · have hsym : s(a, out a) = s(out a, out (out a)) := by
        nth_rw 1 [ha_eq]; exact Sym2.eq_swap
      exact ha₁ ((isFunctionalCutOrientation_iff.mp hout).2 hsym ▸ hout_a₁)
  rcases (extendSpanningTreeByOut_adj.mp h₁).2 with ⟨hu₁, hv₁, -⟩ | ⟨hu₁, hEq⟩ | ⟨hv₁, hEq⟩
  · have hu_not₂ : u ∉ V₂ := Set.disjoint_left.mp hdisj hu₁
    have hv_not₂ : v ∉ V₂ := Set.disjoint_left.mp hdisj hv₁
    rcases (extendSpanningTreeByOut_adj.mp h₂).2 with ⟨hu₂, -⟩ | ⟨-, hv_eq⟩ | ⟨-, hu_eq⟩
    · exact hu_not₂ hu₂
    · exact hv_not₂ (hv_eq ▸ out_mem_left_of_notMem hout' hu_not₂)
    · exact hu_not₂ (hu_eq ▸ out_mem_left_of_notMem hout' hv_not₂)
  · exact hcross hu₁ hEq h₂
  · exact hcross hv₁ hEq h₂.symm

/-- Exact-equality criterion: `internalVertexSet (extendSpanningTreeByOut S₁ V₁ out) = V₁` holds
if and only if every `u ∈ V₁` is an internal vertex of `extendSpanningTreeByOut S₁ V₁ out`. -/
theorem internalVertexSet_extendSpanningTreeByOut_eq_iff {G S₁ : SimpleGraph V} {V₁ V₂ : Set V}
    {out : V → V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = Set.univ)
    (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) :
    internalVertexSet (extendSpanningTreeByOut S₁ V₁ out) = V₁ ↔
      ∀ u ∈ V₁, IsInternalVertex (extendSpanningTreeByOut S₁ V₁ out) u :=
  ⟨fun hEq _ hu ↦ mem_internalVertexSet_iff.mp (hEq.symm ▸ hu), fun hall ↦
    Set.Subset.antisymm (internalVertexSet_extendSpanningTreeByOut_subset hdisj hunion hout)
      fun u hu ↦ mem_internalVertexSet_iff.mpr (hall u hu)⟩

/-- Sufficient condition for `internalVertexSet (extendSpanningTreeByOut S₁ V₁ out) = V₁`: `V₁` is
nontrivial (`|V₁| ≥ 2`) and every leaf vertex `u` of `S₁.induce V₁` receives at least one incoming
cut edge `out v = u` from `v ∈ V₂`. -/
theorem internalVertexSet_extendSpanningTreeByOut_eq_of_nontrivial {G S₁ : SimpleGraph V}
    {V₁ V₂ : Set V} {out : V → V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = Set.univ)
    (hS₁ : (S₁.induce V₁).IsTree)
    (hout : IsFunctionalCutOrientation (bipartiteCut G V₁ V₂) out) (hnt : V₁.Nontrivial)
    (hin : ∀ (u : V) (hu : u ∈ V₁),
      IsLeafVertex (S₁.induce V₁) ⟨u, hu⟩ → ∃ v ∈ V₂, out v = u) :
    internalVertexSet (extendSpanningTreeByOut S₁ V₁ out) = V₁ := by
  rw [internalVertexSet_extendSpanningTreeByOut_eq_iff hdisj hunion hout]
  have : Nontrivial V₁ := Set.nontrivial_coe_sort.mpr hnt
  intro u hu
  by_cases hl : IsLeafVertex (S₁.induce V₁) ⟨u, hu⟩
  · have hl' : (S₁.induce V₁).IsLeaf ⟨u, hu⟩ :=
      (isLeafVertex_iff_isLeaf_of_connected hS₁.connected).mp hl
    obtain ⟨⟨w, hw⟩, huw, -⟩ := isLeaf_iff.mp hl'
    obtain ⟨v, hv₂, hvu⟩ := hin u hu hl
    have hv₁ : v ∉ V₁ := Set.disjoint_right.mp hdisj hv₂
    have hadj_w : (extendSpanningTreeByOut S₁ V₁ out).Adj u w :=
      extendSpanningTreeByOut_adj.mpr ⟨(show S₁.Adj u w from huw).ne, Or.inl ⟨hu, hw, huw⟩⟩
    have hadj_v : (extendSpanningTreeByOut S₁ V₁ out).Adj u v :=
      extendSpanningTreeByOut_adj.mpr
        ⟨fun hEq ↦ hv₁ (hEq ▸ hu), Or.inr (Or.inr ⟨hv₁, hvu.symm⟩)⟩
    exact isInternalVertex_iff.mpr ⟨w, v, fun hEq ↦ hv₁ (hEq ▸ hw), hadj_w, hadj_v⟩
  · have hi : IsInternalVertex (S₁.induce V₁) ⟨u, hu⟩ :=
      not_not.mp (isLeafVertex_iff.not.mp hl)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hua, hub⟩ := isInternalVertex_iff.mp hi
    exact isInternalVertex_iff.mpr
      ⟨a, b, fun hEq ↦ hab (Subtype.ext hEq),
        extendSpanningTreeByOut_adj.mpr ⟨(show S₁.Adj u a from hua).ne, Or.inl ⟨hu, ha, hua⟩⟩,
        extendSpanningTreeByOut_adj.mpr ⟨(show S₁.Adj u b from hub).ne, Or.inl ⟨hu, hb, hub⟩⟩⟩

end FunctionalCutAndAssembly

/-! ### 4. Araki's Partition Theorem and the 5-Vertex Ear-Graph Sharpness Witness -/

section ArakiTheorem

variable {V : Type*}

private def liftInducedSubgraph (U : Set V) (K : SimpleGraph U) : SimpleGraph V where
  Adj u v := ∃ (hu : u ∈ U) (hv : v ∈ U), K.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ K.loopless.irrefl _ h⟩

private lemma liftInducedSubgraph_le {G : SimpleGraph V} {U : Set V} {K : SimpleGraph U}
    (hle : K ≤ G.induce U) : liftInducedSubgraph U K ≤ G :=
  fun _ _ ⟨_, _, hadj⟩ ↦ hle hadj

private lemma induce_liftInducedSubgraph_eq (U : Set V) (K : SimpleGraph U) :
    (liftInducedSubgraph U K).induce U = K := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; simp [liftInducedSubgraph, hu, hv]

/-- Given an Araki partition `(V₁, V₂)` of a finite simple graph `G`, there exist two completely
independent spanning trees `T₁, T₂` of `G` with `internalVertexSet T₁ ⊆ V₁` and
`internalVertexSet T₂ ⊆ V₂`. -/
theorem IsArakiPartition.exists_areCIST_internalVertexSet_subset [Finite V]
    {G : SimpleGraph V} {V₁ V₂ : Set V} (hP : IsArakiPartition G V₁ V₂) :
    ∃ T₁ T₂ : SimpleGraph V,
      AreCIST G ![T₁, T₂] ∧ internalVertexSet T₁ ⊆ V₁ ∧ internalVertexSet T₂ ⊆ V₂ := by
  have hp := isArakiPartition_iff.mp hP
  obtain ⟨K₁, hK₁_le, hK₁_tree⟩ := hp.2.2.1.exists_spanning_tree
  obtain ⟨K₂, hK₂_le, hK₂_tree⟩ := hp.2.2.2.1.exists_spanning_tree
  obtain ⟨out, hout⟩ :=
    not_hasTreeComponent_iff_exists_isFunctionalCutOrientation.mp hp.2.2.2.2
  let S₁ := liftInducedSubgraph V₁ K₁
  let S₂ := liftInducedSubgraph V₂ K₂
  have hS₁ : (S₁.induce V₁).IsTree :=
    (induce_liftInducedSubgraph_eq V₁ K₁).symm ▸ hK₁_tree
  have hS₂ : (S₂.induce V₂).IsTree :=
    (induce_liftInducedSubgraph_eq V₂ K₂).symm ▸ hK₂_tree
  have hunion' : V₂ ∪ V₁ = Set.univ := Set.union_comm V₁ V₂ ▸ hp.2.1
  have hout' : IsFunctionalCutOrientation (bipartiteCut G V₂ V₁) out :=
    bipartiteCut_symm G V₁ V₂ ▸ hout
  exact ⟨extendSpanningTreeByOut S₁ V₁ out, extendSpanningTreeByOut S₂ V₂ out,
    areCIST_extendSpanningTreeByOut hp.1 hp.2.1
      (liftInducedSubgraph_le hK₁_le) hS₁ (liftInducedSubgraph_le hK₂_le) hS₂ hout,
    internalVertexSet_extendSpanningTreeByOut_subset hp.1 hp.2.1 hout,
    internalVertexSet_extendSpanningTreeByOut_subset hp.1.symm hunion' hout'⟩

/-- **Araki's Theorem (2014)**: a finite nontrivial simple graph `G` admits `2` completely
independent spanning trees if and only if `G` admits an Araki partition `(V₁, V₂)`. -/
theorem hasCIST_two_iff_exists_isArakiPartition [Finite V] [Nontrivial V] {G : SimpleGraph V} :
    HasCIST G 2 ↔ ∃ V₁ V₂ : Set V, IsArakiPartition G V₁ V₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨V₁, V₂, hP⟩ ↦ ?_⟩
  · classical
    let _ : Fintype V := Fintype.ofFinite V
    have hedge := h.mul_pred_card_le_ncard_edgeSet
    have htop_le : G.edgeSet.ncard ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
      exact Finset.card_le_card (edgeFinset_mono le_top)
    rw [card_edgeFinset_top_eq_card_choose_two] at htop_le
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    have hcard4 : 4 ≤ Fintype.card V := by
      by_contra hlt4
      have hcases : Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
      rcases hcases with hc | hc <;> rw [hc] at hedge htop_le <;>
        simp only [Nat.choose] at hedge htop_le <;> omega
    have hcard3 : 3 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
    obtain ⟨T, hT⟩ := hasCIST_iff.mp h
    have hpair : AreCIST G ![T 0, T 1] := by
      convert hT using 1; ext i; fin_cases i <;> rfl
    obtain ⟨hle₁, htr₁, hle₂, htr₂, hdisj_T, hint⟩ := areCIST_pair_iff.mp hpair
    let T₁ := T 0
    let T₂ := T 1
    let V₂ : Set V := internalVertexSet T₂
    let V₁ : Set V := V₂ᶜ
    have hnl₁ : internalVertexSet T₁ = {x | T₁.IsNonLeaf x} :=
      internalVertexSet_eq_setOf_isNonLeaf T₁
    have hnl₂ : V₂ = {x | T₂.IsNonLeaf x} := internalVertexSet_eq_setOf_isNonLeaf T₂
    have hnl₁_compl : internalVertexSet T₁ = T₁.leafSetᶜ := by
      rw [hnl₁]; ext x
      rw [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_leafSet_iff]
      exact isNonLeaf_iff_not_isLeaf htr₁.connected
    have hnl₂_compl : V₂ = T₂.leafSetᶜ := by
      rw [hnl₂]; ext x
      rw [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_leafSet_iff]
      exact isNonLeaf_iff_not_isLeaf htr₂.connected
    have hV₁_leaf₂ : V₁ = T₂.leafSet := by
      rw [show V₁ = V₂ᶜ from rfl, hnl₂_compl, compl_compl]
    have hV₂_sub_leaf₁ : V₂ ⊆ T₁.leafSet := fun v hv ↦ by
      have hnot_nl₁ : v ∉ internalVertexSet T₁ := Set.disjoint_right.mp hint hv
      rw [hnl₁_compl, Set.mem_compl_iff] at hnot_nl₁
      exact not_not.mp hnot_nl₁
    have hconn₂ : (G.induce V₂).Connected := by
      have hconn_T₂ : (T₂.induce V₂).Connected :=
        hnl₂_compl ▸ (htr₂.isTree_induce_compl_leafSet hcard3).connected
      exact hconn_T₂.mono fun _ _ hadj ↦ hle₂ hadj
    have hconn₁ : (G.induce V₁).Connected := by
      have hconn_core₁ : (T₁.induce (internalVertexSet T₁)).Connected :=
        hnl₁_compl ▸ (htr₁.isTree_induce_compl_leafSet hcard3).connected
      have hsub_nl₁ : internalVertexSet T₁ ⊆ V₁ := fun u hu ↦ Set.disjoint_left.mp hint hu
      obtain ⟨⟨r₁, hr₁⟩⟩ := hconn_core₁.nonempty
      have : Nonempty V₁ := ⟨⟨r₁, hsub_nl₁ hr₁⟩⟩
      let hom : T₁.induce (internalVertexSet T₁) →g T₁.induce V₁ :=
        ⟨fun x ↦ ⟨x.1, hsub_nl₁ x.2⟩, fun hadj ↦ hadj⟩
      have hreach_core : ∀ (u : V) (hu : u ∈ internalVertexSet T₁),
          (T₁.induce V₁).Reachable ⟨u, hsub_nl₁ hu⟩ ⟨r₁, hsub_nl₁ hr₁⟩ :=
        fun u hu ↦ (hconn_core₁ ⟨u, hu⟩ ⟨r₁, hr₁⟩).map hom
      have hconn_T₁ : (T₁.induce V₁).Connected := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have hr_to : ∀ (z : V) (hz : z ∈ V₁),
            (T₁.induce V₁).Reachable ⟨z, hz⟩ ⟨r₁, hsub_nl₁ hr₁⟩ := fun z hz ↦ by
          by_cases hznl : z ∈ internalVertexSet T₁
          · exact hreach_core z hznl
          · have hzl : T₁.IsLeaf z := by
              rw [hnl₁_compl, Set.mem_compl_iff] at hznl; exact not_not.mp hznl
            obtain ⟨w, hzw, -⟩ := isLeaf_iff.mp hzl
            have hwnl : w ∈ internalVertexSet T₁ := by
              rw [hnl₁]
              exact htr₁.connected.isNonLeaf_of_adj_isLeaf hcard3 hzw.symm hzl
            have hadj_ind : (T₁.induce V₁).Adj ⟨z, hz⟩ ⟨w, hsub_nl₁ hwnl⟩ := hzw
            exact hadj_ind.reachable.trans (hreach_core w hwnl)
        exact (hr_to x hx).trans (hr_to y hy).symm⟩
      exact hconn_T₁.mono fun _ _ hadj ↦ hle₁ hadj
    have hp₂ : ∀ u ∈ V₁, ∃ v ∈ V₂, T₂.Adj u v := fun u hu ↦ by
      have hul : T₂.IsLeaf u := mem_leafSet_iff.mp (hV₁_leaf₂ ▸ hu)
      obtain ⟨v, huv, -⟩ := isLeaf_iff.mp hul
      have hvnl : v ∈ V₂ := by
        rw [hnl₂]
        exact htr₂.connected.isNonLeaf_of_adj_isLeaf hcard3 huv.symm hul
      exact ⟨v, hvnl, huv⟩
    have hp₁ : ∀ v ∈ V₂, ∃ u ∈ V₁, T₁.Adj v u := fun v hv ↦ by
      have hvl : T₁.IsLeaf v := mem_leafSet_iff.mp (hV₂_sub_leaf₁ hv)
      obtain ⟨u, hvu, -⟩ := isLeaf_iff.mp hvl
      have hunl : u ∈ internalVertexSet T₁ := by
        rw [hnl₁]
        exact htr₁.connected.isNonLeaf_of_adj_isLeaf hcard3 hvu.symm hvl
      exact ⟨u, Set.disjoint_left.mp hint hunl, hvu⟩
    let out (x : V) : V :=
      if hx : x ∈ V₁ then (hp₂ x hx).choose
      else (hp₁ x (Set.notMem_compl_iff.mp hx)).choose
    have hnot_tree : ¬ HasTreeComponent (bipartiteCut G V₁ V₂) := by
      refine not_hasTreeComponent_iff_exists_isFunctionalCutOrientation.mpr ⟨out, ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ V₁
        · have hs := (hp₂ x hx).choose_spec
          have hox : out x = (hp₂ x hx).choose := by simp [out, hx]
          rw [bipartiteCut_adj, hox]
          exact ⟨hle₂ hs.2, Or.inl ⟨hx, hs.1⟩⟩
        · have hx₂ : x ∈ V₂ := Set.notMem_compl_iff.mp hx
          have hs := (hp₁ x hx₂).choose_spec
          have hox : out x = (hp₁ x hx₂).choose := by simp [out, hx]
          rw [bipartiteCut_adj, hox]
          exact ⟨hle₁ hs.2, Or.inr ⟨hx₂, hs.1⟩⟩
      · intro x y hEq
        have hEq' : s(x, out x) = s(y, out y) := hEq
        by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁
        · have hox : out x ∉ V₁ := by
            simp only [out, hx, ↓reduceDIte]; exact fun hmem ↦ hmem (hp₂ x hx).choose_spec.1
          rcases Sym2.eq_iff.mp hEq' with ⟨rfl, -⟩ | ⟨-, hoy⟩
          · rfl
          · exact ((hoy ▸ hox) hy).elim
        · have he₂ : s(x, out x) ∈ T₂.edgeSet := by
            simp only [out, hx, ↓reduceDIte, mem_edgeSet]; exact (hp₂ x hx).choose_spec.2
          have he₁ : s(y, out y) ∈ T₁.edgeSet := by
            simp only [out, hy, ↓reduceDIte, mem_edgeSet]
            exact (hp₁ y (Set.notMem_compl_iff.mp hy)).choose_spec.2
          rw [← hEq'] at he₁
          exact (Set.disjoint_left.mp (disjoint_edgeSet.mpr hdisj_T) he₁ he₂).elim
        · have he₁ : s(x, out x) ∈ T₁.edgeSet := by
            simp only [out, hx, ↓reduceDIte, mem_edgeSet]
            exact (hp₁ x (Set.notMem_compl_iff.mp hx)).choose_spec.2
          have he₂ : s(y, out y) ∈ T₂.edgeSet := by
            simp only [out, hy, ↓reduceDIte, mem_edgeSet]; exact (hp₂ y hy).choose_spec.2
          rw [← hEq'] at he₂
          exact (Set.disjoint_left.mp (disjoint_edgeSet.mpr hdisj_T) he₁ he₂).elim
        · have hox : out x ∈ V₁ := by
            simp only [out, hx, ↓reduceDIte]
            exact (hp₁ x (Set.notMem_compl_iff.mp hx)).choose_spec.1
          rcases Sym2.eq_iff.mp hEq' with ⟨rfl, -⟩ | ⟨-, hoy⟩
          · rfl
          · exact (hy (hoy ▸ hox)).elim
    exact ⟨V₁, V₂, isArakiPartition_iff.mpr
      ⟨disjoint_compl_left, Set.compl_union_self V₂, hconn₁, hconn₂, hnot_tree⟩⟩
  · obtain ⟨T₁, T₂, hT, -⟩ := hP.exists_areCIST_internalVertexSet_subset
    exact hasCIST_iff.mpr ⟨![T₁, T₂], hT⟩

/-- The `5`-vertex **Araki ear graph** on `Fin 5`: a `K₄` clique on `{0, 1, 2, 3}` together with
an ear vertex `4` adjacent solely to `0` and `2`. -/
def arakiEarGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u.1 < 4 ∧ v.1 < 4 ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(2, 4))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hu, hv⟩ | h04 | h24
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h04))
    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h24))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.arakiEarGraph`. -/
theorem arakiEarGraph_def (u v : Fin 5) :
    arakiEarGraph.Adj u v =
      (u ≠ v ∧ (u.1 < 4 ∧ v.1 < 4 ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(2, 4))) := by rfl

@[simp, grind =]
theorem arakiEarGraph_adj {u v : Fin 5} :
    arakiEarGraph.Adj u v ↔
      u ≠ v ∧ (u.1 < 4 ∧ v.1 < 4 ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(2, 4)) := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.arakiEarGraph`. -/
instance instDecidableRelArakiEarGraphAdj : DecidableRel arakiEarGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (u.1 < 4 ∧ v.1 < 4 ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(2, 4))) arakiEarGraph_adj.symm

/-- `arakiEarGraph` is connected. -/
theorem connected_arakiEarGraph : arakiEarGraph.Connected := by
  have hr : ∀ u : Fin 5, arakiEarGraph.Reachable u 0 := fun u ↦
    if hu0 : u = 0 then hu0 ▸ .rfl
    else Adj.reachable (by fin_cases u <;> first | exact (hu0 rfl).elim | decide)
  exact ⟨fun u v ↦ (hr u).trans (hr v).symm⟩

/-- `arakiEarGraph` is `2`-vertex-connected: deleting any single vertex `x : Fin 5` leaves a
connected `4`-vertex induced subgraph. -/
theorem connected_induce_compl_singleton_arakiEarGraph (x : Fin 5) :
    (arakiEarGraph.induce ({x}ᶜ : Set (Fin 5))).Connected := by
  by_cases hx0 : x = 0
  · subst hx0
    have h2 : (2 : Fin 5) ∈ ({0}ᶜ : Set (Fin 5)) := by decide
    have : Nonempty ({0}ᶜ : Set (Fin 5)) := ⟨⟨2, h2⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    have hr : ∀ (w : Fin 5) (hw : w ∈ ({0}ᶜ : Set (Fin 5))),
        (arakiEarGraph.induce ({0}ᶜ : Set (Fin 5))).Reachable ⟨w, hw⟩ ⟨2, h2⟩ := fun w hw ↦ by
      by_cases hw2 : w = 2
      · subst hw2; exact .rfl
      · have hadj : arakiEarGraph.Adj w 2 := by fin_cases w <;> simp_all
        exact Adj.reachable hadj
    exact (hr u hu).trans (hr v hv).symm
  · have h0 : (0 : Fin 5) ∈ ({x}ᶜ : Set (Fin 5)) := Ne.symm hx0
    have : Nonempty ({x}ᶜ : Set (Fin 5)) := ⟨⟨0, h0⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    have hr : ∀ (w : Fin 5) (hw : w ∈ ({x}ᶜ : Set (Fin 5))),
        (arakiEarGraph.induce ({x}ᶜ : Set (Fin 5))).Reachable ⟨w, hw⟩ ⟨0, h0⟩ := fun w hw ↦ by
      by_cases hw0 : w = 0
      · subst hw0; exact .rfl
      · have hadj : arakiEarGraph.Adj w 0 := by
          fin_cases w <;> first | exact (hw0 rfl).elim | decide
        exact Adj.reachable hadj
    exact (hr u hu).trans (hr v hv).symm

/-- `({0, 1, 4}, {2, 3})` is an Araki partition of `arakiEarGraph`. -/
theorem isArakiPartition_arakiEarGraph :
    IsArakiPartition arakiEarGraph ({0, 1, 4} : Set (Fin 5)) ({2, 3} : Set (Fin 5)) := by
  rw [isArakiPartition_iff]
  let V₁ : Set (Fin 5) := {0, 1, 4}
  let V₂ : Set (Fin 5) := {2, 3}
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx₁ hx₂; fin_cases x <;> simp_all
  · ext x; fin_cases x <;> simp
  · have h0 : (0 : Fin 5) ∈ V₁ := by simp [V₁]
    have : Nonempty V₁ := ⟨⟨0, h0⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    have hr : ∀ (w : Fin 5) (hw : w ∈ V₁),
        (arakiEarGraph.induce V₁).Reachable ⟨w, hw⟩ ⟨0, h0⟩ := fun w hw ↦ by
      fin_cases w
      · exact .rfl
      · exact Adj.reachable (by decide : arakiEarGraph.Adj 1 0)
      · simp [V₁] at hw
      · simp [V₁] at hw
      · exact Adj.reachable (by decide : arakiEarGraph.Adj 4 0)
    exact (hr u hu).trans (hr v hv).symm
  · have h2 : (2 : Fin 5) ∈ V₂ := by simp [V₂]
    have : Nonempty V₂ := ⟨⟨2, h2⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    have hr : ∀ (w : Fin 5) (hw : w ∈ V₂),
        (arakiEarGraph.induce V₂).Reachable ⟨w, hw⟩ ⟨2, h2⟩ := fun w hw ↦ by
      fin_cases w
      · simp [V₂] at hw
      · simp [V₂] at hw
      · exact .rfl
      · exact Adj.reachable (by decide : arakiEarGraph.Adj 3 2)
      · simp [V₂] at hw
    exact (hr u hu).trans (hr v hv).symm
  · refine not_hasTreeComponent_iff_exists_isFunctionalCutOrientation.mpr ⟨![2, 3, 1, 0, 2], ?_⟩
    rw [isFunctionalCutOrientation_iff]
    refine ⟨fun u ↦ ?_, fun u v hEq ↦ ?_⟩
    · fin_cases u <;> simp
    · fin_cases u <;> fin_cases v <;> simp_all

/-- `arakiEarGraph` admits `2` completely independent spanning trees. -/
theorem hasCIST_arakiEarGraph_two : HasCIST arakiEarGraph 2 :=
  hasCIST_two_iff_exists_isArakiPartition.mpr ⟨{0, 1, 4}, {2, 3}, isArakiPartition_arakiEarGraph⟩

/-- **Sharpness of `internalVertexSet Tᵢ ⊆ Vᵢ` in Araki's Theorem**: for *every* pair
`(T₁, T₂)` of completely independent spanning trees of `arakiEarGraph`, the degree-`2` vertex
`(4 : Fin 5)` is a leaf vertex in both trees (`¬ IsInternalVertex T₁ 4` and
`¬ IsInternalVertex T₂ 4`). -/
theorem not_isInternalVertex_four_of_areCIST_arakiEarGraph (T₁ T₂ : SimpleGraph (Fin 5))
    (h : AreCIST arakiEarGraph ![T₁, T₂]) :
    ¬ IsInternalVertex T₁ 4 ∧ ¬ IsInternalVertex T₂ 4 := by
  have hdeg4 : arakiEarGraph.degree 4 = 2 := by decide
  refine ⟨fun h4₁ ↦ ?_, fun h4₂ ↦ ?_⟩
  · have hle := h.add_one_le_degree_of_isInternalVertex (i₀ := (0 : Fin 2)) (x := (4 : Fin 5)) h4₁
    rw [hdeg4] at hle; omega
  · have hle := h.add_one_le_degree_of_isInternalVertex (i₀ := (1 : Fin 2)) (x := (4 : Fin 5)) h4₂
    rw [hdeg4] at hle; omega

/-- No pair `(T₁, T₂)` of completely independent spanning trees of `arakiEarGraph` covers `Fin 5`
with its internal-vertex sets (`internalVertexSet T₁ ∪ internalVertexSet T₂ ≠ Set.univ`). -/
theorem internalVertexSet_union_ne_univ_of_areCIST_arakiEarGraph (T₁ T₂ : SimpleGraph (Fin 5))
    (h : AreCIST arakiEarGraph ![T₁, T₂]) :
    internalVertexSet T₁ ∪ internalVertexSet T₂ ≠ Set.univ := fun huniv ↦
  let ⟨h₁, h₂⟩ := not_isInternalVertex_four_of_areCIST_arakiEarGraph T₁ T₂ h
  (huniv ▸ Set.mem_univ (4 : Fin 5)).elim h₁ h₂

/-- No pair `(T₁, T₂)` of completely independent spanning trees of `arakiEarGraph` realizes the
Araki partition `({0, 1, 4}, {2, 3})` with exact internal-set equality. -/
theorem not_internalVertexSet_eq_parts_of_areCIST_arakiEarGraph (T₁ T₂ : SimpleGraph (Fin 5))
    (h : AreCIST arakiEarGraph ![T₁, T₂]) :
    ¬ (internalVertexSet T₁ = {0, 1, 4} ∧ internalVertexSet T₂ = {2, 3}) := fun ⟨h₁, _⟩ ↦
  (not_isInternalVertex_four_of_areCIST_arakiEarGraph T₁ T₂ h).1
    (by rw [← mem_internalVertexSet_iff, h₁]; simp)

/-- For *any* partition `V₁ ⊔ V₂ = Set.univ` of `Fin 5` and any CIST pair `(T₁, T₂)` of
`arakiEarGraph`, exact equality `internalVertexSet T₁ = V₁ ∧ internalVertexSet T₂ = V₂` fails. -/
theorem not_exists_partition_internalVertexSet_eq_of_areCIST_arakiEarGraph :
    ¬ ∃ (V₁ V₂ : Set (Fin 5)), V₁ ∪ V₂ = Set.univ ∧
      ∃ T₁ T₂ : SimpleGraph (Fin 5), AreCIST arakiEarGraph ![T₁, T₂] ∧
        internalVertexSet T₁ = V₁ ∧ internalVertexSet T₂ = V₂ := by
  rintro ⟨V₁, V₂, hunion, T₁, T₂, hCIST, h₁, h₂⟩
  apply internalVertexSet_union_ne_univ_of_areCIST_arakiEarGraph T₁ T₂ hCIST
  rw [h₁, h₂, hunion]

end ArakiTheorem

/-! ### 5. Multi-Slice and Cartesian-Product Lifting of Araki Partitions -/

section SliceLifting

private lemma connected_preimage_of_slices {V W S : Type*} [Nonempty S] {G : SimpleGraph V}
    {G' : SimpleGraph W} {π : W → S} {φ : W → V} (hbij : Bijective fun w ↦ (π w, φ w))
    (hslice : ∀ u v, π u = π v → (G'.Adj u v ↔ G.Adj (φ u) (φ v))) {U : Set V}
    (hU : (G.induce U).Connected)
    (hconnQ : (_root_.SimpleGraph.fromRel fun σ τ : S ↦
      ∃ u v : W, π u = σ ∧ π v = τ ∧ u ∈ φ ⁻¹' U ∧ v ∈ φ ⁻¹' U ∧ G'.Adj u v).Preconnected) :
    (G'.induce (φ ⁻¹' U)).Connected := by
  let e : W ≃ S × V := Equiv.ofBijective (fun w ↦ (π w, φ w)) hbij
  have hπ_symm : ∀ σ x, π (e.symm (σ, x)) = σ := fun σ x ↦
    congrArg Prod.fst (e.apply_symm_apply (σ, x))
  have hφ_symm : ∀ σ x, φ (e.symm (σ, x)) = x := fun σ x ↦
    congrArg Prod.snd (e.apply_symm_apply (σ, x))
  have intra : ∀ (σ : S) (a b : φ ⁻¹' U), π a.1 = σ → π b.1 = σ →
      (G'.induce (φ ⁻¹' U)).Reachable a b := fun σ a b ha hb ↦ by
    let emb : G.induce U →g G'.induce (φ ⁻¹' U) :=
      { toFun := fun x ↦ ⟨e.symm (σ, x.1), by
          change φ (e.symm (σ, x.1)) ∈ U; rw [hφ_symm]; exact x.2⟩
        map_rel' := fun {x y} hadj ↦ by
          change G'.Adj (e.symm (σ, x.1)) (e.symm (σ, y.1))
          rw [hslice _ _ ((hπ_symm σ x.1).trans (hπ_symm σ y.1).symm), hφ_symm, hφ_symm]
          exact hadj }
    have ha_eq : emb ⟨φ a.1, a.2⟩ = a :=
      Subtype.ext (by change e.symm (σ, φ a.1) = a.1; rw [← ha]; exact e.symm_apply_apply a.1)
    have hb_eq : emb ⟨φ b.1, b.2⟩ = b :=
      Subtype.ext (by change e.symm (σ, φ b.1) = b.1; rw [← hb]; exact e.symm_apply_apply b.1)
    exact ha_eq ▸ hb_eq ▸ (hU ⟨φ a.1, a.2⟩ ⟨φ b.1, b.2⟩).map emb
  obtain ⟨σ₀⟩ := ‹Nonempty S›
  obtain ⟨⟨x₀, hx₀⟩⟩ := hU.nonempty
  have : Nonempty (φ ⁻¹' U) :=
    ⟨⟨e.symm (σ₀, x₀), by change φ (e.symm (σ₀, x₀)) ∈ U; rwa [hφ_symm]⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨q⟩ := hconnQ (π a.1) (π b.1)
  suffices ∀ {σ τ : S},
      (_root_.SimpleGraph.fromRel fun σ τ : S ↦
        ∃ u v : W, π u = σ ∧ π v = τ ∧ u ∈ φ ⁻¹' U ∧ v ∈ φ ⁻¹' U ∧ G'.Adj u v).Walk σ τ →
      ∀ (a b : φ ⁻¹' U), π a.1 = σ → π b.1 = τ → (G'.induce (φ ⁻¹' U)).Reachable a b from
    this q a b rfl rfl
  intro σ τ w
  induction w with
  | nil => exact fun a b ha hb ↦ intra _ a b ha hb
  | @cons s₁ s₂ _ hstep _ ih =>
    intro a b ha hb
    obtain ⟨u, v, hπu, hπv, huU, hvU, huv⟩ :
        ∃ u v : W, π u = s₁ ∧ π v = s₂ ∧ u ∈ φ ⁻¹' U ∧ v ∈ φ ⁻¹' U ∧ G'.Adj u v := by
      rcases hstep.2 with ⟨u, v, h1, h2, h3, h4, h5⟩ | ⟨u, v, h1, h2, h3, h4, h5⟩
      · exact ⟨u, v, h1, h2, h3, h4, h5⟩
      · exact ⟨v, u, h2, h1, h4, h3, h5.symm⟩
    have hr₁ : (G'.induce (φ ⁻¹' U)).Reachable a ⟨u, huU⟩ := intra s₁ a ⟨u, huU⟩ ha hπu
    have hadj_uv : (G'.induce (φ ⁻¹' U)).Adj ⟨u, huU⟩ ⟨v, hvU⟩ := huv
    exact hr₁.trans (hadj_uv.reachable.trans (ih ⟨v, hvU⟩ b hπv hb))

/-- **Multi-slice lifting of Araki partitions**: if `(π, φ) : W → S × V` decomposes `G'` into
slices isomorphic to `G` (`hslice`), cross-slice edges of `G'` preserve membership in `φ ⁻¹' V₁`
(`hcut`), and the slice-quotient graphs inside `φ ⁻¹' V₁` and `φ ⁻¹' V₂` are preconnected, then any
Araki partition `(V₁, V₂)` of `G` pulls back to an Araki partition `(φ ⁻¹' V₁, φ ⁻¹' V₂)` of
`G'`. -/
theorem IsArakiPartition.preimage_of_slices {V W S : Type*} [Finite V] [Finite S] [Nonempty S]
    {G : SimpleGraph V} {G' : SimpleGraph W} {V₁ V₂ : Set V} (π : W → S) (φ : W → V)
    (hbij : Bijective fun w ↦ (π w, φ w))
    (hslice : ∀ u v, π u = π v → (G'.Adj u v ↔ G.Adj (φ u) (φ v)))
    (hcut : ∀ u v, G'.Adj u v → π u ≠ π v → (φ u ∈ V₁ ↔ φ v ∈ V₁))
    (hconn₁ : (_root_.SimpleGraph.fromRel fun σ τ : S ↦
      ∃ u v : W, π u = σ ∧ π v = τ ∧ u ∈ φ ⁻¹' V₁ ∧ v ∈ φ ⁻¹' V₁ ∧ G'.Adj u v).Preconnected)
    (hconn₂ : (_root_.SimpleGraph.fromRel fun σ τ : S ↦
      ∃ u v : W, π u = σ ∧ π v = τ ∧ u ∈ φ ⁻¹' V₂ ∧ v ∈ φ ⁻¹' V₂ ∧ G'.Adj u v).Preconnected)
    (hP : IsArakiPartition G V₁ V₂) :
    IsArakiPartition G' (φ ⁻¹' V₁) (φ ⁻¹' V₂) := by
  have hp := isArakiPartition_iff.mp hP
  let W₁ : Set W := φ ⁻¹' V₁
  let W₂ : Set W := φ ⁻¹' V₂
  have hunionW : W₁ ∪ W₂ = Set.univ := by rw [← Set.preimage_union, hp.2.1, Set.preimage_univ]
  rw [isArakiPartition_iff]
  refine ⟨hp.1.preimage φ, hunionW, connected_preimage_of_slices hbij hslice hp.2.2.1 hconn₁,
    connected_preimage_of_slices hbij hslice hp.2.2.2.1 hconn₂, ?_⟩
  let e : W ≃ S × V := Equiv.ofBijective (fun w ↦ (π w, φ w)) hbij
  have : Finite W := Finite.of_equiv (S × V) e.symm
  obtain ⟨out, hout⟩ :=
    not_hasTreeComponent_iff_exists_isFunctionalCutOrientation.mp hp.2.2.2.2
  have hout' := isFunctionalCutOrientation_iff.mp hout
  have hbcut_iff : ∀ u v : W,
      (bipartiteCut G' W₁ W₂).Adj u v ↔
        π u = π v ∧ (bipartiteCut G V₁ V₂).Adj (φ u) (φ v) := fun u v ↦ by
    rw [bipartiteCut_adj, bipartiteCut_adj]
    refine ⟨fun ⟨hadj', hside⟩ ↦ ?_, fun ⟨hπ, hadj, hside⟩ ↦ ⟨(hslice u v hπ).mpr hadj, hside⟩⟩
    have hπ : π u = π v := by
      by_contra hne
      have hsame := hcut u v hadj' hne
      rcases hside with ⟨hu₁, hv₂⟩ | ⟨hu₂, hv₁⟩
      · exact Set.disjoint_left.mp hp.1 (hsame.mp hu₁) hv₂
      · exact Set.disjoint_left.mp hp.1 (hsame.mpr hv₁) hu₂
    exact ⟨hπ, (hslice u v hπ).mp hadj', hside⟩
  let out' (w : W) : W := e.symm (π w, out (φ w))
  have hπ_out' : ∀ w, π (out' w) = π w := fun w ↦
    congrArg Prod.fst (e.apply_symm_apply (π w, out (φ w)))
  have hφ_out' : ∀ w, φ (out' w) = out (φ w) := fun w ↦
    congrArg Prod.snd (e.apply_symm_apply (π w, out (φ w)))
  refine not_hasTreeComponent_iff_exists_isFunctionalCutOrientation.mpr
    ⟨out', isFunctionalCutOrientation_iff.mpr ⟨fun w ↦ ?_, ?_⟩⟩
  · rw [hbcut_iff, hπ_out', hφ_out']
    exact ⟨rfl, hout'.1 (φ w)⟩
  · intro u v hEq
    have hπEq : π u = π v := by
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, -⟩ | ⟨hu, -⟩
      · rfl
      · rw [hu, hπ_out']
    have hφSym : s(φ u, out (φ u)) = s(φ v, out (φ v)) := by
      simpa only [Sym2.map_mk, hφ_out'] using congrArg (Sym2.map φ) hEq
    exact e.injective (Prod.ext hπEq (hout'.2 hφSym))

/-- **Cartesian-product lifting of Araki partitions**: if `K` is a connected finite simple graph
and `(V₁, V₂)` is an Araki partition of a finite simple graph `G`, then
`(Prod.snd ⁻¹' V₁, Prod.snd ⁻¹' V₂)` is an Araki partition of `K □ G`. -/
theorem IsArakiPartition.boxProd {V S : Type*} [Finite V] [Finite S] {K : SimpleGraph S}
    {G : SimpleGraph V} {V₁ V₂ : Set V} (hK : K.Connected) (hP : IsArakiPartition G V₁ V₂) :
    IsArakiPartition (K □ G) (Prod.snd ⁻¹' V₁) (Prod.snd ⁻¹' V₂) := by
  have : Nonempty S := hK.nonempty
  obtain ⟨u₁, hu₁⟩ := hP.nonempty_left
  obtain ⟨u₂, hu₂⟩ := hP.nonempty_right
  refine hP.preimage_of_slices Prod.fst Prod.snd bijective_id (fun u v hπ ↦ ?_)
    (fun u v hadj hne ↦ ?_) ?_ ?_
  · simp [boxProd_adj, hπ]
  · rcases boxProd_adj.mp hadj with ⟨-, hEq⟩ | ⟨-, hEq⟩
    · rw [hEq]
    · exact (hne hEq).elim
  · refine hK.preconnected.mono fun σ τ hadj ↦ ⟨hadj.ne, Or.inl ?_⟩
    exact ⟨(σ, u₁), (τ, u₁), rfl, rfl, hu₁, hu₁, boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩)⟩
  · refine hK.preconnected.mono fun σ τ hadj ↦ ⟨hadj.ne, Or.inl ?_⟩
    exact ⟨(σ, u₂), (τ, u₂), rfl, rfl, hu₂, hu₂, boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩)⟩

/-- **Cartesian-product lifting of two completely independent spanning trees**: if `K` is a finite
connected simple graph and `G` is a finite nontrivial simple graph admitting `2` completely
independent spanning trees, then `K □ G` admits `2` completely independent spanning trees. -/
theorem HasCIST.boxProd_two {V S : Type*} [Finite V] [Nontrivial V] [Finite S]
    {K : SimpleGraph S} {G : SimpleGraph V} (hK : K.Connected) (hG : HasCIST G 2) :
    HasCIST (K □ G) 2 := by
  obtain ⟨V₁, V₂, hP⟩ := hasCIST_two_iff_exists_isArakiPartition.mp hG
  have hPK : IsArakiPartition (K □ G) (Prod.snd ⁻¹' V₁) (Prod.snd ⁻¹' V₂) := hP.boxProd hK
  have : Nontrivial (S × V) := hPK.nontrivial
  exact hasCIST_two_iff_exists_isArakiPartition.mpr ⟨_, _, hPK⟩

/-- For every finite connected simple graph `K`, the Cartesian product `K □ K₄` admits `2`
completely independent spanning trees. -/
theorem hasCIST_boxProd_top_fin_four_two {S : Type*} [Finite S] {K : SimpleGraph S}
    (hK : K.Connected) : HasCIST (K □ (⊤ : SimpleGraph (Fin 4))) 2 :=
  HasCIST.boxProd_two hK hasCIST_top_fin_four_two

end SliceLifting

end PaperLib.SimpleGraph
