module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Basic.Real.Basic

/-!
# Matrix Product Factorization of Simple Graphs: Walks, Structural Theory, and Blow-Ups

This module develops the foundational theory of exact matrix product factorizations of simple
graphs, alternating two-step walk identities and degree bounds for products of adjacency matrices,
finite-set involutions and near-perfect matchings, and exact factorizations of even-part graph
blow-ups and complete multipartite graphs, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Given simple graphs `G`, `H`, and `K` on a vertex type `V`, the pair `(H, K)` is an exact matrix
product factorization of `G` (`PaperLib.SimpleGraph.IsMatrixProductFactorization G H K`) if every
adjacent pair of vertices in `G` admits a unique alternating two-step witness `w` with `H.Adj u w`
and `K.Adj w v`, and every non-adjacent pair (including diagonal pairs `u = v`) admits no such
witness. On a finite vertex type `V`, this combinatorial witness condition is equivalent to the
common-neighbor identity `#(H.neighborFinset u ∩ K.neighborFinset v) = G.adjMatrix ℕ u v` for all
`u, v : V`, and to the matrix equation `H.adjMatrix α * K.adjMatrix α = G.adjMatrix α` over any
characteristic-zero semiring `α` (in particular over `ℕ`, `ℤ`, and `ℝ`).

## Main definitions

- `PaperLib.SimpleGraph.IsMatrixProductFactorization`,
  `PaperLib.SimpleGraph.IsMatrixProductFactorizable`: exact matrix product factorization `(H, K)`
  of `G` and factorizability of `G`.
- `PaperLib.SimpleGraph.witnessBiclique`: directed witness biclique `N_H(w) ×ˢ N_K(w)`.

## Main results

- `PaperLib.SimpleGraph.adjMatrix_mul_adjMatrix_apply`,
  `PaperLib.SimpleGraph.natCast_adjMatrix_mul_adjMatrix_apply`: entrywise common-neighbor formula
  `(H.adjMatrix α * K.adjMatrix α) u v = #(H.neighborFinset u ∩ K.neighborFinset v)` for
  products of adjacency matrices.
- `PaperLib.SimpleGraph.sum_adjMatrix_mul_adjMatrix`: global walk-sum identity
  `∑ u, ∑ v, (H.adjMatrix α * K.adjMatrix α) u v = ∑ w, H.degree w * K.degree w`.
- `PaperLib.SimpleGraph.adjMatrix_mul_adjMatrix_le_min_degree`,
  `PaperLib.SimpleGraph.adjMatrix_mul_adjMatrix_le_min_maxDegree`,
  `PaperLib.SimpleGraph.adjMatrix_int_mul_adjMatrix_int_nonneg`,
  `PaperLib.SimpleGraph.adjMatrix_int_mul_adjMatrix_int_le_min_degree`,
  `PaperLib.SimpleGraph.adjMatrix_int_mul_adjMatrix_int_le_min_maxDegree`: entrywise degree and
  maximum-degree bounds over `ℕ` and `ℤ`.
- `PaperLib.SimpleGraph.card_pos_adjMatrix_mul_adjMatrix_le_sum_degree`,
  `PaperLib.SimpleGraph.card_pos_adjMatrix_mul_adjMatrix_le_degree_mul_maxDegree`,
  `PaperLib.SimpleGraph.card_pos_adjMatrix_int_mul_adjMatrix_int_le_sum_degree`,
  `PaperLib.SimpleGraph.card_pos_adjMatrix_int_mul_adjMatrix_int_le_degree_mul_maxDegree`:
  row-support bounds for products of adjacency matrices over `ℕ` and `ℤ`.
- `PaperLib.SimpleGraph.isMatrixProductFactorization_iff_card_neighborFinset_inter`,
  `PaperLib.SimpleGraph.isMatrixProductFactorization_iff_adjMatrix_mul_eq`,
  `PaperLib.SimpleGraph.isMatrixProductFactorization_iff_adjMatrix_nat_mul_eq`,
  `PaperLib.SimpleGraph.isMatrixProductFactorization_iff_adjMatrix_int_mul_eq`,
  `PaperLib.SimpleGraph.isMatrixProductFactorization_iff_adjMatrix_real_mul_eq`: finite matrix
  characterizations of exact matrix product factorizations.
- `PaperLib.SimpleGraph.IsMatrixProductFactorization.symm`,
  `PaperLib.SimpleGraph.IsMatrixProductFactorization.adjMatrix_comm`,
  `PaperLib.SimpleGraph.IsMatrixProductFactorization.disjoint`,
  `PaperLib.SimpleGraph.IsMatrixProductFactorization.two_mul_card_edgeFinset`,
  `PaperLib.SimpleGraph.Iso.isMatrixProductFactorization_iff`,
  `PaperLib.SimpleGraph.Iso.isMatrixProductFactorization_comap_iff`,
  `PaperLib.SimpleGraph.Iso.isMatrixProductFactorizable_iff`: symmetry, matrix commutativity,
  edge-disjointness, degree-product conservation, and isomorphism invariance.
- `PaperLib.SimpleGraph.IsMatrixProductFactorization.iUnion_witnessBiclique`,
  `PaperLib.SimpleGraph.IsMatrixProductFactorization.pairwiseDisjoint_witnessBiclique`: disjoint
  biclique partition of the ordered adjacency relation.
- `PaperLib.SimpleGraph.isMatrixProductFactorization_bot`,
  `PaperLib.SimpleGraph.isMatrixProductFactorizable_bot`,
  `PaperLib.SimpleGraph.not_isMatrixProductFactorizable_top_fin_two`: exact factorizability of
  empty graphs and non-factorizability of `K_2`.
- `PaperLib.Finset.exists_involution_of_even_card`,
  `PaperLib.SimpleGraph.exists_nearPerfectMatching_on_finset`: fixed-point-free involutions on
  even-cardinality finite sets and near-perfect matching simple graphs on arbitrary finite sets.
- `PaperLib.SimpleGraph.IsBlowupOf.exists_isMatrixProductFactorization_of_even_parts`,
  `PaperLib.SimpleGraph.IsBlowupOf.isMatrixProductFactorizable_of_even_parts`,
  `PaperLib.SimpleGraph.isMatrixProductFactorizable_completeMultipartiteGraph_of_even`,
  `PaperLib.SimpleGraph.isMatrixProductFactorizable_completeEquipartiteGraph_of_even`,
  `PaperLib.SimpleGraph.IsCompleteMultipartite.isMatrixProductFactorizable_of_even`: exact matrix
  product factorizability of blow-ups with even non-isolated fibers and even-part complete
  multipartite graphs.

## References

- R. B. Bapat, *Graphs and Matrices*, Springer, 2010, `doi:10.1007/978-1-4471-6569-9`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  `doi:10.1007/978-1-84628-970-5`.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
- R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9781107325708`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Matrix

/-! ### 1. Alternating Two-Step Walk Identities and Degree Bounds -/

section WalkIdentities

/-- The `(u, v)`-entry of `H.adjMatrix α * K.adjMatrix α` over any non-associative semiring `α`
equals the cardinality of `H.neighborFinset u ∩ K.neighborFinset v` cast into `α`. -/
theorem adjMatrix_mul_adjMatrix_apply {V α : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring α] (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj]
    (u v : V) :
    (H.adjMatrix α * K.adjMatrix α) u v = #(H.neighborFinset u ∩ K.neighborFinset v) := by
  rw [adjMatrix_mul_apply]
  have hcongr :
      ∑ w ∈ H.neighborFinset u, K.adjMatrix α w v =
        ∑ w ∈ H.neighborFinset u, if w ∈ K.neighborFinset v then (1 : α) else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [adjMatrix_apply, mem_neighborFinset, K.adj_comm]
  have hinter :
      (H.neighborFinset u).filter (· ∈ K.neighborFinset v) =
        H.neighborFinset u ∩ K.neighborFinset v := by
    ext w
    simp
  rw [hcongr, ← Finset.sum_filter, hinter]
  simp

/-- Casting the `(u, v)`-entry of `H.adjMatrix ℕ * K.adjMatrix ℕ` into any non-associative
semiring `α` recovers `(H.adjMatrix α * K.adjMatrix α) u v`. -/
theorem natCast_adjMatrix_mul_adjMatrix_apply {V α : Type*} [Fintype V] [NonAssocSemiring α]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u v : V) :
    ((H.adjMatrix ℕ * K.adjMatrix ℕ) u v : α) = (H.adjMatrix α * K.adjMatrix α) u v := by
  classical
  rw [adjMatrix_mul_adjMatrix_apply, adjMatrix_mul_adjMatrix_apply, Nat.cast_id]

/-- Over any semiring `α`, the sum of all entries of `H.adjMatrix α * K.adjMatrix α` equals
`∑ w : V, (H.degree w : α) * (K.degree w : α)`. -/
theorem sum_adjMatrix_mul_adjMatrix {V α : Type*} [Fintype V] [Semiring α]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] :
    ∑ u : V, ∑ v : V, (H.adjMatrix α * K.adjMatrix α) u v =
      ∑ w : V, (H.degree w : α) * (K.degree w : α) := by
  have hcol (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
      ∑ u : V, G.adjMatrix α u w = (G.degree w : α) := by
    calc
      ∑ u : V, G.adjMatrix α u w
        = ∑ u : V, if G.Adj w u then (1 : α) else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [adjMatrix_apply, G.adj_comm]
      _ = ∑ _ ∈ G.neighborFinset w, (1 : α) := by
            rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
      _ = (G.degree w : α) := by simp
  have hrow (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
      ∑ v : V, G.adjMatrix α w v = (G.degree w : α) := by
    calc
      ∑ v : V, G.adjMatrix α w v
        = ∑ v : V, if G.Adj w v then (1 : α) else 0 := rfl
      _ = ∑ _ ∈ G.neighborFinset w, (1 : α) := by
            rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
      _ = (G.degree w : α) := by simp
  calc
    ∑ u : V, ∑ v : V, (H.adjMatrix α * K.adjMatrix α) u v
      = ∑ u : V, ∑ v : V, ∑ w : V, H.adjMatrix α u w * K.adjMatrix α w v := by
          simp only [Matrix.mul_apply]
    _ = ∑ u : V, ∑ w : V, ∑ v : V, H.adjMatrix α u w * K.adjMatrix α w v := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
    _ = ∑ w : V, ∑ u : V, ∑ v : V, H.adjMatrix α u w * K.adjMatrix α w v := by
          rw [Finset.sum_comm]
    _ = ∑ w : V, (∑ u : V, H.adjMatrix α u w) * (∑ v : V, K.adjMatrix α w v) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_mul_sum]
    _ = ∑ w : V, (H.degree w : α) * (K.degree w : α) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [hcol H w, hrow K w]

/-- Every entry `(H.adjMatrix ℕ * K.adjMatrix ℕ) u v` is bounded above by
`min (H.degree u) (K.degree v)`. -/
theorem adjMatrix_mul_adjMatrix_le_min_degree {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u v : V) :
    (H.adjMatrix ℕ * K.adjMatrix ℕ) u v ≤ min (H.degree u) (K.degree v) := by
  classical
  rw [adjMatrix_mul_adjMatrix_apply, Nat.cast_id, le_min_iff, ← H.card_neighborFinset_eq_degree,
    ← K.card_neighborFinset_eq_degree]
  exact ⟨Finset.card_le_card Finset.inter_subset_left,
    Finset.card_le_card Finset.inter_subset_right⟩

/-- Every entry `(H.adjMatrix ℕ * K.adjMatrix ℕ) u v` is bounded above by
`min H.maxDegree K.maxDegree`. -/
theorem adjMatrix_mul_adjMatrix_le_min_maxDegree {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u v : V) :
    (H.adjMatrix ℕ * K.adjMatrix ℕ) u v ≤ min H.maxDegree K.maxDegree :=
  (adjMatrix_mul_adjMatrix_le_min_degree H K u v).trans
    (min_le_min (H.degree_le_maxDegree u) (K.degree_le_maxDegree v))

/-- Every entry of `H.adjMatrix ℤ * K.adjMatrix ℤ` is nonnegative. -/
theorem adjMatrix_int_mul_adjMatrix_int_nonneg {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u v : V) :
    0 ≤ (H.adjMatrix ℤ * K.adjMatrix ℤ) u v := by
  rw [← natCast_adjMatrix_mul_adjMatrix_apply]
  exact Nat.cast_nonneg _

/-- Over `ℤ`, every entry `(H.adjMatrix ℤ * K.adjMatrix ℤ) u v` is at most
`min (H.degree u : ℤ) (K.degree v : ℤ)`. -/
theorem adjMatrix_int_mul_adjMatrix_int_le_min_degree {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u v : V) :
    (H.adjMatrix ℤ * K.adjMatrix ℤ) u v ≤ min (H.degree u : ℤ) (K.degree v : ℤ) := by
  rw [← natCast_adjMatrix_mul_adjMatrix_apply, ← Nat.cast_min]
  exact Nat.cast_le.mpr (adjMatrix_mul_adjMatrix_le_min_degree H K u v)

/-- Over `ℤ`, every entry `(H.adjMatrix ℤ * K.adjMatrix ℤ) u v` is at most
`min (H.maxDegree : ℤ) (K.maxDegree : ℤ)`. -/
theorem adjMatrix_int_mul_adjMatrix_int_le_min_maxDegree {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u v : V) :
    (H.adjMatrix ℤ * K.adjMatrix ℤ) u v ≤ min (H.maxDegree : ℤ) (K.maxDegree : ℤ) := by
  rw [← natCast_adjMatrix_mul_adjMatrix_apply, ← Nat.cast_min]
  exact Nat.cast_le.mpr (adjMatrix_mul_adjMatrix_le_min_maxDegree H K u v)

/-- Row-support bound over `ℕ`: the number of vertices `v` with
`0 < (H.adjMatrix ℕ * K.adjMatrix ℕ) u v` is at most `∑ w ∈ H.neighborFinset u, K.degree w`. -/
theorem card_pos_adjMatrix_mul_adjMatrix_le_sum_degree {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u : V) :
    #{v : V | 0 < (H.adjMatrix ℕ * K.adjMatrix ℕ) u v} ≤
      ∑ w ∈ H.neighborFinset u, K.degree w := by
  classical
  have hsub :
      ({v : V | 0 < (H.adjMatrix ℕ * K.adjMatrix ℕ) u v} : Finset V) ⊆
        (H.neighborFinset u).biUnion (fun w ↦ K.neighborFinset w) := by
    intro v hv
    rw [mem_filter_univ, adjMatrix_mul_adjMatrix_apply, Nat.cast_id, Finset.card_pos] at hv
    obtain ⟨w, hw⟩ := hv
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    exact Finset.mem_biUnion.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hw.1,
      (mem_neighborFinset _ _ _).mpr hw.2.symm⟩
  calc
    #{v : V | 0 < (H.adjMatrix ℕ * K.adjMatrix ℕ) u v}
      ≤ #((H.neighborFinset u).biUnion (fun w ↦ K.neighborFinset w)) :=
          Finset.card_le_card hsub
    _ ≤ ∑ w ∈ H.neighborFinset u, #(K.neighborFinset w) := Finset.card_biUnion_le
    _ = ∑ w ∈ H.neighborFinset u, K.degree w := by
          simp only [card_neighborFinset_eq_degree]

/-- Row-support maximum-degree bound over `ℕ`: the number of positive entries in row `u` of
`H.adjMatrix ℕ * K.adjMatrix ℕ` is at most `H.degree u * K.maxDegree`. -/
theorem card_pos_adjMatrix_mul_adjMatrix_le_degree_mul_maxDegree {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u : V) :
    #{v : V | 0 < (H.adjMatrix ℕ * K.adjMatrix ℕ) u v} ≤ H.degree u * K.maxDegree := by
  calc
    #{v : V | 0 < (H.adjMatrix ℕ * K.adjMatrix ℕ) u v}
      ≤ ∑ w ∈ H.neighborFinset u, K.degree w :=
          card_pos_adjMatrix_mul_adjMatrix_le_sum_degree H K u
    _ ≤ #(H.neighborFinset u) • K.maxDegree :=
          Finset.sum_le_card_nsmul _ _ _ fun w _ ↦ K.degree_le_maxDegree w
    _ = H.degree u * K.maxDegree := by
          rw [smul_eq_mul, card_neighborFinset_eq_degree]

/-- Row-support bound over `ℤ`: the number of vertices `v` with
`0 < (H.adjMatrix ℤ * K.adjMatrix ℤ) u v` is at most `∑ w ∈ H.neighborFinset u, K.degree w`. -/
theorem card_pos_adjMatrix_int_mul_adjMatrix_int_le_sum_degree {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u : V) :
    #{v : V | 0 < (H.adjMatrix ℤ * K.adjMatrix ℤ) u v} ≤
      ∑ w ∈ H.neighborFinset u, K.degree w := by
  have heq :
      Finset.univ.filter (fun v : V ↦ 0 < (H.adjMatrix ℤ * K.adjMatrix ℤ) u v) =
        Finset.univ.filter (fun v : V ↦ 0 < (H.adjMatrix ℕ * K.adjMatrix ℕ) u v) := by
    refine Finset.filter_congr fun v _ ↦ ?_
    rw [← natCast_adjMatrix_mul_adjMatrix_apply, Nat.cast_pos]
  rw [heq]
  exact card_pos_adjMatrix_mul_adjMatrix_le_sum_degree H K u

/-- Row-support maximum-degree bound over `ℤ`: the number of positive entries in row `u` of
`H.adjMatrix ℤ * K.adjMatrix ℤ` is at most `H.degree u * K.maxDegree`. -/
theorem card_pos_adjMatrix_int_mul_adjMatrix_int_le_degree_mul_maxDegree {V : Type*} [Fintype V]
    (H K : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel K.Adj] (u : V) :
    #{v : V | 0 < (H.adjMatrix ℤ * K.adjMatrix ℤ) u v} ≤ H.degree u * K.maxDegree := by
  calc
    #{v : V | 0 < (H.adjMatrix ℤ * K.adjMatrix ℤ) u v}
      ≤ ∑ w ∈ H.neighborFinset u, K.degree w :=
          card_pos_adjMatrix_int_mul_adjMatrix_int_le_sum_degree H K u
    _ ≤ #(H.neighborFinset u) • K.maxDegree :=
          Finset.sum_le_card_nsmul _ _ _ fun w _ ↦ K.degree_le_maxDegree w
    _ = H.degree u * K.maxDegree := by
          rw [smul_eq_mul, card_neighborFinset_eq_degree]

end WalkIdentities

/-! ### 2. Exact Matrix Product Factorization and Finite Matrix Equivalences -/

section ExactFactorization

/-- A pair `(H, K)` of simple graphs on `V` is an exact matrix product factorization of `G` if
every edge of `G` has a unique alternating two-step witness `w` (`H.Adj u w ∧ K.Adj w v`) and
every non-edge of `G` (including diagonal pairs `u = v`) has no such witness. -/
@[expose] def IsMatrixProductFactorization {V : Type*} (G H K : SimpleGraph V) : Prop :=
  ∀ u v : V,
    (G.Adj u v → ∃! w : V, H.Adj u w ∧ K.Adj w v) ∧
      (¬ G.Adj u v → ∀ w : V, ¬ (H.Adj u w ∧ K.Adj w v))

/-- Definitional unfolding of `IsMatrixProductFactorization`. -/
theorem isMatrixProductFactorization_def {V : Type*} (G H K : SimpleGraph V) :
    IsMatrixProductFactorization G H K ↔
      ∀ u v : V,
        (G.Adj u v → ∃! w : V, H.Adj u w ∧ K.Adj w v) ∧
          (¬ G.Adj u v → ∀ w : V, ¬ (H.Adj u w ∧ K.Adj w v)) :=
  Iff.rfl

@[grind =]
theorem isMatrixProductFactorization_iff {V : Type*} {G H K : SimpleGraph V} :
    IsMatrixProductFactorization G H K ↔
      ∀ u v : V,
        (G.Adj u v → ∃! w : V, H.Adj u w ∧ K.Adj w v) ∧
          (¬ G.Adj u v → ∀ w : V, ¬ (H.Adj u w ∧ K.Adj w v)) :=
  Iff.rfl

/-- Every edge of `G` admits a unique `H`-then-`K` two-step witness under an exact factorization. -/
theorem IsMatrixProductFactorization.existsUnique_of_adj {V : Type*} {G H K : SimpleGraph V}
    {u v : V} (h : IsMatrixProductFactorization G H K) (huv : G.Adj u v) :
    ∃! w : V, H.Adj u w ∧ K.Adj w v :=
  (h u v).1 huv

/-- Non-edges of `G` admit no `H`-then-`K` two-step witness under an exact factorization. -/
theorem IsMatrixProductFactorization.not_adj_and_adj_of_not_adj {V : Type*}
    {G H K : SimpleGraph V} {u v : V} (h : IsMatrixProductFactorization G H K)
    (huv : ¬ G.Adj u v) (w : V) :
    ¬ (H.Adj u w ∧ K.Adj w v) :=
  (h u v).2 huv w

/-- Any `H`-then-`K` two-step walk under an exact factorization of `G` endpoints an edge of `G`. -/
theorem IsMatrixProductFactorization.adj_of_adj_of_adj {V : Type*} {G H K : SimpleGraph V}
    {u v w : V} (h : IsMatrixProductFactorization G H K) (huw : H.Adj u w) (hwv : K.Adj w v) :
    G.Adj u v := by
  by_contra huv
  exact (h u v).2 huv w ⟨huw, hwv⟩

/-- Under an exact factorization `(H, K)` of `G`, `u` and `v` are adjacent in `G` iff there exists
at least one `H`-then-`K` witness between them. -/
theorem IsMatrixProductFactorization.adj_iff_exists {V : Type*} {G H K : SimpleGraph V}
    {u v : V} (h : IsMatrixProductFactorization G H K) :
    G.Adj u v ↔ ∃ w : V, H.Adj u w ∧ K.Adj w v :=
  ⟨fun huv ↦ (h.existsUnique_of_adj huv).exists,
   fun ⟨w, huw, hwv⟩ ↦ h.adj_of_adj_of_adj (w := w) huw hwv⟩

/-- Under an exact factorization `(H, K)` of `G`, `u` and `v` are adjacent in `G` iff there exists
a unique `H`-then-`K` witness between them. -/
theorem IsMatrixProductFactorization.adj_iff_existsUnique {V : Type*} {G H K : SimpleGraph V}
    {u v : V} (h : IsMatrixProductFactorization G H K) :
    G.Adj u v ↔ ∃! w : V, H.Adj u w ∧ K.Adj w v :=
  ⟨h.existsUnique_of_adj, fun hex ↦ h.adj_iff_exists.mpr hex.exists⟩

/-- Uniqueness of the intermediate vertex for any `H`-then-`K` two-step walk in an exact
factorization. -/
theorem IsMatrixProductFactorization.eq_of_adj {V : Type*} {G H K : SimpleGraph V}
    {u v w₁ w₂ : V} (h : IsMatrixProductFactorization G H K)
    (hw₁ : H.Adj u w₁ ∧ K.Adj w₁ v) (hw₂ : H.Adj u w₂ ∧ K.Adj w₂ v) :
    w₁ = w₂ :=
  (h.existsUnique_of_adj (h.adj_of_adj_of_adj hw₁.1 hw₁.2)).unique hw₁ hw₂

/-- A simple graph `G` is matrix-product factorizable if there exist simple graphs `H` and `K` on
the same vertex type such that `IsMatrixProductFactorization G H K`. -/
@[expose] def IsMatrixProductFactorizable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H K : SimpleGraph V, IsMatrixProductFactorization G H K

/-- Definitional unfolding of `IsMatrixProductFactorizable`. -/
theorem isMatrixProductFactorizable_def {V : Type*} (G : SimpleGraph V) :
    IsMatrixProductFactorizable G ↔
      ∃ H K : SimpleGraph V, IsMatrixProductFactorization G H K :=
  Iff.rfl

@[grind =]
theorem isMatrixProductFactorizable_iff {V : Type*} {G : SimpleGraph V} :
    IsMatrixProductFactorizable G ↔
      ∃ H K : SimpleGraph V, IsMatrixProductFactorization G H K :=
  Iff.rfl

/-- Any explicit exact matrix product factorization `(H, K)` witnesses that `G` is
matrix-product factorizable. -/
theorem IsMatrixProductFactorization.isMatrixProductFactorizable {V : Type*}
    {G H K : SimpleGraph V} (h : IsMatrixProductFactorization G H K) :
    IsMatrixProductFactorizable G :=
  ⟨H, K, h⟩

/-- On a finite vertex type, `(H, K)` is an exact matrix product factorization of `G` iff
`#(H.neighborFinset u ∩ K.neighborFinset v) = G.adjMatrix ℕ u v` for all `u, v : V`. -/
theorem isMatrixProductFactorization_iff_card_neighborFinset_inter {V : Type*} [Fintype V]
    [DecidableEq V] {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel K.Adj] :
    IsMatrixProductFactorization G H K ↔
      ∀ u v : V, #(H.neighborFinset u ∩ K.neighborFinset v) = G.adjMatrix ℕ u v := by
  have hmem (u v w : V) :
      w ∈ H.neighborFinset u ∩ K.neighborFinset v ↔ H.Adj u w ∧ K.Adj w v := by
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset, K.adj_comm]
  constructor
  · intro h u v
    by_cases huv : G.Adj u v
    · simp only [adjMatrix_apply, huv, ↓reduceIte, Finset.card_eq_one,
        Finset.singleton_iff_unique_mem]
      simpa only [hmem] using (h u v).1 huv
    · simp only [adjMatrix_apply, huv, ↓reduceIte, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      simpa only [hmem] using (h u v).2 huv
  · intro h u v
    have huv_eq := h u v
    constructor
    · intro huv
      simp only [adjMatrix_apply, huv, ↓reduceIte, Finset.card_eq_one,
        Finset.singleton_iff_unique_mem] at huv_eq
      simpa only [hmem] using huv_eq
    · intro huv
      simp only [adjMatrix_apply, huv, ↓reduceIte, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem] at huv_eq
      simpa only [hmem] using huv_eq

/-- Forward matrix equation over an arbitrary non-associative semiring `α`: if `(H, K)` is an
exact matrix product factorization of `G` on a finite vertex type, then
`H.adjMatrix α * K.adjMatrix α = G.adjMatrix α`. -/
theorem IsMatrixProductFactorization.adjMatrix_mul_eq {V α : Type*} [Fintype V]
    [NonAssocSemiring α] {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel K.Adj] (h : IsMatrixProductFactorization G H K) :
    H.adjMatrix α * K.adjMatrix α = G.adjMatrix α := by
  classical
  ext u v
  rw [adjMatrix_mul_adjMatrix_apply,
    isMatrixProductFactorization_iff_card_neighborFinset_inter.mp h u v]
  by_cases huv : G.Adj u v <;> simp [adjMatrix_apply, huv]

/-- On a finite vertex type and over any characteristic-zero semiring `α`, `(H, K)` is an exact
matrix product factorization of `G` iff `H.adjMatrix α * K.adjMatrix α = G.adjMatrix α`. -/
theorem isMatrixProductFactorization_iff_adjMatrix_mul_eq {V α : Type*} [Fintype V]
    [Semiring α] [CharZero α] {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel K.Adj] :
    IsMatrixProductFactorization G H K ↔ H.adjMatrix α * K.adjMatrix α = G.adjMatrix α := by
  refine ⟨fun h ↦ h.adjMatrix_mul_eq, fun h ↦ ?_⟩
  classical
  rw [isMatrixProductFactorization_iff_card_neighborFinset_inter]
  intro u v
  have hentry : (H.adjMatrix α * K.adjMatrix α) u v = G.adjMatrix α u v :=
    congrFun (congrFun h u) v
  rw [adjMatrix_mul_adjMatrix_apply] at hentry
  have hcast : (G.adjMatrix ℕ u v : α) = G.adjMatrix α u v := by
    by_cases huv : G.Adj u v <;> simp [adjMatrix_apply, huv]
  exact Nat.cast_injective (hentry.trans hcast.symm)

/-- Natural-number matrix characterization of exact matrix product factorization on a finite
vertex type:
`IsMatrixProductFactorization G H K ↔ H.adjMatrix ℕ * K.adjMatrix ℕ = G.adjMatrix ℕ`. -/
theorem isMatrixProductFactorization_iff_adjMatrix_nat_mul_eq {V : Type*} [Fintype V]
    {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj] :
    IsMatrixProductFactorization G H K ↔ H.adjMatrix ℕ * K.adjMatrix ℕ = G.adjMatrix ℕ :=
  isMatrixProductFactorization_iff_adjMatrix_mul_eq

/-- Integer matrix characterization of exact matrix product factorization on a finite vertex type:
`IsMatrixProductFactorization G H K ↔ H.adjMatrix ℤ * K.adjMatrix ℤ = G.adjMatrix ℤ`. -/
theorem isMatrixProductFactorization_iff_adjMatrix_int_mul_eq {V : Type*} [Fintype V]
    {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj] :
    IsMatrixProductFactorization G H K ↔ H.adjMatrix ℤ * K.adjMatrix ℤ = G.adjMatrix ℤ :=
  isMatrixProductFactorization_iff_adjMatrix_mul_eq

/-- Real matrix characterization of exact matrix product factorization on a finite vertex type:
`IsMatrixProductFactorization G H K ↔ H.adjMatrix ℝ * K.adjMatrix ℝ = G.adjMatrix ℝ`. -/
theorem isMatrixProductFactorization_iff_adjMatrix_real_mul_eq {V : Type*} [Fintype V]
    {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj] :
    IsMatrixProductFactorization G H K ↔ H.adjMatrix ℝ * K.adjMatrix ℝ = G.adjMatrix ℝ :=
  isMatrixProductFactorization_iff_adjMatrix_mul_eq

end ExactFactorization

/-! ### 3. Structural Properties and Biclique Partition -/

section Structural

/-- Symmetry of exact matrix product factorizations: if `(H, K)` factors `G`, then `(K, H)` also
factors `G`. -/
theorem IsMatrixProductFactorization.symm {V : Type*} {G H K : SimpleGraph V}
    (h : IsMatrixProductFactorization G H K) :
    IsMatrixProductFactorization G K H := by
  intro u v
  have hswap (w : V) : K.Adj u w ∧ H.Adj w v ↔ H.Adj v w ∧ K.Adj w u := by
    rw [K.adj_comm u w, H.adj_comm w v, and_comm]
  constructor
  · intro huv
    simpa only [hswap] using (h v u).1 huv.symm
  · intro huv w hkw
    exact (h v u).2 (fun hvu ↦ huv hvu.symm) w ((hswap w).mp hkw)

/-- If `(H, K)` is an exact matrix product factorization of `G` on a finite vertex type, then
`H.adjMatrix α` and `K.adjMatrix α` commute over every non-associative semiring `α`. -/
theorem IsMatrixProductFactorization.adjMatrix_comm {V α : Type*} [Fintype V]
    [NonAssocSemiring α] {G H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj]
    (h : IsMatrixProductFactorization G H K) :
    H.adjMatrix α * K.adjMatrix α = K.adjMatrix α * H.adjMatrix α := by
  classical
  exact h.adjMatrix_mul_eq.trans h.symm.adjMatrix_mul_eq.symm

/-- Edge-disjointness of factor graphs: if `(H, K)` is an exact matrix product factorization of
`G`, then `Disjoint H K` (`E(H) ∩ E(K) = ∅`). -/
theorem IsMatrixProductFactorization.disjoint {V : Type*} {G H K : SimpleGraph V}
    (h : IsMatrixProductFactorization G H K) :
    Disjoint H K :=
  _root_.SimpleGraph.disjoint_left.mpr fun u w huw hkuw ↦
    (h u u).2 (G.loopless.irrefl u) w ⟨huw, hkuw.symm⟩

/-- Degree-product conservation: if `(H, K)` is an exact matrix product factorization of a finite
simple graph `G`, then `2 * #G.edgeFinset = ∑ w : V, H.degree w * K.degree w`. -/
theorem IsMatrixProductFactorization.two_mul_card_edgeFinset {V : Type*} [Fintype V]
    {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (h : IsMatrixProductFactorization G H K) :
    2 * #G.edgeFinset = ∑ w : V, H.degree w * K.degree w := by
  have hsumG : ∑ u : V, ∑ v : V, G.adjMatrix ℕ u v = 2 * #G.edgeFinset := by
    calc
      ∑ u : V, ∑ v : V, G.adjMatrix ℕ u v
        = ∑ u : V, ∑ v ∈ G.neighborFinset u, 1 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [G.neighborFinset_eq_filter, Finset.sum_filter]
            rfl
      _ = ∑ u : V, G.degree u := by simp
      _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hmul := isMatrixProductFactorization_iff_adjMatrix_nat_mul_eq.mp h
  calc
    2 * #G.edgeFinset
      = ∑ u : V, ∑ v : V, (H.adjMatrix ℕ * K.adjMatrix ℕ) u v := by rw [hmul, hsumG]
    _ = ∑ w : V, H.degree w * K.degree w := by
          simpa using sum_adjMatrix_mul_adjMatrix (α := ℕ) H K

/-- Graph isomorphisms preserve exact matrix product factorizations under pushforward of the
factor graphs (`H.comap e.symm`, `K.comap e.symm`). -/
theorem Iso.isMatrixProductFactorization_iff {V V' : Type*} {G H K : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') :
    IsMatrixProductFactorization G H K ↔
      IsMatrixProductFactorization G' (H.comap e.symm) (K.comap e.symm) := by
  constructor
  · intro h u' v'
    constructor
    · intro huv'
      have huv : G.Adj (e.symm u') (e.symm v') := e.symm.map_rel_iff.mpr huv'
      obtain ⟨w, hw, huniq⟩ := (h (e.symm u') (e.symm v')).1 huv
      refine ⟨e w, ?_, fun w' hw' ↦ ?_⟩
      · simpa only [comap_adj, RelIso.symm_apply_apply] using hw
      · have hw'_pre : H.Adj (e.symm u') (e.symm w') ∧ K.Adj (e.symm w') (e.symm v') := by
          simpa only [comap_adj] using hw'
        exact e.symm_apply_eq.mp (huniq (e.symm w') hw'_pre)
    · intro huv' w' hw'
      have huv : ¬ G.Adj (e.symm u') (e.symm v') := fun h' ↦
        huv' (e.symm.map_rel_iff.mp h')
      exact (h (e.symm u') (e.symm v')).2 huv (e.symm w') (by simpa only [comap_adj] using hw')
  · intro h' u v
    constructor
    · intro huv
      have huv' : G'.Adj (e u) (e v) := e.map_rel_iff.mpr huv
      obtain ⟨w', hw', huniq'⟩ := (h' (e u) (e v)).1 huv'
      refine ⟨e.symm w', ?_, fun w hw ↦ ?_⟩
      · simpa only [comap_adj, RelIso.symm_apply_apply] using hw'
      · have hw_img :
          (H.comap e.symm).Adj (e u) (e w) ∧ (K.comap e.symm).Adj (e w) (e v) := by
          simpa only [comap_adj, RelIso.symm_apply_apply] using hw
        exact e.eq_symm_apply.mpr (huniq' (e w) hw_img)
    · intro huv w hw
      have huv' : ¬ G'.Adj (e u) (e v) := fun h'' ↦ huv (e.map_rel_iff.mp h'')
      exact (h' (e u) (e v)).2 huv' (e w)
        (by simpa only [comap_adj, RelIso.symm_apply_apply] using hw)

/-- Pullback form of isomorphism invariance for exact matrix product factorizations:
`IsMatrixProductFactorization G (H'.comap e) (K'.comap e) ↔
IsMatrixProductFactorization G' H' K'`. -/
theorem Iso.isMatrixProductFactorization_comap_iff {V V' : Type*} {G : SimpleGraph V}
    {G' H' K' : SimpleGraph V'} (e : G ≃g G') :
    IsMatrixProductFactorization G (H'.comap e) (K'.comap e) ↔
      IsMatrixProductFactorization G' H' K' := by
  have hc (L : SimpleGraph V') : (L.comap e).comap e.symm = L := by
    ext
    simp
  simpa only [hc] using Iso.isMatrixProductFactorization_iff e
    (H := H'.comap e) (K := K'.comap e)

/-- Graph isomorphisms preserve exact matrix-product factorizability. -/
theorem Iso.isMatrixProductFactorizable_iff {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') :
    IsMatrixProductFactorizable G ↔ IsMatrixProductFactorizable G' :=
  ⟨fun ⟨H, K, h⟩ ↦ ⟨H.comap e.symm, K.comap e.symm,
      (Iso.isMatrixProductFactorization_iff e).mp h⟩,
   fun ⟨H', K', h'⟩ ↦ ⟨H'.comap e, K'.comap e,
      (Iso.isMatrixProductFactorization_comap_iff e).mpr h'⟩⟩

/-- The directed witness biclique `N_H(w) ×ˢ N_K(w)` of ordered vertex pairs `(u, v)` for which
`w` serves as an `H`-then-`K` intermediate vertex. -/
@[expose] def witnessBiclique {V : Type*} (H K : SimpleGraph V) (w : V) : Set (V × V) :=
  H.neighborSet w ×ˢ K.neighborSet w

/-- Definitional unfolding of `witnessBiclique`. -/
theorem witnessBiclique_def {V : Type*} (H K : SimpleGraph V) (w : V) :
    witnessBiclique H K w = H.neighborSet w ×ˢ K.neighborSet w :=
  rfl

@[grind =]
theorem mem_witnessBiclique {V : Type*} {H K : SimpleGraph V} {w : V} {p : V × V} :
    p ∈ witnessBiclique H K w ↔ H.Adj w p.1 ∧ K.Adj w p.2 :=
  Set.mem_prod

/-- Under an exact matrix product factorization `(H, K)` of `G`, the union of the witness
bicliques `witnessBiclique H K w` over all `w : V` equals the ordered adjacency relation of `G`. -/
theorem IsMatrixProductFactorization.iUnion_witnessBiclique {V : Type*} {G H K : SimpleGraph V}
    (h : IsMatrixProductFactorization G H K) :
    (⋃ w : V, witnessBiclique H K w) = {p : V × V | G.Adj p.1 p.2} := by
  ext ⟨u, v⟩
  simp only [Set.mem_iUnion, mem_witnessBiclique, Set.mem_ofPred_eq, H.adj_comm _ u]
  exact h.adj_iff_exists.symm

/-- Under an exact matrix product factorization `(H, K)` of `G`, the witness bicliques
`witnessBiclique H K w` are pairwise disjoint across `w : V`. -/
theorem IsMatrixProductFactorization.pairwiseDisjoint_witnessBiclique {V : Type*}
    {G H K : SimpleGraph V} (h : IsMatrixProductFactorization G H K) :
    (Set.univ : Set V).PairwiseDisjoint (witnessBiclique H K) := by
  intro w₁ _ w₂ _ hwne
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨u, v⟩ hw₁ hw₂
  rw [mem_witnessBiclique, H.adj_comm] at hw₁ hw₂
  exact hwne (h.eq_of_adj hw₁ hw₂)

/-- The empty graph `⊥` on any vertex type `V` admits `(⊥, ⊥)` as an exact matrix product
factorization. -/
theorem isMatrixProductFactorization_bot {V : Type*} :
    IsMatrixProductFactorization (⊥ : SimpleGraph V) ⊥ ⊥ := by
  intro u v
  simp

/-- The empty graph `⊥` on any vertex type `V` is matrix-product factorizable. -/
theorem isMatrixProductFactorizable_bot {V : Type*} :
    IsMatrixProductFactorizable (⊥ : SimpleGraph V) :=
  ⟨⊥, ⊥, isMatrixProductFactorization_bot⟩

/-- The complete graph `K_2` (`⊤ : SimpleGraph (Fin 2)`) is not matrix-product factorizable. -/
theorem not_isMatrixProductFactorizable_top_fin_two :
    ¬ IsMatrixProductFactorizable (⊤ : SimpleGraph (Fin 2)) := by
  rintro ⟨H, K, h⟩
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  obtain ⟨w, ⟨hwH, hwK⟩, -⟩ := (h 0 1).1 h01
  match w with
  | ⟨0, _⟩ => exact H.loopless.irrefl 0 hwH
  | ⟨1, _⟩ => exact K.loopless.irrefl 1 hwK

end Structural

end PaperLib.SimpleGraph

/-! ### 4. Fixed-Point-Free Involutions and Near-Perfect Matchings on Finite Sets -/

namespace PaperLib.Finset

open _root_.Finset

/-- Every finite set `U : Finset V` of even cardinality admits a fixed-point-free involution
`μ : V → V` stabilizing `U` (`μ y ∈ U`, `μ y ≠ y`, `μ (μ y) = y` for `y ∈ U`) and fixing every
element outside `U` (`μ y = y` for `y ∉ U`). -/
theorem exists_involution_of_even_card {V : Type*} {U : Finset V} (hU : Even #U) :
    ∃ μ : V → V,
      (∀ y ∈ U, μ y ∈ U ∧ μ y ≠ y ∧ μ (μ y) = y) ∧
        (∀ y ∉ U, μ y = y) := by
  classical
  obtain ⟨k, hk⟩ := hU
  induction k generalizing U with
  | zero =>
    have hempty : U = ∅ := Finset.card_eq_zero.mp hk
    subst hempty
    exact ⟨id, fun _ hy ↦ (Finset.notMem_empty _ hy).elim, fun _ _ ↦ rfl⟩
  | succ k ih =>
    have hcard_a : 0 < #U := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_a
    set U₁ := U.erase a
    have hcard_U₁ : #U₁ = 2 * k + 1 := by
      have h1 : #U₁ = #U - 1 := Finset.card_erase_of_mem ha
      omega
    obtain ⟨b, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < #U₁)
    have hba : b ≠ a := (Finset.mem_erase.mp hb₁).1
    have hb : b ∈ U := (Finset.mem_erase.mp hb₁).2
    set U' := U₁.erase b
    have hcard_U' : #U' = k + k := by
      have h2 : #U' = #U₁ - 1 := Finset.card_erase_of_mem hb₁
      omega
    obtain ⟨μ', hμ'U', hμ'Out⟩ := ih hcard_U'
    refine ⟨fun y ↦ if y = a then b else if y = b then a else μ' y, ?_, ?_⟩
    · intro y hy
      by_cases hya : y = a
      · subst hya
        simp [hb, hba]
      · by_cases hyb : y = b
        · subst hyb
          simp [ha, hba, hba.symm]
        · have hyU' : y ∈ U' := Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hy⟩⟩
          obtain ⟨hmem', hne', hinv'⟩ := hμ'U' y hyU'
          have hμ'ne_b : μ' y ≠ b := (Finset.mem_erase.mp hmem').1
          have hμ'mem_U₁ : μ' y ∈ U₁ := (Finset.mem_erase.mp hmem').2
          have hμ'ne_a : μ' y ≠ a := (Finset.mem_erase.mp hμ'mem_U₁).1
          have hμ'mem_U : μ' y ∈ U := (Finset.mem_erase.mp hμ'mem_U₁).2
          simp [hya, hyb, hμ'ne_a, hμ'ne_b, hμ'mem_U, hne', hinv']
    · intro y hy
      have hya : y ≠ a := fun h ↦ hy (h ▸ ha)
      have hyb : y ≠ b := fun h ↦ hy (h ▸ hb)
      have hyU' : y ∉ U' := fun h ↦ hy (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
      simp [hya, hyb, hμ'Out y hyU']

end PaperLib.Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.Finset

section NearPerfectMatching

private def matchingGraphOfInvolution {V : Type*} (U : Finset V) (μ : V → V)
    (hμ : ∀ y ∈ U, μ y ∈ U ∧ μ y ≠ y ∧ μ (μ y) = y) : SimpleGraph V where
  Adj u v := u ∈ U ∧ μ u = v
  symm := ⟨fun u v ⟨hu, huv⟩ ↦ by
    obtain ⟨hmem, -, hinv⟩ := hμ u hu
    exact ⟨huv ▸ hmem, huv ▸ hinv⟩⟩
  loopless := ⟨fun u ⟨hu, huu⟩ ↦ (hμ u hu).2.1 huu⟩

/-- Every finite set `S : Finset V` admits a near-perfect matching simple graph `M : SimpleGraph V`
supported inside `S`: if `Even #S`, every vertex of `S` has a unique neighbor in `M`; if `Odd #S`,
some vertex `u₀ ∈ S` is isolated in `M` and every `u ∈ S` with `u ≠ u₀` has a unique neighbor in
`M`. -/
theorem exists_nearPerfectMatching_on_finset {V : Type*} (S : Finset V) :
    ∃ M : SimpleGraph V,
      (∀ u v : V, M.Adj u v → u ∈ S ∧ v ∈ S) ∧
        (Even #S → ∀ u ∈ S, ∃! v : V, M.Adj u v) ∧
        (Odd #S → ∃ u₀ ∈ S,
          (∀ v : V, ¬ M.Adj u₀ v) ∧ ∀ u ∈ S, u ≠ u₀ → ∃! v : V, M.Adj u v) := by
  classical
  rcases Nat.even_or_odd #S with hEven | hOdd
  · obtain ⟨μ, hμS, -⟩ := PaperLib.Finset.exists_involution_of_even_card hEven
    let M := matchingGraphOfInvolution S μ hμS
    refine ⟨M, ?_, ?_, fun hOdd ↦ (Nat.not_even_iff_odd.mpr hOdd hEven).elim⟩
    · intro u v ⟨hu, huv⟩
      exact ⟨hu, huv ▸ (hμS u hu).1⟩
    · intro _ u hu
      exact ⟨μ u, ⟨hu, rfl⟩, fun v ⟨_, huv⟩ ↦ huv.symm⟩
  · obtain ⟨k, hk⟩ := hOdd
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    set U := S.erase u₀
    have hEvenU : Even #U := by
      have h1 : #U = #S - 1 := Finset.card_erase_of_mem hu₀
      exact ⟨k, by omega⟩
    obtain ⟨μ, hμU, -⟩ := PaperLib.Finset.exists_involution_of_even_card hEvenU
    let M := matchingGraphOfInvolution U μ hμU
    refine ⟨M, ?_, fun hEven ↦ (Nat.not_even_iff_odd.mpr ⟨k, hk⟩ hEven).elim, ?_⟩
    · intro u v ⟨hu, huv⟩
      exact ⟨Finset.erase_subset _ _ hu, Finset.erase_subset _ _ (huv ▸ (hμU u hu).1)⟩
    · intro _
      refine ⟨u₀, hu₀, fun v ⟨hu₀U, _⟩ ↦ Finset.notMem_erase u₀ S hu₀U, fun u hu hne ↦ ?_⟩
      have huU : u ∈ U := Finset.mem_erase.mpr ⟨hne, hu⟩
      exact ⟨μ u, ⟨huU, rfl⟩, fun v ⟨_, huv⟩ ↦ huv.symm⟩

end NearPerfectMatching

/-! ### 5. Exact Matrix Product Factorizations of Even-Part Blow-Ups -/

section EvenBlowup

/-- If `G` is a blow-up of `F` along `f : V → W` on a finite vertex type `V` and every fiber over
a non-isolated vertex of `F` has even cardinality, then there exists a simple graph `K` on `V`,
supported inside the fibers over non-isolated vertices of `F`, such that `(G, K)` is an exact
matrix product factorization of `G`. -/
theorem IsBlowupOf.exists_isMatrixProductFactorization_of_even_parts {V W : Type*} [Fintype V]
    [DecidableEq W] {G : SimpleGraph V} {F : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G F f)
    (heven : ∀ w : W, (∃ w' : W, F.Adj w w') → Even #{v : V | f v = w}) :
    ∃ K : SimpleGraph V,
      (∀ u v : V, K.Adj u v → f u = f v ∧ ∃ w' : W, F.Adj (f u) w') ∧
        IsMatrixProductFactorization G G K := by
  classical
  let nonIso (w : W) : Prop := ∃ w' : W, F.Adj w w'
  let μ (w : W) : V → V :=
    if hw : nonIso w then
      (PaperLib.Finset.exists_involution_of_even_card (heven w hw)).choose
    else id
  have hμ_spec {w : W} (hw : nonIso w) {x : V} (hx : f x = w) :
      f (μ w x) = w ∧ μ w x ≠ x ∧ μ w (μ w x) = x := by
    have hchoose := (PaperLib.Finset.exists_involution_of_even_card (heven w hw)).choose_spec.1 x
      (by simp [hx])
    have hμeq : μ w =
        (PaperLib.Finset.exists_involution_of_even_card (heven w hw)).choose := by
      simp [μ, hw]
    rw [← hμeq] at hchoose
    exact ⟨by simpa using hchoose.1, hchoose.2.1, hchoose.2.2⟩
  let K : SimpleGraph V :=
    { Adj := fun x y ↦ nonIso (f x) ∧ μ (f x) x = y
      symm := ⟨fun x y ⟨hw, hxy⟩ ↦ by
        obtain ⟨hf, -, hinv⟩ := hμ_spec hw rfl
        have hfy : f y = f x := hxy ▸ hf
        exact ⟨hfy ▸ hw, by rw [hfy, ← hxy, hinv]⟩⟩
      loopless := ⟨fun x ⟨hw, hxx⟩ ↦ (hμ_spec hw rfl).2.1 hxx⟩ }
  refine ⟨K, fun u v ⟨hw, huv⟩ ↦ ⟨(huv ▸ (hμ_spec hw rfl).1).symm, hw⟩, fun u v ↦ ⟨?_, ?_⟩⟩
  · intro huv
    have hfuv : F.Adj (f u) (f v) := (h.adj_iff u v).mp huv
    have hv_nonIso : nonIso (f v) := ⟨f u, hfuv.symm⟩
    obtain ⟨hfz, -, -⟩ := hμ_spec hv_nonIso (x := v) rfl
    refine ⟨μ (f v) v, ⟨?_, ?_⟩, fun z ⟨_, hKz⟩ ↦ ?_⟩
    · exact (h.adj_iff u (μ (f v) v)).mpr (hfz.symm ▸ hfuv)
    · have hKvz : K.Adj v (μ (f v) v) := ⟨hv_nonIso, rfl⟩
      exact hKvz.symm
    · exact hKz.symm.2.symm
  · intro huv z ⟨hGz, hKz⟩
    obtain ⟨hv_nonIso, hzv⟩ := hKz.symm
    have hfz : f z = f v := hzv ▸ (hμ_spec hv_nonIso (x := v) rfl).1
    exact huv ((h.adj_iff u v).mpr (hfz ▸ (h.adj_iff u z).mp hGz))

/-- If `G` is a blow-up of `F` along `f : V → W` on a finite vertex type `V` and every fiber over
a non-isolated vertex of `F` has even cardinality, then `G` is matrix-product factorizable. -/
theorem IsBlowupOf.isMatrixProductFactorizable_of_even_parts {V W : Type*} [Fintype V]
    [DecidableEq W] {G : SimpleGraph V} {F : SimpleGraph W} {f : V → W}
    (h : IsBlowupOf G F f)
    (heven : ∀ w : W, (∃ w' : W, F.Adj w w') → Even #{v : V | f v = w}) :
    IsMatrixProductFactorizable G := by
  obtain ⟨K, _, hK⟩ := IsBlowupOf.exists_isMatrixProductFactorization_of_even_parts h heven
  exact ⟨G, K, hK⟩

/-- Every finite complete multipartite graph `completeMultipartiteGraph V` whose parts all have
even cardinality is matrix-product factorizable. -/
theorem isMatrixProductFactorizable_completeMultipartiteGraph_of_even {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] (heven : ∀ i : ι, Even (Fintype.card (V i))) :
    IsMatrixProductFactorizable (completeMultipartiteGraph V) := by
  classical
  have := Fintype.ofFinite ι
  have hblowup : IsBlowupOf (completeMultipartiteGraph V)
      (⊤ : SimpleGraph ι) Sigma.fst :=
    isBlowupOf_comap (⊤ : SimpleGraph ι) Sigma.fst
  refine IsBlowupOf.isMatrixProductFactorizable_of_even_parts hblowup fun i _ ↦ ?_
  have hcard : #{v : Σ j, V j | v.1 = i} = Fintype.card (V i) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun (v : Σ j, V j) (hv : v ∈ Finset.univ.filter (fun v : Σ j, V j ↦ v.1 = i)) ↦
        (Equiv.cast (congrArg V (Finset.mem_filter.mp hv).2)) v.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rintro ⟨j₁, x₁⟩ hv₁ ⟨j₂, x₂⟩ hv₂ heq
      have hj₁ : j₁ = i := (Finset.mem_filter.mp hv₁).2
      have hj₂ : j₂ = i := (Finset.mem_filter.mp hv₂).2
      subst hj₁; subst hj₂
      simpa using heq
    · intro x _
      exact ⟨⟨i, x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hcard]
  exact heven i

/-- Every complete equipartite graph `completeEquipartiteGraph r t` with even part size `t` is
matrix-product factorizable. -/
theorem isMatrixProductFactorizable_completeEquipartiteGraph_of_even {t : ℕ} (r : ℕ)
    (ht : Even t) :
    IsMatrixProductFactorizable (completeEquipartiteGraph r t) := by
  have hblowup :
      IsBlowupOf (completeEquipartiteGraph r t)
        (⊤ : SimpleGraph (Fin r)) Prod.fst :=
    isBlowupOf_comap (⊤ : SimpleGraph (Fin r)) Prod.fst
  refine IsBlowupOf.isMatrixProductFactorizable_of_even_parts hblowup fun i _ ↦ ?_
  have hcard : #{v : Fin r × Fin t | v.1 = i} = t := by
    conv_rhs => rw [← Fintype.card_fin t, ← Finset.card_univ]
    refine Finset.card_bij (fun (v : Fin r × Fin t) _ ↦ v.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rintro ⟨i₁, j₁⟩ hv₁ ⟨i₂, j₂⟩ hv₂ rfl
      have hi₁ : i₁ = i := (Finset.mem_filter.mp hv₁).2
      have hi₂ : i₂ = i := (Finset.mem_filter.mp hv₂).2
      subst hi₁; subst hi₂
      rfl
    · intro j _
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hcard]
  exact ht

/-- Any finite complete multipartite graph `G` (`G.IsCompleteMultipartite`) in which every maximal
non-adjacency class `{u : V | ¬ G.Adj v u}` has even cardinality is matrix-product factorizable. -/
theorem IsCompleteMultipartite.isMatrixProductFactorizable_of_even {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCompleteMultipartite)
    (heven : ∀ v : V, Even #{u : V | ¬ G.Adj v u}) :
    IsMatrixProductFactorizable G := by
  classical
  refine (Iso.isMatrixProductFactorizable_iff hG.iso).mpr ?_
  refine isMatrixProductFactorizable_completeMultipartiteGraph_of_even fun c ↦ ?_
  have hcard :
      Fintype.card {x : V // hG.setoid.r c.out x} = #{u : V | ¬ G.Adj c.out u} :=
    (Fintype.card_congr
      (Equiv.subtypeEquivRight (p := hG.setoid.r c.out) (q := fun u ↦ ¬ G.Adj c.out u)
        fun _ ↦ Iff.rfl)).trans
      (Fintype.card_subtype (fun u : V ↦ ¬ G.Adj c.out u))
  rw [hcard]
  exact heven c.out

end EvenBlowup

end PaperLib.SimpleGraph
