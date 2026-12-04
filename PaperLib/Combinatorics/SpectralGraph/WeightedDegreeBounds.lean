/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity

import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Weighted Graph Degree–Eigenvalue Bounds (Farber–Kaminer)

This module develops vertex weighted degrees, induced weighted subgraphs, weighted complements,
and the ascending combinatorial Laplacian spectrum
`PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue` on finite weighted undirected graphs
`PaperLib.SimpleGraph.WeightedGraph V`, together with Farber–Kaminer's degree–eigenvalue sandwich
bounds:
\[
  d_m(X) - \Delta(X[l_m]) \le \lambda_m(X) \le d_{m-1}(X) + (m - 1) a - \delta(X[s_{m-1}]).
\]

## Main declarations

- **Weighted degrees & extrema**: `PaperLib.SimpleGraph.WeightedGraph.weightedDegree`,
  `PaperLib.SimpleGraph.WeightedGraph.maxWeightedDegree`,
  `PaperLib.SimpleGraph.WeightedGraph.minWeightedDegree`,
  `PaperLib.SimpleGraph.WeightedGraph.maxEdgeWeight`,
  `PaperLib.SimpleGraph.WeightedGraph.weightedDegree_ofSimpleGraph`.
- **Induced subgraphs & weighted complement**: `PaperLib.SimpleGraph.WeightedGraph.induce`,
  `PaperLib.SimpleGraph.WeightedGraph.weightedCompl`,
  `PaperLib.SimpleGraph.WeightedGraph.weightedCompl_laplacian_add`,
  `PaperLib.SimpleGraph.WeightedGraph.weightedCompl_ofSimpleGraph`.
- **Ascending spectrum & complement duality**:
  `PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue`,
  `PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue_mono`,
  `PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue_zero`,
  `PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue_ofSimpleGraph`,
  `PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue_one_eq_algebraicConnectivity`,
  `PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue_add_weightedCompl`.
- **Farber–Kaminer weighted degree–eigenvalue bounds**:
  `PaperLib.SimpleGraph.WeightedGraph.sub_maxWeightedDegree_le_ascLapEigenvalue`,
  `PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue_le_add_maxEdgeWeight_sub_minWeightedDegree`,
  `PaperLib.SimpleGraph.WeightedGraph.exists_monotone_equiv_weightedDegree`,
  `PaperLib.SimpleGraph.WeightedGraph.sub_maxWeightedDegree_le_ascLapEigenvalue_of_monotone`, and
  `PaperLib.SimpleGraph.WeightedGraph.ascLapEigenvalue_le_add_maxEdgeWeight_sub_minWeightedDegree_`
  `of_monotone`.
- **Witness**: `PaperLib.SimpleGraph.WeightedGraph.weightedK2_ascLapEigenvalue_bounds`.
-/

public section

open scoped Matrix InnerProductSpace

namespace PaperLib.SimpleGraph.WeightedGraph

open _root_.SimpleGraph

/-! ### 1. Weighted Degrees, Extrema, and Induced Weighted Subgraphs -/

section DegreesAndSubgraphs

variable {V : Type*}

/-- Weighted degree `∑ w, X.weight v w` of a vertex `v` in a finite weighted graph `X`. -/
def weightedDegree [Fintype V] (X : WeightedGraph V) (v : V) : ℝ :=
  ∑ w : V, X.weight v w

lemma weightedDegree_def [Fintype V] (X : WeightedGraph V) (v : V) :
    X.weightedDegree v = ∑ w : V, X.weight v w := by
  rfl

/-- Weighted degree is always nonnegative. -/
theorem weightedDegree_nonneg [Fintype V] (X : WeightedGraph V) (v : V) :
    0 ≤ X.weightedDegree v :=
  Finset.sum_nonneg fun w _ ↦ X.weight_nonneg v w

/-- For an unweighted simple graph `G`, `(ofSimpleGraph G).weightedDegree v` equals `G.degree v`.
-/
theorem weightedDegree_ofSimpleGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (ofSimpleGraph G).weightedDegree v = (G.degree v : ℝ) := by
  classical
  rw [weightedDegree_def, G.degree_eq_sum_if_adj (R := ℝ) v]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ofSimpleGraph_weight_def]

/-- Maximum weighted degree of `X` (totalized to `0` when `V` is empty). -/
def maxWeightedDegree [Fintype V] (X : WeightedGraph V) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.sup' h X.weightedDegree else 0

lemma maxWeightedDegree_def [Fintype V] (X : WeightedGraph V) :
    X.maxWeightedDegree =
      if h : (Finset.univ : Finset V).Nonempty then Finset.univ.sup' h X.weightedDegree else 0 :=
  by rfl

@[simp]
theorem maxWeightedDegree_isEmpty [Fintype V] [IsEmpty V] (X : WeightedGraph V) :
    X.maxWeightedDegree = 0 := by
  simp [maxWeightedDegree_def]

theorem maxWeightedDegree_of_nonempty [Fintype V] [Nonempty V] (X : WeightedGraph V) :
    X.maxWeightedDegree = Finset.univ.sup' Finset.univ_nonempty X.weightedDegree := by
  simp [maxWeightedDegree_def, Finset.univ_nonempty]

/-- Every vertex weighted degree is at most `X.maxWeightedDegree`. -/
theorem weightedDegree_le_maxWeightedDegree [Fintype V] (X : WeightedGraph V) (v : V) :
    X.weightedDegree v ≤ X.maxWeightedDegree := by
  have : Nonempty V := ⟨v⟩
  rw [X.maxWeightedDegree_of_nonempty]
  exact Finset.le_sup' X.weightedDegree (Finset.mem_univ v)

/-- `X.maxWeightedDegree` is always nonnegative. -/
theorem maxWeightedDegree_nonneg [Fintype V] (X : WeightedGraph V) :
    0 ≤ X.maxWeightedDegree := by
  by_cases h : Nonempty V
  · obtain ⟨v⟩ := h
    exact (X.weightedDegree_nonneg v).trans (X.weightedDegree_le_maxWeightedDegree v)
  · have : IsEmpty V := not_nonempty_iff.mp h
    simp

/-- Minimum weighted degree of `X` (totalized to `0` when `V` is empty). -/
def minWeightedDegree [Fintype V] (X : WeightedGraph V) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' h X.weightedDegree else 0

lemma minWeightedDegree_def [Fintype V] (X : WeightedGraph V) :
    X.minWeightedDegree =
      if h : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' h X.weightedDegree else 0 :=
  by rfl

@[simp]
theorem minWeightedDegree_isEmpty [Fintype V] [IsEmpty V] (X : WeightedGraph V) :
    X.minWeightedDegree = 0 := by
  simp [minWeightedDegree_def]

theorem minWeightedDegree_of_nonempty [Fintype V] [Nonempty V] (X : WeightedGraph V) :
    X.minWeightedDegree = Finset.univ.inf' Finset.univ_nonempty X.weightedDegree := by
  simp [minWeightedDegree_def, Finset.univ_nonempty]

/-- Every vertex weighted degree is at least `X.minWeightedDegree`. -/
theorem minWeightedDegree_le_weightedDegree [Fintype V] (X : WeightedGraph V) (v : V) :
    X.minWeightedDegree ≤ X.weightedDegree v := by
  have : Nonempty V := ⟨v⟩
  rw [X.minWeightedDegree_of_nonempty]
  exact Finset.inf'_le X.weightedDegree (Finset.mem_univ v)

/-- `X.minWeightedDegree` is always nonnegative. -/
theorem minWeightedDegree_nonneg [Fintype V] (X : WeightedGraph V) :
    0 ≤ X.minWeightedDegree := by
  by_cases h : Nonempty V
  · rw [X.minWeightedDegree_of_nonempty]
    exact (Finset.le_inf'_iff Finset.univ_nonempty X.weightedDegree).mpr fun v _ ↦
      X.weightedDegree_nonneg v
  · have : IsEmpty V := not_nonempty_iff.mp h
    simp

/-- Maximum edge weight of `X` (totalized to `0` when `V` is empty). -/
def maxEdgeWeight [Fintype V] (X : WeightedGraph V) : ℝ :=
  if h : (Finset.univ : Finset (V × V)).Nonempty then
    Finset.univ.sup' h (fun p : V × V ↦ X.weight p.1 p.2)
  else 0

lemma maxEdgeWeight_def [Fintype V] (X : WeightedGraph V) :
    X.maxEdgeWeight =
      if h : (Finset.univ : Finset (V × V)).Nonempty then
        Finset.univ.sup' h (fun p : V × V ↦ X.weight p.1 p.2)
      else 0 := by rfl

/-- Every edge weight of `X` is at most `X.maxEdgeWeight`. -/
theorem weight_le_maxEdgeWeight [Fintype V] (X : WeightedGraph V) (u v : V) :
    X.weight u v ≤ X.maxEdgeWeight := by
  have hne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(u, v), Finset.mem_univ _⟩
  simp only [maxEdgeWeight_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : V × V ↦ X.weight p.1 p.2) (Finset.mem_univ (u, v))

/-- `X.maxEdgeWeight` is always nonnegative. -/
theorem maxEdgeWeight_nonneg [Fintype V] (X : WeightedGraph V) : 0 ≤ X.maxEdgeWeight := by
  by_cases h : Nonempty V
  · obtain ⟨u⟩ := h
    exact (X.weight_nonneg u u).trans (X.weight_le_maxEdgeWeight u u)
  · have : IsEmpty V := not_nonempty_iff.mp h
    simp [maxEdgeWeight_def]

/-- Induced weighted subgraph of `X` on a vertex subset `S : Set V`. -/
def induce (X : WeightedGraph V) (S : Set V) : WeightedGraph S where
  graph := X.graph.induce S
  weight u v := X.weight u.1 v.1
  weight_symm u v := X.weight_symm u.1 v.1
  weight_pos_of_adj h := X.weight_pos_of_adj h
  weight_eq_zero_of_not_adj h := X.weight_eq_zero_of_not_adj h

@[simp, grind =]
theorem induce_graph (X : WeightedGraph V) (S : Set V) :
    (X.induce S).graph = X.graph.induce S := by rfl

@[simp, grind =]
theorem induce_weight (X : WeightedGraph V) (S : Set V) (u v : S) :
    (X.induce S).weight u v = X.weight u.1 v.1 := by rfl

/-- Weighted degree in an induced subgraph `X.induce S` is bounded above by the ambient weighted
degree in `X`. -/
theorem weightedDegree_induce_le [Fintype V] (X : WeightedGraph V) (S : Finset V) (u : S) :
    (X.induce (S : Set V)).weightedDegree u ≤ X.weightedDegree u.1 := by
  classical
  rw [weightedDegree_def, weightedDegree_def]
  calc ∑ v : S, X.weight u.1 v.1
      = ∑ v ∈ S, X.weight u.1 v := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach S (fun v ↦ X.weight u.1 v)
    _ ≤ ∑ v : V, X.weight u.1 v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ ↦ X.weight_nonneg _ _

end DegreesAndSubgraphs

/-! ### 2. Weighted Complement and Spectral Duality -/

section WeightedComplement

variable {V : Type*}

/-- Weighted complement of `X` with respect to an upper bound `a` satisfying
`∀ u v, X.weight u v ≤ a`. Distinct vertices with `X.weight u v < a` carry weight
`a - X.weight u v`. -/
noncomputable def weightedCompl (X : WeightedGraph V) (a : ℝ)
    (ha : ∀ u v, X.weight u v ≤ a) : WeightedGraph V where
  graph :=
    { Adj := fun u v ↦ u ≠ v ∧ X.weight u v < a
      symm := ⟨fun _ _ ⟨hne, hlt⟩ ↦ ⟨hne.symm, by rw [X.weight_symm]; exact hlt⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  weight u v := by classical exact if u = v then 0 else a - X.weight u v
  weight_symm u v := by
    classical
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h, X.weight_symm u v]
  weight_pos_of_adj {u v} h := by
    classical
    simp only [h.1, ↓reduceIte, sub_pos]
    exact h.2
  weight_eq_zero_of_not_adj {u v} h := by
    classical
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte, sub_eq_zero]
      have hge : a ≤ X.weight u v := not_lt.mp fun hlt ↦ h ⟨huv, hlt⟩
      exact le_antisymm (ha u v) hge |>.symm

@[simp, grind =]
theorem weightedCompl_adj_iff (X : WeightedGraph V) (a : ℝ) (ha : ∀ u v, X.weight u v ≤ a)
    (u v : V) :
    (X.weightedCompl a ha).graph.Adj u v ↔ u ≠ v ∧ X.weight u v < a := by rfl

theorem weightedCompl_weight_apply [DecidableEq V] (X : WeightedGraph V) (a : ℝ)
    (ha : ∀ u v, X.weight u v ≤ a) (u v : V) :
    (X.weightedCompl a ha).weight u v = if u = v then 0 else a - X.weight u v := by
  unfold weightedCompl
  dsimp only
  by_cases h : u = v <;> simp [h]

/-- For an unweighted simple graph `G`, `(ofSimpleGraph G).weightedCompl 1 _` matches
`ofSimpleGraph Gᶜ`. -/
theorem weightedCompl_ofSimpleGraph (G : SimpleGraph V)
    (ha : ∀ u v, (ofSimpleGraph G).weight u v ≤ 1 := fun u v ↦ by
      classical rw [ofSimpleGraph_weight_def]; split_ifs <;> norm_num) :
    (ofSimpleGraph G).weightedCompl 1 ha = ofSimpleGraph Gᶜ := by
  classical
  ext u v
  · simp only [weightedCompl_adj_iff, ofSimpleGraph_graph, compl_adj, ofSimpleGraph_weight_def]
    constructor
    · rintro ⟨hne, hlt⟩
      refine ⟨hne, fun hadj ↦ ?_⟩
      simp [hadj] at hlt
    · rintro ⟨hne, hna⟩
      simp [hne, hna]
  · simp only [weightedCompl_weight_apply, ofSimpleGraph_weight_def, compl_adj]
    by_cases huv : u = v
    · simp [huv]
    · by_cases hadj : G.Adj u v <;> simp [huv, hadj]

/-- Complementary weighted degree formula:
`(X.weightedCompl a ha).weightedDegree v = (|V| - 1) * a - X.weightedDegree v`. -/
theorem weightedDegree_weightedCompl [Fintype V] (X : WeightedGraph V) (a : ℝ)
    (ha : ∀ u v, X.weight u v ≤ a) (v : V) :
    (X.weightedCompl a ha).weightedDegree v =
      ((Fintype.card V : ℝ) - 1) * a - X.weightedDegree v := by
  classical
  have : Nonempty V := ⟨v⟩
  rw [weightedDegree_def, weightedDegree_def]
  have hsum :
      ∑ w : V, ((X.weightedCompl a ha).weight v w + X.weight v w) =
        ∑ w : V, (if v = w then (0 : ℝ) else a) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [weightedCompl_weight_apply]
    by_cases hvw : v = w
    · subst hvw; simp
    · simp [hvw]
  rw [Finset.sum_add_distrib] at hsum
  have hconst : ∑ w : V, (if v = w then (0 : ℝ) else a) = ((Fintype.card V : ℝ) - 1) * a := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun w ↦ if v = w then (0 : ℝ) else a) (Finset.mem_univ v)]
    simp only [↓reduceIte, zero_add]
    have hrest : ∑ w ∈ Finset.univ.erase v, (if v = w then (0 : ℝ) else a) =
        ∑ _w ∈ Finset.univ.erase v, a :=
      Finset.sum_congr rfl fun w hw ↦ by simp [(Finset.mem_erase.mp hw).1.symm]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  linarith

/-- Complementary weighted Laplacian identity:
`X.laplacian + (X.weightedCompl a ha).laplacian = a • (⊤ : SimpleGraph V).lapMatrix ℝ`. -/
theorem weightedCompl_laplacian_add [Fintype V] [DecidableEq V] (X : WeightedGraph V) (a : ℝ)
    (ha : ∀ u v, X.weight u v ≤ a) :
    X.laplacian + (X.weightedCompl a ha).laplacian = a • (⊤ : SimpleGraph V).lapMatrix ℝ := by
  ext u v
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, X.laplacian_def,
    (X.weightedCompl a ha).laplacian_def, Matrix.outLaplacian_apply, Matrix.outLaplacian_apply,
    lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have : Nonempty V := ⟨u⟩
    simp only [↓reduceIte, Matrix.outWeight_def, weightMatrix_apply, weight_self, sub_zero,
      top_adj, ne_eq, not_true_eq_false]
    have hdeg := X.weightedDegree_weightedCompl a ha u
    rw [weightedDegree_def, weightedDegree_def] at hdeg
    have htop : (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 := by simp
    rw [htop, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    linarith
  · simp only [huv, ↓reduceIte, zero_sub, weightMatrix_apply, weightedCompl_weight_apply, top_adj,
      ne_eq, not_false_eq_true]
    ring

private lemma maxWeightedDegree_induce_weightedCompl (X : WeightedGraph V) (a : ℝ)
    (ha : ∀ u v, X.weight u v ≤ a) (S : Finset V) (hS : S.Nonempty) :
    ((X.weightedCompl a ha).induce (S : Set V)).maxWeightedDegree =
      ((S.card : ℝ) - 1) * a - (X.induce (S : Set V)).minWeightedDegree := by
  classical
  have : Nonempty S := hS.coe_sort
  have hind : ∀ u : S,
      ((X.weightedCompl a ha).induce (S : Set V)).weightedDegree u =
        ((S.card : ℝ) - 1) * a - (X.induce (S : Set V)).weightedDegree u := fun u ↦ by
    have hha : ∀ x y : S, (X.induce (S : Set V)).weight x y ≤ a := fun x y ↦ by
      rw [induce_weight]; exact ha x.1 y.1
    have hcompl_eq :
        (X.weightedCompl a ha).induce (S : Set V) =
          (X.induce (S : Set V)).weightedCompl a hha := by
      ext x y
      · rw [induce_graph, SimpleGraph.induce_adj, weightedCompl_adj_iff, weightedCompl_adj_iff,
          induce_weight]
        simp
      · rw [induce_weight, weightedCompl_weight_apply, weightedCompl_weight_apply, induce_weight]
        by_cases h : x = y
        · subst h; simp
        · have hv : (x : V) ≠ (y : V) := fun hc ↦ h (Subtype.ext hc)
          simp [h, hv]
    have hdeg_s := (X.induce (S : Set V)).weightedDegree_weightedCompl a hha u
    have hcard_s : Fintype.card (S : Set V) = S.card := by simp
    rw [hcompl_eq, hdeg_s, hcard_s]
  rw [maxWeightedDegree_of_nonempty, minWeightedDegree_of_nonempty]
  refine le_antisymm ?_ ?_
  · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun u _ ↦ ?_
    rw [hind u]
    exact sub_le_sub_left
      (Finset.inf'_le (X.induce (S : Set V)).weightedDegree (Finset.mem_univ u)) _
  · obtain ⟨u, -, hu⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (X.induce (S : Set V)).weightedDegree
    calc ((S.card : ℝ) - 1) * a -
            Finset.univ.inf' Finset.univ_nonempty (X.induce (S : Set V)).weightedDegree
        = ((X.weightedCompl a ha).induce (S : Set V)).weightedDegree u := by rw [hu, ← hind u]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            ((X.weightedCompl a ha).induce (S : Set V)).weightedDegree :=
          Finset.le_sup' _ (Finset.mem_univ u)

end WeightedComplement

/-! ### 3. Ascending Weighted Laplacian Spectrum and Complement Duality -/

section AscendingSpectrum

variable {V : Type*} [Fintype V]

/-- Ascending eigenvalues `0 = λ₁(X) ≤ λ₂(X) ≤ ... ≤ λₙ(X)` of the weighted graph Laplacian
`X.laplacian`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def ascLapEigenvalue (X : WeightedGraph V) : Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  X.isHermitian_laplacian.eigenvaluesInc

lemma ascLapEigenvalue_def [DecidableEq V] (X : WeightedGraph V) :
    X.ascLapEigenvalue = X.isHermitian_laplacian.eigenvaluesInc := by
  unfold ascLapEigenvalue
  congr!

@[simp, grind =]
theorem ascLapEigenvalue_apply [DecidableEq V] (X : WeightedGraph V)
    (i : Fin (Fintype.card V)) :
    X.ascLapEigenvalue i = X.isHermitian_laplacian.eigenvalues₀ i.rev := by
  rw [ascLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]

/-- `X.ascLapEigenvalue` is monotone nondecreasing. -/
theorem ascLapEigenvalue_mono (X : WeightedGraph V) : Monotone X.ascLapEigenvalue := by
  classical
  rw [ascLapEigenvalue_def]
  exact X.isHermitian_laplacian.eigenvaluesInc_mono

/-- Every ascending Laplacian eigenvalue of a weighted graph is nonnegative. -/
theorem ascLapEigenvalue_nonneg (X : WeightedGraph V) (i : Fin (Fintype.card V)) :
    0 ≤ X.ascLapEigenvalue i := by
  classical
  rw [ascLapEigenvalue_def]
  exact X.posSemidef_laplacian.eigenvaluesInc_nonneg i

/-- On any nonempty finite vertex set, the smallest ascending Laplacian eigenvalue is `0`. -/
theorem ascLapEigenvalue_zero [Nonempty V] (X : WeightedGraph V) :
    X.ascLapEigenvalue ⟨0, Fintype.card_pos⟩ = 0 := by
  classical
  have h0_mem : (0 : ℝ) ∈ Set.range X.isHermitian_laplacian.eigenvalues := by
    rw [← X.isHermitian_laplacian.spectrum_real_eq_range_eigenvalues, ← Matrix.spectrum_toLin']
    have h1 : (1 : V → ℝ) ≠ 0 := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      exact fun h ↦ by simpa using congr_fun h v₀
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_genEigenspace_one.mpr
        (by rw [Matrix.toLin'_apply, X.laplacian_mulVec_one, zero_smul]), h1⟩).mem_spectrum
  obtain ⟨v, hv⟩ := h0_mem
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v
  have hge := X.ascLapEigenvalue_nonneg ⟨0, Fintype.card_pos⟩
  have hle : X.ascLapEigenvalue ⟨0, Fintype.card_pos⟩ ≤ X.isHermitian_laplacian.eigenvalues₀ j := by
    rw [ascLapEigenvalue_apply]
    exact X.isHermitian_laplacian.eigenvalues₀_antitone (by simp [Fin.le_def]; omega)
  have hj : X.isHermitian_laplacian.eigenvalues₀ j = 0 := by
    simpa [j, Matrix.IsHermitian.eigenvalues] using hv
  linarith

/-- For an unweighted simple graph `G`, `(ofSimpleGraph G).ascLapEigenvalue` coincides with
`G.ascLapEigenvalue`. -/
theorem ascLapEigenvalue_ofSimpleGraph (G : SimpleGraph V) :
    (ofSimpleGraph G).ascLapEigenvalue = G.ascLapEigenvalue := by
  classical
  funext i
  rw [ascLapEigenvalue_apply, SimpleGraph.ascLapEigenvalue_apply]
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr (ofSimpleGraph_laplacian G)
    (ofSimpleGraph G).isHermitian_laplacian (G.isHermitian_lapMatrix ℝ)
  simpa [Matrix.IsHermitian.eigenvaluesInc_def] using congr_fun hcongr i

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar :
      A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma extend_orth_orthonormal {n : ℕ} (hn_pos : 0 < n) (ones : EuclideanSpace ℝ V)
    (hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ))
    (bW : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ ones)ᗮ) (σ : Equiv.Perm (Fin (n - 1))) :
    Orthonormal ℝ (fun k : Fin n ↦
      if hk : k.val < n - 1 then (bW (σ ⟨k.val, hk⟩) : EuclideanSpace ℝ V)
      else (1 / Real.sqrt (n : ℝ)) • ones) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [orthonormal_iff_ite]; intro k l
  by_cases hk : k.val < n - 1 <;> by_cases hl : l.val < n - 1
  · simp only [hk, hl, ↓reduceDIte]
    have heq : σ ⟨k.val, hk⟩ = σ ⟨l.val, hl⟩ ↔ k = l := by
      simp [σ.injective.eq_iff, Fin.ext_iff]
    simpa [heq] using orthonormal_iff_ite.mp bW.orthonormal (σ ⟨k.val, hk⟩) (σ ⟨l.val, hl⟩)
  · have hne : k ≠ l := fun h ↦ hl (h ▸ hk)
    simp only [hk, hl, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW (σ ⟨k.val, hk⟩)).2, mul_zero]
  · have hne : k ≠ l := fun h ↦ hk (h.symm ▸ hl)
    have horth : ⟪ones, (bW (σ ⟨l.val, hl⟩) : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW (σ ⟨l.val, hl⟩)).2
    simp only [hk, hl, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
      star_trivial, horth, mul_zero]
  · have heq : k = l := Fin.ext (by omega)
    simp only [hl, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hones_sq]
    have : (n : ℝ) ≠ 0 := hn_rpos.ne'
    field_simp; rw [Real.sq_sqrt hn_rpos.le]

/-- **Weighted complement spectral duality**: for `1 ≤ i.1`,
`X.ascLapEigenvalue i + (X.weightedCompl a ha).ascLapEigenvalue ⟨|V| - i.1, _⟩ = |V| * a`. -/
theorem ascLapEigenvalue_add_weightedCompl (X : WeightedGraph V) (a : ℝ)
    (ha : ∀ u v, X.weight u v ≤ a) {i : Fin (Fintype.card V)} (hi : 1 ≤ i.1) :
    X.ascLapEigenvalue i +
        (X.weightedCompl a ha).ascLapEigenvalue ⟨Fintype.card V - i.1, by omega⟩ =
      (Fintype.card V : ℝ) * a := by
  classical
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hn_pos : 0 < n := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  let Y := X.weightedCompl a ha
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let LX : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin X.laplacian
  have hLX_symm : LX.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_laplacian
  have hLX_ones : LX ones = 0 := PiLp.ext fun x ↦ by
    dsimp only [LX, ones]
    rw [Matrix.toLpLin_apply]
    exact congr_fun X.laplacian_mulVec_one x
  have hW_invX : ∀ v ∈ W, LX v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hLX_symm v ones, hLX_ones, inner_zero_right]
  let LXW : W →ₗ[ℝ] W := LX.restrict hW_invX
  have hLXW_symm : LXW.IsSymmetric := hLX_symm.restrict_invariant hW_invX
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLXW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLXW_symm.eigenvalues hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W → ∑ x : V, v.ofLp x = 0 := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply] at hv
    simpa [ones, RCLike.inner_apply, conj_trivial] using hv
  have hKnW : ∀ v ∈ W, ((⊤ : SimpleGraph V).lapMatrix ℝ) *ᵥ v.ofLp = (n : ℝ) • v.ofLp := by
    intro v hv; ext x
    rw [lapMatrix_top_mulVec_apply, hmem_W v hv, sub_zero, Pi.smul_apply, smul_eq_mul]
  have hLY_rel : ∀ v ∈ W,
      Y.laplacian *ᵥ v.ofLp = ((n : ℝ) * a) • v.ofLp - X.laplacian *ᵥ v.ofLp := by
    intro v hv
    have hsum : X.laplacian *ᵥ v.ofLp + Y.laplacian *ᵥ v.ofLp =
        (a • (⊤ : SimpleGraph V).lapMatrix ℝ) *ᵥ v.ofLp := by
      rw [← Matrix.add_mulVec, X.weightedCompl_laplacian_add a ha]
    rw [Matrix.smul_mulVec, hKnW v hv, smul_smul, mul_comm a (n : ℝ)] at hsum
    exact eq_sub_of_add_eq' hsum
  let BXvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  let BYvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW (Fin.rev ⟨k.val, hk⟩) : EuclideanSpace ℝ V) else c • ones
  have hBX_orth : Orthonormal ℝ BXvec := by
    simpa [BXvec, c] using extend_orth_orthonormal hn_pos ones hones_sq bW (Equiv.refl _)
  have hBY_orth : Orthonormal ℝ BYvec := by
    simpa [BYvec, c] using extend_orth_orthonormal hn_pos ones hones_sq bW Fin.revPerm
  let BX : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) := OrthonormalBasis.mk hBX_orth
    (hBX_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  let BY : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) := OrthonormalBasis.mk hBY_orth
    (hBY_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  let lamX : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  let lamY : Fin n → ℝ := fun k ↦
    if hk : k.val < n - 1 then (n : ℝ) * a - lamW (Fin.rev ⟨k.val, hk⟩) else 0
  have hlamW_bounds : ∀ j : Fin (n - 1), 0 ≤ lamW j ∧ lamW j ≤ (n : ℝ) * a := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have heigX : X.laplacian *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLXW_symm.apply_eigenvectorBasis hm j))
    have heigY : Y.laplacian *ᵥ u = ((n : ℝ) * a - lamW j) • u := by
      rw [hLY_rel _ (bW j).2, heigX, sub_smul]
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs] using hnorm
    have hXnn : 0 ≤ u ⬝ᵥ (X.laplacian *ᵥ u) := X.dotProduct_laplacian_mulVec_nonneg u
    have hYnn : 0 ≤ u ⬝ᵥ (Y.laplacian *ᵥ u) := Y.dotProduct_laplacian_mulVec_nonneg u
    rw [heigX, dotProduct_smul, smul_eq_mul, hu1, mul_one] at hXnn
    rw [heigY, dotProduct_smul, smul_eq_mul, hu1, mul_one] at hYnn
    exact ⟨hXnn, by linarith⟩
  have hlamX_anti : Antitone lamX := fun k l hkl ↦ by
    by_cases hl : l.val < n - 1
    · have hk : k.val < n - 1 := lt_of_le_of_lt hkl hl
      simp only [lamX, hk, hl, ↓reduceDIte]
      exact hLXW_symm.eigenvalues_antitone hm (by exact hkl)
    · by_cases hk : k.val < n - 1
      · simp only [lamX, hk, hl, ↓reduceDIte]; exact (hlamW_bounds ⟨k.val, hk⟩).1
      · simp only [lamX, hk, hl, ↓reduceDIte, le_rfl]
  have hlamY_anti : Antitone lamY := fun k l hkl ↦ by
    by_cases hl : l.val < n - 1
    · have hk : k.val < n - 1 := lt_of_le_of_lt hkl hl
      simp only [lamY, hk, hl, ↓reduceDIte]
      have hsub : Fin.rev ⟨l.val, hl⟩ ≤ Fin.rev ⟨k.val, hk⟩ :=
        Fin.rev_le_rev.mpr (by exact hkl)
      linarith [hLXW_symm.eigenvalues_antitone hm hsub]
    · by_cases hk : k.val < n - 1
      · simp only [lamY, hk, hl, ↓reduceDIte]
        linarith [(hlamW_bounds (Fin.rev ⟨k.val, hk⟩)).2]
      · simp only [lamY, hk, hl, ↓reduceDIte, le_rfl]
  have hBXeig : ∀ k : Fin n, X.laplacian *ᵥ ⇑(BX k) = lamX k • ⇑(BX k) := fun k ↦ by
    dsimp [BX]; rw [OrthonormalBasis.coe_mk]
    by_cases hk : k.val < n - 1
    · simp only [BXvec, lamX, hk, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLXW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
    · simp only [BXvec, lamX, hk, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp (show LX (c • ones) = 0 by rw [map_smul, hLX_ones, smul_zero])
  have hBYeig : ∀ k : Fin n, Y.laplacian *ᵥ ⇑(BY k) = lamY k • ⇑(BY k) := fun k ↦ by
    dsimp [BY]; rw [OrthonormalBasis.coe_mk]
    by_cases hk : k.val < n - 1
    · simp only [BYvec, lamY, hk, ↓reduceDIte]
      rw [hLY_rel _ (bW (Fin.rev ⟨k.val, hk⟩)).2]
      have hsub : X.laplacian *ᵥ ⇑(bW (Fin.rev ⟨k.val, hk⟩) : EuclideanSpace ℝ V) =
          lamW (Fin.rev ⟨k.val, hk⟩) • ⇑(bW (Fin.rev ⟨k.val, hk⟩) : EuclideanSpace ℝ V) :=
        congrArg WithLp.ofLp (congrArg Subtype.val
          (hLXW_symm.apply_eigenvectorBasis hm (Fin.rev ⟨k.val, hk⟩)))
      rw [hsub, sub_smul]
    · simp only [BYvec, lamY, hk, ↓reduceDIte, zero_smul, Y]
      have hones_eq : ⇑(c • ones) = fun _ : V ↦ c := by ext x; simp [ones]
      rw [hones_eq, WeightedGraph.laplacian_mulVec_const]
  have hXeig0 := eigenvalues₀_eq_of_orthonormalBasis_antitone X.isHermitian_laplacian BX lamX
    hlamX_anti hBXeig
  have hYeig0 := eigenvalues₀_eq_of_orthonormalBasis_antitone Y.isHermitian_laplacian BY lamY
    hlamY_anti hBYeig
  rw [ascLapEigenvalue_apply, ascLapEigenvalue_apply, hXeig0, hYeig0]
  have : i.1 < Fintype.card V := i.2
  have hrev1 : i.rev.val < n - 1 := by
    rw [Fin.val_rev]
    change Fintype.card V - (i.1 + 1) < Fintype.card V - 1
    omega
  have hrev2 : (⟨Fintype.card V - i.1, by omega⟩ : Fin (Fintype.card V)).rev.val < n - 1 := by
    rw [Fin.val_rev]
    change Fintype.card V - (Fintype.card V - i.1 + 1) < Fintype.card V - 1
    omega
  have hlam1 : lamX i.rev = lamW ⟨i.rev.val, hrev1⟩ := by
    simp only [lamX, hrev1, ↓reduceDIte]
  have hlam2 :
      lamY (⟨Fintype.card V - i.1, by omega⟩ : Fin (Fintype.card V)).rev =
        (n : ℝ) * a -
          lamW (Fin.rev ⟨(⟨Fintype.card V - i.1, by omega⟩ : Fin (Fintype.card V)).rev.val,
            hrev2⟩) := by
    simp only [lamY, hrev2, ↓reduceDIte]
  rw [hlam1, hlam2]
  have hidx :
      Fin.rev ⟨(⟨Fintype.card V - i.1, by omega⟩ : Fin (Fintype.card V)).rev.val, hrev2⟩ =
        ⟨i.rev.val, hrev1⟩ := by
    ext
    rw [Fin.val_rev]
    change (n - 1) - ((⟨Fintype.card V - i.1, by omega⟩ : Fin (Fintype.card V)).rev.val + 1) =
      i.rev.val
    rw [Fin.val_rev, Fin.val_rev]
    change (Fintype.card V - 1) - (Fintype.card V - (Fintype.card V - i.1 + 1) + 1) =
      Fintype.card V - (i.1 + 1)
    omega
  rw [hidx]; ring

/-- On a nontrivial finite vertex type, `X.ascLapEigenvalue ⟨1, _⟩` coincides with
`X.algebraicConnectivity`. -/
theorem ascLapEigenvalue_one_eq_algebraicConnectivity [Nontrivial V] (X : WeightedGraph V) :
    X.ascLapEigenvalue ⟨1, Fintype.one_lt_card⟩ = X.algebraicConnectivity := by
  classical
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn_pos : 0 < n := by omega
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ i : V, WithLp.ofLp v i = 0 := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
    simp [ones, RCLike.inner_apply, conj_trivial]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin X.laplacian
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_laplacian
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    dsimp only [L, ones]
    rw [Matrix.toLpLin_apply]
    exact congr_fun X.laplacian_mulVec_one x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    simpa [Bvec, c] using extend_orth_orthonormal hn_pos ones hones_sq bW (Equiv.refl _)
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) := OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin n, X.laplacian *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]
    by_cases hk : k.val < n - 1
    · simp only [Bvec, lam, hk, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
    · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp (show L (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have heig : X.laplacian *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs] using hnorm
    simpa only [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using
      X.dotProduct_laplacian_mulVec_nonneg u
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      exact hLW_symm.eigenvalues_antitone hm (by exact hij)
    · by_cases hi : i.val < n - 1
      · simp only [lam, hi, hj, ↓reduceDIte]; exact hlamW_nn ⟨i.val, hi⟩
      · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
  have heig0 : X.isHermitian_laplacian.eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone X.isHermitian_laplacian B lam hlam_anti hBeig
  let kmin : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hkmin_le : ∀ j : Fin (n - 1), lamW kmin ≤ lamW j := fun j ↦
    hLW_symm.eigenvalues_antitone hm (by simp [kmin, Fin.le_def]; omega)
  let u₀ : V → ℝ := ⇑(bW kmin : EuclideanSpace ℝ V)
  have hu₀_sum : ∑ i, u₀ i = 0 := (hmem_W (bW kmin : EuclideanSpace ℝ V)).mp (bW kmin).2
  have hu₀_dot : u₀ ⬝ᵥ u₀ = 1 := by
    have hnorm : ‖(bW kmin : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
      change ‖(bW kmin : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 kmin, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, u₀, Real.norm_eq_abs] using hnorm
  have hu₀_eig : X.laplacian *ᵥ u₀ = lamW kmin • u₀ :=
    congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm kmin))
  have hle : X.algebraicConnectivity ≤ lamW kmin := by
    have h := X.algebraicConnectivity_mul_dotProduct_le hu₀_sum
    simpa [hu₀_eig, dotProduct_smul, hu₀_dot] using h
  have hge : lamW kmin ≤ X.algebraicConnectivity := by
    obtain ⟨x, hx0, hne, hrat⟩ := X.algebraicConnectivity_attained hn2
    have hxdot : 0 < x ⬝ᵥ x := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hne
      simpa [dotProduct, sq] using Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨v₀, Finset.mem_univ _, sq_pos_of_ne_zero hv₀⟩
    let xv : EuclideanSpace ℝ V := WithLp.toLp 2 x
    let xw : W := ⟨xv, (hmem_W xv).mpr hx0⟩
    have hparseval : ∑ j : Fin (n - 1), ⟪bW j, xw⟫_ℝ ^ 2 = x ⬝ᵥ x := by
      have hp := bW.sum_sq_norm_inner_right xw
      simp only [Real.norm_eq_abs, sq_abs] at hp
      rw [hp]; change ‖xv‖ ^ 2 = _; rw [EuclideanSpace.norm_sq_eq]
      simp [xv, dotProduct, sq, Real.norm_eq_abs]
    have hxquad :
        x ⬝ᵥ (X.laplacian *ᵥ x) = ∑ j : Fin (n - 1), lamW j * ⟪bW j, xw⟫_ℝ ^ 2 := by
      have hLWx : LW xw = ∑ j : Fin (n - 1), (⟪bW j, xw⟫_ℝ * lamW j) • bW j := by
        conv_lhs => rw [← bW.sum_repr' xw]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, show LW (bW j) = lamW j • bW j from hLW_symm.apply_eigenvectorBasis hm j,
          smul_smul, mul_comm]
      calc x ⬝ᵥ (X.laplacian *ᵥ x)
          = ⟪xv, L xv⟫_ℝ := by
              rw [PiLp.inner_apply]; simp [xv, L, Matrix.toLpLin_apply, dotProduct, mul_comm]
        _ = ⟪xw, LW xw⟫_ℝ := rfl
        _ = ⟪xw, ∑ j : Fin (n - 1), (⟪bW j, xw⟫_ℝ * lamW j) • bW j⟫_ℝ :=
              congrArg (⟪xw, ·⟫_ℝ) hLWx
        _ = ∑ j : Fin (n - 1), (⟪bW j, xw⟫_ℝ * lamW j) * ⟪xw, bW j⟫_ℝ := by
              rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ inner_smul_right _ _ _
        _ = ∑ j : Fin (n - 1), lamW j * ⟪bW j, xw⟫_ℝ ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm xw (bW j)]; ring
    have hmul : lamW kmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (X.laplacian *ᵥ x) := by
      rw [hxquad, ← hparseval, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hkmin_le j) (sq_nonneg _)
    rw [← hrat, le_div_iff₀ hxdot]; exact hmul
  rw [ascLapEigenvalue_apply, heig0]
  have hrev : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev.val < n - 1 := by
    rw [Fin.val_rev]
    change Fintype.card V - (1 + 1) < Fintype.card V - 1
    omega
  dsimp only [lam]
  simp only [hrev, ↓reduceDIte]
  have heq_idx :
      (⟨(⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev.val, hrev⟩ : Fin (n - 1)) =
        kmin := by
    ext
    rw [Fin.val_rev]
  rw [heq_idx]
  exact (le_antisymm hle hge).symm

end AscendingSpectrum

/-! ### 4. Farber–Kaminer Weighted Degree–Eigenvalue Bounds -/

section FarberKaminerWeighted

variable {V : Type*} [Fintype V]

/-- **Farber–Kaminer weighted lower bound**: for any subset `L : Finset V` of cardinality
`|V| - i` on which every vertex has weighted degree at least `d`,
`d - (X.induce L).maxWeightedDegree ≤ X.ascLapEigenvalue i`. -/
theorem sub_maxWeightedDegree_le_ascLapEigenvalue (X : WeightedGraph V)
    (i : Fin (Fintype.card V)) {L : Finset V} (hL : L.card = Fintype.card V - i.1)
    {d : ℝ} (hd : ∀ v ∈ L, d ≤ X.weightedDegree v) :
    d - (X.induce (L : Set V)).maxWeightedDegree ≤ X.ascLapEigenvalue i := by
  classical
  let F : Submodule ℝ (V → ℝ) :=
    { carrier := {x : V → ℝ | ∀ v ∉ L, x v = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy v hv ↦ by simp [hx v hv, hy v hv]
      smul_mem' := fun c _ hx v hv ↦ by simp [hx v hv] }
  let e : F ≃ₗ[ℝ] (L → ℝ) :=
    { toFun := fun x v ↦ x.1 v.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨fun v ↦ if hv : v ∈ L then y ⟨v, hv⟩ else 0,
        fun v hv ↦ by simp [hv]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun v ↦ by
        by_cases hv : v ∈ L
        · simp [hv]
        · simp [hv, hx v hv]
      right_inv := fun y ↦ funext fun ⟨v, hv⟩ ↦ by simp [hv] }
  have hF_dim : Module.finrank ℝ F = Fintype.card V - i.1 := by
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe, hL]
  have hF_pos : 1 ≤ Module.finrank ℝ F := by rw [hF_dim]; omega
  obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F = ⊥) ↦ by
    rw [h, finrank_bot] at hF_pos; omega
  have hinf_le :
      Matrix.subspaceInfNonZero (Matrix.rayleighQuotient X.laplacian) F ≤
        X.ascLapEigenvalue i := by
    rw [ascLapEigenvalue_def, X.isHermitian_laplacian.eigenvaluesInc_eq_maxMinFunctional i,
      ← hF_dim]
    have hbddA : BddAbove {r : ℝ | ∃ F' : Submodule ℝ (V → ℝ),
        Module.finrank ℝ F' = Module.finrank ℝ F ∧
          Matrix.subspaceInfNonZero (Matrix.rayleighQuotient X.laplacian) F' = r} := by
      have : Nonempty V := Fintype.card_pos_iff.mp i.pos
      refine ⟨X.isHermitian_laplacian.eigenvaluesInc
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, ?_⟩
      rintro r ⟨F', hF', rfl⟩
      have hne : ∃ y ∈ F', y ≠ 0 :=
        Submodule.exists_mem_ne_zero_of_ne_bot fun (h : F' = ⊥) ↦ by
          rw [h, finrank_bot] at hF'; omega
      obtain ⟨y, hyF', hy0⟩ := hne
      exact (csInf_le (X.isHermitian_laplacian.bddBelow_rayleighQuotient F')
        ⟨y, hyF', hy0, rfl⟩).trans
          (X.isHermitian_laplacian.rayleighQuotient_le_eigenvaluesInc_last hy0)
    exact le_csSup hbddA ⟨F, rfl, rfl⟩
  refine le_trans ?_ hinf_le
  refine le_csInf ⟨_, x₀, hx₀F, hx₀0, rfl⟩ ?_
  rintro r ⟨x, hxF, hx0, rfl⟩
  rw [Matrix.le_rayleighQuotient_iff hx0]
  have hdir : x ⬝ᵥ (X.laplacian *ᵥ x) =
      ∑ u : V, X.weightedDegree u * x u ^ 2 -
        ∑ u : V, ∑ v : V, X.weight u v * (x u * x v) := by
    rw [X.dotProduct_laplacian_mulVec_eq_dirichlet]
    have hsq : ∀ u v : V, X.weight u v * (x u - x v) ^ 2 =
        X.weight u v * x u ^ 2 + X.weight u v * x v ^ 2 - 2 * (X.weight u v * (x u * x v)) :=
      fun _ _ ↦ by ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym : ∑ u : V, ∑ v : V, X.weight u v * x v ^ 2 =
        ∑ u : V, ∑ v : V, X.weight u v * x u ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        rw [X.weight_symm v u]
    have hdeg : ∑ u : V, ∑ v : V, X.weight u v * x u ^ 2 =
        ∑ u : V, X.weightedDegree u * x u ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, weightedDegree_def]
    rw [hsym, hdeg]; ring
  have hsub1 : ∑ u : V, X.weightedDegree u * x u ^ 2 =
      ∑ u ∈ L, X.weightedDegree u * x u ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ L) fun u _ hu ↦ ?_).symm
    rw [hxF u hu]; simp
  have hsub2 : ∑ u : V, ∑ v : V, X.weight u v * (x u * x v) =
      ∑ u ∈ L, ∑ v ∈ L, X.weight u v * (x u * x v) := by
    have hs : ∀ u : V, ∑ v : V, X.weight u v * (x u * x v) =
        ∑ v ∈ L, X.weight u v * (x u * x v) := fun u ↦
      (Finset.sum_subset (Finset.subset_univ L) fun v _ hv ↦ by rw [hxF v hv]; simp).symm
    simp_rw [hs]
    exact (Finset.sum_subset (Finset.subset_univ L) fun u _ hu ↦ by
      refine Finset.sum_eq_zero fun v _ ↦ by rw [hxF u hu]; simp).symm
  have hdot : x ⬝ᵥ x = ∑ u ∈ L, x u ^ 2 := by
    simp_rw [dotProduct, ← sq]
    refine (Finset.sum_subset (Finset.subset_univ L) fun u _ hu ↦ ?_).symm
    simp [hxF u hu]
  have hlower1 : d * (x ⬝ᵥ x) ≤ ∑ u ∈ L, X.weightedDegree u * x u ^ 2 := by
    rw [hdot, Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right (hd u hu) (sq_nonneg _)
  have hupper2 : ∑ u ∈ L, ∑ v ∈ L, X.weight u v * (x u * x v) ≤
      (X.induce (L : Set V)).maxWeightedDegree * (x ⬝ᵥ x) := by
    have hpair : ∑ u ∈ L, ∑ v ∈ L, X.weight u v * (x u * x v) ≤
        ∑ u ∈ L, ∑ v ∈ L, X.weight u v * ((x u ^ 2 + x v ^ 2) / 2) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x u - x v)]) (X.weight_nonneg u v)
    have hsplit : ∑ u ∈ L, ∑ v ∈ L, X.weight u v * ((x u ^ 2 + x v ^ 2) / 2) =
        ∑ u ∈ L, (∑ v ∈ L, X.weight u v) * x u ^ 2 := by
      have hterm : ∀ u v : V, X.weight u v * ((x u ^ 2 + x v ^ 2) / 2) =
          X.weight u v * (x u ^ 2 / 2) + X.weight u v * (x v ^ 2 / 2) := fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsymm : ∑ u ∈ L, ∑ v ∈ L, X.weight u v * (x v ^ 2 / 2) =
          ∑ u ∈ L, ∑ v ∈ L, X.weight u v * (x u ^ 2 / 2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          rw [X.weight_symm v u]
      rw [hsymm, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hdeg_ind : ∑ u ∈ L, (∑ v ∈ L, X.weight u v) * x u ^ 2 ≤
        (X.induce (L : Set V)).maxWeightedDegree * (x ⬝ᵥ x) := by
      rw [hdot, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hle := (X.induce (L : Set V)).weightedDegree_le_maxWeightedDegree ⟨u, hu⟩
      rw [weightedDegree_def, Finset.univ_eq_attach] at hle
      rwa [← Finset.sum_attach L (fun v ↦ X.weight u v)]
    exact hpair.trans (hsplit.symm ▸ hdeg_ind)
  rw [hdir, hsub1, hsub2]
  linarith

/-- **Farber–Kaminer weighted upper bound**: for `1 ≤ i.1`, any subset `S : Finset V` of
cardinality `i.1` on which every vertex has weighted degree at most `d`, and any edge-weight upper
bound `a` (`∀ u v, X.weight u v ≤ a`),
`X.ascLapEigenvalue i ≤ d + i.1 * a - (X.induce S).minWeightedDegree`. -/
theorem ascLapEigenvalue_le_add_maxEdgeWeight_sub_minWeightedDegree (X : WeightedGraph V)
    {i : Fin (Fintype.card V)} (hi : 1 ≤ i.1) {S : Finset V} (hS : S.card = i.1)
    {d a : ℝ} (ha : ∀ u v, X.weight u v ≤ a) (hd : ∀ v ∈ S, X.weightedDegree v ≤ d) :
    X.ascLapEigenvalue i ≤ d + (i.1 : ℝ) * a - (X.induce (S : Set V)).minWeightedDegree := by
  let Y := X.weightedCompl a ha
  let j : Fin (Fintype.card V) := ⟨Fintype.card V - i.1, by omega⟩
  have hjS : S.card = Fintype.card V - j.1 := by dsimp [j]; omega
  have hdY : ∀ v ∈ S, ((Fintype.card V : ℝ) - 1) * a - d ≤ Y.weightedDegree v := fun v hv ↦ by
    rw [weightedDegree_weightedCompl]
    linarith [hd v hv]
  have hlow := Y.sub_maxWeightedDegree_le_ascLapEigenvalue j hjS hdY
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [maxWeightedDegree_induce_weightedCompl X a ha S hS_ne, hS] at hlow
  have hcompl := X.ascLapEigenvalue_add_weightedCompl a ha hi
  change X.ascLapEigenvalue i + Y.ascLapEigenvalue j = (Fintype.card V : ℝ) * a at hcompl
  linarith

/-- Existence of a vertex ordering `π : Fin |V| ≃ V` making `X.weightedDegree ∘ π` monotone
nondecreasing. -/
theorem exists_monotone_equiv_weightedDegree (X : WeightedGraph V) :
    ∃ π : Fin (Fintype.card V) ≃ V, Monotone (X.weightedDegree ∘ π) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin (Fintype.card V) → ℝ := X.weightedDegree ∘ e
  let σ := Tuple.sort f
  refine ⟨σ.trans e, ?_⟩
  intro a b hab
  exact Tuple.monotone_sort f hab

/-- **Farber–Kaminer weighted lower bound (sorted-degree form)**: for any monotone vertex ordering
`π : Fin |V| ≃ V`, `d_i(X) - Δ(X[l_i]) ≤ λ_i(X)` where `l_i = {π k | i ≤ k}`. -/
theorem sub_maxWeightedDegree_le_ascLapEigenvalue_of_monotone (X : WeightedGraph V)
    {π : Fin (Fintype.card V) ≃ V} (hπ : Monotone (X.weightedDegree ∘ π))
    (i : Fin (Fintype.card V)) :
    let L : Finset V := Finset.map
      ⟨fun k : {k : Fin (Fintype.card V) // i ≤ k} ↦ π k.1,
        fun _ _ h ↦ Subtype.ext (π.injective h)⟩ Finset.univ
    X.weightedDegree (π i) - (X.induce (L : Set V)).maxWeightedDegree ≤ X.ascLapEigenvalue i := by
  intro L
  have hcard : L.card = Fintype.card V - i.1 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ i ≤ k) = Finset.Ici i := by
      ext k; simp
    rw [hfilt, Fin.card_Ici]
  refine X.sub_maxWeightedDegree_le_ascLapEigenvalue i hcard fun v hv ↦ ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hv
  exact hπ k.2

/-- **Farber–Kaminer weighted upper bound (sorted-degree form)**: for `1 ≤ i.1`, any monotone
vertex ordering `π : Fin |V| ≃ V`, and any edge-weight bound `a`,
`λ_i(X) ≤ d_{i-1}(X) + i * a - δ(X[s_i])` where `s_i = {π k | k < i}`. -/
theorem ascLapEigenvalue_le_add_maxEdgeWeight_sub_minWeightedDegree_of_monotone
    (X : WeightedGraph V) {π : Fin (Fintype.card V) ≃ V} (hπ : Monotone (X.weightedDegree ∘ π))
    {i : Fin (Fintype.card V)} (hi : 1 ≤ i.1) {a : ℝ} (ha : ∀ u v, X.weight u v ≤ a) :
    let S : Finset V := Finset.map
      ⟨fun k : {k : Fin (Fintype.card V) // k < i} ↦ π k.1,
        fun _ _ h ↦ Subtype.ext (π.injective h)⟩ Finset.univ
    X.ascLapEigenvalue i ≤
      X.weightedDegree (π ⟨i.1 - 1, by omega⟩) + (i.1 : ℝ) * a -
        (X.induce (S : Set V)).minWeightedDegree := by
  intro S
  have hcard : S.card = i.1 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k < i) = Finset.Iio i := by
      ext k; simp
    rw [hfilt, Fin.card_Iio]
  refine X.ascLapEigenvalue_le_add_maxEdgeWeight_sub_minWeightedDegree hi hcard ha fun v hv ↦ ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hv
  exact hπ (by simp only [Fin.le_def]; have := k.2; simp only [Fin.lt_def] at this; omega)

end FarberKaminerWeighted

/-! ### 5. Non-Vacuity and Sharpness Witness on `weightedK2` -/

section Witness

/-- Sharpness witness on `weightedK2 w hw`: for `i = 1` (0-based), the Farber–Kaminer lower
bound on `L = {1}` yields `w ≤ 2 * w`, while the upper bound on `S = {0}` attains exact equality
`2 * w = w + w - 0`. -/
theorem weightedK2_ascLapEigenvalue_bounds {w : ℝ} (hw : 0 < w) :
    let X := weightedK2 w hw
    let i : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
    let L : Finset (Fin 2) := {1}
    let S : Finset (Fin 2) := {0}
    X.ascLapEigenvalue i = 2 * w ∧
      X.weightedDegree 1 - (X.induce (L : Set (Fin 2))).maxWeightedDegree = w ∧
      w ≤ X.ascLapEigenvalue i ∧
      X.ascLapEigenvalue i =
        X.weightedDegree 0 + (1 : ℝ) * w - (X.induce (S : Set (Fin 2))).minWeightedDegree := by
  intro X i L S
  have hdeg0 : X.weightedDegree 0 = w := by simp [X, weightedDegree_def, Fin.sum_univ_two]
  have hdeg1 : X.weightedDegree 1 = w := by simp [X, weightedDegree_def, Fin.sum_univ_two]
  have heig : X.ascLapEigenvalue i = 2 * w := by
    rw [ascLapEigenvalue_one_eq_algebraicConnectivity, algebraicConnectivity_weightedK2]
  have hΔL : (X.induce (L : Set (Fin 2))).maxWeightedDegree = 0 := by
    have : Nonempty L := ⟨⟨1, by simp [L]⟩⟩
    have : Subsingleton L := ⟨fun a b ↦ Subtype.ext (by
      have ha := a.2; have hb := b.2; simp only [L, Finset.mem_singleton] at ha hb; rw [ha, hb])⟩
    rw [maxWeightedDegree_of_nonempty]
    simp [weightedDegree_def]
  have hδS : (X.induce (S : Set (Fin 2))).minWeightedDegree = 0 := by
    have : Nonempty S := ⟨⟨0, by simp [S]⟩⟩
    have : Subsingleton S := ⟨fun a b ↦ Subtype.ext (by
      have ha := a.2; have hb := b.2; simp only [S, Finset.mem_singleton] at ha hb; rw [ha, hb])⟩
    rw [minWeightedDegree_of_nonempty]
    simp [weightedDegree_def]
  rw [hdeg1, hdeg0, heig, hΔL, hδS]
  exact ⟨rfl, by ring, by linarith, by ring⟩

end Witness

end PaperLib.SimpleGraph.WeightedGraph
