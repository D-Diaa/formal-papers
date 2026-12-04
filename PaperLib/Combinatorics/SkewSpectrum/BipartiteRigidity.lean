/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SkewSpectrum.SkewSpectralRadius

/-!
# Bipartite Skew Spectral Radius and Sign-Diagonal Similarity Rigidity

This module develops the skew spectral radius theory of bipartite simple graphs and establishes
Cavers et al.'s bipartite spectral-radius equality and sign-diagonal similarity rigidity theorem.

Given a simple graph $G$ and a vertex subset $X \subseteq V(G)$, the canonical bipartite skew
adjacency matrix `SimpleGraph.bipartiteSkewAdjMatrix G X` orients every edge crossing from $X$ to
$V(G) \setminus X$ with $+1$ and the opposite direction with $-1$. Whenever $X$ is one part of a
bipartition of $G$, this matrix is a skew adjacency matrix of $G$ whose real spectral radius
coincides with `SimpleGraph.adjSpectralRadius G` (without requiring connectivity), forcing
$\rho_s(G) = \rho(G)$ for every finite bipartite graph $G$.

On a connected finite bipartite graph $G$, equality between the real spectral radius of an
arbitrary skew adjacency matrix $S'$ of $G$ and the canonical bipartite skew adjacency matrix
`G.bipartiteSkewAdjMatrix X` holds if and only if $S' = D S D^{-1}$ for a $\{-1, 1\}$-diagonal
matrix $D$. Both the set-based formulation and the block-matrix formulation on $X \oplus Y$ are
established, together with cospectrality consequences and concrete `[Nontrivial]` positive,
negative, and disconnected sharpness witnesses.

## Main declarations

* **Canonical bipartite skew adjacency matrix (`SimpleGraph`)**:
  `SimpleGraph.bipartiteSkewAdjMatrix`, `SimpleGraph.bipartiteSkewAdjMatrix_def`,
  `SimpleGraph.bipartiteSkewAdjMatrix_of_not_adj`,
  `SimpleGraph.bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem`,
  `SimpleGraph.bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem`,
  `SimpleGraph.bipartiteSkewAdjMatrix_of_mem_of_mem`,
  `SimpleGraph.bipartiteSkewAdjMatrix_of_notMem_of_notMem`,
  `SimpleGraph.transpose_bipartiteSkewAdjMatrix`,
  `SimpleGraph.isSkewAdjMatrix_bipartiteSkewAdjMatrix`,
  `SimpleGraph.IsBipartiteWith.mem_left_iff_notMem_left_of_adj`,
  `SimpleGraph.IsBipartiteWith.isSkewAdjMatrix_bipartiteSkewAdjMatrix`.
* **Bipartite spectral-radius equality (`SimpleGraph`)**:
  `SimpleGraph.realSpectralRadius_bipartiteSkewAdjMatrix`,
  `SimpleGraph.IsBipartite.skewSpectralRadius_eq_adjSpectralRadius`,
  `SimpleGraph.bipartiteSkewAdjMatrix_range_inl_eq_fromBlocks`,
  `SimpleGraph.isSkewAdjMatrix_fromBlocks_of_adjMatrix_eq_fromBlocks`,
  `SimpleGraph.isSkewAdjMatrix_eq_fromBlocks_of_adjMatrix_eq_fromBlocks`,
  `SimpleGraph.realSpectralRadius_fromBlocks_eq_adjSpectralRadius`,
  `SimpleGraph.blockBipartite_skewSpectralRadius_eq_adjSpectralRadius`,
  `SimpleGraph.blockBipartite_skewSpectralRadius_eq_realSpectralRadius_fromBlocks`.
* **Connected bipartite sign-diagonal similarity rigidity (`SimpleGraph`)**:
  `SimpleGraph.Connected.bipartite_realSpectralRadius_eq_iff_exists_sign_diagonal`,
  `SimpleGraph.Connected.blockBipartite_realSpectralRadius_eq_iff_exists_sign_diagonal`,
  `SimpleGraph.Connected.blockBipartite_fromBlocks_eq_iff_exists_sign_diagonal`,
  `SimpleGraph.Connected.charpoly_eq_bipartiteSkewAdjMatrix`,
  `SimpleGraph.Connected.charpoly_eq_of_isBipartite_of_forall_realSpectralRadius_eq`.
* **Concrete `[Nontrivial]` witnesses and sharpness counterexample (`SimpleGraph`)**:
  `SimpleGraph.skewSpectralRadius_completeBipartiteGraph_fin_two_two`,
  `SimpleGraph.realSpectralRadius_bipartiteSkewAdjMatrix_completeBipartite_fin_two_two`,
  `SimpleGraph.exists_isSkewAdjMatrix_completeBipartite_fin_two_two_sqrt_two`,
  `SimpleGraph.exists_not_connected_bipartite_eq_radius_not_sign_similar`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Canonical Bipartite Skew Adjacency Matrix -/

section BipartiteSkewAdjMatrix

variable {V : Type*}

/-- The canonical bipartite skew adjacency matrix of a simple graph `G` relative to a vertex subset
`X : Set V`: it assigns `+1` to edges `(i, j)` with `i ∈ X` and `j ∉ X`, `-1` to edges `(i, j)`
with `i ∉ X` and `j ∈ X`, and `0` otherwise. -/
noncomputable def bipartiteSkewAdjMatrix (G : SimpleGraph V) (X : Set V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if G.Adj i j then
      if i ∈ X ∧ j ∉ X then 1
      else if i ∉ X ∧ j ∈ X then -1
      else 0
    else 0

/-- Definitional unfolding of `SimpleGraph.bipartiteSkewAdjMatrix`. -/
theorem bipartiteSkewAdjMatrix_def (G : SimpleGraph V) (X : Set V) :
    G.bipartiteSkewAdjMatrix X =
      Matrix.of fun i j ↦
        @ite _ (G.Adj i j) (Classical.propDecidable _)
          (@ite _ (i ∈ X ∧ j ∉ X) (Classical.propDecidable _) 1
            (@ite _ (i ∉ X ∧ j ∈ X) (Classical.propDecidable _) (-1) 0))
          0 := by
  ext i j
  by_cases hij : G.Adj i j <;> by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
    simp [bipartiteSkewAdjMatrix, hij, hi, hj]

/-- Evaluation of `SimpleGraph.bipartiteSkewAdjMatrix` on a non-adjacent pair of vertices. -/
@[simp]
theorem bipartiteSkewAdjMatrix_of_not_adj (G : SimpleGraph V) (X : Set V) {i j : V}
    (hij : ¬ G.Adj i j) :
    G.bipartiteSkewAdjMatrix X i j = 0 := by
  classical
  simp [bipartiteSkewAdjMatrix, hij]

/-- Evaluation of `SimpleGraph.bipartiteSkewAdjMatrix` on an edge crossing from `X` to `Xᶜ`. -/
@[simp]
theorem bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem (G : SimpleGraph V) (X : Set V) {i j : V}
    (hij : G.Adj i j) (hi : i ∈ X) (hj : j ∉ X) :
    G.bipartiteSkewAdjMatrix X i j = 1 := by
  classical
  simp [bipartiteSkewAdjMatrix, hij, hi, hj]

/-- Evaluation of `SimpleGraph.bipartiteSkewAdjMatrix` on an edge crossing from `Xᶜ` to `X`. -/
@[simp]
theorem bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem (G : SimpleGraph V) (X : Set V) {i j : V}
    (hij : G.Adj i j) (hi : i ∉ X) (hj : j ∈ X) :
    G.bipartiteSkewAdjMatrix X i j = -1 := by
  classical
  simp [bipartiteSkewAdjMatrix, hij, hi, hj]

/-- Evaluation of `SimpleGraph.bipartiteSkewAdjMatrix` when both vertices belong to `X`. -/
@[simp]
theorem bipartiteSkewAdjMatrix_of_mem_of_mem (G : SimpleGraph V) (X : Set V) {i j : V}
    (hi : i ∈ X) (hj : j ∈ X) :
    G.bipartiteSkewAdjMatrix X i j = 0 := by
  classical
  by_cases hij : G.Adj i j <;> simp [bipartiteSkewAdjMatrix, hij, hi, hj]

/-- Evaluation of `SimpleGraph.bipartiteSkewAdjMatrix` when neither vertex belongs to `X`. -/
@[simp]
theorem bipartiteSkewAdjMatrix_of_notMem_of_notMem (G : SimpleGraph V) (X : Set V) {i j : V}
    (hi : i ∉ X) (hj : j ∉ X) :
    G.bipartiteSkewAdjMatrix X i j = 0 := by
  classical
  by_cases hij : G.Adj i j <;> simp [bipartiteSkewAdjMatrix, hij, hi, hj]

/-- For any simple graph `G` and vertex subset `X`, `G.bipartiteSkewAdjMatrix X` is
skew-symmetric. -/
theorem transpose_bipartiteSkewAdjMatrix (G : SimpleGraph V) (X : Set V) :
    (G.bipartiteSkewAdjMatrix X)ᵀ = -G.bipartiteSkewAdjMatrix X := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  by_cases hij : G.Adj i j
  · by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
    · rw [bipartiteSkewAdjMatrix_of_mem_of_mem G X hj hi,
        bipartiteSkewAdjMatrix_of_mem_of_mem G X hi hj, neg_zero]
    · rw [bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem G X hij.symm hj hi,
        bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G X hij hi hj]
    · rw [bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G X hij.symm hj hi,
        bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem G X hij hi hj, neg_neg]
    · rw [bipartiteSkewAdjMatrix_of_notMem_of_notMem G X hj hi,
        bipartiteSkewAdjMatrix_of_notMem_of_notMem G X hi hj, neg_zero]
  · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm
    rw [bipartiteSkewAdjMatrix_of_not_adj G X hji, bipartiteSkewAdjMatrix_of_not_adj G X hij,
      neg_zero]

/-- If every edge of `G` crosses between `X` and `Xᶜ`, then `G.bipartiteSkewAdjMatrix X` is a real
skew adjacency matrix of `G`. -/
theorem isSkewAdjMatrix_bipartiteSkewAdjMatrix {G : SimpleGraph V} {X : Set V}
    (hX : ∀ ⦃i j⦄, G.Adj i j → (i ∈ X ↔ j ∉ X)) :
    G.IsSkewAdjMatrix (G.bipartiteSkewAdjMatrix X) := by
  refine ⟨G.transpose_bipartiteSkewAdjMatrix X, fun i j hij ↦ ?_,
    fun i j hij ↦ bipartiteSkewAdjMatrix_of_not_adj G X hij⟩
  by_cases hi : i ∈ X
  · have hj : j ∉ X := (hX hij).mp hi
    exact Or.inl (bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G X hij hi hj)
  · have hj : j ∈ X := by_contra fun hnj ↦ hi ((hX hij).mpr hnj)
    exact Or.inr (bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem G X hij hi hj)

/-- Along any edge of a graph with displayed bipartition `(s, t)`, membership in `s` alternates
between the two endpoints. -/
theorem IsBipartiteWith.mem_left_iff_notMem_left_of_adj {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) {i j : V} (hij : G.Adj i j) :
    i ∈ s ↔ j ∉ s := by
  refine ⟨fun hi hj ↦ ?_, fun hj ↦ ?_⟩
  · exact Set.disjoint_left.mp h.disjoint hj (h.mem_of_mem_adj hi hij)
  · rcases h.mem_of_adj hij with ⟨hi, _⟩ | ⟨_, hjs⟩
    · exact hi
    · exact absurd hjs hj

/-- A displayed bipartition `(s, t)` of `G` yields a skew adjacency matrix
`G.bipartiteSkewAdjMatrix s` of `G`. -/
theorem IsBipartiteWith.isSkewAdjMatrix_bipartiteSkewAdjMatrix {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) :
    G.IsSkewAdjMatrix (G.bipartiteSkewAdjMatrix s) :=
  SimpleGraph.isSkewAdjMatrix_bipartiteSkewAdjMatrix fun _ _ hij ↦
    h.mem_left_iff_notMem_left_of_adj hij

end BipartiteSkewAdjMatrix

/-! ### 2. Bipartite Spectral-Radius Equality (General and Block Forms) -/

section BipartiteSpectralRadius

variable {V : Type*}

/-- For any finite simple graph `G` and vertex subset `X` separating every edge (`i ∈ X ↔ j ∉ X`),
the canonical bipartite skew adjacency matrix `G.bipartiteSkewAdjMatrix X` has real spectral radius
equal to `G.adjSpectralRadius` (no connectivity hypothesis is needed). -/
theorem realSpectralRadius_bipartiteSkewAdjMatrix [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Set V} (hX : ∀ ⦃i j⦄, G.Adj i j → (i ∈ X ↔ j ∉ X)) :
    (G.bipartiteSkewAdjMatrix X).realSpectralRadius = G.adjSpectralRadius := by
  classical
  have hS : G.IsSkewAdjMatrix (G.bipartiteSkewAdjMatrix X) :=
    isSkewAdjMatrix_bipartiteSkewAdjMatrix hX
  refine le_antisymm hS.realSpectralRadius_le_adjSpectralRadius ?_
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]
    exact (G.bipartiteSkewAdjMatrix X).realSpectralRadius_nonneg
  · obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    let x : V → ℝ := fun i ↦ if i ∈ X then v i else 0
    let y : V → ℝ := fun i ↦ if i ∈ X then 0 else v i
    have hxy : x ⬝ᵥ x + y ⬝ᵥ y = 1 := by
      have hsum : x ⬝ᵥ x + y ⬝ᵥ y = v ⬝ᵥ v := by
        simp only [dotProduct, x, y, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ X <;> simp [hi]
      rw [hsum, hv1]
    have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2, dotProduct_zero, add_zero] at hxy
      exact zero_ne_one hxy
    have hbil : 2 * (x ⬝ᵥ (G.bipartiteSkewAdjMatrix X *ᵥ y)) = v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
      rw [Matrix.two_mul_dotProduct_mulVec_eq_sum_sub hS.transpose_eq_neg x y]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : G.Adj i j
      · by_cases hi : i ∈ X
        · have hj : j ∉ X := (hX hij).mp hi
          rw [bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G X hij hi hj]
          simp [x, y, hi, hj, adjMatrix_apply, hij]
        · have hj : j ∈ X := by_contra fun hnj ↦ hi ((hX hij).mpr hnj)
          rw [bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem G X hij hi hj]
          simp [x, y, hi, hj, adjMatrix_apply, hij, mul_comm]
      · simp [adjMatrix_apply, hij]
    have hray : G.adjSpectralRadius * (x ⬝ᵥ x + y ⬝ᵥ y) ≤
        2 * (x ⬝ᵥ (G.bipartiteSkewAdjMatrix X *ᵥ y)) := by
      rw [hxy, mul_one, hbil, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    exact Matrix.le_realSpectralRadius_of_le_two_mul_dotProduct_mulVec hS.transpose_eq_neg hne hray

/-- Every finite bipartite simple graph `G` (connected or disconnected) satisfies
`G.skewSpectralRadius = G.adjSpectralRadius`. -/
theorem IsBipartite.skewSpectralRadius_eq_adjSpectralRadius [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    G.skewSpectralRadius = G.adjSpectralRadius := by
  obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
  have hX : ∀ ⦃i j⦄, G.Adj i j → (i ∈ s ↔ j ∉ s) :=
    fun _ _ hij ↦ hst.mem_left_iff_notMem_left_of_adj hij
  refine le_antisymm G.skewSpectralRadius_le_adjSpectralRadius ?_
  rw [← realSpectralRadius_bipartiteSkewAdjMatrix hX]
  exact (isSkewAdjMatrix_bipartiteSkewAdjMatrix hX).realSpectralRadius_le

section BlockBipartite

variable {X Y : Type*}

private lemma not_adj_inl_inl_of_adjMatrix_eq_fromBlocks {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] {B : Matrix X Y ℝ} (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0)
    (x₁ x₂ : X) : ¬ G.Adj (Sum.inl x₁) (Sum.inl x₂) := by
  intro hadj
  have h := congrFun (congrFun hA (Sum.inl x₁)) (Sum.inl x₂)
  simp [adjMatrix_apply, hadj] at h

private lemma not_adj_inr_inr_of_adjMatrix_eq_fromBlocks {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] {B : Matrix X Y ℝ} (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0)
    (y₁ y₂ : Y) : ¬ G.Adj (Sum.inr y₁) (Sum.inr y₂) := by
  intro hadj
  have h := congrFun (congrFun hA (Sum.inr y₁)) (Sum.inr y₂)
  simp [adjMatrix_apply, hadj] at h

private lemma mem_range_inl_iff_of_adjMatrix_eq_fromBlocks {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] {B : Matrix X Y ℝ} (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0)
    {i j : X ⊕ Y} (hij : G.Adj i j) :
    i ∈ Set.range Sum.inl ↔ j ∉ Set.range Sum.inl := by
  cases i with
  | inl x =>
    cases j with
    | inl x' => exact absurd hij (not_adj_inl_inl_of_adjMatrix_eq_fromBlocks hA x x')
    | inr y => simp
  | inr y =>
    cases j with
    | inl x => simp
    | inr y' => exact absurd hij (not_adj_inr_inr_of_adjMatrix_eq_fromBlocks hA y y')

/-- If the real adjacency matrix of `G : SimpleGraph (X ⊕ Y)` has block form
`fromBlocks 0 B Bᵀ 0`, then the canonical bipartite skew adjacency matrix with respect to the left
part `Set.range Sum.inl` equals `fromBlocks 0 B (-Bᵀ) 0`. -/
theorem bipartiteSkewAdjMatrix_range_inl_eq_fromBlocks {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] {B : Matrix X Y ℝ} (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0) :
    G.bipartiteSkewAdjMatrix (Set.range Sum.inl) = Matrix.fromBlocks 0 B (-Bᵀ) 0 := by
  ext i j
  cases i with
  | inl x =>
    cases j with
    | inl x' =>
      rw [bipartiteSkewAdjMatrix_of_mem_of_mem G _ (Set.mem_range_self x) (Set.mem_range_self x')]
      simp
    | inr y =>
      have hB : G.adjMatrix ℝ (Sum.inl x) (Sum.inr y) = B x y := by
        simpa using congrFun (congrFun hA (Sum.inl x)) (Sum.inr y)
      by_cases hadj : G.Adj (Sum.inl x) (Sum.inr y)
      · rw [bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G _ hadj (Set.mem_range_self x)
          (by simp)]
        simp [← hB, adjMatrix_apply, hadj]
      · rw [bipartiteSkewAdjMatrix_of_not_adj G _ hadj]
        simp [← hB, adjMatrix_apply, hadj]
  | inr y =>
    cases j with
    | inl x =>
      have hBt : G.adjMatrix ℝ (Sum.inr y) (Sum.inl x) = B x y := by
        simpa using congrFun (congrFun hA (Sum.inr y)) (Sum.inl x)
      by_cases hadj : G.Adj (Sum.inr y) (Sum.inl x)
      · rw [bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem G _ hadj (by simp)
          (Set.mem_range_self x)]
        simp [← hBt, adjMatrix_apply, hadj]
      · rw [bipartiteSkewAdjMatrix_of_not_adj G _ hadj]
        simp [← hBt, adjMatrix_apply, hadj]
    | inr y' =>
      rw [bipartiteSkewAdjMatrix_of_notMem_of_notMem G _ (by simp) (by simp)]
      simp

/-- If `G.adjMatrix ℝ = fromBlocks 0 B Bᵀ 0`, then `fromBlocks 0 B (-Bᵀ) 0` is a skew adjacency
matrix of `G`. -/
theorem isSkewAdjMatrix_fromBlocks_of_adjMatrix_eq_fromBlocks {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] {B : Matrix X Y ℝ} (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0) :
    G.IsSkewAdjMatrix (Matrix.fromBlocks 0 B (-Bᵀ) 0) := by
  rw [← bipartiteSkewAdjMatrix_range_inl_eq_fromBlocks hA]
  exact isSkewAdjMatrix_bipartiteSkewAdjMatrix (fun _ _ hij ↦
    mem_range_inl_iff_of_adjMatrix_eq_fromBlocks hA hij)

/-- Every skew adjacency matrix `S'` of a block-bipartite graph
`G.adjMatrix ℝ = fromBlocks 0 B Bᵀ 0` has block form
`fromBlocks 0 S'.toBlocks₁₂ (-S'.toBlocks₁₂ᵀ) 0`. -/
theorem isSkewAdjMatrix_eq_fromBlocks_of_adjMatrix_eq_fromBlocks {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] {B : Matrix X Y ℝ} (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0)
    {S' : Matrix (X ⊕ Y) (X ⊕ Y) ℝ} (hS' : G.IsSkewAdjMatrix S') :
    S' = Matrix.fromBlocks 0 S'.toBlocks₁₂ (-S'.toBlocks₁₂ᵀ) 0 := by
  ext i j
  cases i with
  | inl x =>
    cases j with
    | inl x' =>
      simp [hS'.eq_zero_of_not_adj (not_adj_inl_inl_of_adjMatrix_eq_fromBlocks hA x x')]
    | inr y => rfl
  | inr y =>
    cases j with
    | inl x =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply,
        Matrix.toBlocks₁₂]
      exact hS'.apply_symm (Sum.inl x) (Sum.inr y)
    | inr y' =>
      simp [hS'.eq_zero_of_not_adj (not_adj_inr_inr_of_adjMatrix_eq_fromBlocks hA y y')]

/-- Block-matrix form of bipartite spectral-radius equality: if `G : SimpleGraph (X ⊕ Y)` on finite
parts `X, Y` satisfies `G.adjMatrix ℝ = fromBlocks 0 B Bᵀ 0`, then
`(fromBlocks 0 B (-Bᵀ) 0).realSpectralRadius = G.adjSpectralRadius`. -/
theorem realSpectralRadius_fromBlocks_eq_adjSpectralRadius [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj] {B : Matrix X Y ℝ}
    (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0) :
    (Matrix.fromBlocks (0 : Matrix X X ℝ) B (-Bᵀ) 0).realSpectralRadius = G.adjSpectralRadius := by
  rw [← bipartiteSkewAdjMatrix_range_inl_eq_fromBlocks hA]
  exact realSpectralRadius_bipartiteSkewAdjMatrix (fun _ _ hij ↦
    mem_range_inl_iff_of_adjMatrix_eq_fromBlocks hA hij)

/-- If `G : SimpleGraph (X ⊕ Y)` on finite parts `X, Y` satisfies
`G.adjMatrix ℝ = fromBlocks 0 B Bᵀ 0`, then `G.skewSpectralRadius = G.adjSpectralRadius`. -/
theorem blockBipartite_skewSpectralRadius_eq_adjSpectralRadius [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj] {B : Matrix X Y ℝ}
    (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0) :
    G.skewSpectralRadius = G.adjSpectralRadius := by
  refine le_antisymm G.skewSpectralRadius_le_adjSpectralRadius ?_
  rw [← realSpectralRadius_fromBlocks_eq_adjSpectralRadius hA]
  exact (isSkewAdjMatrix_fromBlocks_of_adjMatrix_eq_fromBlocks hA).realSpectralRadius_le

/-- If `G : SimpleGraph (X ⊕ Y)` on finite parts `X, Y` satisfies
`G.adjMatrix ℝ = fromBlocks 0 B Bᵀ 0`, then
`G.skewSpectralRadius = (fromBlocks 0 B Bᵀ 0).realSpectralRadius`. -/
theorem blockBipartite_skewSpectralRadius_eq_realSpectralRadius_fromBlocks [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj] {B : Matrix X Y ℝ}
    (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0) :
    G.skewSpectralRadius = (Matrix.fromBlocks (0 : Matrix X X ℝ) B Bᵀ 0).realSpectralRadius := by
  rw [blockBipartite_skewSpectralRadius_eq_adjSpectralRadius hA, adjSpectralRadius_def, hA]

end BlockBipartite

end BipartiteSpectralRadius

/-! ### 3. Sign-Diagonal Similarity Rigidity on Connected Bipartite Graphs -/

section BipartiteRigidity

variable {V : Type*}

private lemma sign_diagonal_of_mul_eq_abs [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X : Set V} (hX : ∀ ⦃i j⦄, G.Adj i j → (i ∈ X ↔ j ∉ X))
    {S' : Matrix V V ℝ} (hS' : G.IsSkewAdjMatrix S')
    {c : V → ℝ} (hc : ∀ v, 0 < |c v|) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hterm : ∀ i j, G.Adj i j →
      (σ * (S' i j * G.bipartiteSkewAdjMatrix X i j)) * (c i * c j) = |c i| * |c j|) :
    ∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
      S' = Matrix.diagonal d * G.bipartiteSkewAdjMatrix X * (Matrix.diagonal d)⁻¹ := by
  classical
  have hS : G.IsSkewAdjMatrix (G.bipartiteSkewAdjMatrix X) :=
    isSkewAdjMatrix_bipartiteSkewAdjMatrix hX
  let s : V → ℝ := fun v ↦ if 0 < c v then 1 else -1
  have hs : ∀ v, s v = 1 ∨ s v = -1 := fun v ↦ by
    by_cases h : 0 < c v <;> simp [s, h]
  have hc_eq : ∀ v, c v = s v * |c v| := fun v ↦ by
    have hne : c v ≠ 0 := abs_pos.mp (hc v)
    by_cases hpos : 0 < c v
    · simp [s, hpos, abs_of_pos hpos]
    · have hneg : c v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      simp [s, hpos, abs_of_neg hneg]
  let d : V → ℝ := fun v ↦ if σ = 1 then s v else if v ∈ X then s v else -s v
  have hd : ∀ v, d v = 1 ∨ d v = -1 := fun v ↦ by
    rcases hs v with hv | hv <;> by_cases h1 : σ = 1 <;> by_cases hmem : v ∈ X <;>
      simp [d, h1, hmem, hv]
  refine ⟨d, hd, ?_⟩
  rw [Matrix.inv_diagonal_eq_self hd]
  ext i j
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : G.Adj i j
  · have hmul_d : d i * d j = σ * (s i * s j) := by
      rcases hσ with rfl | rfl
      · simp [d]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        by_cases hi : i ∈ X
        · have hj : j ∉ X := (hX hij).mp hi
          simp only [d, hne, ↓reduceIte, hi, hj]
          ring
        · have hj : j ∈ X := by_contra fun hnj ↦ hi ((hX hij).mpr hnj)
          simp only [d, hne, ↓reduceIte, hi, hj]
          ring
    have heq := hterm i j hij
    have hprod_c : c i * c j = (s i * s j) * (|c i| * |c j|) := by
      conv_lhs => rw [hc_eq i, hc_eq j]
      ring
    rw [hprod_c] at heq
    have hpos : 0 < |c i| * |c j| := mul_pos (hc i) (hc j)
    have hunit : (σ * (S' i j * G.bipartiteSkewAdjMatrix X i j)) * (s i * s j) = 1 := by
      have hre : ((σ * (S' i j * G.bipartiteSkewAdjMatrix X i j)) * (s i * s j)) *
          (|c i| * |c j|) = 1 * (|c i| * |c j|) := by
        linarith
      exact mul_right_cancel₀ hpos.ne' hre
    have hS_sq : G.bipartiteSkewAdjMatrix X i j * G.bipartiteSkewAdjMatrix X i j = 1 := by
      rcases hS.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h]
    have hsi_sq : s i * s i = 1 := by rcases hs i with h | h <;> simp [h]
    have hsj_sq : s j * s j = 1 := by rcases hs j with h | h <;> simp [h]
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hcalc : S' i j = (σ * (s i * s j)) * G.bipartiteSkewAdjMatrix X i j := by
      calc S' i j
          = S' i j * ((G.bipartiteSkewAdjMatrix X i j * G.bipartiteSkewAdjMatrix X i j) *
              ((s i * s i) * (s j * s j)) * (σ * σ)) := by rw [hS_sq, hsi_sq, hsj_sq, hσ_sq]; ring
        _ = ((σ * (S' i j * G.bipartiteSkewAdjMatrix X i j)) * (s i * s j)) *
              ((σ * (s i * s j)) * G.bipartiteSkewAdjMatrix X i j) := by ring
        _ = (σ * (s i * s j)) * G.bipartiteSkewAdjMatrix X i j := by rw [hunit, one_mul]
    calc S' i j
        = (σ * (s i * s j)) * G.bipartiteSkewAdjMatrix X i j := hcalc
      _ = (d i * d j) * G.bipartiteSkewAdjMatrix X i j := by rw [hmul_d]
      _ = d i * (G.bipartiteSkewAdjMatrix X i j * d j) := by ring
  · rw [hS'.eq_zero_of_not_adj hij, bipartiteSkewAdjMatrix_of_not_adj G X hij]
    ring

/-- **Bipartite skew spectral-radius rigidity** (Cavers et al.): on a connected finite simple graph
`G` with bipartition part `X` (`∀ i j, G.Adj i j → (i ∈ X ↔ j ∉ X)`), a skew adjacency matrix `S'`
of `G` has the same real spectral radius as `G.bipartiteSkewAdjMatrix X` if and only if `S'` is
similar to `G.bipartiteSkewAdjMatrix X` via a `{-1, 1}`-diagonal matrix. -/
theorem Connected.bipartite_realSpectralRadius_eq_iff_exists_sign_diagonal [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {X : Set V}
    (hX : ∀ ⦃i j⦄, G.Adj i j → (i ∈ X ↔ j ∉ X)) {S' : Matrix V V ℝ}
    (hS' : G.IsSkewAdjMatrix S') :
    (G.bipartiteSkewAdjMatrix X).realSpectralRadius = S'.realSpectralRadius ↔
      ∃ d : V → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
        S' = Matrix.diagonal d * G.bipartiteSkewAdjMatrix X * (Matrix.diagonal d)⁻¹ := by
  classical
  refine ⟨fun hrho ↦ ?_, ?_⟩
  · have : Nonempty V := hG.nonempty
    let S := G.bipartiteSkewAdjMatrix X
    have hS : G.IsSkewAdjMatrix S := isSkewAdjMatrix_bipartiteSkewAdjMatrix hX
    have hS_rad : S.realSpectralRadius = G.adjSpectralRadius :=
      realSpectralRadius_bipartiteSkewAdjMatrix hX
    have hS'_rad : S'.realSpectralRadius = G.adjSpectralRadius := hrho.symm.trans hS_rad
    obtain ⟨x, y, hxy, h2S', -, -⟩ :=
      Matrix.exists_unit_pair_realSpectralRadius hS'.transpose_eq_neg
    rw [hS'_rad] at h2S'
    let a : V → ℝ := fun v ↦ if v ∈ X then x v else y v
    let b : V → ℝ := fun v ↦ if v ∈ X then y v else x v
    let fa : V → ℝ := fun v ↦ |a v|
    let fb : V → ℝ := fun v ↦ |b v|
    have hfab : fa ⬝ᵥ fa + fb ⬝ᵥ fb = 1 := by
      have hsum : fa ⬝ᵥ fa + fb ⬝ᵥ fb = x ⬝ᵥ x + y ⬝ᵥ y := by
        simp only [dotProduct, fa, fb, a, b, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ X <;> simp [hv, ← sq, sq_abs]
        ring
      rw [hsum, hxy]
    let ε : V → V → ℝ := fun i j ↦ S' i j * S i j
    have hε_abs : ∀ i j, |ε i j| = G.adjMatrix ℝ i j := fun i j ↦ by
      simp only [ε, abs_mul, hS'.abs_apply, hS.abs_apply, adjMatrix_apply]
      split_ifs <;> norm_num
    have hterm_id : ∀ i j, S' i j * (x i * y j - x j * y i) =
        ε i j * (a i * a j) + (-ε i j) * (b i * b j) := fun i j ↦ by
      by_cases hij : G.Adj i j
      · by_cases hi : i ∈ X
        · have hj : j ∉ X := (hX hij).mp hi
          have hSij : S i j = 1 := bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G X hij hi hj
          simp only [ε, hSij, a, b, hi, hj, ↓reduceIte]
          ring
        · have hj : j ∈ X := by_contra fun hnj ↦ hi ((hX hij).mpr hnj)
          have hSij : S i j = -1 := bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem G X hij hi hj
          simp only [ε, hSij, a, b, hi, hj, ↓reduceIte]
          ring
      · simp [ε, hS'.eq_zero_of_not_adj hij]
    have hle_a : ∀ i j, ε i j * (a i * a j) ≤ fa i * (G.adjMatrix ℝ i j * fa j) := fun i j ↦ by
      calc ε i j * (a i * a j)
          ≤ |ε i j * (a i * a j)| := le_abs_self _
        _ = |ε i j| * (|a i| * |a j|) := by rw [abs_mul (ε i j), abs_mul (a i) (a j)]
        _ = fa i * (G.adjMatrix ℝ i j * fa j) := by rw [hε_abs i j]; dsimp [fa]; ring
    have hle_b : ∀ i j, (-ε i j) * (b i * b j) ≤ fb i * (G.adjMatrix ℝ i j * fb j) :=
      fun i j ↦ by
        calc (-ε i j) * (b i * b j)
            ≤ |(-ε i j) * (b i * b j)| := le_abs_self _
          _ = |ε i j| * (|b i| * |b j|) := by
              rw [abs_mul (-ε i j), abs_neg, abs_mul (b i) (b j)]
          _ = fb i * (G.adjMatrix ℝ i j * fb j) := by rw [hε_abs i j]; dsimp [fb]; ring
    have hsum_a_le : ∑ i : V, ∑ j : V, ε i j * (a i * a j) ≤ fa ⬝ᵥ (G.adjMatrix ℝ *ᵥ fa) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle_a i j
    have hsum_b_le : ∑ i : V, ∑ j : V, (-ε i j) * (b i * b j) ≤
        fb ⬝ᵥ (G.adjMatrix ℝ *ᵥ fb) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle_b i j
    have h2_split : 2 * (x ⬝ᵥ (S' *ᵥ y)) =
        (∑ i : V, ∑ j : V, ε i j * (a i * a j)) +
          (∑ i : V, ∑ j : V, (-ε i j) * (b i * b j)) := by
      rw [Matrix.two_mul_dotProduct_mulVec_eq_sum_sub hS'.transpose_eq_neg x y]
      simp_rw [hterm_id, Finset.sum_add_distrib]
    have hray_a := G.adjSpectralRadius_dotProduct_mulVec_le fa
    have hray_b := G.adjSpectralRadius_dotProduct_mulVec_le fb
    have hsum_ray : G.adjSpectralRadius * (fa ⬝ᵥ fa) + G.adjSpectralRadius * (fb ⬝ᵥ fb) =
        G.adjSpectralRadius := by
      rw [← mul_add, hfab, mul_one]
    have hsum_a_eq : ∑ i : V, ∑ j : V, ε i j * (a i * a j) = fa ⬝ᵥ (G.adjMatrix ℝ *ᵥ fa) := by
      linarith
    have hsum_b_eq : ∑ i : V, ∑ j : V, (-ε i j) * (b i * b j) =
        fb ⬝ᵥ (G.adjMatrix ℝ *ᵥ fb) := by
      linarith
    have hray_a_eq : fa ⬝ᵥ (G.adjMatrix ℝ *ᵥ fa) = G.adjSpectralRadius * (fa ⬝ᵥ fa) := by
      linarith
    have hray_b_eq : fb ⬝ᵥ (G.adjMatrix ℝ *ᵥ fb) = G.adjSpectralRadius * (fb ⬝ᵥ fb) := by
      linarith
    have heig_a : G.adjMatrix ℝ *ᵥ fa = G.adjSpectralRadius • fa := by
      rw [G.adjSpectralRadius_eq_maxEigenvalue] at hray_a_eq ⊢
      exact (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hray_a_eq
    have heig_b : G.adjMatrix ℝ *ᵥ fb = G.adjSpectralRadius • fb := by
      rw [G.adjSpectralRadius_eq_maxEigenvalue] at hray_b_eq ⊢
      exact (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hray_b_eq
    have hne : fa ≠ 0 ∨ fb ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2, dotProduct_zero, add_zero] at hfab
      exact zero_ne_one hfab
    rcases hne with hfa_ne | hfb_ne
    · have hfa_pos : ∀ v, 0 < |a v| :=
        hG.pos_of_adjMatrix_mulVec_eq_smul (fun v ↦ abs_nonneg (a v)) hfa_ne heig_a
      have hterm_a : ∀ i j, G.Adj i j → (1 * (S' i j * S i j)) * (a i * a j) = |a i| * |a j| := by
        have hzero : ∑ i : V, ∑ j : V,
            (fa i * (G.adjMatrix ℝ i j * fa j) - ε i j * (a i * a j)) = 0 := by
          simp_rw [Finset.sum_sub_distrib]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at hsum_a_eq
          linarith
        intro i j hij
        have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
          Finset.sum_nonneg fun q _ ↦ sub_nonneg.mpr (hle_a p q)).mp hzero i (Finset.mem_univ i)
        have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
          sub_nonneg.mpr (hle_a i q)).mp hrow j (Finset.mem_univ j)
        have heq : ε i j * (a i * a j) = fa i * (G.adjMatrix ℝ i j * fa j) :=
          (sub_eq_zero.mp hcol).symm
        simp only [ε, fa, adjMatrix_apply, hij, ↓reduceIte, one_mul] at heq ⊢
        exact heq
      exact sign_diagonal_of_mul_eq_abs hX hS' hfa_pos (Or.inl rfl) hterm_a
    · have hfb_pos : ∀ v, 0 < |b v| :=
        hG.pos_of_adjMatrix_mulVec_eq_smul (fun v ↦ abs_nonneg (b v)) hfb_ne heig_b
      have hterm_b : ∀ i j, G.Adj i j →
          ((-1) * (S' i j * S i j)) * (b i * b j) = |b i| * |b j| := by
        have hzero : ∑ i : V, ∑ j : V,
            (fb i * (G.adjMatrix ℝ i j * fb j) - (-ε i j) * (b i * b j)) = 0 := by
          simp_rw [Finset.sum_sub_distrib]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at hsum_b_eq
          linarith
        intro i j hij
        have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
          Finset.sum_nonneg fun q _ ↦ sub_nonneg.mpr (hle_b p q)).mp hzero i (Finset.mem_univ i)
        have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
          sub_nonneg.mpr (hle_b i q)).mp hrow j (Finset.mem_univ j)
        have heq : (-ε i j) * (b i * b j) = fb i * (G.adjMatrix ℝ i j * fb j) :=
          (sub_eq_zero.mp hcol).symm
        simp only [ε, fb, adjMatrix_apply, hij, ↓reduceIte, one_mul, neg_one_mul] at heq ⊢
        exact heq
      exact sign_diagonal_of_mul_eq_abs hX hS' hfb_pos (Or.inr rfl) hterm_b
  · rintro ⟨d, hd, rfl⟩
    exact (Matrix.realSpectralRadius_sign_diagonal_conj (G.bipartiteSkewAdjMatrix X) hd).symm

/-- Block-matrix form of bipartite skew spectral-radius rigidity on `X ⊕ Y`: for a connected finite
graph `G : SimpleGraph (X ⊕ Y)` with `G.adjMatrix ℝ = fromBlocks 0 B Bᵀ 0` and any skew adjacency
matrix `S'` of `G`, `(fromBlocks 0 B (-Bᵀ) 0).realSpectralRadius = S'.realSpectralRadius` holds if
and only if `S'` is similar to `fromBlocks 0 B (-Bᵀ) 0` via a `{-1, 1}`-diagonal matrix. -/
theorem Connected.blockBipartite_realSpectralRadius_eq_iff_exists_sign_diagonal {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] (hG : G.Connected) {B : Matrix X Y ℝ}
    (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0) {S' : Matrix (X ⊕ Y) (X ⊕ Y) ℝ}
    (hS' : G.IsSkewAdjMatrix S') :
    (Matrix.fromBlocks (0 : Matrix X X ℝ) B (-Bᵀ) 0).realSpectralRadius =
        S'.realSpectralRadius ↔
      ∃ d : X ⊕ Y → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
        S' = Matrix.diagonal d * Matrix.fromBlocks 0 B (-Bᵀ) 0 * (Matrix.diagonal d)⁻¹ := by
  rw [← bipartiteSkewAdjMatrix_range_inl_eq_fromBlocks hA]
  exact hG.bipartite_realSpectralRadius_eq_iff_exists_sign_diagonal
    (fun _ _ hij ↦ mem_range_inl_iff_of_adjMatrix_eq_fromBlocks hA hij) hS'

/-- Block-to-block specialization of bipartite skew spectral-radius rigidity on `X ⊕ Y`, matching
the block presentation `S = fromBlocks 0 B (-Bᵀ) 0` and `S' = fromBlocks 0 B' (-B'ᵀ) 0`. -/
theorem Connected.blockBipartite_fromBlocks_eq_iff_exists_sign_diagonal {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj] (hG : G.Connected) {B B' : Matrix X Y ℝ}
    (hA : G.adjMatrix ℝ = Matrix.fromBlocks 0 B Bᵀ 0)
    (hS' : G.IsSkewAdjMatrix (Matrix.fromBlocks (0 : Matrix X X ℝ) B' (-B'ᵀ) 0)) :
    (Matrix.fromBlocks (0 : Matrix X X ℝ) B (-Bᵀ) 0).realSpectralRadius =
        (Matrix.fromBlocks (0 : Matrix X X ℝ) B' (-B'ᵀ) 0).realSpectralRadius ↔
      ∃ d : X ⊕ Y → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
        Matrix.fromBlocks (0 : Matrix X X ℝ) B' (-B'ᵀ) 0 =
          Matrix.diagonal d * Matrix.fromBlocks 0 B (-Bᵀ) 0 * (Matrix.diagonal d)⁻¹ :=
  hG.blockBipartite_realSpectralRadius_eq_iff_exists_sign_diagonal hA hS'

/-- Cospectrality consequence of bipartite rigidity: on a connected finite simple graph `G` with
bipartition part `X`, any skew adjacency matrix `S'` attaining the same real spectral radius as
`G.bipartiteSkewAdjMatrix X` has the same characteristic polynomial. -/
theorem Connected.charpoly_eq_bipartiteSkewAdjMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {X : Set V}
    (hX : ∀ ⦃i j⦄, G.Adj i j → (i ∈ X ↔ j ∉ X)) {S' : Matrix V V ℝ}
    (hS' : G.IsSkewAdjMatrix S')
    (hrho : (G.bipartiteSkewAdjMatrix X).realSpectralRadius = S'.realSpectralRadius) :
    S'.charpoly = (G.bipartiteSkewAdjMatrix X).charpoly := by
  obtain ⟨d, hd, rfl⟩ :=
    (hG.bipartite_realSpectralRadius_eq_iff_exists_sign_diagonal hX hS').mp hrho
  rw [Matrix.inv_diagonal_eq_self hd, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal_eq_one hd, Matrix.one_mul]

/-- On a connected finite bipartite simple graph `G`, if all skew adjacency matrices of `G` have the
same real spectral radius, then all skew adjacency matrices of `G` are cospectral. -/
theorem Connected.charpoly_eq_of_isBipartite_of_forall_realSpectralRadius_eq [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) (hbip : G.IsBipartite)
    (hconst : ∀ S₁ S₂, G.IsSkewAdjMatrix S₁ → G.IsSkewAdjMatrix S₂ →
      S₁.realSpectralRadius = S₂.realSpectralRadius)
    {S₁ S₂ : Matrix V V ℝ} (hS₁ : G.IsSkewAdjMatrix S₁) (hS₂ : G.IsSkewAdjMatrix S₂) :
    S₁.charpoly = S₂.charpoly := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hX : ∀ ⦃i j⦄, G.Adj i j → (i ∈ s ↔ j ∉ s) :=
    fun _ _ hij ↦ hst.mem_left_iff_notMem_left_of_adj hij
  have hS0 : G.IsSkewAdjMatrix (G.bipartiteSkewAdjMatrix s) :=
    isSkewAdjMatrix_bipartiteSkewAdjMatrix hX
  rw [hG.charpoly_eq_bipartiteSkewAdjMatrix hX hS₁ (hconst _ _ hS0 hS₁),
    hG.charpoly_eq_bipartiteSkewAdjMatrix hX hS₂ (hconst _ _ hS0 hS₂)]

end BipartiteRigidity

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexample -/

section Witnesses

private lemma connected_completeBipartite_fin_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  cases u with
  | inl a =>
    cases v with
    | inl a' =>
      have h1 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl a) (.inr 0) := by simp
      have h2 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inr 0) (.inl a') := by simp
      exact h1.reachable.trans h2.reachable
    | inr b =>
      have h1 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl a) (.inr b) := by simp
      exact h1.reachable
  | inr b =>
    cases v with
    | inl a =>
      have h1 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inr b) (.inl a) := by simp
      exact h1.reachable
    | inr b' =>
      have h1 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inr b) (.inl 0) := by simp
      have h2 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 0) (.inr b') := by simp
      exact h1.reachable.trans h2.reachable

private lemma adjSpectralRadius_completeBipartite_fin_two_two_eq_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).adjSpectralRadius = 2 := by
  let v : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 1
  have hnn : ∀ i j, 0 ≤ (completeBipartiteGraph (Fin 2) (Fin 2)).adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  have heig : (completeBipartiteGraph (Fin 2) (Fin 2)).adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
    ext x
    cases x with
    | inl a =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        adjMatrix_apply, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
        Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self, ↓reduceIte,
        and_self, true_or, v, Pi.smul_apply, smul_eq_mul]
      norm_num
    | inr b =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        adjMatrix_apply, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr,
        Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self, ↓reduceIte,
        and_self, or_true, v, Pi.smul_apply, smul_eq_mul]
      norm_num
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) heig

/-- Positive `[Nontrivial]` witness on `C₄ ≃ K_{2,2}`: the maximum skew spectral radius of
`completeBipartiteGraph (Fin 2) (Fin 2)` equals `2`. -/
theorem skewSpectralRadius_completeBipartiteGraph_fin_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).skewSpectralRadius = 2 := by
  classical
  rw [(IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2)).skewSpectralRadius_eq_adjSpectralRadius,
    adjSpectralRadius_completeBipartite_fin_two_two_eq_two]

/-- Positive `[Nontrivial]` witness on `C₄ ≃ K_{2,2}`: the canonical bipartite skew adjacency
matrix of `completeBipartiteGraph (Fin 2) (Fin 2)` attains real spectral radius `2`. -/
theorem realSpectralRadius_bipartiteSkewAdjMatrix_completeBipartite_fin_two_two :
    ((completeBipartiteGraph (Fin 2) (Fin 2)).bipartiteSkewAdjMatrix
      (Set.range Sum.inl)).realSpectralRadius = 2 := by
  classical
  have hX : ∀ ⦃i j : Fin 2 ⊕ Fin 2⦄,
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj i j →
        (i ∈ Set.range Sum.inl ↔ j ∉ Set.range Sum.inl) :=
    fun _ _ hij ↦
      (IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 2)).mem_left_iff_notMem_left_of_adj hij
  rw [realSpectralRadius_bipartiteSkewAdjMatrix hX,
    adjSpectralRadius_completeBipartite_fin_two_two_eq_two]

/-- Negative `[Nontrivial]` witness on `C₄ ≃ K_{2,2}`: flipping a single edge of the canonical
bipartite orientation yields a skew adjacency matrix `S'` with real spectral radius `√2 < 2`, which
is therefore not `{-1, 1}`-diagonal similar to the canonical bipartite skew adjacency matrix. -/
theorem exists_isSkewAdjMatrix_completeBipartite_fin_two_two_sqrt_two :
    ∃ S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsSkewAdjMatrix S' ∧
      S'.realSpectralRadius = Real.sqrt 2 ∧
      S'.realSpectralRadius <
        ((completeBipartiteGraph (Fin 2) (Fin 2)).bipartiteSkewAdjMatrix
          (Set.range Sum.inl)).realSpectralRadius ∧
      ¬ ∃ d : Fin 2 ⊕ Fin 2 → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
        S' = Matrix.diagonal d *
          (completeBipartiteGraph (Fin 2) (Fin 2)).bipartiteSkewAdjMatrix (Set.range Sum.inl) *
          (Matrix.diagonal d)⁻¹ := by
  let B' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  let S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 0 B' (-B'ᵀ) 0
  have hS' : (completeBipartiteGraph (Fin 2) (Fin 2)).IsSkewAdjMatrix S' := by
    refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [S', Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg,
        Matrix.transpose_transpose, Matrix.fromBlocks_neg, neg_zero, neg_neg]
    · rcases i with a | b <;> rcases j with a' | b'
      · simp at hij
      · fin_cases a <;> fin_cases b' <;> simp [S', B']
      · fin_cases b <;> fin_cases a' <;> simp [S', B', Function.swap]
      · simp at hij
    · rcases i with a | b <;> rcases j with a' | b' <;> simp_all [S']
  have hSTS : S'ᵀ * S' = (2 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
    rw [hS'.transpose_eq_neg]
    ext i j
    rcases i with a | b <;> rcases j with a' | b'
    · fin_cases a <;> fin_cases a' <;>
        simp [S', B', Function.swap, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      norm_num
    · fin_cases a <;> fin_cases b' <;>
        simp [S', B', Matrix.mul_apply, Fintype.sum_sum_type]
    · fin_cases b <;> fin_cases a' <;>
        simp [S', B', Function.swap, Matrix.mul_apply, Fintype.sum_sum_type]
    · fin_cases b <;> fin_cases b' <;>
        simp [S', B', Function.swap, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      norm_num
  have hmax : (Matrix.isSymm_transpose_mul_self S').maxEigenvalue = 2 := by
    obtain ⟨v, hv1, heig⟩ :=
      (Matrix.isSymm_transpose_mul_self S').exists_unit_eigenvector_maxEigenvalue
    have h2v : (S'ᵀ * S') *ᵥ v = (2 : ℝ) • v := by
      rw [hSTS, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdot : (Matrix.isSymm_transpose_mul_self S').maxEigenvalue * (v ⬝ᵥ v) = 2 * (v ⬝ᵥ v) := by
      have h1 := congrArg (v ⬝ᵥ ·) (heig.symm.trans h2v)
      simpa only [dotProduct_smul, smul_eq_mul] using h1
    rwa [hv1, mul_one, mul_one] at hdot
  have hrad : S'.realSpectralRadius = Real.sqrt 2 := by
    rw [Matrix.realSpectralRadius_eq_sqrt_maxEigenvalue_transpose_mul_self hS'.transpose_eq_neg,
      hmax]
  have hlt : S'.realSpectralRadius <
      ((completeBipartiteGraph (Fin 2) (Fin 2)).bipartiteSkewAdjMatrix
        (Set.range Sum.inl)).realSpectralRadius := by
    rw [hrad, realSpectralRadius_bipartiteSkewAdjMatrix_completeBipartite_fin_two_two]
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hX : ∀ ⦃i j : Fin 2 ⊕ Fin 2⦄,
      (completeBipartiteGraph (Fin 2) (Fin 2)).Adj i j →
        (i ∈ Set.range Sum.inl ↔ j ∉ Set.range Sum.inl) :=
    fun _ _ hij ↦
      (IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 2)).mem_left_iff_notMem_left_of_adj hij
  have hnot_sim : ¬ ∃ d : Fin 2 ⊕ Fin 2 → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
      S' = Matrix.diagonal d *
        (completeBipartiteGraph (Fin 2) (Fin 2)).bipartiteSkewAdjMatrix (Set.range Sum.inl) *
        (Matrix.diagonal d)⁻¹ := by
    have hiff := Connected.bipartite_realSpectralRadius_eq_iff_exists_sign_diagonal
      connected_completeBipartite_fin_two_two hX hS'
    rw [← hiff]
    exact hlt.ne'
  exact ⟨S', hS', hrad, hlt, hnot_sim⟩

/-- Sharpness witness for connectedness in bipartite rigidity: on the disconnected bipartite graph
`C₄ ⊔ C₄` (`Bool × (Fin 2 ⊕ Fin 2)`), flipping one edge in the second component preserves the real
spectral radius `2` of the canonical bipartite skew adjacency matrix while destroying `{-1, 1}`-
diagonal similarity. -/
theorem exists_not_connected_bipartite_eq_radius_not_sign_similar :
    ∃ (G : SimpleGraph (Bool × (Fin 2 ⊕ Fin 2))) (X : Set (Bool × (Fin 2 ⊕ Fin 2)))
      (S' : Matrix (Bool × (Fin 2 ⊕ Fin 2)) (Bool × (Fin 2 ⊕ Fin 2)) ℝ),
      ¬ G.Connected ∧
      (∀ ⦃i j⦄, G.Adj i j → (i ∈ X ↔ j ∉ X)) ∧
      G.IsSkewAdjMatrix S' ∧
      (G.bipartiteSkewAdjMatrix X).realSpectralRadius = S'.realSpectralRadius ∧
      ¬ ∃ d : Bool × (Fin 2 ⊕ Fin 2) → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
        S' = Matrix.diagonal d * G.bipartiteSkewAdjMatrix X * (Matrix.diagonal d)⁻¹ := by
  classical
  let K := completeBipartiteGraph (Fin 2) (Fin 2)
  let G : SimpleGraph (Bool × (Fin 2 ⊕ Fin 2)) :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ K.Adj p.2 q.2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun p h ↦ K.loopless.irrefl p.2 h.2⟩ }
  let X : Set (Bool × (Fin 2 ⊕ Fin 2)) := {p | p.2 ∈ Set.range Sum.inl}
  have hX : ∀ ⦃i j⦄, G.Adj i j → (i ∈ X ↔ j ∉ X) := fun i j hij ↦
    (IsBipartiteWith.completeBipartiteGraph (Fin 2) (Fin 2)).mem_left_iff_notMem_left_of_adj hij.2
  have hnot_conn : ¬ G.Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn (false, Sum.inl 0) (true, Sum.inl 0)
    have hconst : ∀ {p q : Bool × (Fin 2 ⊕ Fin 2)}, G.Walk p q → p.1 = q.1 := by
      intro p q walk
      induction walk with
      | nil => rfl
      | cons hadj _ ih => exact hadj.1.trans ih
    exact Bool.false_ne_true (hconst w)
  have hG_rad : G.adjSpectralRadius = 2 := by
    let v : Bool × (Fin 2 ⊕ Fin 2) → ℝ := fun _ ↦ 1
    have hnn : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
      simp only [adjMatrix_apply]
      split_ifs <;> norm_num
    have heig : G.adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
      ext ⟨c, u⟩
      rcases c <;> rcases u with a | b <;>
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
          Fintype.sum_sum_type, Fin.sum_univ_two, adjMatrix_apply, G, K,
          completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
          Sum.isRight_inr, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
          or_self, true_and, and_self, true_or, or_true, ↓reduceIte, v, Pi.smul_apply,
          smul_eq_mul] <;>
        norm_num
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) heig
  let S₀ := G.bipartiteSkewAdjMatrix X
  have hS₀_rad : S₀.realSpectralRadius = 2 := by
    rw [realSpectralRadius_bipartiteSkewAdjMatrix hX, hG_rad]
  let e₁ : Bool × (Fin 2 ⊕ Fin 2) := (true, Sum.inl 1)
  let e₂ : Bool × (Fin 2 ⊕ Fin 2) := (true, Sum.inr 1)
  let S' : Matrix (Bool × (Fin 2 ⊕ Fin 2)) (Bool × (Fin 2 ⊕ Fin 2)) ℝ :=
    Matrix.of fun i j ↦
      if (i = e₁ ∧ j = e₂) ∨ (i = e₂ ∧ j = e₁) then -S₀ i j else S₀ i j
  have hS₀ : G.IsSkewAdjMatrix S₀ := isSkewAdjMatrix_bipartiteSkewAdjMatrix hX
  have hS' : G.IsSkewAdjMatrix S' := by
    refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, S', Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rw [hS₀.apply_symm]
      · exact absurd (h1.elim (fun ⟨h, h'⟩ ↦ Or.inr ⟨h', h⟩) (fun ⟨h, h'⟩ ↦ Or.inl ⟨h', h⟩)) h2
      · exact absurd (h2.elim (fun ⟨h, h'⟩ ↦ Or.inr ⟨h', h⟩) (fun ⟨h, h'⟩ ↦ Or.inl ⟨h', h⟩)) h1
      · exact hS₀.apply_symm i j
    · simp only [S', Matrix.of_apply]
      split_ifs
      · rcases hS₀.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h]
      · exact hS₀.eq_one_or_neg_one_of_adj hij
    · simp only [S', Matrix.of_apply]
      split_ifs <;> simp [hS₀.eq_zero_of_not_adj hij]
  have hS'_rad : S'.realSpectralRadius = 2 := by
    refine le_antisymm (hS'.realSpectralRadius_le_adjSpectralRadius.trans_eq hG_rad) ?_
    let x : Bool × (Fin 2 ⊕ Fin 2) → ℝ :=
      fun p ↦ if p.1 = false ∧ p.2 ∈ Set.range Sum.inl then 1 else 0
    let y : Bool × (Fin 2 ⊕ Fin 2) → ℝ :=
      fun p ↦ if p.1 = false ∧ p.2 ∉ Set.range Sum.inl then 1 else 0
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 (false, Sum.inl 0)
      simp [x] at h
    have hray : (2 : ℝ) * (x ⬝ᵥ x + y ⬝ᵥ y) ≤ 2 * (x ⬝ᵥ (S' *ᵥ y)) := by
      have hxx : x ⬝ᵥ x = 2 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type,
          Fin.sum_univ_two, x, Set.mem_range, Sum.inl.injEq, exists_eq, reduceCtorEq,
          exists_false, and_true, and_false, ↓reduceIte]
        norm_num
      have hyy : y ⬝ᵥ y = 2 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type,
          Fin.sum_univ_two, y, Set.mem_range, Sum.inl.injEq, exists_eq, reduceCtorEq,
          exists_false, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte]
        norm_num
      have hval : ∀ a b : Fin 2, S' (false, Sum.inl a) (false, Sum.inr b) = 1 := fun a b ↦ by
        have hadj : G.Adj (false, Sum.inl a) (false, Sum.inr b) := ⟨rfl, by simp [K]⟩
        simp only [S', Matrix.of_apply, e₁, e₂, Prod.mk.injEq, Bool.false_eq_true, false_and,
          or_self, ↓reduceIte, S₀]
        exact bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G X hadj (Set.mem_range_self a)
          (by simp [X])
      have hxy_val : x ⬝ᵥ (S' *ᵥ y) = 4 := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_bool,
          Fintype.sum_sum_type, Fin.sum_univ_two, x, y, Set.mem_range, Sum.inl.injEq, exists_eq,
          reduceCtorEq, exists_false, not_true_eq_false, not_false_eq_true, and_true, and_false,
          ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, hval]
        norm_num
      rw [hxx, hyy, hxy_val]
      norm_num
    exact Matrix.le_realSpectralRadius_of_le_two_mul_dotProduct_mulVec hS'.transpose_eq_neg
      (Or.inl hx_ne) hray
  have hnot_sim : ¬ ∃ d : Bool × (Fin 2 ⊕ Fin 2) → ℝ, (∀ v, d v = 1 ∨ d v = -1) ∧
      S' = Matrix.diagonal d * S₀ * (Matrix.diagonal d)⁻¹ := by
    rintro ⟨d, hd, hEq⟩
    rw [Matrix.inv_diagonal_eq_self hd] at hEq
    let v₀ : Bool × (Fin 2 ⊕ Fin 2) := (true, Sum.inl 0)
    let v₁ : Bool × (Fin 2 ⊕ Fin 2) := (true, Sum.inr 0)
    let v₂ : Bool × (Fin 2 ⊕ Fin 2) := (true, Sum.inl 1)
    let v₃ : Bool × (Fin 2 ⊕ Fin 2) := (true, Sum.inr 1)
    have h01_0 : S₀ v₀ v₁ = 1 :=
      bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G X ⟨rfl, by simp [K, v₀, v₁]⟩
        (Set.mem_range_self 0) (by simp [X, v₁])
    have h12_0 : S₀ v₁ v₂ = -1 :=
      bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem G X ⟨rfl, by simp [K, v₁, v₂]⟩
        (by simp [X, v₁]) (Set.mem_range_self 1)
    have h23_0 : S₀ v₂ v₃ = 1 :=
      bipartiteSkewAdjMatrix_of_adj_of_mem_of_notMem G X ⟨rfl, by simp [K, v₂, v₃]⟩
        (Set.mem_range_self 1) (by simp [X, v₃])
    have h30_0 : S₀ v₃ v₀ = -1 :=
      bipartiteSkewAdjMatrix_of_adj_of_notMem_of_mem G X ⟨rfl, by simp [K, v₃, v₀]⟩
        (by simp [X, v₃]) (Set.mem_range_self 0)
    have h01' : S' v₀ v₁ = 1 := by simp [S', v₀, v₁, e₁, e₂, h01_0]
    have h12' : S' v₁ v₂ = -1 := by simp [S', v₁, v₂, e₁, e₂, h12_0]
    have h23' : S' v₂ v₃ = -1 := by simp [S', v₂, v₃, e₁, e₂, h23_0]
    have h30' : S' v₃ v₀ = -1 := by simp [S', v₃, v₀, e₁, e₂, h30_0]
    have hentry : ∀ p q, S' p q = d p * S₀ p q * d q := fun p q ↦ by
      have h := congrFun (congrFun hEq p) q
      simpa only [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal] using h
    have hsq : ∀ p, d p * d p = 1 := fun p ↦ by rcases hd p with h | h <;> simp [h]
    have hprod : S' v₀ v₁ * S' v₁ v₂ * S' v₂ v₃ * S' v₃ v₀ =
        (d v₀ * d v₀) * (d v₁ * d v₁) * (d v₂ * d v₂) * (d v₃ * d v₃) *
          (S₀ v₀ v₁ * S₀ v₁ v₂ * S₀ v₂ v₃ * S₀ v₃ v₀) := by
      rw [hentry v₀ v₁, hentry v₁ v₂, hentry v₂ v₃, hentry v₃ v₀]
      ring
    rw [h01', h12', h23', h30', h01_0, h12_0, h23_0, h30_0,
      hsq v₀, hsq v₁, hsq v₂, hsq v₃] at hprod
    norm_num at hprod
  exact ⟨G, X, S', hnot_conn, hX, hS', hS₀_rad.trans hS'_rad.symm, hnot_sim⟩

end Witnesses

end SimpleGraph
