/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix-Weighted Graph Laplacian and Positive-Definite Connectivity

This module develops the foundational spectral graph theory of undirected matrix-weighted graphs
with real symmetric positive semidefinite matrix edge weights `W : V → V → Matrix ι ι ℝ`:

1. **Matrix-weighted adjacency, degree, and Laplacian matrices**: `Matrix.matrixWeightedAdj`,
   `Matrix.matrixWeightedDeg`, and `Matrix.matrixWeightedLaplacian` on `V × ι`, together with
   entrywise formulas, linearity in the weight family, invariance under diagonal self-weights, and
   the blockwise action identity
   `(matrixWeightedLaplacian W *ᵥ x) (i, a) = ∑ j, ∑ b, W i j a b * (x (i, b) - x (j, b))`.
2. **Symmetry, quadratic form, positive semidefiniteness, and kernel**:
   `Matrix.isSymm_matrixWeightedLaplacian`, `Matrix.isHermitian_matrixWeightedLaplacian`, the
   Dirichlet quadratic form identity `Matrix.dotProduct_matrixWeightedLaplacian_mulVec`,
   `Matrix.posSemidef_matrixWeightedLaplacian`, Loewner monotonicity
   `Matrix.posSemidef_sub_matrixWeightedLaplacian`, containment of block-constant consensus vectors
   `Matrix.matrixWeightedLaplacian_mulVec_constBlock`, and exact nullspace characterization
   `Matrix.matrixWeightedLaplacian_mulVec_eq_zero_iff`.
3. **Positive-definite and nonzero edge graphs**: `Matrix.posDefEdgeGraph` and
   `Matrix.nonzeroEdgeGraph`, the inclusion `Matrix.posDefEdgeGraph_le_nonzeroEdgeGraph`,
   propagation of consensus along positive-definite paths
   `Matrix.matrixWeightedLaplacian_mulVec_eq_of_posDefEdgeGraph_reachable`, and the consensus
   kernel theorem
   `Matrix.matrixWeightedLaplacian_mulVec_eq_zero_iff_const_of_posDefEdgeGraph_connected`.
4. **Concrete witnesses on `Fin 3 × Fin 2`**: `Matrix.path3IdentityWeight` (positive-definite
   connectivity implying trivial consensus kernel) and `Matrix.path3RankOneWeight` (connected
   nonzero-weight graph with rank-one weights admitting a non-consensus kernel vector, showing
   sharpness of positive-definite connectivity).

All results are proved under standard Lean axioms.

## Main declarations

- **Block matrices**: `Matrix.matrixWeightedAdj`, `Matrix.matrixWeightedDeg`,
  `Matrix.matrixWeightedLaplacian`, `Matrix.matrixWeightedLaplacian_mulVec_apply`,
  `Matrix.isSymm_matrixWeightedLaplacian`, `Matrix.isHermitian_matrixWeightedLaplacian`.
- **Quadratic form and kernel**: `Matrix.dotProduct_matrixWeightedLaplacian_mulVec`,
  `Matrix.posSemidef_matrixWeightedLaplacian`, `Matrix.posSemidef_sub_matrixWeightedLaplacian`,
  `Matrix.matrixWeightedLaplacian_mulVec_constBlock`,
  `Matrix.dotProduct_matrixWeightedLaplacian_mulVec_eq_zero_iff`,
  `Matrix.matrixWeightedLaplacian_mulVec_eq_zero_iff`.
- **Induced graphs and consensus**: `Matrix.posDefEdgeGraph`, `Matrix.nonzeroEdgeGraph`,
  `Matrix.posDefEdgeGraph_le_nonzeroEdgeGraph`,
  `Matrix.connected_nonzeroEdgeGraph_of_posDefEdgeGraph`,
  `Matrix.matrixWeightedLaplacian_mulVec_eq_of_posDefEdgeGraph_adj`,
  `Matrix.matrixWeightedLaplacian_mulVec_eq_of_posDefEdgeGraph_reachable`,
  `Matrix.matrixWeightedLaplacian_mulVec_eq_zero_iff_const_of_posDefEdgeGraph_connected`,
  `Matrix.dotProduct_matrixWeightedLaplacian_mulVec_eq_zero_iff_const_of_posDefEdgeGraph_connected`.
- **Concrete witnesses**: `Matrix.path3IdentityWeight`,
  `Matrix.connected_posDefEdgeGraph_path3IdentityWeight`,
  `Matrix.matrixWeightedLaplacian_path3IdentityWeight_mulVec_eq_zero_iff`,
  `Matrix.path3RankOneWeight`, `Matrix.connected_nonzeroEdgeGraph_path3RankOneWeight`,
  `Matrix.not_connected_posDefEdgeGraph_path3RankOneWeight`,
  `Matrix.exists_nonconst_ker_matrixWeightedLaplacian_path3RankOneWeight`.
-/

namespace Matrix

public section

variable {V ι : Type*}

/-! ### Matrix-Weighted Adjacency, Degree, and Laplacian Matrices -/

/-- The block adjacency matrix of a matrix-weighted graph with matrix edge weights
`W : V → V → Matrix ι ι ℝ`. Diagonal blocks are zero and off-diagonal block `(i, j)` is
`W i j`. -/
@[expose] def matrixWeightedAdj [DecidableEq V]
    (W : V → V → Matrix ι ι ℝ) : Matrix (V × ι) (V × ι) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then 0 else W p.1 q.1 p.2 q.2

/-- Definitional unfolding lemma for `Matrix.matrixWeightedAdj`. -/
theorem matrixWeightedAdj_def [DecidableEq V] (W : V → V → Matrix ι ι ℝ) :
    matrixWeightedAdj W =
      Matrix.of fun p q ↦ if p.1 = q.1 then 0 else W p.1 q.1 p.2 q.2 := rfl

/-- Entrywise evaluation of `Matrix.matrixWeightedAdj`. -/
@[simp] theorem matrixWeightedAdj_apply [DecidableEq V] (W : V → V → Matrix ι ι ℝ)
    (p q : V × ι) :
    matrixWeightedAdj W p q = if p.1 = q.1 then 0 else W p.1 q.1 p.2 q.2 := rfl

/-- If the edge weight family is undirected (`W i j = W j i`) and each weight matrix is symmetric,
then the matrix-weighted adjacency matrix is symmetric. -/
theorem isSymm_matrixWeightedAdj [DecidableEq V] {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_symm : ∀ i j, (W i j).IsSymm) :
    (matrixWeightedAdj W).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [transpose_apply, matrixWeightedAdj_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have hcomm := congr_fun (congr_fun (hW_comm j i) b) a
    have hsymm := congr_fun (congr_fun (hW_symm i j) a) b
    rw [transpose_apply] at hsymm
    exact hcomm.trans hsymm

/-- The block-diagonal degree matrix of a matrix-weighted graph with matrix edge weights
`W : V → V → Matrix ι ι ℝ`. Its `i`-th diagonal block is `∑ k ≠ i, W i k`. -/
@[expose] def matrixWeightedDeg [Fintype V] [DecidableEq V]
    (W : V → V → Matrix ι ι ℝ) : Matrix (V × ι) (V × ι) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then ∑ k : V, (if p.1 = k then 0 else W p.1 k p.2 q.2) else 0

/-- Definitional unfolding lemma for `Matrix.matrixWeightedDeg`. -/
theorem matrixWeightedDeg_def [Fintype V] [DecidableEq V] (W : V → V → Matrix ι ι ℝ) :
    matrixWeightedDeg W =
      Matrix.of fun p q ↦
        if p.1 = q.1 then ∑ k : V, (if p.1 = k then 0 else W p.1 k p.2 q.2) else 0 := rfl

/-- Entrywise evaluation of `Matrix.matrixWeightedDeg`. -/
@[simp] theorem matrixWeightedDeg_apply [Fintype V] [DecidableEq V] (W : V → V → Matrix ι ι ℝ)
    (p q : V × ι) :
    matrixWeightedDeg W p q =
      if p.1 = q.1 then ∑ k : V, (if p.1 = k then 0 else W p.1 k p.2 q.2) else 0 := rfl

/-- If each weight matrix `W i j` is symmetric, then the matrix-weighted degree matrix is
symmetric. -/
theorem isSymm_matrixWeightedDeg [Fintype V] [DecidableEq V] {W : V → V → Matrix ι ι ℝ}
    (hW_symm : ∀ i j, (W i j).IsSymm) :
    (matrixWeightedDeg W).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [transpose_apply, matrixWeightedDeg_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hik
    · rfl
    · have hsymm := congr_fun (congr_fun (hW_symm i k) a) b
      rw [transpose_apply] at hsymm
      exact hsymm
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- The matrix-weighted graph Laplacian `L = D - A` on `V × ι` associated to a family of matrix
edge weights `W : V → V → Matrix ι ι ℝ`. -/
@[expose] def matrixWeightedLaplacian [Fintype V] [DecidableEq V]
    (W : V → V → Matrix ι ι ℝ) : Matrix (V × ι) (V × ι) ℝ :=
  matrixWeightedDeg W - matrixWeightedAdj W

/-- Definitional unfolding lemma for `Matrix.matrixWeightedLaplacian`. -/
theorem matrixWeightedLaplacian_def [Fintype V] [DecidableEq V] (W : V → V → Matrix ι ι ℝ) :
    matrixWeightedLaplacian W = matrixWeightedDeg W - matrixWeightedAdj W := rfl

/-- Diagonal block entry of `Matrix.matrixWeightedLaplacian`. -/
@[simp] theorem matrixWeightedLaplacian_apply_diag [Fintype V] [DecidableEq V]
    (W : V → V → Matrix ι ι ℝ) (i : V) (a b : ι) :
    matrixWeightedLaplacian W (i, a) (i, b) = ∑ k : V, if i = k then 0 else W i k a b := by
  simp [matrixWeightedLaplacian_def]

/-- Off-diagonal block entry of `Matrix.matrixWeightedLaplacian`. -/
@[simp] theorem matrixWeightedLaplacian_apply_offDiag [Fintype V] [DecidableEq V]
    (W : V → V → Matrix ι ι ℝ) {i j : V} (hij : i ≠ j) (a b : ι) :
    matrixWeightedLaplacian W (i, a) (j, b) = -W i j a b := by
  simp [matrixWeightedLaplacian_def, hij]

/-- The matrix-weighted Laplacian of identically zero weights is zero. -/
@[simp] theorem matrixWeightedLaplacian_zero [Fintype V] [DecidableEq V] :
    matrixWeightedLaplacian (fun (_ _ : V) ↦ (0 : Matrix ι ι ℝ)) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- The matrix-weighted Laplacian depends only on off-diagonal edge weights `W i j` (`i ≠ j`). -/
theorem matrixWeightedLaplacian_eq_of_eq_offDiag [Fintype V] [DecidableEq V]
    {W₁ W₂ : V → V → Matrix ι ι ℝ} (h : ∀ i j, i ≠ j → W₁ i j = W₂ i j) :
    matrixWeightedLaplacian W₁ = matrixWeightedLaplacian W₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp only [matrixWeightedLaplacian_apply_diag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hik
    · rfl
    · rw [h i k hik]
  · simp [hij, h i j hij]

/-- Additivity of the matrix-weighted Laplacian in the matrix weight family. -/
theorem matrixWeightedLaplacian_add [Fintype V] [DecidableEq V]
    (W₁ W₂ : V → V → Matrix ι ι ℝ) :
    matrixWeightedLaplacian (fun i j ↦ W₁ i j + W₂ i j) =
      matrixWeightedLaplacian W₁ + matrixWeightedLaplacian W₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp only [matrixWeightedLaplacian_apply_diag, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  · simp [hij, add_comm]

/-- Subtractivity of the matrix-weighted Laplacian in the matrix weight family. -/
theorem matrixWeightedLaplacian_sub [Fintype V] [DecidableEq V]
    (W₁ W₂ : V → V → Matrix ι ι ℝ) :
    matrixWeightedLaplacian (fun i j ↦ W₁ i j - W₂ i j) =
      matrixWeightedLaplacian W₁ - matrixWeightedLaplacian W₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp only [matrixWeightedLaplacian_apply_diag, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  · simp [hij, sub_eq_add_neg, add_comm]

/-- Scalar homogeneity of the matrix-weighted Laplacian in the matrix weight family. -/
theorem matrixWeightedLaplacian_smul [Fintype V] [DecidableEq V]
    (c : ℝ) (W : V → V → Matrix ι ι ℝ) :
    matrixWeightedLaplacian (fun i j ↦ c • W i j) = c • matrixWeightedLaplacian W := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp only [matrixWeightedLaplacian_apply_diag, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  · simp [hij]

/-! ### Action, Symmetry, Quadratic Form, and Positive Semidefiniteness -/

/-- Blockwise action of `Matrix.matrixWeightedLaplacian` on a stacked state vector
`x : V × ι → ℝ`. Notice that no zero-diagonal assumption on `W` is required because the `j = i`
term vanishes identically. -/
theorem matrixWeightedLaplacian_mulVec_apply [Fintype V] [DecidableEq V] [Fintype ι]
    (W : V → V → Matrix ι ι ℝ) (x : V × ι → ℝ) (i : V) (a : ι) :
    (matrixWeightedLaplacian W *ᵥ x) (i, a) =
      ∑ j : V, ∑ b : ι, W i j a b * (x (i, b) - x (j, b)) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hdeg :
      ∑ j : V, ∑ b : ι, matrixWeightedDeg W (i, a) (j, b) * x (j, b) =
        ∑ j : V, ∑ b : ι, (if i = j then 0 else W i j a b) * x (i, b) := by
    calc
      ∑ j : V, ∑ b : ι, matrixWeightedDeg W (i, a) (j, b) * x (j, b)
          = ∑ j : V, if i = j then
              ∑ b : ι, (∑ k : V, if i = k then 0 else W i k a b) * x (j, b)
            else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hij : i = j
              · simp [hij]
              · simp [hij]
      _ = ∑ b : ι, (∑ k : V, if i = k then 0 else W i k a b) * x (i, b) := by
            simp
      _ = ∑ b : ι, ∑ j : V, (if i = j then 0 else W i j a b) * x (i, b) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]
      _ = ∑ j : V, ∑ b : ι, (if i = j then 0 else W i j a b) * x (i, b) :=
            Finset.sum_comm
  have hadj :
      ∑ j : V, ∑ b : ι, matrixWeightedAdj W (i, a) (j, b) * x (j, b) =
        ∑ j : V, ∑ b : ι, (if i = j then 0 else W i j a b) * x (j, b) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp
  calc
    ∑ j : V, ∑ b : ι, matrixWeightedLaplacian W (i, a) (j, b) * x (j, b)
        = (∑ j : V, ∑ b : ι, matrixWeightedDeg W (i, a) (j, b) * x (j, b)) -
            (∑ j : V, ∑ b : ι, matrixWeightedAdj W (i, a) (j, b) * x (j, b)) := by
              simp only [matrixWeightedLaplacian_def, Matrix.sub_apply, sub_mul,
                Finset.sum_sub_distrib]
    _ = (∑ j : V, ∑ b : ι, (if i = j then 0 else W i j a b) * x (i, b)) -
          (∑ j : V, ∑ b : ι, (if i = j then 0 else W i j a b) * x (j, b)) := by
            rw [hdeg, hadj]
    _ = ∑ j : V, ∑ b : ι, (if i = j then 0 else W i j a b) * (x (i, b) - x (j, b)) := by
          simp only [← Finset.sum_sub_distrib, ← mul_sub]
    _ = ∑ j : V, ∑ b : ι, W i j a b * (x (i, b) - x (j, b)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hij : i = j
          · subst hij
            simp
          · simp [hij]

/-- If the edge weight family is undirected (`W i j = W j i`) and each weight matrix is symmetric,
then the matrix-weighted Laplacian is symmetric. -/
theorem isSymm_matrixWeightedLaplacian [Fintype V] [DecidableEq V]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_symm : ∀ i j, (W i j).IsSymm) :
    (matrixWeightedLaplacian W).IsSymm := by
  rw [matrixWeightedLaplacian_def, IsSymm, transpose_sub,
    (isSymm_matrixWeightedDeg hW_symm).eq, (isSymm_matrixWeightedAdj hW_comm hW_symm).eq]

/-- Hermitian formulation of symmetry for the real matrix-weighted Laplacian. -/
theorem isHermitian_matrixWeightedLaplacian [Fintype V] [DecidableEq V]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_symm : ∀ i j, (W i j).IsSymm) :
    (matrixWeightedLaplacian W).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_matrixWeightedLaplacian hW_comm hW_symm)

/-- Dirichlet quadratic form identity for an undirected matrix-weighted Laplacian:
`x ⬝ᵥ (L *ᵥ x) = (1 / 2) * ∑ i, ∑ j, (x_i - x_j) ⬝ᵥ (W i j *ᵥ (x_i - x_j))`. -/
theorem dotProduct_matrixWeightedLaplacian_mulVec [Fintype V] [DecidableEq V] [Fintype ι]
    {W : V → V → Matrix ι ι ℝ} (hW_comm : ∀ i j, W i j = W j i) (x : V × ι → ℝ) :
    x ⬝ᵥ (matrixWeightedLaplacian W *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (fun a ↦ x (i, a) - x (j, a)) ⬝ᵥ (W i j *ᵥ (fun a ↦ x (i, a) - x (j, a))) := by
  have hS :
      x ⬝ᵥ (matrixWeightedLaplacian W *ᵥ x) =
        ∑ i : V, ∑ j : V, ∑ a : ι, ∑ b : ι,
          x (i, a) * (W i j a b * (x (i, b) - x (j, b))) := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ a : ι, x (i, a) * (matrixWeightedLaplacian W *ᵥ x) (i, a)
          = ∑ a : ι, ∑ j : V, ∑ b : ι, x (i, a) * (W i j a b * (x (i, b) - x (j, b))) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [matrixWeightedLaplacian_mulVec_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
      _ = ∑ j : V, ∑ a : ι, ∑ b : ι, x (i, a) * (W i j a b * (x (i, b) - x (j, b))) :=
            Finset.sum_comm
  have hS_swap :
      x ⬝ᵥ (matrixWeightedLaplacian W *ᵥ x) =
        ∑ i : V, ∑ j : V, ∑ a : ι, ∑ b : ι,
          -(x (j, a) * (W i j a b * (x (i, b) - x (j, b)))) := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hW_comm j i]
    ring
  have hdouble :
      x ⬝ᵥ (matrixWeightedLaplacian W *ᵥ x) + x ⬝ᵥ (matrixWeightedLaplacian W *ᵥ x) =
        ∑ i : V, ∑ j : V,
          (fun a ↦ x (i, a) - x (j, a)) ⬝ᵥ (W i j *ᵥ (fun a ↦ x (i, a) - x (j, a))) := by
    conv_lhs =>
      arg 1
      rw [hS]
    conv_lhs =>
      arg 2
      rw [hS_swap]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  linarith

/-- If an undirected matrix-weighted graph has positive semidefinite matrix edge weights `W i j`,
then its matrix-weighted Laplacian is positive semidefinite. -/
theorem posSemidef_matrixWeightedLaplacian [Fintype V] [DecidableEq V] [Finite ι]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_psd : ∀ i j, (W i j).PosSemidef) :
    (matrixWeightedLaplacian W).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_matrixWeightedLaplacian hW_comm fun i j ↦ (hW_psd i j).isHermitian) fun x ↦ ?_
  rw [star_trivial, dotProduct_matrixWeightedLaplacian_mulVec hW_comm x]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  simpa [star_trivial] using
    (hW_psd i j).dotProduct_mulVec_nonneg (fun a ↦ x (i, a) - x (j, a))

/-- Loewner monotonicity of the matrix-weighted Laplacian: if `W₂ i j - W₁ i j` is positive
semidefinite for every pair `(i, j)` of undirected matrix edge weights, then
`matrixWeightedLaplacian W₂ - matrixWeightedLaplacian W₁` is positive semidefinite. -/
theorem posSemidef_sub_matrixWeightedLaplacian [Fintype V] [DecidableEq V] [Finite ι]
    {W₁ W₂ : V → V → Matrix ι ι ℝ}
    (hW₁_comm : ∀ i j, W₁ i j = W₁ j i) (hW₂_comm : ∀ i j, W₂ i j = W₂ j i)
    (hdiff : ∀ i j, (W₂ i j - W₁ i j).PosSemidef) :
    (matrixWeightedLaplacian W₂ - matrixWeightedLaplacian W₁).PosSemidef := by
  rw [← matrixWeightedLaplacian_sub]
  refine posSemidef_matrixWeightedLaplacian (fun i j ↦ ?_) hdiff
  rw [hW₂_comm i j, hW₁_comm i j]

/-- Every block-constant vector `fun p ↦ c p.2` (corresponding to `1_V ⊗ c`) lies in the kernel of
`Matrix.matrixWeightedLaplacian W`. -/
theorem matrixWeightedLaplacian_mulVec_constBlock [Fintype V] [DecidableEq V] [Fintype ι]
    (W : V → V → Matrix ι ι ℝ) (c : ι → ℝ) :
    matrixWeightedLaplacian W *ᵥ (fun p : V × ι ↦ c p.2) = 0 := by
  funext ⟨i, a⟩
  rw [matrixWeightedLaplacian_mulVec_apply]
  simp

/-- The quadratic form `x ⬝ᵥ (L *ᵥ x)` of an undirected positive semidefinite matrix-weighted
Laplacian vanishes if and only if `W i j` annihilates the block difference `x_i - x_j` for every
pair `(i, j)`. -/
theorem dotProduct_matrixWeightedLaplacian_mulVec_eq_zero_iff
    [Fintype V] [DecidableEq V] [Fintype ι]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_psd : ∀ i j, (W i j).PosSemidef)
    (x : V × ι → ℝ) :
    x ⬝ᵥ (matrixWeightedLaplacian W *ᵥ x) = 0 ↔
      ∀ i j : V, W i j *ᵥ (fun a ↦ x (i, a) - x (j, a)) = 0 := by
  rw [dotProduct_matrixWeightedLaplacian_mulVec hW_comm x]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right hhalf]
  have hnonneg :
      ∀ i : V, ∀ j : V,
        0 ≤ (fun a ↦ x (i, a) - x (j, a)) ⬝ᵥ (W i j *ᵥ (fun a ↦ x (i, a) - x (j, a))) :=
    fun i j ↦ by
      simpa [star_trivial] using
        (hW_psd i j).dotProduct_mulVec_nonneg (fun a ↦ x (i, a) - x (j, a))
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j]
  constructor
  · intro h i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg i k] at hi
    have hij := hi j (Finset.mem_univ j)
    exact ((hW_psd i j).dotProduct_mulVec_zero_iff (x := fun a ↦ x (i, a) - x (j, a))).mp
      (by simpa [star_trivial] using hij)
  · intro h i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [h i j, dotProduct_zero]

/-- Nullspace characterization of an undirected positive semidefinite matrix-weighted Laplacian:
`L *ᵥ x = 0` if and only if `W i j *ᵥ (x_i - x_j) = 0` for all vertices `i, j`. -/
theorem matrixWeightedLaplacian_mulVec_eq_zero_iff
    [Fintype V] [DecidableEq V] [Fintype ι]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_psd : ∀ i j, (W i j).PosSemidef)
    (x : V × ι → ℝ) :
    matrixWeightedLaplacian W *ᵥ x = 0 ↔
      ∀ i j : V, W i j *ᵥ (fun a ↦ x (i, a) - x (j, a)) = 0 := by
  have hpsd := posSemidef_matrixWeightedLaplacian hW_comm hW_psd
  rw [← (hpsd.dotProduct_mulVec_zero_iff (x := x)), star_trivial]
  exact dotProduct_matrixWeightedLaplacian_mulVec_eq_zero_iff hW_comm hW_psd x

/-! ### Positive-Definite and Nonzero Edge Graphs -/

/-- The simple graph on `V` whose edges are distinct vertex pairs `(i, j)` carrying positive
definite matrix weights in both directions (`(W i j).PosDef ∧ (W j i).PosDef`). -/
@[expose] def posDefEdgeGraph (W : V → V → Matrix ι ι ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (W i j).PosDef ∧ (W j i).PosDef
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding lemma for `Matrix.posDefEdgeGraph`. -/
theorem posDefEdgeGraph_def (W : V → V → Matrix ι ι ℝ) :
    posDefEdgeGraph W =
      { Adj := fun i j ↦ i ≠ j ∧ (W i j).PosDef ∧ (W j i).PosDef
        symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization for `Matrix.posDefEdgeGraph`. -/
@[simp] theorem posDefEdgeGraph_adj (W : V → V → Matrix ι ι ℝ) (i j : V) :
    (posDefEdgeGraph W).Adj i j ↔ i ≠ j ∧ (W i j).PosDef ∧ (W j i).PosDef := Iff.rfl

/-- If `x` lies in the kernel of an undirected positive semidefinite matrix-weighted Laplacian and
`i` is adjacent to `j` in `posDefEdgeGraph W`, then the blocks `x_i` and `x_j` agree. -/
theorem matrixWeightedLaplacian_mulVec_eq_of_posDefEdgeGraph_adj
    [Fintype V] [DecidableEq V] [Fintype ι]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_psd : ∀ i j, (W i j).PosSemidef)
    {x : V × ι → ℝ} (hx : matrixWeightedLaplacian W *ᵥ x = 0)
    {i j : V} (hadj : (posDefEdgeGraph W).Adj i j) (a : ι) :
    x (i, a) = x (j, a) := by
  have hzero : W i j *ᵥ (fun b ↦ x (i, b) - x (j, b)) = 0 :=
    (matrixWeightedLaplacian_mulVec_eq_zero_iff hW_comm hW_psd x).mp hx i j
  have hpd : (W i j).PosDef := hadj.2.1
  have hdiff : (fun b ↦ x (i, b) - x (j, b)) = 0 :=
    hpd.mulVec_injective (by simpa [mulVec_zero] using hzero)
  exact sub_eq_zero.mp (congr_fun hdiff a)

/-- If `x` lies in the kernel of an undirected positive semidefinite matrix-weighted Laplacian and
`j` is reachable from `i` in `posDefEdgeGraph W`, then the blocks `x_i` and `x_j` agree. -/
theorem matrixWeightedLaplacian_mulVec_eq_of_posDefEdgeGraph_reachable
    [Fintype V] [DecidableEq V] [Fintype ι]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_psd : ∀ i j, (W i j).PosSemidef)
    {x : V × ι → ℝ} (hx : matrixWeightedLaplacian W *ᵥ x = 0)
    {i j : V} (hreach : (posDefEdgeGraph W).Reachable i j) (a : ι) :
    x (i, a) = x (j, a) := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    exact (matrixWeightedLaplacian_mulVec_eq_of_posDefEdgeGraph_adj
      hW_comm hW_psd hx hadj a).trans ih

/-- Consensus kernel theorem: if the positive-definite edge graph `posDefEdgeGraph W` is
connected, then the kernel of the undirected positive semidefinite matrix-weighted Laplacian
consists precisely of the block-constant consensus vectors `fun (i, a) ↦ c a`. -/
theorem matrixWeightedLaplacian_mulVec_eq_zero_iff_const_of_posDefEdgeGraph_connected
    [Fintype V] [DecidableEq V] [Fintype ι]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_psd : ∀ i j, (W i j).PosSemidef)
    (hconn : (posDefEdgeGraph W).Connected) (x : V × ι → ℝ) :
    matrixWeightedLaplacian W *ᵥ x = 0 ↔ ∃ c : ι → ℝ, ∀ i a, x (i, a) = c a := by
  constructor
  · intro hx
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨fun a ↦ x (v₀, a), fun i a ↦ ?_⟩
    exact matrixWeightedLaplacian_mulVec_eq_of_posDefEdgeGraph_reachable
      hW_comm hW_psd hx (hconn i v₀) a
  · rintro ⟨c, hc⟩
    have hx_eq : x = fun p : V × ι ↦ c p.2 := by
      funext ⟨i, a⟩
      exact hc i a
    rw [hx_eq]
    exact matrixWeightedLaplacian_mulVec_constBlock W c

/-- Quadratic form version of the consensus kernel theorem under positive-definite connectivity. -/
theorem dotProduct_matrixWeightedLaplacian_mulVec_eq_zero_iff_const_of_posDefEdgeGraph_connected
    [Fintype V] [DecidableEq V] [Fintype ι]
    {W : V → V → Matrix ι ι ℝ}
    (hW_comm : ∀ i j, W i j = W j i) (hW_psd : ∀ i j, (W i j).PosSemidef)
    (hconn : (posDefEdgeGraph W).Connected) (x : V × ι → ℝ) :
    x ⬝ᵥ (matrixWeightedLaplacian W *ᵥ x) = 0 ↔ ∃ c : ι → ℝ, ∀ i a, x (i, a) = c a := by
  have hpsd := posSemidef_matrixWeightedLaplacian hW_comm hW_psd
  have hzero :
      x ⬝ᵥ (matrixWeightedLaplacian W *ᵥ x) = 0 ↔ matrixWeightedLaplacian W *ᵥ x = 0 := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_zero_iff (x := x)
  rw [hzero]
  exact matrixWeightedLaplacian_mulVec_eq_zero_iff_const_of_posDefEdgeGraph_connected
    hW_comm hW_psd hconn x

/-- The simple graph on `V` whose edges are distinct vertex pairs `(i, j)` with at least one
nonzero matrix weight (`W i j ≠ 0 ∨ W j i ≠ 0`). -/
@[expose] def nonzeroEdgeGraph (W : V → V → Matrix ι ι ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (W i j ≠ 0 ∨ W j i ≠ 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding lemma for `Matrix.nonzeroEdgeGraph`. -/
theorem nonzeroEdgeGraph_def (W : V → V → Matrix ι ι ℝ) :
    nonzeroEdgeGraph W =
      { Adj := fun i j ↦ i ≠ j ∧ (W i j ≠ 0 ∨ W j i ≠ 0)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization for `Matrix.nonzeroEdgeGraph`. -/
@[simp] theorem nonzeroEdgeGraph_adj (W : V → V → Matrix ι ι ℝ) (i j : V) :
    (nonzeroEdgeGraph W).Adj i j ↔ i ≠ j ∧ (W i j ≠ 0 ∨ W j i ≠ 0) := Iff.rfl

/-- Over a nonempty coordinate index type `ι`, every positive-definite edge is a nonzero edge, so
`posDefEdgeGraph W ≤ nonzeroEdgeGraph W`. -/
theorem posDefEdgeGraph_le_nonzeroEdgeGraph [Nonempty ι]
    (W : V → V → Matrix ι ι ℝ) :
    posDefEdgeGraph W ≤ nonzeroEdgeGraph W := by
  intro i j ⟨hne, hpd, _⟩
  refine ⟨hne, Or.inl ?_⟩
  intro hzero
  obtain ⟨a⟩ := ‹Nonempty ι›
  have hpos : 0 < W i j a a := hpd.diag_pos
  simp [hzero] at hpos

/-- Connectivity of `posDefEdgeGraph W` implies connectivity of `nonzeroEdgeGraph W` whenever the
coordinate index type `ι` is nonempty. -/
theorem connected_nonzeroEdgeGraph_of_posDefEdgeGraph [Nonempty ι]
    {W : V → V → Matrix ι ι ℝ} (hconn : (posDefEdgeGraph W).Connected) :
    (nonzeroEdgeGraph W).Connected :=
  hconn.mono (posDefEdgeGraph_le_nonzeroEdgeGraph W)

/-! ### Concrete Witnesses on `Fin 3 × Fin 2` -/

private theorem connected_of_path3 {G : SimpleGraph (Fin 3)}
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) : G.Connected where
  preconnected := by
    intro i j
    have h01r : G.Reachable 0 1 := h01.reachable
    have h12r : G.Reachable 1 2 := h12.reachable
    have h02r : G.Reachable 0 2 := h01r.trans h12r
    fin_cases i <;> fin_cases j
    · exact .rfl
    · exact h01r
    · exact h02r
    · exact h01r.symm
    · exact .rfl
    · exact h12r
    · exact h02r.symm
    · exact h12r.symm
    · exact .rfl
  nonempty := ⟨0⟩

/-- A `3`-vertex path graph on `Fin 3` with `2 × 2` identity matrix weights on the edges
`{0, 1}` and `{1, 2}`. -/
@[expose] def path3IdentityWeight : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- Definitional unfolding lemma for `Matrix.path3IdentityWeight`. -/
theorem path3IdentityWeight_def :
    path3IdentityWeight =
      fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
          (1 : Matrix (Fin 2) (Fin 2) ℝ)
        else 0 := rfl

/-- The weight family `Matrix.path3IdentityWeight` is undirected (`W i j = W j i`). -/
theorem path3IdentityWeight_comm (i j : Fin 3) :
    path3IdentityWeight i j = path3IdentityWeight j i := by
  fin_cases i <;> fin_cases j <;> simp [path3IdentityWeight]

/-- Every edge weight of `Matrix.path3IdentityWeight` is positive semidefinite. -/
theorem path3IdentityWeight_posSemidef (i j : Fin 3) :
    (path3IdentityWeight i j).PosSemidef := by
  simp only [path3IdentityWeight]
  split_ifs
  · exact PosSemidef.one
  · exact PosSemidef.zero

/-- The positive-definite edge graph of `Matrix.path3IdentityWeight` is connected. -/
theorem connected_posDefEdgeGraph_path3IdentityWeight :
    (posDefEdgeGraph path3IdentityWeight).Connected := by
  refine connected_of_path3 ?_ ?_
  · refine ⟨by decide, ?_, ?_⟩ <;>
      simpa [path3IdentityWeight] using
        (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  · refine ⟨by decide, ?_, ?_⟩ <;>
      simpa [path3IdentityWeight] using
        (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)

/-- The matrix-weighted Laplacian of `Matrix.path3IdentityWeight` has exactly the block-constant
consensus kernel on `Fin 3 × Fin 2`. -/
theorem matrixWeightedLaplacian_path3IdentityWeight_mulVec_eq_zero_iff
    (x : Fin 3 × Fin 2 → ℝ) :
    matrixWeightedLaplacian path3IdentityWeight *ᵥ x = 0 ↔
      ∃ c : Fin 2 → ℝ, ∀ i a, x (i, a) = c a :=
  matrixWeightedLaplacian_mulVec_eq_zero_iff_const_of_posDefEdgeGraph_connected
    path3IdentityWeight_comm path3IdentityWeight_posSemidef
    connected_posDefEdgeGraph_path3IdentityWeight x

/-- A `3`-vertex path graph on `Fin 3` with rank-one positive semidefinite `2 × 2` edge weights
`diag(1, 0)` on the edges `{0, 1}` and `{1, 2}`. -/
@[expose] def path3RankOneWeight : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
      Matrix.diagonal ![(1 : ℝ), 0]
    else 0

/-- Definitional unfolding lemma for `Matrix.path3RankOneWeight`. -/
theorem path3RankOneWeight_def :
    path3RankOneWeight =
      fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
          Matrix.diagonal ![(1 : ℝ), 0]
        else 0 := rfl

/-- The weight family `Matrix.path3RankOneWeight` is undirected (`W i j = W j i`). -/
theorem path3RankOneWeight_comm (i j : Fin 3) :
    path3RankOneWeight i j = path3RankOneWeight j i := by
  fin_cases i <;> fin_cases j <;> simp [path3RankOneWeight]

/-- Every edge weight of `Matrix.path3RankOneWeight` is positive semidefinite. -/
theorem path3RankOneWeight_posSemidef (i j : Fin 3) :
    (path3RankOneWeight i j).PosSemidef := by
  simp only [path3RankOneWeight]
  split_ifs
  · refine PosSemidef.diagonal fun a ↦ ?_
    fin_cases a <;> norm_num
  · exact PosSemidef.zero

/-- The nonzero edge graph of `Matrix.path3RankOneWeight` is connected. -/
theorem connected_nonzeroEdgeGraph_path3RankOneWeight :
    (nonzeroEdgeGraph path3RankOneWeight).Connected := by
  refine connected_of_path3 ?_ ?_
  · refine ⟨by decide, Or.inl ?_⟩
    simp [path3RankOneWeight]
  · refine ⟨by decide, Or.inl ?_⟩
    simp [path3RankOneWeight]

/-- The positive-definite edge graph of `Matrix.path3RankOneWeight` is not connected (in fact it
has no edges at all because every weight matrix has a zero diagonal entry). -/
theorem not_connected_posDefEdgeGraph_path3RankOneWeight :
    ¬(posDefEdgeGraph path3RankOneWeight).Connected := by
  intro hconn
  have hreach : (posDefEdgeGraph path3RankOneWeight).Reachable 0 1 := hconn 0 1
  rcases hreach with ⟨p⟩
  cases p with
  | cons hadj _ =>
    have hpd := hadj.2.1
    have hpos : 0 < path3RankOneWeight 0 _ 1 1 := hpd.diag_pos
    simp only [path3RankOneWeight] at hpos
    split_ifs at hpos <;> norm_num at hpos

/-- Sharpness witness: `Matrix.path3RankOneWeight` has a connected nonzero edge graph, yet its
matrix-weighted Laplacian admits a non-consensus kernel vector on `Fin 3 × Fin 2`. This shows that
connectivity of `nonzeroEdgeGraph W` does not suffice for the consensus kernel characterization;
positive-definite connectivity is essential. -/
theorem exists_nonconst_ker_matrixWeightedLaplacian_path3RankOneWeight :
    ∃ x : Fin 3 × Fin 2 → ℝ,
      matrixWeightedLaplacian path3RankOneWeight *ᵥ x = 0 ∧
        ¬∃ c : Fin 2 → ℝ, ∀ i a, x (i, a) = c a := by
  let x : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 ∧ p.2 = 1 then 1 else 0
  refine ⟨x, ?_, ?_⟩
  · rw [matrixWeightedLaplacian_mulVec_eq_zero_iff
      path3RankOneWeight_comm path3RankOneWeight_posSemidef]
    intro i j
    funext a
    simp only [path3RankOneWeight, Pi.zero_apply]
    split_ifs
    · fin_cases a
      · simp [mulVec, dotProduct, x]
      · simp [mulVec, dotProduct]
    · simp
  · rintro ⟨c, hc⟩
    have h0 : x (0, 1) = c 1 := hc 0 1
    have h1 : x (1, 1) = c 1 := hc 1 1
    have hneq : x (0, 1) ≠ x (1, 1) := by
      simp [x]
    exact hneq (h0.trans h1.symm)

end

end Matrix
