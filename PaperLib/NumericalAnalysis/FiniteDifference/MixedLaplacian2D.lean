/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSplitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
import Mathlib.Algebra.Order.Star.Real

/-!
# Mixed Dirichlet–Neumann Finite-Difference Laplacians in 1D and 2D

This module develops one- and two-dimensional finite-difference Laplacian operators with mixed
Dirichlet and homogeneous Neumann boundary conditions over `ℝ`, proved under standard Lean axioms:

1. **1D mixed Dirichlet–Neumann Laplacian (`Fin N`)**:
   the backward-difference matrix `PaperLib.NumericalAnalysis.dirichletNeumannDiff N` (Dirichlet
   zero-extension on the left) and the symmetric tridiagonal stiffness matrix
   `PaperLib.NumericalAnalysis.dirichletNeumann1D N =`
   `(dirichletNeumannDiff N)ᵀ * dirichletNeumannDiff N` (homogeneous Neumann at `N - 1`), with its
   stencil action, exact Dirichlet energy identity, unconditional positive definiteness, Z-matrix,
   Stieltjes, nonsingular M-matrix, and `(1, 1)`-bandedness properties.
2. **2D rectangular mixed Dirichlet–Neumann 5-point Laplacian (`Fin N₂ × Fin N₁`)**:
   `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d`, combining horizontal mixed
   Dirichlet–Neumann diffusion, vertical Neumann diffusion, and an arbitrary diagonal weight
   `d : Fin N₂ × Fin N₁ → ℝ` (modeling boundary Dirichlet masks, Robin boundary weights, or
   diagonal potentials). We establish its 5-point stencil action, symmetry, energy identity and
   coercivity (`0 ≤ d p`), positive definiteness (`0 ≤ d p`), Z-matrix property, Stieltjes and
   nonsingular M-matrix properties (`0 ≤ d p`), block-tridiagonal structure via
   `Equiv.sigmaEquivProd` and `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks` (whose
   diagonal blocks are symmetric `(1, 1)`-banded Stieltjes matrices when `0 ≤ d p` and off-diagonal
   blocks are `-1`), and 5-point sparsity bounds `nnz ≤ 5 * (N₁ * N₂)` (strict `<` for
   `1 ≤ N₁`, `1 ≤ N₂`).

## Main declarations

* `PaperLib.NumericalAnalysis.dirichletNeumannDiff`,
  `PaperLib.NumericalAnalysis.dirichletNeumannDiff_def`,
  `PaperLib.NumericalAnalysis.dirichletNeumannDiff_apply`,
  `PaperLib.NumericalAnalysis.dirichletNeumannDiff_mulVec_apply`,
  `PaperLib.NumericalAnalysis.dirichletNeumann1D`,
  `PaperLib.NumericalAnalysis.dirichletNeumann1D_def`,
  `PaperLib.NumericalAnalysis.dirichletNeumann1D_apply`,
  `PaperLib.NumericalAnalysis.dirichletNeumann1D_eq_diff_transpose_mul_diff`,
  `PaperLib.NumericalAnalysis.isSymm_dirichletNeumann1D`,
  `PaperLib.NumericalAnalysis.dotProduct_dirichletNeumann1D_mulVec`,
  `PaperLib.NumericalAnalysis.posDef_dirichletNeumann1D`,
  `PaperLib.NumericalAnalysis.isZMatrix_dirichletNeumann1D`,
  `PaperLib.NumericalAnalysis.isStieltjes_dirichletNeumann1D`,
  `PaperLib.NumericalAnalysis.isNonsingularMMatrix_dirichletNeumann1D`,
  `PaperLib.NumericalAnalysis.isBanded_dirichletNeumann1D`,
  `PaperLib.NumericalAnalysis.dirichletNeumann1D_mulVec_apply`.
* `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D`,
  `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D_def`,
  `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D_eq_add_kronecker`,
  `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D_apply`,
  `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D_mulVec_apply`,
  `PaperLib.NumericalAnalysis.isSymm_mixedDirichletNeumann2D`,
  `PaperLib.NumericalAnalysis.dotProduct_mixedDirichletNeumann2D_mulVec`,
  `PaperLib.NumericalAnalysis.dotProduct_mixedDirichletNeumann2D_mulVec_ge`,
  `PaperLib.NumericalAnalysis.posDef_mixedDirichletNeumann2D`,
  `PaperLib.NumericalAnalysis.isZMatrix_mixedDirichletNeumann2D`,
  `PaperLib.NumericalAnalysis.isStieltjes_mixedDirichletNeumann2D`,
  `PaperLib.NumericalAnalysis.isNonsingularMMatrix_mixedDirichletNeumann2D`,
  `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks`,
  `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks_def`,
  `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks_apply`,
  `PaperLib.NumericalAnalysis.isBlockTridiagonal_mixedDirichletNeumann2DBlocks`,
  `PaperLib.NumericalAnalysis.isSymm_blockDiagExtract_mixedDirichletNeumann2DBlocks`,
  `PaperLib.NumericalAnalysis.isBanded_blockDiagExtract_mixedDirichletNeumann2DBlocks`,
  `PaperLib.NumericalAnalysis.isStieltjes_blockDiagExtract_mixedDirichletNeumann2DBlocks`,
  `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks_offDiag_block`,
  `PaperLib.NumericalAnalysis.nnz_mixedDirichletNeumann2D_le`,
  `PaperLib.NumericalAnalysis.nnz_mixedDirichletNeumann2D_lt`.

## References

* R. S. Varga, *Matrix Iterative Analysis*, 2nd ed., Springer, 2000, DOI:10.1007/978-3-642-05156-2.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, DOI:10.1137/1.9780898717839.
-/

public section

open Matrix
open scoped Kronecker

namespace PaperLib.NumericalAnalysis

/-! ### 1. 1D Mixed Dirichlet–Neumann Laplacian -/

section MixedDirichletNeumann1D

/-- The `N × N` backward finite-difference incidence matrix with homogeneous Dirichlet
zero-extension on the left: `(D v)_0 = v_0` and `(D v)_i = v_i - v_{i-1}` for `i > 0`. -/
def dirichletNeumannDiff (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.dirichletNeumannDiff`. -/
theorem dirichletNeumannDiff_def (N : ℕ) :
    dirichletNeumannDiff N =
      Matrix.of fun i j ↦
        if i.1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0 :=
  (rfl)

/-- Entrywise formula for `PaperLib.NumericalAnalysis.dirichletNeumannDiff`. -/
@[simp, grind =]
theorem dirichletNeumannDiff_apply (N : ℕ) (i j : Fin N) :
    dirichletNeumannDiff N i j =
      if i.1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0 :=
  (rfl)

/-- Matrix-vector action of `PaperLib.NumericalAnalysis.dirichletNeumannDiff N`:
`(D *ᵥ v) i = v i - (if 0 < i then v (i - 1) else 0)`. -/
theorem dirichletNeumannDiff_mulVec_apply (N : ℕ) (v : Fin N → ℝ) (i : Fin N) :
    (dirichletNeumannDiff N *ᵥ v) i =
      v i - (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) := by
  simp only [mulVec, dotProduct, dirichletNeumannDiff_apply]
  have h1 : (∑ j : Fin N, (if i.1 = j.1 then (1 : ℝ) else 0) * v j) = v i := by
    have hpt : ∀ j : Fin N,
        (if i.1 = j.1 then (1 : ℝ) else 0) * v j = if j = i then v j else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [hj, hne]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ j : Fin N, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * v j) =
      -(if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) := by
    by_cases hi : 0 < i.1
    · let jL : Fin N := ⟨i.1 - 1, by omega⟩
      have hpt : ∀ j : Fin N,
          (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * v j = if j = jL then -v j else 0 :=
        fun j ↦ by
          by_cases hj : j = jL
          · subst hj; simp [jL, Nat.sub_add_cancel hi]
          · have hne : j.1 + 1 ≠ i.1 := fun h ↦ hj (Fin.ext (by dsimp [jL]; omega))
            simp [hj, hne]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [jL, hi]
    · have hpt : ∀ j : Fin N, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * v j = 0 := fun j ↦ by
        simp [show j.1 + 1 ≠ i.1 by omega]
      simp [hpt, hi]
  have hpt : ∀ j : Fin N,
      (if i.1 = j.1 then (1 : ℝ) else if j.1 + 1 = i.1 then -1 else 0) * v j =
        (if i.1 = j.1 then (1 : ℝ) else 0) * v j +
          (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * v j := fun j ↦ by
    by_cases ha : i.1 = j.1
    · simp [ha]
    · by_cases hb : j.1 + 1 = i.1 <;> simp [ha, hb]
  simp_rw [hpt, Finset.sum_add_distrib, h1, h2, sub_eq_add_neg]

private lemma dirichletNeumannDiff_transpose_mulVec_apply (N : ℕ) (w : Fin N → ℝ) (i : Fin N) :
    ((dirichletNeumannDiff N)ᵀ *ᵥ w) i =
      w i - (if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0) := by
  simp only [mulVec, dotProduct, transpose_apply, dirichletNeumannDiff_apply]
  have h1 : (∑ k : Fin N, (if k.1 = i.1 then (1 : ℝ) else 0) * w k) = w i := by
    have hpt : ∀ k : Fin N,
        (if k.1 = i.1 then (1 : ℝ) else 0) * w k = if k = i then w k else 0 := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp
      · have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
        simp [hk, hne]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ k : Fin N, (if i.1 + 1 = k.1 then (-1 : ℝ) else 0) * w k) =
      -(if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0) := by
    by_cases hi : i.1 + 1 < N
    · let kR : Fin N := ⟨i.1 + 1, hi⟩
      have hpt : ∀ k : Fin N,
          (if i.1 + 1 = k.1 then (-1 : ℝ) else 0) * w k = if k = kR then -w k else 0 :=
        fun k ↦ by
          by_cases hk : k = kR
          · subst hk; simp [kR]
          · have hne : i.1 + 1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
            simp [hk, hne]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [kR, hi]
    · have hpt : ∀ k : Fin N, (if i.1 + 1 = k.1 then (-1 : ℝ) else 0) * w k = 0 := fun k ↦ by
        simp [show i.1 + 1 ≠ k.1 by omega]
      simp [hpt, hi]
  have hpt : ∀ k : Fin N,
      (if k.1 = i.1 then (1 : ℝ) else if i.1 + 1 = k.1 then -1 else 0) * w k =
        (if k.1 = i.1 then (1 : ℝ) else 0) * w k +
          (if i.1 + 1 = k.1 then (-1 : ℝ) else 0) * w k := fun k ↦ by
    by_cases ha : k.1 = i.1
    · simp [ha]
    · by_cases hb : i.1 + 1 = k.1 <;> simp [ha, hb]
  simp_rw [hpt, Finset.sum_add_distrib, h1, h2, sub_eq_add_neg]

/-- The `N × N` one-dimensional mixed Dirichlet–Neumann discrete Laplacian (Dirichlet at `i = 0`
and homogeneous Neumann at `i = N - 1`), with diagonal `2` for `i + 1 < N` and `1` for
`i + 1 = N`, `-1` on the first sub- and super-diagonals, and `0` elsewhere. -/
def dirichletNeumann1D (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then (if i.1 + 1 = N then 1 else 2)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.dirichletNeumann1D`. -/
theorem dirichletNeumann1D_def (N : ℕ) :
    dirichletNeumann1D N =
      Matrix.of fun i j ↦
        if i.1 = j.1 then (if i.1 + 1 = N then 1 else 2)
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
        else 0 :=
  (rfl)

/-- Entrywise formula for `PaperLib.NumericalAnalysis.dirichletNeumann1D`. -/
@[simp, grind =]
theorem dirichletNeumann1D_apply (N : ℕ) (i j : Fin N) :
    dirichletNeumann1D N i j =
      if i.1 = j.1 then (if i.1 + 1 = N then 1 else 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
      else 0 :=
  (rfl)

/-- **Backward-difference Gram factorization of the 1D mixed Dirichlet–Neumann Laplacian**:
`dirichletNeumann1D N = (dirichletNeumannDiff N)ᵀ * dirichletNeumannDiff N`. -/
theorem dirichletNeumann1D_eq_diff_transpose_mul_diff (N : ℕ) :
    dirichletNeumann1D N = (dirichletNeumannDiff N)ᵀ * dirichletNeumannDiff N := by
  ext i j
  have hcol : ((dirichletNeumannDiff N)ᵀ * dirichletNeumannDiff N) i j =
      ((dirichletNeumannDiff N)ᵀ *ᵥ fun r ↦ dirichletNeumannDiff N r j) i := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
  rw [hcol, dirichletNeumannDiff_transpose_mulVec_apply]
  simp only [dirichletNeumann1D_apply, dirichletNeumannDiff_apply]
  split_ifs <;> norm_num <;> omega

/-- `PaperLib.NumericalAnalysis.dirichletNeumann1D N` is symmetric for every `N : ℕ`. -/
theorem isSymm_dirichletNeumann1D (N : ℕ) : (dirichletNeumann1D N).IsSymm := by
  rw [dirichletNeumann1D_eq_diff_transpose_mul_diff, IsSymm, transpose_mul, transpose_transpose]

/-- **Dirichlet energy identity for `PaperLib.NumericalAnalysis.dirichletNeumann1D N`**:
`v ⬝ᵥ (dirichletNeumann1D N *ᵥ v)` equals `(v 0)²` (if `0 < N`) plus
`∑ i : Fin (N - 1), (v (i + 1) - v i)²`. -/
theorem dotProduct_dirichletNeumann1D_mulVec (N : ℕ) (v : Fin N → ℝ) :
    dotProduct v (dirichletNeumann1D N *ᵥ v) =
      (if h : 0 < N then (v ⟨0, h⟩) ^ 2 else 0) +
        ∑ i : Fin (N - 1), (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) ^ 2 := by
  rw [dirichletNeumann1D_eq_diff_transpose_mul_diff, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  have hsq : dotProduct (dirichletNeumannDiff N *ᵥ v) (dirichletNeumannDiff N *ᵥ v) =
      ∑ k : Fin N, ((dirichletNeumannDiff N *ᵥ v) k) ^ 2 := by
    simp only [dotProduct, sq]
  rw [hsq]
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    congr 1
    · rw [dirichletNeumannDiff_mulVec_apply]
      simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dirichletNeumannDiff_mulVec_apply]
      split_ifs with hpos
      · have h1 : (i.succ : Fin (n + 1)) = ⟨i.1 + 1, by omega⟩ := Fin.ext (Fin.val_succ i)
        have h2 : (⟨(i.succ : Fin (n + 1)).1 - 1, by omega⟩ : Fin (n + 1)) = ⟨i.1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_succ])
        exact congrArg (· ^ 2) (congrArg₂ (· - ·) (congrArg v h1) (congrArg v h2))
      · simp [Fin.val_succ] at hpos

/-- `PaperLib.NumericalAnalysis.dirichletNeumann1D N` is symmetric positive definite for every
`N : ℕ`. -/
theorem posDef_dirichletNeumann1D (N : ℕ) : (dirichletNeumann1D N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dirichletNeumann1D N)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_dirichletNeumann1D_mulVec]
  cases N with
  | zero => exact absurd (funext fun i ↦ i.elim0) hv
  | succ n =>
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    refine lt_of_le_of_ne
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) fun hzero ↦ hv ?_
    obtain ⟨h0_eq_zero, hsum_eq⟩ :=
      (add_eq_zero_iff_of_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hzero.symm
    have h0_eq : v ⟨0, Nat.zero_lt_succ n⟩ = 0 := sq_eq_zero_iff.mp h0_eq_zero
    have hstep : ∀ i : Fin n, v ⟨i.1 + 1, by omega⟩ = v ⟨i.1, by omega⟩ := fun i ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq i
          (Finset.mem_univ i)))
    have hall : ∀ r : ℕ, (hr : r < n + 1) → v ⟨r, hr⟩ = 0 := by
      intro r
      induction r with
      | zero => intro _; exact h0_eq
      | succ r ih => intro hr; exact (hstep ⟨r, by omega⟩).trans (ih (by omega))
    exact funext fun ⟨r, hr⟩ ↦ hall r hr

/-- `PaperLib.NumericalAnalysis.dirichletNeumann1D N` is a Z-matrix for every `N : ℕ`. -/
theorem isZMatrix_dirichletNeumann1D (N : ℕ) : (dirichletNeumann1D N).IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  simp only [dirichletNeumann1D_apply]
  by_cases heq : i.1 = j.1
  · exact absurd (Fin.ext heq) hij
  · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
    split_ifs <;> norm_num

/-- `PaperLib.NumericalAnalysis.dirichletNeumann1D N` is a Stieltjes matrix for every `N : ℕ`. -/
theorem isStieltjes_dirichletNeumann1D (N : ℕ) : (dirichletNeumann1D N).IsStieltjes :=
  isStieltjes_iff_posDef.mpr ⟨isZMatrix_dirichletNeumann1D N, posDef_dirichletNeumann1D N⟩

/-- `PaperLib.NumericalAnalysis.dirichletNeumann1D N` is a nonsingular M-matrix for every
`N : ℕ`. -/
theorem isNonsingularMMatrix_dirichletNeumann1D (N : ℕ) :
    (dirichletNeumann1D N).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_dirichletNeumann1D N, isPMatrix_of_posDef (posDef_dirichletNeumann1D N)⟩

/-- `PaperLib.NumericalAnalysis.dirichletNeumann1D N` is `(1, 1)`-banded (tridiagonal) for every
`N : ℕ`. -/
theorem isBanded_dirichletNeumann1D (N : ℕ) : (dirichletNeumann1D N).IsBanded 1 1 := by
  rw [isBanded_def]
  intro i j hgt
  simp only [dirichletNeumann1D_apply]
  split_ifs <;> first | rfl | omega

/-- Explicit stencil action of `PaperLib.NumericalAnalysis.dirichletNeumann1D N` on a vector
`x : Fin N → ℝ` with homogeneous Dirichlet zero-extension at `i = 0` and homogeneous Neumann
reflection at `i + 1 = N`. -/
theorem dirichletNeumann1D_mulVec_apply (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    (dirichletNeumann1D N *ᵥ x) i =
      2 * x i - (if hi : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
        (if hi : i.1 + 1 < N then x ⟨i.1 + 1, hi⟩ else x i) := by
  rw [dirichletNeumann1D_eq_diff_transpose_mul_diff, ← mulVec_mulVec,
    dirichletNeumannDiff_transpose_mulVec_apply, dirichletNeumannDiff_mulVec_apply]
  split_ifs with h1 h2
  · rw [dirichletNeumannDiff_mulVec_apply]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    ring
  · ring
  · rw [dirichletNeumannDiff_mulVec_apply]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
    ring
  · ring

end MixedDirichletNeumann1D

/-! ### 2. 2D Rectangular Mixed Dirichlet–Neumann 5-Point Laplacian -/

section MixedDirichletNeumann2D

/-- The two-dimensional rectangular mixed Dirichlet–Neumann five-point finite-difference Laplacian
on `Fin N₂ × Fin N₁` with an arbitrary diagonal weight `d : Fin N₂ × Fin N₁ → ℝ`:
`Matrix.kroneckerSum (neumannLaplacian1D N₂) (dirichletNeumann1D N₁) + Matrix.diagonal d`.
It combines horizontal mixed Dirichlet–Neumann diffusion (`i = 0` Dirichlet, `i = N₁ - 1` Neumann),
vertical Neumann diffusion, and an arbitrary diagonal term `d` (e.g., partial boundary Dirichlet
masks, Robin boundary terms, or nonnegative diagonal potentials). -/
def mixedDirichletNeumann2D (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    Matrix (Fin N₂ × Fin N₁) (Fin N₂ × Fin N₁) ℝ :=
  Matrix.kroneckerSum (neumannLaplacian1D N₂) (dirichletNeumann1D N₁) + Matrix.diagonal d

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D`. -/
theorem mixedDirichletNeumann2D_def (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    mixedDirichletNeumann2D N₁ N₂ d =
      Matrix.kroneckerSum (neumannLaplacian1D N₂) (dirichletNeumann1D N₁) + Matrix.diagonal d :=
  (rfl)

/-- Kronecker-product decomposition of `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D`. -/
theorem mixedDirichletNeumann2D_eq_add_kronecker (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    mixedDirichletNeumann2D N₁ N₂ d =
      (neumannLaplacian1D N₂ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℝ)) +
        ((1 : Matrix (Fin N₂) (Fin N₂) ℝ) ⊗ₖ dirichletNeumann1D N₁) +
        Matrix.diagonal d := by
  rw [mixedDirichletNeumann2D_def, Matrix.kroneckerSum_def]

/-- Entrywise formula for `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D`. -/
@[simp, grind =]
theorem mixedDirichletNeumann2D_apply (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (p q : Fin N₂ × Fin N₁) :
    mixedDirichletNeumann2D N₁ N₂ d p q =
      (if p.2 = q.2 then neumannLaplacian1D N₂ p.1 q.1 else 0) +
        (if p.1 = q.1 then dirichletNeumann1D N₁ p.2 q.2 else 0) +
        (if p = q then d p else 0) := by
  rw [mixedDirichletNeumann2D_def, Matrix.add_apply, Matrix.kroneckerSum_apply, diagonal_apply]

/-- Exact five-point stencil action of `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d`
on a grid function `u : Fin N₂ × Fin N₁ → ℝ` at `(j, i)`. -/
theorem mixedDirichletNeumann2D_mulVec_apply (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (u : Fin N₂ × Fin N₁ → ℝ) (j : Fin N₂) (i : Fin N₁) :
    (mixedDirichletNeumann2D N₁ N₂ d *ᵥ u) (j, i) =
      (4 + d (j, i)) * u (j, i) -
        (if hi : 0 < i.1 then u (j, ⟨i.1 - 1, by omega⟩) else 0) -
        (if hi : i.1 + 1 < N₁ then u (j, ⟨i.1 + 1, hi⟩) else u (j, i)) -
        (if hj : 0 < j.1 then u (⟨j.1 - 1, by omega⟩, i) else u (j, i)) -
        (if hj : j.1 + 1 < N₂ then u (⟨j.1 + 1, hj⟩, i) else u (j, i)) := by
  rw [mixedDirichletNeumann2D_def, add_mulVec, Pi.add_apply, kroneckerSum_mulVec_apply,
    mulVec_diagonal, dirichletNeumann1D_mulVec_apply, neumannLaplacian1D_mulVec_apply]
  ring

/-- `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d` is symmetric for all `N₁, N₂ : ℕ`
and `d : Fin N₂ × Fin N₁ → ℝ`. -/
theorem isSymm_mixedDirichletNeumann2D (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    (mixedDirichletNeumann2D N₁ N₂ d).IsSymm := by
  rw [mixedDirichletNeumann2D_def, IsSymm, transpose_add,
    ((isSymm_neumannLaplacian1D N₂).kroneckerSum (isSymm_dirichletNeumann1D N₁)).eq,
    diagonal_transpose]

/-- Exact three-part energy identity for `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D`:
sum of the horizontal mixed Dirichlet–Neumann slice energies, vertical Neumann slice energies, and
the weighted diagonal quadratic form `∑ p, d p * u p ^ 2`. -/
theorem dotProduct_mixedDirichletNeumann2D_mulVec (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (u : Fin N₂ × Fin N₁ → ℝ) :
    dotProduct u (mixedDirichletNeumann2D N₁ N₂ d *ᵥ u) =
      (∑ j : Fin N₂, dotProduct (fun i ↦ u (j, i)) (dirichletNeumann1D N₁ *ᵥ fun i ↦ u (j, i))) +
        (∑ i : Fin N₁,
          dotProduct (fun j ↦ u (j, i)) (neumannLaplacian1D N₂ *ᵥ fun j ↦ u (j, i))) +
        ∑ p : Fin N₂ × Fin N₁, d p * u p ^ 2 := by
  rw [mixedDirichletNeumann2D_def, add_mulVec, dotProduct_add, dotProduct_kroneckerSum_mulVec]
  have hdiag : dotProduct u (Matrix.diagonal d *ᵥ u) = ∑ p : Fin N₂ × Fin N₁, d p * u p ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hdiag]
  ring

/-- Energy lower bound for `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d`: when
`0 ≤ d p` everywhere, the 2D quadratic form dominates the sum of horizontal 1D mixed
Dirichlet–Neumann slice energies. -/
theorem dotProduct_mixedDirichletNeumann2D_mulVec_ge (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (hd : ∀ p, 0 ≤ d p) (u : Fin N₂ × Fin N₁ → ℝ) :
    (∑ j : Fin N₂, dotProduct (fun i ↦ u (j, i)) (dirichletNeumann1D N₁ *ᵥ fun i ↦ u (j, i))) ≤
      dotProduct u (mixedDirichletNeumann2D N₁ N₂ d *ᵥ u) := by
  rw [dotProduct_mixedDirichletNeumann2D_mulVec]
  have hneum : 0 ≤ ∑ i : Fin N₁,
      dotProduct (fun j ↦ u (j, i)) (neumannLaplacian1D N₂ *ᵥ fun j ↦ u (j, i)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa only [star_trivial] using
      (posSemidef_neumannLaplacian1D N₂).dotProduct_mulVec_nonneg (fun j ↦ u (j, i))
  have hpen : 0 ≤ ∑ p : Fin N₂ × Fin N₁, d p * u p ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hd p) (sq_nonneg (u p))
  linarith

/-- `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d` is symmetric positive definite
whenever `0 ≤ d p` for all `p : Fin N₂ × Fin N₁`. -/
theorem posDef_mixedDirichletNeumann2D (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (hd : ∀ p, 0 ≤ d p) :
    (mixedDirichletNeumann2D N₁ N₂ d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_mixedDirichletNeumann2D N₁ N₂ d)) fun u hu ↦ ?_
  rw [star_trivial]
  obtain ⟨⟨j₀, i₀⟩, hji⟩ := Function.ne_iff.mp hu
  have hslice_ne : (fun i : Fin N₁ ↦ u (j₀, i)) ≠ 0 :=
    Function.ne_iff.mpr ⟨i₀, hji⟩
  have hpos_j0 : 0 < dotProduct (fun i ↦ u (j₀, i))
      (dirichletNeumann1D N₁ *ᵥ fun i ↦ u (j₀, i)) := by
    simpa only [star_trivial] using
      (posDef_dirichletNeumann1D N₁).dotProduct_mulVec_pos hslice_ne
  have hnn_j : ∀ j ∈ (Finset.univ : Finset (Fin N₂)),
      0 ≤ dotProduct (fun i ↦ u (j, i)) (dirichletNeumann1D N₁ *ᵥ fun i ↦ u (j, i)) :=
    fun j _ ↦ by
      simpa only [star_trivial] using
        (posDef_dirichletNeumann1D N₁).posSemidef.dotProduct_mulVec_nonneg (fun i ↦ u (j, i))
  have hsum_pos : 0 < ∑ j : Fin N₂,
      dotProduct (fun i ↦ u (j, i)) (dirichletNeumann1D N₁ *ᵥ fun i ↦ u (j, i)) :=
    Finset.sum_pos' hnn_j ⟨j₀, Finset.mem_univ j₀, hpos_j0⟩
  exact lt_of_lt_of_le hsum_pos (dotProduct_mixedDirichletNeumann2D_mulVec_ge N₁ N₂ d hd u)

/-- `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d` is a Z-matrix for all
`N₁, N₂ : ℕ` and arbitrary `d : Fin N₂ × Fin N₁ → ℝ`. -/
theorem isZMatrix_mixedDirichletNeumann2D (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    (mixedDirichletNeumann2D N₁ N₂ d).IsZMatrix := by
  rw [isZMatrix_iff]
  intro p q hpq
  rw [mixedDirichletNeumann2D_apply]
  have h1 : (if p.2 = q.2 then neumannLaplacian1D N₂ p.1 q.1 else 0) ≤ 0 := by
    split_ifs with h
    · exact (isZMatrix_neumannLaplacian1D N₂).offDiag_nonpos fun h1' ↦ hpq (Prod.ext h1' h)
    · exact le_rfl
  have h2 : (if p.1 = q.1 then dirichletNeumann1D N₁ p.2 q.2 else 0) ≤ 0 := by
    split_ifs with h
    · exact (isZMatrix_dirichletNeumann1D N₁).offDiag_nonpos fun h2' ↦ hpq (Prod.ext h h2')
    · exact le_rfl
  have h3 : (if p = q then d p else 0) = 0 := ite_eq_right hpq
  linarith

/-- `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d` is a Stieltjes matrix whenever
`0 ≤ d p` for all `p : Fin N₂ × Fin N₁`. -/
theorem isStieltjes_mixedDirichletNeumann2D (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (hd : ∀ p, 0 ≤ d p) :
    (mixedDirichletNeumann2D N₁ N₂ d).IsStieltjes :=
  isStieltjes_iff_posDef.mpr
    ⟨isZMatrix_mixedDirichletNeumann2D N₁ N₂ d, posDef_mixedDirichletNeumann2D N₁ N₂ d hd⟩

/-- `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d` is a nonsingular M-matrix whenever
`0 ≤ d p` for all `p : Fin N₂ × Fin N₁`. -/
theorem isNonsingularMMatrix_mixedDirichletNeumann2D (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (hd : ∀ p, 0 ≤ d p) :
    (mixedDirichletNeumann2D N₁ N₂ d).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_mixedDirichletNeumann2D N₁ N₂ d,
      isPMatrix_of_posDef (posDef_mixedDirichletNeumann2D N₁ N₂ d hd)⟩

/-- Row-block partitioned view of `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d` on
`Σ _ : Fin N₂, Fin N₁`, indexed by vertical coordinate `j : Fin N₂` and horizontal coordinate
`i : Fin N₁` via `Equiv.sigmaEquivProd (Fin N₂) (Fin N₁)`. -/
def mixedDirichletNeumann2DBlocks (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    Matrix (Σ _ : Fin N₂, Fin N₁) (Σ _ : Fin N₂, Fin N₁) ℝ :=
  (mixedDirichletNeumann2D N₁ N₂ d).submatrix
    (Equiv.sigmaEquivProd (Fin N₂) (Fin N₁))
    (Equiv.sigmaEquivProd (Fin N₂) (Fin N₁))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks`. -/
theorem mixedDirichletNeumann2DBlocks_def (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    mixedDirichletNeumann2DBlocks N₁ N₂ d =
      (mixedDirichletNeumann2D N₁ N₂ d).submatrix
        (Equiv.sigmaEquivProd (Fin N₂) (Fin N₁))
        (Equiv.sigmaEquivProd (Fin N₂) (Fin N₁)) :=
  (rfl)

/-- Entrywise formula for `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks`. -/
@[simp, grind =]
theorem mixedDirichletNeumann2DBlocks_apply (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (p q : Σ _ : Fin N₂, Fin N₁) :
    mixedDirichletNeumann2DBlocks N₁ N₂ d p q =
      mixedDirichletNeumann2D N₁ N₂ d (p.1, p.2) (q.1, q.2) :=
  (rfl)

/-- `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks N₁ N₂ d` is block tridiagonal
relative to `Fin.val` on the vertical block index `Fin N₂`. -/
theorem isBlockTridiagonal_mixedDirichletNeumann2DBlocks (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    (mixedDirichletNeumann2DBlocks N₁ N₂ d).IsBlockTridiagonal Fin.val := by
  rw [isBlockTridiagonal_iff]
  intro j j' i i' hd
  rw [mixedDirichletNeumann2DBlocks_apply, mixedDirichletNeumann2D_apply]
  have hj : j ≠ j' := fun h ↦ by subst h; simp at hd
  have hprod : (j, i) ≠ (j', i') := fun h ↦ hj (congrArg Prod.fst h)
  have h1 : neumannLaplacian1D N₂ j j' = 0 := by
    simp only [neumannLaplacian1D_apply]
    have hval : j.1 ≠ j'.1 := fun h ↦ hj (Fin.ext h)
    have hnat : ¬ (j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1) := by
      have hdist : 1 < (j.1 - j'.1) + (j'.1 - j.1) := by simpa [Nat.dist] using hd
      omega
    simp [hval, hnat]
  have h2 : (if j = j' then dirichletNeumann1D N₁ i i' else 0) = 0 := ite_eq_right hj
  have h3 : (if (j, i) = (j', i') then d (j, i) else 0) = 0 := ite_eq_right hprod
  dsimp only
  rw [h1, h2, h3]
  norm_num

private lemma blockDiagExtract_mixedDirichletNeumann2DBlocks_eq (N₁ N₂ : ℕ)
    (d : Fin N₂ × Fin N₁ → ℝ) (j : Fin N₂) :
    (mixedDirichletNeumann2DBlocks N₁ N₂ d).blockDiagExtract j =
      dirichletNeumann1D N₁ +
        Matrix.diagonal (fun i : Fin N₁ ↦ neumannLaplacian1D N₂ j j + d (j, i)) := by
  ext i i'
  rw [blockDiagExtract_apply, mixedDirichletNeumann2DBlocks_apply, mixedDirichletNeumann2D_apply,
    Matrix.add_apply, diagonal_apply]
  by_cases hii' : i = i'
  · subst hii'; simp only [↓reduceIte]; ring
  · have hne : (j, i) ≠ (j, i') := fun h ↦ hii' (congrArg Prod.snd h)
    simp [hii', hne]

/-- Every diagonal block `(mixedDirichletNeumann2DBlocks N₁ N₂ d).blockDiagExtract j` is
symmetric. -/
theorem isSymm_blockDiagExtract_mixedDirichletNeumann2DBlocks (N₁ N₂ : ℕ)
    (d : Fin N₂ × Fin N₁ → ℝ) (j : Fin N₂) :
    ((mixedDirichletNeumann2DBlocks N₁ N₂ d).blockDiagExtract j).IsSymm := by
  rw [blockDiagExtract_mixedDirichletNeumann2DBlocks_eq]
  exact (isSymm_dirichletNeumann1D N₁).add (isSymm_diagonal _)

/-- Every diagonal block `(mixedDirichletNeumann2DBlocks N₁ N₂ d).blockDiagExtract j` is
`(1, 1)`-banded (tridiagonal). -/
theorem isBanded_blockDiagExtract_mixedDirichletNeumann2DBlocks (N₁ N₂ : ℕ)
    (d : Fin N₂ × Fin N₁ → ℝ) (j : Fin N₂) :
    ((mixedDirichletNeumann2DBlocks N₁ N₂ d).blockDiagExtract j).IsBanded 1 1 := by
  rw [blockDiagExtract_mixedDirichletNeumann2DBlocks_eq]
  refine (isBanded_dirichletNeumann1D N₁).add ?_
  rw [isBanded_def]
  intro i i' hgt
  have hii' : i ≠ i' := fun h ↦ by subst h; omega
  rw [diagonal_apply_ne _ hii']

/-- Every diagonal block `(mixedDirichletNeumann2DBlocks N₁ N₂ d).blockDiagExtract j` is a
Stieltjes matrix whenever `0 ≤ d p` for all `p : Fin N₂ × Fin N₁`. -/
theorem isStieltjes_blockDiagExtract_mixedDirichletNeumann2DBlocks (N₁ N₂ : ℕ)
    (d : Fin N₂ × Fin N₁ → ℝ) (hd : ∀ p, 0 ≤ d p) (j : Fin N₂) :
    ((mixedDirichletNeumann2DBlocks N₁ N₂ d).blockDiagExtract j).IsStieltjes := by
  rw [blockDiagExtract_mixedDirichletNeumann2DBlocks_eq, isStieltjes_iff_posDef]
  refine ⟨(isZMatrix_dirichletNeumann1D N₁).add (isZMatrix_diagonal _), ?_⟩
  refine (posDef_dirichletNeumann1D N₁).add_posSemidef (PosSemidef.diagonal fun i ↦ ?_)
  have h1 : 0 ≤ neumannLaplacian1D N₂ j j := by
    simp only [neumannLaplacian1D_apply, ite_true]
    split_ifs <;> norm_num
  exact add_nonneg h1 (hd (j, i))

/-- Off-diagonal block identity for `PaperLib.NumericalAnalysis.mixedDirichletNeumann2DBlocks`:
whenever `|(j : ℤ) - (j' : ℤ)| = 1`, the `(j, j')` block equals `-1` (negative identity matrix). -/
theorem mixedDirichletNeumann2DBlocks_offDiag_block (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    {j j' : Fin N₂} (i i' : Fin N₁) (h : |(j.1 : ℤ) - (j'.1 : ℤ)| = 1) :
    mixedDirichletNeumann2DBlocks N₁ N₂ d ⟨j, i⟩ ⟨j', i'⟩ = if i = i' then -1 else 0 := by
  rw [mixedDirichletNeumann2DBlocks_apply, mixedDirichletNeumann2D_apply]
  have hj : j ≠ j' := fun heq ↦ by subst heq; simp at h
  have hprod : (j, i) ≠ (j', i') := fun heq ↦ hj (congrArg Prod.fst heq)
  have h1 : neumannLaplacian1D N₂ j j' = -1 := by
    simp only [neumannLaplacian1D_apply]
    have hval : j.1 ≠ j'.1 := fun heq ↦ hj (Fin.ext heq)
    have hcases : (j.1 : ℤ) - (j'.1 : ℤ) = 1 ∨ (j.1 : ℤ) - (j'.1 : ℤ) = -1 :=
      (abs_eq zero_le_one).mp h
    have hnat : j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1 := by omega
    simp [hval, hnat]
  have h2 : (if j = j' then dirichletNeumann1D N₁ i i' else 0) = 0 := ite_eq_right hj
  have h3 : (if (j, i) = (j', i') then d (j, i) else 0) = 0 := ite_eq_right hprod
  dsimp only
  rw [h1, h2, h3, add_zero, add_zero]

private lemma support_mixedDirichletNeumann2D (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (p q : Fin N₂ × Fin N₁) (hpq : mixedDirichletNeumann2D N₁ N₂ d p q ≠ 0) :
    p = q ∨
      (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1) ∨
      (p.2 = q.2 ∧ p.1.1 + 1 = q.1.1) ∨ (p.2 = q.2 ∧ q.1.1 + 1 = p.1.1) := by
  by_cases heq : p = q
  · exact Or.inl heq
  · right
    rw [mixedDirichletNeumann2D_apply] at hpq
    have h3 : (if p = q then d p else 0) = 0 := ite_eq_right heq
    rw [h3, add_zero] at hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h ↦ heq (Prod.ext h1 h)
      have h2v : p.2.1 ≠ q.2.1 := fun h ↦ h2 (Fin.ext h)
      have hdn : dirichletNeumann1D N₁ p.2 q.2 ≠ 0 := fun h0 ↦
        hpq (by rw [ite_eq_right h2, ite_eq_left h1, h0, zero_add])
      simp only [dirichletNeumann1D_apply, h2v, ite_false] at hdn
      have hadj : p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1 := by
        by_contra hnot
        exact hdn (ite_eq_right hnot)
      rcases hadj with ha | ha
      · exact Or.inl ⟨h1, ha⟩
      · exact Or.inr (Or.inl ⟨h1, ha⟩)
    · by_cases h2 : p.2 = q.2
      · have h1v : p.1.1 ≠ q.1.1 := fun h ↦ h1 (Fin.ext h)
        have hnl : neumannLaplacian1D N₂ p.1 q.1 ≠ 0 := fun h0 ↦
          hpq (by rw [ite_eq_left h2, ite_eq_right h1, h0, add_zero])
        simp only [neumannLaplacian1D_apply, h1v, ite_false] at hnl
        have hadj : p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 := by
          by_contra hnot
          exact hnl (ite_eq_right hnot)
        rcases hadj with ha | ha
        · exact Or.inr (Or.inr (Or.inl ⟨h2, ha⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, ha⟩))
      · exfalso; exact hpq (by rw [ite_eq_right h2, ite_eq_right h1, add_zero])

/-- Five-point sparsity bound for `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D N₁ N₂ d`:
`nnz ≤ 5 * (N₁ * N₂)` for all `N₁, N₂ : ℕ` and arbitrary `d : Fin N₂ × Fin N₁ → ℝ`. -/
theorem nnz_mixedDirichletNeumann2D_le (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ) :
    (mixedDirichletNeumann2D N₁ N₂ d).nnz ≤ 5 * (N₁ * N₂) := by
  have hle := nnz_le_of_fivePoint_support (mixedDirichletNeumann2D N₁ N₂ d)
    (support_mixedDirichletNeumann2D N₁ N₂ d)
  have h1 : N₂ * (N₁ - 1) ≤ N₂ * N₁ := Nat.mul_le_mul_left N₂ (Nat.sub_le N₁ 1)
  have h2 : (N₂ - 1) * N₁ ≤ N₂ * N₁ := Nat.mul_le_mul_right N₁ (Nat.sub_le N₂ 1)
  have hcomm : N₂ * N₁ = N₁ * N₂ := Nat.mul_comm N₂ N₁
  omega

/-- Strict five-point sparsity bound for `PaperLib.NumericalAnalysis.mixedDirichletNeumann2D` on
every nonempty grid (`1 ≤ N₁`, `1 ≤ N₂`): `nnz < 5 * (N₁ * N₂)` for arbitrary
`d : Fin N₂ × Fin N₁ → ℝ`. -/
theorem nnz_mixedDirichletNeumann2D_lt (N₁ N₂ : ℕ) (d : Fin N₂ × Fin N₁ → ℝ)
    (h₁ : 1 ≤ N₁) (h₂ : 1 ≤ N₂) :
    (mixedDirichletNeumann2D N₁ N₂ d).nnz < 5 * (N₁ * N₂) := by
  have hle := nnz_le_of_fivePoint_support (mixedDirichletNeumann2D N₁ N₂ d)
    (support_mixedDirichletNeumann2D N₁ N₂ d)
  have hsub1 : N₂ * (N₁ - 1) + N₂ = N₂ * N₁ := by
    calc N₂ * (N₁ - 1) + N₂ = N₂ * ((N₁ - 1) + 1) := by ring
      _ = N₂ * N₁ := by rw [Nat.sub_add_cancel h₁]
  have hsub2 : (N₂ - 1) * N₁ + N₁ = N₂ * N₁ := by
    calc (N₂ - 1) * N₁ + N₁ = ((N₂ - 1) + 1) * N₁ := by ring
      _ = N₂ * N₁ := by rw [Nat.sub_add_cancel h₂]
  have hcomm : N₂ * N₁ = N₁ * N₂ := Nat.mul_comm N₂ N₁
  omega

end MixedDirichletNeumann2D

end PaperLib.NumericalAnalysis
