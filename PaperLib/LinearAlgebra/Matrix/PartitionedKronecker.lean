/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Partitioned Kronecker Products, Block-Monomial Mixed Products, and Orthogonal Equivalence

This module develops, under standard Lean axioms, the linear-algebraic calculus of `2 × 2`
block-diagonal and block-antidiagonal matrices (`PaperLib.Matrix.blockDiag2`,
`PaperLib.Matrix.blockAntidiag2`), the Godsil–McKay partitioned Kronecker product
(`PaperLib.Matrix.partKronecker`, scoped notation `M ⊗̲ H`), and two-sided real orthogonal
equivalence (`PaperLib.Matrix.AreOrthogEquiv`), culminating in the SVD theorem that every square
real matrix is orthogonally equivalent to its transpose
(`PaperLib.Matrix.areOrthogEquiv_transpose`).

## Main definitions

* `PaperLib.Matrix.blockDiag2`: `2 × 2` block-diagonal matrix `fromBlocks U 0 0 X`.
* `PaperLib.Matrix.blockAntidiag2`: `2 × 2` block-antidiagonal matrix `fromBlocks 0 V W 0`.
* `PaperLib.Matrix.partKronecker`: Godsil–McKay partitioned Kronecker product `M ⊗̲ H`.
* `PaperLib.Matrix.AreOrthogEquiv`: two-sided real orthogonal equivalence `Uᵀ * A * V = B`.

## Main results

* `PaperLib.Matrix.blockDiag2_mul_blockDiag2`, `PaperLib.Matrix.blockAntidiag2_mul_blockAntidiag2`,
  `PaperLib.Matrix.blockDiag2_mul_blockAntidiag2`, `PaperLib.Matrix.blockAntidiag2_mul_blockDiag2`,
  `PaperLib.Matrix.diagonal_sum_eq_blockDiag2`: block-monomial algebraic calculus.
* `PaperLib.Matrix.fromBlocks_partKronecker_fromBlocks`,
  `PaperLib.Matrix.blockDiag2_partKronecker_blockDiag2`,
  `PaperLib.Matrix.blockAntidiag2_partKronecker_blockAntidiag2`,
  `PaperLib.Matrix.one_partKronecker_one`, `PaperLib.Matrix.transpose_partKronecker`,
  `PaperLib.Matrix.conjTranspose_partKronecker`,
  `PaperLib.Matrix.one_sub_blockAntidiag2_partKronecker`,
  `PaperLib.Matrix.one_sub_blockAntidiag2_partKronecker_two_smul`,
  `PaperLib.Matrix.one_sub_one_sub_partKronecker_of_toBlocks_eq_one`: bilinear and normalized
  Laplacian identities for `⊗̲`.
* `PaperLib.Matrix.blockDiag2_partKronecker_mul`,
  `PaperLib.Matrix.blockAntidiag2_partKronecker_mul`,
  `PaperLib.Matrix.mul_blockDiag2_partKronecker`,
  `PaperLib.Matrix.mul_blockAntidiag2_partKronecker`,
  `PaperLib.Matrix.transpose_mul_partKronecker_mul_of_blockDiag2`,
  `PaperLib.Matrix.transpose_mul_partKronecker_mul_of_blockAntidiag2`: Godsil–McKay mixed-product
  identities.
* `PaperLib.Matrix.blockDiag2_mem_orthogonalGroup`,
  `PaperLib.Matrix.blockAntidiag2_mem_orthogonalGroup`,
  `PaperLib.Matrix.partKronecker_mem_orthogonalGroup_of_blockDiag2`,
  `PaperLib.Matrix.partKronecker_mem_orthogonalGroup_of_blockAntidiag2`,
  `PaperLib.Matrix.charpoly_eq_of_mem_orthogonalGroup_conj`: orthogonal-group closure and
  characteristic polynomial invariance.
* `PaperLib.Matrix.equivalence_areOrthogEquiv`,
  `PaperLib.Matrix.areOrthogEquiv_iff_singularValues_eq`,
  `PaperLib.Matrix.areOrthogEquiv_transpose`: singular-value characterization of two-sided real
  orthogonal equivalence and orthogonal equivalence of a square real matrix with its transpose.
* `PaperLib.Matrix.ne_transpose_and_areOrthogEquiv_transpose_fin_two`,
  `PaperLib.Matrix.not_areOrthogEquiv_one_zero_fin_two`,
  `PaperLib.Matrix.partKronecker_mul_partKronecker_ne_of_ones_fin_one`: concrete separation and
  hypothesis-sharpness examples.

## Notation

* `M ⊗̲ H` (scoped in `PaperLib.Matrix`): `PaperLib.Matrix.partKronecker M H`.

## References

* C. D. Godsil and B. D. McKay, *Feasibility conditions for the existence of walk-regular graphs*,
  Linear Algebra Appl. **30** (1980), 51–61, doi:10.1016/0024-3795(80)90180-9.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  Cambridge, 1991, doi:10.1017/cbo9780511840371, ISBN 978-0-521-30587-7.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2012,
  doi:10.1007/978-1-4614-1939-6, ISBN 978-1-4614-1938-9.

## Tags

matrix, kronecker product, block matrix, orthogonal equivalence, singular values
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Kronecker

/-! ### 1. `2 × 2` block-diagonal and block-antidiagonal matrices -/

section BlockMonomialDefs

variable {m₁ m₂ n₁ n₂ R : Type*} [Zero R]

/-- The `2 × 2` block-diagonal matrix `fromBlocks U 0 0 X` indexed by `(m₁ ⊕ m₂) × (n₁ ⊕ n₂)`. -/
@[expose]
def blockDiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R) : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R :=
  fromBlocks U 0 0 X

/-- The `2 × 2` block-antidiagonal matrix `fromBlocks 0 V W 0` indexed by `(m₁ ⊕ m₂) × (n₁ ⊕ n₂)`.
-/
@[expose]
def blockAntidiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R :=
  fromBlocks 0 V W 0

/-- Definitional expansion of `PaperLib.Matrix.blockDiag2`. -/
theorem blockDiag2_def (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R) :
    blockDiag2 U X = fromBlocks U 0 0 X := rfl

/-- Definitional expansion of `PaperLib.Matrix.blockAntidiag2`. -/
theorem blockAntidiag2_def (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) :
    blockAntidiag2 V W = fromBlocks 0 V W 0 := rfl

@[simp, grind =] theorem blockDiag2_apply_inl_inl (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R)
    (i : m₁) (j : n₁) : blockDiag2 U X (Sum.inl i) (Sum.inl j) = U i j := rfl

@[simp, grind =] theorem blockDiag2_apply_inl_inr (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R)
    (i : m₁) (j : n₂) : blockDiag2 U X (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =] theorem blockDiag2_apply_inr_inl (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R)
    (i : m₂) (j : n₁) : blockDiag2 U X (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =] theorem blockDiag2_apply_inr_inr (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R)
    (i : m₂) (j : n₂) : blockDiag2 U X (Sum.inr i) (Sum.inr j) = X i j := rfl

@[simp, grind =] theorem blockAntidiag2_apply_inl_inl (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R)
    (i : m₁) (j : n₁) : blockAntidiag2 V W (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =] theorem blockAntidiag2_apply_inl_inr (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R)
    (i : m₁) (j : n₂) : blockAntidiag2 V W (Sum.inl i) (Sum.inr j) = V i j := rfl

@[simp, grind =] theorem blockAntidiag2_apply_inr_inl (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R)
    (i : m₂) (j : n₁) : blockAntidiag2 V W (Sum.inr i) (Sum.inl j) = W i j := rfl

@[simp, grind =] theorem blockAntidiag2_apply_inr_inr (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R)
    (i : m₂) (j : n₂) : blockAntidiag2 V W (Sum.inr i) (Sum.inr j) = 0 := rfl

@[simp, grind =] theorem toBlocks₁₁_blockDiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R) :
    (blockDiag2 U X).toBlocks₁₁ = U := rfl

@[simp, grind =] theorem toBlocks₁₂_blockDiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R) :
    (blockDiag2 U X).toBlocks₁₂ = 0 := rfl

@[simp, grind =] theorem toBlocks₂₁_blockDiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R) :
    (blockDiag2 U X).toBlocks₂₁ = 0 := rfl

@[simp, grind =] theorem toBlocks₂₂_blockDiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R) :
    (blockDiag2 U X).toBlocks₂₂ = X := rfl

@[simp, grind =] theorem toBlocks₁₁_blockAntidiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) :
    (blockAntidiag2 V W).toBlocks₁₁ = 0 := rfl

@[simp, grind =] theorem toBlocks₁₂_blockAntidiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) :
    (blockAntidiag2 V W).toBlocks₁₂ = V := rfl

@[simp, grind =] theorem toBlocks₂₁_blockAntidiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) :
    (blockAntidiag2 V W).toBlocks₂₁ = W := rfl

@[simp, grind =] theorem toBlocks₂₂_blockAntidiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) :
    (blockAntidiag2 V W).toBlocks₂₂ = 0 := rfl

@[simp] theorem blockDiag2_zero : blockDiag2 (0 : Matrix m₁ n₁ R) (0 : Matrix m₂ n₂ R) = 0 := by
  rw [blockDiag2_def, fromBlocks_zero]

@[simp] theorem blockAntidiag2_zero :
    blockAntidiag2 (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) = 0 := by
  rw [blockAntidiag2_def, fromBlocks_zero]

/-- Transposing `blockDiag2 U X` transposes both diagonal blocks. -/
@[simp]
theorem transpose_blockDiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R) :
    (blockDiag2 U X)ᵀ = blockDiag2 Uᵀ Xᵀ := by
  rw [blockDiag2_def, blockDiag2_def, fromBlocks_transpose, transpose_zero, transpose_zero]

/-- Transposing `blockAntidiag2 V W` swaps and transposes the off-diagonal blocks. -/
@[simp]
theorem transpose_blockAntidiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) :
    (blockAntidiag2 V W)ᵀ = blockAntidiag2 Wᵀ Vᵀ := by
  rw [blockAntidiag2_def, blockAntidiag2_def, fromBlocks_transpose, transpose_zero, transpose_zero]

end BlockMonomialDefs

section BlockMonomialOneDiag

variable {m₁ m₂ R : Type*} [Zero R] [DecidableEq m₁] [DecidableEq m₂]

/-- A diagonal matrix indexed by `m₁ ⊕ m₂` splits as `blockDiag2` of the two component diagonal
matrices. -/
theorem diagonal_sum_eq_blockDiag2 (d₁ : m₁ → R) (d₂ : m₂ → R) :
    diagonal (Sum.elim d₁ d₂) = blockDiag2 (diagonal d₁) (diagonal d₂) := by
  rw [blockDiag2_def, fromBlocks_diagonal]

/-- `blockDiag2` of two identity matrices is the identity matrix on `m₁ ⊕ m₂`. -/
@[simp]
theorem blockDiag2_one [One R] : blockDiag2 (1 : Matrix m₁ m₁ R) (1 : Matrix m₂ m₂ R) = 1 := by
  rw [blockDiag2_def, fromBlocks_one]

end BlockMonomialOneDiag

section BlockMonomialStar

variable {m₁ m₂ n₁ n₂ R : Type*} [AddMonoid R] [StarAddMonoid R]

/-- Conjugate-transposing `blockDiag2 U X` conjugate-transposes both diagonal blocks. -/
@[simp]
theorem conjTranspose_blockDiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R) :
    (blockDiag2 U X)ᴴ = blockDiag2 Uᴴ Xᴴ := by
  rw [blockDiag2_def, blockDiag2_def, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_zero]

/-- Conjugate-transposing `blockAntidiag2 V W` swaps and conjugate-transposes the off-diagonal
blocks. -/
@[simp]
theorem conjTranspose_blockAntidiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) :
    (blockAntidiag2 V W)ᴴ = blockAntidiag2 Wᴴ Vᴴ := by
  rw [blockAntidiag2_def, blockAntidiag2_def, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_zero]

end BlockMonomialStar

section BlockMonomialMul

variable {m₁ m₂ n₁ n₂ p₁ p₂ R : Type*} [Fintype n₁] [Fintype n₂] [NonUnitalNonAssocSemiring R]

/-- Product of two `2 × 2` block-diagonal matrices multiplies matching diagonal blocks. -/
theorem blockDiag2_mul_blockDiag2 (U₁ : Matrix m₁ n₁ R) (X₁ : Matrix m₂ n₂ R)
    (U₂ : Matrix n₁ p₁ R) (X₂ : Matrix n₂ p₂ R) :
    blockDiag2 U₁ X₁ * blockDiag2 U₂ X₂ = blockDiag2 (U₁ * U₂) (X₁ * X₂) := by
  simp [blockDiag2_def, fromBlocks_multiply]

/-- Product of two `2 × 2` block-antidiagonal matrices is block-diagonal with cross-multiplied
blocks. -/
theorem blockAntidiag2_mul_blockAntidiag2 (V₁ : Matrix m₁ n₂ R) (W₁ : Matrix m₂ n₁ R)
    (V₂ : Matrix n₁ p₂ R) (W₂ : Matrix n₂ p₁ R) :
    blockAntidiag2 V₁ W₁ * blockAntidiag2 V₂ W₂ = blockDiag2 (V₁ * W₂) (W₁ * V₂) := by
  simp [blockAntidiag2_def, blockDiag2_def, fromBlocks_multiply]

/-- Left multiplication of a block-antidiagonal matrix by a block-diagonal matrix scales rows
blockwise. -/
theorem blockDiag2_mul_blockAntidiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R)
    (V : Matrix n₁ p₂ R) (W : Matrix n₂ p₁ R) :
    blockDiag2 U X * blockAntidiag2 V W = blockAntidiag2 (U * V) (X * W) := by
  simp [blockDiag2_def, blockAntidiag2_def, fromBlocks_multiply]

/-- Right multiplication of a block-antidiagonal matrix by a block-diagonal matrix scales columns
blockwise. -/
theorem blockAntidiag2_mul_blockDiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R)
    (U : Matrix n₁ p₁ R) (X : Matrix n₂ p₂ R) :
    blockAntidiag2 V W * blockDiag2 U X = blockAntidiag2 (V * X) (W * U) := by
  simp [blockDiag2_def, blockAntidiag2_def, fromBlocks_multiply]

private lemma blockDiag2_mul (Q₁ : Matrix m₁ n₁ R) (Q₂ : Matrix m₂ n₂ R)
    (M : Matrix (n₁ ⊕ n₂) (p₁ ⊕ p₂) R) :
    blockDiag2 Q₁ Q₂ * M =
      fromBlocks (Q₁ * M.toBlocks₁₁) (Q₁ * M.toBlocks₁₂)
        (Q₂ * M.toBlocks₂₁) (Q₂ * M.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [blockDiag2_def, fromBlocks_multiply]

private lemma mul_blockDiag2 (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (Q₁ : Matrix n₁ p₁ R) (Q₂ : Matrix n₂ p₂ R) :
    M * blockDiag2 Q₁ Q₂ =
      fromBlocks (M.toBlocks₁₁ * Q₁) (M.toBlocks₁₂ * Q₂)
        (M.toBlocks₂₁ * Q₁) (M.toBlocks₂₂ * Q₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [blockDiag2_def, fromBlocks_multiply]

private lemma blockAntidiag2_mul (Q₁ : Matrix m₁ n₂ R) (Q₂ : Matrix m₂ n₁ R)
    (M : Matrix (n₁ ⊕ n₂) (p₁ ⊕ p₂) R) :
    blockAntidiag2 Q₁ Q₂ * M =
      fromBlocks (Q₁ * M.toBlocks₂₁) (Q₁ * M.toBlocks₂₂)
        (Q₂ * M.toBlocks₁₁) (Q₂ * M.toBlocks₁₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [blockAntidiag2_def, fromBlocks_multiply]

private lemma mul_blockAntidiag2 (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (Q₁ : Matrix n₁ p₂ R) (Q₂ : Matrix n₂ p₁ R) :
    M * blockAntidiag2 Q₁ Q₂ =
      fromBlocks (M.toBlocks₁₂ * Q₂) (M.toBlocks₁₁ * Q₁)
        (M.toBlocks₂₂ * Q₂) (M.toBlocks₂₁ * Q₁) := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [blockAntidiag2_def, fromBlocks_multiply]

end BlockMonomialMul

/-! ### 2. Godsil–McKay partitioned Kronecker product and mixed-product identities -/

/-- The Godsil–McKay partitioned Kronecker product of `2 × 2` block matrices `M` and `H`, formed
by taking ordinary Kronecker products of matching quadrants. -/
@[expose]
def partKronecker {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ R : Type*} [Mul R]
    (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    Matrix ((m₁ × p₁) ⊕ (m₂ × p₂)) ((n₁ × q₁) ⊕ (n₂ × q₂)) R :=
  fromBlocks (M.toBlocks₁₁ ⊗ₖ H.toBlocks₁₁) (M.toBlocks₁₂ ⊗ₖ H.toBlocks₁₂)
    (M.toBlocks₂₁ ⊗ₖ H.toBlocks₂₁) (M.toBlocks₂₂ ⊗ₖ H.toBlocks₂₂)

@[inherit_doc PaperLib.Matrix.partKronecker]
scoped infixl:100 " ⊗̲ " => PaperLib.Matrix.partKronecker

section PartKroneckerMul

variable {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ R : Type*} [Mul R]

/-- Definitional expansion of `PaperLib.Matrix.partKronecker` (`⊗̲`). -/
theorem partKronecker_def (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    M ⊗̲ H = fromBlocks (M.toBlocks₁₁ ⊗ₖ H.toBlocks₁₁) (M.toBlocks₁₂ ⊗ₖ H.toBlocks₁₂)
      (M.toBlocks₂₁ ⊗ₖ H.toBlocks₂₁) (M.toBlocks₂₂ ⊗ₖ H.toBlocks₂₂) := rfl

@[simp, grind =] theorem fromBlocks_partKronecker_fromBlocks
    (U : Matrix m₁ n₁ R) (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R) (X : Matrix m₂ n₂ R)
    (A : Matrix p₁ q₁ R) (B : Matrix p₁ q₂ R) (C : Matrix p₂ q₁ R) (D : Matrix p₂ q₂ R) :
    fromBlocks U V W X ⊗̲ fromBlocks A B C D =
      fromBlocks (U ⊗ₖ A) (V ⊗ₖ B) (W ⊗ₖ C) (X ⊗ₖ D) := rfl

@[simp, grind =] theorem toBlocks₁₁_partKronecker (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (M ⊗̲ H).toBlocks₁₁ = M.toBlocks₁₁ ⊗ₖ H.toBlocks₁₁ := rfl

@[simp, grind =] theorem toBlocks₁₂_partKronecker (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (M ⊗̲ H).toBlocks₁₂ = M.toBlocks₁₂ ⊗ₖ H.toBlocks₁₂ := rfl

@[simp, grind =] theorem toBlocks₂₁_partKronecker (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (M ⊗̲ H).toBlocks₂₁ = M.toBlocks₂₁ ⊗ₖ H.toBlocks₂₁ := rfl

@[simp, grind =] theorem toBlocks₂₂_partKronecker (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (M ⊗̲ H).toBlocks₂₂ = M.toBlocks₂₂ ⊗ₖ H.toBlocks₂₂ := rfl

@[simp, grind =] theorem partKronecker_apply_inl_inl (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) (i : m₁ × p₁) (j : n₁ × q₁) :
    (M ⊗̲ H) (Sum.inl i) (Sum.inl j) =
      M (Sum.inl i.1) (Sum.inl j.1) * H (Sum.inl i.2) (Sum.inl j.2) := rfl

@[simp, grind =] theorem partKronecker_apply_inl_inr (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) (i : m₁ × p₁) (j : n₂ × q₂) :
    (M ⊗̲ H) (Sum.inl i) (Sum.inr j) =
      M (Sum.inl i.1) (Sum.inr j.1) * H (Sum.inl i.2) (Sum.inr j.2) := rfl

@[simp, grind =] theorem partKronecker_apply_inr_inl (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) (i : m₂ × p₂) (j : n₁ × q₁) :
    (M ⊗̲ H) (Sum.inr i) (Sum.inl j) =
      M (Sum.inr i.1) (Sum.inl j.1) * H (Sum.inr i.2) (Sum.inl j.2) := rfl

@[simp, grind =] theorem partKronecker_apply_inr_inr (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) (i : m₂ × p₂) (j : n₂ × q₂) :
    (M ⊗̲ H) (Sum.inr i) (Sum.inr j) =
      M (Sum.inr i.1) (Sum.inr j.1) * H (Sum.inr i.2) (Sum.inr j.2) := rfl

/-- Transposing a partitioned Kronecker product transposes both factors. -/
@[simp, grind =] theorem transpose_partKronecker (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (M ⊗̲ H)ᵀ = Mᵀ ⊗̲ Hᵀ := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> rfl

/-- Left scalar multiplication distributes into the left factor of `⊗̲`. -/
theorem smul_partKronecker {S : Type*} [SMul S R] [IsScalarTower S R R] (r : S)
    (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (r • M) ⊗̲ H = r • (M ⊗̲ H) := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> exact smul_mul_assoc r _ _

/-- Scalar multiplication in the right factor pulls out of `⊗̲`. -/
theorem partKronecker_smul {S : Type*} [SMul S R] [SMulCommClass S R R] (r : S)
    (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    M ⊗̲ (r • H) = r • (M ⊗̲ H) := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> exact mul_smul_comm r _ _

end PartKroneckerMul

section PartKroneckerStar

variable {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ R : Type*} [CommMagma R] [StarMul R]

/-- Conjugate-transposing a partitioned Kronecker product over a commutative star-magma
conjugate-transposes both factors. -/
@[simp, grind =] theorem conjTranspose_partKronecker (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (M ⊗̲ H)ᴴ = Mᴴ ⊗̲ Hᴴ := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> simp

end PartKroneckerStar

section PartKroneckerMulZero

variable {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ R : Type*} [MulZeroClass R]

/-- Partitioned Kronecker product of two `blockDiag2` matrices is `blockDiag2` of the blockwise
Kronecker products. -/
@[simp] theorem blockDiag2_partKronecker_blockDiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R)
    (A : Matrix p₁ q₁ R) (D : Matrix p₂ q₂ R) :
    blockDiag2 U X ⊗̲ blockDiag2 A D = blockDiag2 (U ⊗ₖ A) (X ⊗ₖ D) := by
  simp [blockDiag2_def]

/-- Partitioned Kronecker product of two `blockAntidiag2` matrices is `blockAntidiag2` of the
blockwise Kronecker products. -/
@[simp] theorem blockAntidiag2_partKronecker_blockAntidiag2 (V : Matrix m₁ n₂ R)
    (W : Matrix m₂ n₁ R) (B : Matrix p₁ q₂ R) (C : Matrix p₂ q₁ R) :
    blockAntidiag2 V W ⊗̲ blockAntidiag2 B C = blockAntidiag2 (V ⊗ₖ B) (W ⊗ₖ C) := by
  simp [blockAntidiag2_def]

@[simp] theorem blockDiag2_partKronecker_blockAntidiag2 (U : Matrix m₁ n₁ R) (X : Matrix m₂ n₂ R)
    (B : Matrix p₁ q₂ R) (C : Matrix p₂ q₁ R) :
    blockDiag2 U X ⊗̲ blockAntidiag2 B C = 0 := by
  simp [blockDiag2_def, blockAntidiag2_def]

@[simp] theorem blockAntidiag2_partKronecker_blockDiag2 (V : Matrix m₁ n₂ R) (W : Matrix m₂ n₁ R)
    (A : Matrix p₁ q₁ R) (D : Matrix p₂ q₂ R) :
    blockAntidiag2 V W ⊗̲ blockDiag2 A D = 0 := by
  simp [blockDiag2_def, blockAntidiag2_def]

/-- Left zero matrix annihilates `⊗̲`. -/
@[simp] theorem zero_partKronecker (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (0 : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) ⊗̲ H = 0 := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> exact zero_mul _

/-- Right zero matrix annihilates `⊗̲`. -/
@[simp] theorem partKronecker_zero (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) :
    M ⊗̲ (0 : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) = 0 := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> exact mul_zero _

end PartKroneckerMulZero

section PartKroneckerOne

variable {m₁ m₂ p₁ p₂ R : Type*} [MulZeroOneClass R]
  [DecidableEq m₁] [DecidableEq m₂] [DecidableEq p₁] [DecidableEq p₂]

/-- The partitioned Kronecker product of two `2 × 2` partitioned identity matrices is the identity
matrix on `(m₁ × p₁) ⊕ (m₂ × p₂)`. -/
@[simp]
theorem one_partKronecker_one :
    (1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) ⊗̲ (1 : Matrix (p₁ ⊕ p₂) (p₁ ⊕ p₂) R) = 1 := by
  rw [← blockDiag2_one (m₁ := m₁) (m₂ := m₂), ← blockDiag2_one (m₁ := p₁) (m₂ := p₂),
    blockDiag2_partKronecker_blockDiag2, one_kronecker_one, one_kronecker_one, blockDiag2_one]

end PartKroneckerOne

section PartKroneckerDistrib

variable {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ R : Type*} [Distrib R]

/-- Left distributivity of `⊗̲` over matrix addition. -/
theorem add_partKronecker (M₁ M₂ : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (M₁ + M₂) ⊗̲ H = M₁ ⊗̲ H + M₂ ⊗̲ H := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> exact add_mul _ _ _

/-- Right distributivity of `⊗̲` over matrix addition. -/
theorem partKronecker_add (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H₁ H₂ : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    M ⊗̲ (H₁ + H₂) = M ⊗̲ H₁ + M ⊗̲ H₂ := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> exact mul_add _ _ _

end PartKroneckerDistrib

section PartKroneckerRing

variable {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ R : Type*} [NonUnitalNonAssocRing R]

/-- Left negation pulls out of `⊗̲`. -/
@[simp]
theorem neg_partKronecker (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (-M) ⊗̲ H = -(M ⊗̲ H) := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> exact neg_mul _ _

/-- Right negation pulls out of `⊗̲`. -/
@[simp]
theorem partKronecker_neg (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    M ⊗̲ (-H) = -(M ⊗̲ H) := by
  ext (⟨i₁, i₂⟩ | ⟨i₁, i₂⟩) (⟨j₁, j₂⟩ | ⟨j₁, j₂⟩) <;> exact mul_neg _ _

/-- Left distributivity of `⊗̲` over matrix subtraction. -/
theorem sub_partKronecker (M₁ M₂ : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (M₁ - M₂) ⊗̲ H = M₁ ⊗̲ H - M₂ ⊗̲ H := by
  rw [sub_eq_add_neg, add_partKronecker, neg_partKronecker, ← sub_eq_add_neg]

/-- Right distributivity of `⊗̲` over matrix subtraction. -/
theorem partKronecker_sub (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R)
    (H₁ H₂ : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    M ⊗̲ (H₁ - H₂) = M ⊗̲ H₁ - M ⊗̲ H₂ := by
  rw [sub_eq_add_neg, partKronecker_add, partKronecker_neg, ← sub_eq_add_neg]

end PartKroneckerRing

section PartKroneckerLaplacian

variable {m₁ m₂ p₁ p₂ R : Type*} [Ring R]
  [DecidableEq m₁] [DecidableEq m₂] [DecidableEq p₁] [DecidableEq p₂]

/-- Normalized-Laplacian identity for block-antidiagonal matrices with `(2 : ℕ) • 1`:
`1 - (blockAntidiag2 V W ⊗̲ blockAntidiag2 B C) = 2 • 1 - ((1 - blockAntidiag2 V W) ⊗̲ (1 - ...))`.
-/
theorem one_sub_blockAntidiag2_partKronecker (V : Matrix m₁ m₂ R) (W : Matrix m₂ m₁ R)
    (B : Matrix p₁ p₂ R) (C : Matrix p₂ p₁ R) :
    (1 : Matrix ((m₁ × p₁) ⊕ (m₂ × p₂)) ((m₁ × p₁) ⊕ (m₂ × p₂)) R) -
        (blockAntidiag2 V W ⊗̲ blockAntidiag2 B C) =
      (2 : ℕ) • (1 : Matrix ((m₁ × p₁) ⊕ (m₂ × p₂)) ((m₁ × p₁) ⊕ (m₂ × p₂)) R) -
        (((1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) - blockAntidiag2 V W) ⊗̲
          ((1 : Matrix (p₁ ⊕ p₂) (p₁ ⊕ p₂) R) - blockAntidiag2 B C)) := by
  have h1 : (1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) ⊗̲ blockAntidiag2 B C = 0 := by
    rw [← blockDiag2_one, blockDiag2_partKronecker_blockAntidiag2]
  have h2 : blockAntidiag2 V W ⊗̲ (1 : Matrix (p₁ ⊕ p₂) (p₁ ⊕ p₂) R) = 0 := by
    rw [← blockDiag2_one, blockAntidiag2_partKronecker_blockDiag2]
  rw [sub_partKronecker, partKronecker_sub, partKronecker_sub, one_partKronecker_one, h1, h2,
    sub_zero, zero_sub, sub_neg_eq_add, two_nsmul]
  abel

/-- Normalized-Laplacian identity for block-antidiagonal matrices with `(2 : R) • 1`. -/
theorem one_sub_blockAntidiag2_partKronecker_two_smul (V : Matrix m₁ m₂ R) (W : Matrix m₂ m₁ R)
    (B : Matrix p₁ p₂ R) (C : Matrix p₂ p₁ R) :
    (1 : Matrix ((m₁ × p₁) ⊕ (m₂ × p₂)) ((m₁ × p₁) ⊕ (m₂ × p₂)) R) -
        (blockAntidiag2 V W ⊗̲ blockAntidiag2 B C) =
      (2 : R) • (1 : Matrix ((m₁ × p₁) ⊕ (m₂ × p₂)) ((m₁ × p₁) ⊕ (m₂ × p₂)) R) -
        (((1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) - blockAntidiag2 V W) ⊗̲
          ((1 : Matrix (p₁ ⊕ p₂) (p₁ ⊕ p₂) R) - blockAntidiag2 B C)) := by
  rw [one_sub_blockAntidiag2_partKronecker, two_nsmul, two_smul]

/-- General `2 × 2` partitioned form of the normalized-Laplacian identity: if the diagonal blocks
of `M` and `H` are identity matrices, then `1 - ((1 - M) ⊗̲ (1 - H)) = (2 : R) • 1 - (M ⊗̲ H)`. -/
theorem one_sub_one_sub_partKronecker_of_toBlocks_eq_one
    {M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R} {H : Matrix (p₁ ⊕ p₂) (p₁ ⊕ p₂) R}
    (hM₁₁ : M.toBlocks₁₁ = 1) (hM₂₂ : M.toBlocks₂₂ = 1)
    (hH₁₁ : H.toBlocks₁₁ = 1) (hH₂₂ : H.toBlocks₂₂ = 1) :
    (1 : Matrix ((m₁ × p₁) ⊕ (m₂ × p₂)) ((m₁ × p₁) ⊕ (m₂ × p₂)) R) - ((1 - M) ⊗̲ (1 - H)) =
      (2 : R) • (1 : Matrix ((m₁ × p₁) ⊕ (m₂ × p₂)) ((m₁ × p₁) ⊕ (m₂ × p₂)) R) - (M ⊗̲ H) := by
  have hM : 1 - M = blockAntidiag2 (-M.toBlocks₁₂) (-M.toBlocks₂₁) := by
    conv_lhs => rw [← blockDiag2_one, ← fromBlocks_toBlocks M]
    rw [blockDiag2_def, blockAntidiag2_def, hM₁₁, hM₂₂, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]
    simp
  have hH : 1 - H = blockAntidiag2 (-H.toBlocks₁₂) (-H.toBlocks₂₁) := by
    conv_lhs => rw [← blockDiag2_one, ← fromBlocks_toBlocks H]
    rw [blockDiag2_def, blockAntidiag2_def, hH₁₁, hH₂₂, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]
    simp
  have hM' : 1 - blockAntidiag2 (-M.toBlocks₁₂) (-M.toBlocks₂₁) = M := by rw [← hM, sub_sub_cancel]
  have hH' : 1 - blockAntidiag2 (-H.toBlocks₁₂) (-H.toBlocks₂₁) = H := by rw [← hH, sub_sub_cancel]
  rw [hM, hH, one_sub_blockAntidiag2_partKronecker_two_smul, hM', hH']

end PartKroneckerLaplacian

section MixedProducts

variable {l₁ l₂ m₁ m₂ n₁ n₂ r₁ r₂ p₁ p₂ q₁ q₂ R : Type*}
  [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype p₁] [Fintype p₂]

/-- Godsil–McKay left mixed-product identity for `2 × 2` block-diagonal factors. -/
theorem blockDiag2_partKronecker_mul
    (Q₁ : Matrix l₁ m₁ R) (Q₂ : Matrix l₂ m₂ R)
    (T₁ : Matrix r₁ p₁ R) (T₂ : Matrix r₂ p₂ R)
    (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (blockDiag2 Q₁ Q₂ ⊗̲ blockDiag2 T₁ T₂) * (M ⊗̲ H) =
      (blockDiag2 Q₁ Q₂ * M) ⊗̲ (blockDiag2 T₁ T₂ * H) := by
  rw [blockDiag2_partKronecker_blockDiag2, partKronecker_def M H, blockDiag2_mul, blockDiag2_mul,
    blockDiag2_mul, fromBlocks_partKronecker_fromBlocks]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, mul_kronecker_mul]

/-- Godsil–McKay left mixed-product identity for `2 × 2` block-antidiagonal factors. -/
theorem blockAntidiag2_partKronecker_mul
    (Q₁ : Matrix l₁ m₂ R) (Q₂ : Matrix l₂ m₁ R)
    (T₁ : Matrix r₁ p₂ R) (T₂ : Matrix r₂ p₁ R)
    (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) (H : Matrix (p₁ ⊕ p₂) (q₁ ⊕ q₂) R) :
    (blockAntidiag2 Q₁ Q₂ ⊗̲ blockAntidiag2 T₁ T₂) * (M ⊗̲ H) =
      (blockAntidiag2 Q₁ Q₂ * M) ⊗̲ (blockAntidiag2 T₁ T₂ * H) := by
  rw [blockAntidiag2_partKronecker_blockAntidiag2, partKronecker_def M H, blockAntidiag2_mul,
    blockAntidiag2_mul, blockAntidiag2_mul, fromBlocks_partKronecker_fromBlocks]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, mul_kronecker_mul]

/-- Godsil–McKay right mixed-product identity for `2 × 2` block-diagonal factors. -/
theorem mul_blockDiag2_partKronecker
    (M : Matrix (l₁ ⊕ l₂) (m₁ ⊕ m₂) R) (H : Matrix (r₁ ⊕ r₂) (p₁ ⊕ p₂) R)
    (Q₁ : Matrix m₁ n₁ R) (Q₂ : Matrix m₂ n₂ R)
    (T₁ : Matrix p₁ q₁ R) (T₂ : Matrix p₂ q₂ R) :
    (M ⊗̲ H) * (blockDiag2 Q₁ Q₂ ⊗̲ blockDiag2 T₁ T₂) =
      (M * blockDiag2 Q₁ Q₂) ⊗̲ (H * blockDiag2 T₁ T₂) := by
  rw [blockDiag2_partKronecker_blockDiag2, partKronecker_def M H, mul_blockDiag2, mul_blockDiag2,
    mul_blockDiag2, fromBlocks_partKronecker_fromBlocks]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, mul_kronecker_mul]

/-- Godsil–McKay right mixed-product identity for `2 × 2` block-antidiagonal factors. -/
theorem mul_blockAntidiag2_partKronecker
    (M : Matrix (l₁ ⊕ l₂) (m₁ ⊕ m₂) R) (H : Matrix (r₁ ⊕ r₂) (p₁ ⊕ p₂) R)
    (Q₁ : Matrix m₁ n₂ R) (Q₂ : Matrix m₂ n₁ R)
    (T₁ : Matrix p₁ q₂ R) (T₂ : Matrix p₂ q₁ R) :
    (M ⊗̲ H) * (blockAntidiag2 Q₁ Q₂ ⊗̲ blockAntidiag2 T₁ T₂) =
      (M * blockAntidiag2 Q₁ Q₂) ⊗̲ (H * blockAntidiag2 T₁ T₂) := by
  rw [blockAntidiag2_partKronecker_blockAntidiag2, partKronecker_def M H, mul_blockAntidiag2,
    mul_blockAntidiag2, mul_blockAntidiag2, fromBlocks_partKronecker_fromBlocks]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, mul_kronecker_mul]

/-- Two-sided transpose conjugation of `M ⊗̲ H` by `blockDiag2 Q₁ Q₂ ⊗̲ blockDiag2 T₁ T₂`
factors as the partitioned Kronecker product of the individual transpose conjugations. -/
theorem transpose_mul_partKronecker_mul_of_blockDiag2
    (Q₁ : Matrix m₁ n₁ R) (Q₂ : Matrix m₂ n₂ R)
    (T₁ : Matrix p₁ q₁ R) (T₂ : Matrix p₂ q₂ R)
    (M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) (H : Matrix (p₁ ⊕ p₂) (p₁ ⊕ p₂) R) :
    (blockDiag2 Q₁ Q₂ ⊗̲ blockDiag2 T₁ T₂)ᵀ * (M ⊗̲ H) *
        (blockDiag2 Q₁ Q₂ ⊗̲ blockDiag2 T₁ T₂) =
      ((blockDiag2 Q₁ Q₂)ᵀ * M * blockDiag2 Q₁ Q₂) ⊗̲
        ((blockDiag2 T₁ T₂)ᵀ * H * blockDiag2 T₁ T₂) := by
  rw [transpose_partKronecker, transpose_blockDiag2, transpose_blockDiag2,
    blockDiag2_partKronecker_mul, mul_blockDiag2_partKronecker]

/-- Two-sided transpose conjugation of `M ⊗̲ H` by `blockAntidiag2 Q₁ Q₂ ⊗̲ blockAntidiag2 T₁ T₂`
factors as the partitioned Kronecker product of the individual transpose conjugations. -/
theorem transpose_mul_partKronecker_mul_of_blockAntidiag2
    (Q₁ : Matrix m₁ n₂ R) (Q₂ : Matrix m₂ n₁ R)
    (T₁ : Matrix p₁ q₂ R) (T₂ : Matrix p₂ q₁ R)
    (M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) (H : Matrix (p₁ ⊕ p₂) (p₁ ⊕ p₂) R) :
    (blockAntidiag2 Q₁ Q₂ ⊗̲ blockAntidiag2 T₁ T₂)ᵀ * (M ⊗̲ H) *
        (blockAntidiag2 Q₁ Q₂ ⊗̲ blockAntidiag2 T₁ T₂) =
      ((blockAntidiag2 Q₁ Q₂)ᵀ * M * blockAntidiag2 Q₁ Q₂) ⊗̲
        ((blockAntidiag2 T₁ T₂)ᵀ * H * blockAntidiag2 T₁ T₂) := by
  rw [transpose_partKronecker, transpose_blockAntidiag2, transpose_blockAntidiag2,
    blockAntidiag2_partKronecker_mul, mul_blockAntidiag2_partKronecker]

end MixedProducts

section OrthogonalGroupClosure

/-- `blockDiag2 U₁ U₂` is orthogonal whenever `U₁` and `U₂` are orthogonal. -/
theorem blockDiag2_mem_orthogonalGroup {m₁ m₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [CommRing R]
    {U₁ : Matrix m₁ m₁ R} {U₂ : Matrix m₂ m₂ R}
    (h₁ : U₁ ∈ orthogonalGroup m₁ R) (h₂ : U₂ ∈ orthogonalGroup m₂ R) :
    blockDiag2 U₁ U₂ ∈ orthogonalGroup (m₁ ⊕ m₂) R := by
  rw [mem_orthogonalGroup_iff', transpose_blockDiag2, blockDiag2_mul_blockDiag2,
    (mem_orthogonalGroup_iff' _ _).mp h₁, (mem_orthogonalGroup_iff' _ _).mp h₂, blockDiag2_one]

/-- `blockAntidiag2 U₁ U₂` on `m ⊕ m` is orthogonal whenever `U₁` and `U₂` are orthogonal. -/
theorem blockAntidiag2_mem_orthogonalGroup {m R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    {U₁ U₂ : Matrix m m R} (h₁ : U₁ ∈ orthogonalGroup m R) (h₂ : U₂ ∈ orthogonalGroup m R) :
    blockAntidiag2 U₁ U₂ ∈ orthogonalGroup (m ⊕ m) R := by
  rw [mem_orthogonalGroup_iff', transpose_blockAntidiag2, blockAntidiag2_mul_blockAntidiag2,
    (mem_orthogonalGroup_iff' _ _).mp h₂, (mem_orthogonalGroup_iff' _ _).mp h₁, blockDiag2_one]

/-- The partitioned Kronecker product of two orthogonal `2 × 2` block-diagonal matrices is
orthogonal. -/
theorem partKronecker_mem_orthogonalGroup_of_blockDiag2 {m₁ m₂ p₁ p₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂] [CommRing R]
    {Q₁ : Matrix m₁ m₁ R} {Q₂ : Matrix m₂ m₂ R}
    {T₁ : Matrix p₁ p₁ R} {T₂ : Matrix p₂ p₂ R}
    (hQ : blockDiag2 Q₁ Q₂ ∈ orthogonalGroup (m₁ ⊕ m₂) R)
    (hT : blockDiag2 T₁ T₂ ∈ orthogonalGroup (p₁ ⊕ p₂) R) :
    blockDiag2 Q₁ Q₂ ⊗̲ blockDiag2 T₁ T₂ ∈ orthogonalGroup ((m₁ × p₁) ⊕ (m₂ × p₂)) R := by
  rw [mem_orthogonalGroup_iff', transpose_partKronecker, transpose_blockDiag2, transpose_blockDiag2,
    blockDiag2_partKronecker_mul, ← transpose_blockDiag2, ← transpose_blockDiag2,
    (mem_orthogonalGroup_iff' _ _).mp hQ, (mem_orthogonalGroup_iff' _ _).mp hT,
    one_partKronecker_one]

/-- The partitioned Kronecker product of two orthogonal `2 × 2` block-antidiagonal matrices is
orthogonal. -/
theorem partKronecker_mem_orthogonalGroup_of_blockAntidiag2 {m₁ m₂ p₁ p₂ R : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂] [CommRing R]
    {Q₁ : Matrix m₁ m₂ R} {Q₂ : Matrix m₂ m₁ R}
    {T₁ : Matrix p₁ p₂ R} {T₂ : Matrix p₂ p₁ R}
    (hQ : blockAntidiag2 Q₁ Q₂ ∈ orthogonalGroup (m₁ ⊕ m₂) R)
    (hT : blockAntidiag2 T₁ T₂ ∈ orthogonalGroup (p₁ ⊕ p₂) R) :
    blockAntidiag2 Q₁ Q₂ ⊗̲ blockAntidiag2 T₁ T₂ ∈ orthogonalGroup ((m₁ × p₁) ⊕ (m₂ × p₂)) R := by
  rw [mem_orthogonalGroup_iff', transpose_partKronecker, transpose_blockAntidiag2,
    transpose_blockAntidiag2, blockAntidiag2_partKronecker_mul, ← transpose_blockAntidiag2,
    ← transpose_blockAntidiag2, (mem_orthogonalGroup_iff' _ _).mp hQ,
    (mem_orthogonalGroup_iff' _ _).mp hT, one_partKronecker_one]

/-- Orthogonal transpose conjugation `Pᵀ * A * P = B` over a commutative ring preserves the
characteristic polynomial. -/
theorem charpoly_eq_of_mem_orthogonalGroup_conj {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] {P A B : Matrix n n R}
    (hP : P ∈ orthogonalGroup n R) (hconj : Pᵀ * A * P = B) :
    A.charpoly = B.charpoly := by
  rw [← hconj, charpoly_mul_comm (Pᵀ * A) P, ← _root_.Matrix.mul_assoc,
    (mem_orthogonalGroup_iff _ _).mp hP, _root_.Matrix.one_mul]

end OrthogonalGroupClosure

/-! ### 3. Two-sided orthogonal equivalence and the SVD transpose theorem -/

section AreOrthogEquiv

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Two rectangular real matrices `A, B : Matrix m n ℝ` are orthogonally equivalent if there exist
orthogonal matrices `U ∈ orthogonalGroup m ℝ` and `V ∈ orthogonalGroup n ℝ` with `Uᵀ * A * V = B`.
-/
@[expose]
def AreOrthogEquiv (A B : Matrix m n ℝ) : Prop :=
  ∃ (U : orthogonalGroup m ℝ) (V : orthogonalGroup n ℝ),
    (U : Matrix m m ℝ)ᵀ * A * (V : Matrix n n ℝ) = B

/-- Definitional expansion of `PaperLib.Matrix.AreOrthogEquiv`. -/
theorem areOrthogEquiv_def (A B : Matrix m n ℝ) :
    AreOrthogEquiv A B =
      ∃ (U : orthogonalGroup m ℝ) (V : orthogonalGroup n ℝ),
        (U : Matrix m m ℝ)ᵀ * A * (V : Matrix n n ℝ) = B := rfl

/-- Unbundled membership characterization of `PaperLib.Matrix.AreOrthogEquiv`. -/
theorem areOrthogEquiv_iff (A B : Matrix m n ℝ) :
    AreOrthogEquiv A B ↔
      ∃ U ∈ orthogonalGroup m ℝ, ∃ V ∈ orthogonalGroup n ℝ, Uᵀ * A * V = B := by
  simp [AreOrthogEquiv]

/-- Two-sided real orthogonal equivalence is reflexive. -/
@[refl]
theorem AreOrthogEquiv.refl (A : Matrix m n ℝ) : AreOrthogEquiv A A :=
  ⟨1, 1, by simp⟩

/-- Two-sided real orthogonal equivalence is symmetric. -/
@[symm]
theorem AreOrthogEquiv.symm {A B : Matrix m n ℝ} (h : AreOrthogEquiv A B) :
    AreOrthogEquiv B A := by
  rcases h with ⟨U, V, rfl⟩
  refine ⟨star U, star V, ?_⟩
  rw [Unitary.coe_star, Unitary.coe_star, star_eq_conjTranspose, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, ← _root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc,
    (mem_orthogonalGroup_iff _ _).mp U.2, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc,
    (mem_orthogonalGroup_iff _ _).mp V.2, _root_.Matrix.mul_one]

/-- Two-sided real orthogonal equivalence is transitive. -/
@[trans]
theorem AreOrthogEquiv.trans {A B C : Matrix m n ℝ} (h₁ : AreOrthogEquiv A B)
    (h₂ : AreOrthogEquiv B C) : AreOrthogEquiv A C := by
  rcases h₁ with ⟨U₁, V₁, rfl⟩
  rcases h₂ with ⟨U₂, V₂, rfl⟩
  refine ⟨U₁ * U₂, V₁ * V₂, ?_⟩
  simp only [Submonoid.coe_mul, transpose_mul, _root_.Matrix.mul_assoc]

/-- `PaperLib.Matrix.AreOrthogEquiv` is an equivalence relation on `Matrix m n ℝ`. -/
theorem equivalence_areOrthogEquiv : Equivalence (AreOrthogEquiv (m := m) (n := n)) :=
  ⟨AreOrthogEquiv.refl, AreOrthogEquiv.symm, AreOrthogEquiv.trans⟩

/-- Two rectangular real matrices are orthogonally equivalent if and only if their associated
Euclidean linear maps have identical ordered singular values. -/
theorem areOrthogEquiv_iff_singularValues_eq (A B : Matrix m n ℝ) :
    AreOrthogEquiv A B ↔
      (toEuclideanLin A).singularValues = (toEuclideanLin B).singularValues := by
  rw [← exists_unitary_mul_mul_unitary_iff_singularValues_eq]
  constructor
  · rintro ⟨U, V, rfl⟩
    refine ⟨star U, V, ?_⟩
    rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  · rintro ⟨U, V, hB⟩
    refine ⟨star U, V, ?_⟩
    rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose, hB]

end AreOrthogEquiv

/-- Every square real matrix `A : Matrix n n ℝ` is orthogonally equivalent to its transpose `Aᵀ`.
-/
theorem areOrthogEquiv_transpose {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    AreOrthogEquiv A Aᵀ := by
  rw [areOrthogEquiv_iff_singularValues_eq, ← conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-! ### 4. Concrete examples and hypothesis sharpness -/

/-- Over `ℝ`, the non-symmetric `2 × 2` upper-triangular matrix `[[1, 2], [0, 1]]` satisfies
`A ≠ Aᵀ` yet is orthogonally equivalent to its transpose `Aᵀ`. -/
theorem ne_transpose_and_areOrthogEquiv_transpose_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      of fun i j ↦ if i = 0 ∧ j = 1 then (2 : ℝ) else if i = j then 1 else 0
    A ≠ Aᵀ ∧ AreOrthogEquiv A Aᵀ := by
  refine ⟨fun h ↦ ?_, areOrthogEquiv_transpose _⟩
  have h01 := congr_fun₂ h 0 1
  norm_num [of_apply, transpose_apply] at h01

/-- Separation example: the `2 × 2` real identity matrix is not orthogonally equivalent to `0`. -/
theorem not_areOrthogEquiv_one_zero_fin_two :
    ¬ AreOrthogEquiv (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  intro h
  rcases h.symm with ⟨U, V, hUV⟩
  rw [_root_.Matrix.mul_zero, _root_.Matrix.zero_mul] at hUV
  exact zero_ne_one (congr_fun₂ hUV 0 0)

/-- Hypothesis-sharpness example for the Godsil–McKay mixed-product identities: for the `2 × 2`
all-ones integer matrices `Q = T = M = H` indexed by `Fin 1 ⊕ Fin 1`,
`(Q ⊗̲ T) * (M ⊗̲ H) ≠ (Q * M) ⊗̲ (T * H)`. -/
theorem partKronecker_mul_partKronecker_ne_of_ones_fin_one :
    let J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ := of fun _ _ ↦ 1
    (J ⊗̲ J) * (J ⊗̲ J) ≠ (J * J) ⊗̲ (J * J) := by
  intro J h
  have h00 := congr_fun₂ h (Sum.inl (0, 0)) (Sum.inl (0, 0))
  simp [J, _root_.Matrix.mul_apply, Fintype.sum_sum_type] at h00

end PaperLib.Matrix
