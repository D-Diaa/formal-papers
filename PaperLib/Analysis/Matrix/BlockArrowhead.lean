/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Lower Bounds and Operator Norm Bounds for $\theta$-Block-Arrowhead Matrices

This module develops spectral and Euclidean operator-norm estimates for $\theta$-block-arrowhead
matrices `A(N, B) = fromBlocks 1 B (N • Bᵀ) 1 : Matrix (n ⊕ m) (n ⊕ m) ℝ` and their diagonally
symmetrized Gram operators `Q(N, B) = D(1 / √N) * A(N, B)ᵀ * D(N) * A(N, B) * D(1 / √N)`, where
`0 < N`, `θ ∈ [0, 1]`, and `0 ≤ N • (B * Bᵀ) ≤ (1 - θ) • 1` in the Loewner order, inside
`namespace PaperLib.Matrix`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.blockArrowheadMatrix`, `PaperLib.Matrix.blockScaleDiag`,
  `PaperLib.Matrix.blockArrowheadGram`: block-arrowhead coupling matrix, diagonal block scaling
  matrix, and symmetrized Gram matrix, with `@[simp]` block evaluation lemmas and
  `PaperLib.Matrix.blockArrowheadGram_eq_fromBlocks`.
* `PaperLib.Matrix.IsThetaBlockArrowhead`: predicate for $\theta$-block-arrowhead coupling
  matrices, together with projection and vector-norm API lemmas.
* `PaperLib.Matrix.thetaArrowheadLowerBound`: spectral lower bound
  `ℓ(θ) = (1 - √(1 - θ)) ^ 2`.

## Main results

* `PaperLib.Matrix.blockArrowheadGram_eq_sq`, `PaperLib.Matrix.posSemidef_blockArrowheadGram`:
  symmetric square-root factorization `Q(N, B) = S * S` and positive semidefiniteness.
* `PaperLib.Matrix.thetaArrowheadLowerBound_eq_div`: rationalized identity
  `(1 - √(1 - θ)) ^ 2 = θ ^ 2 / (2 - θ + √((2 - θ) ^ 2 - θ ^ 2))` for `θ ≤ 1`.
* `PaperLib.Matrix.thetaArrowheadLowerBound_mul_norm_sq_le_inner_blockArrowheadGram`,
  `PaperLib.Matrix.thetaArrowheadLowerBound_le_eigenvalues₀_last_blockArrowheadGram`,
  `PaperLib.Matrix.div_le_eigenvalues₀_last_blockArrowheadGram`: Rayleigh quotient and
  minimum-eigenvalue lower bounds `λ_min(Q(N, B)) ≥ ℓ(θ)`.
* `PaperLib.Matrix.norm_toEuclideanLin_blockArrowheadMatrix_sq_le`,
  `PaperLib.Matrix.l2_opNorm_blockArrowheadMatrix_le`: Euclidean quadratic and operator-norm upper
  bounds `‖A(N, B) v‖ ^ 2 ≤ 2 * max (N + 1) (1 + N⁻¹) * ‖v‖ ^ 2` and
  `‖A(N, B)‖ ≤ √(2 * (N + 1))` for `N ≥ 1`.

## References

* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997,
  doi:10.1137/1.9781611971446.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* R. Bhatia, *Matrix Analysis*, Springer, 1997, doi:10.1007/978-1-4612-0653-8.
* G. W. Stewart, *Error and perturbation bounds for subspaces associated with certain eigenvalue
  problems*, SIAM Review **15** (1973), no. 4, 727–764, doi:10.1137/1015095.
-/

public section

open _root_.Matrix
open scoped InnerProductSpace Matrix ComplexOrder

namespace PaperLib.Matrix

/-! ### 1. Block-arrowhead matrix, diagonal scaling, and symmetrized Gram matrix -/

section Definitions

/-- Block-arrowhead coupling matrix `fromBlocks 1 B (N • Bᵀ) 1` on `n ⊕ m`. -/
@[expose]
def blockArrowheadMatrix {n m : Type*} [DecidableEq n] [DecidableEq m]
    (N : ℝ) (B : Matrix n m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (1 : Matrix n n ℝ) B (N • Bᵀ) (1 : Matrix m m ℝ)

/-- Top-left block evaluation of `PaperLib.Matrix.blockArrowheadMatrix`. -/
@[simp]
theorem blockArrowheadMatrix_inl_inl {n m : Type*} [DecidableEq n] [DecidableEq m]
    (N : ℝ) (B : Matrix n m ℝ) (i j : n) :
    blockArrowheadMatrix N B (Sum.inl i) (Sum.inl j) = (1 : Matrix n n ℝ) i j := rfl

/-- Top-right block evaluation of `PaperLib.Matrix.blockArrowheadMatrix`. -/
@[simp]
theorem blockArrowheadMatrix_inl_inr {n m : Type*} [DecidableEq n] [DecidableEq m]
    (N : ℝ) (B : Matrix n m ℝ) (i : n) (j : m) :
    blockArrowheadMatrix N B (Sum.inl i) (Sum.inr j) = B i j := rfl

/-- Bottom-left block evaluation of `PaperLib.Matrix.blockArrowheadMatrix`. -/
@[simp]
theorem blockArrowheadMatrix_inr_inl {n m : Type*} [DecidableEq n] [DecidableEq m]
    (N : ℝ) (B : Matrix n m ℝ) (i : m) (j : n) :
    blockArrowheadMatrix N B (Sum.inr i) (Sum.inl j) = N * B j i := rfl

/-- Bottom-right block evaluation of `PaperLib.Matrix.blockArrowheadMatrix`. -/
@[simp]
theorem blockArrowheadMatrix_inr_inr {n m : Type*} [DecidableEq n] [DecidableEq m]
    (N : ℝ) (B : Matrix n m ℝ) (i j : m) :
    blockArrowheadMatrix N B (Sum.inr i) (Sum.inr j) = (1 : Matrix m m ℝ) i j := rfl

/-- Block-diagonal scaling matrix `fromBlocks (a • 1) 0 0 1` on `n ⊕ m`. -/
@[expose]
def blockScaleDiag {n m : Type*} [DecidableEq n] [DecidableEq m]
    (a : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (a • (1 : Matrix n n ℝ)) 0 0 (1 : Matrix m m ℝ)

/-- Top-left block evaluation of `PaperLib.Matrix.blockScaleDiag`. -/
@[simp]
theorem blockScaleDiag_inl_inl {n m : Type*} [DecidableEq n] [DecidableEq m]
    (a : ℝ) (i j : n) :
    blockScaleDiag (n := n) (m := m) a (Sum.inl i) (Sum.inl j) =
      (a • (1 : Matrix n n ℝ)) i j := rfl

/-- Top-right block evaluation of `PaperLib.Matrix.blockScaleDiag`. -/
@[simp]
theorem blockScaleDiag_inl_inr {n m : Type*} [DecidableEq n] [DecidableEq m]
    (a : ℝ) (i : n) (j : m) :
    blockScaleDiag (n := n) (m := m) a (Sum.inl i) (Sum.inr j) = 0 := rfl

/-- Bottom-left block evaluation of `PaperLib.Matrix.blockScaleDiag`. -/
@[simp]
theorem blockScaleDiag_inr_inl {n m : Type*} [DecidableEq n] [DecidableEq m]
    (a : ℝ) (i : m) (j : n) :
    blockScaleDiag (n := n) (m := m) a (Sum.inr i) (Sum.inl j) = 0 := rfl

/-- Bottom-right block evaluation of `PaperLib.Matrix.blockScaleDiag`. -/
@[simp]
theorem blockScaleDiag_inr_inr {n m : Type*} [DecidableEq n] [DecidableEq m]
    (a : ℝ) (i j : m) :
    blockScaleDiag (n := n) (m := m) a (Sum.inr i) (Sum.inr j) = (1 : Matrix m m ℝ) i j := rfl

/-- `PaperLib.Matrix.blockScaleDiag` is symmetric under transpose. -/
@[simp]
theorem transpose_blockScaleDiag {n m : Type*} [DecidableEq n] [DecidableEq m] (a : ℝ) :
    (blockScaleDiag (n := n) (m := m) a)ᵀ = blockScaleDiag a := by
  simp only [blockScaleDiag, fromBlocks_transpose, transpose_smul, transpose_one,
    transpose_zero]

/-- Diagonally symmetrized Gram matrix
`D(1 / √N) * A(N, B)ᵀ * D(N) * A(N, B) * D(1 / √N)`. -/
@[expose]
noncomputable def blockArrowheadGram {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (N : ℝ) (B : Matrix n m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  blockScaleDiag (1 / Real.sqrt N) * (blockArrowheadMatrix N B)ᵀ *
    blockScaleDiag N * blockArrowheadMatrix N B * blockScaleDiag (1 / Real.sqrt N)

/-- Explicit $2 \times 2$ block formula for `PaperLib.Matrix.blockArrowheadGram N B`
when `0 < N`. -/
theorem blockArrowheadGram_eq_fromBlocks {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {N : ℝ} (hN : 0 < N) (B : Matrix n m ℝ) :
    blockArrowheadGram N B =
      fromBlocks (1 + N • (B * Bᵀ)) ((2 * Real.sqrt N) • B)
        ((2 * Real.sqrt N) • Bᵀ) (1 + N • (Bᵀ * B)) := by
  have hsN_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hsN_sq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  simp only [blockArrowheadGram, blockArrowheadMatrix, blockScaleDiag, fromBlocks_transpose,
    transpose_one, transpose_smul, transpose_transpose, fromBlocks_multiply, Matrix.mul_one,
    Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
  congr 1
  · have h_diag : (1 / Real.sqrt N) * (N * (1 / Real.sqrt N)) = 1 := by
      field_simp [hsN_ne]
      exact hsN_sq.symm
    have h_quad : (1 / Real.sqrt N) * (N * (N * (1 / Real.sqrt N))) = N := by
      field_simp [hsN_ne]
      rw [hsN_sq]
    rw [h_diag, h_quad, one_smul]
  · have h_right : N * (1 / Real.sqrt N) = Real.sqrt N := by
      field_simp [hsN_ne]
      exact hsN_sq.symm
    rw [h_right, ← add_smul, ← two_mul]
  · have h_left : (1 / Real.sqrt N) * N = Real.sqrt N := by
      field_simp [hsN_ne]
      exact hsN_sq.symm
    rw [h_left, ← add_smul, ← two_mul]
  · rw [add_comm]

/-- Symmetric square root matrix `fromBlocks 1 (√N • B) (√N • Bᵀ) 1` on `n ⊕ m`. -/
private noncomputable def blockArrowheadSqrt {n m : Type*} [DecidableEq n] [DecidableEq m]
    (N : ℝ) (B : Matrix n m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (1 : Matrix n n ℝ) (Real.sqrt N • B) (Real.sqrt N • Bᵀ) (1 : Matrix m m ℝ)

private lemma isHermitian_blockArrowheadSqrt {n m : Type*} [DecidableEq n] [DecidableEq m]
    (N : ℝ) (B : Matrix n m ℝ) :
    (blockArrowheadSqrt N B).IsHermitian := by
  simp only [isHermitian_iff_isSymm, IsSymm, blockArrowheadSqrt, fromBlocks_transpose,
    transpose_one, transpose_smul, transpose_transpose]

/-- For `0 < N`, `blockArrowheadGram N B` equals the square of the symmetric matrix
`fromBlocks 1 (√N • B) (√N • Bᵀ) 1`. -/
theorem blockArrowheadGram_eq_sq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {N : ℝ} (hN : 0 < N) (B : Matrix n m ℝ) :
    let S := fromBlocks (1 : Matrix n n ℝ) (Real.sqrt N • B) (Real.sqrt N • Bᵀ) (1 : Matrix m m ℝ)
    S.IsHermitian ∧ blockArrowheadGram N B = S * S := by
  refine ⟨isHermitian_blockArrowheadSqrt N B, ?_⟩
  rw [blockArrowheadGram_eq_fromBlocks hN B]
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hN.le]
  congr 1
  · rw [two_mul, add_smul]
  · rw [two_mul, add_smul]
  · rw [add_comm]

/-- Symmetry (`IsHermitian`) of `PaperLib.Matrix.blockArrowheadGram`. -/
theorem isHermitian_blockArrowheadGram {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (N : ℝ) (B : Matrix n m ℝ) :
    (blockArrowheadGram N B).IsHermitian := by
  have hsymm : (blockScaleDiag (n := n) (m := m) (1 / Real.sqrt N) * (blockArrowheadMatrix N B)ᵀ *
      blockScaleDiag N * blockArrowheadMatrix N B * blockScaleDiag (1 / Real.sqrt N))ᵀ =
      blockScaleDiag (1 / Real.sqrt N) * (blockArrowheadMatrix N B)ᵀ *
        blockScaleDiag N * blockArrowheadMatrix N B * blockScaleDiag (1 / Real.sqrt N) := by
    simp only [Matrix.mul_assoc, transpose_mul, transpose_blockScaleDiag, transpose_transpose]
  exact isHermitian_iff_isSymm.mpr hsymm

/-- Positive semidefiniteness of `PaperLib.Matrix.blockArrowheadGram` whenever `0 ≤ N`. -/
theorem posSemidef_blockArrowheadGram {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {N : ℝ} (hN : 0 ≤ N) (B : Matrix n m ℝ) :
    (blockArrowheadGram N B).PosSemidef := by
  rcases eq_or_lt_of_le hN with rfl | hNpos
  · have hgram0 : blockArrowheadGram (n := n) (m := m) 0 B =
        (fromBlocks (0 : Matrix n n ℝ) 0 0 (1 : Matrix m m ℝ))ᴴ *
          fromBlocks (0 : Matrix n n ℝ) 0 0 (1 : Matrix m m ℝ) := by
      simp only [blockArrowheadGram, blockArrowheadMatrix, blockScaleDiag,
        Real.sqrt_zero, div_zero, zero_smul, conjTranspose_eq_transpose_of_trivial,
        fromBlocks_transpose, transpose_zero, transpose_one, fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul]
    rw [hgram0]
    exact posSemidef_conjTranspose_mul_self _
  · obtain ⟨hS, hsq⟩ := blockArrowheadGram_eq_sq hNpos B
    have hpos := posSemidef_conjTranspose_mul_self
      (fromBlocks (1 : Matrix n n ℝ) (Real.sqrt N • B) (Real.sqrt N • Bᵀ) (1 : Matrix m m ℝ))
    simpa only [conjTranspose_eq_transpose_of_trivial, hS.isSymm.eq, ← hsq] using hpos

end Definitions

/-! ### 2. $\theta$-block-arrowhead coupling predicate and spectral lower-bound function -/

section PredicateAndScalar

/-- A matrix `B : Matrix n m ℝ` defines a $\theta$-block-arrowhead coupling with weight `N` if
`0 ≤ θ ≤ 1`, `0 < N`, and `N • (B * Bᵀ) ≤ (1 - θ) • 1` in the Loewner order. -/
@[expose]
def IsThetaBlockArrowhead {n m : Type*} [Fintype m] [DecidableEq n]
    (θ N : ℝ) (B : Matrix n m ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ 1 ∧ 0 < N ∧ (((1 - θ) • (1 : Matrix n n ℝ)) - N • (B * Bᵀ)).PosSemidef

/-- Characterization of `PaperLib.Matrix.IsThetaBlockArrowhead`. -/
theorem isThetaBlockArrowhead_iff {n m : Type*} [Fintype m] [DecidableEq n]
    {θ N : ℝ} {B : Matrix n m ℝ} :
    IsThetaBlockArrowhead θ N B ↔
      0 ≤ θ ∧ θ ≤ 1 ∧ 0 < N ∧
        (((1 - θ) • (1 : Matrix n n ℝ)) - N • (B * Bᵀ)).PosSemidef := Iff.rfl

/-- Lower bound `0 ≤ θ` extracted from `PaperLib.Matrix.IsThetaBlockArrowhead`. -/
theorem IsThetaBlockArrowhead.nonneg {n m : Type*} [Fintype m] [DecidableEq n]
    {θ N : ℝ} {B : Matrix n m ℝ} (hB : IsThetaBlockArrowhead θ N B) : 0 ≤ θ :=
  hB.1

/-- Upper bound `θ ≤ 1` extracted from `PaperLib.Matrix.IsThetaBlockArrowhead`. -/
theorem IsThetaBlockArrowhead.le_one {n m : Type*} [Fintype m] [DecidableEq n]
    {θ N : ℝ} {B : Matrix n m ℝ} (hB : IsThetaBlockArrowhead θ N B) : θ ≤ 1 :=
  hB.2.1

/-- Positivity `0 < N` of the coupling weight in `PaperLib.Matrix.IsThetaBlockArrowhead`. -/
theorem IsThetaBlockArrowhead.weight_pos {n m : Type*} [Fintype m] [DecidableEq n]
    {θ N : ℝ} {B : Matrix n m ℝ} (hB : IsThetaBlockArrowhead θ N B) : 0 < N :=
  hB.2.2.1

/-- Loewner spectral heterogeneity bound `((1 - θ) • 1 - N • (B * Bᵀ)).PosSemidef` extracted
from `PaperLib.Matrix.IsThetaBlockArrowhead`. -/
theorem IsThetaBlockArrowhead.posSemidef {n m : Type*} [Fintype m] [DecidableEq n]
    {θ N : ℝ} {B : Matrix n m ℝ} (hB : IsThetaBlockArrowhead θ N B) :
    (((1 - θ) • (1 : Matrix n n ℝ)) - N • (B * Bᵀ)).PosSemidef :=
  hB.2.2.2

/-- The zero coupling matrix satisfies `PaperLib.Matrix.IsThetaBlockArrowhead` for every
`θ ∈ [0, 1]` and `N > 0`. -/
theorem isThetaBlockArrowhead_zero {n m : Type*} [Fintype m] [DecidableEq n]
    {θ N : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hN : 0 < N) :
    IsThetaBlockArrowhead θ N (0 : Matrix n m ℝ) := by
  refine ⟨hθ0, hθ1, hN, ?_⟩
  rw [Matrix.zero_mul, smul_zero, sub_zero]
  exact PosSemidef.one.smul (sub_nonneg.mpr hθ1)

/-- Spectral lower bound function `ℓ(θ) = (1 - √(1 - θ)) ^ 2`. -/
@[expose]
noncomputable def thetaArrowheadLowerBound (θ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - θ)) ^ 2

/-- `PaperLib.Matrix.thetaArrowheadLowerBound θ` is always nonnegative. -/
theorem thetaArrowheadLowerBound_nonneg (θ : ℝ) : 0 ≤ thetaArrowheadLowerBound θ :=
  sq_nonneg _

/-- Evaluation of `PaperLib.Matrix.thetaArrowheadLowerBound` at `0`. -/
@[simp]
theorem thetaArrowheadLowerBound_zero : thetaArrowheadLowerBound 0 = 0 := by
  simp [thetaArrowheadLowerBound]

/-- Evaluation of `PaperLib.Matrix.thetaArrowheadLowerBound` at `1`. -/
@[simp]
theorem thetaArrowheadLowerBound_one : thetaArrowheadLowerBound 1 = 1 := by
  simp [thetaArrowheadLowerBound]

/-- Rationalized form of `PaperLib.Matrix.thetaArrowheadLowerBound`:
for `θ ≤ 1`, `(1 - √(1 - θ)) ^ 2 = θ ^ 2 / (2 - θ + √((2 - θ) ^ 2 - θ ^ 2))`. -/
theorem thetaArrowheadLowerBound_eq_div {θ : ℝ} (hθ1 : θ ≤ 1) :
    thetaArrowheadLowerBound θ =
      θ ^ 2 / (2 - θ + Real.sqrt ((2 - θ) ^ 2 - θ ^ 2)) := by
  dsimp only [thetaArrowheadLowerBound]
  set s : ℝ := Real.sqrt (1 - θ)
  have hs2 : s ^ 2 = 1 - θ := Real.sq_sqrt (sub_nonneg.mpr hθ1)
  have hdisc : (2 - θ) ^ 2 - θ ^ 2 = (2 * s) ^ 2 := by
    calc (2 - θ) ^ 2 - θ ^ 2 = 4 * (1 - θ) := by ring
      _ = 4 * s ^ 2 := by rw [hs2]
      _ = (2 * s) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
  have hnum : θ ^ 2 = (1 - s) ^ 2 * (1 + s) ^ 2 := by
    have htheta : θ = (1 - s) * (1 + s) := by linarith
    rw [htheta]
    ring
  have hden : 2 - θ + 2 * s = (1 + s) ^ 2 := by linarith
  have h1ps : 1 + s ≠ 0 := by positivity
  rw [hnum, hden]
  field_simp [h1ps]

end PredicateAndScalar

/-! ### 3. Minimum-eigenvalue lower bound and operator-norm upper bound -/

section SpectralAndNormBounds

private lemma inner_toEuclideanLin_fromBlocks {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (M₁₁ : Matrix n n ℝ) (M₁₂ : Matrix n m ℝ) (M₂₁ : Matrix m n ℝ) (M₂₂ : Matrix m m ℝ)
    (v : EuclideanSpace ℝ (n ⊕ m)) :
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
    let y : EuclideanSpace ℝ m := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
    ⟪v, (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin v⟫_ℝ =
      ⟪x, M₁₁.toEuclideanLin x⟫_ℝ + ⟪x, M₁₂.toEuclideanLin y⟫_ℝ +
        ⟪y, M₂₁.toEuclideanLin x⟫_ℝ + ⟪y, M₂₂.toEuclideanLin y⟫_ℝ := by
  intro x y
  dsimp only [x, y]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Fintype.sum_sum_type, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact (add_assoc _ _ _).symm

private lemma norm_sq_sum_type {n m : Type*} [Fintype n] [Fintype m]
    (v : EuclideanSpace ℝ (n ⊕ m)) :
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
    let y : EuclideanSpace ℝ m := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
    ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  intro x y
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]
  rfl

private lemma inner_transpose_mulVec_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪x, B.toEuclideanLin y⟫_ℝ = ⟪WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp), y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_blockArrowheadGram_eq_norm_sq_sqrt {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {N : ℝ} (hN : 0 < N) (B : Matrix n m ℝ)
    (v : EuclideanSpace ℝ (n ⊕ m)) :
    ⟪v, (blockArrowheadGram N B).toEuclideanLin v⟫_ℝ =
      ‖(blockArrowheadSqrt N B).toEuclideanLin v‖ ^ 2 := by
  obtain ⟨_, hsq⟩ := blockArrowheadGram_eq_sq hN B
  have hS : (blockArrowheadSqrt N B).IsHermitian := isHermitian_blockArrowheadSqrt N B
  have hS_eq :
      fromBlocks (1 : Matrix n n ℝ) (Real.sqrt N • B) (Real.sqrt N • Bᵀ) (1 : Matrix m m ℝ) =
        blockArrowheadSqrt N B := rfl
  have hmul : ((blockArrowheadSqrt N B) * (blockArrowheadSqrt N B)).toEuclideanLin v =
      (blockArrowheadSqrt N B).toEuclideanLin ((blockArrowheadSqrt N B).toEuclideanLin v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hsq, hS_eq, hmul,
    inner_transpose_mulVec_eq (blockArrowheadSqrt N B) v
      ((blockArrowheadSqrt N B).toEuclideanLin v),
    hS.isSymm.eq, ← real_inner_self_eq_norm_sq]
  rfl

/-- Quadratic form bound `N * ‖Bᵀ x‖ ^ 2 ≤ (1 - θ) * ‖x‖ ^ 2` for a $\theta$-block-arrowhead
coupling `B`. -/
theorem IsThetaBlockArrowhead.norm_mulVec_transpose_sq_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {θ N : ℝ} {B : Matrix n m ℝ}
    (hB : IsThetaBlockArrowhead θ N B) (x : EuclideanSpace ℝ n) :
    N * ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2 ≤ (1 - θ) * ‖x‖ ^ 2 := by
  have hpsd := hB.posSemidef
  have hquad : 0 ≤ x.ofLp ⬝ᵥ (((1 - θ) • (1 : Matrix n n ℝ) - N • (B * Bᵀ)) *ᵥ x.ofLp) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x.ofLp
  have h1 : x.ofLp ⬝ᵥ (((1 - θ) • (1 : Matrix n n ℝ)) *ᵥ x.ofLp) = (1 - θ) * ‖x‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, dotProduct, ← sq]
  have h2 : x.ofLp ⬝ᵥ ((N • (B * Bᵀ)) *ᵥ x.ofLp) =
      N * ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, dotProduct, ← sq]
  rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2] at hquad
  linarith

/-- Transpose norm bound `‖Bᵀ x‖ ^ 2 ≤ N⁻¹ * ‖x‖ ^ 2` for a $\theta$-block-arrowhead coupling
`B`. -/
theorem IsThetaBlockArrowhead.norm_mulVec_transpose_sq_le_inv {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] {θ N : ℝ} {B : Matrix n m ℝ}
    (hB : IsThetaBlockArrowhead θ N B) (x : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2 ≤ N⁻¹ * ‖x‖ ^ 2 := by
  have hN : 0 < N := hB.weight_pos
  have h1 := hB.norm_mulVec_transpose_sq_le x
  have h1theta : 1 - θ ≤ 1 := by linarith [hB.nonneg]
  have h2 : N * ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    h1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1theta (sq_nonneg _))
  calc ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2
      = N⁻¹ * (N * ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2) := by field_simp [hN.ne']
    _ ≤ N⁻¹ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hN.le)

/-- Primal norm bound `‖B y‖ ^ 2 ≤ N⁻¹ * ‖y‖ ^ 2` for a $\theta$-block-arrowhead coupling `B`. -/
theorem IsThetaBlockArrowhead.norm_mulVec_sq_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {θ N : ℝ} {B : Matrix n m ℝ}
    (hB : IsThetaBlockArrowhead θ N B) (y : EuclideanSpace ℝ m) :
    ‖WithLp.toLp 2 (B *ᵥ y.ofLp)‖ ^ 2 ≤ N⁻¹ * ‖y‖ ^ 2 := by
  classical
  let z : EuclideanSpace ℝ n := WithLp.toLp 2 (B *ᵥ y.ofLp)
  have hz_sq : ‖z‖ ^ 2 = ⟪WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp), y⟫_ℝ := by
    have hself : ‖z‖ ^ 2 = ⟪z, B.toEuclideanLin y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      rfl
    rw [hself, inner_transpose_mulVec_eq B z y]
  have hBt_le : ‖WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)‖ ^ 2 ≤ N⁻¹ * ‖z‖ ^ 2 :=
    hB.norm_mulVec_transpose_sq_le_inv z
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
  · rw [← hz0]
    norm_num
    have hN : 0 < N := hB.weight_pos
    positivity
  · have hcs : ‖z‖ ^ 2 ≤ ‖WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)‖ * ‖y‖ :=
      hz_sq ▸ real_inner_le_norm _ _
    have hsq : ‖z‖ ^ 4 ≤ ‖WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)‖ ^ 2 * ‖y‖ ^ 2 := by
      have h := pow_le_pow_left₀ (sq_nonneg ‖z‖) hcs 2
      simpa only [mul_pow, ← pow_mul] using h
    have hz2pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzpos
    refine le_of_mul_le_mul_left ?_ hz2pos
    calc ‖z‖ ^ 2 * ‖z‖ ^ 2 = ‖z‖ ^ 4 := by ring
      _ ≤ ‖WithLp.toLp 2 (Bᵀ *ᵥ z.ofLp)‖ ^ 2 * ‖y‖ ^ 2 := hsq
      _ ≤ (N⁻¹ * ‖z‖ ^ 2) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hBt_le (sq_nonneg _)
      _ = ‖z‖ ^ 2 * (N⁻¹ * ‖y‖ ^ 2) := by ring

private lemma inner_blockArrowheadSqrt_ge {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {θ N : ℝ} {B : Matrix n m ℝ}
    (hB : IsThetaBlockArrowhead θ N B) (v : EuclideanSpace ℝ (n ⊕ m)) :
    (1 - Real.sqrt (1 - θ)) * ‖v‖ ^ 2 ≤
      ⟪v, (blockArrowheadSqrt N B).toEuclideanLin v⟫_ℝ := by
  have hθ1 : θ ≤ 1 := hB.le_one
  have hN : 0 < N := hB.weight_pos
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
  let y : EuclideanSpace ℝ m := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
  let w : EuclideanSpace ℝ m := WithLp.toLp 2 ((Real.sqrt N • Bᵀ) *ᵥ x.ofLp)
  have hnorm_v : ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := norm_sq_sum_type v
  -- Step 1: Bound `‖w‖ ≤ √(1 - θ) * ‖x‖` via the Loewner heterogeneity hypothesis.
  have hw_norm_sq : ‖w‖ ^ 2 = N * ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2 := by
    have hw_eq : w = Real.sqrt N • WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp) := by
      ext j
      simp [w, Matrix.smul_mulVec]
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hN.le]
  have hw_le : ‖w‖ ≤ Real.sqrt (1 - θ) * ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [hw_norm_sq, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hθ1)]
    exact hB.norm_mulVec_transpose_sq_le x
  have hcs : |⟪w, y⟫_ℝ| ≤ Real.sqrt (1 - θ) * ‖x‖ * ‖y‖ :=
    (abs_real_inner_le_norm w y).trans (mul_le_mul_of_nonneg_right hw_le (norm_nonneg y))
  -- Step 2: Expand `⟪v, S v⟫` blockwise and apply Cauchy–Schwarz + AM-GM.
  have hinner_eq : ⟪v, (blockArrowheadSqrt N B).toEuclideanLin v⟫_ℝ =
      ‖x‖ ^ 2 + 2 * ⟪w, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [blockArrowheadSqrt, inner_toEuclideanLin_fromBlocks]
    have hx1 : ⟪x, (1 : Matrix n n ℝ).toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 := by simp [sq]
    have hy1 : ⟪y, (1 : Matrix m m ℝ).toEuclideanLin y⟫_ℝ = ‖y‖ ^ 2 := by simp [sq]
    have hxy : ⟪x, (Real.sqrt N • B).toEuclideanLin y⟫_ℝ = ⟪w, y⟫_ℝ := by
      rw [inner_transpose_mulVec_eq (Real.sqrt N • B) x y, transpose_smul]
    have hyx : ⟪y, (Real.sqrt N • Bᵀ).toEuclideanLin x⟫_ℝ = ⟪w, y⟫_ℝ := by
      rw [real_inner_comm]
      rfl
    rw [hx1, hy1, hxy, hyx]
    ring
  have habs_wy : -⟪w, y⟫_ℝ ≤ Real.sqrt (1 - θ) * ‖x‖ * ‖y‖ :=
    (neg_le_abs _).trans hcs
  have h2xy : 2 * ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := two_mul_le_add_sq ‖x‖ ‖y‖
  have hmul_2xy : 2 * Real.sqrt (1 - θ) * ‖x‖ * ‖y‖ ≤
      Real.sqrt (1 - θ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    calc 2 * Real.sqrt (1 - θ) * ‖x‖ * ‖y‖
        = Real.sqrt (1 - θ) * (2 * ‖x‖ * ‖y‖) := by ring
      _ ≤ Real.sqrt (1 - θ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2xy (Real.sqrt_nonneg _)
  rw [hnorm_v, hinner_eq]
  nlinarith

/-- **Rayleigh quotient lower bound for $\theta$-block-arrowhead Gram matrices**:
for any $\theta$-block-arrowhead coupling `B` with weight `N` and any vector `v`,
`ℓ(θ) * ‖v‖ ^ 2 ≤ ⟪v, Q(N, B) v⟫_ℝ`. -/
theorem thetaArrowheadLowerBound_mul_norm_sq_le_inner_blockArrowheadGram
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {θ N : ℝ} {B : Matrix n m ℝ} (hB : IsThetaBlockArrowhead θ N B)
    (v : EuclideanSpace ℝ (n ⊕ m)) :
    thetaArrowheadLowerBound θ * ‖v‖ ^ 2 ≤
      ⟪v, (blockArrowheadGram N B).toEuclideanLin v⟫_ℝ := by
  have hθ0 : 0 ≤ θ := hB.nonneg
  have hN : 0 < N := hB.weight_pos
  have hgram_norm : ⟪v, (blockArrowheadGram N B).toEuclideanLin v⟫_ℝ =
      ‖(blockArrowheadSqrt N B).toEuclideanLin v‖ ^ 2 :=
    inner_blockArrowheadGram_eq_norm_sq_sqrt hN B v
  have hS_lower :
      (1 - Real.sqrt (1 - θ)) * ‖v‖ ^ 2 ≤
        ‖v‖ * ‖(blockArrowheadSqrt N B).toEuclideanLin v‖ :=
    (inner_blockArrowheadSqrt_ge hB v).trans (real_inner_le_norm v _)
  have hcoeff_nonneg : 0 ≤ 1 - Real.sqrt (1 - θ) := by
    have hsqrt_le : Real.sqrt (1 - θ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
    linarith
  have hsq_ineq : (1 - Real.sqrt (1 - θ)) ^ 2 * ‖v‖ ^ 4 ≤
      ‖v‖ ^ 2 * ‖(blockArrowheadSqrt N B).toEuclideanLin v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hcoeff_nonneg (sq_nonneg ‖v‖)) hS_lower 2
    simpa only [mul_pow, ← pow_mul] using h
  rw [hgram_norm]
  dsimp only [thetaArrowheadLowerBound]
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
  · simp [← hv0]
  · have hv2pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvpos
    refine le_of_mul_le_mul_left ?_ hv2pos
    calc ‖v‖ ^ 2 * ((1 - Real.sqrt (1 - θ)) ^ 2 * ‖v‖ ^ 2)
        = (1 - Real.sqrt (1 - θ)) ^ 2 * ‖v‖ ^ 4 := by ring
      _ ≤ ‖v‖ ^ 2 * ‖(blockArrowheadSqrt N B).toEuclideanLin v‖ ^ 2 := hsq_ineq

/-- **Minimum eigenvalue lower bound for $\theta$-block-arrowhead Gram matrices**:
on a nonempty sum type `n ⊕ m`, `λ_min(Q(N, B)) ≥ ℓ(θ)`. -/
theorem thetaArrowheadLowerBound_le_eigenvalues₀_last_blockArrowheadGram
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty (n ⊕ m)]
    {θ N : ℝ} {B : Matrix n m ℝ} (hB : IsThetaBlockArrowhead θ N B) :
    thetaArrowheadLowerBound θ ≤
      (isHermitian_blockArrowheadGram N B).eigenvalues₀
        ⟨Fintype.card (n ⊕ m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set hQ := isHermitian_blockArrowheadGram N B
  set hT := isSymmetric_toEuclideanLin_iff.mpr hQ
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Fin (Fintype.card (n ⊕ m)) :=
    ⟨Fintype.card (n ⊕ m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hv_norm : ‖b idx‖ = 1 := b.orthonormal.1 idx
  have heig : ⟪b idx, (blockArrowheadGram N B).toEuclideanLin (b idx)⟫_ℝ = hQ.eigenvalues₀ idx := by
    have hv_apply : (blockArrowheadGram N B).toEuclideanLin (b idx) = hQ.eigenvalues₀ idx • b idx :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    rw [hv_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hray := thetaArrowheadLowerBound_mul_norm_sq_le_inner_blockArrowheadGram hB (b idx)
  simpa only [hv_norm, one_pow, mul_one, heig] using hray

/-- Rationalized minimum eigenvalue lower bound for $\theta$-block-arrowhead Gram matrices:
`θ ^ 2 / (2 - θ + √((2 - θ) ^ 2 - θ ^ 2)) ≤ λ_min(Q(N, B))`. -/
theorem div_le_eigenvalues₀_last_blockArrowheadGram
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty (n ⊕ m)]
    {θ N : ℝ} {B : Matrix n m ℝ} (hB : IsThetaBlockArrowhead θ N B) :
    θ ^ 2 / (2 - θ + Real.sqrt ((2 - θ) ^ 2 - θ ^ 2)) ≤
      (isHermitian_blockArrowheadGram N B).eigenvalues₀
        ⟨Fintype.card (n ⊕ m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← thetaArrowheadLowerBound_eq_div hB.le_one]
  exact thetaArrowheadLowerBound_le_eigenvalues₀_last_blockArrowheadGram hB

private lemma euclideanSpace_norm_add_sq_le {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- General quadratic Euclidean norm bound for $\theta$-block-arrowhead matrices:
for any $\theta$-block-arrowhead coupling `B` with weight `N > 0` and any vector `v`,
`‖A(N, B) v‖ ^ 2 ≤ 2 * max (N + 1) (1 + N⁻¹) * ‖v‖ ^ 2`. -/
theorem norm_toEuclideanLin_blockArrowheadMatrix_sq_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {θ N : ℝ} {B : Matrix n m ℝ}
    (hB : IsThetaBlockArrowhead θ N B) (v : EuclideanSpace ℝ (n ⊕ m)) :
    ‖(blockArrowheadMatrix N B).toEuclideanLin v‖ ^ 2 ≤
      2 * max (N + 1) (1 + N⁻¹) * ‖v‖ ^ 2 := by
  have hN : 0 < N := hB.weight_pos
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
  let y : EuclideanSpace ℝ m := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
  have hv_sq : ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := norm_sq_sum_type v
  have hBy : ‖WithLp.toLp 2 (B *ᵥ y.ofLp)‖ ^ 2 ≤ N⁻¹ * ‖y‖ ^ 2 := hB.norm_mulVec_sq_le y
  have hBtx : ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2 ≤ N⁻¹ * ‖x‖ ^ 2 :=
    hB.norm_mulVec_transpose_sq_le_inv x
  let u₁ : EuclideanSpace ℝ n := x + WithLp.toLp 2 (B *ᵥ y.ofLp)
  let u₂ : EuclideanSpace ℝ m := N • WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp) + y
  have hsplit : ‖(blockArrowheadMatrix N B).toEuclideanLin v‖ ^ 2 =
      ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    simp only [Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Fintype.sum_sum_type]
    dsimp only [u₁, u₂, x, y]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
    · simp [blockArrowheadMatrix, Matrix.fromBlocks_mulVec]
    · simp [blockArrowheadMatrix, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec]
  have hu₁_sq : ‖u₁‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖WithLp.toLp 2 (B *ᵥ y.ofLp)‖ ^ 2) :=
    euclideanSpace_norm_add_sq_le _ _
  have hu₂_sq : ‖u₂‖ ^ 2 ≤ 2 * (‖N • WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2 + ‖y‖ ^ 2) :=
    euclideanSpace_norm_add_sq_le _ _
  have hNu : ‖N • WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2 ≤ N * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hN.le, mul_pow]
    calc N ^ 2 * ‖WithLp.toLp 2 (Bᵀ *ᵥ x.ofLp)‖ ^ 2
        ≤ N ^ 2 * (N⁻¹ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hBtx (sq_nonneg N)
      _ = N * ‖x‖ ^ 2 := by field_simp [hN.ne']
  have hmax_left : (N + 1) * ‖x‖ ^ 2 ≤ max (N + 1) (1 + N⁻¹) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hmax_right : (1 + N⁻¹) * ‖y‖ ^ 2 ≤ max (N + 1) (1 + N⁻¹) * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  rw [hsplit, hv_sq]
  nlinarith

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- **Euclidean operator-norm upper bound for $\theta$-block-arrowhead matrices**:
for any $\theta$-block-arrowhead coupling `B` with weight `N ≥ 1`,
`‖blockArrowheadMatrix N B‖ ≤ √(2 * (N + 1))`. -/
theorem l2_opNorm_blockArrowheadMatrix_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {θ N : ℝ} {B : Matrix n m ℝ}
    (hB : IsThetaBlockArrowhead θ N B) (hN1 : 1 ≤ N) :
    ‖blockArrowheadMatrix N B‖ ≤ Real.sqrt (2 * (N + 1)) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  have hinv_le1 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hmax_eq : max (N + 1) (1 + N⁻¹) = N + 1 := max_eq_left (by linarith)
  have hAv_sq : ‖(blockArrowheadMatrix N B).toEuclideanLin v‖ ^ 2 ≤
      2 * (N + 1) * ‖v‖ ^ 2 := by
    simpa only [hmax_eq] using norm_toEuclideanLin_blockArrowheadMatrix_sq_le hB v
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hAv_sq

end OpNorm

end SpectralAndNormBounds

/-! ### 4. Private non-vacuity and sharpness witness on `Fin 1 ⊕ Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete non-vacuity and sharpness witness on `Fin 1 ⊕ Fin 2`:
with `N = 2` and `θ = 1 / 2`, `B = [[1 / 2, 0]]` satisfies `IsThetaBlockArrowhead (1 / 2) 2 B`,
attains the exact eigenvalue lower bound `ℓ(1 / 2) = (1 - √(1 / 2)) ^ 2` at
`v = (1 / √2, -1 / √2, 0)` (hence `λ_min(Q(2, B)) = ℓ(1 / 2)`), and satisfies `‖A(2, B)‖ ≤ √6`,
whereas `B' = [[1, 0]]` violates `IsThetaBlockArrowhead (1 / 2) 2 B'`, which requires
`N • (B' * B'ᵀ) ≤ (1 - θ) • 1`. -/
private theorem blockArrowhead_witness_fin1_fin2 :
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 / 2 else 0
    let B' : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 1 / Real.sqrt 2)
        (fun j ↦ if j = 0 then -1 / Real.sqrt 2 else 0))
    IsThetaBlockArrowhead (1 / 2) 2 B ∧
      ‖v‖ = 1 ∧
      ⟪v, (blockArrowheadGram 2 B).toEuclideanLin v⟫_ℝ = thetaArrowheadLowerBound (1 / 2) ∧
      (isHermitian_blockArrowheadGram 2 B).eigenvalues₀ ⟨2, by decide⟩ =
        thetaArrowheadLowerBound (1 / 2) ∧
      ‖blockArrowheadMatrix 2 B‖ ≤ Real.sqrt 6 ∧
      ¬ IsThetaBlockArrowhead (1 / 2) 2 B' := by
  intro B B' v
  -- Step 1: Verify the `θ = 1/2, N = 2` coupling hypothesis on `B` and unit norm of `v`.
  have hB : IsThetaBlockArrowhead (1 / 2) 2 B := by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    have hzero : (((1 - (1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
        (2 : ℝ) • (B * Bᵀ)) = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [B, Matrix.mul_apply]
      norm_num
    rw [hzero]
    exact PosSemidef.zero
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
    simp only [v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl,
      Fin.sum_univ_two, Sum.elim_inr, Fin.isValue, ↓reduceIte, one_ne_zero, div_pow, one_pow,
      neg_div, neg_sq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  -- Step 2: Show `v` is an eigenvector of `S` attaining Rayleigh quotient `ℓ(1/2)`.
  have hray_att :
      ⟪v, (blockArrowheadGram 2 B).toEuclideanLin v⟫_ℝ = thetaArrowheadLowerBound (1 / 2) := by
    set S := blockArrowheadSqrt 2 B
    have hSv : S.toEuclideanLin v = (1 - 1 / Real.sqrt 2) • v := by
      ext x
      rcases x with i | j
      · fin_cases i
        change (S *ᵥ v.ofLp) (Sum.inl 0) = (1 - 1 / Real.sqrt 2) * v.ofLp (Sum.inl 0)
        simp [S, blockArrowheadSqrt, v, B, Matrix.mulVec, dotProduct]
        field_simp
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · fin_cases j
        · change (S *ᵥ v.ofLp) (Sum.inr 0) = (1 - 1 / Real.sqrt 2) * v.ofLp (Sum.inr 0)
          simp [S, blockArrowheadSqrt, v, B, Matrix.mulVec, dotProduct]
          field_simp
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        · change (S *ᵥ v.ofLp) (Sum.inr 1) = (1 - 1 / Real.sqrt 2) * v.ofLp (Sum.inr 1)
          simp [S, blockArrowheadSqrt, v, B, Matrix.mulVec, dotProduct]
    have hgram : ⟪v, (blockArrowheadGram 2 B).toEuclideanLin v⟫_ℝ = ‖S.toEuclideanLin v‖ ^ 2 :=
      inner_blockArrowheadGram_eq_norm_sq_sqrt (by norm_num : (0 : ℝ) < 2) B v
    have hsq_half : Real.sqrt (1 - (1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
      rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, one_div]
    dsimp only [thetaArrowheadLowerBound]
    rw [hgram, hSv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv_norm_sq, mul_one, hsq_half]
  -- Step 3: Conclude `λ_min(Q(2, B)) = ℓ(1/2)`, `‖A(2, B)‖ ≤ √6`, and failure on `B'`.
  have heig_ge : thetaArrowheadLowerBound (1 / 2) ≤
      (isHermitian_blockArrowheadGram 2 B).eigenvalues₀ ⟨2, by decide⟩ := by
    simpa using thetaArrowheadLowerBound_le_eigenvalues₀_last_blockArrowheadGram hB
  have heig_le :
      (isHermitian_blockArrowheadGram 2 B).eigenvalues₀ ⟨2, by decide⟩ ≤
        thetaArrowheadLowerBound (1 / 2) := by
    have hray :=
      (isHermitian_blockArrowheadGram 2 B).eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
    simpa only [Fintype.card_sum, Fintype.card_fin, hv_norm_sq, mul_one, hray_att] using hray
  have heig :
      (isHermitian_blockArrowheadGram 2 B).eigenvalues₀ ⟨2, by decide⟩ =
        thetaArrowheadLowerBound (1 / 2) :=
    le_antisymm heig_le heig_ge
  have hop : ‖blockArrowheadMatrix 2 B‖ ≤ Real.sqrt 6 := by
    simpa [show (2 : ℝ) * (2 + 1) = 6 by norm_num] using
      l2_opNorm_blockArrowheadMatrix_le hB (by norm_num)
  have hnot : ¬ IsThetaBlockArrowhead (1 / 2) 2 B' := by
    rintro ⟨_, _, _, hpsd⟩
    let u : Fin 1 → ℝ := fun _ ↦ 1
    have h0 : 0 ≤ u ⬝ᵥ
        ((((1 - (1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
          (2 : ℝ) • (B' * B'ᵀ)) *ᵥ u) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg u
    have hval : u ⬝ᵥ
        ((((1 - (1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
          (2 : ℝ) • (B' * B'ᵀ)) *ᵥ u) = -3 / 2 := by
      simp only [u, B', dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply]
      norm_num
    linarith
  exact ⟨hB, hv_norm, hray_att, heig, hop, hnot⟩

end Witnesses

end PaperLib.Matrix
