/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Bristol's Relative Gain Array: Algebraic Properties, Schur Gain Ratios, and `Fin 2` Formulas

This module develops Bristol's relative gain array (RGA)
$\Lambda(A) := A \odot (A^{-1})^{\mathsf{T}}$ for square matrices over commutative rings and fields,
reusing `Matrix.hadamard` (`Mathlib.LinearAlgebra.Matrix.Hadamard`) and
`Matrix.inv_inv_apply_self_eq_sub` (`TauCeti.LinearAlgebra.Matrix.SchurComplement`):

1. **Definition and evaluation API**: `PaperLib.Matrix.relativeGainArray` and
   `PaperLib.Matrix.relativeGainArray_apply`.
2. **Algebraic normalization and invariance properties**: row and column sums equal to `1` when
   `IsUnit A.det` (`PaperLib.Matrix.sum_row_relativeGainArray`,
   `PaperLib.Matrix.sum_col_relativeGainArray`), identity and nonsingular diagonal matrices
   (`PaperLib.Matrix.relativeGainArray_one`, `PaperLib.Matrix.relativeGainArray_diagonal`),
   transpose compatibility (`PaperLib.Matrix.relativeGainArray_transpose`), bijection reindexing
   and permutation-matrix equivariance (`PaperLib.Matrix.relativeGainArray_submatrix_equiv`,
   `PaperLib.Matrix.relativeGainArray_reindex`, `PaperLib.Matrix.relativeGainArray_permMatrix_mul`,
   `PaperLib.Matrix.relativeGainArray_mul_permMatrix`,
   `PaperLib.Matrix.relativeGainArray_permMatrix_mul_permMatrix`,
   `PaperLib.Matrix.relativeGainArray_mul_permMatrix_inv_diag`), and left/right nonsingular
   diagonal scaling invariance (`PaperLib.Matrix.relativeGainArray_diagonal_mul`,
   `PaperLib.Matrix.relativeGainArray_mul_diagonal`,
   `PaperLib.Matrix.relativeGainArray_diagonal_mul_diagonal`).
3. **Open-loop vs. closed-loop Schur-complement gain ratio over a field**:
   `PaperLib.Matrix.inv_apply_self_ne_zero`, `PaperLib.Matrix.schurComplement_ne_zero`,
   `PaperLib.Matrix.relativeGainArray_diag_mul_schurComplement`, and
   `PaperLib.Matrix.relativeGainArray_diag_eq_div_schurComplement`.
4. **Explicit `Fin 2` RGA formulas, sign criteria, and realizability**:
   `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero_eq_one_one`,
   `PaperLib.Matrix.relativeGainArray_fin_two_zero_one_eq_one_zero`,
   `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero`,
   `PaperLib.Matrix.relativeGainArray_fin_two_one_one`,
   `PaperLib.Matrix.relativeGainArray_fin_two_zero_one`,
   `PaperLib.Matrix.relativeGainArray_fin_two_one_zero`,
   `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero_add_zero_one`, ordered-field sign criteria
   (`PaperLib.Matrix.relativeGainArray_fin_two_zero_zero_pos_iff`,
   `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero_neg_iff`), and real positive-diagonal
   realizability (`PaperLib.Matrix.exists_fin_two_diag_pos_relativeGainArray_pos_and_neg`).

## Main declarations

- `PaperLib.Matrix.relativeGainArray`, `PaperLib.Matrix.relativeGainArray_apply`.
- `PaperLib.Matrix.sum_row_relativeGainArray`, `PaperLib.Matrix.sum_col_relativeGainArray`,
  `PaperLib.Matrix.relativeGainArray_one`, `PaperLib.Matrix.relativeGainArray_transpose`,
  `PaperLib.Matrix.relativeGainArray_diagonal`,
  `PaperLib.Matrix.relativeGainArray_submatrix_equiv`, `PaperLib.Matrix.relativeGainArray_reindex`,
  `PaperLib.Matrix.relativeGainArray_permMatrix_mul`,
  `PaperLib.Matrix.relativeGainArray_mul_permMatrix`,
  `PaperLib.Matrix.relativeGainArray_permMatrix_mul_permMatrix`,
  `PaperLib.Matrix.relativeGainArray_mul_permMatrix_inv_diag`,
  `PaperLib.Matrix.relativeGainArray_diagonal_mul`,
  `PaperLib.Matrix.relativeGainArray_mul_diagonal`,
  `PaperLib.Matrix.relativeGainArray_diagonal_mul_diagonal`.
- `PaperLib.Matrix.inv_apply_self_ne_zero`, `PaperLib.Matrix.schurComplement_ne_zero`,
  `PaperLib.Matrix.relativeGainArray_diag_mul_schurComplement`,
  `PaperLib.Matrix.relativeGainArray_diag_eq_div_schurComplement`.
- `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero_eq_one_one`,
  `PaperLib.Matrix.relativeGainArray_fin_two_zero_one_eq_one_zero`,
  `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero`,
  `PaperLib.Matrix.relativeGainArray_fin_two_one_one`,
  `PaperLib.Matrix.relativeGainArray_fin_two_zero_one`,
  `PaperLib.Matrix.relativeGainArray_fin_two_one_zero`,
  `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero_add_zero_one`,
  `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero_pos_iff`,
  `PaperLib.Matrix.relativeGainArray_fin_two_zero_zero_neg_iff`,
  `PaperLib.Matrix.exists_fin_two_diag_pos_relativeGainArray_pos_and_neg`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press (1985),
  `doi:10.1017/cbo9780511810817`.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  `doi:10.1017/cbo9780511840371`.
- C. R. Johnson and H. M. Shapiro, *Mathematical Aspects of the Relative Gain Array*, SIAM J.
  Algebraic Discrete Methods **7** (1986), 627–644, `doi:10.1137/0607069`.
- Y. Chu, G. Wang, and X. Zhang, *Schur convexity and Hadamard's inequality*, Math. Inequal. Appl.
  **13** (2010), 725–731, `doi:10.7153/mia-13-51`.
-/

public section

open scoped Matrix
open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Definition and Entrywise Evaluation -/

section Definition

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Bristol's **relative gain array** (RGA) $\Lambda(A) = A \odot (A^{-1})^{\mathsf{T}}$ of a
square matrix `A` over a commutative ring `R`. -/
@[expose] noncomputable def relativeGainArray (A : Matrix n n R) : Matrix n n R :=
  A.hadamard A⁻¹ᵀ

/-- Entrywise formula for `PaperLib.Matrix.relativeGainArray`. -/
@[simp, grind =]
lemma relativeGainArray_apply (A : Matrix n n R) (i j : n) :
    relativeGainArray A i j = A i j * A⁻¹ j i := rfl

end Definition

/-! ### 2. Normalization, Scaling Invariance, Transpose, and Permutation Equivariance -/

section AlgebraicProperties

variable {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Every row sum of the relative gain array of an invertible matrix (`IsUnit A.det`) equals
`1`. -/
theorem sum_row_relativeGainArray {A : Matrix n n R} (hA : IsUnit A.det) (i : n) :
    ∑ j : n, relativeGainArray A i j = 1 := by
  have hmul : (A * A⁻¹) i i = 1 := by rw [Matrix.mul_nonsing_inv A hA, Matrix.one_apply_eq]
  simpa [relativeGainArray_apply, Matrix.mul_apply] using hmul

/-- Every column sum of the relative gain array of an invertible matrix (`IsUnit A.det`) equals
`1`. -/
theorem sum_col_relativeGainArray {A : Matrix n n R} (hA : IsUnit A.det) (j : n) :
    ∑ i : n, relativeGainArray A i j = 1 := by
  have hmul : (A⁻¹ * A) j j = 1 := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_apply_eq]
  simpa [relativeGainArray_apply, Matrix.mul_apply, mul_comm] using hmul

/-- The relative gain array of the identity matrix is the identity matrix. -/
@[simp, grind =]
theorem relativeGainArray_one : relativeGainArray (1 : Matrix n n R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [relativeGainArray_apply]
  · simp [relativeGainArray_apply, hij]

/-- Transposing a matrix transposes its relative gain array:
`relativeGainArray Aᵀ = (relativeGainArray A)ᵀ`. -/
theorem relativeGainArray_transpose (A : Matrix n n R) :
    relativeGainArray Aᵀ = (relativeGainArray A)ᵀ := by
  ext i j
  simp [relativeGainArray_apply, ← Matrix.transpose_nonsing_inv]

private lemma inv_diagonal_of_forall_isUnit {d : n → R} (hd : ∀ i, IsUnit (d i)) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (↑(hd k).unit⁻¹ : R)) := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  by_cases hab : a = b
  · subst hab; simp [IsUnit.mul_val_inv]
  · simp [hab]

/-- Left nonsingular diagonal scaling leaves the relative gain array invariant: if every
entry of `d : n → R` is a unit, then
`relativeGainArray (Matrix.diagonal d * A) = relativeGainArray A`. -/
theorem relativeGainArray_diagonal_mul {d : n → R} (hd : ∀ i, IsUnit (d i))
    (A : Matrix n n R) : relativeGainArray (Matrix.diagonal d * A) = relativeGainArray A := by
  ext i j
  simp only [relativeGainArray_apply, Matrix.diagonal_mul, Matrix.mul_inv_rev,
    inv_diagonal_of_forall_isUnit hd, Matrix.mul_diagonal]
  calc
    d i * A i j * (A⁻¹ j i * (↑(hd i).unit⁻¹ : R))
      = (d i * (↑(hd i).unit⁻¹ : R)) * (A i j * A⁻¹ j i) := by ring
    _ = 1 * (A i j * A⁻¹ j i) := by rw [IsUnit.mul_val_inv]
    _ = A i j * A⁻¹ j i := one_mul _

/-- Right nonsingular diagonal scaling leaves the relative gain array invariant: if every
entry of `d : n → R` is a unit, then
`relativeGainArray (A * Matrix.diagonal d) = relativeGainArray A`. -/
theorem relativeGainArray_mul_diagonal (A : Matrix n n R) {d : n → R}
    (hd : ∀ i, IsUnit (d i)) :
    relativeGainArray (A * Matrix.diagonal d) = relativeGainArray A := by
  ext i j
  simp only [relativeGainArray_apply, Matrix.mul_diagonal, Matrix.mul_inv_rev,
    inv_diagonal_of_forall_isUnit hd, Matrix.diagonal_mul]
  calc
    A i j * d j * ((↑(hd j).unit⁻¹ : R) * A⁻¹ j i)
      = (d j * (↑(hd j).unit⁻¹ : R)) * (A i j * A⁻¹ j i) := by ring
    _ = 1 * (A i j * A⁻¹ j i) := by rw [IsUnit.mul_val_inv]
    _ = A i j * A⁻¹ j i := one_mul _

/-- Simultaneous left and right nonsingular diagonal scaling leaves the relative gain array
invariant. -/
theorem relativeGainArray_diagonal_mul_diagonal {d₁ d₂ : n → R}
    (hd₁ : ∀ i, IsUnit (d₁ i)) (hd₂ : ∀ i, IsUnit (d₂ i)) (A : Matrix n n R) :
    relativeGainArray (Matrix.diagonal d₁ * A * Matrix.diagonal d₂) = relativeGainArray A := by
  rw [relativeGainArray_mul_diagonal _ hd₂, relativeGainArray_diagonal_mul hd₁ A]

/-- The relative gain array of any nonsingular diagonal matrix (`∀ i, IsUnit (d i)`) is the
identity matrix `1`. -/
theorem relativeGainArray_diagonal {d : n → R} (hd : ∀ i, IsUnit (d i)) :
    relativeGainArray (Matrix.diagonal d) = 1 := by
  simpa only [Matrix.mul_one, relativeGainArray_one] using
    relativeGainArray_diagonal_mul hd (1 : Matrix n n R)

/-- Independent bijection reindexing of rows and columns is equivariant with respect to the
relative gain array:
`relativeGainArray (A.submatrix e₁ e₂) = (relativeGainArray A).submatrix e₁ e₂`. -/
theorem relativeGainArray_submatrix_equiv [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (e₁ e₂ : m ≃ n) :
    relativeGainArray (A.submatrix e₁ e₂) = (relativeGainArray A).submatrix e₁ e₂ := by
  ext i j
  simp [relativeGainArray_apply, Matrix.inv_submatrix_equiv]

/-- Matrix reindexing via `Matrix.reindex` is equivariant with respect to the relative gain
array. -/
theorem relativeGainArray_reindex [Fintype m] [DecidableEq m]
    (A : Matrix n n R) (e₁ e₂ : n ≃ m) :
    relativeGainArray (A.reindex e₁ e₂) = (relativeGainArray A).reindex e₁ e₂ :=
  relativeGainArray_submatrix_equiv A e₁.symm e₂.symm

private lemma permMatrix_mul_eq_submatrix (σ : Equiv.Perm n) (A : Matrix n n R) :
    σ.permMatrix R * A = A.submatrix σ id := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma mul_permMatrix_eq_submatrix (A : Matrix n n R) (τ : Equiv.Perm n) :
    A * τ.permMatrix R = A.submatrix id τ.symm := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ.symm j)]
  · simp
  · intro k _ hkj
    have hneq : τ k ≠ j := fun h ↦ hkj (by rw [← h, Equiv.symm_apply_apply])
    simp [hneq]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Left multiplication by a permutation matrix permutes the rows of the relative gain array. -/
theorem relativeGainArray_permMatrix_mul (σ : Equiv.Perm n) (A : Matrix n n R) :
    relativeGainArray (σ.permMatrix R * A) = σ.permMatrix R * relativeGainArray A := by
  rw [permMatrix_mul_eq_submatrix, permMatrix_mul_eq_submatrix]
  exact relativeGainArray_submatrix_equiv A σ (Equiv.refl n)

/-- Right multiplication by a permutation matrix permutes the columns of the relative gain
array. -/
theorem relativeGainArray_mul_permMatrix (A : Matrix n n R) (τ : Equiv.Perm n) :
    relativeGainArray (A * τ.permMatrix R) = relativeGainArray A * τ.permMatrix R := by
  rw [mul_permMatrix_eq_submatrix, mul_permMatrix_eq_submatrix]
  exact relativeGainArray_submatrix_equiv A (Equiv.refl n) τ.symm

/-- Simultaneous left and right permutation multiplication commutes with `relativeGainArray`. -/
theorem relativeGainArray_permMatrix_mul_permMatrix (σ τ : Equiv.Perm n) (A : Matrix n n R) :
    relativeGainArray (σ.permMatrix R * A * τ.permMatrix R) =
      σ.permMatrix R * relativeGainArray A * τ.permMatrix R := by
  rw [relativeGainArray_mul_permMatrix, relativeGainArray_permMatrix_mul]

/-- Pairing inputs and outputs via `(A * (σ.permMatrix R)⁻¹)` shifts the `i`-th diagonal RGA
entry to `relativeGainArray A i (σ i)`. -/
theorem relativeGainArray_mul_permMatrix_inv_diag (A : Matrix n n R) (σ : Equiv.Perm n)
    (i : n) : relativeGainArray (A * (σ.permMatrix R)⁻¹) i i = relativeGainArray A i (σ i) := by
  have hinv : (σ.permMatrix R)⁻¹ = (σ⁻¹).permMatrix R := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  rw [hinv, relativeGainArray_mul_permMatrix, mul_permMatrix_eq_submatrix]
  simp [Equiv.Perm.inv_def]

end AlgebraicProperties

/-! ### 3. Open-Loop vs. Closed-Loop Schur-Complement Gain Ratio over a Field -/

section SchurRatio

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

private lemma adjugate_apply_self_eq_det_submatrix (A : Matrix n n K) (i : n) :
    A.adjugate i i = (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K).det := by
  let B : Matrix {a // a ≠ i} {a // a ≠ i} K := A.submatrix (↑) (↑)
  let e : {a // a = i} ⊕ {a // a ≠ i} ≃ n := Equiv.sumCompl (· = i)
  have hblk : (A.updateRow i (Pi.single i (1 : K))).submatrix e e =
      fromBlocks 1 0 (A.submatrix (↑) (↑)) B := by
    ext (⟨x, rfl⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
    · simp [e, updateRow_apply, hy.symm]
    · simp [e, updateRow_apply, hy]
    · simp [e, updateRow_apply, hx]
    · simp [e, updateRow_apply, hx, B]
  rw [adjugate_apply, ← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]

/-- When `A` and its complementary principal submatrix `A_{-i,-i}` are both nonsingular over a
field `K`, the diagonal inverse entry `A⁻¹ i i` is nonzero. -/
theorem inv_apply_self_ne_zero (A : Matrix n n K) (i : n) (hA : A.det ≠ 0)
    (hB : (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K).det ≠ 0) :
    A⁻¹ i i ≠ 0 := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    adjugate_apply_self_eq_det_submatrix]
  exact mul_ne_zero (inv_ne_zero hA) hB

/-- When `A` and `A_{-i,-i}` are both nonsingular over a field `K`, the scalar Schur complement
(closed-loop channel gain) $A_{ii} - a_{i,\neq i} A_{-i,-i}^{-1} a_{\neq i, i}$ is nonzero. -/
theorem schurComplement_ne_zero (A : Matrix n n K) (i : n) (hA : A.det ≠ 0)
    (hB : (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K).det ≠ 0) :
    A i i - (fun a : {a // a ≠ i} ↦ A i a) ⬝ᵥ
      ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K)⁻¹ *ᵥ fun b ↦ A b i) ≠ 0 := by
  rw [← Matrix.inv_inv_apply_self_eq_sub A i (isUnit_iff_ne_zero.mpr hB)]
  exact inv_ne_zero (inv_apply_self_ne_zero A i hA hB)

/-- **Open-loop vs. closed-loop Schur-complement gain ratio identity**: over a field `K`, when
`A` and its complementary principal submatrix `A_{-i,-i}` are invertible, the product of
`relativeGainArray A i i` and the closed-loop Schur-complement gain equals the open-loop
diagonal gain `A i i`. -/
theorem relativeGainArray_diag_mul_schurComplement (A : Matrix n n K) (i : n) (hA : A.det ≠ 0)
    (hB : (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K).det ≠ 0) :
    relativeGainArray A i i *
      (A i i - (fun a : {a // a ≠ i} ↦ A i a) ⬝ᵥ
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K)⁻¹ *ᵥ fun b ↦ A b i)) =
      A i i := by
  have hinv_ne : A⁻¹ i i ≠ 0 := inv_apply_self_ne_zero A i hA hB
  rw [relativeGainArray_apply,
    ← Matrix.inv_inv_apply_self_eq_sub A i (isUnit_iff_ne_zero.mpr hB),
    mul_assoc, mul_inv_cancel₀ hinv_ne, mul_one]

/-- Quotient form of `PaperLib.Matrix.relativeGainArray_diag_mul_schurComplement`:
`relativeGainArray A i i` equals the open-loop diagonal gain `A i i` divided by the closed-loop
Schur-complement gain. -/
theorem relativeGainArray_diag_eq_div_schurComplement (A : Matrix n n K) (i : n) (hA : A.det ≠ 0)
    (hB : (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K).det ≠ 0) :
    relativeGainArray A i i =
      A i i / (A i i - (fun a : {a // a ≠ i} ↦ A i a) ⬝ᵥ
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K)⁻¹ *ᵥ fun b ↦ A b i)) :=
  (eq_div_iff (schurComplement_ne_zero A i hA hB)).mpr
    (relativeGainArray_diag_mul_schurComplement A i hA hB)

end SchurRatio

/-! ### 4. Explicit `Fin 2` RGA Formulas, Sign Criteria, and Realizability -/

section FinTwo

/-- For any `2 × 2` matrix over a commutative ring, the two diagonal entries of its RGA agree. -/
theorem relativeGainArray_fin_two_zero_zero_eq_one_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    relativeGainArray A 0 0 = relativeGainArray A 1 1 := by
  simp only [relativeGainArray_apply, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

/-- For any `2 × 2` matrix over a commutative ring, the two off-diagonal entries of its RGA
agree. -/
theorem relativeGainArray_fin_two_zero_one_eq_one_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    relativeGainArray A 0 1 = relativeGainArray A 1 0 := by
  simp only [relativeGainArray_apply, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

private lemma relativeGainArray_fin_two_entry_mul_det {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    relativeGainArray A 0 0 * A.det = A 0 0 * A 1 1 ∧
      relativeGainArray A 0 1 * A.det = -(A 0 1 * A 1 0) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hinv := Matrix.nonsing_inv_apply A hu
  simp only [relativeGainArray_apply, hinv, Matrix.smul_apply, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Units.val_inv_eq_inv_val]
  have hmul : (hu.unit : K)⁻¹ * A.det = 1 := by
    rw [IsUnit.unit_spec, inv_mul_cancel₀ hA]
  constructor
  · calc
      A 0 0 * ((hu.unit : K)⁻¹ * A 1 1) * A.det
        = (A 0 0 * A 1 1) * ((hu.unit : K)⁻¹ * A.det) := by ring
      _ = A 0 0 * A 1 1 := by rw [hmul, mul_one]
  · calc
      A 0 1 * ((hu.unit : K)⁻¹ * -A 1 0) * A.det
        = -(A 0 1 * A 1 0) * ((hu.unit : K)⁻¹ * A.det) := by ring
      _ = -(A 0 1 * A 1 0) := by rw [hmul, mul_one]

/-- Explicit `(0, 0)` entry of the RGA of a nonsingular `2 × 2` matrix over a field `K`. -/
theorem relativeGainArray_fin_two_zero_zero {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    relativeGainArray A 0 0 = A 0 0 * A 1 1 / A.det :=
  (eq_div_iff hA).mpr (relativeGainArray_fin_two_entry_mul_det A hA).1

/-- Explicit `(1, 1)` entry of the RGA of a nonsingular `2 × 2` matrix over a field `K`. -/
theorem relativeGainArray_fin_two_one_one {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    relativeGainArray A 1 1 = A 0 0 * A 1 1 / A.det := by
  rw [← relativeGainArray_fin_two_zero_zero_eq_one_one]
  exact relativeGainArray_fin_two_zero_zero A hA

/-- Explicit `(0, 1)` entry of the RGA of a nonsingular `2 × 2` matrix over a field `K`. -/
theorem relativeGainArray_fin_two_zero_one {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    relativeGainArray A 0 1 = -(A 0 1 * A 1 0) / A.det :=
  (eq_div_iff hA).mpr (relativeGainArray_fin_two_entry_mul_det A hA).2

/-- Explicit `(1, 0)` entry of the RGA of a nonsingular `2 × 2` matrix over a field `K`. -/
theorem relativeGainArray_fin_two_one_zero {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    relativeGainArray A 1 0 = -(A 0 1 * A 1 0) / A.det := by
  rw [← relativeGainArray_fin_two_zero_one_eq_one_zero]
  exact relativeGainArray_fin_two_zero_one A hA

/-- First-row sum identity $\Lambda(A)_{00} + \Lambda(A)_{01} = 1$ for a nonsingular `2 × 2`
matrix over a field `K`. -/
theorem relativeGainArray_fin_two_zero_zero_add_zero_one {K : Type*} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    relativeGainArray A 0 0 + relativeGainArray A 0 1 = 1 := by
  simpa only [Fin.sum_univ_two] using
    sum_row_relativeGainArray (isUnit_iff_ne_zero.mpr hA) 0

/-- Positivity criterion for the `(0, 0)` RGA entry of a nonsingular `2 × 2` matrix over a
linearly ordered field `K`. -/
theorem relativeGainArray_fin_two_zero_zero_pos_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    0 < relativeGainArray A 0 0 ↔ 0 < A 0 0 * A 1 1 * A.det := by
  rw [relativeGainArray_fin_two_zero_zero A hA, div_pos_iff, ← mul_pos_iff]

/-- Negativity criterion for the `(0, 0)` RGA entry of a nonsingular `2 × 2` matrix over a
linearly ordered field `K`. -/
theorem relativeGainArray_fin_two_zero_zero_neg_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    relativeGainArray A 0 0 < 0 ↔ A 0 0 * A 1 1 * A.det < 0 := by
  rw [relativeGainArray_fin_two_zero_zero A hA, div_neg_iff, ← mul_neg_iff]

private def rgaPositiveInteractionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, -1], ![1, 1]]

private lemma rgaPositiveInteractionMatrix_apply (i j : Fin 2) :
    rgaPositiveInteractionMatrix i j = ![![(2 : ℝ), -1], ![1, 1]] i j := rfl

private lemma rgaPositiveInteractionMatrix_det : rgaPositiveInteractionMatrix.det = 3 := by
  rw [Matrix.det_fin_two]
  simp only [rgaPositiveInteractionMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma relativeGainArray_rgaPositiveInteractionMatrix :
    relativeGainArray rgaPositiveInteractionMatrix =
      Matrix.of ![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]] := by
  have hdet : rgaPositiveInteractionMatrix.det ≠ 0 := by
    rw [rgaPositiveInteractionMatrix_det]; norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · change relativeGainArray rgaPositiveInteractionMatrix 0 0 = 2 / 3
    rw [relativeGainArray_fin_two_zero_zero _ hdet, rgaPositiveInteractionMatrix_det]
    simp only [rgaPositiveInteractionMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change relativeGainArray rgaPositiveInteractionMatrix 0 1 = 1 / 3
    rw [relativeGainArray_fin_two_zero_one _ hdet, rgaPositiveInteractionMatrix_det]
    simp only [rgaPositiveInteractionMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change relativeGainArray rgaPositiveInteractionMatrix 1 0 = 1 / 3
    rw [relativeGainArray_fin_two_one_zero _ hdet, rgaPositiveInteractionMatrix_det]
    simp only [rgaPositiveInteractionMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change relativeGainArray rgaPositiveInteractionMatrix 1 1 = 2 / 3
    rw [relativeGainArray_fin_two_one_one _ hdet, rgaPositiveInteractionMatrix_det]
    simp only [rgaPositiveInteractionMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

private def rgaSignReversalMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![2, 1]]

private lemma rgaSignReversalMatrix_apply (i j : Fin 2) :
    rgaSignReversalMatrix i j = ![![(1 : ℝ), 2], ![2, 1]] i j := rfl

private lemma rgaSignReversalMatrix_det : rgaSignReversalMatrix.det = -3 := by
  rw [Matrix.det_fin_two]
  simp only [rgaSignReversalMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma relativeGainArray_rgaSignReversalMatrix :
    relativeGainArray rgaSignReversalMatrix =
      Matrix.of ![![-1 / 3, 4 / 3], ![4 / 3, -1 / 3]] := by
  have hdet : rgaSignReversalMatrix.det ≠ 0 := by
    rw [rgaSignReversalMatrix_det]; norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · change relativeGainArray rgaSignReversalMatrix 0 0 = -1 / 3
    rw [relativeGainArray_fin_two_zero_zero _ hdet, rgaSignReversalMatrix_det]
    simp only [rgaSignReversalMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change relativeGainArray rgaSignReversalMatrix 0 1 = 4 / 3
    rw [relativeGainArray_fin_two_zero_one _ hdet, rgaSignReversalMatrix_det]
    simp only [rgaSignReversalMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change relativeGainArray rgaSignReversalMatrix 1 0 = 4 / 3
    rw [relativeGainArray_fin_two_one_zero _ hdet, rgaSignReversalMatrix_det]
    simp only [rgaSignReversalMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change relativeGainArray rgaSignReversalMatrix 1 1 = -1 / 3
    rw [relativeGainArray_fin_two_one_one _ hdet, rgaSignReversalMatrix_det]
    simp only [rgaSignReversalMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

private lemma relativeGainArray_rgaSignReversalMatrix_zero_zero_neg :
    relativeGainArray rgaSignReversalMatrix 0 0 < 0 := by
  rw [relativeGainArray_rgaSignReversalMatrix]
  simp only [Matrix.of_apply, Matrix.cons_val_zero]
  norm_num

/-- Realizability of both moderate positive interaction (`0 < Λ₀₀ < 1`) and closed-loop diagonal
gain sign reversal (`Λ₀₀ < 0`) among nonsingular `2 × 2` real matrices with strictly positive
diagonal entries. -/
theorem exists_fin_two_diag_pos_relativeGainArray_pos_and_neg :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.det ≠ 0 ∧ (∀ i, 0 < A i i) ∧ 0 < relativeGainArray A 0 0 ∧
        relativeGainArray A 0 0 < 1) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.det ≠ 0 ∧ (∀ i, 0 < A i i) ∧ relativeGainArray A 0 0 < 0) := by
  constructor
  · refine ⟨rgaPositiveInteractionMatrix, ?_, ?_, ?_, ?_⟩
    · rw [rgaPositiveInteractionMatrix_det]; norm_num
    · intro i
      fin_cases i <;> · simp only [rgaPositiveInteractionMatrix_apply]; norm_num
    · rw [relativeGainArray_rgaPositiveInteractionMatrix]
      simp only [Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    · rw [relativeGainArray_rgaPositiveInteractionMatrix]
      simp only [Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
  · refine ⟨rgaSignReversalMatrix, ?_, ?_, relativeGainArray_rgaSignReversalMatrix_zero_zero_neg⟩
    · rw [rgaSignReversalMatrix_det]; norm_num
    · intro i
      fin_cases i <;> · simp only [rgaSignReversalMatrix_apply]; norm_num

end FinTwo

end PaperLib.Matrix
