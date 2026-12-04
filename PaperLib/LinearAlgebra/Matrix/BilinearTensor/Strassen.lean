/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.BilinearTensor.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Strassen Rank-7 Matrix Multiplication and Blockwise Tensor Decompositions

Strassen's 7-product algorithm for `2 × 2` matrix multiplication over a commutative ring `R`,
its explicit column-major rank-7 tensor decomposition (for both `A * B` and `Aᵀ * B`), and its
blockwise extension to `(a ⊕ a) × (b ⊕ b)` by `(b ⊕ b) × (c ⊕ c)` matrices and
`(2 * a) × (2 * b) × (2 * c)` rank-`(7 * a * b * c)` tensor decompositions. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Matrix.strassenMul`, `PaperLib.Matrix.strassenMul_eq_mul`: 7-multiplication `2 × 2`
  matrix product and proof that `strassenMul A B = A * B`.
- `PaperLib.Matrix.strassenVecU`, `PaperLib.Matrix.strassenVecV`,
  `PaperLib.Matrix.strassenVecW`, `PaperLib.Matrix.strassenTransposeVecU`: explicit rank-7
  column-major vector triplets for `2 × 2` matrix multiplication and transpose-left matrix
  multiplication.
- `PaperLib.Matrix.sum_vecRankOne_strassen_eq_mulBilin`,
  `PaperLib.Matrix.hasRankDecomp_mulBilin_two`, `PaperLib.Matrix.tensorRank_mulBilin_two_le`:
  rank-7 tensor decomposition and `tensorRank ≤ 7` bound for
  `mulBilin (Fin 2) (Fin 2) (Fin 2) R`.
- `PaperLib.Matrix.sum_vecRankOne_strassen_eq_transposeMulBilin`,
  `PaperLib.Matrix.hasRankDecomp_transposeMulBilin_two`,
  `PaperLib.Matrix.tensorRank_transposeMulBilin_two_le`: rank-7 tensor decomposition and
  `tensorRank ≤ 7` bound for `transposeMulBilin (Fin 2) (Fin 2) (Fin 2) R`.
- `PaperLib.Matrix.strassenBlockMul`, `PaperLib.Matrix.strassenBlockMul_eq_mul`: blockwise
  `2 × 2` Strassen product on `Matrix (a ⊕ a) (b ⊕ b) R` and `Matrix (b ⊕ b) (c ⊕ c) R`.
- `PaperLib.Matrix.strassenBlockVecU`, `PaperLib.Matrix.strassenBlockVecV`,
  `PaperLib.Matrix.strassenBlockVecW`, `PaperLib.Matrix.strassenBlockTransposeVecU`:
  Kronecker/blockwise rank-`(7 * a * b * c)` vector triplets and decompositions for
  `mulBilin (Fin (2 * a)) (Fin (2 * b)) (Fin (2 * c)) R` and
  `transposeMulBilin (Fin (2 * b)) (Fin (2 * a)) (Fin (2 * c)) R`.

## References

- V. Strassen, *Gaussian elimination is not optimal*, Numerische Mathematik 13 (1969), 354–356.
- J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics,
  Vol. 128, American Mathematical Society, 2012.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University
  Press, 2013.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

private lemma sum_prod_swap_mul {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    (u : n × m → R) (A : Matrix n m R) :
    (∑ p : m × n, u (p.2, p.1) * A p.2 p.1) = ∑ q : n × m, u q * (Aᵀ) q.2 q.1 :=
  Fintype.sum_equiv (Equiv.prodComm m n) _ _ fun _ ↦ rfl

private lemma vecRankOne_transpose_left {m₁ n₁ m₂ n₂ m₃ n₃ R : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [CommSemiring R]
    (u : n₁ × m₁ → R) (v : n₂ × m₂ → R) (w : n₃ × m₃ → R)
    (A : Matrix n₁ m₁ R) (B : Matrix m₂ n₂ R) :
    vecRankOne (fun p : m₁ × n₁ ↦ u (p.2, p.1)) v w A B = vecRankOne u v w Aᵀ B := by
  simp only [vecRankOne_apply, sum_prod_swap_mul]

section TwoByTwo

variable {R : Type*} [CommRing R]

/-- Strassen's 7-product algorithm for multiplying two `2 × 2` matrices over a commutative
ring `R`. -/
@[expose]
def strassenMul (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  let f1 := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  let f2 := (A 1 0 + A 1 1) * B 0 0
  let f3 := A 0 0 * (B 0 1 - B 1 1)
  let f4 := A 1 1 * (B 1 0 - B 0 0)
  let f5 := (A 0 0 + A 0 1) * B 1 1
  let f6 := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
  let f7 := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
  _root_.Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => f1 + f4 - f5 + f7
    | ⟨0, _⟩, ⟨1, _⟩ => f3 + f5
    | ⟨1, _⟩, ⟨0, _⟩ => f2 + f4
    | ⟨1, _⟩, ⟨1, _⟩ => f1 - f2 + f3 + f6

/-- Definitional characterization of `PaperLib.Matrix.strassenMul`. -/
theorem strassenMul_def (A B : Matrix (Fin 2) (Fin 2) R) :
    strassenMul A B =
      let f1 := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
      let f2 := (A 1 0 + A 1 1) * B 0 0
      let f3 := A 0 0 * (B 0 1 - B 1 1)
      let f4 := A 1 1 * (B 1 0 - B 0 0)
      let f5 := (A 0 0 + A 0 1) * B 1 1
      let f6 := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
      let f7 := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
      _root_.Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => f1 + f4 - f5 + f7
        | ⟨0, _⟩, ⟨1, _⟩ => f3 + f5
        | ⟨1, _⟩, ⟨0, _⟩ => f2 + f4
        | ⟨1, _⟩, ⟨1, _⟩ => f1 - f2 + f3 + f6 := rfl

/-- Strassen's 7-product `2 × 2` multiplication equals standard matrix multiplication `A * B`. -/
theorem strassenMul_eq_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    strassenMul A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [strassenMul, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Left column-major factor vectors `u_r : Fin 2 × Fin 2 → R` (`r : Fin 7`) for Strassen's
rank-7 decomposition of `2 × 2` matrix multiplication. -/
@[expose]
def strassenVecU (r : Fin 7) (p : Fin 2 × Fin 2) : R :=
  match r with
  | ⟨0, _⟩ => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
  | ⟨1, _⟩ => if p = (0, 1) ∨ p = (1, 1) then 1 else 0
  | ⟨2, _⟩ => if p = (0, 0) then 1 else 0
  | ⟨3, _⟩ => if p = (1, 1) then 1 else 0
  | ⟨4, _⟩ => if p = (0, 0) ∨ p = (1, 0) then 1 else 0
  | ⟨5, _⟩ => if p = (0, 1) then 1 else if p = (0, 0) then -1 else 0
  | ⟨6, _⟩ => if p = (1, 0) then 1 else if p = (1, 1) then -1 else 0

/-- Definitional characterization of `PaperLib.Matrix.strassenVecU`. -/
theorem strassenVecU_def (r : Fin 7) (p : Fin 2 × Fin 2) :
    strassenVecU (R := R) r p =
      match r with
      | ⟨0, _⟩ => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
      | ⟨1, _⟩ => if p = (0, 1) ∨ p = (1, 1) then 1 else 0
      | ⟨2, _⟩ => if p = (0, 0) then 1 else 0
      | ⟨3, _⟩ => if p = (1, 1) then 1 else 0
      | ⟨4, _⟩ => if p = (0, 0) ∨ p = (1, 0) then 1 else 0
      | ⟨5, _⟩ => if p = (0, 1) then 1 else if p = (0, 0) then -1 else 0
      | ⟨6, _⟩ => if p = (1, 0) then 1 else if p = (1, 1) then -1 else 0 := rfl

/-- Right column-major factor vectors `v_r : Fin 2 × Fin 2 → R` (`r : Fin 7`) for Strassen's
rank-7 decomposition of `2 × 2` matrix multiplication. -/
@[expose]
def strassenVecV (r : Fin 7) (p : Fin 2 × Fin 2) : R :=
  match r with
  | ⟨0, _⟩ => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
  | ⟨1, _⟩ => if p = (0, 0) then 1 else 0
  | ⟨2, _⟩ => if p = (1, 0) then 1 else if p = (1, 1) then -1 else 0
  | ⟨3, _⟩ => if p = (0, 1) then 1 else if p = (0, 0) then -1 else 0
  | ⟨4, _⟩ => if p = (1, 1) then 1 else 0
  | ⟨5, _⟩ => if p = (0, 0) ∨ p = (1, 0) then 1 else 0
  | ⟨6, _⟩ => if p = (0, 1) ∨ p = (1, 1) then 1 else 0

/-- Definitional characterization of `PaperLib.Matrix.strassenVecV`. -/
theorem strassenVecV_def (r : Fin 7) (p : Fin 2 × Fin 2) :
    strassenVecV (R := R) r p =
      match r with
      | ⟨0, _⟩ => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
      | ⟨1, _⟩ => if p = (0, 0) then 1 else 0
      | ⟨2, _⟩ => if p = (1, 0) then 1 else if p = (1, 1) then -1 else 0
      | ⟨3, _⟩ => if p = (0, 1) then 1 else if p = (0, 0) then -1 else 0
      | ⟨4, _⟩ => if p = (1, 1) then 1 else 0
      | ⟨5, _⟩ => if p = (0, 0) ∨ p = (1, 0) then 1 else 0
      | ⟨6, _⟩ => if p = (0, 1) ∨ p = (1, 1) then 1 else 0 := rfl

/-- Output column-major factor vectors `w_r : Fin 2 × Fin 2 → R` (`r : Fin 7`) for Strassen's
rank-7 decomposition of `2 × 2` matrix multiplication. -/
@[expose]
def strassenVecW (r : Fin 7) (p : Fin 2 × Fin 2) : R :=
  match r with
  | ⟨0, _⟩ => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
  | ⟨1, _⟩ => if p = (0, 1) then 1 else if p = (1, 1) then -1 else 0
  | ⟨2, _⟩ => if p = (1, 0) ∨ p = (1, 1) then 1 else 0
  | ⟨3, _⟩ => if p = (0, 0) ∨ p = (0, 1) then 1 else 0
  | ⟨4, _⟩ => if p = (1, 0) then 1 else if p = (0, 0) then -1 else 0
  | ⟨5, _⟩ => if p = (1, 1) then 1 else 0
  | ⟨6, _⟩ => if p = (0, 0) then 1 else 0

/-- Definitional characterization of `PaperLib.Matrix.strassenVecW`. -/
theorem strassenVecW_def (r : Fin 7) (p : Fin 2 × Fin 2) :
    strassenVecW (R := R) r p =
      match r with
      | ⟨0, _⟩ => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
      | ⟨1, _⟩ => if p = (0, 1) then 1 else if p = (1, 1) then -1 else 0
      | ⟨2, _⟩ => if p = (1, 0) ∨ p = (1, 1) then 1 else 0
      | ⟨3, _⟩ => if p = (0, 0) ∨ p = (0, 1) then 1 else 0
      | ⟨4, _⟩ => if p = (1, 0) then 1 else if p = (0, 0) then -1 else 0
      | ⟨5, _⟩ => if p = (1, 1) then 1 else 0
      | ⟨6, _⟩ => if p = (0, 0) then 1 else 0 := rfl

/-- Transposed left column-major factor vectors `fun r p ↦ strassenVecU r (p.2, p.1)` for
transpose-left `2 × 2` matrix multiplication `(A, B) ↦ Aᵀ * B`. -/
@[expose]
def strassenTransposeVecU (r : Fin 7) (p : Fin 2 × Fin 2) : R :=
  strassenVecU r (p.2, p.1)

/-- Definitional characterization of `PaperLib.Matrix.strassenTransposeVecU`. -/
theorem strassenTransposeVecU_def :
    (strassenTransposeVecU : Fin 7 → Fin 2 × Fin 2 → R) =
      fun r p ↦ strassenVecU r (p.2, p.1) := rfl

/-- Pointwise evaluation of `PaperLib.Matrix.strassenTransposeVecU`. -/
@[simp, grind =]
theorem strassenTransposeVecU_apply (r : Fin 7) (p : Fin 2 × Fin 2) :
    strassenTransposeVecU (R := R) r p = strassenVecU r (p.2, p.1) := rfl

end TwoByTwo

/-- Strassen's 7 column-major rank-one bilinear maps sum to `mulBilin (Fin 2) (Fin 2) (Fin 2) R`. -/
theorem sum_vecRankOne_strassen_eq_mulBilin (R : Type*) [CommRing R] :
    ∑ r : Fin 7, vecRankOne (strassenVecU r) (strassenVecV r) (strassenVecW r) =
      mulBilin (Fin 2) (Fin 2) (Fin 2) R := by
  ext A B i k
  simp only [_root_.LinearMap.sum_apply, vecRankOne_apply, _root_.Matrix.sum_apply,
    _root_.Matrix.smul_apply, smul_eq_mul, vecEquiv_symm_apply, mulBilin_apply,
    _root_.Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [Fin.sum_univ_seven]
  fin_cases i <;> fin_cases k <;>
    simp [strassenVecU, strassenVecV, strassenVecW] <;> ring

/-- `2 × 2` matrix multiplication admits a rank-7 tensor decomposition over any commutative
ring `R`. -/
theorem hasRankDecomp_mulBilin_two (R : Type*) [CommRing R] :
    LinearMap.BilinMap.HasRankDecomp (mulBilin (Fin 2) (Fin 2) (Fin 2) R) 7 :=
  hasRankDecomp_of_sum_vecRankOne strassenVecU strassenVecV strassenVecW
    (sum_vecRankOne_strassen_eq_mulBilin R)

/-- The bilinear tensor rank of `2 × 2` matrix multiplication over any commutative ring `R` is
at most `7`. -/
theorem tensorRank_mulBilin_two_le (R : Type*) [CommRing R] :
    LinearMap.BilinMap.tensorRank (mulBilin (Fin 2) (Fin 2) (Fin 2) R) ≤ 7 :=
  LinearMap.BilinMap.tensorRank_le_of_hasRankDecomp (hasRankDecomp_mulBilin_two R)

/-- Strassen's transposed 7 column-major rank-one bilinear maps sum to
`transposeMulBilin (Fin 2) (Fin 2) (Fin 2) R`. -/
theorem sum_vecRankOne_strassen_eq_transposeMulBilin (R : Type*) [CommRing R] :
    ∑ r : Fin 7, vecRankOne (strassenTransposeVecU r) (strassenVecV r) (strassenVecW r) =
      transposeMulBilin (Fin 2) (Fin 2) (Fin 2) R := by
  ext A B i k
  have hterm : ∀ r : Fin 7,
      vecRankOne (strassenTransposeVecU r) (strassenVecV r) (strassenVecW r) A B =
        vecRankOne (strassenVecU r) (strassenVecV r) (strassenVecW r) Aᵀ B :=
    fun r ↦ vecRankOne_transpose_left (strassenVecU r) (strassenVecV r) (strassenVecW r) A B
  have hsum := DFunLike.congr_fun
    (DFunLike.congr_fun (sum_vecRankOne_strassen_eq_mulBilin R) Aᵀ) B
  have hent := congr_arg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M i k) hsum
  simpa [hterm] using hent

/-- Transpose-left `2 × 2` matrix multiplication admits a rank-7 tensor decomposition over any
commutative ring `R`. -/
theorem hasRankDecomp_transposeMulBilin_two (R : Type*) [CommRing R] :
    LinearMap.BilinMap.HasRankDecomp (transposeMulBilin (Fin 2) (Fin 2) (Fin 2) R) 7 :=
  hasRankDecomp_of_sum_vecRankOne strassenTransposeVecU strassenVecV strassenVecW
    (sum_vecRankOne_strassen_eq_transposeMulBilin R)

/-- The bilinear tensor rank of transpose-left `2 × 2` matrix multiplication over any commutative
ring `R` is at most `7`. -/
theorem tensorRank_transposeMulBilin_two_le (R : Type*) [CommRing R] :
    LinearMap.BilinMap.tensorRank (transposeMulBilin (Fin 2) (Fin 2) (Fin 2) R) ≤ 7 :=
  LinearMap.BilinMap.tensorRank_le_of_hasRankDecomp (hasRankDecomp_transposeMulBilin_two R)

section BlockStrassen

/-- Blockwise `2 × 2` Strassen multiplication on `Matrix (a ⊕ a) (b ⊕ b) R` and
`Matrix (b ⊕ b) (c ⊕ c) R`. -/
@[expose]
def strassenBlockMul {a b c R : Type*} [Fintype b] [CommRing R]
    (A : Matrix (a ⊕ a) (b ⊕ b) R) (B : Matrix (b ⊕ b) (c ⊕ c) R) :
    Matrix (a ⊕ a) (c ⊕ c) R :=
  let a11 := A.toBlocks₁₁
  let a12 := A.toBlocks₁₂
  let a21 := A.toBlocks₂₁
  let a22 := A.toBlocks₂₂
  let b11 := B.toBlocks₁₁
  let b12 := B.toBlocks₁₂
  let b21 := B.toBlocks₂₁
  let b22 := B.toBlocks₂₂
  let f1 := (a11 + a22) * (b11 + b22)
  let f2 := (a21 + a22) * b11
  let f3 := a11 * (b12 - b22)
  let f4 := a22 * (b21 - b11)
  let f5 := (a11 + a12) * b22
  let f6 := (a21 - a11) * (b11 + b12)
  let f7 := (a12 - a22) * (b21 + b22)
  fromBlocks (f1 + f4 - f5 + f7) (f3 + f5) (f2 + f4) (f1 - f2 + f3 + f6)

/-- Definitional characterization of `PaperLib.Matrix.strassenBlockMul`. -/
theorem strassenBlockMul_def {a b c R : Type*} [Fintype b] [CommRing R]
    (A : Matrix (a ⊕ a) (b ⊕ b) R) (B : Matrix (b ⊕ b) (c ⊕ c) R) :
    strassenBlockMul A B =
      let a11 := A.toBlocks₁₁
      let a12 := A.toBlocks₁₂
      let a21 := A.toBlocks₂₁
      let a22 := A.toBlocks₂₂
      let b11 := B.toBlocks₁₁
      let b12 := B.toBlocks₁₂
      let b21 := B.toBlocks₂₁
      let b22 := B.toBlocks₂₂
      let f1 := (a11 + a22) * (b11 + b22)
      let f2 := (a21 + a22) * b11
      let f3 := a11 * (b12 - b22)
      let f4 := a22 * (b21 - b11)
      let f5 := (a11 + a12) * b22
      let f6 := (a21 - a11) * (b11 + b12)
      let f7 := (a12 - a22) * (b21 + b22)
      fromBlocks (f1 + f4 - f5 + f7) (f3 + f5) (f2 + f4) (f1 - f2 + f3 + f6) := rfl

/-- Top-left block of `PaperLib.Matrix.strassenBlockMul`. -/
@[simp, grind =]
theorem strassenBlockMul_toBlocks₁₁ {a b c R : Type*} [Fintype b]
    [CommRing R] (A : Matrix (a ⊕ a) (b ⊕ b) R) (B : Matrix (b ⊕ b) (c ⊕ c) R) :
    (strassenBlockMul A B).toBlocks₁₁ =
      (A.toBlocks₁₁ + A.toBlocks₂₂) * (B.toBlocks₁₁ + B.toBlocks₂₂) +
        A.toBlocks₂₂ * (B.toBlocks₂₁ - B.toBlocks₁₁) -
        (A.toBlocks₁₁ + A.toBlocks₁₂) * B.toBlocks₂₂ +
        (A.toBlocks₁₂ - A.toBlocks₂₂) * (B.toBlocks₂₁ + B.toBlocks₂₂) := rfl

/-- Top-right block of `PaperLib.Matrix.strassenBlockMul`. -/
@[simp, grind =]
theorem strassenBlockMul_toBlocks₁₂ {a b c R : Type*} [Fintype b]
    [CommRing R] (A : Matrix (a ⊕ a) (b ⊕ b) R) (B : Matrix (b ⊕ b) (c ⊕ c) R) :
    (strassenBlockMul A B).toBlocks₁₂ =
      A.toBlocks₁₁ * (B.toBlocks₁₂ - B.toBlocks₂₂) +
        (A.toBlocks₁₁ + A.toBlocks₁₂) * B.toBlocks₂₂ := rfl

/-- Bottom-left block of `PaperLib.Matrix.strassenBlockMul`. -/
@[simp, grind =]
theorem strassenBlockMul_toBlocks₂₁ {a b c R : Type*} [Fintype b]
    [CommRing R] (A : Matrix (a ⊕ a) (b ⊕ b) R) (B : Matrix (b ⊕ b) (c ⊕ c) R) :
    (strassenBlockMul A B).toBlocks₂₁ =
      (A.toBlocks₂₁ + A.toBlocks₂₂) * B.toBlocks₁₁ +
        A.toBlocks₂₂ * (B.toBlocks₂₁ - B.toBlocks₁₁) := rfl

/-- Bottom-right block of `PaperLib.Matrix.strassenBlockMul`. -/
@[simp, grind =]
theorem strassenBlockMul_toBlocks₂₂ {a b c R : Type*} [Fintype b]
    [CommRing R] (A : Matrix (a ⊕ a) (b ⊕ b) R) (B : Matrix (b ⊕ b) (c ⊕ c) R) :
    (strassenBlockMul A B).toBlocks₂₂ =
      (A.toBlocks₁₁ + A.toBlocks₂₂) * (B.toBlocks₁₁ + B.toBlocks₂₂) -
        (A.toBlocks₂₁ + A.toBlocks₂₂) * B.toBlocks₁₁ +
        A.toBlocks₁₁ * (B.toBlocks₁₂ - B.toBlocks₂₂) +
        (A.toBlocks₂₁ - A.toBlocks₁₁) * (B.toBlocks₁₁ + B.toBlocks₁₂) := rfl

/-- Blockwise `2 × 2` Strassen multiplication equals standard block matrix multiplication
`A * B`. -/
theorem strassenBlockMul_eq_mul {a b c R : Type*} [Fintype b]
    [CommRing R] (A : Matrix (a ⊕ a) (b ⊕ b) R) (B : Matrix (b ⊕ b) (c ⊕ c) R) :
    strassenBlockMul A B = A * B := by
  have hmul : A * B = fromBlocks
      (A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁)
      (A.toBlocks₁₁ * B.toBlocks₁₂ + A.toBlocks₁₂ * B.toBlocks₂₂)
      (A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁)
      (A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B]
    exact fromBlocks_multiply _ _ _ _ _ _ _ _
  rw [strassenBlockMul_def, hmul, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_add, _root_.Matrix.sub_mul,
      _root_.Matrix.mul_sub]
    abel
  · simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_sub]
    abel
  · simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_sub]
    abel
  · simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_add, _root_.Matrix.sub_mul,
      _root_.Matrix.mul_sub]
    abel

/-- Kronecker/blockwise left column-major factor vectors on `Fin (7 * a * b * c)` for
`(2 * a) × (2 * b) × (2 * c)` matrix multiplication. -/
@[expose]
def strassenBlockVecU {a b c : ℕ} {R : Type*} [CommRing R]
    (r : Fin (7 * a * b * c)) (p : Fin (2 * b) × Fin (2 * a)) : R :=
  let e := (((finProdFinEquiv (m := 7) (n := a)).prodCongr (Equiv.refl (Fin b))).trans
    finProdFinEquiv).prodCongr (Equiv.refl (Fin c)) |>.trans finProdFinEquiv
  let idx := e.symm r
  let qb := (finProdFinEquiv (m := 2) (n := b)).symm p.1
  let pa := (finProdFinEquiv (m := 2) (n := a)).symm p.2
  if pa.2 = idx.1.1.2 ∧ qb.2 = idx.1.2 then strassenVecU idx.1.1.1 (qb.1, pa.1) else 0

/-- Definitional characterization of `PaperLib.Matrix.strassenBlockVecU`. -/
theorem strassenBlockVecU_def {a b c : ℕ} {R : Type*} [CommRing R]
    (r : Fin (7 * a * b * c)) (p : Fin (2 * b) × Fin (2 * a)) :
    strassenBlockVecU (a := a) (b := b) (c := c) (R := R) r p =
      let e := (((finProdFinEquiv (m := 7) (n := a)).prodCongr (Equiv.refl (Fin b))).trans
        finProdFinEquiv).prodCongr (Equiv.refl (Fin c)) |>.trans finProdFinEquiv
      let idx := e.symm r
      let qb := (finProdFinEquiv (m := 2) (n := b)).symm p.1
      let pa := (finProdFinEquiv (m := 2) (n := a)).symm p.2
      if pa.2 = idx.1.1.2 ∧ qb.2 = idx.1.2 then strassenVecU idx.1.1.1 (qb.1, pa.1) else 0 := rfl

/-- Kronecker/blockwise right column-major factor vectors on `Fin (7 * a * b * c)` for
`(2 * a) × (2 * b) × (2 * c)` matrix multiplication. -/
@[expose]
def strassenBlockVecV {a b c : ℕ} {R : Type*} [CommRing R]
    (r : Fin (7 * a * b * c)) (p : Fin (2 * c) × Fin (2 * b)) : R :=
  let e := (((finProdFinEquiv (m := 7) (n := a)).prodCongr (Equiv.refl (Fin b))).trans
    finProdFinEquiv).prodCongr (Equiv.refl (Fin c)) |>.trans finProdFinEquiv
  let idx := e.symm r
  let tc := (finProdFinEquiv (m := 2) (n := c)).symm p.1
  let qb := (finProdFinEquiv (m := 2) (n := b)).symm p.2
  if qb.2 = idx.1.2 ∧ tc.2 = idx.2 then strassenVecV idx.1.1.1 (tc.1, qb.1) else 0

/-- Definitional characterization of `PaperLib.Matrix.strassenBlockVecV`. -/
theorem strassenBlockVecV_def {a b c : ℕ} {R : Type*} [CommRing R]
    (r : Fin (7 * a * b * c)) (p : Fin (2 * c) × Fin (2 * b)) :
    strassenBlockVecV (a := a) (b := b) (c := c) (R := R) r p =
      let e := (((finProdFinEquiv (m := 7) (n := a)).prodCongr (Equiv.refl (Fin b))).trans
        finProdFinEquiv).prodCongr (Equiv.refl (Fin c)) |>.trans finProdFinEquiv
      let idx := e.symm r
      let tc := (finProdFinEquiv (m := 2) (n := c)).symm p.1
      let qb := (finProdFinEquiv (m := 2) (n := b)).symm p.2
      if qb.2 = idx.1.2 ∧ tc.2 = idx.2 then strassenVecV idx.1.1.1 (tc.1, qb.1) else 0 := rfl

/-- Kronecker/blockwise output column-major factor vectors on `Fin (7 * a * b * c)` for
`(2 * a) × (2 * b) × (2 * c)` matrix multiplication. -/
@[expose]
def strassenBlockVecW {a b c : ℕ} {R : Type*} [CommRing R]
    (r : Fin (7 * a * b * c)) (p : Fin (2 * c) × Fin (2 * a)) : R :=
  let e := (((finProdFinEquiv (m := 7) (n := a)).prodCongr (Equiv.refl (Fin b))).trans
    finProdFinEquiv).prodCongr (Equiv.refl (Fin c)) |>.trans finProdFinEquiv
  let idx := e.symm r
  let tc := (finProdFinEquiv (m := 2) (n := c)).symm p.1
  let pa := (finProdFinEquiv (m := 2) (n := a)).symm p.2
  if pa.2 = idx.1.1.2 ∧ tc.2 = idx.2 then strassenVecW idx.1.1.1 (tc.1, pa.1) else 0

/-- Definitional characterization of `PaperLib.Matrix.strassenBlockVecW`. -/
theorem strassenBlockVecW_def {a b c : ℕ} {R : Type*} [CommRing R]
    (r : Fin (7 * a * b * c)) (p : Fin (2 * c) × Fin (2 * a)) :
    strassenBlockVecW (a := a) (b := b) (c := c) (R := R) r p =
      let e := (((finProdFinEquiv (m := 7) (n := a)).prodCongr (Equiv.refl (Fin b))).trans
        finProdFinEquiv).prodCongr (Equiv.refl (Fin c)) |>.trans finProdFinEquiv
      let idx := e.symm r
      let tc := (finProdFinEquiv (m := 2) (n := c)).symm p.1
      let pa := (finProdFinEquiv (m := 2) (n := a)).symm p.2
      if pa.2 = idx.1.1.2 ∧ tc.2 = idx.2 then strassenVecW idx.1.1.1 (tc.1, pa.1) else 0 := rfl

/-- Transposed Kronecker/blockwise left column-major factor vectors on `Fin (7 * a * b * c)` for
`(2 * b) × (2 * a) × (2 * c)` transpose-left matrix multiplication. -/
@[expose]
def strassenBlockTransposeVecU {a b c : ℕ} {R : Type*} [CommRing R]
    (r : Fin (7 * a * b * c)) (p : Fin (2 * a) × Fin (2 * b)) : R :=
  strassenBlockVecU r (p.2, p.1)

/-- Definitional characterization of `PaperLib.Matrix.strassenBlockTransposeVecU`. -/
theorem strassenBlockTransposeVecU_def {a b c : ℕ} {R : Type*} [CommRing R] :
    (strassenBlockTransposeVecU (a := a) (b := b) (c := c) :
        Fin (7 * a * b * c) → Fin (2 * a) × Fin (2 * b) → R) =
      fun r p ↦ strassenBlockVecU r (p.2, p.1) := rfl

/-- Pointwise evaluation of `PaperLib.Matrix.strassenBlockTransposeVecU`. -/
@[simp, grind =]
theorem strassenBlockTransposeVecU_apply {a b c : ℕ} {R : Type*} [CommRing R]
    (r : Fin (7 * a * b * c)) (p : Fin (2 * a) × Fin (2 * b)) :
    strassenBlockTransposeVecU (a := a) (b := b) (c := c) (R := R) r p =
      strassenBlockVecU r (p.2, p.1) := rfl

private def blockRankEquiv (a b c : ℕ) :
    ((Fin 7 × Fin a) × Fin b) × Fin c ≃ Fin (7 * a * b * c) :=
  (((finProdFinEquiv (m := 7) (n := a)).prodCongr (Equiv.refl (Fin b))).trans
    finProdFinEquiv).prodCongr (Equiv.refl (Fin c)) |>.trans finProdFinEquiv

private lemma sum_fin2_prod_ite {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid R]
    (a0 : α) (b0 : β) (f : Fin 2 → α → Fin 2 → β → R) :
    (∑ x : (Fin 2 × α) × (Fin 2 × β),
      if x.1.2 = a0 ∧ x.2.2 = b0 then f x.1.1 x.1.2 x.2.1 x.2.2 else 0) =
      ∑ p : Fin 2, ∑ q : Fin 2, f p a0 q b0 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : Fin 2 × α,
      (∑ y : Fin 2 × β, if x.2 = a0 ∧ y.2 = b0 then f x.1 x.2 y.1 y.2 else 0) =
        if x.2 = a0 then ∑ q : Fin 2, f x.1 a0 q b0 else 0 := by
    intro ⟨p, a⟩
    by_cases ha : a = a0
    · subst ha
      simp [Fintype.sum_prod_type]
    · simp [ha]
  simp_rw [h1, Fintype.sum_prod_type]
  simp

private lemma sum_strassenBlockVecU_mul {a b c : ℕ} {R : Type*} [CommRing R]
    (s : Fin 7) (i0 : Fin a) (j0 : Fin b) (k0 : Fin c)
    (A : Matrix (Fin (2 * a)) (Fin (2 * b)) R) :
    (∑ p : Fin (2 * b) × Fin (2 * a),
      strassenBlockVecU (blockRankEquiv a b c (((s, i0), j0), k0)) p * A p.2 p.1) =
      ∑ q : Fin 2, ∑ p2 : Fin 2,
        strassenVecU s (q, p2) * A (finProdFinEquiv (p2, i0)) (finProdFinEquiv (q, j0)) := by
  rw [← ((finProdFinEquiv (m := 2) (n := b)).prodCongr
    (finProdFinEquiv (m := 2) (n := a))).sum_comp]
  refine Eq.trans ?_ (sum_fin2_prod_ite j0 i0 fun q j p2 i ↦
    strassenVecU s (q, p2) * A (finProdFinEquiv (p2, i)) (finProdFinEquiv (q, j)))
  refine Finset.sum_congr rfl fun ⟨⟨q, j⟩, ⟨p2, i⟩⟩ _ ↦ ?_
  simp only [strassenBlockVecU, blockRankEquiv, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.symm_apply_apply]
  by_cases h : i = i0 ∧ j = j0
  · simp [h]
  · have h' : ¬ (j = j0 ∧ i = i0) := fun ⟨hj, hi⟩ ↦ h ⟨hi, hj⟩
    simp [h, h']

private lemma sum_strassenBlockVecV_mul {a b c : ℕ} {R : Type*} [CommRing R]
    (s : Fin 7) (i0 : Fin a) (j0 : Fin b) (k0 : Fin c)
    (B : Matrix (Fin (2 * b)) (Fin (2 * c)) R) :
    (∑ p : Fin (2 * c) × Fin (2 * b),
      strassenBlockVecV (blockRankEquiv a b c (((s, i0), j0), k0)) p * B p.2 p.1) =
      ∑ t : Fin 2, ∑ q' : Fin 2,
        strassenVecV s (t, q') * B (finProdFinEquiv (q', j0)) (finProdFinEquiv (t, k0)) := by
  rw [← ((finProdFinEquiv (m := 2) (n := c)).prodCongr
    (finProdFinEquiv (m := 2) (n := b))).sum_comp]
  refine Eq.trans ?_ (sum_fin2_prod_ite k0 j0 fun t k q' j ↦
    strassenVecV s (t, q') * B (finProdFinEquiv (q', j)) (finProdFinEquiv (t, k)))
  refine Finset.sum_congr rfl fun ⟨⟨t, k⟩, ⟨q', j⟩⟩ _ ↦ ?_
  simp only [strassenBlockVecV, blockRankEquiv, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.symm_apply_apply]
  by_cases h : j = j0 ∧ k = k0
  · simp [h]
  · have h' : ¬ (k = k0 ∧ j = j0) := fun ⟨hk, hj⟩ ↦ h ⟨hj, hk⟩
    simp [h, h']

private lemma strassenBlockVecW_apply_block {a b c : ℕ} {R : Type*} [CommRing R]
    (s : Fin 7) (i0 : Fin a) (j0 : Fin b) (k0 : Fin c)
    (pA : Fin 2 × Fin a) (tC : Fin 2 × Fin c) :
    strassenBlockVecW (a := a) (b := b) (c := c) (R := R)
      (blockRankEquiv a b c (((s, i0), j0), k0))
      (finProdFinEquiv tC, finProdFinEquiv pA) =
      if pA.2 = i0 ∧ tC.2 = k0 then strassenVecW s (tC.1, pA.1) else 0 := by
  simp only [strassenBlockVecW, blockRankEquiv, Equiv.symm_apply_apply]

/-- Blockwise/Kronecker `7 * a * b * c` rank-one bilinear maps sum to
`mulBilin (Fin (2 * a)) (Fin (2 * b)) (Fin (2 * c)) R`. -/
theorem sum_vecRankOne_strassenBlock_eq_mulBilin (a b c : ℕ) (R : Type*) [CommRing R] :
    ∑ r : Fin (7 * a * b * c),
      vecRankOne (strassenBlockVecU r) (strassenBlockVecV r) (strassenBlockVecW r) =
        mulBilin (Fin (2 * a)) (Fin (2 * b)) (Fin (2 * c)) R := by
  ext A B rowC colC
  simp only [_root_.LinearMap.sum_apply, vecRankOne_apply, _root_.Matrix.sum_apply,
    _root_.Matrix.smul_apply, smul_eq_mul, vecEquiv_symm_apply, mulBilin_apply]
  obtain ⟨pA, hrow⟩ : ∃ pA : Fin 2 × Fin a, finProdFinEquiv pA = rowC :=
    (finProdFinEquiv (m := 2) (n := a)).surjective rowC
  obtain ⟨tC, hcol⟩ : ∃ tC : Fin 2 × Fin c, finProdFinEquiv tC = colC :=
    (finProdFinEquiv (m := 2) (n := c)).surjective colC
  subst hrow hcol
  rw [← (blockRankEquiv a b c).sum_comp]
  let G : Fin 7 → Fin b → R := fun s j0 ↦
    ((∑ q : Fin 2, ∑ p2 : Fin 2,
        strassenVecU s (q, p2) *
          A (finProdFinEquiv (p2, pA.2)) (finProdFinEquiv (q, j0))) *
      (∑ t : Fin 2, ∑ q' : Fin 2,
        strassenVecV s (t, q') *
          B (finProdFinEquiv (q', j0)) (finProdFinEquiv (t, tC.2)))) *
      strassenVecW s (tC.1, pA.1)
  have hterm : ∀ idx : ((Fin 7 × Fin a) × Fin b) × Fin c,
      ((∑ p : Fin (2 * b) × Fin (2 * a),
          strassenBlockVecU (blockRankEquiv a b c idx) p * A p.2 p.1) *
        (∑ q : Fin (2 * c) × Fin (2 * b),
          strassenBlockVecV (blockRankEquiv a b c idx) q * B q.2 q.1)) *
        strassenBlockVecW (blockRankEquiv a b c idx)
          (finProdFinEquiv tC, finProdFinEquiv pA) =
      if idx.1.1.2 = pA.2 ∧ idx.2 = tC.2 then G idx.1.1.1 idx.1.2 else 0 := by
    intro ⟨⟨⟨s, i0⟩, j0⟩, k0⟩
    rw [sum_strassenBlockVecU_mul, sum_strassenBlockVecV_mul, strassenBlockVecW_apply_block]
    by_cases h : pA.2 = i0 ∧ tC.2 = k0
    · obtain ⟨hi, hk⟩ := h
      subst hi hk
      simp [G]
    · have h' : ¬ (i0 = pA.2 ∧ k0 = tC.2) := fun ⟨hi, hk⟩ ↦ h ⟨hi.symm, hk.symm⟩
      simp [h, h']
  simp_rw [hterm, Fintype.sum_prod_type]
  have hk_sum : ∀ s : Fin 7, ∀ i0 : Fin a, ∀ j0 : Fin b,
      (∑ k0 : Fin c, if i0 = pA.2 ∧ k0 = tC.2 then G s j0 else 0) =
        if i0 = pA.2 then G s j0 else 0 := by
    intro s i0 j0
    by_cases hi : i0 = pA.2 <;> simp [hi]
  simp_rw [hk_sum]
  have hi_sum : ∀ s : Fin 7,
      (∑ i0 : Fin a, ∑ j0 : Fin b, if i0 = pA.2 then G s j0 else 0) =
        ∑ j0 : Fin b, G s j0 := fun s ↦ by simp
  simp_rw [hi_sum]
  rw [Finset.sum_comm]
  have hblock : ∀ j0 : Fin b,
      (∑ s : Fin 7, G s j0) =
        ∑ q : Fin 2,
          A (finProdFinEquiv pA) (finProdFinEquiv (q, j0)) *
            B (finProdFinEquiv (q, j0)) (finProdFinEquiv tC) := by
    intro j0
    let A' : Matrix (Fin 2) (Fin 2) R :=
      _root_.Matrix.of fun p2 q ↦ A (finProdFinEquiv (p2, pA.2)) (finProdFinEquiv (q, j0))
    let B' : Matrix (Fin 2) (Fin 2) R :=
      _root_.Matrix.of fun q' t ↦ B (finProdFinEquiv (q', j0)) (finProdFinEquiv (t, tC.2))
    have h2 := DFunLike.congr_fun
      (DFunLike.congr_fun (sum_vecRankOne_strassen_eq_mulBilin R) A') B'
    have hent := congr_arg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M pA.1 tC.1) h2
    simpa [G, A', B', _root_.Matrix.sum_apply, vecRankOne_apply, _root_.Matrix.smul_apply,
      smul_eq_mul, vecEquiv_symm_apply, mulBilin_apply, _root_.Matrix.mul_apply,
      Fintype.sum_prod_type] using hent
  simp_rw [hblock]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun qj : Fin 2 × Fin b ↦
    A (finProdFinEquiv pA) (finProdFinEquiv qj) *
      B (finProdFinEquiv qj) (finProdFinEquiv tC)), _root_.Matrix.mul_apply]
  exact Fintype.sum_equiv (finProdFinEquiv (m := 2) (n := b)) _ _ fun _ ↦ rfl

/-- `(2 * a) × (2 * b) × (2 * c)` matrix multiplication admits a rank-`(7 * a * b * c)` tensor
decomposition over any commutative ring `R`. -/
theorem hasRankDecomp_mulBilin_two_mul (a b c : ℕ) (R : Type*) [CommRing R] :
    LinearMap.BilinMap.HasRankDecomp
      (mulBilin (Fin (2 * a)) (Fin (2 * b)) (Fin (2 * c)) R) (7 * a * b * c) :=
  hasRankDecomp_of_sum_vecRankOne strassenBlockVecU strassenBlockVecV strassenBlockVecW
    (sum_vecRankOne_strassenBlock_eq_mulBilin a b c R)

/-- The bilinear tensor rank of `(2 * a) × (2 * b) × (2 * c)` matrix multiplication over any
commutative ring `R` is at most `7 * a * b * c`. -/
theorem tensorRank_mulBilin_two_mul_le (a b c : ℕ) (R : Type*) [CommRing R] :
    LinearMap.BilinMap.tensorRank
      (mulBilin (Fin (2 * a)) (Fin (2 * b)) (Fin (2 * c)) R) ≤ 7 * a * b * c :=
  LinearMap.BilinMap.tensorRank_le_of_hasRankDecomp (hasRankDecomp_mulBilin_two_mul a b c R)

/-- Transposed blockwise/Kronecker `7 * a * b * c` rank-one bilinear maps sum to
`transposeMulBilin (Fin (2 * b)) (Fin (2 * a)) (Fin (2 * c)) R`. -/
theorem sum_vecRankOne_strassenBlock_eq_transposeMulBilin (a b c : ℕ) (R : Type*) [CommRing R] :
    ∑ r : Fin (7 * a * b * c),
      vecRankOne (strassenBlockTransposeVecU r) (strassenBlockVecV r) (strassenBlockVecW r) =
        transposeMulBilin (Fin (2 * b)) (Fin (2 * a)) (Fin (2 * c)) R := by
  ext A B rowC colC
  have hterm : ∀ r : Fin (7 * a * b * c),
      vecRankOne (strassenBlockTransposeVecU r) (strassenBlockVecV r) (strassenBlockVecW r) A B =
        vecRankOne (strassenBlockVecU r) (strassenBlockVecV r) (strassenBlockVecW r) Aᵀ B :=
    fun r ↦ vecRankOne_transpose_left
      (strassenBlockVecU r) (strassenBlockVecV r) (strassenBlockVecW r) A B
  have hsum := DFunLike.congr_fun
    (DFunLike.congr_fun (sum_vecRankOne_strassenBlock_eq_mulBilin a b c R) Aᵀ) B
  have hent := congr_arg (fun M : Matrix (Fin (2 * a)) (Fin (2 * c)) R ↦ M rowC colC) hsum
  simpa [hterm] using hent

/-- Transpose-left `(2 * b) × (2 * a) × (2 * c)` matrix multiplication admits a
rank-`(7 * a * b * c)` tensor decomposition over any commutative ring `R`. -/
theorem hasRankDecomp_transposeMulBilin_two_mul (a b c : ℕ) (R : Type*) [CommRing R] :
    LinearMap.BilinMap.HasRankDecomp
      (transposeMulBilin (Fin (2 * b)) (Fin (2 * a)) (Fin (2 * c)) R) (7 * a * b * c) :=
  hasRankDecomp_of_sum_vecRankOne
    strassenBlockTransposeVecU strassenBlockVecV strassenBlockVecW
    (sum_vecRankOne_strassenBlock_eq_transposeMulBilin a b c R)

/-- The bilinear tensor rank of transpose-left `(2 * b) × (2 * a) × (2 * c)` matrix
multiplication over any commutative ring `R` is at most `7 * a * b * c`. -/
theorem tensorRank_transposeMulBilin_two_mul_le (a b c : ℕ) (R : Type*) [CommRing R] :
    LinearMap.BilinMap.tensorRank
      (transposeMulBilin (Fin (2 * b)) (Fin (2 * a)) (Fin (2 * c)) R) ≤ 7 * a * b * c :=
  LinearMap.BilinMap.tensorRank_le_of_hasRankDecomp
    (hasRankDecomp_transposeMulBilin_two_mul a b c R)

end BlockStrassen

end PaperLib.Matrix
