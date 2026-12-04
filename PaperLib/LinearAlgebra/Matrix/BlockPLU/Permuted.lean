/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.BlockPLU.Basic
public import PaperLib.LinearAlgebra.TubalTensor.Algebra
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Permutation Matrices and Block `PLU` Factorizations

When one or more leading block minors of a nonsingular matrix `M` fail to be units, row
permutations restore factorizability. Building on `Matrix.IsPermMatrix` from
`PaperLib.LinearAlgebra.TubalTensor.Algebra` and block `LU` factorizations from
`PaperLib.LinearAlgebra.Matrix.BlockPLU.Basic`, this module develops inverse/transposition and
unit identities for permutation matrices (`PaperLib.Matrix.permMatrix_inv`,
`PaperLib.Matrix.IsPermMatrix.isUnit`), block `PLU` and scalar `PLU` factorizations
(`PaperLib.Matrix.IsUnitBlockPLU`, `PaperLib.Matrix.IsBlockPLU`, `PaperLib.Matrix.HasBlockPLU`,
`PaperLib.Matrix.IsUnitPLU`, `PaperLib.Matrix.IsPLU`, `PaperLib.Matrix.HasPLU`), universal
existence of `PLU` and monotone block `PLU` factorizations for nonsingular matrices over arbitrary
fields, topological openness of the block `PLU` locus over nontrivially normed fields, and explicit
`2 × 2` and `3 × 3` rational witnesses. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.IsUnitBlockPLU`, `PaperLib.Matrix.IsBlockPLU`, `PaperLib.Matrix.HasBlockPLU`:
  unit-lower and general block `PLU` factorizations and factorizability predicate.
* `PaperLib.Matrix.IsUnitPLU`, `PaperLib.Matrix.IsPLU`, `PaperLib.Matrix.HasPLU`: scalar `PLU`
  factorizations (`b = id`).
* `PaperLib.Matrix.swapMatrix2Rat`, `PaperLib.Matrix.blockWitness3Rat`: concrete `2 × 2` and
  `3 × 3` rational matrices separating unpermuted `LU` / block `LU` from `PLU` and block `PLU`.

## Main results

* `PaperLib.Matrix.isPermMatrix_transpose_iff`, `PaperLib.Matrix.permMatrix_inv`,
  `PaperLib.Matrix.IsPermMatrix.isUnit`, `PaperLib.Matrix.IsPermMatrix.inv_mul`,
  `PaperLib.Matrix.IsPermMatrix.mul_inv`: transposition equivalence, explicit inverse permutation
  formula, and unit/inverse identities for permutation matrices.
* `PaperLib.Matrix.exists_isUnitBlockPLU_iff_hasBlockPLU`,
  `PaperLib.Matrix.exists_isBlockPLU_iff_hasBlockPLU`,
  `PaperLib.Matrix.hasBlockPLU_iff_forall_isUnit_det`, `PaperLib.Matrix.eq_of_isUnitBlockPLU`,
  `PaperLib.Matrix.hasBlockPLU_mul_right_iff`, `PaperLib.Matrix.HasPLU.hasBlockPLU_of_monotone`:
  characterizations, uniqueness for fixed `P`, right-multiplication invariance, and monotone
  coarsening.
* `PaperLib.Matrix.exists_perm_hasLU_of_isUnit_det`, `PaperLib.Matrix.exists_hasPLU_of_isUnit_det`,
  `PaperLib.Matrix.exists_perm_hasBlockLU_of_isUnit_det`,
  `PaperLib.Matrix.exists_perm_hasBlockPLU_of_isUnit_det`: universal existence of scalar `PLU` and
  monotone block `PLU` factorizations for nonsingular matrices on `Fin p` over any field.
* `PaperLib.Matrix.isOpen_hasBlockPLU`, `PaperLib.Matrix.isOpen_hasBlockLU`: topological openness
  of the nonsingular block `PLU` and block `LU` loci over nontrivially normed fields.
* `PaperLib.Matrix.not_hasLU_swapMatrix2Rat`, `PaperLib.Matrix.hasPLU_swapMatrix2Rat`,
  `PaperLib.Matrix.not_hasBlockLU_blockWitness3Rat`,
  `PaperLib.Matrix.hasBlockPLU_blockWitness3Rat`: concrete rational separation theorems.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, 2013, `doi:10.56021/9781421407944`, ISBN 978-1-4214-0794-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge,
  2012, `doi:10.1017/cbo9781139020411`, ISBN 978-0-521-54823-6.

## Tags

permutation matrix, PLU factorization, block PLU factorization, Schur complement, leading minor
-/

public section

open OrderDual

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Permutation matrix transposition, inverse, and unit identities -/

section PermMatrix

/-- Transposition preserves permutation matrices (`Pᵀ` is a permutation matrix iff `P` is). -/
theorem isPermMatrix_transpose_iff {m R : Type*} [DecidableEq m] [Zero R] [One R]
    {P : Matrix m m R} : Pᵀ.IsPermMatrix ↔ P.IsPermMatrix :=
  ⟨fun h ↦ transpose_transpose P ▸ h.transpose, _root_.Matrix.IsPermMatrix.transpose⟩

section CommRing

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

private lemma permMatrix_inv_mul (σ : Equiv.Perm m) :
    (σ⁻¹).permMatrix R * σ.permMatrix R = 1 := by
  rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Over a commutative ring, `(σ.permMatrix R)⁻¹ = (σ⁻¹).permMatrix R`. -/
theorem permMatrix_inv (σ : Equiv.Perm m) :
    (σ.permMatrix R)⁻¹ = (σ⁻¹).permMatrix R :=
  inv_eq_left_inv (permMatrix_inv_mul σ)

/-- Every permutation matrix over a commutative ring is a unit in `Matrix m m R`. -/
theorem IsPermMatrix.isUnit {P : Matrix m m R} (hP : P.IsPermMatrix) : IsUnit P :=
  (isUnit_iff_isUnit_det P).mpr hP.isUnit_det

/-- Left-multiplying a permutation matrix by its nonsingular inverse gives the identity. -/
theorem IsPermMatrix.inv_mul {P : Matrix m m R} (hP : P.IsPermMatrix) : P⁻¹ * P = 1 :=
  nonsing_inv_mul P hP.isUnit_det

/-- Right-multiplying a permutation matrix by its nonsingular inverse gives the identity. -/
theorem IsPermMatrix.mul_inv {P : Matrix m m R} (hP : P.IsPermMatrix) : P * P⁻¹ = 1 :=
  mul_nonsing_inv P hP.isUnit_det

end CommRing

end PermMatrix

/-! ### 2. Block `PLU` and scalar `PLU` factorizations -/

section BlockPLU

section Defs

variable {m R α : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R] [LT α]

/-- A square matrix `M` has *unit-lower block `PLU` factorization* `(P, L, U)` for a ranking
`b : m → α` if `P` is a permutation matrix, `L` is block lower unitriangular
(`L.BlockUnitriangular (toDual ∘ b)`), `U` is block upper triangular (`U.BlockTriangular b`), and
`M = P * L * U`. -/
@[expose]
def IsUnitBlockPLU (b : m → α) (M P L U : Matrix m m R) : Prop :=
  P.IsPermMatrix ∧ L.BlockUnitriangular (toDual ∘ b) ∧ U.BlockTriangular b ∧ M = P * L * U

/-- Definitional unfolding of `PaperLib.Matrix.IsUnitBlockPLU`. -/
theorem isUnitBlockPLU_def (b : m → α) (M P L U : Matrix m m R) :
    IsUnitBlockPLU b M P L U =
      (P.IsPermMatrix ∧ L.BlockUnitriangular (toDual ∘ b) ∧
        U.BlockTriangular b ∧ M = P * L * U) := by rfl

/-- Characterization of `PaperLib.Matrix.IsUnitBlockPLU` in terms of its four conditions. -/
@[grind =]
theorem isUnitBlockPLU_iff {b : m → α} {M P L U : Matrix m m R} :
    IsUnitBlockPLU b M P L U ↔
      P.IsPermMatrix ∧ L.BlockUnitriangular (toDual ∘ b) ∧
        U.BlockTriangular b ∧ M = P * L * U := by rfl

/-- Permutation-matrix projection of `PaperLib.Matrix.IsUnitBlockPLU`. -/
theorem IsUnitBlockPLU.isPermMatrix {b : m → α} {M P L U : Matrix m m R}
    (h : IsUnitBlockPLU b M P L U) : P.IsPermMatrix := h.1

/-- Lower-factor projection of `PaperLib.Matrix.IsUnitBlockPLU`. -/
theorem IsUnitBlockPLU.blockUnitriangular_lower {b : m → α} {M P L U : Matrix m m R}
    (h : IsUnitBlockPLU b M P L U) : L.BlockUnitriangular (toDual ∘ b) := h.2.1

/-- Upper-factor projection of `PaperLib.Matrix.IsUnitBlockPLU`. -/
theorem IsUnitBlockPLU.blockTriangular_upper {b : m → α} {M P L U : Matrix m m R}
    (h : IsUnitBlockPLU b M P L U) : U.BlockTriangular b := h.2.2.1

/-- Multiplicative identity of `PaperLib.Matrix.IsUnitBlockPLU`. -/
theorem IsUnitBlockPLU.eq_mul {b : m → α} {M P L U : Matrix m m R}
    (h : IsUnitBlockPLU b M P L U) : M = P * L * U := h.2.2.2

/-- A square matrix `M` has *general block `PLU` factorization* `(P, L, U)` for a ranking
`b : m → α` if `P` is a permutation matrix, `L` is block lower triangular
(`L.BlockTriangular (toDual ∘ b)`), `U` is block upper triangular (`U.BlockTriangular b`), and
`M = P * L * U`. -/
@[expose]
def IsBlockPLU (b : m → α) (M P L U : Matrix m m R) : Prop :=
  P.IsPermMatrix ∧ L.BlockTriangular (toDual ∘ b) ∧ U.BlockTriangular b ∧ M = P * L * U

/-- Definitional unfolding of `PaperLib.Matrix.IsBlockPLU`. -/
theorem isBlockPLU_def (b : m → α) (M P L U : Matrix m m R) :
    IsBlockPLU b M P L U =
      (P.IsPermMatrix ∧ L.BlockTriangular (toDual ∘ b) ∧
        U.BlockTriangular b ∧ M = P * L * U) := by rfl

/-- Characterization of `PaperLib.Matrix.IsBlockPLU` in terms of its four conditions. -/
@[grind =]
theorem isBlockPLU_iff {b : m → α} {M P L U : Matrix m m R} :
    IsBlockPLU b M P L U ↔
      P.IsPermMatrix ∧ L.BlockTriangular (toDual ∘ b) ∧
        U.BlockTriangular b ∧ M = P * L * U := by rfl

/-- Permutation-matrix projection of `PaperLib.Matrix.IsBlockPLU`. -/
theorem IsBlockPLU.isPermMatrix {b : m → α} {M P L U : Matrix m m R}
    (h : IsBlockPLU b M P L U) : P.IsPermMatrix := h.1

/-- Lower-factor projection of `PaperLib.Matrix.IsBlockPLU`. -/
theorem IsBlockPLU.blockTriangular_lower {b : m → α} {M P L U : Matrix m m R}
    (h : IsBlockPLU b M P L U) : L.BlockTriangular (toDual ∘ b) := h.2.1

/-- Upper-factor projection of `PaperLib.Matrix.IsBlockPLU`. -/
theorem IsBlockPLU.blockTriangular_upper {b : m → α} {M P L U : Matrix m m R}
    (h : IsBlockPLU b M P L U) : U.BlockTriangular b := h.2.2.1

/-- Multiplicative identity of `PaperLib.Matrix.IsBlockPLU`. -/
theorem IsBlockPLU.eq_mul {b : m → α} {M P L U : Matrix m m R}
    (h : IsBlockPLU b M P L U) : M = P * L * U := h.2.2.2

/-- Every unit-lower block `PLU` factorization is a general block `PLU` factorization. -/
theorem IsUnitBlockPLU.isBlockPLU {b : m → α} {M P L U : Matrix m m R}
    (h : IsUnitBlockPLU b M P L U) : IsBlockPLU b M P L U :=
  ⟨h.1, h.2.1.blockTriangular, h.2.2.1, h.2.2.2⟩

end Defs

/-- The identity matrix has trivial unit-lower block `PLU` factorization `(1, 1, 1)`. -/
theorem isUnitBlockPLU_one {m R α : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    [Preorder α] (b : m → α) : IsUnitBlockPLU b (1 : Matrix m m R) 1 1 1 :=
  ⟨isPermMatrix_one, blockUnitriangular_one, blockTriangular_one, by simp⟩

/-- Composing the ranking with a strictly monotone map leaves `PaperLib.Matrix.IsUnitBlockPLU`
unchanged. -/
theorem isUnitBlockPLU_comp_iff_of_strictMono {m R α β : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] [LinearOrder α] [Preorder β] {b : m → α} {κ : α → β} (hκ : StrictMono κ)
    {M P L U : Matrix m m R} :
    IsUnitBlockPLU (κ ∘ b) M P L U ↔ IsUnitBlockPLU b M P L U := by
  have hdual : StrictMono (toDual ∘ κ ∘ ofDual) := fun _ _ h ↦
    toDual_lt_toDual.mpr (hκ (ofDual_lt_ofDual.mp h))
  have hcomp : toDual ∘ (κ ∘ b) = (toDual ∘ κ ∘ ofDual) ∘ (toDual ∘ b) := rfl
  rw [isUnitBlockPLU_iff, isUnitBlockPLU_iff, hcomp,
    blockUnitriangular_comp_iff_of_strictMono hdual,
    blockTriangular_comp_iff_of_strictMono hκ]

section CommRing

variable {m R α : Type*} [Fintype m] [DecidableEq m] [CommRing R]

private lemma eq_mul_iff_inv_mul_eq {M P L U : Matrix m m R} (hP : P.IsPermMatrix) :
    M = P * L * U ↔ P⁻¹ * M = L * U := by
  refine ⟨fun hM ↦ ?_, fun hPM ↦ ?_⟩
  · calc
      P⁻¹ * M = (P⁻¹ * P) * (L * U) := by rw [hM, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc]
      _ = L * U := by rw [IsPermMatrix.inv_mul hP, _root_.Matrix.one_mul]
  · calc
      M = P * (P⁻¹ * M) := by rw [← _root_.Matrix.mul_assoc, IsPermMatrix.mul_inv hP,
        _root_.Matrix.one_mul]
      _ = P * L * U := by rw [hPM, _root_.Matrix.mul_assoc]

/-- A square matrix `M` *admits a block `PLU` factorization* with permutation matrix `P` for a
ranking `b : m → α` when `P` is a permutation matrix and `(P⁻¹ * M).HasBlockLU b`. -/
@[expose]
def HasBlockPLU [LT α] (b : m → α) (M P : Matrix m m R) : Prop :=
  P.IsPermMatrix ∧ (P⁻¹ * M).HasBlockLU b

/-- Definitional unfolding of `PaperLib.Matrix.HasBlockPLU`. -/
theorem hasBlockPLU_def [LT α] (b : m → α) (M P : Matrix m m R) :
    HasBlockPLU b M P = (P.IsPermMatrix ∧ (P⁻¹ * M).HasBlockLU b) := by rfl

/-- Characterization of `PaperLib.Matrix.HasBlockPLU`. -/
@[grind =]
theorem hasBlockPLU_iff [LT α] {b : m → α} {M P : Matrix m m R} :
    HasBlockPLU b M P ↔ P.IsPermMatrix ∧ (P⁻¹ * M).HasBlockLU b := by rfl

/-- Permutation-matrix projection of `PaperLib.Matrix.HasBlockPLU`. -/
theorem HasBlockPLU.isPermMatrix [LT α] {b : m → α} {M P : Matrix m m R}
    (h : HasBlockPLU b M P) : P.IsPermMatrix := h.1

/-- Factorizability projection `(P⁻¹ * M).HasBlockLU b` of `PaperLib.Matrix.HasBlockPLU`. -/
theorem HasBlockPLU.hasBlockLU_inv_mul [LT α] {b : m → α} {M P : Matrix m m R}
    (h : HasBlockPLU b M P) : (P⁻¹ * M).HasBlockLU b := h.2

/-- Every unit-lower block `PLU` factorization witnesses `PaperLib.Matrix.HasBlockPLU`. -/
theorem IsUnitBlockPLU.hasBlockPLU [LT α] {b : m → α} {M P L U : Matrix m m R}
    (h : IsUnitBlockPLU b M P L U) : HasBlockPLU b M P :=
  ⟨h.1, hasBlockLU_iff.mpr
    ⟨L, U, isUnitBlockLU_iff.mpr ⟨h.2.1, h.2.2.1, (eq_mul_iff_inv_mul_eq h.1).mp h.2.2.2⟩⟩⟩

/-- The identity matrix admits a block `PLU` factorization with `P = 1` for any preorder
ranking. -/
theorem hasBlockPLU_one [Preorder α] (b : m → α) :
    HasBlockPLU b (1 : Matrix m m R) 1 :=
  ⟨isPermMatrix_one, by simp⟩

/-- Composing the ranking with a strictly monotone map leaves `PaperLib.Matrix.HasBlockPLU`
unchanged. -/
theorem hasBlockPLU_comp_iff_of_strictMono [LinearOrder α] {β : Type*} [Preorder β]
    {b : m → α} {κ : α → β} (hκ : StrictMono κ) {M P : Matrix m m R} :
    HasBlockPLU (κ ∘ b) M P ↔ HasBlockPLU b M P := by
  simp only [hasBlockPLU_iff, hasBlockLU_comp_iff_of_strictMono hκ]

/-- `IsUnitBlockPLU b M P L U` is equivalent to `P.IsPermMatrix ∧ (P⁻¹ * M).IsUnitBlockLU b L U`. -/
theorem isUnitBlockPLU_iff_inv_mul [LT α] {b : m → α} {M P L U : Matrix m m R} :
    IsUnitBlockPLU b M P L U ↔ P.IsPermMatrix ∧ (P⁻¹ * M).IsUnitBlockLU b L U := by
  rw [isUnitBlockPLU_iff, isUnitBlockLU_iff]
  refine ⟨fun ⟨hP, hL, hU, hM⟩ ↦ ⟨hP, hL, hU, (eq_mul_iff_inv_mul_eq hP).mp hM⟩,
    fun ⟨hP, hL, hU, hPM⟩ ↦ ⟨hP, hL, hU, (eq_mul_iff_inv_mul_eq hP).mpr hPM⟩⟩

/-- `IsBlockPLU b M P L U` is equivalent to
`P.IsPermMatrix ∧ (P⁻¹ * M).IsGeneralBlockLU b L U`. -/
theorem isBlockPLU_iff_inv_mul [LT α] {b : m → α} {M P L U : Matrix m m R} :
    IsBlockPLU b M P L U ↔ P.IsPermMatrix ∧ (P⁻¹ * M).IsGeneralBlockLU b L U := by
  rw [isBlockPLU_iff, isGeneralBlockLU_iff]
  refine ⟨fun ⟨hP, hL, hU, hM⟩ ↦ ⟨hP, hL, hU, (eq_mul_iff_inv_mul_eq hP).mp hM⟩,
    fun ⟨hP, hL, hU, hPM⟩ ↦ ⟨hP, hL, hU, (eq_mul_iff_inv_mul_eq hP).mpr hPM⟩⟩

/-- `M` admits a unit-lower block `PLU` factorization `(P, L, U)` if and only if
`HasBlockPLU b M P`. -/
theorem exists_isUnitBlockPLU_iff_hasBlockPLU [LT α] {b : m → α} {M P : Matrix m m R} :
    (∃ L U, IsUnitBlockPLU b M P L U) ↔ HasBlockPLU b M P := by
  simp only [isUnitBlockPLU_iff_inv_mul, hasBlockPLU_iff, hasBlockLU_iff, exists_and_left]

variable [LinearOrder α] {b : m → α} {M P : Matrix m m R}

/-- **Equivalence of general and unit-lower block `PLU`**: for nonsingular `M` (`IsUnit M.det`),
`(∃ L U, IsBlockPLU b M P L U)` holds if and only if `HasBlockPLU b M P`. -/
theorem exists_isBlockPLU_iff_hasBlockPLU (hM : IsUnit M.det) :
    (∃ L U, IsBlockPLU b M P L U) ↔ HasBlockPLU b M P := by
  refine ⟨fun ⟨L, U, hPLU⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hP, hLU⟩ := isBlockPLU_iff_inv_mul.mp hPLU
    have hPMdet : IsUnit (P⁻¹ * M).det := by
      rw [det_mul]
      exact hP.inv.isUnit_det.mul hM
    exact ⟨hP, (exists_isGeneralBlockLU_iff_hasBlockLU hPMdet).mp ⟨L, U, hLU⟩⟩
  · obtain ⟨L, U, hPLU⟩ := exists_isUnitBlockPLU_iff_hasBlockPLU.mpr h
    exact ⟨L, U, hPLU.isBlockPLU⟩

/-- **Leading-block-minor characterization of `HasBlockPLU`**: for nonsingular `M` (`IsUnit M.det`)
and a permutation matrix `P` (`P.IsPermMatrix`), `HasBlockPLU b M P` holds if and only if every
leading block minor of `P⁻¹ * M` is a unit. -/
theorem hasBlockPLU_iff_forall_isUnit_det (hM : IsUnit M.det) (hP : P.IsPermMatrix) :
    HasBlockPLU b M P ↔
      ∀ i : m, IsUnit ((P⁻¹ * M).toSquareBlockProp fun j ↦ b j ≤ b i).det := by
  have hPMdet : IsUnit (P⁻¹ * M).det := by
    rw [det_mul]
    exact hP.inv.isUnit_det.mul hM
  rw [hasBlockPLU_iff, and_iff_right hP, hasBlockLU_iff_forall_isUnit_det hPMdet]

/-- **Uniqueness of `(L, U)` in `IsUnitBlockPLU`** for nonsingular `M` and fixed `P`. -/
theorem eq_of_isUnitBlockPLU (hM : IsUnit M.det) {L₁ U₁ L₂ U₂ : Matrix m m R}
    (h₁ : IsUnitBlockPLU b M P L₁ U₁) (h₂ : IsUnitBlockPLU b M P L₂ U₂) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  obtain ⟨hP, hLU₁⟩ := isUnitBlockPLU_iff_inv_mul.mp h₁
  obtain ⟨-, hLU₂⟩ := isUnitBlockPLU_iff_inv_mul.mp h₂
  have hPMdet : IsUnit (P⁻¹ * M).det := by
    rw [det_mul]
    exact hP.inv.isUnit_det.mul hM
  exact eq_of_isUnitBlockLU hPMdet hLU₁ hLU₂

/-- **Right-multiplication invariance of `HasBlockPLU`**: multiplying `M` on the right by any
invertible block upper-triangular matrix `Q` leaves `HasBlockPLU b M P` unchanged. -/
theorem hasBlockPLU_mul_right_iff {Q : Matrix m m R} (hQ : Q.BlockTriangular b)
    (hQdet : IsUnit Q.det) :
    HasBlockPLU b (M * Q) P ↔ HasBlockPLU b M P := by
  rw [hasBlockPLU_iff, hasBlockPLU_iff, ← _root_.Matrix.mul_assoc P⁻¹ M Q,
    hasBlockLU_mul_right_iff hQ hQdet]

end CommRing

section ScalarPLU

variable {m R : Type*} [Fintype m] [LinearOrder m]

/-- Scalar *unit-lower `PLU` factorization* (`b = id`). -/
@[expose]
def IsUnitPLU [NonAssocSemiring R] (M P L U : Matrix m m R) : Prop :=
  IsUnitBlockPLU id M P L U

/-- Definitional unfolding of `PaperLib.Matrix.IsUnitPLU`. -/
theorem isUnitPLU_def [NonAssocSemiring R] (M P L U : Matrix m m R) :
    IsUnitPLU M P L U = IsUnitBlockPLU id M P L U := by rfl

/-- Characterization of `PaperLib.Matrix.IsUnitPLU` via entrywise triangularity conditions. -/
@[grind =]
theorem isUnitPLU_iff [NonAssocSemiring R] {M P L U : Matrix m m R} :
    IsUnitPLU M P L U ↔
      P.IsPermMatrix ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
        U.IsUpperTriangular ∧ M = P * L * U := by
  rw [isUnitPLU_def, isUnitBlockPLU_iff, blockUnitriangular_iff]
  refine ⟨fun ⟨hP, ⟨hL, hdiag⟩, hU, hM⟩ ↦ ⟨hP, hL, fun i ↦ by simpa using hdiag rfl, hU, hM⟩,
    fun ⟨hP, hL, hdiag, hU, hM⟩ ↦ ⟨hP, ⟨hL, fun i j hij ↦ ?_⟩, hU, hM⟩⟩
  obtain rfl : i = j := toDual.injective hij
  simpa using hdiag i

/-- Scalar *general `PLU` factorization* (`b = id`). -/
@[expose]
def IsPLU [NonAssocSemiring R] (M P L U : Matrix m m R) : Prop :=
  IsBlockPLU id M P L U

/-- Definitional unfolding of `PaperLib.Matrix.IsPLU`. -/
theorem isPLU_def [NonAssocSemiring R] (M P L U : Matrix m m R) :
    IsPLU M P L U = IsBlockPLU id M P L U := by rfl

/-- Characterization of `PaperLib.Matrix.IsPLU` via lower/upper triangularity conditions. -/
@[grind =]
theorem isPLU_iff [NonAssocSemiring R] {M P L U : Matrix m m R} :
    IsPLU M P L U ↔
      P.IsPermMatrix ∧ L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ M = P * L * U := by
  rw [isPLU_def, isBlockPLU_iff]
  rfl

/-- Every unit-lower scalar `PLU` factorization is a general scalar `PLU` factorization. -/
theorem IsUnitPLU.isPLU [NonAssocSemiring R] {M P L U : Matrix m m R}
    (h : IsUnitPLU M P L U) : IsPLU M P L U := h.isBlockPLU

/-- Scalar `PLU` factorizability (`b = id`). -/
@[expose]
def HasPLU [CommRing R] (M P : Matrix m m R) : Prop :=
  P.IsPermMatrix ∧ (P⁻¹ * M).HasLU

/-- Definitional unfolding of `PaperLib.Matrix.HasPLU`. -/
theorem hasPLU_def [CommRing R] (M P : Matrix m m R) :
    HasPLU M P = (P.IsPermMatrix ∧ (P⁻¹ * M).HasLU) := by rfl

/-- Scalar `PLU` factorizability coincides with `HasBlockPLU` for the identity ranking `id`. -/
theorem hasPLU_iff_hasBlockPLU [CommRing R] {M P : Matrix m m R} :
    HasPLU M P ↔ HasBlockPLU id M P := by
  rw [hasPLU_def, hasBlockPLU_iff, hasLU_iff_hasBlockLU]

/-- Characterization of `PaperLib.Matrix.HasPLU`. -/
@[grind =]
theorem hasPLU_iff [CommRing R] {M P : Matrix m m R} :
    HasPLU M P ↔ P.IsPermMatrix ∧ (P⁻¹ * M).HasLU := by rfl

/-- Permutation-matrix projection of `PaperLib.Matrix.HasPLU`. -/
theorem HasPLU.isPermMatrix [CommRing R] {M P : Matrix m m R} (h : HasPLU M P) :
    P.IsPermMatrix := h.1

/-- Factorizability projection `(P⁻¹ * M).HasLU` of `PaperLib.Matrix.HasPLU`. -/
theorem HasPLU.hasLU_inv_mul [CommRing R] {M P : Matrix m m R} (h : HasPLU M P) :
    (P⁻¹ * M).HasLU := h.2

/-- The identity matrix admits a scalar `PLU` factorization with `P = 1`. -/
theorem hasPLU_one [CommRing R] : HasPLU (1 : Matrix m m R) 1 :=
  ⟨isPermMatrix_one, by simp⟩

/-- `M` admits a unit-lower scalar `PLU` factorization `(P, L, U)` if and only if `HasPLU M P`. -/
theorem exists_isUnitPLU_iff_hasPLU [CommRing R] {M P : Matrix m m R} :
    (∃ L U, IsUnitPLU M P L U) ↔ HasPLU M P := by
  simp only [isUnitPLU_def, exists_isUnitBlockPLU_iff_hasBlockPLU, hasPLU_iff_hasBlockPLU]

/-- Every unit-lower scalar `PLU` factorization witnesses `PaperLib.Matrix.HasPLU`. -/
theorem IsUnitPLU.hasPLU [CommRing R] {M P L U : Matrix m m R} (h : IsUnitPLU M P L U) :
    HasPLU M P :=
  exists_isUnitPLU_iff_hasPLU.mp ⟨L, U, h⟩

/-- For nonsingular `M` (`IsUnit M.det`), general and unit-lower scalar `PLU` factorizability
agree. -/
theorem exists_isPLU_iff_hasPLU [CommRing R] {M P : Matrix m m R} (hM : IsUnit M.det) :
    (∃ L U, IsPLU M P L U) ↔ HasPLU M P := by
  simp only [isPLU_def, exists_isBlockPLU_iff_hasBlockPLU hM, hasPLU_iff_hasBlockPLU]

/-- **Leading-principal-minor characterization of `HasPLU`**: for nonsingular `M` (`IsUnit M.det`)
and a permutation matrix `P` (`P.IsPermMatrix`), `HasPLU M P` holds if and only if every leading
principal minor of `P⁻¹ * M` is a unit. -/
theorem hasPLU_iff_forall_isUnit_det [CommRing R] {M P : Matrix m m R}
    (hM : IsUnit M.det) (hP : P.IsPermMatrix) :
    HasPLU M P ↔ ∀ i : m, IsUnit ((P⁻¹ * M).toSquareBlockProp fun j ↦ j ≤ i).det :=
  hasPLU_iff_hasBlockPLU.trans (hasBlockPLU_iff_forall_isUnit_det hM hP)

/-- **Uniqueness of `(L, U)` in `IsUnitPLU`** for nonsingular `M` and fixed permutation matrix
`P`. -/
theorem eq_of_isUnitPLU [CommRing R] {M P L₁ U₁ L₂ U₂ : Matrix m m R} (hM : IsUnit M.det)
    (h₁ : IsUnitPLU M P L₁ U₁) (h₂ : IsUnitPLU M P L₂ U₂) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  rw [isUnitPLU_def] at h₁ h₂
  exact eq_of_isUnitBlockPLU hM h₁ h₂

/-- **Monotone coarsening for `HasPLU`**: for nonsingular `M` and any monotone block ranking
`b : m → α`, `HasPLU M P` implies `HasBlockPLU b M P`. -/
theorem HasPLU.hasBlockPLU_of_monotone {α : Type*} [CommRing R] [LinearOrder α]
    {M P : Matrix m m R} (hPLU : HasPLU M P) (hM : IsUnit M.det) {b : m → α} (hb : Monotone b) :
    HasBlockPLU b M P := by
  obtain ⟨hP, hLU⟩ := hasPLU_iff.mp hPLU
  have hPMdet : IsUnit (P⁻¹ * M).det := by
    rw [det_mul]
    exact hP.inv.isUnit_det.mul hM
  exact ⟨hP, hLU.hasBlockLU_of_monotone hPMdet hb⟩

end ScalarPLU

end BlockPLU

/-! ### 3. Universal existence of `PLU` and monotone `BlockPLU` over any field -/

section UniversalField

private def schurComplementZero {p : ℕ} {F : Type*} [Field F]
    (M₁ : Matrix (Fin (p + 1)) (Fin (p + 1)) F) : Matrix (Fin p) (Fin p) F :=
  _root_.Matrix.of fun i j ↦ M₁ i.succ j.succ - (M₁ i.succ 0 / M₁ 0 0) * M₁ 0 j.succ

private lemma det_toSquareBlockProp_le_zero {p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) R) :
    (M.toSquareBlockProp fun j ↦ j ≤ (0 : Fin (p + 1))).det = M 0 0 := by
  let _ : Unique {j : Fin (p + 1) // j ≤ 0} :=
    ⟨⟨⟨0, le_rfl⟩⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.le_zero_iff.mp hj)⟩
  rw [det_unique,
    show (default : {j : Fin (p + 1) // j ≤ 0}) = ⟨0, le_rfl⟩ from Subsingleton.elim _ _]
  rfl

private lemma det_submatrix_succ_eq_mul_schurComplementZero {p : ℕ} {F κ : Type*} [Field F]
    [Fintype κ] [DecidableEq κ] {M₁ : Matrix (Fin (p + 1)) (Fin (p + 1)) F} (h00 : M₁ 0 0 ≠ 0)
    (f g : κ → Fin p) :
    (M₁.submatrix (Sum.elim (fun _ : Unit ↦ 0) (Fin.succ ∘ f))
      (Sum.elim (fun _ : Unit ↦ 0) (Fin.succ ∘ g))).det =
      M₁ 0 0 * ((schurComplementZero M₁).submatrix f g).det := by
  let A₀ : Matrix Unit Unit F := _root_.Matrix.of fun _ _ ↦ M₁ 0 0
  let B₁₂ : Matrix Unit κ F := _root_.Matrix.of fun _ b ↦ M₁ 0 (g b).succ
  let C₂₁ : Matrix κ Unit F := _root_.Matrix.of fun a _ ↦ M₁ (f a).succ 0
  let D₂₂ : Matrix κ κ F := M₁.submatrix (Fin.succ ∘ f) (Fin.succ ∘ g)
  let _ : Invertible A₀ :=
    ⟨_root_.Matrix.of fun _ _ ↦ (M₁ 0 0)⁻¹,
      by ext ⟨⟩ ⟨⟩; simp [A₀, _root_.Matrix.mul_apply, inv_mul_cancel₀ h00],
      by ext ⟨⟩ ⟨⟩; simp [A₀, _root_.Matrix.mul_apply, mul_inv_cancel₀ h00]⟩
  have hblocks :
      M₁.submatrix (Sum.elim (fun _ : Unit ↦ 0) (Fin.succ ∘ f))
        (Sum.elim (fun _ : Unit ↦ 0) (Fin.succ ∘ g)) =
      fromBlocks A₀ B₁₂ C₂₁ D₂₂ := by
    ext (⟨⟩ | a) (⟨⟩ | b) <;> rfl
  have hschur : D₂₂ - C₂₁ * ⅟A₀ * B₁₂ = (schurComplementZero M₁).submatrix f g := by
    ext a b
    change M₁ (f a).succ (g b).succ -
        (∑ _ : Unit, (∑ _ : Unit, M₁ (f a).succ 0 * (M₁ 0 0)⁻¹) * M₁ 0 (g b).succ) =
      M₁ (f a).succ (g b).succ - (M₁ (f a).succ 0 / M₁ 0 0) * M₁ 0 (g b).succ
    simp [div_eq_mul_inv]
  have hdetA₀ : A₀.det = M₁ 0 0 := det_unique A₀
  rw [hblocks, det_fromBlocks₁₁, hdetA₀, hschur]

private def liftPermSucc {p : ℕ} (τ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + 1)) where
  toFun := Fin.cases 0 (fun k ↦ (τ k).succ)
  invFun := Fin.cases 0 (fun k ↦ (τ.symm k).succ)
  left_inv x := Fin.cases rfl (fun k ↦ by simp) x
  right_inv x := Fin.cases rfl (fun k ↦ by simp) x

private lemma exists_submatrix_leadingMinors_ne_zero {F : Type*} [Field F] :
    ∀ (p : ℕ) (M : Matrix (Fin p) (Fin p) F), M.det ≠ 0 →
      ∃ π : Equiv.Perm (Fin p),
        ∀ i : Fin p, ((M.submatrix π id).toSquareBlockProp fun j ↦ j ≤ i).det ≠ 0
  | 0, _, _ => ⟨1, fun i ↦ Fin.elim0 i⟩
  | p + 1, M, hM => by
      -- Step 1: Select a nonzero pivot in column 0 and swap it to row 0.
      have hex : ∃ r₀ : Fin (p + 1), M r₀ 0 ≠ 0 := by
        by_contra! hall
        exact hM (det_eq_zero_of_column_eq_zero 0 hall)
      obtain ⟨r₀, hr₀⟩ := hex
      let M₁ : Matrix (Fin (p + 1)) (Fin (p + 1)) F := M.submatrix (Equiv.swap 0 r₀) id
      have h00 : M₁ 0 0 ≠ 0 := by simpa [M₁] using hr₀
      have hM₁det : M₁.det ≠ 0 := by
        have hmul : (Equiv.swap 0 r₀).permMatrix F * M = M₁ :=
          PEquiv.toMatrix_toPEquiv_mul (Equiv.swap 0 r₀) M
        rw [← hmul, det_mul]
        exact mul_ne_zero (isPermMatrix_permMatrix (Equiv.swap 0 r₀)).isUnit_det.ne_zero hM
      -- Step 2: Apply the induction hypothesis to the p × p Schur complement of (0, 0).
      let e₀ : Unit ⊕ Fin p ≃ Fin (p + 1) :=
        { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
          invFun := Fin.cases (Sum.inl ()) Sum.inr
          left_inv := fun x ↦ by cases x <;> rfl
          right_inv := fun x ↦ Fin.cases rfl (fun _ ↦ rfl) x }
      have hdetS_eq : M₁.det = M₁ 0 0 * (schurComplementZero M₁).det := by
        rw [← det_submatrix_equiv_self e₀ M₁]
        simpa [e₀] using det_submatrix_succ_eq_mul_schurComplementZero h00 id id
      have hSdet : (schurComplementZero M₁).det ≠ 0 :=
        right_ne_zero_of_mul (hdetS_eq ▸ hM₁det)
      obtain ⟨τ, hτ⟩ := exists_submatrix_leadingMinors_ne_zero p (schurComplementZero M₁) hSdet
      -- Step 3: Lift τ to Fin (p + 1) and verify all p + 1 leading principal minors.
      refine ⟨(liftPermSucc τ).trans (Equiv.swap 0 r₀), fun idx ↦ ?_⟩
      have hsub : M.submatrix ((liftPermSucc τ).trans (Equiv.swap 0 r₀)) id =
          M₁.submatrix (liftPermSucc τ) id := rfl
      rw [hsub]
      refine Fin.cases ?_ (fun i ↦ ?_) idx
      · rw [det_toSquareBlockProp_le_zero]
        exact h00
      · let ei : Unit ⊕ {j : Fin p // j ≤ i} ≃ {j : Fin (p + 1) // j ≤ i.succ} :=
          { toFun := Sum.elim (fun _ ↦ ⟨0, Fin.zero_le _⟩)
              (fun j ↦ ⟨j.1.succ, Fin.succ_le_succ_iff.mpr j.2⟩)
            invFun := fun x ↦
              Fin.cases (motive := fun y ↦ y ≤ i.succ → Unit ⊕ {j : Fin p // j ≤ i})
                (fun _ ↦ Sum.inl ())
                (fun k hk ↦ Sum.inr ⟨k, Fin.succ_le_succ_iff.mp hk⟩) x.1 x.2
            left_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨j, hj⟩ <;> rfl
            right_inv := fun ⟨x, hx⟩ ↦ by
              cases x using Fin.cases with
              | zero => rfl
              | succ k => rfl }
        rw [← det_submatrix_equiv_self ei]
        have hblk :
            ((M₁.submatrix (liftPermSucc τ) id).toSquareBlockProp fun j ↦ j ≤ i.succ).submatrix
              ei ei =
            M₁.submatrix (Sum.elim (fun _ : Unit ↦ 0) (Fin.succ ∘ τ ∘ Subtype.val))
              (Sum.elim (fun _ : Unit ↦ 0) (Fin.succ ∘ Subtype.val)) := by
          ext (⟨⟩ | ⟨a, ha⟩) (⟨⟩ | ⟨b, hb⟩) <;> rfl
        rw [hblk, det_submatrix_succ_eq_mul_schurComplementZero h00]
        exact mul_ne_zero h00 (hτ i)

/-- **Universal existence of row-permuted `LU` over any field**: for every nonsingular matrix
`M : Matrix (Fin p) (Fin p) F` (`IsUnit M.det`), there exists `σ : Equiv.Perm (Fin p)` such that
`((σ.permMatrix F)⁻¹ * M).HasLU`. -/
theorem exists_perm_hasLU_of_isUnit_det {p : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin p) (Fin p) F} (hM : IsUnit M.det) :
    ∃ σ : Equiv.Perm (Fin p), ((σ.permMatrix F)⁻¹ * M).HasLU := by
  obtain ⟨π, hπ⟩ := exists_submatrix_leadingMinors_ne_zero p M hM.ne_zero
  refine ⟨π⁻¹, hasLU_of_forall_isUnit_det fun i ↦ ?_⟩
  rw [permMatrix_inv, inv_inv, PEquiv.toMatrix_toPEquiv_mul, isUnit_iff_ne_zero]
  exact hπ i

/-- **Universal existence of scalar `PLU` over any field**: every nonsingular matrix
`M : Matrix (Fin p) (Fin p) F` admits a permutation matrix `P` such that `HasPLU M P`. -/
theorem exists_hasPLU_of_isUnit_det {p : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin p) (Fin p) F} (hM : IsUnit M.det) :
    ∃ P : Matrix (Fin p) (Fin p) F, HasPLU M P := by
  obtain ⟨σ, hσ⟩ := exists_perm_hasLU_of_isUnit_det hM
  exact ⟨σ.permMatrix F, isPermMatrix_permMatrix σ, hσ⟩

/-- **Universal existence of row-permuted block `LU` for monotone rankings**: for any monotone
ranking `b : Fin p → α` and nonsingular matrix `M : Matrix (Fin p) (Fin p) F` over a field `F`,
there exists `σ : Equiv.Perm (Fin p)` such that `((σ.permMatrix F)⁻¹ * M).HasBlockLU b`. -/
theorem exists_perm_hasBlockLU_of_isUnit_det {p : ℕ} {F α : Type*} [Field F] [LinearOrder α]
    {b : Fin p → α} (hb : Monotone b) {M : Matrix (Fin p) (Fin p) F} (hM : IsUnit M.det) :
    ∃ σ : Equiv.Perm (Fin p), ((σ.permMatrix F)⁻¹ * M).HasBlockLU b := by
  obtain ⟨σ, hσ⟩ := exists_perm_hasLU_of_isUnit_det hM
  have hdet : IsUnit ((σ.permMatrix F)⁻¹ * M).det := by
    rw [det_mul]
    exact (isPermMatrix_permMatrix σ).inv.isUnit_det.mul hM
  exact ⟨σ, hσ.hasBlockLU_of_monotone hdet hb⟩

/-- **Universal existence of `BlockPLU` for monotone rankings over any field**: for any monotone
ranking `b : Fin p → α` and nonsingular matrix `M : Matrix (Fin p) (Fin p) F` over a field `F`,
there exists a permutation matrix `P` such that `HasBlockPLU b M P`. -/
theorem exists_perm_hasBlockPLU_of_isUnit_det {p : ℕ} {F α : Type*} [Field F] [LinearOrder α]
    {b : Fin p → α} (hb : Monotone b) {M : Matrix (Fin p) (Fin p) F} (hM : IsUnit M.det) :
    ∃ P : Matrix (Fin p) (Fin p) F, HasBlockPLU b M P := by
  obtain ⟨σ, hσ⟩ := exists_perm_hasBlockLU_of_isUnit_det hb hM
  exact ⟨σ.permMatrix F, isPermMatrix_permMatrix σ, hσ⟩

end UniversalField

/-! ### 4. Topological openness over nontrivially normed fields -/

section Openness

/-- **Topological openness of the nonsingular `BlockPLU` locus**: over any nontrivially normed
field `𝕜` (in particular `ℝ` or `ℂ`), for a fixed permutation matrix `P` and ranking `b : m → α`,
the set `{M : Matrix m m 𝕜 | IsUnit M.det ∧ HasBlockPLU b M P}` is open. -/
theorem isOpen_hasBlockPLU {m α 𝕜 : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    [NontriviallyNormedField 𝕜] (b : m → α) {P : Matrix m m 𝕜} (hP : P.IsPermMatrix) :
    IsOpen {M : Matrix m m 𝕜 | IsUnit M.det ∧ HasBlockPLU b M P} := by
  have heq :
      {M : Matrix m m 𝕜 | IsUnit M.det ∧ HasBlockPLU b M P} =
        {M : Matrix m m 𝕜 | M.det ≠ 0} ∩
          ⋂ i : m, {M : Matrix m m 𝕜 |
            ((P⁻¹ * M).toSquareBlockProp fun j ↦ b j ≤ b i).det ≠ 0} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, ← isUnit_iff_ne_zero]
    exact ⟨fun ⟨hM, hPLU⟩ ↦ ⟨hM, (hasBlockPLU_iff_forall_isUnit_det hM hP).mp hPLU⟩,
      fun ⟨hM, hmin⟩ ↦ ⟨hM, (hasBlockPLU_iff_forall_isUnit_det hM hP).mpr hmin⟩⟩
  rw [heq]
  refine IsOpen.inter (isOpen_ne.preimage continuous_id.matrix_det)
    (isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage ?_)
  have hmul : Continuous fun M : Matrix m m 𝕜 ↦ P⁻¹ * M :=
    continuous_const.matrix_mul continuous_id
  have hblk : Continuous fun M : Matrix m m 𝕜 ↦
      (P⁻¹ * M).toSquareBlockProp fun j ↦ b j ≤ b i :=
    continuous_matrix fun a c ↦ (continuous_apply c.1).comp ((continuous_apply a.1).comp hmul)
  exact hblk.matrix_det

/-- **Topological openness of the nonsingular `BlockLU` locus**: over any nontrivially normed
field `𝕜`, `{M : Matrix m m 𝕜 | IsUnit M.det ∧ M.HasBlockLU b}` is open. -/
theorem isOpen_hasBlockLU {m α 𝕜 : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    [NontriviallyNormedField 𝕜] (b : m → α) :
    IsOpen {M : Matrix m m 𝕜 | IsUnit M.det ∧ M.HasBlockLU b} := by
  have heq : {M : Matrix m m 𝕜 | IsUnit M.det ∧ M.HasBlockLU b} =
      {M : Matrix m m 𝕜 | IsUnit M.det ∧ HasBlockPLU b M 1} := by
    ext M
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hasBlockPLU_iff, inv_one, _root_.Matrix.one_mul,
      and_iff_right isPermMatrix_one]
  rw [heq]
  exact isOpen_hasBlockPLU b isPermMatrix_one

end Openness

/-! ### 5. Concrete nontrivial rational `2 × 2` and `3 × 3` counterexamples -/

section Witnesses

/-- The `2 × 2` rational swap matrix `[[0, 1], [1, 0]]`. -/
@[expose]
def swapMatrix2Rat : Matrix (Fin 2) (Fin 2) ℚ :=
  _root_.Matrix.of ![![(0 : ℚ), 1], ![1, 0]]

/-- Definitional unfolding of `PaperLib.Matrix.swapMatrix2Rat`. -/
theorem swapMatrix2Rat_def :
    swapMatrix2Rat = _root_.Matrix.of ![![(0 : ℚ), 1], ![1, 0]] := by rfl

/-- `swapMatrix2Rat` is nonsingular (`det = -1`). -/
theorem isUnit_det_swapMatrix2Rat : IsUnit swapMatrix2Rat.det := by
  rw [swapMatrix2Rat_def, det_fin_two]
  norm_num

/-- `swapMatrix2Rat` does not admit an unpermuted `LU` factorization. -/
theorem not_hasLU_swapMatrix2Rat : ¬ swapMatrix2Rat.HasLU := by
  intro hLU
  have h0 := (hasLU_iff_forall_isUnit_det isUnit_det_swapMatrix2Rat).mp hLU 0
  rw [det_toSquareBlockProp_le_zero] at h0
  exact not_isUnit_zero h0

/-- `swapMatrix2Rat` admits a `PLU` factorization with `P = (Equiv.swap 0 1).permMatrix ℚ`. -/
theorem hasPLU_swapMatrix2Rat :
    HasPLU swapMatrix2Rat ((Equiv.swap 0 1).permMatrix ℚ) := by
  refine ⟨isPermMatrix_permMatrix _, ?_⟩
  have hswap : ((Equiv.swap (0 : Fin 2) 1).permMatrix ℚ)⁻¹ * swapMatrix2Rat = 1 := by
    rw [permMatrix_inv, Equiv.swap_inv, PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hswap]
  exact hasLU_one

/-- The `3 × 3` rational matrix `[[1, 0, -1], [1, 0, 0], [0, 1, 0]]` with nonzero `(0, 0)` pivot
whose `{0, 1}` block is singular. -/
@[expose]
def blockWitness3Rat : Matrix (Fin 3) (Fin 3) ℚ :=
  _root_.Matrix.of ![![(1 : ℚ), 0, -1], ![1, 0, 0], ![0, 1, 0]]

/-- Definitional unfolding of `PaperLib.Matrix.blockWitness3Rat`. -/
theorem blockWitness3Rat_def :
    blockWitness3Rat = _root_.Matrix.of ![![(1 : ℚ), 0, -1], ![1, 0, 0], ![0, 1, 0]] := by rfl

/-- `blockWitness3Rat` is nonsingular (`det = -1`). -/
theorem isUnit_det_blockWitness3Rat : IsUnit blockWitness3Rat.det := by
  rw [blockWitness3Rat_def, det_fin_three]
  norm_num

/-- `blockWitness3Rat` does not admit an unpermuted block `LU` factorization for the ranking
`![0, 0, 2] : Fin 3 → ℕ`. -/
theorem not_hasBlockLU_blockWitness3Rat :
    ¬ blockWitness3Rat.HasBlockLU (![0, 0, 2] : Fin 3 → ℕ) := by
  intro hLU
  have h0 := (hasBlockLU_iff_forall_isUnit_det isUnit_det_blockWitness3Rat).mp hLU 0
  let u₀ : {j : Fin 3 // (![0, 0, 2] : Fin 3 → ℕ) j ≤ (![0, 0, 2] : Fin 3 → ℕ) 0} :=
    ⟨0, le_rfl⟩
  let u₁ : {j : Fin 3 // (![0, 0, 2] : Fin 3 → ℕ) j ≤ (![0, 0, 2] : Fin 3 → ℕ) 0} :=
    ⟨1, le_rfl⟩
  have hdet0 :
      (blockWitness3Rat.toSquareBlockProp fun j : Fin 3 ↦
        (![0, 0, 2] : Fin 3 → ℕ) j ≤ (![0, 0, 2] : Fin 3 → ℕ) 0).det = 0 := by
    refine det_zero_of_row_eq (i := u₀) (j := u₁) (by decide) (funext fun ⟨k, hk⟩ ↦ ?_)
    fin_cases k
    · rfl
    · rfl
    · exact False.elim ((by decide : ¬ (2 ≤ 0)) hk)
  rw [hdet0] at h0
  exact not_isUnit_zero h0

/-- `blockWitness3Rat` admits a block `PLU` factorization for `![0, 0, 2] : Fin 3 → ℕ` with row
transposition `P = (Equiv.swap 1 2).permMatrix ℚ`. -/
theorem hasBlockPLU_blockWitness3Rat :
    HasBlockPLU (![0, 0, 2] : Fin 3 → ℕ) blockWitness3Rat ((Equiv.swap 1 2).permMatrix ℚ) := by
  let L₃ : Matrix (Fin 3) (Fin 3) ℚ :=
    _root_.Matrix.of ![![(1 : ℚ), 0, 0], ![0, 1, 0], ![1, 0, 1]]
  let U₃ : Matrix (Fin 3) (Fin 3) ℚ :=
    _root_.Matrix.of ![![(1 : ℚ), 0, -1], ![0, 1, 0], ![0, 0, 1]]
  refine ⟨isPermMatrix_permMatrix _, hasBlockLU_iff.mpr ⟨L₃, U₃, ?_⟩⟩
  rw [isUnitBlockLU_iff, blockUnitriangular_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  · intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  · intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  · rw [permMatrix_inv, Equiv.swap_inv, PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockWitness3Rat, L₃, U₃, _root_.Matrix.mul_apply,
      Fin.sum_univ_three, Equiv.swap_apply_def]

end Witnesses

end PaperLib.Matrix
