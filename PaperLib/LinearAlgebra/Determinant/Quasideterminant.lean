/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.RingTheory.Derivation.Bimodule

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases

/-!
# Gelfand–Retakh Quasideterminants

This module formalizes **Gelfand–Retakh quasideterminants** over arbitrary unital associative
(possibly noncommutative) rings `A`, following the classical theory of Gelfand and Retakh (1991,
1992) and Gelfand–Gelfand–Retakh–Wilson (2005). All results are proved under standard Lean axioms.

Given a square matrix `M : Matrix m m A` that is a unit (`hM : IsUnit M`), column and row border
vectors `B C : m → A`, and corner entry `d : A`, the **bordered quasideterminant** is the Schur
complement
`borderedQuasidet M B C d hM = d - C ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B)`.
For an `(n + 1) × (n + 1)` matrix `M : Matrix (Fin (n + 1)) (Fin (n + 1)) A` and indices
`i j : Fin (n + 1)` whose minor `M.submatrix i.succAbove j.succAbove` is a unit, the `(i, j)`
**quasideterminant** `quasidet M i j hM` is the bordered quasideterminant obtained by
bordering that `n × n` minor with the deleted `j`-th column, deleted `i`-th row, and `(i, j)`
entry.

Over a commutative ring, `quasidet M i j hM * det (M.submatrix i.succAbove j.succAbove)` recovers
the signed determinant `(-1)^(i + j) * det M`, and over a field `quasidet M i j hM` equals
`(-1)^(i + j) * det M / det (M.submatrix i.succAbove j.succAbove)`. Over general noncommutative
rings, quasideterminants are invariant under arbitrary row and column permutations (tracking the
distinguished entry), scale on the left (respectively right) when scaling the distinguished row
on the left (respectively column on the right), remain invariant under invertible scaling of other
rows or columns and under adding left-multiples of other rows (or right-multiples of other
columns) when the distinguished row/column is not the added one, and satisfy the general,
Grammian-like, row-expansion, and column-expansion derivative formulas for any
`TauCeti.BimoduleDerivation`.

## Main declarations

* `Matrix.borderedQuasidet`, `Matrix.borderedQuasidet_def`, `Matrix.borderedQuasidet_zero`,
  `Matrix.borderedQuasidet_eq_of_unit_eq`, `Matrix.borderedQuasidet_basis_row`,
  `Matrix.borderedQuasidet_basis_col`, `Matrix.borderedQuasidet_row_self`,
  `Matrix.borderedQuasidet_col_self`
* `Matrix.borderMatrix`, `Matrix.borderMatrix_def`, `Matrix.borderMatrix_castSucc_castSucc`,
  `Matrix.borderMatrix_castSucc_last`, `Matrix.borderMatrix_last_castSucc`,
  `Matrix.borderMatrix_last_last`
* `Matrix.quasidet`, `Matrix.quasidet_def`, `Matrix.quasidet_eq_of_unit_eq`,
  `Matrix.quasidet_bordered_eq`, `Matrix.quasidet_eq_borderedQuasidet`
* `Matrix.borderedQuasidet_mul_det_eq_det`, `Matrix.borderedQuasidet_mul_det`,
  `Matrix.quasidet_mul_det_submatrix_of_comm`, `Matrix.quasidet_eq_div_det_of_comm`,
  `Matrix.quasidet_eq_div_det_field`
* `Matrix.quasidet_submatrix_equiv`, `Matrix.quasidet_submatrix_equiv_self`,
  `Matrix.quasidet_reindex`, `Matrix.quasidet_reindex_self`,
  `Matrix.quasidet_row_mul_left_same`, `Matrix.quasidet_row_mul_left_ne`,
  `Matrix.quasidet_col_mul_right_same`, `Matrix.quasidet_col_mul_right_ne`,
  `Matrix.quasidet_addRow_ne`, `Matrix.quasidet_addCol_ne`
* `Matrix.deriv_borderedQuasidet`, `Matrix.deriv_borderedQuasidet_grammian`,
  `Matrix.deriv_borderedQuasidet_rows`, `Matrix.deriv_borderedQuasidet_cols`
* `Matrix.quasidet_noncomm_scaling_witness`, `Matrix.borderedQuasidet_noncomm_fin_two_witness`,
  `Matrix.deriv_borderedQuasidet_commutator_witness`
-/

public section

open Matrix

namespace Matrix

open scoped Matrix

/-! ### 1. Bordered quasideterminants and basic identities -/

section BorderedQuasidet

variable {m A : Type*} [Fintype m] [DecidableEq m] [Ring A]

/-- The **bordered Gelfand–Retakh quasideterminant** of an invertible `m × m` matrix `M` over a
possibly noncommutative ring `A`, bordered by column vector `B`, row vector `C`, and corner `d`:
`d - C ⬝ᵥ (M⁻¹ *ᵥ B)`. -/
noncomputable def borderedQuasidet (M : Matrix m m A) (B C : m → A) (d : A) (hM : IsUnit M) :
    A :=
  d - C ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B)

/-- Definitional formula for `Matrix.borderedQuasidet`. -/
theorem borderedQuasidet_def (M : Matrix m m A) (B C : m → A) (d : A) (hM : IsUnit M) :
    borderedQuasidet M B C d hM = d - C ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B) := by
  rfl

/-- `Matrix.borderedQuasidet` is independent of the proof that `M` is a unit. -/
theorem borderedQuasidet_eq_of_unit_eq (M : Matrix m m A) (B C : m → A) (d : A)
    (hM₁ hM₂ : IsUnit M) :
    borderedQuasidet M B C d hM₁ = borderedQuasidet M B C d hM₂ := by
  rfl

private theorem mul_unit_inv_eq_one {M : Matrix m m A} (hM : IsUnit M) :
    M * (↑(hM.unit⁻¹) : Matrix m m A) = 1 := by
  have h : (↑hM.unit : Matrix m m A) * (↑(hM.unit⁻¹) : Matrix m m A) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rwa [hM.unit_spec] at h

private theorem unit_inv_mul_eq_one {M : Matrix m m A} (hM : IsUnit M) :
    (↑(hM.unit⁻¹) : Matrix m m A) * M = 1 := by
  have h : (↑(hM.unit⁻¹) : Matrix m m A) * (↑hM.unit : Matrix m m A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rwa [hM.unit_spec] at h

private theorem unit_inv_eq_of_mul_eq_one {M N : Matrix m m A} (hM : IsUnit M)
    (hMN : M * N = 1) : (↑(hM.unit⁻¹) : Matrix m m A) = N := by
  calc
    (↑(hM.unit⁻¹) : Matrix m m A) = (↑(hM.unit⁻¹) : Matrix m m A) * (M * N) := by
      rw [hMN, Matrix.mul_one]
    _ = ((↑(hM.unit⁻¹) : Matrix m m A) * M) * N := by rw [← Matrix.mul_assoc]
    _ = N := by rw [unit_inv_mul_eq_one hM, Matrix.one_mul]

/-- Bordered quasideterminant with zero corner entry. -/
theorem borderedQuasidet_zero (M : Matrix m m A) (B C : m → A) (hM : IsUnit M) :
    borderedQuasidet M B C 0 hM = -(C ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B)) := by
  rw [borderedQuasidet_def, zero_sub]

/-- Evaluating `Matrix.borderedQuasidet` at the `k`-th standard basis column vector extracts the
negated `k`-th entry of `C ᵥ* M⁻¹`. -/
theorem borderedQuasidet_basis_row (M : Matrix m m A) (C : m → A) (k : m) (hM : IsUnit M) :
    borderedQuasidet M (Pi.single k 1) C 0 hM = -(C ᵥ* (↑(hM.unit⁻¹) : Matrix m m A)) k := by
  rw [borderedQuasidet_zero, dotProduct_mulVec, dotProduct_single_one]

/-- Evaluating `Matrix.borderedQuasidet` at the `k`-th standard basis row vector extracts the
negated `k`-th entry of `M⁻¹ *ᵥ B`. -/
theorem borderedQuasidet_basis_col (M : Matrix m m A) (B : m → A) (k : m) (hM : IsUnit M) :
    borderedQuasidet M B (Pi.single k 1) 0 hM = -((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B) k := by
  rw [borderedQuasidet_zero, single_one_dotProduct]

/-- A bordered quasideterminant vanishes when the bordering row matches row `k` of `M` and the
corner entry is `B k`. -/
@[simp]
theorem borderedQuasidet_row_self (M : Matrix m m A) (B : m → A) (k : m) (hM : IsUnit M) :
    borderedQuasidet M B (M k) (B k) hM = 0 := by
  rw [borderedQuasidet_def, dotProduct_mulVec, ← mul_apply_eq_vecMul, mul_unit_inv_eq_one hM]
  have h1 : (1 : Matrix m m A) k ⬝ᵥ B = B k := by
    simp [dotProduct, Matrix.one_apply]
  rw [h1, sub_self]

/-- A bordered quasideterminant vanishes when the bordering column matches column `k` of `M` and
the corner entry is `C k`. -/
@[simp]
theorem borderedQuasidet_col_self (M : Matrix m m A) (C : m → A) (k : m) (hM : IsUnit M) :
    borderedQuasidet M (fun i => M i k) C (C k) hM = 0 := by
  rw [borderedQuasidet_def]
  have hcol : (↑(hM.unit⁻¹) : Matrix m m A) *ᵥ (fun i => M i k) = Pi.single k (1 : A) := by
    ext i
    change ((↑(hM.unit⁻¹) : Matrix m m A) * M) i k = (Pi.single k (1 : A) : m → A) i
    rw [unit_inv_mul_eq_one hM, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hcol, dotProduct_single_one, sub_self]

private theorem borderedQuasidet_mul_left_unit {M U Uinv : Matrix m m A} (B C : m → A) (d : A)
    (hUU : U * Uinv = 1) (hUU' : Uinv * U = 1) (hM : IsUnit M) (hUM : IsUnit (U * M)) :
    borderedQuasidet (U * M) (U *ᵥ B) C d hUM = borderedQuasidet M B C d hM := by
  have hUM_inv :
      (↑(hUM.unit⁻¹) : Matrix m m A) = (↑(hM.unit⁻¹) : Matrix m m A) * Uinv := by
    refine unit_inv_eq_of_mul_eq_one hUM ?_
    calc
      (U * M) * ((↑(hM.unit⁻¹) : Matrix m m A) * Uinv)
        = U * (M * (↑(hM.unit⁻¹) : Matrix m m A)) * Uinv := by simp only [Matrix.mul_assoc]
      _ = U * Uinv := by rw [mul_unit_inv_eq_one hM, Matrix.mul_one]
      _ = 1 := hUU
  rw [borderedQuasidet_def, borderedQuasidet_def, hUM_inv]
  have hvec : ((↑(hM.unit⁻¹) : Matrix m m A) * Uinv) *ᵥ (U *ᵥ B) =
      (↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hUU', Matrix.mul_one]
  rw [hvec]

private theorem borderedQuasidet_mul_right_unit {M V Vinv : Matrix m m A} (B C : m → A) (d : A)
    (hVV : V * Vinv = 1) (hM : IsUnit M) (hMV : IsUnit (M * V)) :
    borderedQuasidet (M * V) B (C ᵥ* V) d hMV = borderedQuasidet M B C d hM := by
  have hMV_inv :
      (↑(hMV.unit⁻¹) : Matrix m m A) = Vinv * (↑(hM.unit⁻¹) : Matrix m m A) := by
    refine unit_inv_eq_of_mul_eq_one hMV ?_
    calc
      (M * V) * (Vinv * (↑(hM.unit⁻¹) : Matrix m m A))
        = M * (V * Vinv) * (↑(hM.unit⁻¹) : Matrix m m A) := by simp only [Matrix.mul_assoc]
      _ = M * (↑(hM.unit⁻¹) : Matrix m m A) := by rw [hVV, Matrix.mul_one]
      _ = 1 := mul_unit_inv_eq_one hM
  rw [borderedQuasidet_def, borderedQuasidet_def, hMV_inv]
  have hdot : (C ᵥ* V) ⬝ᵥ ((Vinv * (↑(hM.unit⁻¹) : Matrix m m A)) *ᵥ B) =
      C ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B) := by
    calc
      (C ᵥ* V) ⬝ᵥ ((Vinv * (↑(hM.unit⁻¹) : Matrix m m A)) *ᵥ B)
        = ((C ᵥ* V) ᵥ* (Vinv * (↑(hM.unit⁻¹) : Matrix m m A))) ⬝ᵥ B := dotProduct_mulVec _ _ _
      _ = ((C ᵥ* (V * Vinv)) ᵥ* (↑(hM.unit⁻¹) : Matrix m m A)) ⬝ᵥ B := by
        rw [vecMul_vecMul, ← Matrix.mul_assoc, vecMul_vecMul]
      _ = (C ᵥ* (↑(hM.unit⁻¹) : Matrix m m A)) ⬝ᵥ B := by rw [hVV, Matrix.vecMul_one]
      _ = C ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B) := (dotProduct_mulVec _ _ _).symm
  rw [hdot]

private theorem borderedQuasidet_submatrix_equiv {m' : Type*} [Fintype m'] [DecidableEq m']
    {M : Matrix m m A} (e₁ e₂ : m' ≃ m) (B C : m → A) (d : A)
    (hM : IsUnit M) (hM' : IsUnit (M.submatrix e₁ e₂)) :
    borderedQuasidet (M.submatrix e₁ e₂) (B ∘ e₁) (C ∘ e₂) d hM' =
      borderedQuasidet M B C d hM := by
  have hinv :
      (↑(hM'.unit⁻¹) : Matrix m' m' A) = (↑(hM.unit⁻¹) : Matrix m m A).submatrix e₂ e₁ := by
    refine unit_inv_eq_of_mul_eq_one hM' ?_
    rw [submatrix_mul_equiv, mul_unit_inv_eq_one hM, submatrix_one_equiv]
  rw [borderedQuasidet_def, borderedQuasidet_def, hinv]
  have hvec : ((↑(hM.unit⁻¹) : Matrix m m A).submatrix e₂ e₁) *ᵥ (B ∘ e₁) =
      ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B) ∘ e₂ := by
    simpa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
      submatrix_mulVec_equiv (↑(hM.unit⁻¹) : Matrix m m A) (B ∘ e₁) e₂ e₁
  rw [hvec, comp_equiv_dotProduct_comp_equiv]

end BorderedQuasidet

/-! ### 2. Bordered matrices and indexed quasideterminants -/

section Quasidet

/-- The `(n + 1) × (n + 1)` matrix obtained by bordering an `n × n` matrix `M` with right column
`B`, bottom row `C`, and bottom-right corner entry `d`. -/
def borderMatrix {n : ℕ} {A : Type*} (M : Matrix (Fin n) (Fin n) A) (B C : Fin n → A) (d : A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  Matrix.of (Fin.snoc (fun i => Fin.snoc (M i) (B i)) (Fin.snoc C d))

/-- Definitional formula for `Matrix.borderMatrix`. -/
theorem borderMatrix_def {n : ℕ} {A : Type*} (M : Matrix (Fin n) (Fin n) A) (B C : Fin n → A)
    (d : A) :
    borderMatrix M B C d =
      Matrix.of (Fin.snoc (fun i => Fin.snoc (M i) (B i)) (Fin.snoc C d)) := by
  rfl

/-- Top-left block entries of `Matrix.borderMatrix`. -/
@[simp]
theorem borderMatrix_castSucc_castSucc {n : ℕ} {A : Type*} (M : Matrix (Fin n) (Fin n) A)
    (B C : Fin n → A) (d : A) (i j : Fin n) :
    borderMatrix M B C d i.castSucc j.castSucc = M i j := by
  simp [borderMatrix_def]

/-- Top-right column entries of `Matrix.borderMatrix`. -/
@[simp]
theorem borderMatrix_castSucc_last {n : ℕ} {A : Type*} (M : Matrix (Fin n) (Fin n) A)
    (B C : Fin n → A) (d : A) (i : Fin n) :
    borderMatrix M B C d i.castSucc (Fin.last n) = B i := by
  simp [borderMatrix_def]

/-- Bottom-left row entries of `Matrix.borderMatrix`. -/
@[simp]
theorem borderMatrix_last_castSucc {n : ℕ} {A : Type*} (M : Matrix (Fin n) (Fin n) A)
    (B C : Fin n → A) (d : A) (j : Fin n) :
    borderMatrix M B C d (Fin.last n) j.castSucc = C j := by
  simp [borderMatrix_def]

/-- Bottom-right corner entry of `Matrix.borderMatrix`. -/
@[simp]
theorem borderMatrix_last_last {n : ℕ} {A : Type*} (M : Matrix (Fin n) (Fin n) A)
    (B C : Fin n → A) (d : A) :
    borderMatrix M B C d (Fin.last n) (Fin.last n) = d := by
  simp [borderMatrix_def]

variable {n : ℕ} {A : Type*} [Ring A]

/-- The `(i, j)`-th **Gelfand–Retakh quasideterminant** `|M|_{ij}` of an `(n + 1) × (n + 1)`
matrix `M` over a possibly noncommutative ring `A`, defined whenever the complementary minor
`M.submatrix i.succAbove j.succAbove` is a unit. -/
noncomputable def quasidet (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i j : Fin (n + 1))
    (hM : IsUnit (M.submatrix i.succAbove j.succAbove)) : A :=
  M i j - (fun v => M i (j.succAbove v)) ⬝ᵥ
    ((↑(hM.unit⁻¹) : Matrix (Fin n) (Fin n) A) *ᵥ (fun u => M (i.succAbove u) j))

/-- Definitional formula for `Matrix.quasidet`. -/
theorem quasidet_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i j : Fin (n + 1))
    (hM : IsUnit (M.submatrix i.succAbove j.succAbove)) :
    quasidet M i j hM = M i j - (fun v => M i (j.succAbove v)) ⬝ᵥ
      ((↑(hM.unit⁻¹) : Matrix (Fin n) (Fin n) A) *ᵥ (fun u => M (i.succAbove u) j)) := by
  rfl

/-- `Matrix.quasidet` is independent of the proof that `M.submatrix i.succAbove j.succAbove` is
a unit. -/
theorem quasidet_eq_of_unit_eq (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i j : Fin (n + 1))
    (hM₁ hM₂ : IsUnit (M.submatrix i.succAbove j.succAbove)) :
    quasidet M i j hM₁ = quasidet M i j hM₂ := by
  rfl

/-- Every indexed quasideterminant `quasidet M i j hM` is a bordered quasideterminant of the
complementary minor `M.submatrix i.succAbove j.succAbove`. -/
theorem quasidet_eq_borderedQuasidet (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (i j : Fin (n + 1)) (hM : IsUnit (M.submatrix i.succAbove j.succAbove)) :
    quasidet M i j hM = borderedQuasidet (M.submatrix i.succAbove j.succAbove)
      (fun u => M (i.succAbove u) j) (fun v => M i (j.succAbove v)) (M i j) hM := by
  rw [quasidet_def, borderedQuasidet_def]

/-- The `(Fin.last n, Fin.last n)` quasideterminant of `borderMatrix M B C d` equals
`borderedQuasidet M B C d hM`. -/
theorem quasidet_bordered_eq (M : Matrix (Fin n) (Fin n) A) (B C : Fin n → A) (d : A)
    (hM : IsUnit M)
    (hB : IsUnit ((borderMatrix M B C d).submatrix
      (Fin.last n).succAbove (Fin.last n).succAbove)) :
    quasidet (borderMatrix M B C d) (Fin.last n) (Fin.last n) hB =
      borderedQuasidet M B C d hM := by
  have hsub : (borderMatrix M B C d).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      M := by
    rw [Fin.succAbove_last]
    ext u v
    exact borderMatrix_castSucc_castSucc M B C d u v
  have hcol : (fun u => borderMatrix M B C d ((Fin.last n).succAbove u) (Fin.last n)) = B := by
    rw [Fin.succAbove_last]
    ext u
    exact borderMatrix_castSucc_last M B C d u
  have hrow : (fun v => borderMatrix M B C d (Fin.last n) ((Fin.last n).succAbove v)) = C := by
    rw [Fin.succAbove_last]
    ext v
    exact borderMatrix_last_castSucc M B C d v
  rw [quasidet_eq_borderedQuasidet]
  simp only [hsub, hcol, hrow, borderMatrix_last_last]

end Quasidet

/-! ### 3. Commutative specialization and determinant ratios -/

section CommRing

private def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by rcases x with ⟨⟩ | u <;> rfl
  right_inv x := by induction x using Fin.cases <;> rfl

private def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ => Fin.last n)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with u | ⟨⟩ <;> simp
  right_inv x := by induction x using Fin.lastCases <;> simp

private theorem dotProduct_mulVec_eq_block {m A : Type*} [Fintype m] [CommRing A]
    (N : Matrix m m A) (B C : m → A) :
    (replicateRow Unit C * N * replicateCol Unit B) () () = C ⬝ᵥ (N *ᵥ B) := by
  rw [dotProduct_mulVec]
  simp [dotProduct, vecMul, Matrix.mul_apply, Finset.sum_mul]

/-- Over a commutative ring, multiplying `borderedQuasidet M B C d hM` by `det M` yields the
determinant of the `2 × 2` block-bordered matrix. -/
theorem borderedQuasidet_mul_det_eq_det {m A : Type*} [Fintype m] [DecidableEq m] [CommRing A]
    (M : Matrix m m A) (B C : m → A) (d : A) (hM : IsUnit M) :
    borderedQuasidet M B C d hM * M.det =
      (fromBlocks M (replicateCol Unit B) (replicateRow Unit C) (of fun _ _ => d)).det := by
  cases hM.nonempty_invertible
  rw [det_fromBlocks₁₁, mul_comm _ M.det,
    det_unique (n := Unit) ((of fun _ _ => d) - replicateRow Unit C * ⅟M * replicateCol Unit B)]
  simp only [Matrix.sub_apply, Matrix.of_apply, invOf_eq_nonsing_inv]
  have hinv : M⁻¹ = ↑(hM.unit⁻¹) := (unit_inv_eq_of_mul_eq_one hM (mul_inv_of_invertible M)).symm
  rw [borderedQuasidet_def, hinv, dotProduct_mulVec_eq_block]

/-- Over a commutative ring, multiplying `borderedQuasidet M B C d hM` by `det M` yields
`det (borderMatrix M B C d)`. -/
theorem borderedQuasidet_mul_det {n : ℕ} {A : Type*} [CommRing A]
    (M : Matrix (Fin n) (Fin n) A) (B C : Fin n → A) (d : A) (hM : IsUnit M) :
    borderedQuasidet M B C d hM * M.det = (borderMatrix M B C d).det := by
  rw [borderedQuasidet_mul_det_eq_det, ← det_submatrix_equiv_self (finSumUnitEquiv n)
    (borderMatrix M B C d)]
  congr 1
  ext i j
  rcases i with u | ⟨⟩ <;> rcases j with v | ⟨⟩ <;> simp [finSumUnitEquiv]

/-- Over a commutative ring, `quasidet M i j hM * det (M.submatrix i.succAbove j.succAbove)`
equals `(-1)^(i + j) * det M`. -/
theorem quasidet_mul_det_submatrix_of_comm {n : ℕ} {A : Type*} [CommRing A]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i j : Fin (n + 1))
    (hM : IsUnit (M.submatrix i.succAbove j.succAbove)) :
    quasidet M i j hM * (M.submatrix i.succAbove j.succAbove).det =
      (-1 : A) ^ (i.val + j.val) * M.det := by
  let A₀ := M.submatrix i.succAbove j.succAbove
  have hA₀ : IsUnit A₀ := hM
  cases hA₀.nonempty_invertible
  let Mperm := M.submatrix i.cycleRange.symm j.cycleRange.symm
  let Bblk := fromBlocks (of fun (_ _ : Unit) => M i j)
    (replicateRow Unit fun v => M i (j.succAbove v))
    (replicateCol Unit fun u => M (i.succAbove u) j) A₀
  have hsub : Mperm.submatrix (unitSumFinEquiv n) (unitSumFinEquiv n) = Bblk := by
    ext r s
    rcases r with ⟨⟩ | u <;> rcases s with ⟨⟩ | v <;>
      simp [Mperm, Bblk, unitSumFinEquiv, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, A₀]
  have hBblk : Bblk.det = A₀.det * quasidet M i j hM := by
    rw [det_fromBlocks₂₂, det_unique (n := Unit)]
    simp only [Matrix.sub_apply, Matrix.of_apply, invOf_eq_nonsing_inv]
    have hinv : A₀⁻¹ = ↑(hM.unit⁻¹) :=
      (unit_inv_eq_of_mul_eq_one hM (mul_inv_of_invertible A₀)).symm
    rw [quasidet_def, hinv, dotProduct_mulVec_eq_block]
  have hperm : Mperm.det = (-1 : A) ^ (i.val + j.val) * M.det := by
    change ((M.submatrix i.cycleRange.symm id).submatrix id j.cycleRange.symm).det = _
    rw [det_permute', det_permute, Equiv.Perm.sign_symm, Equiv.Perm.sign_symm,
      Fin.sign_cycleRange, Fin.sign_cycleRange]
    simp [pow_add, mul_assoc, mul_left_comm]
  rw [mul_comm _ A₀.det, ← hBblk, ← hsub, det_submatrix_equiv_self, hperm]

/-- Over a commutative ring, `quasidet M i j hM` equals `(-1)^(i + j) * det M` multiplied by
the inverse unit of `det (M.submatrix i.succAbove j.succAbove)`. -/
theorem quasidet_eq_div_det_of_comm {n : ℕ} {A : Type*} [CommRing A]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i j : Fin (n + 1))
    (hM : IsUnit (M.submatrix i.succAbove j.succAbove)) :
    quasidet M i j hM =
      (-1 : A) ^ (i.val + j.val) * M.det * ↑((isUnit_iff_isUnit_det _).mp hM).unit⁻¹ := by
  let u := ((isUnit_iff_isUnit_det (M.submatrix i.succAbove j.succAbove)).mp hM).unit
  have hu : (u : A) = (M.submatrix i.succAbove j.succAbove).det := IsUnit.unit_spec _
  have hmul : quasidet M i j hM * (u : A) = (-1 : A) ^ (i.val + j.val) * M.det := by
    rw [hu]
    exact quasidet_mul_det_submatrix_of_comm M i j hM
  calc
    quasidet M i j hM = quasidet M i j hM * ((u : A) * ↑u⁻¹) := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (quasidet M i j hM * (u : A)) * ↑u⁻¹ := by rw [mul_assoc]
    _ = (-1 : A) ^ (i.val + j.val) * M.det * ↑u⁻¹ := by rw [hmul]

/-- Over a field, `quasidet M i j hM` equals
`(-1)^(i + j) * det M / det (M.submatrix i.succAbove j.succAbove)`. -/
theorem quasidet_eq_div_det_field {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin (n + 1))
    (hM : IsUnit (M.submatrix i.succAbove j.succAbove)) :
    quasidet M i j hM =
      (-1 : K) ^ (i.val + j.val) * M.det / (M.submatrix i.succAbove j.succAbove).det := by
  refine eq_div_of_mul_eq ((isUnit_iff_isUnit_det _).mp hM).ne_zero ?_
  exact quasidet_mul_det_submatrix_of_comm M i j hM

end CommRing

/-! ### 4. Permutations and elementary row and column operations -/

section Operations

variable {n : ℕ} {A : Type*} [Ring A]

private noncomputable def succAboveSubtypeEquiv {n : ℕ} (p : Fin (n + 1)) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ p} :=
  Equiv.ofBijective (fun u => ⟨p.succAbove u, Fin.succAbove_ne p u⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       obtain rfl | ⟨u, rfl⟩ := Fin.eq_self_or_eq_succAbove p x
       · exact absurd rfl hx
       · exact ⟨u, rfl⟩⟩

private noncomputable def permSuccAboveEquiv {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : Fin n ≃ Fin n :=
  (succAboveSubtypeEquiv (σ.symm i)).trans
    ((Equiv.subtypeEquiv σ (fun _ => (Equiv.eq_symm_apply σ).not)).trans
      (succAboveSubtypeEquiv i).symm)

private theorem succAbove_permSuccAboveEquiv {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (u : Fin n) :
    i.succAbove (permSuccAboveEquiv σ i u) = σ ((σ.symm i).succAbove u) := by
  have hne : σ ((σ.symm i).succAbove u) ≠ i := fun heq =>
    Fin.succAbove_ne (σ.symm i) u ((Equiv.eq_symm_apply σ).mpr heq)
  have h := (succAboveSubtypeEquiv i).apply_symm_apply ⟨σ ((σ.symm i).succAbove u), hne⟩
  exact congrArg Subtype.val h

/-- Permuting rows by `σ` and columns by `τ` preserves the quasideterminant, tracking the
distinguished entry from `(i, j)` to `(σ.symm i, τ.symm j)`. -/
theorem quasidet_submatrix_equiv (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (σ τ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1))
    (h : IsUnit (M.submatrix i.succAbove j.succAbove))
    (h' : IsUnit ((M.submatrix σ τ).submatrix (σ.symm i).succAbove (τ.symm j).succAbove)) :
    quasidet (M.submatrix σ τ) (σ.symm i) (τ.symm j) h' = quasidet M i j h := by
  let e₁ := permSuccAboveEquiv σ i
  let e₂ := permSuccAboveEquiv τ j
  have hsub : (M.submatrix σ τ).submatrix (σ.symm i).succAbove (τ.symm j).succAbove =
      (M.submatrix i.succAbove j.succAbove).submatrix e₁ e₂ := by
    ext u v
    simp [e₁, e₂, succAbove_permSuccAboveEquiv]
  have hcol : (fun u => (M.submatrix σ τ) ((σ.symm i).succAbove u) (τ.symm j)) =
      (fun u => M (i.succAbove u) j) ∘ e₁ := by
    ext u
    simp [e₁, succAbove_permSuccAboveEquiv]
  have hrow : (fun v => (M.submatrix σ τ) (σ.symm i) ((τ.symm j).succAbove v)) =
      (fun v => M i (j.succAbove v)) ∘ e₂ := by
    ext v
    simp [e₂, succAbove_permSuccAboveEquiv]
  have hcorner : (M.submatrix σ τ) (σ.symm i) (τ.symm j) = M i j := by simp
  rw [quasidet_eq_borderedQuasidet, quasidet_eq_borderedQuasidet]
  simp only [hsub, hcol, hrow, hcorner]
  exact borderedQuasidet_submatrix_equiv e₁ e₂
    (fun u => M (i.succAbove u) j) (fun v => M i (j.succAbove v)) (M i j) h _

/-- Simultaneous permutation corollary of `Matrix.quasidet_submatrix_equiv`. -/
theorem quasidet_submatrix_equiv_self (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1))
    (h : IsUnit (M.submatrix i.succAbove j.succAbove))
    (h' : IsUnit ((M.submatrix σ σ).submatrix (σ.symm i).succAbove (σ.symm j).succAbove)) :
    quasidet (M.submatrix σ σ) (σ.symm i) (σ.symm j) h' = quasidet M i j h :=
  quasidet_submatrix_equiv M σ σ i j h h'

/-- Reindexing rows by `σ` and columns by `τ` preserves the quasideterminant, tracking `(i, j)`
to `(σ i, τ j)`. -/
theorem quasidet_reindex (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (σ τ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1))
    (h : IsUnit (M.submatrix i.succAbove j.succAbove))
    (h' : IsUnit ((Matrix.reindex σ τ M).submatrix (σ i).succAbove (τ j).succAbove)) :
    quasidet (Matrix.reindex σ τ M) (σ i) (τ j) h' = quasidet M i j h := by
  simpa [Matrix.reindex_apply] using
    quasidet_submatrix_equiv M σ.symm τ.symm i j h (by simpa [Matrix.reindex_apply] using h')

/-- Simultaneous reindexing corollary of `Matrix.quasidet_reindex`. -/
theorem quasidet_reindex_self (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1))
    (h : IsUnit (M.submatrix i.succAbove j.succAbove))
    (h' : IsUnit ((Matrix.reindex σ σ M).submatrix (σ i).succAbove (σ j).succAbove)) :
    quasidet (Matrix.reindex σ σ M) (σ i) (σ j) h' = quasidet M i j h :=
  quasidet_reindex M σ σ i j h h'

/-- Multiplying row `i` on the left by `lam` multiplies `quasidet M i j` on the left by `lam`. -/
theorem quasidet_row_mul_left_same (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (i j : Fin (n + 1)) (lam : A)
    (hM : IsUnit (M.submatrix i.succAbove j.succAbove))
    (hM' : IsUnit ((Matrix.of fun a b => if a = i then lam * M i b else M a b).submatrix
      i.succAbove j.succAbove)) :
    quasidet (Matrix.of fun a b => if a = i then lam * M i b else M a b) i j hM' =
      lam * quasidet M i j hM := by
  have hsub : (Matrix.of fun a b => if a = i then lam * M i b else M a b).submatrix
      i.succAbove j.succAbove = M.submatrix i.succAbove j.succAbove := by
    ext u v; simp [Fin.succAbove_ne]
  have hcol : (fun u => (Matrix.of fun a b => if a = i then lam * M i b else M a b)
      (i.succAbove u) j) = (fun u => M (i.succAbove u) j) := by
    ext u; simp [Fin.succAbove_ne]
  have hrow : (fun v => (Matrix.of fun a b => if a = i then lam * M i b else M a b) i
      (j.succAbove v)) = lam • (fun v => M i (j.succAbove v)) := by
    ext v; simp
  have hunit : (↑(hM'.unit⁻¹) : Matrix (Fin n) (Fin n) A) = ↑(hM.unit⁻¹) :=
    unit_inv_eq_of_mul_eq_one hM' (by rw [hsub]; exact mul_unit_inv_eq_one hM)
  rw [quasidet_def, quasidet_def, hunit, hcol, hrow]
  simp only [Matrix.of_apply, ↓reduceIte, smul_dotProduct, smul_eq_mul, mul_sub]

/-- Multiplying row `i` on the left by an invertible scalar `lam` leaves `quasidet M k j`
unchanged for `k ≠ i`. -/
theorem quasidet_row_mul_left_ne (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    {i k : Fin (n + 1)} (hki : k ≠ i) (j : Fin (n + 1)) {lam : A} (hlam : IsUnit lam)
    (hM : IsUnit (M.submatrix k.succAbove j.succAbove))
    (hM' : IsUnit ((Matrix.of fun a b => if a = i then lam * M i b else M a b).submatrix
      k.succAbove j.succAbove)) :
    quasidet (Matrix.of fun a b => if a = i then lam * M i b else M a b) k j hM' =
      quasidet M k j hM := by
  obtain rfl | ⟨u₀, hu₀⟩ := Fin.eq_self_or_eq_succAbove k i
  · exact absurd rfl hki
  let U := Matrix.diagonal (Function.update (1 : Fin n → A) u₀ lam)
  let Uinv := Matrix.diagonal (Function.update (1 : Fin n → A) u₀ (↑hlam.unit⁻¹ : A))
  have hmul1 : lam * (↑hlam.unit⁻¹ : A) = 1 := by
    have h : (↑hlam.unit : A) * ↑hlam.unit⁻¹ = 1 := Units.mul_inv _
    rwa [hlam.unit_spec] at h
  have hmul2 : (↑hlam.unit⁻¹ : A) * lam = 1 := by
    have h : (↑hlam.unit⁻¹ : A) * ↑hlam.unit = 1 := Units.inv_mul _
    rwa [hlam.unit_spec] at h
  have hUU : U * Uinv = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun u => Function.update (1 : Fin n → A) u₀ lam u *
        Function.update (1 : Fin n → A) u₀ (↑hlam.unit⁻¹ : A) u) = 1 := by
      ext u; by_cases hu : u = u₀ <;> simp [hu, hmul1]
    rw [h1]; exact Matrix.diagonal_one
  have hUU' : Uinv * U = 1 := by
    rw [diagonal_mul_diagonal]
    have h2 : (fun u => Function.update (1 : Fin n → A) u₀ (↑hlam.unit⁻¹ : A) u *
        Function.update (1 : Fin n → A) u₀ lam u) = 1 := by
      ext u; by_cases hu : u = u₀ <;> simp [hu, hmul2]
    rw [h2]; exact Matrix.diagonal_one
  have hsub : (Matrix.of fun a b => if a = i then lam * M i b else M a b).submatrix
      k.succAbove j.succAbove = U * M.submatrix k.succAbove j.succAbove := by
    ext u v
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_mul]
    by_cases hu : u = u₀
    · subst hu; simp [hu₀]
    · have hne : k.succAbove u ≠ i := by
        rw [hu₀]; exact fun h => hu (Fin.succAbove_right_injective h)
      simp [hu, hne]
  have hcol : (fun u => (Matrix.of fun a b => if a = i then lam * M i b else M a b)
      (k.succAbove u) j) = U *ᵥ (fun u => M (k.succAbove u) j) := by
    ext u
    rw [Matrix.of_apply, mulVec_diagonal]
    by_cases hu : u = u₀
    · subst hu; simp [hu₀]
    · have hne : k.succAbove u ≠ i := by
        rw [hu₀]; exact fun h => hu (Fin.succAbove_right_injective h)
      simp [hu, hne]
  have hrow : (fun v => (Matrix.of fun a b => if a = i then lam * M i b else M a b) k
      (j.succAbove v)) = fun v => M k (j.succAbove v) := by
    ext v; simp [hki]
  have hcorner : (Matrix.of fun a b => if a = i then lam * M i b else M a b) k j = M k j := by
    simp [hki]
  rw [quasidet_eq_borderedQuasidet, quasidet_eq_borderedQuasidet]
  simp only [hsub, hcol, hrow, hcorner]
  exact borderedQuasidet_mul_left_unit (fun u => M (k.succAbove u) j)
    (fun v => M k (j.succAbove v)) (M k j) hUU hUU' hM _

/-- Multiplying column `j` on the right by `mu` multiplies `quasidet M i j` on the right by
`mu`. -/
theorem quasidet_col_mul_right_same (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (i j : Fin (n + 1)) (mu : A)
    (hM : IsUnit (M.submatrix i.succAbove j.succAbove))
    (hM' : IsUnit ((Matrix.of fun a b => if b = j then M a j * mu else M a b).submatrix
      i.succAbove j.succAbove)) :
    quasidet (Matrix.of fun a b => if b = j then M a j * mu else M a b) i j hM' =
      quasidet M i j hM * mu := by
  have hsub : (Matrix.of fun a b => if b = j then M a j * mu else M a b).submatrix
      i.succAbove j.succAbove = M.submatrix i.succAbove j.succAbove := by
    ext u v; simp [Fin.succAbove_ne]
  have hrow : (fun v => (Matrix.of fun a b => if b = j then M a j * mu else M a b) i
      (j.succAbove v)) = fun v => M i (j.succAbove v) := by
    ext v; simp [Fin.succAbove_ne]
  have hcol : (fun u => (Matrix.of fun a b => if b = j then M a j * mu else M a b)
      (i.succAbove u) j) = MulOpposite.op mu • (fun u => M (i.succAbove u) j) := by
    ext u; simp
  have hunit : (↑(hM'.unit⁻¹) : Matrix (Fin n) (Fin n) A) = ↑(hM.unit⁻¹) :=
    unit_inv_eq_of_mul_eq_one hM' (by rw [hsub]; exact mul_unit_inv_eq_one hM)
  rw [quasidet_def, quasidet_def, hunit, hrow, hcol]
  simp only [Matrix.of_apply, ↓reduceIte, mulVec_smul, dotProduct_smul, op_smul_eq_mul, sub_mul]

/-- Multiplying column `j` on the right by an invertible scalar `mu` leaves `quasidet M i l`
unchanged for `l ≠ j`. -/
theorem quasidet_col_mul_right_ne (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (i : Fin (n + 1)) {j l : Fin (n + 1)} (hlj : l ≠ j) {mu : A} (hmu : IsUnit mu)
    (hM : IsUnit (M.submatrix i.succAbove l.succAbove))
    (hM' : IsUnit ((Matrix.of fun a b => if b = j then M a j * mu else M a b).submatrix
      i.succAbove l.succAbove)) :
    quasidet (Matrix.of fun a b => if b = j then M a j * mu else M a b) i l hM' =
      quasidet M i l hM := by
  obtain rfl | ⟨v₀, hv₀⟩ := Fin.eq_self_or_eq_succAbove l j
  · exact absurd rfl hlj
  let V := Matrix.diagonal (Function.update (1 : Fin n → A) v₀ mu)
  let Vinv := Matrix.diagonal (Function.update (1 : Fin n → A) v₀ (↑hmu.unit⁻¹ : A))
  have hmul : mu * (↑hmu.unit⁻¹ : A) = 1 := by
    have h : (↑hmu.unit : A) * ↑hmu.unit⁻¹ = 1 := Units.mul_inv _
    rwa [hmu.unit_spec] at h
  have hVV : V * Vinv = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun u => Function.update (1 : Fin n → A) v₀ mu u *
        Function.update (1 : Fin n → A) v₀ (↑hmu.unit⁻¹ : A) u) = 1 := by
      ext u; by_cases hv : u = v₀ <;> simp [hv, hmul]
    rw [h1]; exact Matrix.diagonal_one
  have hsub : (Matrix.of fun a b => if b = j then M a j * mu else M a b).submatrix
      i.succAbove l.succAbove = M.submatrix i.succAbove l.succAbove * V := by
    ext u v
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_diagonal]
    by_cases hv : v = v₀
    · subst hv; simp [hv₀]
    · have hne : l.succAbove v ≠ j := by
        rw [hv₀]; exact fun h => hv (Fin.succAbove_right_injective h)
      simp [hv, hne]
  have hrow : (fun v => (Matrix.of fun a b => if b = j then M a j * mu else M a b) i
      (l.succAbove v)) = (fun v => M i (l.succAbove v)) ᵥ* V := by
    ext v
    rw [Matrix.of_apply, vecMul_diagonal]
    by_cases hv : v = v₀
    · subst hv; simp [hv₀]
    · have hne : l.succAbove v ≠ j := by
        rw [hv₀]; exact fun h => hv (Fin.succAbove_right_injective h)
      simp [hv, hne]
  have hcol : (fun u => (Matrix.of fun a b => if b = j then M a j * mu else M a b)
      (i.succAbove u) l) = fun u => M (i.succAbove u) l := by
    ext u; simp [hlj]
  have hcorner : (Matrix.of fun a b => if b = j then M a j * mu else M a b) i l = M i l := by
    simp [hlj]
  rw [quasidet_eq_borderedQuasidet, quasidet_eq_borderedQuasidet]
  simp only [hsub, hrow, hcol, hcorner]
  exact borderedQuasidet_mul_right_unit (fun u => M (i.succAbove u) l)
    (fun v => M i (l.succAbove v)) (M i l) hVV hM _

/-- Adding a left multiple `c * row k` to row `r ≠ k` leaves `quasidet M i j` unchanged whenever
`i ≠ k`, without any invertibility assumption on `c`. -/
theorem quasidet_addRow_ne (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    {r k : Fin (n + 1)} (hrk : r ≠ k) {i : Fin (n + 1)} (hik : i ≠ k) (j : Fin (n + 1))
    (c : A) (hM : IsUnit (M.submatrix i.succAbove j.succAbove))
    (hM' : IsUnit ((Matrix.of fun a b => if a = r then M r b + c * M k b else M a b).submatrix
      i.succAbove j.succAbove)) :
    quasidet (Matrix.of fun a b => if a = r then M r b + c * M k b else M a b) i j hM' =
      quasidet M i j hM := by
  obtain rfl | ⟨u_k, huk⟩ := Fin.eq_self_or_eq_succAbove i k
  · exact absurd rfl hik
  by_cases hri : r = i
  · subst hri
    have hsub : (Matrix.of fun a b => if a = r then M r b + c * M k b else M a b).submatrix
        r.succAbove j.succAbove = M.submatrix r.succAbove j.succAbove := by
      ext u v; simp [Fin.succAbove_ne]
    have hcol : (fun u => (Matrix.of fun a b => if a = r then M r b + c * M k b else M a b)
        (r.succAbove u) j) = fun u => M (r.succAbove u) j := by
      ext u; simp [Fin.succAbove_ne]
    have hunit : (↑(hM'.unit⁻¹) : Matrix (Fin n) (Fin n) A) = ↑(hM.unit⁻¹) :=
      unit_inv_eq_of_mul_eq_one hM' (by rw [hsub]; exact mul_unit_inv_eq_one hM)
    have hself := borderedQuasidet_row_self (M.submatrix r.succAbove j.succAbove)
      (fun u => M (r.succAbove u) j) u_k hM
    rw [borderedQuasidet_def] at hself
    have hrow : (fun v => (Matrix.of fun a b => if a = r then M r b + c * M k b else M a b) r
        (j.succAbove v)) =
        (fun v => M r (j.succAbove v)) + c • (fun v => M k (j.succAbove v)) := by
      ext v; simp
    rw [quasidet_def, quasidet_def, hunit, hcol, hrow]
    simp only [Matrix.of_apply, ↓reduceIte, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hzero : c * (M k j - (fun v => M k (j.succAbove v)) ⬝ᵥ
        (↑(hM.unit⁻¹) *ᵥ fun u => M (r.succAbove u) j)) = 0 := by
      have h1 : (fun v => M k (j.succAbove v)) = M.submatrix r.succAbove j.succAbove u_k := by
        ext v; simp [huk]
      rw [h1, huk, hself, mul_zero]
    rw [mul_sub] at hzero
    rw [← sub_eq_zero, ← hzero]
    abel
  · obtain rfl | ⟨u_r, hur⟩ := Fin.eq_self_or_eq_succAbove i r
    · exact absurd rfl hri
    have hurk : u_r ≠ u_k := fun h => hrk (by rw [hur, huk, h])
    let E : Matrix (Fin n) (Fin n) A := 1 + Matrix.single u_r u_k c
    let Einv : Matrix (Fin n) (Fin n) A := 1 - Matrix.single u_r u_k c
    have hsq : Matrix.single u_r u_k c * Matrix.single u_r u_k c = 0 :=
      Matrix.single_mul_single_of_ne c u_r u_k u_r hurk.symm c
    have hEE : E * Einv = 1 := by simp [E, Einv, Matrix.mul_sub, Matrix.add_mul, hsq]
    have hEE' : Einv * E = 1 := by simp [E, Einv, Matrix.sub_mul, Matrix.mul_add, hsq]
    have hsub : (Matrix.of fun a b => if a = r then M r b + c * M k b else M a b).submatrix
        i.succAbove j.succAbove = E * M.submatrix i.succAbove j.succAbove := by
      ext u v
      rw [Matrix.submatrix_apply, Matrix.of_apply]
      simp only [E, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.submatrix_apply]
      by_cases hu : u = u_r
      · subst hu; rw [Matrix.single_mul_apply_same]; simp [hur, huk]
      · rw [Matrix.single_mul_apply_of_ne c u_r u_k u v hu]
        have hne : i.succAbove u ≠ r := by
          rw [hur]; exact fun h => hu (Fin.succAbove_right_injective h)
        simp [hne]
    have hcol : (fun u => (Matrix.of fun a b => if a = r then M r b + c * M k b else M a b)
        (i.succAbove u) j) = E *ᵥ (fun u => M (i.succAbove u) j) := by
      ext u
      simp only [E, Matrix.of_apply, add_mulVec, one_mulVec, Pi.add_apply, Matrix.single_mulVec]
      by_cases hu : u = u_r
      · subst hu; simp [hur, huk]
      · have hne : i.succAbove u ≠ r := by
          rw [hur]; exact fun h => hu (Fin.succAbove_right_injective h)
        simp [hu, hne]
    have hrow : (fun v => (Matrix.of fun a b => if a = r then M r b + c * M k b else M a b) i
        (j.succAbove v)) = fun v => M i (j.succAbove v) := by
      ext v; simp [Ne.symm hri]
    have hcorner : (Matrix.of fun a b => if a = r then M r b + c * M k b else M a b) i j =
        M i j := by
      simp [Ne.symm hri]
    rw [quasidet_eq_borderedQuasidet, quasidet_eq_borderedQuasidet]
    simp only [hsub, hcol, hrow, hcorner]
    exact borderedQuasidet_mul_left_unit (fun u => M (i.succAbove u) j)
      (fun v => M i (j.succAbove v)) (M i j) hEE hEE' hM _

/-- Adding a right multiple `col k * c` to column `l ≠ k` leaves `quasidet M i j` unchanged
whenever `j ≠ k`, without any invertibility assumption on `c`. -/
theorem quasidet_addCol_ne (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i : Fin (n + 1))
    {l k : Fin (n + 1)} (hlk : l ≠ k) {j : Fin (n + 1)} (hjk : j ≠ k) (c : A)
    (hM : IsUnit (M.submatrix i.succAbove j.succAbove))
    (hM' : IsUnit ((Matrix.of fun a b => if b = l then M a l + M a k * c else M a b).submatrix
      i.succAbove j.succAbove)) :
    quasidet (Matrix.of fun a b => if b = l then M a l + M a k * c else M a b) i j hM' =
      quasidet M i j hM := by
  obtain rfl | ⟨v_k, hvk⟩ := Fin.eq_self_or_eq_succAbove j k
  · exact absurd rfl hjk
  by_cases hlj : l = j
  · subst hlj
    have hsub : (Matrix.of fun a b => if b = l then M a l + M a k * c else M a b).submatrix
        i.succAbove l.succAbove = M.submatrix i.succAbove l.succAbove := by
      ext u v; simp [Fin.succAbove_ne]
    have hrow : (fun v => (Matrix.of fun a b => if b = l then M a l + M a k * c else M a b) i
        (l.succAbove v)) = fun v => M i (l.succAbove v) := by
      ext v; simp [Fin.succAbove_ne]
    have hunit : (↑(hM'.unit⁻¹) : Matrix (Fin n) (Fin n) A) = ↑(hM.unit⁻¹) :=
      unit_inv_eq_of_mul_eq_one hM' (by rw [hsub]; exact mul_unit_inv_eq_one hM)
    have hself := borderedQuasidet_col_self (M.submatrix i.succAbove l.succAbove)
      (fun v => M i (l.succAbove v)) v_k hM
    rw [borderedQuasidet_def] at hself
    have hcol : (fun u => (Matrix.of fun a b => if b = l then M a l + M a k * c else M a b)
        (i.succAbove u) l) =
        (fun u => M (i.succAbove u) l) + MulOpposite.op c • (fun u => M (i.succAbove u) k) := by
      ext u; simp
    rw [quasidet_def, quasidet_def, hunit, hrow, hcol]
    simp only [Matrix.of_apply, ↓reduceIte, mulVec_add, dotProduct_add, mulVec_smul,
      dotProduct_smul, op_smul_eq_mul]
    have hzero : (M i k - (fun v => M i (l.succAbove v)) ⬝ᵥ
        (↑(hM.unit⁻¹) *ᵥ fun u => M (i.succAbove u) k)) * c = 0 := by
      have h1 : (fun u => M (i.succAbove u) k) =
          fun u => M.submatrix i.succAbove l.succAbove u v_k := by
        ext u; simp [hvk]
      rw [h1, hvk, hself, zero_mul]
    rw [← sub_eq_zero]
    rw [sub_mul] at hzero
    rw [← hzero]
    abel
  · obtain rfl | ⟨v_l, hvl⟩ := Fin.eq_self_or_eq_succAbove j l
    · exact absurd rfl hlj
    have hvlk : v_k ≠ v_l := fun h => hlk (by rw [hvl, hvk, h])
    let E : Matrix (Fin n) (Fin n) A := 1 + Matrix.single v_k v_l c
    let Einv : Matrix (Fin n) (Fin n) A := 1 - Matrix.single v_k v_l c
    have hsq : Matrix.single v_k v_l c * Matrix.single v_k v_l c = 0 :=
      Matrix.single_mul_single_of_ne c v_k v_l v_k hvlk.symm c
    have hEE : E * Einv = 1 := by simp [E, Einv, Matrix.mul_sub, Matrix.add_mul, hsq]
    have hsub : (Matrix.of fun a b => if b = l then M a l + M a k * c else M a b).submatrix
        i.succAbove j.succAbove = M.submatrix i.succAbove j.succAbove * E := by
      ext u v
      rw [Matrix.submatrix_apply, Matrix.of_apply]
      simp only [E, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.submatrix_apply]
      by_cases hv : v = v_l
      · subst hv; rw [Matrix.mul_single_apply_same]; simp [hvl, hvk]
      · rw [Matrix.mul_single_apply_of_ne c v_k v_l u v hv]
        have hne : j.succAbove v ≠ l := by
          rw [hvl]; exact fun h => hv (Fin.succAbove_right_injective h)
        simp [hne]
    have hrow : (fun v => (Matrix.of fun a b => if b = l then M a l + M a k * c else M a b) i
        (j.succAbove v)) = (fun v => M i (j.succAbove v)) ᵥ* E := by
      ext v
      simp only [E, Matrix.of_apply, vecMul_add, vecMul_one, Pi.add_apply]
      have hvec : ((fun v => M i (j.succAbove v)) ᵥ* Matrix.single v_k v_l c) v =
          ((Matrix.of fun (_ : Unit) w => M i (j.succAbove w)) * Matrix.single v_k v_l c) () v :=
        rfl
      rw [hvec]
      by_cases hv : v = v_l
      · subst hv; rw [Matrix.mul_single_apply_same]; simp [hvl, hvk]
      · rw [Matrix.mul_single_apply_of_ne c v_k v_l () v hv]
        have hne : j.succAbove v ≠ l := by
          rw [hvl]; exact fun h => hv (Fin.succAbove_right_injective h)
        simp [hne]
    have hcol : (fun u => (Matrix.of fun a b => if b = l then M a l + M a k * c else M a b)
        (i.succAbove u) j) = fun u => M (i.succAbove u) j := by
      ext u; simp [Ne.symm hlj]
    have hcorner : (Matrix.of fun a b => if b = l then M a l + M a k * c else M a b) i j =
        M i j := by
      simp [Ne.symm hlj]
    rw [quasidet_eq_borderedQuasidet, quasidet_eq_borderedQuasidet]
    simp only [hsub, hrow, hcol, hcorner]
    exact borderedQuasidet_mul_right_unit (fun u => M (i.succAbove u) j)
      (fun v => M i (j.succAbove v)) (M i j) hEE hM _

end Operations

/-! ### 5. Derivative formulas for bimodule derivations -/

section Derivation

variable {k A m : Type*} [Fintype m] [DecidableEq m] [CommRing k] [Ring A] [Algebra k A]

private theorem deriv_mul_three (D : TauCeti.BimoduleDerivation k A A) (x y z : A) :
    D (x * y * z) = D x * y * z + x * D y * z + x * y * D z := by
  rw [D.leibniz, D.leibniz]
  simp only [smul_eq_mul, op_smul_eq_mul, add_mul, mul_assoc]
  abel

private theorem map_deriv_inv_eq (D : TauCeti.BimoduleDerivation k A A) (M : Matrix m m A)
    (hM : IsUnit M) :
    (↑(hM.unit⁻¹) : Matrix m m A).map D =
      -((↑(hM.unit⁻¹) : Matrix m m A) * M.map D * (↑(hM.unit⁻¹) : Matrix m m A)) := by
  let N : Matrix m m A := ↑(hM.unit⁻¹)
  have hMN : M * N = 1 := mul_unit_inv_eq_one hM
  have hNM : N * M = 1 := unit_inv_mul_eq_one hM
  have hsum : M * N.map D + M.map D * N = 0 := by
    ext i j
    have h0 : D ((M * N) i j) = 0 := by
      rw [hMN]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [Matrix.mul_apply, map_sum] at h0
    simp only [D.leibniz, smul_eq_mul, op_smul_eq_mul, Finset.sum_add_distrib] at h0
    simpa [Matrix.add_apply, Matrix.mul_apply, add_comm] using h0
  have hMND : M * N.map D = -(M.map D * N) := eq_neg_of_add_eq_zero_left hsum
  calc
    N.map D = (N * M) * N.map D := by rw [hNM, Matrix.one_mul]
    _ = N * (M * N.map D) := by rw [Matrix.mul_assoc]
    _ = -(N * M.map D * N) := by rw [hMND, Matrix.mul_neg, Matrix.mul_assoc]

/-- General derivative formula for `Matrix.borderedQuasidet` with respect to any
`TauCeti.BimoduleDerivation`. -/
theorem deriv_borderedQuasidet (D : TauCeti.BimoduleDerivation k A A) (M : Matrix m m A)
    (B C : m → A) (d : A) (hM : IsUnit M) :
    D (borderedQuasidet M B C d hM) =
      D d - (D ∘ C) ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B) +
        C ⬝ᵥ (((↑(hM.unit⁻¹) : Matrix m m A) * M.map D * (↑(hM.unit⁻¹) : Matrix m m A)) *ᵥ B) -
        C ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ (D ∘ B)) := by
  let N : Matrix m m A := ↑(hM.unit⁻¹)
  have hderiv : D (C ⬝ᵥ (N *ᵥ B)) =
      (D ∘ C) ⬝ᵥ (N *ᵥ B) + C ⬝ᵥ (N.map D *ᵥ B) + C ⬝ᵥ (N *ᵥ (D ∘ B)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, map_sum, ← mul_assoc,
      deriv_mul_three, Finset.sum_add_distrib, Function.comp_apply, Matrix.map_apply]
  rw [borderedQuasidet_def, map_sub, hderiv, map_deriv_inv_eq D M hM, neg_mulVec, dotProduct_neg]
  abel

/-- Derivative of a bordered quasideterminant when `M.map D` has a Grammian-like outer-product
decomposition `∑ r ∈ s, of (fun a b => E r a * F r b)`. -/
theorem deriv_borderedQuasidet_grammian {ι : Type*} (D : TauCeti.BimoduleDerivation k A A)
    (M : Matrix m m A) (B C : m → A) (d : A) (hM : IsUnit M) (s : Finset ι)
    (E F : ι → m → A) (hMD : M.map D = ∑ r ∈ s, Matrix.of (fun a b => E r a * F r b)) :
    D (borderedQuasidet M B C d hM) =
      borderedQuasidet M B (D ∘ C) (D d) hM + borderedQuasidet M (D ∘ B) C 0 hM +
        ∑ r ∈ s, borderedQuasidet M (E r) C 0 hM * borderedQuasidet M B (F r) 0 hM := by
  let N : Matrix m m A := ↑(hM.unit⁻¹)
  have hgram : C ⬝ᵥ ((N * M.map D * N) *ᵥ B) =
      ∑ r ∈ s, borderedQuasidet M (E r) C 0 hM * borderedQuasidet M B (F r) 0 hM := by
    rw [hMD, Matrix.mul_sum, Matrix.sum_mul, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have houter : N * Matrix.of (fun a b => E r a * F r b) * N =
        vecMulVec (N *ᵥ E r) (F r ᵥ* N) := by
      change N * vecMulVec (E r) (F r) * N = vecMulVec (N *ᵥ E r) (F r ᵥ* N)
      rw [mul_vecMulVec, vecMulVec_mul]
    rw [houter, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul,
      ← dotProduct_mulVec (F r) N B]
    rw [borderedQuasidet_zero, borderedQuasidet_zero, neg_mul_neg]
  rw [deriv_borderedQuasidet D M B C d hM, hgram, borderedQuasidet_def, borderedQuasidet_zero]
  abel

/-- Row-expansion derivative formula for `Matrix.borderedQuasidet`. -/
theorem deriv_borderedQuasidet_rows (D : TauCeti.BimoduleDerivation k A A) (M : Matrix m m A)
    (B C : m → A) (d : A) (hM : IsUnit M) :
    D (borderedQuasidet M B C d hM) =
      borderedQuasidet M B (D ∘ C) (D d) hM +
        ∑ k : m, borderedQuasidet M (Pi.single k 1) C 0 hM *
          borderedQuasidet M B (fun j => D (M k j)) (D (B k)) hM := by
  have hMD : M.map D =
      ∑ k ∈ Finset.univ, Matrix.of (fun a b => (Pi.single k (1 : A) : m → A) a * D (M k b)) := by
    ext a b; simp [Matrix.sum_apply, Pi.single_apply]
  rw [deriv_borderedQuasidet_grammian D M B C d hM Finset.univ
    (fun k => Pi.single k (1 : A)) (fun k j => D (M k j)) hMD]
  have hmid : borderedQuasidet M (D ∘ B) C 0 hM =
      ∑ k : m, borderedQuasidet M (Pi.single k 1) C 0 hM * D (B k) := by
    rw [borderedQuasidet_zero, dotProduct_mulVec, dotProduct]
    simp only [borderedQuasidet_basis_row, neg_mul, Finset.sum_neg_distrib, Function.comp_apply]
  rw [hmid, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add]
  congr 1
  simp only [borderedQuasidet_def]
  abel

/-- Column-expansion derivative formula for `Matrix.borderedQuasidet`. -/
theorem deriv_borderedQuasidet_cols (D : TauCeti.BimoduleDerivation k A A) (M : Matrix m m A)
    (B C : m → A) (d : A) (hM : IsUnit M) :
    D (borderedQuasidet M B C d hM) =
      borderedQuasidet M (D ∘ B) C (D d) hM +
        ∑ k : m, borderedQuasidet M (fun i => D (M i k)) C (D (C k)) hM *
          borderedQuasidet M B (Pi.single k 1) 0 hM := by
  have hMD : M.map D =
      ∑ k ∈ Finset.univ, Matrix.of (fun a b => D (M a k) * (Pi.single k (1 : A) : m → A) b) := by
    ext a b; simp [Matrix.sum_apply, Pi.single_apply]
  rw [deriv_borderedQuasidet_grammian D M B C d hM Finset.univ
    (fun k i => D (M i k)) (fun k => Pi.single k (1 : A)) hMD]
  have hC : -((D ∘ C) ⬝ᵥ ((↑(hM.unit⁻¹) : Matrix m m A) *ᵥ B)) =
      ∑ k : m, D (C k) * borderedQuasidet M B (Pi.single k 1) 0 hM := by
    rw [dotProduct]
    simp only [borderedQuasidet_basis_col, mul_neg, Finset.sum_neg_distrib, Function.comp_apply]
  have hfront : borderedQuasidet M B (D ∘ C) (D d) hM + borderedQuasidet M (D ∘ B) C 0 hM =
      borderedQuasidet M (D ∘ B) C (D d) hM +
        ∑ k : m, D (C k) * borderedQuasidet M B (Pi.single k 1) 0 hM := by
    rw [← hC]
    simp only [borderedQuasidet_def]
    abel
  rw [hfront, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul]
  congr 1
  simp only [borderedQuasidet_def]
  abel

end Derivation

/-! ### 6. Noncommutative non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on a `2 × 2` matrix over the noncommutative ring
`Matrix (Fin 2) (Fin 2) ℚ`, explicitly exhibiting `lam * |M|_{1,1} ≠ |M|_{1,1} * lam` between
left-row and right-column scaling. -/
theorem quasidet_noncomm_scaling_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ)) (lam : Matrix (Fin 2) (Fin 2) ℚ)
      (hM : IsUnit (M.submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove))
      (hRow : IsUnit ((Matrix.of fun a b => if a = Fin.last 1 then lam * M (Fin.last 1) b
        else M a b).submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove))
      (hCol : IsUnit ((Matrix.of fun a b => if b = Fin.last 1 then M a (Fin.last 1) * lam
        else M a b).submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove)),
      quasidet M (Fin.last 1) (Fin.last 1) hM = !![(1 : ℚ), 0; 0, -1] ∧
      quasidet (Matrix.of fun a b => if a = Fin.last 1 then lam * M (Fin.last 1) b else M a b)
        (Fin.last 1) (Fin.last 1) hRow = !![(1 : ℚ), -1; 0, -2] ∧
      quasidet (Matrix.of fun a b => if b = Fin.last 1 then M a (Fin.last 1) * lam else M a b)
        (Fin.last 1) (Fin.last 1) hCol = !![(1 : ℚ), 1; 0, -2] ∧
      quasidet (Matrix.of fun a b => if a = Fin.last 1 then lam * M (Fin.last 1) b else M a b)
        (Fin.last 1) (Fin.last 1) hRow ≠
      quasidet (Matrix.of fun a b => if b = Fin.last 1 then M a (Fin.last 1) * lam else M a b)
        (Fin.last 1) (Fin.last 1) hCol := by
  let a : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
  let aInv : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1; 0, 1]
  let b : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let c : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
  let d : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
  let lam : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 2]
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) := borderMatrix !![a] ![b] ![c] d
  have hA : IsUnit (!![a] : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℚ)) := by
    refine ⟨⟨!![a], !![aInv], ?_, ?_⟩, rfl⟩ <;>
    · ext i j u v; fin_cases i; fin_cases j; fin_cases u <;> fin_cases v <;>
        simp [a, aInv, Matrix.mul_apply]
  have hM : IsUnit (M.submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove) := by
    have hsub : M.submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove = !![a] := by
      rw [Fin.succAbove_last]
      refine Matrix.ext fun i j => ?_
      fin_cases i; fin_cases j
      exact borderMatrix_castSucc_castSucc !![a] ![b] ![c] d 0 0
    rw [hsub]
    exact hA
  have hRow : IsUnit ((Matrix.of fun r s => if r = Fin.last 1 then lam * M (Fin.last 1) s
      else M r s).submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove) := by
    have hsub : (Matrix.of fun r s => if r = Fin.last 1 then lam * M (Fin.last 1) s
        else M r s).submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove =
        M.submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove := by
      ext u v; simp [Fin.succAbove_ne]
    rw [hsub]
    exact hM
  have hCol : IsUnit ((Matrix.of fun r s => if s = Fin.last 1 then M r (Fin.last 1) * lam
      else M r s).submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove) := by
    have hsub : (Matrix.of fun r s => if s = Fin.last 1 then M r (Fin.last 1) * lam
        else M r s).submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove =
        M.submatrix (Fin.last 1).succAbove (Fin.last 1).succAbove := by
      ext u v; simp [Fin.succAbove_ne]
    rw [hsub]
    exact hM
  have hq : quasidet M (Fin.last 1) (Fin.last 1) hM = !![(1 : ℚ), 0; 0, -1] := by
    have hinv :
        (↑(hA.unit⁻¹) : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℚ)) = !![aInv] := by
      refine unit_inv_eq_of_mul_eq_one hA ?_
      ext i j u v; fin_cases i; fin_cases j; fin_cases u <;> fin_cases v <;>
        simp [a, aInv, Matrix.mul_apply]
    rw [quasidet_bordered_eq !![a] ![b] ![c] d hA hM, borderedQuasidet_def, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, mulVec, aInv, b, c, d]
  have hqRow : quasidet (Matrix.of fun r s => if r = Fin.last 1 then lam * M (Fin.last 1) s
      else M r s) (Fin.last 1) (Fin.last 1) hRow = !![(1 : ℚ), -1; 0, -2] := by
    rw [quasidet_row_mul_left_same M (Fin.last 1) (Fin.last 1) lam hM hRow, hq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam, Matrix.mul_apply]
  have hqCol : quasidet (Matrix.of fun r s => if s = Fin.last 1 then M r (Fin.last 1) * lam
      else M r s) (Fin.last 1) (Fin.last 1) hCol = !![(1 : ℚ), 1; 0, -2] := by
    rw [quasidet_col_mul_right_same M (Fin.last 1) (Fin.last 1) lam hM hCol, hq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam, Matrix.mul_apply]
  refine ⟨M, lam, hM, hRow, hCol, hq, hqRow, hqCol, ?_⟩
  intro heq
  have h01 := congrFun₂ heq 0 1
  rw [hqRow, hqCol] at h01
  norm_num at h01

/-- Concrete non-vacuity witness on a `2 × 2` invertible block matrix over the noncommutative ring
`Matrix (Fin 2) (Fin 2) ℚ` with non-commuting entries, verifying `borderedQuasidet` and
invariance under elementary row addition (`quasidet_addRow_ne`). -/
theorem borderedQuasidet_noncomm_fin_two_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ))
      (B C : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) (d c0 : Matrix (Fin 2) (Fin 2) ℚ)
      (hM : IsUnit M)
      (hAdd : IsUnit ((Matrix.of fun a b => if a = 0 then borderMatrix M B C d 0 b +
        c0 * borderMatrix M B C d 1 b else borderMatrix M B C d a b).submatrix
        (Fin.last 2).succAbove (Fin.last 2).succAbove)),
      M 0 0 * M 1 1 ≠ M 1 1 * M 0 0 ∧
      borderedQuasidet M B C d hM = !![(2 : ℚ), 1; -1, 1] ∧
      quasidet (Matrix.of fun a b => if a = 0 then borderMatrix M B C d 0 b +
        c0 * borderMatrix M B C d 1 b else borderMatrix M B C d a b)
        (Fin.last 2) (Fin.last 2) hAdd = borderedQuasidet M B C d hM := by
  let u : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
  let uInv : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1; 0, 1]
  let v : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
  let x : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 1]
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) := !![u, x; 0, v]
  let Minv : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) :=
    !![uInv, -(uInv * x * v); 0, v]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![!![0, 1; 1, 0], !![0, 0; 1, 0]]
  let d : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 2]
  let c0 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  have hM : IsUnit M := by
    refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩ <;>
    · ext i j r s; fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
        simp [M, Minv, u, uInv, v, x, Matrix.mul_apply]
  have hB : IsUnit ((borderMatrix M B C d).submatrix
      (Fin.last 2).succAbove (Fin.last 2).succAbove) := by
    have hsub : (borderMatrix M B C d).submatrix
        (Fin.last 2).succAbove (Fin.last 2).succAbove = M := by
      rw [Fin.succAbove_last]
      exact Matrix.ext fun i j => borderMatrix_castSucc_castSucc M B C d i j
    rw [hsub]
    exact hM
  let E : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) :=
    1 + Matrix.single (0 : Fin 2) (1 : Fin 2) c0
  let Einv : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) :=
    1 - Matrix.single (0 : Fin 2) (1 : Fin 2) c0
  have hsq : Matrix.single (0 : Fin 2) (1 : Fin 2) c0 *
      Matrix.single (0 : Fin 2) (1 : Fin 2) c0 = 0 :=
    Matrix.single_mul_single_of_ne c0 0 1 0 (by decide) c0
  have hE : IsUnit E := ⟨⟨E, Einv, by simp [E, Einv, Matrix.mul_sub, Matrix.add_mul, hsq],
    by simp [E, Einv, Matrix.sub_mul, Matrix.mul_add, hsq]⟩, rfl⟩
  have hAdd : IsUnit ((Matrix.of fun a b => if a = 0 then borderMatrix M B C d 0 b +
      c0 * borderMatrix M B C d 1 b else borderMatrix M B C d a b).submatrix
      (Fin.last 2).succAbove (Fin.last 2).succAbove) := by
    have hsub : (Matrix.of fun a b => if a = 0 then borderMatrix M B C d 0 b +
        c0 * borderMatrix M B C d 1 b else borderMatrix M B C d a b).submatrix
        (Fin.last 2).succAbove (Fin.last 2).succAbove = E * M := by
      rw [Fin.succAbove_last]
      refine Matrix.ext fun i j => ?_
      change (if i.castSucc = (0 : Fin 3) then
          borderMatrix M B C d (0 : Fin 2).castSucc j.castSucc +
            c0 * borderMatrix M B C d (1 : Fin 2).castSucc j.castSucc
        else borderMatrix M B C d i.castSucc j.castSucc) =
        ((1 + Matrix.single (0 : Fin 2) (1 : Fin 2) c0) * M) i j
      simp only [borderMatrix_castSucc_castSucc, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.single_mul_apply_same, Matrix.single_mul_apply_of_ne]
    rw [hsub]
    exact hE.mul hM
  have hnoncomm : M 0 0 * M 1 1 ≠ M 1 1 * M 0 0 := by
    intro heq
    have h00 := congrFun₂ heq 0 0
    simp [M, u, v, Matrix.mul_apply] at h00
  have hbq : borderedQuasidet M B C d hM = !![(2 : ℚ), 1; -1, 1] := by
    have hinv : (↑(hM.unit⁻¹) : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ)) = Minv := by
      refine unit_inv_eq_of_mul_eq_one hM ?_
      ext i j r s; fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
        simp [M, Minv, u, uInv, v, x, Matrix.mul_apply]
    rw [borderedQuasidet_def, hinv]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [dotProduct, mulVec, Fin.sum_univ_two, Minv, uInv, v, x, B, C, d]; norm_num
  refine ⟨M, B, C, d, c0, hM, hAdd, hnoncomm, hbq, ?_⟩
  rw [quasidet_addRow_ne (borderMatrix M B C d) (r := 0) (k := 1) (by decide)
    (i := Fin.last 2) (by decide) (Fin.last 2) c0 hB hAdd,
    quasidet_bordered_eq M B C d hM hB]

/-- Concrete non-vacuity witness for `Matrix.deriv_borderedQuasidet` using the inner commutator
derivation `[T, -]` on the noncommutative algebra `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem deriv_borderedQuasidet_commutator_witness :
    ∃ (D : TauCeti.BimoduleDerivation ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ))
      (M : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℚ))
      (B C : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ) (d : Matrix (Fin 2) (Fin 2) ℚ)
      (hM : IsUnit M),
      D (borderedQuasidet M B C d hM) = !![(0 : ℚ), 0; 2, 0] ∧
      D (borderedQuasidet M B C d hM) ≠ 0 := by
  let T : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
  let D : TauCeti.BimoduleDerivation ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
    { toFun := fun X => T * X - X * T
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r X => by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]; rfl
      map_one_eq_zero' := by simp
      leibniz' := fun X Y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, op_smul_eq_mul, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_assoc]
        abel }
  let a : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
  let aInv : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1; 0, 1]
  let M : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℚ) := !![a]
  let B : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ := ![!![0, 0; 1, 0]]
  let C : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ := ![!![1, 0; 0, 2]]
  let d : Matrix (Fin 2) (Fin 2) ℚ := 0
  have hM : IsUnit M := by
    refine ⟨⟨M, !![aInv], ?_, ?_⟩, rfl⟩ <;>
    · ext i j r s; fin_cases i; fin_cases j; fin_cases r <;> fin_cases s <;>
        simp [M, a, aInv, Matrix.mul_apply]
  have hinv : (↑(hM.unit⁻¹) : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℚ)) = !![aInv] := by
    refine unit_inv_eq_of_mul_eq_one hM ?_
    ext i j r s; fin_cases i; fin_cases j; fin_cases r <;> fin_cases s <;>
      simp [M, a, aInv, Matrix.mul_apply]
  have hD (X : Matrix (Fin 2) (Fin 2) ℚ) : D X = T * X - X * T := rfl
  have hval : D (borderedQuasidet M B C d hM) = !![(0 : ℚ), 0; 2, 0] := by
    rw [deriv_borderedQuasidet D M B C d hM, hinv]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.map_apply, hD, T, M, a, aInv, B, C, d, dotProduct, mulVec, vecMul,
        Matrix.mul_apply]
  refine ⟨D, M, B, C, d, hM, hval, ?_⟩
  intro h0
  have h10 := congrFun₂ h0 1 0
  rw [hval] at h10
  norm_num at h10

end Witnesses

end Matrix
