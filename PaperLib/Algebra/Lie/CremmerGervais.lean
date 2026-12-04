module

public import PaperLib.Algebra.Lie.YangBaxter
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cremmer–Gervais Shift Operators, Classical $R$-Matrices, and MYBE Identities

This module develops the matrix theory of the Cremmer–Gervais classical $R$-matrices on
`Matrix (Fin n) (Fin n) R` (over commutative rings `R` and characteristic-zero fields `K`):

1. Shift matrices `cgShiftBarMatrix` and `cgShiftMatrix`, shift endomorphisms `cgGamma` and
   `cgGammaAdj`, anti-diagonal transpose duality (`cgRevTranspose`), trace adjunction
   (`trace_cgGamma_mul`), block projection identities (`cgGamma_mul_cgGammaAdj_one`,
   `cgGammaAdj_mul_cgGamma_one`), iterated formulas, and nilpotency (`cgGamma_iterate_eq_zero`,
   `cgGammaAdj_iterate_eq_zero`).
2. Strict upper, diagonal, and strict lower triangular projections (`strictUpperProj`, `diagProj`,
   `strictLowerProj`), direct-sum decomposition, trace orthogonality, and Neumann resolvents
   `oneSubInvGamma` and `oneSubInvGammaAdj`.
3. Diagonal Cartan operators `cgR0` and `cgR0Bar`, Cremmer–Gervais classical $R$-matrices
   `cgRPlus` and `cgRPlusBar`, unital annihilation (`cgRPlus_one`, `cgRPlusBar_one`), and `n = 2, 3`
   rational witnesses.

## Main declarations

* `LieAlgebra.BelavinDrinfeld.cgShiftBarMatrix`, `cgShiftMatrix`, `cgGamma`, `cgGammaAdj`,
  `cgRevTranspose`, `trace_cgGamma_mul`, `cgGamma_mul_cgGammaAdj_one`,
  `cgGammaAdj_mul_cgGamma_one`, `cgGamma_iterate_eq_zero`, `cgGammaAdj_iterate_eq_zero`.
* `LieAlgebra.BelavinDrinfeld.strictUpperProj`, `diagProj`, `strictLowerProj`,
  `strictLower_add_diag_add_strictUpper`, `oneSubInvGamma`, `oneSubInvGammaAdj`,
  `one_sub_cgGamma_comp_oneSubInvGamma`, `oneSubInvGamma_comp_one_sub_cgGamma`.
* `LieAlgebra.BelavinDrinfeld.cgDiagMatrix`, `cgDiagBarMatrix`, `cgR0`, `cgR0Bar`, `cgRPlus`,
  `cgRPlusBar`, `cgRPlus_one`, `cgRPlusBar_one`, `diagTop`, `diagBot`,
  `cremmerGervaisRMatrix_witnesses`.
-/

public section

namespace LieAlgebra.BelavinDrinfeld

open scoped Matrix

/-! ### 1. Cremmer–Gervais Shift Matrices, Endomorphisms, and Duality -/

section ShiftOperators

/-- The upper-shift matrix `Sbar : Matrix (Fin n) (Fin n) R` with `(Sbar) i j = 1` if
`i.1 + 1 = j.1` and `0` otherwise. -/
def cgShiftBarMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ if i.1 + 1 = j.1 then 1 else 0

/-- Definitional expansion of `cgShiftBarMatrix`. -/
theorem cgShiftBarMatrix_def (n : ℕ) (R : Type*) [CommRing R] :
    cgShiftBarMatrix n R =
      Matrix.of fun i j : Fin n ↦ if i.1 + 1 = j.1 then 1 else 0 := by rfl

@[simp, grind =]
theorem cgShiftBarMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    cgShiftBarMatrix n R i j = if i.1 + 1 = j.1 then 1 else 0 := by rfl

/-- The lower-shift matrix `S = (cgShiftBarMatrix n R)ᵀ` with `S i j = 1` if `j.1 + 1 = i.1` and
`0` otherwise. -/
def cgShiftMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  (cgShiftBarMatrix n R)ᵀ

/-- Definitional expansion of `cgShiftMatrix`. -/
theorem cgShiftMatrix_def (n : ℕ) (R : Type*) [CommRing R] :
    cgShiftMatrix n R = (cgShiftBarMatrix n R)ᵀ := by rfl

@[simp, grind =]
theorem cgShiftMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    cgShiftMatrix n R i j = if j.1 + 1 = i.1 then 1 else 0 := by rfl

/-- The Cremmer–Gervais forward shift operator `γ(A) = S * A * Sbar` on `Matrix (Fin n) (Fin n) R`.
-/
def cgGamma (n : ℕ) (R : Type*) [CommRing R] : Module.End R (Matrix (Fin n) (Fin n) R) where
  toFun A := cgShiftMatrix n R * A * cgShiftBarMatrix n R
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional expansion of `cgGamma`. -/
theorem cgGamma_def (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    cgGamma n R A = cgShiftMatrix n R * A * cgShiftBarMatrix n R := by rfl

@[simp, grind =]
theorem cgGamma_apply (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    cgGamma n R A = cgShiftMatrix n R * A * cgShiftBarMatrix n R := by rfl

/-- The Cremmer–Gervais adjoint shift operator `γ*(A) = Sbar * A * S` on
`Matrix (Fin n) (Fin n) R`. -/
def cgGammaAdj (n : ℕ) (R : Type*) [CommRing R] : Module.End R (Matrix (Fin n) (Fin n) R) where
  toFun A := cgShiftBarMatrix n R * A * cgShiftMatrix n R
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional expansion of `cgGammaAdj`. -/
theorem cgGammaAdj_def (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    cgGammaAdj n R A = cgShiftBarMatrix n R * A * cgShiftMatrix n R := by rfl

@[simp, grind =]
theorem cgGammaAdj_apply (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    cgGammaAdj n R A = cgShiftBarMatrix n R * A * cgShiftMatrix n R := by rfl

/-- Anti-diagonal transposition `A ↦ (A.submatrix Fin.rev Fin.rev)ᵀ`, sending `(i, j)` to
`(j.rev, i.rev)`. -/
def cgRevTranspose (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun A := Matrix.of fun i j : Fin n ↦ A j.rev i.rev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `cgRevTranspose`. -/
theorem cgRevTranspose_def (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R A = Matrix.of fun i j : Fin n ↦ A j.rev i.rev := by rfl

@[simp, grind =]
theorem cgRevTranspose_apply (n : ℕ) (R : Type*) [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    cgRevTranspose n R A i j = A j.rev i.rev := by rfl

@[simp] theorem cgRevTranspose_cgRevTranspose {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (cgRevTranspose n R A) = A := by ext i j; simp

@[simp] theorem cgRevTranspose_one {n : ℕ} {R : Type*} [CommRing R] :
    cgRevTranspose n R (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.rev_eq_iff, eq_comm]

theorem cgRevTranspose_mul {n : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (A * B) = cgRevTranspose n R B * cgRevTranspose n R A := by
  ext i j; simp only [cgRevTranspose_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Fin.revPerm_apply, mul_comm]

@[simp] theorem trace_cgRevTranspose {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (cgRevTranspose n R A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, cgRevTranspose_apply]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ A i i)

@[simp] theorem cgRevTranspose_cgShiftBarMatrix {n : ℕ} {R : Type*} [CommRing R] :
    cgRevTranspose n R (cgShiftBarMatrix n R) = cgShiftBarMatrix n R := by
  ext i j; have hi := i.2; have hj := j.2
  simp only [cgRevTranspose_apply, cgShiftBarMatrix_apply, Fin.val_rev]
  by_cases h : i.1 + 1 = j.1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by omega))),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (h (by omega))),
      ite_eq_right_iff.mpr (fun hn ↦ False.elim (h hn))]

@[simp] theorem cgRevTranspose_cgShiftMatrix {n : ℕ} {R : Type*} [CommRing R] :
    cgRevTranspose n R (cgShiftMatrix n R) = cgShiftMatrix n R := by
  ext i j; have hi := i.2; have hj := j.2
  simp only [cgRevTranspose_apply, cgShiftMatrix_apply, Fin.val_rev]
  by_cases h : j.1 + 1 = i.1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (by omega))),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (h (by omega))),
      ite_eq_right_iff.mpr (fun hn ↦ False.elim (h hn))]

theorem cgRevTranspose_cgGamma {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (cgGamma n R A) = cgGammaAdj n R (cgRevTranspose n R A) := by
  rw [cgGamma_apply, cgGammaAdj_apply, cgRevTranspose_mul, cgRevTranspose_mul,
    cgRevTranspose_cgShiftBarMatrix, cgRevTranspose_cgShiftMatrix, Matrix.mul_assoc]

theorem cgRevTranspose_cgGammaAdj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (cgGammaAdj n R A) = cgGamma n R (cgRevTranspose n R A) := by
  rw [cgGammaAdj_apply, cgGamma_apply, cgRevTranspose_mul, cgRevTranspose_mul,
    cgRevTranspose_cgShiftBarMatrix, cgRevTranspose_cgShiftMatrix, Matrix.mul_assoc]

/-- Product `S * Sbar` equals the diagonal projector killing index `0`. -/
theorem cgShiftMatrix_mul_cgShiftBarMatrix (n : ℕ) (R : Type*) [CommRing R] :
    cgShiftMatrix n R * cgShiftBarMatrix n R =
      Matrix.diagonal fun i : Fin n ↦ if 0 < i.1 then (1 : R) else 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hi : 0 < i.1
  · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩
      (fun k _ hk ↦ by have :=
        Fin.val_ne_of_ne hk; dsimp at this; simp [show k.1 + 1 ≠ i.1 by omega])
      (fun h ↦ (h (Finset.mem_univ _)).elim), cgShiftMatrix_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by dsimp; omega))), one_mul,
        cgShiftBarMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [hi, show i.1 - 1 + 1 = i.1 by omega]
    · have := Fin.val_ne_of_ne hij
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij (Fin.ext (by dsimp at h; omega)))),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
  · rw [Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 + 1 ≠ i.1 by omega]]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hij]

/-- Product `Sbar * S` equals the diagonal projector killing index `n - 1`. -/
theorem cgShiftBarMatrix_mul_cgShiftMatrix (n : ℕ) (R : Type*) [CommRing R] :
    cgShiftBarMatrix n R * cgShiftMatrix n R =
      Matrix.diagonal fun i : Fin n ↦ if i.1 + 1 < n then (1 : R) else 0 := by
  have h := congrArg (cgRevTranspose n R) (cgShiftMatrix_mul_cgShiftBarMatrix n R)
  rw [cgRevTranspose_mul, cgRevTranspose_cgShiftBarMatrix, cgRevTranspose_cgShiftMatrix] at h
  rw [h]; ext i j; have hi := i.2
  simp only [cgRevTranspose_apply, Matrix.diagonal_apply, Fin.rev_eq_iff, eq_comm, Fin.val_rev]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i.1 + 1 < n
    · simp [hlt, show 0 < n - (i.1 + 1) by omega]
    · simp [hlt, show ¬ (0 < n - (i.1 + 1)) by omega]
  · simp [hij]

/-- Entrywise formula for `cgGamma n R A`. -/
theorem cgGamma_entry {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    cgGamma n R A i j =
      if h : 0 < i.1 ∧ 0 < j.1 then A ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0 := by
  rw [cgGamma_apply, Matrix.mul_apply]
  by_cases hj : 0 < j.1
  · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩
      (fun k _ hk ↦ by have :=
        Fin.val_ne_of_ne hk; dsimp at this; simp [show k.1 + 1 ≠ j.1 by omega])
      (fun h ↦ (h (Finset.mem_univ _)).elim), cgShiftBarMatrix_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by dsimp; omega))), mul_one, Matrix.mul_apply]
    by_cases hi : 0 < i.1
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hi, hj⟩), Finset.sum_eq_single ⟨i.1 - 1, by omega⟩
        (fun k _ hk ↦ by have :=
          Fin.val_ne_of_ne hk; dsimp at this; simp [show k.1 + 1 ≠ i.1 by omega])
        (fun h ↦ (h (Finset.mem_univ _)).elim), cgShiftMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by dsimp; omega))), one_mul]
    · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hi h.1)]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 + 1 ≠ i.1 by omega]
  · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hj h.2)]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 + 1 ≠ j.1 by omega]

/-- Entrywise formula for `cgGammaAdj n R A`. -/
theorem cgGammaAdj_entry {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    cgGammaAdj n R A i j =
      if h : i.1 + 1 < n ∧ j.1 + 1 < n then A ⟨i.1 + 1, h.1⟩ ⟨j.1 + 1, h.2⟩ else 0 := by
  have h := congrFun (congrFun (cgRevTranspose_cgGamma (cgRevTranspose n R A)) i) j
  rw [cgRevTranspose_cgRevTranspose] at h; rw [← h]
  simp only [cgRevTranspose_apply, cgGamma_entry, Fin.val_rev]
  have hi := i.2; have hj := j.2
  by_cases hlt : i.1 + 1 < n ∧ j.1 + 1 < n
  · rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true hlt)]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  · rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false hlt)]

/-- Trace adjunction between `cgGamma` and `cgGammaAdj`. -/
theorem trace_cgGamma_mul {n : ℕ} {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) :
    (cgGamma n R A * B).trace = (A * cgGammaAdj n R B).trace := by
  rw [cgGamma_apply, cgGammaAdj_apply, Matrix.mul_assoc (cgShiftMatrix n R * A),
    Matrix.trace_mul_comm (cgShiftMatrix n R * A), ← Matrix.mul_assoc, Matrix.trace_mul_comm _ A]

/-- Trace adjunction for `k`-fold iterates. -/
theorem trace_cgGamma_iterate_mul {n : ℕ} {R : Type*} [CommRing R]
    (k : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    ((cgGamma n R)^[k] A * B).trace = (A * (cgGammaAdj n R)^[k] B).trace := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih,
      trace_cgGamma_mul]

/-- Block formula `cgGamma n R (cgGammaAdj n R A)` zeroes row `0` and column `0`. -/
theorem cgGamma_comp_cgGammaAdj_entry {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    cgGamma n R (cgGammaAdj n R A) i j = if 0 < i.1 ∧ 0 < j.1 then A i j else 0 := by
  rw [cgGamma_entry]
  by_cases hij : 0 < i.1 ∧ 0 < j.1
  · rw [dite_eq_left_of_eq_true (eq_true hij), ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij)),
      cgGammaAdj_entry, dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  · rw [dite_eq_right_of_eq_false (eq_false hij), ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]

/-- Block formula `cgGammaAdj n R (cgGamma n R A)` zeroes row `n - 1` and column `n - 1`. -/
theorem cgGammaAdj_comp_cgGamma_entry {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    cgGammaAdj n R (cgGamma n R A) i j = if i.1 + 1 < n ∧ j.1 + 1 < n then A i j else 0 := by
  rw [cgGammaAdj_entry]
  by_cases hij : i.1 + 1 < n ∧ j.1 + 1 < n
  · rw [dite_eq_left_of_eq_true (eq_true hij), ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij)),
      cgGamma_entry, dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false hij), ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]

/-- Block projection formula for `cgGamma n R (cgGammaAdj n R A)`. -/
theorem cgGamma_mul_cgGammaAdj_one {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgGamma n R (cgGammaAdj n R A) =
      (cgShiftMatrix n R * cgShiftBarMatrix n R) * A *
        (cgShiftMatrix n R * cgShiftBarMatrix n R) := by
  ext i j; rw [cgGamma_comp_cgGammaAdj_entry, cgShiftMatrix_mul_cgShiftBarMatrix,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : 0 < i.1 <;> by_cases hj : 0 < j.1 <;> simp [hi, hj]

/-- Block projection formula for `cgGammaAdj n R (cgGamma n R A)`. -/
theorem cgGammaAdj_mul_cgGamma_one {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgGammaAdj n R (cgGamma n R A) =
      (cgShiftBarMatrix n R * cgShiftMatrix n R) * A *
        (cgShiftBarMatrix n R * cgShiftMatrix n R) := by
  ext i j; rw [cgGammaAdj_comp_cgGamma_entry, cgShiftBarMatrix_mul_cgShiftMatrix,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i.1 + 1 < n <;> by_cases hj : j.1 + 1 < n <;> simp [hi, hj]

/-- Entrywise formula for `k`-fold iteration `(cgGamma n R)^[k] A`. -/
theorem cgGamma_iterate_entry {n : ℕ} {R : Type*} [CommRing R]
    (k : ℕ) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (cgGamma n R)^[k] A i j =
      if h : k ≤ i.1 ∧ k ≤ j.1 then A ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩ else 0 := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cgGamma_entry]
    by_cases hpos : 0 < i.1 ∧ 0 < j.1
    · rw [dite_eq_left_of_eq_true (eq_true hpos), ih]
      by_cases hk : k + 1 ≤ i.1 ∧ k + 1 ≤ j.1
      · rw [dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
          dite_eq_left_of_eq_true (eq_true hk)]
        congr 1 <;> exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right_of_eq_false (eq_false (by dsimp; omega)),
          dite_eq_right_of_eq_false (eq_false hk)]
    · rw [dite_eq_right_of_eq_false (eq_false hpos),
        dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Entrywise formula for `k`-fold iteration `(cgGammaAdj n R)^[k] A`. -/
theorem cgGammaAdj_iterate_entry {n : ℕ} {R : Type*} [CommRing R]
    (k : ℕ) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (cgGammaAdj n R)^[k] A i j =
      if h : i.1 + k < n ∧ j.1 + k < n then A ⟨i.1 + k, h.1⟩ ⟨j.1 + k, h.2⟩ else 0 := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cgGammaAdj_entry]
    by_cases hlt : i.1 + 1 < n ∧ j.1 + 1 < n
    · rw [dite_eq_left_of_eq_true (eq_true hlt), ih]
      by_cases hk : i.1 + (k + 1) < n ∧ j.1 + (k + 1) < n
      · rw [dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
          dite_eq_left_of_eq_true (eq_true hk)]
        congr 1 <;> exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right_of_eq_false (eq_false (by dsimp; omega)),
          dite_eq_right_of_eq_false (eq_false hk)]
    · rw [dite_eq_right_of_eq_false (eq_false hlt),
        dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Nilpotency of `cgGamma`: `(cgGamma n R)^[n] A = 0`. -/
@[simp] theorem cgGamma_iterate_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (cgGamma n R)^[n] A = 0 := by
  ext i j; rw [cgGamma_iterate_entry]
  rw [dite_eq_right_of_eq_false (eq_false fun h ↦ absurd h.1 (not_le.mpr i.2)), Matrix.zero_apply]

/-- Nilpotency of `cgGammaAdj`: `(cgGammaAdj n R)^[n] A = 0`. -/
@[simp] theorem cgGammaAdj_iterate_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (cgGammaAdj n R)^[n] A = 0 := by
  ext i j; rw [cgGammaAdj_iterate_entry]
  rw [dite_eq_right_of_eq_false (eq_false fun h ↦ by omega), Matrix.zero_apply]

end ShiftOperators

/-! ### 2. Triangular Projections and Neumann Resolvents -/

section TriangularAndResolvents

/-- Strict upper-triangular projection on `Matrix (Fin n) (Fin n) R`. -/
def strictUpperProj (n : ℕ) (R : Type*) [CommRing R] :
    Module.End R (Matrix (Fin n) (Fin n) R) where
  toFun A := Matrix.of fun i j : Fin n ↦ if i < j then A i j else 0
  map_add' A B := by ext i j; by_cases h : i < j <;> simp [h]
  map_smul' c A := by ext i j; by_cases h : i < j <;> simp [h]

/-- Definitional expansion of `strictUpperProj`. -/
theorem strictUpperProj_def (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    strictUpperProj n R A = Matrix.of fun i j : Fin n ↦ if i < j then A i j else 0 := by rfl

@[simp, grind =]
theorem strictUpperProj_apply (n : ℕ) (R : Type*) [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    strictUpperProj n R A i j = if i < j then A i j else 0 := by rfl

/-- Diagonal projection on `Matrix (Fin n) (Fin n) R`. -/
def diagProj (n : ℕ) (R : Type*) [CommRing R] :
    Module.End R (Matrix (Fin n) (Fin n) R) where
  toFun A := Matrix.of fun i j : Fin n ↦ if i = j then A i j else 0
  map_add' A B := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c A := by ext i j; by_cases h : i = j <;> simp [h]

/-- Definitional expansion of `diagProj`. -/
theorem diagProj_def (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    diagProj n R A = Matrix.of fun i j : Fin n ↦ if i = j then A i j else 0 := by rfl

@[simp, grind =]
theorem diagProj_apply (n : ℕ) (R : Type*) [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    diagProj n R A i j = if i = j then A i j else 0 := by rfl

/-- Strict lower-triangular projection on `Matrix (Fin n) (Fin n) R`. -/
def strictLowerProj (n : ℕ) (R : Type*) [CommRing R] :
    Module.End R (Matrix (Fin n) (Fin n) R) where
  toFun A := Matrix.of fun i j : Fin n ↦ if j < i then A i j else 0
  map_add' A B := by ext i j; by_cases h : j < i <;> simp [h]
  map_smul' c A := by ext i j; by_cases h : j < i <;> simp [h]

/-- Definitional expansion of `strictLowerProj`. -/
theorem strictLowerProj_def (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    strictLowerProj n R A = Matrix.of fun i j : Fin n ↦ if j < i then A i j else 0 := by rfl

@[simp, grind =]
theorem strictLowerProj_apply (n : ℕ) (R : Type*) [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    strictLowerProj n R A i j = if j < i then A i j else 0 := by rfl

/-- Direct-sum decomposition `strictLowerProj A + diagProj A + strictUpperProj A = A`. -/
theorem strictLower_add_diag_add_strictUpper {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictLowerProj n R A + diagProj n R A + strictUpperProj n R A = A := by
  ext i j
  simp only [Matrix.add_apply, strictLowerProj_apply, diagProj_apply, strictUpperProj_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, not_lt.mpr hij.le, hij.ne]
  · simp
  · simp [hij, not_lt.mpr hij.le, hij.ne']

@[simp] theorem strictUpperProj_idem {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictUpperProj n R (strictUpperProj n R A) = strictUpperProj n R A := by
  ext i j; by_cases h : i < j <;> simp [h]

@[simp] theorem diagProj_idem {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    diagProj n R (diagProj n R A) = diagProj n R A := by
  ext i j; by_cases h : i = j <;> simp [h]

@[simp] theorem strictLowerProj_idem {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictLowerProj n R (strictLowerProj n R A) = strictLowerProj n R A := by
  ext i j; by_cases h : j < i <;> simp [h]

@[simp] theorem diagProj_strictUpperProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    diagProj n R (strictUpperProj n R A) = 0 := by
  ext i j; by_cases h : i = j <;> simp [h]

@[simp] theorem diagProj_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    diagProj n R (strictLowerProj n R A) = 0 := by
  ext i j; by_cases h : i = j <;> simp [h]

@[simp] theorem strictUpperProj_diagProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictUpperProj n R (diagProj n R A) = 0 := by
  ext i j; by_cases h : i < j <;> simp [h, ne_of_lt]

@[simp] theorem strictUpperProj_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictUpperProj n R (strictLowerProj n R A) = 0 := by
  ext i j; by_cases h : i < j <;> simp [h, not_lt.mpr (le_of_lt _)]

@[simp] theorem strictLowerProj_diagProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictLowerProj n R (diagProj n R A) = 0 := by
  ext i j; by_cases h : j < i <;> simp [h, ne_of_gt]

@[simp] theorem strictLowerProj_strictUpperProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictLowerProj n R (strictUpperProj n R A) = 0 := by
  ext i j; by_cases h : j < i <;> simp [h, not_lt.mpr (le_of_lt _)]

@[simp] theorem strictUpperProj_one {n : ℕ} {R : Type*} [CommRing R] :
    (strictUpperProj n R 1 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j; by_cases h : i < j <;> simp [h, ne_of_lt]

@[simp] theorem diagProj_one {n : ℕ} {R : Type*} [CommRing R] :
    (diagProj n R 1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp] theorem strictLowerProj_one {n : ℕ} {R : Type*} [CommRing R] :
    (strictLowerProj n R 1 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j; by_cases h : j < i <;> simp [h, ne_of_gt]

@[simp] theorem trace_diagProj {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (diagProj n R A).trace = A.trace := by simp [Matrix.trace]

@[simp] theorem trace_strictUpperProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (strictUpperProj n R A).trace = 0 := by simp [Matrix.trace]

@[simp] theorem trace_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (strictLowerProj n R A).trace = 0 := by simp [Matrix.trace]

@[simp] theorem cgRevTranspose_strictUpperProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (strictUpperProj n R A) = strictUpperProj n R (cgRevTranspose n R A) := by
  ext i j; simp only [cgRevTranspose_apply, strictUpperProj_apply, Fin.rev_lt_rev]

@[simp] theorem cgRevTranspose_diagProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (diagProj n R A) = diagProj n R (cgRevTranspose n R A) := by
  ext i j; simp only [cgRevTranspose_apply, diagProj_apply, Fin.rev_inj, eq_comm]

@[simp] theorem cgRevTranspose_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (strictLowerProj n R A) = strictLowerProj n R (cgRevTranspose n R A) := by
  ext i j; simp only [cgRevTranspose_apply, strictLowerProj_apply, Fin.rev_lt_rev]

/-- Trace orthogonality of two strictly upper-triangular matrices. -/
theorem trace_strictUpperProj_mul_strictUpperProj {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (strictUpperProj n R A * strictUpperProj n R B).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i < k
  · simp [hik, not_lt.mpr hik.le]
  · simp [hik]

/-- Trace orthogonality of two strictly lower-triangular matrices. -/
theorem trace_strictLowerProj_mul_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (strictLowerProj n R A * strictLowerProj n R B).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k < i
  · simp [hki, not_lt.mpr hki.le]
  · simp [hki]

/-- Trace orthogonality of diagonal and strictly upper-triangular matrices. -/
theorem trace_diagProj_mul_strictUpperProj {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (diagProj n R A * strictUpperProj n R B).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- Trace orthogonality of diagonal and strictly lower-triangular matrices. -/
theorem trace_diagProj_mul_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (diagProj n R A * strictLowerProj n R B).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- `cgGamma` preserves strict upper triangularity. -/
theorem cgGamma_strictUpperProj {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    strictUpperProj n R (cgGamma n R (strictUpperProj n R A)) =
      cgGamma n R (strictUpperProj n R A) := by
  ext i j; rw [strictUpperProj_apply]
  by_cases hij : i < j
  · simp [hij]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), cgGamma_entry]
    by_cases hpos : 0 < i.1 ∧ 0 < j.1
    · rw [dite_eq_left_of_eq_true (eq_true hpos), strictUpperProj_apply]
      have hnot : ¬ ((⟨i.1 - 1, by omega⟩ : Fin n) < ⟨j.1 - 1, by omega⟩) :=
        not_lt.mpr (Fin.mk_le_mk.mpr (by have := not_lt.mp hij; omega))
      simp [hnot]
    · rw [dite_eq_right_of_eq_false (eq_false hpos)]

/-- `cgGammaAdj` preserves strict lower triangularity. -/
theorem cgGammaAdj_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictLowerProj n R (cgGammaAdj n R (strictLowerProj n R A)) =
      cgGammaAdj n R (strictLowerProj n R A) := by
  ext i j; rw [strictLowerProj_apply]
  by_cases hij : j < i
  · simp [hij]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), cgGammaAdj_entry]
    by_cases hlt : i.1 + 1 < n ∧ j.1 + 1 < n
    · rw [dite_eq_left_of_eq_true (eq_true hlt), strictLowerProj_apply]
      have hnot : ¬ ((⟨j.1 + 1, hlt.2⟩ : Fin n) < ⟨i.1 + 1, hlt.1⟩) :=
        not_lt.mpr (Fin.mk_le_mk.mpr (by have := not_lt.mp hij; omega))
      simp [hnot]
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]

/-- `cgGammaAdj` preserves diagonality. -/
theorem cgGammaAdj_diagProj {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    diagProj n R (cgGammaAdj n R (diagProj n R A)) = cgGammaAdj n R (diagProj n R A) := by
  ext i j; rw [diagProj_apply]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), cgGammaAdj_entry]
    by_cases hlt : i.1 + 1 < n ∧ j.1 + 1 < n
    · rw [dite_eq_left_of_eq_true (eq_true hlt), diagProj_apply]
      have hne : (⟨i.1 + 1, hlt.1⟩ : Fin n) ≠ ⟨j.1 + 1, hlt.2⟩ :=
        fun h ↦ hij (Fin.ext (by have := Fin.mk.inj h; omega))
      simp [hne]
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]

/-- The truncated Neumann series `∑_{k < n} γ^k` representing `(1 - γ)⁻¹` on
`Matrix (Fin n) (Fin n) R`. -/
def oneSubInvGamma (n : ℕ) (R : Type*) [CommRing R] :
    Module.End R (Matrix (Fin n) (Fin n) R) :=
  ∑ k ∈ Finset.range n, (cgGamma n R) ^ k

/-- Definitional expansion of `oneSubInvGamma`. -/
theorem oneSubInvGamma_def (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    oneSubInvGamma n R A = ∑ k ∈ Finset.range n, (cgGamma n R)^[k] A := by
  simp only [oneSubInvGamma, LinearMap.sum_apply, pow_apply_eq_iterate]

@[simp, grind =]
theorem oneSubInvGamma_apply (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    oneSubInvGamma n R A = ∑ k ∈ Finset.range n, (cgGamma n R)^[k] A :=
  oneSubInvGamma_def n R A

/-- The truncated Neumann series `∑_{k < n} (γ*)^k` representing `(1 - γ*)⁻¹` on
`Matrix (Fin n) (Fin n) R`. -/
def oneSubInvGammaAdj (n : ℕ) (R : Type*) [CommRing R] :
    Module.End R (Matrix (Fin n) (Fin n) R) :=
  ∑ k ∈ Finset.range n, (cgGammaAdj n R) ^ k

/-- Definitional expansion of `oneSubInvGammaAdj`. -/
theorem oneSubInvGammaAdj_def (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    oneSubInvGammaAdj n R A = ∑ k ∈ Finset.range n, (cgGammaAdj n R)^[k] A := by
  simp only [oneSubInvGammaAdj, LinearMap.sum_apply, pow_apply_eq_iterate]

@[simp, grind =]
theorem oneSubInvGammaAdj_apply (n : ℕ) (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    oneSubInvGammaAdj n R A = ∑ k ∈ Finset.range n, (cgGammaAdj n R)^[k] A :=
  oneSubInvGammaAdj_def n R A

theorem cgRevTranspose_oneSubInvGamma {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (oneSubInvGamma n R A) = oneSubInvGammaAdj n R (cgRevTranspose n R A) := by
  have hit : ∀ k : ℕ, cgRevTranspose n R ((cgGamma n R)^[k] A) =
      (cgGammaAdj n R)^[k] (cgRevTranspose n R A) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        cgRevTranspose_cgGamma, ih]
  rw [oneSubInvGamma_apply, oneSubInvGammaAdj_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hit k

theorem cgRevTranspose_oneSubInvGammaAdj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    cgRevTranspose n R (oneSubInvGammaAdj n R A) = oneSubInvGamma n R (cgRevTranspose n R A) := by
  have h := congrArg (cgRevTranspose n R) (cgRevTranspose_oneSubInvGamma (cgRevTranspose n R A))
  rw [cgRevTranspose_cgRevTranspose (oneSubInvGamma n R (cgRevTranspose n R A)),
    cgRevTranspose_cgRevTranspose A] at h
  exact h.symm

/-- Shift identity `γ ∘ (1 - γ)⁻¹ = (1 - γ)⁻¹ - id`. -/
theorem cgGamma_comp_oneSubInvGamma (n : ℕ) (R : Type*) [CommRing R] :
    (cgGamma n R).comp (oneSubInvGamma n R) = oneSubInvGamma n R - LinearMap.id := by
  refine LinearMap.ext fun A ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, oneSubInvGamma_apply, map_sum]
  have hshift : (∑ x ∈ Finset.range n, cgGamma n R ((cgGamma n R)^[x] A)) =
      ∑ x ∈ Finset.range n, (cgGamma n R)^[x + 1] A :=
    Finset.sum_congr rfl fun x _ ↦ (Function.iterate_succ_apply' (cgGamma n R) x A).symm
  have h1 := Finset.sum_range_succ' (fun k ↦ (cgGamma n R)^[k] A) n
  have h2 := Finset.sum_range_succ (fun k ↦ (cgGamma n R)^[k] A) n
  rw [Function.iterate_zero_apply] at h1; rw [cgGamma_iterate_eq_zero, add_zero] at h2
  rw [hshift]; exact eq_sub_of_add_eq (h1.symm.trans h2)

/-- Shift identity `γ* ∘ (1 - γ*)⁻¹ = (1 - γ*)⁻¹ - id`. -/
theorem cgGammaAdj_comp_oneSubInvGammaAdj (n : ℕ) (R : Type*) [CommRing R] :
    (cgGammaAdj n R).comp (oneSubInvGammaAdj n R) = oneSubInvGammaAdj n R - LinearMap.id := by
  refine LinearMap.ext fun A ↦ ?_
  have h := congrArg (cgRevTranspose n R)
    (DFunLike.congr_fun (cgGamma_comp_oneSubInvGamma n R) (cgRevTranspose n R A))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    cgRevTranspose_cgGamma, cgRevTranspose_oneSubInvGamma, cgRevTranspose_cgRevTranspose] at h
  exact h

/-- Right inverse identity `(id - cgGamma) ∘ oneSubInvGamma = id`. -/
theorem one_sub_cgGamma_comp_oneSubInvGamma (n : ℕ) (R : Type*) [CommRing R] :
    (LinearMap.id - cgGamma n R).comp (oneSubInvGamma n R) = LinearMap.id := by
  rw [LinearMap.sub_comp, LinearMap.id_comp, cgGamma_comp_oneSubInvGamma]; abel

/-- Left inverse identity `oneSubInvGamma ∘ (id - cgGamma) = id`. -/
theorem oneSubInvGamma_comp_one_sub_cgGamma (n : ℕ) (R : Type*) [CommRing R] :
    (oneSubInvGamma n R).comp (LinearMap.id - cgGamma n R) = LinearMap.id := by
  refine LinearMap.ext fun A ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    oneSubInvGamma_apply, oneSubInvGamma_apply]
  have hshift : (∑ x ∈ Finset.range n, (cgGamma n R)^[x] (cgGamma n R A)) =
      ∑ x ∈ Finset.range n, (cgGamma n R)^[x + 1] A :=
    Finset.sum_congr rfl fun x _ ↦ Function.iterate_succ_apply (cgGamma n R) x A
  have h1 := Finset.sum_range_succ' (fun k ↦ (cgGamma n R)^[k] A) n
  have h2 := Finset.sum_range_succ (fun k ↦ (cgGamma n R)^[k] A) n
  rw [Function.iterate_zero_apply] at h1; rw [cgGamma_iterate_eq_zero, add_zero] at h2
  rw [hshift, ← h2, h1, add_sub_cancel_left]

/-- Right inverse identity `(id - cgGammaAdj) ∘ oneSubInvGammaAdj = id`. -/
theorem one_sub_cgGammaAdj_comp_oneSubInvGammaAdj (n : ℕ) (R : Type*) [CommRing R] :
    (LinearMap.id - cgGammaAdj n R).comp (oneSubInvGammaAdj n R) = LinearMap.id := by
  rw [LinearMap.sub_comp, LinearMap.id_comp, cgGammaAdj_comp_oneSubInvGammaAdj]; abel

/-- Left inverse identity `oneSubInvGammaAdj ∘ (id - cgGammaAdj) = id`. -/
theorem oneSubInvGammaAdj_comp_one_sub_cgGammaAdj (n : ℕ) (R : Type*) [CommRing R] :
    (oneSubInvGammaAdj n R).comp (LinearMap.id - cgGammaAdj n R) = LinearMap.id := by
  refine LinearMap.ext fun A ↦ ?_
  have h := congrArg (cgRevTranspose n R)
    (DFunLike.congr_fun (oneSubInvGamma_comp_one_sub_cgGamma n R) (cgRevTranspose n R A))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    cgRevTranspose_oneSubInvGamma, cgRevTranspose_cgGamma, cgRevTranspose_cgRevTranspose] at h
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [map_sub]; exact h

private lemma iterate_proj_id {n : ℕ} {R : Type*} [CommRing R]
    (f P : Module.End R (Matrix (Fin n) (Fin n) R))
    (hP : ∀ X, P (P X) = P X) (hf : ∀ X, P (f (P X)) = f (P X)) (A : Matrix (Fin n) (Fin n) R)
    (k : ℕ) : P (f^[k] (P A)) = f^[k] (P A) := by
  induction k with
  | zero => exact hP A
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, hf, ih]

/-- `oneSubInvGamma` preserves strict upper triangularity. -/
theorem oneSubInvGamma_strictUpperProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictUpperProj n R (oneSubInvGamma n R (strictUpperProj n R A)) =
      oneSubInvGamma n R (strictUpperProj n R A) := by
  rw [oneSubInvGamma_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    iterate_proj_id (cgGamma n R)
      (strictUpperProj n R) strictUpperProj_idem cgGamma_strictUpperProj A k

/-- `oneSubInvGammaAdj` preserves strict lower triangularity. -/
theorem oneSubInvGammaAdj_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictLowerProj n R (oneSubInvGammaAdj n R (strictLowerProj n R A)) =
      oneSubInvGammaAdj n R (strictLowerProj n R A) := by
  rw [oneSubInvGammaAdj_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    iterate_proj_id (cgGammaAdj n R) (strictLowerProj n R) strictLowerProj_idem
      cgGammaAdj_strictLowerProj A k

/-- `cgGammaAdj ∘ oneSubInvGammaAdj` preserves strict lower triangularity. -/
theorem cgGammaAdj_oneSubInvGammaAdj_strictLowerProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    strictLowerProj n R (cgGammaAdj n R (oneSubInvGammaAdj n R (strictLowerProj n R A))) =
      cgGammaAdj n R (oneSubInvGammaAdj n R (strictLowerProj n R A)) := by
  rw [← oneSubInvGammaAdj_strictLowerProj A, cgGammaAdj_strictLowerProj]

/-- `oneSubInvGammaAdj` preserves diagonality. -/
theorem oneSubInvGammaAdj_diagProj {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    diagProj n R (oneSubInvGammaAdj n R (diagProj n R A)) =
      oneSubInvGammaAdj n R (diagProj n R A) := by
  rw [oneSubInvGammaAdj_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    iterate_proj_id (cgGammaAdj n R) (diagProj n R) diagProj_idem cgGammaAdj_diagProj A k

end TriangularAndResolvents

/-! ### 3. Cremmer–Gervais Classical $R$-Matrices, Trace Identities, and MYBE -/

section ClassicalRMatrices

/-- The diagonal matrix `diag(n, n - 1, ..., 1)` in `Matrix (Fin n) (Fin n) R`. -/
def cgDiagMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ ((n : R) - (i.1 : R))

/-- Definitional expansion of `cgDiagMatrix`. -/
theorem cgDiagMatrix_def (n : ℕ) (R : Type*) [CommRing R] :
    cgDiagMatrix n R = Matrix.diagonal fun i : Fin n ↦ ((n : R) - (i.1 : R)) := by rfl

@[simp, grind =]
theorem cgDiagMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    cgDiagMatrix n R i j = if i = j then ((n : R) - (i.1 : R)) else 0 :=
  Matrix.diagonal_apply _ i j

/-- The conjugate diagonal matrix `diag(1, 2, ..., n)` in `Matrix (Fin n) (Fin n) R`. -/
def cgDiagBarMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ ((i.1 : R) + 1)

/-- Definitional expansion of `cgDiagBarMatrix`. -/
theorem cgDiagBarMatrix_def (n : ℕ) (R : Type*) [CommRing R] :
    cgDiagBarMatrix n R = Matrix.diagonal fun i : Fin n ↦ ((i.1 : R) + 1) := by rfl

@[simp, grind =]
theorem cgDiagBarMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    cgDiagBarMatrix n R i j = if i = j then ((i.1 : R) + 1) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Sum identity `cgDiagMatrix n R + cgDiagBarMatrix n R = (n + 1) • 1`. -/
theorem cgDiagMatrix_add_cgDiagBarMatrix (n : ℕ) (R : Type*) [CommRing R] :
    cgDiagMatrix n R + cgDiagBarMatrix n R = ((n : R) + 1) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

@[simp] theorem cgRevTranspose_cgDiagMatrix {n : ℕ} {R : Type*} [CommRing R] :
    cgRevTranspose n R (cgDiagMatrix n R) = cgDiagBarMatrix n R := by
  ext i j; have hi := i.2
  simp only [cgRevTranspose_apply, cgDiagMatrix_apply, cgDiagBarMatrix_apply, Fin.rev_inj, eq_comm]
  split_ifs with hij
  · subst hij; rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  · rfl

/-- The diagonal Cartan operator `cgR0 n K` on `Matrix (Fin n) (Fin n) K`. -/
def cgR0 (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun η :=
    (((n : K) - 1) / (2 * (n : K))) • η.trace • (1 : Matrix (Fin n) (Fin n) K) +
      (n : K)⁻¹ • (η.trace • cgDiagMatrix n K - (cgDiagMatrix n K * η).trace • 1) -
      cgGammaAdj n K (oneSubInvGammaAdj n K η)
  map_add' η₁ η₂ := by
    ext i j; simp only [Matrix.add_apply, Matrix.trace_add, Matrix.mul_add, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, map_add]; ring
  map_smul' c η := by
    ext i j; simp only [Matrix.smul_apply, Matrix.trace_smul, Matrix.mul_smul, smul_eq_mul,
      RingHom.id_apply, Matrix.sub_apply, Matrix.add_apply, map_smul]; ring

/-- Definitional expansion of `cgR0`. -/
theorem cgR0_def (n : ℕ) (K : Type*) [Field K] [CharZero K] (η : Matrix (Fin n) (Fin n) K) :
    cgR0 n K η =
      (((n : K) - 1) / (2 * (n : K))) • η.trace • (1 : Matrix (Fin n) (Fin n) K) +
        (n : K)⁻¹ • (η.trace • cgDiagMatrix n K - (cgDiagMatrix n K * η).trace • 1) -
        cgGammaAdj n K (oneSubInvGammaAdj n K η) := by rfl

@[simp, grind =]
theorem cgR0_apply (n : ℕ) (K : Type*) [Field K] [CharZero K] (η : Matrix (Fin n) (Fin n) K) :
    cgR0 n K η =
      (((n : K) - 1) / (2 * (n : K))) • η.trace • (1 : Matrix (Fin n) (Fin n) K) +
        (n : K)⁻¹ • (η.trace • cgDiagMatrix n K - (cgDiagMatrix n K * η).trace • 1) -
        cgGammaAdj n K (oneSubInvGammaAdj n K η) := by rfl

/-- The conjugate diagonal Cartan operator `cgR0Bar n K` on `Matrix (Fin n) (Fin n) K`. -/
def cgR0Bar (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun η :=
    (((n : K) - 1) / (2 * (n : K))) • η.trace • (1 : Matrix (Fin n) (Fin n) K) +
      (n : K)⁻¹ • (η.trace • cgDiagBarMatrix n K - (cgDiagBarMatrix n K * η).trace • 1) -
      cgGamma n K (oneSubInvGamma n K η)
  map_add' η₁ η₂ := by
    ext i j; simp only [Matrix.add_apply, Matrix.trace_add, Matrix.mul_add, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, map_add]; ring
  map_smul' c η := by
    ext i j; simp only [Matrix.smul_apply, Matrix.trace_smul, Matrix.mul_smul, smul_eq_mul,
      RingHom.id_apply, Matrix.sub_apply, Matrix.add_apply, map_smul]; ring

/-- Definitional expansion of `cgR0Bar`. -/
theorem cgR0Bar_def (n : ℕ) (K : Type*) [Field K] [CharZero K] (η : Matrix (Fin n) (Fin n) K) :
    cgR0Bar n K η =
      (((n : K) - 1) / (2 * (n : K))) • η.trace • (1 : Matrix (Fin n) (Fin n) K) +
        (n : K)⁻¹ • (η.trace • cgDiagBarMatrix n K - (cgDiagBarMatrix n K * η).trace • 1) -
        cgGamma n K (oneSubInvGamma n K η) := by rfl

@[simp, grind =]
theorem cgR0Bar_apply (n : ℕ) (K : Type*) [Field K] [CharZero K] (η : Matrix (Fin n) (Fin n) K) :
    cgR0Bar n K η =
      (((n : K) - 1) / (2 * (n : K))) • η.trace • (1 : Matrix (Fin n) (Fin n) K) +
        (n : K)⁻¹ • (η.trace • cgDiagBarMatrix n K - (cgDiagBarMatrix n K * η).trace • 1) -
        cgGamma n K (oneSubInvGamma n K η) := by rfl

theorem cgRevTranspose_cgR0 {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (η : Matrix (Fin n) (Fin n) K) :
    cgRevTranspose n K (cgR0 n K η) = cgR0Bar n K (cgRevTranspose n K η) := by
  rw [cgR0_apply, cgR0Bar_apply]
  simp only [map_sub, map_add, map_smul, cgRevTranspose_one, cgRevTranspose_cgDiagMatrix,
    cgRevTranspose_cgGammaAdj, cgRevTranspose_oneSubInvGammaAdj, trace_cgRevTranspose]
  have htr : (cgDiagMatrix n K * η).trace = (cgDiagBarMatrix n K * cgRevTranspose n K η).trace := by
    rw [← trace_cgRevTranspose, cgRevTranspose_mul, cgRevTranspose_cgDiagMatrix,
      Matrix.trace_mul_comm]
  rw [htr]

/-- The Cremmer–Gervais classical $R$-matrix `cgRPlus n K` on `Matrix (Fin n) (Fin n) K`. -/
def cgRPlus (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Module.End K (Matrix (Fin n) (Fin n) K) :=
  (cgR0 n K).comp (diagProj n K) +
    (oneSubInvGamma n K).comp (strictUpperProj n K) -
    ((cgGammaAdj n K).comp (oneSubInvGammaAdj n K)).comp (strictLowerProj n K)

/-- Definitional expansion of `cgRPlus`. -/
theorem cgRPlus_def (n : ℕ) (K : Type*) [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) K) :
    cgRPlus n K A =
      cgR0 n K (diagProj n K A) +
        oneSubInvGamma n K (strictUpperProj n K A) -
        cgGammaAdj n K (oneSubInvGammaAdj n K (strictLowerProj n K A)) := by rfl

@[simp, grind =]
theorem cgRPlus_apply (n : ℕ) (K : Type*) [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) K) :
    cgRPlus n K A =
      cgR0 n K (diagProj n K A) +
        oneSubInvGamma n K (strictUpperProj n K A) -
        cgGammaAdj n K (oneSubInvGammaAdj n K (strictLowerProj n K A)) := by rfl

/-- The conjugate Cremmer–Gervais classical $R$-matrix `cgRPlusBar n K` on
`Matrix (Fin n) (Fin n) K`. -/
def cgRPlusBar (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Module.End K (Matrix (Fin n) (Fin n) K) :=
  (cgR0Bar n K).comp (diagProj n K) +
    (oneSubInvGammaAdj n K).comp (strictUpperProj n K) -
    ((cgGamma n K).comp (oneSubInvGamma n K)).comp (strictLowerProj n K)

/-- Definitional expansion of `cgRPlusBar`. -/
theorem cgRPlusBar_def (n : ℕ) (K : Type*) [Field K] [CharZero K] (A : Matrix (Fin n) (Fin n) K) :
    cgRPlusBar n K A =
      cgR0Bar n K (diagProj n K A) +
        oneSubInvGammaAdj n K (strictUpperProj n K A) -
        cgGamma n K (oneSubInvGamma n K (strictLowerProj n K A)) := by rfl

@[simp, grind =]
theorem cgRPlusBar_apply (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (A : Matrix (Fin n) (Fin n) K) :
    cgRPlusBar n K A =
      cgR0Bar n K (diagProj n K A) +
        oneSubInvGammaAdj n K (strictUpperProj n K A) -
        cgGamma n K (oneSubInvGamma n K (strictLowerProj n K A)) := by rfl

theorem cgRevTranspose_cgRPlus {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin n) (Fin n) K) :
    cgRevTranspose n K (cgRPlus n K A) = cgRPlusBar n K (cgRevTranspose n K A) := by
  rw [cgRPlus_apply, cgRPlusBar_apply]
  simp only [map_sub, map_add, cgRevTranspose_diagProj, cgRevTranspose_cgR0,
    cgRevTranspose_strictUpperProj, cgRevTranspose_oneSubInvGamma, cgRevTranspose_strictLowerProj,
    cgRevTranspose_cgGammaAdj, cgRevTranspose_oneSubInvGammaAdj]

theorem cgRevTranspose_cgRPlusBar {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin n) (Fin n) K) :
    cgRevTranspose n K (cgRPlusBar n K A) = cgRPlus n K (cgRevTranspose n K A) := by
  have h := congrArg (cgRevTranspose n K) (cgRevTranspose_cgRPlus (cgRevTranspose n K A))
  rw [cgRevTranspose_cgRevTranspose (cgRPlus n K (cgRevTranspose n K A)),
    cgRevTranspose_cgRevTranspose A] at h
  exact h.symm

/-- Evaluates `(1 - γ*)⁻¹ 1 = diag(n, n - 1, ..., 1)`. -/
theorem oneSubInvGammaAdj_one (n : ℕ) (R : Type*) [CommRing R] :
    oneSubInvGammaAdj n R 1 = cgDiagMatrix n R := by
  ext i j; rw [oneSubInvGammaAdj_apply, cgDiagMatrix_apply]
  simp only [Matrix.sum_apply, cgGammaAdj_iterate_entry, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hfilter : (∑ k ∈ Finset.range n, if i.1 + k < n then (1 : R) else 0) =
        ∑ k ∈ Finset.range (n - i.1), (1 : R) := by
      rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter,
        Finset.mem_range]; omega
    simp only [dite_eq_ite, and_self, ↓reduceIte, hfilter, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_sub (le_of_lt i.2)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1 h2
    · have := Fin.mk.inj h2; exact False.elim (hij (Fin.ext (by omega)))
    · rfl
    · rfl

/-- Shift identity `γ*(cgDiagMatrix) = cgDiagMatrix - 1`. -/
theorem cgGammaAdj_cgDiagMatrix (n : ℕ) (R : Type*) [CommRing R] :
    cgGammaAdj n R (cgDiagMatrix n R) = cgDiagMatrix n R - 1 := by
  rw [← oneSubInvGammaAdj_one, ← LinearMap.comp_apply, cgGammaAdj_comp_oneSubInvGammaAdj,
    LinearMap.sub_apply, LinearMap.id_apply]

/-- Trace of `cgDiagMatrix n K`: `(cgDiagMatrix n K).trace = n * (n + 1) / 2`. -/
theorem trace_cgDiagMatrix (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (cgDiagMatrix n K).trace = (n : K) * ((n : K) + 1) / 2 := by
  have hsum := congrArg Matrix.trace (cgDiagMatrix_add_cgDiagBarMatrix n K)
  simp only [Matrix.trace_add, ← trace_cgRevTranspose (cgDiagMatrix n K),
    cgRevTranspose_cgDiagMatrix,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at hsum
  rw [← two_mul] at hsum
  rw [eq_div_iff two_ne_zero]
  calc
    (cgDiagMatrix n K).trace * 2 = 2 * (cgDiagBarMatrix n K).trace := by
      rw [← trace_cgRevTranspose (cgDiagMatrix n K), cgRevTranspose_cgDiagMatrix, mul_comm]
    _ = ((n : K) + 1) * (n : K) := hsum
    _ = (n : K) * ((n : K) + 1) := mul_comm _ _

/-- Unital annihilation `cgRPlus n K 1 = 0` for `0 < n`. -/
theorem cgRPlus_one {n : ℕ} {K : Type*} [Field K] [CharZero K] (hn : 0 < n) :
    cgRPlus n K 1 = 0 := by
  simp only [cgRPlus_apply, diagProj_one, strictUpperProj_one, strictLowerProj_one,
    map_zero, add_zero, sub_zero, cgR0_apply, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin,
    trace_cgDiagMatrix, oneSubInvGammaAdj_one, cgGammaAdj_cgDiagMatrix]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.zero_apply]
  split_ifs with hij
  · subst hij; simp only [cgDiagMatrix_apply, ↓reduceIte]; field_simp; ring
  · simp only [cgDiagMatrix_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]; ring

/-- Conjugate unital annihilation `cgRPlusBar n K 1 = 0` for `0 < n`. -/
theorem cgRPlusBar_one {n : ℕ} {K : Type*} [Field K] [CharZero K] (hn : 0 < n) :
    cgRPlusBar n K 1 = 0 := by
  have h := congrArg (cgRevTranspose n K) (cgRPlus_one (K := K) hn)
  rw [cgRevTranspose_cgRPlus, cgRevTranspose_one, map_zero] at h
  exact h

/-- Top-left `(n - 1) × (n - 1)` diagonal embedding into `Matrix (Fin n) (Fin n) R`, padding the
last diagonal entry with `0`. -/
def diagTop (n : ℕ) {R : Type*} [CommRing R] (D : Matrix (Fin (n - 1)) (Fin (n - 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ if h : i.1 < n - 1 then D ⟨i.1, h⟩ ⟨i.1, h⟩ else 0

/-- Definitional expansion of `diagTop`. -/
theorem diagTop_def (n : ℕ) {R : Type*} [CommRing R]
    (D : Matrix (Fin (n - 1)) (Fin (n - 1)) R) :
    diagTop n D =
      Matrix.diagonal fun i : Fin n ↦ if h : i.1 < n - 1 then D ⟨i.1, h⟩ ⟨i.1, h⟩ else 0 := by
  rfl

@[simp, grind =]
theorem diagTop_apply (n : ℕ) {R : Type*} [CommRing R]
    (D : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (i j : Fin n) :
    diagTop n D i j =
      if i = j then (if h : i.1 < n - 1 then D ⟨i.1, h⟩ ⟨i.1, h⟩ else 0) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Bottom-right `(n - 1) × (n - 1)` diagonal embedding into `Matrix (Fin n) (Fin n) R`, padding
the first diagonal entry with `0`. -/
def diagBot (n : ℕ) {R : Type*} [CommRing R] (D : Matrix (Fin (n - 1)) (Fin (n - 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦
    if h : 0 < i.1 then D ⟨i.1 - 1, by omega⟩ ⟨i.1 - 1, by omega⟩ else 0

/-- Definitional expansion of `diagBot`. -/
theorem diagBot_def (n : ℕ) {R : Type*} [CommRing R]
    (D : Matrix (Fin (n - 1)) (Fin (n - 1)) R) :
    diagBot n D =
      Matrix.diagonal fun i : Fin n ↦
        if h : 0 < i.1 then D ⟨i.1 - 1, by omega⟩ ⟨i.1 - 1, by omega⟩ else 0 := by
  rfl

@[simp, grind =]
theorem diagBot_apply (n : ℕ) {R : Type*} [CommRing R]
    (D : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (i j : Fin n) :
    diagBot n D i j =
      if i = j then
        (if h : 0 < i.1 then D ⟨i.1 - 1, by omega⟩ ⟨i.1 - 1, by omega⟩ else 0)
      else 0 :=
  Matrix.diagonal_apply _ i j

/-- Anti-diagonal transposition exchanges `diagTop` with `diagBot` of the anti-diagonal transpose.
-/
@[simp] theorem cgRevTranspose_diagTop {n : ℕ} {R : Type*} [CommRing R]
    (D : Matrix (Fin (n - 1)) (Fin (n - 1)) R) :
    cgRevTranspose n R (diagTop n D) = diagBot n (cgRevTranspose (n - 1) R D) := by
  ext i j
  have hi := i.2
  by_cases hij : i = j
  · subst hij
    simp only [cgRevTranspose_apply, diagTop_apply, diagBot_apply, ↓reduceIte]
    split_ifs with h1 h2 h3
    · congr 1 <;> (ext; simp only [Fin.val_rev]; omega)
    · exfalso; rw [Fin.val_rev] at h1; omega
    · exfalso; rw [Fin.val_rev] at h1; omega
    · rfl
  · simp [cgRevTranspose_apply, diagTop_apply, diagBot_apply, hij, Fin.rev_eq_iff, eq_comm]

/-- Concrete `n = 2` and `n = 3` rational witnesses for `cgRPlus`, `cgRPlusBar`, and
`cgRevTranspose`. -/
theorem cremmerGervaisRMatrix_witnesses :
    cgRPlus 2 ℚ 1 = 0 ∧
      cgRPlusBar 2 ℚ 1 = 0 ∧
      cgRPlus 3 ℚ 1 = 0 ∧
      cgRPlusBar 3 ℚ 1 = 0 ∧
      cgDiagMatrix 3 ℚ + cgDiagBarMatrix 3 ℚ = (4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  refine ⟨cgRPlus_one (by omega), cgRPlusBar_one (by omega), cgRPlus_one (by omega),
    cgRPlusBar_one (by omega), ?_⟩
  convert cgDiagMatrix_add_cgDiagBarMatrix 3 ℚ using 2
  norm_num

end ClassicalRMatrices

end LieAlgebra.BelavinDrinfeld
