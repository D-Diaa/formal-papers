/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicHodge.CanonicalForms
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-Two Monodromy Operators and Simultaneous $(\varphi, N)$ Normal Forms

Characteristic-free $2 \times 2$ nilpotency over fields and product rings $E^f$ (`Fin f → E`),
strictly triangular $2 \times 2$ constructors (`lowerLeftMat2`, `upperRightMat2`), linear basis
conjugation `linearConjUnit`, the $(\varphi, N)$ commutation relation `IsMonodromyRelation`
($N \varphi = q \varphi N$), the classification of monodromy operators on standard Frobenius
forms, and the simultaneous $(\varphi, N)$ normal form for rank-two modules with nontrivial
monodromy.

## Main declarations

* $2 \times 2$ nilpotency: `mul_self_eq_trace_smul_sub_det`, `det_eq_zero_of_isNilpotent_fin_two`,
  `trace_eq_zero_of_isNilpotent_fin_two`, `isNilpotent_iff_mul_self_eq_zero_fin_two_field`,
  `mul_self_eq_zero_of_isNilpotent_fin_two`, `isNilpotent_iff_mul_self_eq_zero_fin_two`.
* Constructors, linear conjugation & monodromy relation: `lowerLeftMat2`, `upperRightMat2`,
  `linearConjUnit`, `isNilpotent_linearConjUnit_iff`, `IsMonodromyRelation`,
  `isMonodromyRelation_iff_entries`, `isMonodromyRelation_semilinearConj_iff`,
  `isMonodromyRelation_semilinearConjUnit_iff`.
* Classification in standard form: `diag_eq_zero_of_isMonodromyRelation_diagMat2`,
  `existsUnique_apply_10_of_isMonodromyRelation_diagMat2`,
  `existsUnique_apply_01_of_isMonodromyRelation_diagMat2`,
  `isMonodromyRelation_diagMat2_iff_eq_zero`,
  `isMonodromyRelation_diagMat2_iff_exists_lowerLeftMat2`,
  `isMonodromyRelation_diagMat2_iff_exists_upperRightMat2`,
  `isMonodromyRelation_diagMat2_and_isNilpotent_iff`,
  `eq_zero_of_isMonodromyRelation_lowerTriMat2_const`,
  `eq_zero_of_isMonodromyRelation_isNonFSemisimple_isAlgClosed`.
* Simultaneous normal form & witnesses: `exists_monodromy_normal_form_diagMat2`,
  `exists_monodromy_normal_form_of_isStandardFrobMatrix`, `exists_monodromy_normal_form`,
  `exists_monodromy_normal_form_isAlgClosed`, `witness_monodromy_nonconst_geomVec_rat`,
  `witness_isNilpotent_char_two_zmod2`, `witness_sharpness_isNilpotent_pow_eq_neg_one_rat`,
  `witness_sharpness_part1b_pow_eq_neg_one_rat`, `witness_sharpness_pow_ne_one_rat`.
-/

@[expose] public section

namespace PadicHodge

local macro "MatN" : term => `(Matrix (Fin $(Lean.mkIdent `n)) (Fin $(Lean.mkIdent `n))
  (Fin $(Lean.mkIdent `f) → $(Lean.mkIdent `E)))
local macro "Mat2" : term => `(Matrix (Fin 2) (Fin 2)
  (Fin $(Lean.mkIdent `f) → $(Lean.mkIdent `E)))
local macro "Mat2E" : term => `(Matrix (Fin 2) (Fin 2) $(Lean.mkIdent `E))
local macro "Mat2R" : term => `(Matrix (Fin 2) (Fin 2) $(Lean.mkIdent `R))
local macro "m2ext" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp))
local macro "m2mul" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]))

/-! ### 1. Characteristic-free $2 \times 2$ nilpotency -/

section NilpotentFinTwo

/-- Cayley-Hamilton identity `A * A = A.trace • A - A.det • 1` for $2 \times 2$ matrices over any
commutative ring. -/
theorem mul_self_eq_trace_smul_sub_det {R : Type*} [CommRing R] (A : Mat2R) :
    A * A = A.trace • A - A.det • (1 : Mat2R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- Over an integral domain (in particular any field, regardless of characteristic), every
nilpotent $2 \times 2$ matrix has determinant zero. -/
theorem det_eq_zero_of_isNilpotent_fin_two {E : Type*} [CommRing E] [NoZeroDivisors E]
    {A : Mat2E} (hA : IsNilpotent A) : A.det = 0 := by
  obtain ⟨k, hk⟩ := hA
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero] at hk
    have h10 : (1 : E) = 0 := by simpa using congr_fun (congr_fun hk 0) 0
    rw [← mul_one A.det, h10, mul_zero]
  · have hpow : A.det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_fin_two]; simp
    exact by_contra fun hd ↦ pow_ne_zero k hd hpow

/-- Characteristic-free trace vanishing: over an integral domain (including fields of
characteristic $2$), every nilpotent $2 \times 2$ matrix has trace zero. -/
theorem trace_eq_zero_of_isNilpotent_fin_two {E : Type*} [CommRing E] [NoZeroDivisors E]
    {A : Mat2E} (hA : IsNilpotent A) : A.trace = 0 := by
  have hsq : A * A = A.trace • A := by
    rw [mul_self_eq_trace_smul_sub_det, det_eq_zero_of_isNilpotent_fin_two hA, zero_smul, sub_zero]
  have hpow : ∀ m : ℕ, A ^ (m + 1) = (A.trace ^ m) • A := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Matrix.smul_mul, hsq, smul_smul, pow_succ]
  obtain ⟨k, hk⟩ := hA
  have hzero : (A.trace ^ k) • A = 0 := by rw [← hpow k, pow_succ, hk, zero_mul]
  by_contra htr
  have htk : A.trace ^ k ≠ 0 := pow_ne_zero k htr
  have hA0 : A = 0 := Matrix.ext fun i j ↦ (mul_eq_zero.mp
    (by simpa using congr_fun (congr_fun hzero i) j : A.trace ^ k * A i j = 0)).resolve_left htk
  exact htr (by simp [hA0])

/-- Over any field `E` (including characteristic $2$), a $2 \times 2$ matrix `A` is nilpotent if
and only if `A * A = 0`. -/
theorem isNilpotent_iff_mul_self_eq_zero_fin_two_field {E : Type*} [Field E] (A : Mat2E) :
    IsNilpotent A ↔ A * A = 0 := by
  refine ⟨fun hA ↦ ?_, fun h ↦ ⟨2, by rw [sq, h]⟩⟩
  rw [mul_self_eq_trace_smul_sub_det, trace_eq_zero_of_isNilpotent_fin_two hA,
    det_eq_zero_of_isNilpotent_fin_two hA, zero_smul, zero_smul, sub_self]

/-- Every nilpotent $2 \times 2$ matrix over the product ring `Fin f → E` (`E` any field) satisfies
`N * N = 0`. -/
theorem mul_self_eq_zero_of_isNilpotent_fin_two {f : ℕ} {E : Type*} [Field E]
    {N : Mat2} (hN : IsNilpotent N) : N * N = 0 := by
  obtain ⟨k, hk⟩ := hN
  refine matrix_ext_evalCoordMatrix fun i ↦ ?_
  have hni : IsNilpotent (evalCoordMatrix N i) :=
    ⟨k, by rw [← evalCoordMatrixRingHom_apply, ← map_pow, hk, map_zero]⟩
  rw [evalCoordMatrix_mul, evalCoordMatrix_zero,
    (isNilpotent_iff_mul_self_eq_zero_fin_two_field (evalCoordMatrix N i)).mp hni]

/-- Over `Fin f → E` (`E` any field), a $2 \times 2$ matrix `N` is nilpotent iff `N * N = 0`. -/
theorem isNilpotent_iff_mul_self_eq_zero_fin_two {f : ℕ} {E : Type*} [Field E] (N : Mat2) :
    IsNilpotent N ↔ N * N = 0 :=
  ⟨mul_self_eq_zero_of_isNilpotent_fin_two, fun h ↦ ⟨2, by rw [sq, h]⟩⟩

end NilpotentFinTwo

/-! ### 2. Strictly triangular constructors, `linearConjUnit`, and `IsMonodromyRelation` -/

section ConstructorsAndConjugation

section StrictlyTriangular
variable {R : Type*}

/-- Strictly lower-triangular $2 \times 2$ matrix with `(1, 0)` entry `v` and `0` elsewhere. -/
def lowerLeftMat2 [Zero R] (v : R) : Mat2R :=
  Matrix.of fun i j ↦ match i, j with | 1, 0 => v | _, _ => 0

/-- Strictly upper-triangular $2 \times 2$ matrix with `(0, 1)` entry `v` and `0` elsewhere. -/
def upperRightMat2 [Zero R] (v : R) : Mat2R :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => v | _, _ => 0

section ZeroAPI
variable [Zero R]
theorem lowerLeftMat2_def (v : R) :
    lowerLeftMat2 v = Matrix.of fun i j ↦ match i, j with | 1, 0 => v | _, _ => 0 := rfl

theorem upperRightMat2_def (v : R) :
    upperRightMat2 v = Matrix.of fun i j ↦ match i, j with | 0, 1 => v | _, _ => 0 := rfl

@[simp, grind =] theorem lowerLeftMat2_apply_00 (v : R) : lowerLeftMat2 v 0 0 = 0 := rfl

@[simp, grind =] theorem lowerLeftMat2_apply_01 (v : R) : lowerLeftMat2 v 0 1 = 0 := rfl

@[simp, grind =] theorem lowerLeftMat2_apply_10 (v : R) : lowerLeftMat2 v 1 0 = v := rfl

@[simp, grind =] theorem lowerLeftMat2_apply_11 (v : R) : lowerLeftMat2 v 1 1 = 0 := rfl

@[simp, grind =] theorem upperRightMat2_apply_00 (v : R) : upperRightMat2 v 0 0 = 0 := rfl

@[simp, grind =] theorem upperRightMat2_apply_01 (v : R) : upperRightMat2 v 0 1 = v := rfl

@[simp, grind =] theorem upperRightMat2_apply_10 (v : R) : upperRightMat2 v 1 0 = 0 := rfl

@[simp, grind =] theorem upperRightMat2_apply_11 (v : R) : upperRightMat2 v 1 1 = 0 := rfl

theorem lowerLeftMat2_eq_lowerTriMat2 (v : R) : lowerLeftMat2 v = lowerTriMat2 0 v 0 := by m2ext

theorem upperRightMat2_eq_upperTriMat2 (v : R) : upperRightMat2 v = upperTriMat2 0 v 0 := by m2ext

theorem lowerLeftMat2_eq_antiDiagMat2 (v : R) : lowerLeftMat2 v = antiDiagMat2 0 v := by m2ext

theorem upperRightMat2_eq_antiDiagMat2 (v : R) : upperRightMat2 v = antiDiagMat2 v 0 := by m2ext

@[simp, grind =] theorem lowerLeftMat2_zero : lowerLeftMat2 (0 : R) = 0 := by m2ext

@[simp, grind =] theorem upperRightMat2_zero : upperRightMat2 (0 : R) = 0 := by m2ext

theorem lowerLeftMat2_injective : Function.Injective (lowerLeftMat2 (R := R)) :=
  fun _ _ h ↦ congr_fun (congr_fun h 1) 0

theorem upperRightMat2_injective : Function.Injective (upperRightMat2 (R := R)) :=
  fun _ _ h ↦ congr_fun (congr_fun h 0) 1

@[simp, grind =] theorem lowerLeftMat2_eq_zero_iff {v : R} : lowerLeftMat2 v = 0 ↔ v = 0 :=
  ⟨fun h ↦ lowerLeftMat2_injective (by simpa using h), fun h ↦ by simp [h]⟩

@[simp, grind =] theorem upperRightMat2_eq_zero_iff {v : R} : upperRightMat2 v = 0 ↔ v = 0 :=
  ⟨fun h ↦ upperRightMat2_injective (by simpa using h), fun h ↦ by simp [h]⟩
end ZeroAPI

section SemiringAPI
variable [Semiring R]
@[simp, grind =] theorem lowerLeftMat2_mul (u v : R) : lowerLeftMat2 u * lowerLeftMat2 v = 0 := by
  m2mul

@[simp, grind =] theorem upperRightMat2_mul (u v : R) :
    upperRightMat2 u * upperRightMat2 v = 0 := by m2mul

@[simp, grind =] theorem lowerLeftMat2_sq (v : R) : lowerLeftMat2 v ^ 2 = 0 := by
  rw [sq, lowerLeftMat2_mul]

@[simp, grind =] theorem upperRightMat2_sq (v : R) : upperRightMat2 v ^ 2 = 0 := by
  rw [sq, upperRightMat2_mul]

theorem isNilpotent_lowerLeftMat2 (v : R) : IsNilpotent (lowerLeftMat2 v) :=
  ⟨2, lowerLeftMat2_sq v⟩

theorem isNilpotent_upperRightMat2 (v : R) : IsNilpotent (upperRightMat2 v) :=
  ⟨2, upperRightMat2_sq v⟩
end SemiringAPI

end StrictlyTriangular

section ShiftConstructors
variable {f : ℕ} {E : Type*} [Zero E]
@[simp, grind =] theorem mapMatrixFrobShift_lowerLeftMat2 (v : Fin f → E) :
    mapMatrixFrobShift (lowerLeftMat2 v) = lowerLeftMat2 (frobShift v) := by m2ext

@[simp, grind =] theorem mapMatrixFrobShift_upperRightMat2 (v : Fin f → E) :
    mapMatrixFrobShift (upperRightMat2 v) = upperRightMat2 (frobShift v) := by m2ext

@[simp, grind =] theorem evalCoordMatrix_lowerLeftMat2 (v : Fin f → E) (i : Fin f) :
    evalCoordMatrix (lowerLeftMat2 v) i = lowerLeftMat2 (v i) := by m2ext

@[simp, grind =] theorem evalCoordMatrix_upperRightMat2 (v : Fin f → E) (i : Fin f) :
    evalCoordMatrix (upperRightMat2 v) i = upperRightMat2 (v i) := by m2ext
end ShiftConstructors

section LinearConj
variable {n : ℕ} {R : Type*} [Semiring R]

/-- Linear change-of-basis conjugation `(P⁻¹ : Matrix _ _ _) * N * (P : Matrix _ _ _)`.
In `MatrixFrobNorm`, `semilinearConj Q M = Q.1 * M * φ(Q⁻¹.1)` multiplies by `Q` on the left, so
a column change-of-basis matrix `P` transforms Frobenius by `semilinearConj P⁻¹ M` and monodromy
by `linearConjUnit P N`. -/
def linearConjUnit (P : (Matrix (Fin n) (Fin n) R)ˣ) (N : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  P⁻¹.1 * N * P.1

theorem linearConjUnit_def (P : (Matrix (Fin n) (Fin n) R)ˣ) (N : Matrix (Fin n) (Fin n) R) :
    linearConjUnit P N = P⁻¹.1 * N * P.1 := rfl

@[simp, grind =] theorem linearConjUnit_one (N : Matrix (Fin n) (Fin n) R) :
    linearConjUnit 1 N = N := by simp [linearConjUnit_def]

theorem linearConjUnit_mul (P₁ P₂ : (Matrix (Fin n) (Fin n) R)ˣ) (N : Matrix (Fin n) (Fin n) R) :
    linearConjUnit (P₁ * P₂) N = linearConjUnit P₂ (linearConjUnit P₁ N) := by
  simp only [linearConjUnit_def, Units.val_mul, mul_inv_rev, Matrix.mul_assoc]

@[simp, grind =] theorem linearConjUnit_inv_linearConjUnit (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (N : Matrix (Fin n) (Fin n) R) : linearConjUnit P⁻¹ (linearConjUnit P N) = N := by
  rw [← linearConjUnit_mul, mul_inv_cancel, linearConjUnit_one]

@[simp, grind =] theorem linearConjUnit_linearConjUnit_inv (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (N : Matrix (Fin n) (Fin n) R) : linearConjUnit P (linearConjUnit P⁻¹ N) = N := by
  rw [← linearConjUnit_mul, inv_mul_cancel, linearConjUnit_one]

@[simp, grind =] theorem linearConjUnit_zero (P : (Matrix (Fin n) (Fin n) R)ˣ) :
    linearConjUnit P 0 = 0 := by simp [linearConjUnit_def]

@[simp, grind =] theorem linearConjUnit_eq_zero_iff (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (N : Matrix (Fin n) (Fin n) R) : linearConjUnit P N = 0 ↔ N = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, linearConjUnit_zero]⟩
  have h' := congrArg (linearConjUnit P⁻¹) h
  rwa [linearConjUnit_inv_linearConjUnit, linearConjUnit_zero] at h'

theorem linearConjUnit_mul_matrix (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (A B : Matrix (Fin n) (Fin n) R) :
    linearConjUnit P (A * B) = linearConjUnit P A * linearConjUnit P B := by
  rw [linearConjUnit_def, linearConjUnit_def, linearConjUnit_def]
  calc P⁻¹.1 * (A * B) * P.1
      = P⁻¹.1 * A * (P.1 * P⁻¹.1) * B * P.1 := by
          rw [Units.mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (P⁻¹.1 * A * P.1) * (P⁻¹.1 * B * P.1) := by simp only [Matrix.mul_assoc]

theorem linearConjUnit_pow (P : (Matrix (Fin n) (Fin n) R)ˣ) (N : Matrix (Fin n) (Fin n) R)
    (k : ℕ) : linearConjUnit P (N ^ k) = linearConjUnit P N ^ k := by
  induction k with
  | zero => simp [linearConjUnit_def]
  | succ k ih => rw [pow_succ, linearConjUnit_mul_matrix, ih, pow_succ]

@[simp, grind =] theorem isNilpotent_linearConjUnit_iff (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (N : Matrix (Fin n) (Fin n) R) : IsNilpotent (linearConjUnit P N) ↔ IsNilpotent N :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, (linearConjUnit_eq_zero_iff P (N ^ k)).mp (by rw [linearConjUnit_pow, hk])⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, by rw [← linearConjUnit_pow, hk, linearConjUnit_zero]⟩⟩

end LinearConj

section MonodromyRelation
variable {n f : ℕ} {E : Type*}

/-- The $(\varphi, N)$ commutation relation `N * M = constMat f (q • 1) * (M * φ(N))` over
`Fin f → E`. -/
def IsMonodromyRelation [Semiring E] (q : E) (M N : MatN) : Prop :=
  N * M = constMat f (q • (1 : Matrix (Fin n) (Fin n) E)) * (M * mapMatrixFrobShift N)

theorem isMonodromyRelation_def [Semiring E] (q : E) (M N : MatN) :
    IsMonodromyRelation q M N =
      (N * M = constMat f (q • (1 : Matrix (Fin n) (Fin n) E)) * (M * mapMatrixFrobShift N)) := rfl

private lemma constMat_smul_one_mul [Semiring E] (q : E) (A : MatN) :
    constMat f (q • (1 : Matrix (Fin n) (Fin n) E)) * A = q • A := by
  ext r c i
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Equivalence of `IsMonodromyRelation` with scalar multiplication `N * M = q • (M * φ(N))`. -/
theorem isMonodromyRelation_iff [Semiring E] (q : E) (M N : MatN) :
    IsMonodromyRelation q M N ↔ N * M = q • (M * mapMatrixFrobShift N) := by
  rw [isMonodromyRelation_def, constMat_smul_one_mul]

@[simp] theorem isMonodromyRelation_zero [Semiring E] (q : E) (M : MatN) :
    IsMonodromyRelation q M 0 := by
  rw [isMonodromyRelation_iff]; simp

/-- Entrywise characterization of `IsMonodromyRelation` on $2 \times 2$ matrices. -/
theorem isMonodromyRelation_iff_entries [Semiring E] (q : E) (M N : Mat2) :
    IsMonodromyRelation q M N ↔
      N 0 0 * M 0 0 + N 0 1 * M 1 0 =
        constVec f q * (M 0 0 * frobShift (N 0 0) + M 0 1 * frobShift (N 1 0)) ∧
      N 0 0 * M 0 1 + N 0 1 * M 1 1 =
        constVec f q * (M 0 0 * frobShift (N 0 1) + M 0 1 * frobShift (N 1 1)) ∧
      N 1 0 * M 0 0 + N 1 1 * M 1 0 =
        constVec f q * (M 1 0 * frobShift (N 0 0) + M 1 1 * frobShift (N 1 0)) ∧
      N 1 0 * M 0 1 + N 1 1 * M 1 1 =
        constVec f q * (M 1 0 * frobShift (N 0 1) + M 1 1 * frobShift (N 1 1)) := by
  rw [isMonodromyRelation_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h00, h01, h10, h11⟩ ↦ Matrix.ext fun r c ↦ ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, constVec_mul_eq_smul] using
      congr_fun (congr_fun h 0) 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, constVec_mul_eq_smul] using
      congr_fun (congr_fun h 0) 1
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, constVec_mul_eq_smul] using
      congr_fun (congr_fun h 1) 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, constVec_mul_eq_smul] using
      congr_fun (congr_fun h 1) 1
  · fin_cases r <;> fin_cases c
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, constVec_mul_eq_smul] using h00
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, constVec_mul_eq_smul] using h01
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, constVec_mul_eq_smul] using h10
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, constVec_mul_eq_smul] using h11

private lemma smul_triple_mul [CommSemiring E] (q : E) (A B C : MatN) :
    q • (A * B * C) = A * (q • B) * C := by
  refine matrix_ext_evalCoordMatrix fun i ↦ Matrix.ext fun r c ↦ ?_
  simp only [evalCoordMatrix_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← mul_assoc, Finset.mul_sum]
    exact congrArg (· * C k c i) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma isMonodromyRelation_conj [CommSemiring E] {q : E} (P : MatNˣ) {M N : MatN}
    (h : IsMonodromyRelation q M N) :
    IsMonodromyRelation q (semilinearConj P M) (linearConjUnit P⁻¹ N) := by
  rw [isMonodromyRelation_iff] at h ⊢
  have hinv : mapMatrixFrobShift P⁻¹.1 * mapMatrixFrobShift P.1 = 1 := by
    rw [← mapMatrixFrobShift_mul, Units.inv_mul, mapMatrixFrobShift_one]
  have hlhs : linearConjUnit P⁻¹ N * semilinearConj P M =
      P.1 * (N * M) * mapMatrixFrobShift P⁻¹.1 := by
    rw [linearConjUnit_def, inv_inv, semilinearConj_def]
    calc (P.1 * N * P⁻¹.1) * (P.1 * M * mapMatrixFrobShift P⁻¹.1)
        = P.1 * N * (P⁻¹.1 * P.1) * M * mapMatrixFrobShift P⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = P.1 * (N * M) * mapMatrixFrobShift P⁻¹.1 := by
          rw [Units.inv_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have hrhs : semilinearConj P M * mapMatrixFrobShift (linearConjUnit P⁻¹ N) =
      P.1 * (M * mapMatrixFrobShift N) * mapMatrixFrobShift P⁻¹.1 := by
    rw [semilinearConj_def, linearConjUnit_def, inv_inv, mapMatrixFrobShift_mul,
      mapMatrixFrobShift_mul]
    calc (P.1 * M * mapMatrixFrobShift P⁻¹.1) *
          (mapMatrixFrobShift P.1 * mapMatrixFrobShift N * mapMatrixFrobShift P⁻¹.1)
        = P.1 * M * (mapMatrixFrobShift P⁻¹.1 * mapMatrixFrobShift P.1) *
            mapMatrixFrobShift N * mapMatrixFrobShift P⁻¹.1 := by simp [Matrix.mul_assoc]
      _ = P.1 * (M * mapMatrixFrobShift N) * mapMatrixFrobShift P⁻¹.1 := by
          rw [hinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [hlhs, hrhs, smul_triple_mul, h]

/-- Simultaneous semilinear/linear basis-change invariance under `(semilinearConj P,
linearConjUnit P⁻¹)`. -/
@[simp, grind =] theorem isMonodromyRelation_semilinearConj_iff [CommSemiring E]
    (q : E) (P : MatNˣ) (M N : MatN) :
    IsMonodromyRelation q (semilinearConj P M) (linearConjUnit P⁻¹ N) ↔ IsMonodromyRelation q M N :=
  ⟨fun h ↦ by
    simpa [semilinearConj_inv_semilinearConj, linearConjUnit_linearConjUnit_inv] using
      isMonodromyRelation_conj P⁻¹ h,
   isMonodromyRelation_conj P⟩

/-- Contravariant basis-change invariance: under column basis matrix `P`, Frobenius transforms by
`semilinearConj P⁻¹` and monodromy transforms by `linearConjUnit P = P⁻¹ * N * P`. -/
@[simp, grind =] theorem isMonodromyRelation_semilinearConj_inv_iff [CommSemiring E] (q : E)
    (P : MatNˣ) (M N : MatN) :
    IsMonodromyRelation q (semilinearConj P⁻¹ M) (linearConjUnit P N) ↔ IsMonodromyRelation q M N :=
  by simpa using isMonodromyRelation_semilinearConj_iff q P⁻¹ M N

/-- Unit-bundled contravariant basis-change invariance of `IsMonodromyRelation`. -/
theorem isMonodromyRelation_semilinearConjUnit_iff [CommSemiring E] (q : E)
    (P M : MatNˣ) (N : MatN) :
    IsMonodromyRelation q (semilinearConjUnit P⁻¹ M).1 (linearConjUnit P N) ↔
      IsMonodromyRelation q M.1 N :=
  isMonodromyRelation_semilinearConj_inv_iff q P M.1 N

end MonodromyRelation

end ConstructorsAndConjugation

/-! ### 3. Classification of monodromy in standard Frobenius form -/

section StandardFormMonodromy
variable {f : ℕ} {E : Type*} [Field E]

private lemma pow_ne_mul_pow {q a : E} (hqf : q ^ f ≠ 1) (ha : a ≠ 0) : a ^ f ≠ (q * a) ^ f :=
  fun heq ↦ hqf <| mul_right_cancel₀ (pow_ne_zero f ha)
    (by rw [mul_pow] at heq; linear_combination -heq)

private lemma smul_geomVec_injective (hf : 0 < f) (μ : E) :
    Function.Injective fun n : E ↦ n • geomVec f μ :=
  fun _ _ h ↦ by simpa [geomVec_apply] using congr_fun h ⟨0, hf⟩

/-- Entrywise characterization of `IsMonodromyRelation` when `M = diagMat2 (constVec f α)
(constVec f δ)`. -/
theorem isMonodromyRelation_diagMat2_iff (q α δ : E) (N : Mat2) :
    IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N ↔
      constVec f α * N 0 0 = constVec f (q * α) * frobShift (N 0 0) ∧
      constVec f δ * N 0 1 = constVec f (q * α) * frobShift (N 0 1) ∧
      constVec f α * N 1 0 = constVec f (q * δ) * frobShift (N 1 0) ∧
      constVec f δ * N 1 1 = constVec f (q * δ) * frobShift (N 1 1) := by
  rw [isMonodromyRelation_iff_entries]
  simp only [diagMat2_apply_00, diagMat2_apply_01, diagMat2_apply_10, diagMat2_apply_11,
    mul_zero, zero_mul, add_zero, zero_add, ← mul_assoc, ← constVec_mul]
  simp only [mul_comm (N _ _) (constVec f _)]

/-- Vanishing of the `(0, 0)` entry of any monodromy matrix for `diagMat2 (constVec f α) _`. -/
theorem apply_00_eq_zero_of_isMonodromyRelation_diagMat2 (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) {N : Mat2}
    (hrel : IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N) : N 0 0 = 0 :=
  eq_zero_of_constVec_mul_eq_constVec_mul_frobShift hf (mul_ne_zero hq hα)
    (pow_ne_mul_pow hqf hα) ((isMonodromyRelation_diagMat2_iff q α δ N).mp hrel).1

/-- Vanishing of the `(1, 1)` entry of any monodromy matrix for `diagMat2 _ (constVec f δ)`. -/
theorem apply_11_eq_zero_of_isMonodromyRelation_diagMat2 (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hδ : δ ≠ 0) {N : Mat2}
    (hrel : IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N) : N 1 1 = 0 :=
  eq_zero_of_constVec_mul_eq_constVec_mul_frobShift hf (mul_ne_zero hq hδ)
    (pow_ne_mul_pow hqf hδ) ((isMonodromyRelation_diagMat2_iff q α δ N).mp hrel).2.2.2

/-- Diagonal entries of `N` vanish whenever `IsMonodromyRelation q (diagMat2 (constVec f α)
(constVec f δ)) N` holds with `0 < f`, `α ≠ 0`, `δ ≠ 0`, `q ≠ 0`, `q ^ f ≠ 1`. -/
theorem diag_eq_zero_of_isMonodromyRelation_diagMat2 (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) (hδ : δ ≠ 0) {N : Mat2}
    (hrel : IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N) :
    N 0 0 = 0 ∧ N 1 1 = 0 :=
  ⟨apply_00_eq_zero_of_isMonodromyRelation_diagMat2 hf hq hqf hα hrel,
   apply_11_eq_zero_of_isMonodromyRelation_diagMat2 hf hq hqf hδ hrel⟩

/-- Nonzero `(1, 0)` entry forces `α ^ f = q ^ f * δ ^ f` and unique geometric parameterization. -/
theorem existsUnique_apply_10_of_isMonodromyRelation_diagMat2 (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hδ : δ ≠ 0) {N : Mat2}
    (hrel : IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N)
    (h10_ne : N 1 0 ≠ 0) :
    α ^ f = q ^ f * δ ^ f ∧ ∃! n : E, N 1 0 = n • geomVec f (α / (q * δ)) := by
  have h10 := ((isMonodromyRelation_diagMat2_iff q α δ N).mp hrel).2.2.1
  have hqδ : q * δ ≠ 0 := mul_ne_zero hq hδ
  have hpow_raw : α ^ f = (q * δ) ^ f :=
    (exists_ne_zero_constVec_mul_eq_constVec_mul_frobShift_iff hf hqδ).mp ⟨N 1 0, h10_ne, h10⟩
  obtain ⟨n, hn⟩ := (constVec_mul_eq_constVec_mul_frobShift_iff hf hqδ hpow_raw (N 1 0)).mp h10
  exact ⟨by simpa [mul_pow] using hpow_raw, n, hn,
    fun m hm ↦ smul_geomVec_injective hf (α / (q * δ)) (hm.symm.trans hn)⟩

/-- Nonzero `(0, 1)` entry forces `δ ^ f = q ^ f * α ^ f` and unique geometric parameterization. -/
theorem existsUnique_apply_01_of_isMonodromyRelation_diagMat2 (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hα : α ≠ 0) {N : Mat2}
    (hrel : IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N)
    (h01_ne : N 0 1 ≠ 0) :
    δ ^ f = q ^ f * α ^ f ∧ ∃! n : E, N 0 1 = n • geomVec f (δ / (q * α)) := by
  have h01 := ((isMonodromyRelation_diagMat2_iff q α δ N).mp hrel).2.1
  have hqα : q * α ≠ 0 := mul_ne_zero hq hα
  have hpow_raw : δ ^ f = (q * α) ^ f :=
    (exists_ne_zero_constVec_mul_eq_constVec_mul_frobShift_iff hf hqα).mp ⟨N 0 1, h01_ne, h01⟩
  obtain ⟨n, hn⟩ := (constVec_mul_eq_constVec_mul_frobShift_iff hf hqα hpow_raw (N 0 1)).mp h01
  exact ⟨by simpa [mul_pow] using hpow_raw, n, hn,
    fun m hm ↦ smul_geomVec_injective hf (δ / (q * α)) (hm.symm.trans hn)⟩

/-- Converse for `lowerLeftMat2`: when `α ^ f = q ^ f * δ ^ f`, `lowerLeftMat2 (n • geomVec f
(α / (q * δ)))` satisfies `IsMonodromyRelation`. -/
theorem isMonodromyRelation_diagMat2_lowerLeftMat2_geomVec (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hδ : δ ≠ 0) (hpow : α ^ f = q ^ f * δ ^ f) (n : E) :
    IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ))
      (lowerLeftMat2 (n • geomVec f (α / (q * δ)))) := by
  rw [isMonodromyRelation_diagMat2_iff]; refine ⟨by simp, by simp, ?_, by simp⟩
  exact (constVec_mul_eq_constVec_mul_frobShift_iff hf (mul_ne_zero hq hδ)
    (by simpa [mul_pow] using hpow) _).mpr ⟨n, rfl⟩

/-- Converse for `upperRightMat2`: when `δ ^ f = q ^ f * α ^ f`, `upperRightMat2 (n • geomVec f
(δ / (q * α)))` satisfies `IsMonodromyRelation`. -/
theorem isMonodromyRelation_diagMat2_upperRightMat2_geomVec (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hα : α ≠ 0) (hpow : δ ^ f = q ^ f * α ^ f) (n : E) :
    IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ))
      (upperRightMat2 (n • geomVec f (δ / (q * α)))) := by
  rw [isMonodromyRelation_diagMat2_iff]; refine ⟨by simp, ?_, by simp, by simp⟩
  exact (constVec_mul_eq_constVec_mul_frobShift_iff hf (mul_ne_zero hq hα)
    (by simpa [mul_pow] using hpow) _).mpr ⟨n, rfl⟩

/-- When `α ^ f ≠ q ^ f * δ ^ f` and `δ ^ f ≠ q ^ f * α ^ f`, only `N = 0` satisfies
`IsMonodromyRelation` on `diagMat2 (constVec f α) (constVec f δ)`. -/
theorem isMonodromyRelation_diagMat2_iff_eq_zero (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) (hδ : δ ≠ 0)
    (h1 : α ^ f ≠ q ^ f * δ ^ f) (h2 : δ ^ f ≠ q ^ f * α ^ f) (N : Mat2) :
    IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N ↔ N = 0 := by
  refine ⟨fun hrel ↦ ?_, fun h0 ↦ by simp [h0]⟩
  obtain ⟨h00, h11⟩ := diag_eq_zero_of_isMonodromyRelation_diagMat2 hf hq hqf hα hδ hrel
  have h10 : N 1 0 = 0 := by_contra fun hne ↦
    h1 (existsUnique_apply_10_of_isMonodromyRelation_diagMat2 hf hq hδ hrel hne).1
  have h01 : N 0 1 = 0 := by_contra fun hne ↦
    h2 (existsUnique_apply_01_of_isMonodromyRelation_diagMat2 hf hq hα hrel hne).1
  ext r c; fin_cases r <;> fin_cases c <;> simp [h00, h01, h10, h11]

/-- When `α ^ f = q ^ f * δ ^ f` and `δ ^ f ≠ q ^ f * α ^ f`, monodromy matrices on
`diagMat2 (constVec f α) (constVec f δ)` are precisely `lowerLeftMat2 (n • geomVec f _)`. -/
theorem isMonodromyRelation_diagMat2_iff_exists_lowerLeftMat2 (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) (hδ : δ ≠ 0)
    (hpow : α ^ f = q ^ f * δ ^ f) (hne : δ ^ f ≠ q ^ f * α ^ f) (N : Mat2) :
    IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N ↔
      ∃ n : E, N = lowerLeftMat2 (n • geomVec f (α / (q * δ))) := by
  refine ⟨fun hrel ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸
    isMonodromyRelation_diagMat2_lowerLeftMat2_geomVec hf hq hδ hpow n⟩
  obtain ⟨h00, h11⟩ := diag_eq_zero_of_isMonodromyRelation_diagMat2 hf hq hqf hα hδ hrel
  have h01 : N 0 1 = 0 := by_contra fun h01_ne ↦
    hne (existsUnique_apply_01_of_isMonodromyRelation_diagMat2 hf hq hα hrel h01_ne).1
  obtain ⟨n, hn⟩ := (constVec_mul_eq_constVec_mul_frobShift_iff hf (mul_ne_zero hq hδ)
    (by simpa [mul_pow] using hpow) (N 1 0)).mp
    ((isMonodromyRelation_diagMat2_iff q α δ N).mp hrel).2.2.1
  exact ⟨n, by ext r c; fin_cases r <;> fin_cases c <;> simp [h00, h01, h11, hn]⟩

/-- When `δ ^ f = q ^ f * α ^ f` and `α ^ f ≠ q ^ f * δ ^ f`, monodromy matrices on
`diagMat2 (constVec f α) (constVec f δ)` are precisely `upperRightMat2 (n • geomVec f _)`. -/
theorem isMonodromyRelation_diagMat2_iff_exists_upperRightMat2 (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) (hδ : δ ≠ 0)
    (hpow : δ ^ f = q ^ f * α ^ f) (hne : α ^ f ≠ q ^ f * δ ^ f) (N : Mat2) :
    IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N ↔
      ∃ n : E, N = upperRightMat2 (n • geomVec f (δ / (q * α))) := by
  refine ⟨fun hrel ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸
    isMonodromyRelation_diagMat2_upperRightMat2_geomVec hf hq hα hpow n⟩
  obtain ⟨h00, h11⟩ := diag_eq_zero_of_isMonodromyRelation_diagMat2 hf hq hqf hα hδ hrel
  have h10 : N 1 0 = 0 := by_contra fun h10_ne ↦
    hne (existsUnique_apply_10_of_isMonodromyRelation_diagMat2 hf hq hδ hrel h10_ne).1
  obtain ⟨n, hn⟩ := (constVec_mul_eq_constVec_mul_frobShift_iff hf (mul_ne_zero hq hα)
    (by simpa [mul_pow] using hpow) (N 0 1)).mp
    ((isMonodromyRelation_diagMat2_iff q α δ N).mp hrel).2.1
  exact ⟨n, by ext r c; fin_cases r <;> fin_cases c <;> simp [h00, h10, h11, hn]⟩

/-- Complete nilpotent monodromy classification trichotomy on `diagMat2 (constVec f α)
(constVec f δ)` (valid for all `q ≠ 0` with `q ^ f ≠ 1`, including `q ^ f = -1` and
characteristic $2$). -/
theorem isMonodromyRelation_diagMat2_and_isNilpotent_iff (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) (hδ : δ ≠ 0) (N : Mat2) :
    (IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N ∧ IsNilpotent N) ↔
      N = 0 ∨
      (α ^ f = q ^ f * δ ^ f ∧
        ∃ n : E, n ≠ 0 ∧ N = lowerLeftMat2 (n • geomVec f (α / (q * δ)))) ∨
      (δ ^ f = q ^ f * α ^ f ∧
        ∃ n : E, n ≠ 0 ∧ N = upperRightMat2 (n • geomVec f (δ / (q * α)))) := by
  constructor
  · rintro ⟨hrel, hnil⟩
    obtain ⟨h00, h11⟩ := diag_eq_zero_of_isMonodromyRelation_diagMat2 hf hq hqf hα hδ hrel
    have hanti : N = antiDiagMat2 (N 0 1) (N 1 0) := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [h00, h11]
    have hsq : N * N = 0 := mul_self_eq_zero_of_isNilpotent_fin_two hnil
    rw [hanti, antiDiagMat2_mul] at hsq
    have hprod0 : N 0 1 ⟨0, hf⟩ * N 1 0 ⟨0, hf⟩ = 0 := by
      simpa using congr_fun (congr_fun (congr_fun hsq 0) 0) ⟨0, hf⟩
    by_cases h10_ne : N 1 0 = 0
    · by_cases h01_ne : N 0 1 = 0
      · exact Or.inl (by rw [hanti, h01_ne, h10_ne]; m2ext)
      · obtain ⟨hpow, n, hn, _⟩ :=
          existsUnique_apply_01_of_isMonodromyRelation_diagMat2 hf hq hα hrel h01_ne
        exact Or.inr (Or.inr ⟨hpow, n, fun h0 ↦ h01_ne (by simp [hn, h0]),
          by rw [hanti, h10_ne, hn, ← upperRightMat2_eq_antiDiagMat2]⟩)
    · obtain ⟨hpow, n, hn, _⟩ :=
        existsUnique_apply_10_of_isMonodromyRelation_diagMat2 hf hq hδ hrel h10_ne
      have hn_ne : n ≠ 0 := fun h0 ↦ h10_ne (by simp [hn, h0])
      have h01_0 : N 0 1 ⟨0, hf⟩ = 0 :=
        (mul_eq_zero.mp hprod0).resolve_right (by simpa [hn, geomVec_apply] using hn_ne)
      have h01_eq : N 0 1 = 0 := by_contra fun h01_ne ↦ by
        obtain ⟨_, m, hm, _⟩ :=
          existsUnique_apply_01_of_isMonodromyRelation_diagMat2 hf hq hα hrel h01_ne
        exact h01_ne (by simp [hm, show m = 0 by simpa [hm, geomVec_apply] using h01_0])
      exact Or.inr (Or.inl ⟨hpow, n, hn_ne,
        by rw [hanti, h01_eq, hn, ← lowerLeftMat2_eq_antiDiagMat2]⟩)
  · rintro (rfl | ⟨hpow, n, _, rfl⟩ | ⟨hpow, n, _, rfl⟩)
    · exact ⟨isMonodromyRelation_zero q _, IsNilpotent.zero⟩
    · exact ⟨isMonodromyRelation_diagMat2_lowerLeftMat2_geomVec hf hq hδ hpow n,
        isNilpotent_lowerLeftMat2 _⟩
    · exact ⟨isMonodromyRelation_diagMat2_upperRightMat2_geomVec hf hq hα hpow n,
        isNilpotent_upperRightMat2 _⟩

/-- For `M = lowerTriMat2 (constVec f α) γ (constVec f α)` with any lower-left vector
`γ` (`0 < f`, `α ≠ 0`, `q ≠ 0`, `q ^ f ≠ 1`), every monodromy matrix `N` vanishes (without even
requiring `IsNilpotent N`). -/
theorem eq_zero_of_isMonodromyRelation_lowerTriMat2_const (hf : 0 < f) {q α : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) (γ : Fin f → E) {N : Mat2}
    (hrel : IsMonodromyRelation q (lowerTriMat2 (constVec f α) γ (constVec f α)) N) : N = 0 := by
  have hqa : q * α ≠ 0 := mul_ne_zero hq hα
  have hne : α ^ f ≠ (q * α) ^ f := pow_ne_mul_pow hqf hα
  rcases (isMonodromyRelation_iff_entries q _ N).mp hrel with ⟨e00, e01, e10, e11⟩
  have h01 : N 0 1 = 0 := eq_zero_of_constVec_mul_eq_constVec_mul_frobShift hf hqa hne <|
    funext fun i ↦ by
      have hi := congr_fun e01 i
      simp only [lowerTriMat2_apply_00, lowerTriMat2_apply_01, lowerTriMat2_apply_11,
        Pi.add_apply, Pi.mul_apply, Pi.zero_apply, constVec_apply, frobShift_apply] at hi ⊢
      linear_combination hi
  have h00 : N 0 0 = 0 := eq_zero_of_constVec_mul_eq_constVec_mul_frobShift hf hqa hne <|
    funext fun i ↦ by
      have hi := congr_fun e00 i
      simp only [h01, lowerTriMat2_apply_00, lowerTriMat2_apply_01, lowerTriMat2_apply_10,
        Pi.add_apply, Pi.mul_apply, Pi.zero_apply, constVec_apply, frobShift_apply] at hi ⊢
      linear_combination hi
  have h11 : N 1 1 = 0 := eq_zero_of_constVec_mul_eq_constVec_mul_frobShift hf hqa hne <|
    funext fun i ↦ by
      have hi := congr_fun e11 i
      simp only [h01, lowerTriMat2_apply_01, lowerTriMat2_apply_10, lowerTriMat2_apply_11,
        frobShift_zero, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, constVec_apply,
        frobShift_apply] at hi ⊢
      linear_combination hi
  have h10 : N 1 0 = 0 := eq_zero_of_constVec_mul_eq_constVec_mul_frobShift hf hqa hne <|
    funext fun i ↦ by
      have hi := congr_fun e10 i
      simp only [h00, h11, lowerTriMat2_apply_00, lowerTriMat2_apply_10, lowerTriMat2_apply_11,
        frobShift_zero, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, constVec_apply,
        frobShift_apply] at hi ⊢
      linear_combination hi
  ext r c; fin_cases r <;> fin_cases c <;> simp [h00, h01, h10, h11]

/-- Biconditional vanishing of monodromy matrices for
`lowerTriMat2 (constVec f α) γ (constVec f α)`. -/
theorem isMonodromyRelation_lowerTriMat2_const_iff_eq_zero (hf : 0 < f) {q α : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) (γ : Fin f → E) (N : Mat2) :
    IsMonodromyRelation q (lowerTriMat2 (constVec f α) γ (constVec f α)) N ↔ N = 0 :=
  ⟨eq_zero_of_isMonodromyRelation_lowerTriMat2_const hf hq hqf hα γ, fun h ↦ by simp [h]⟩

/-- Over an algebraically closed field `E`, every non-`F`-semisimple Frobenius matrix unit admits
only the trivial monodromy operator `N = 0`. -/
theorem eq_zero_of_isMonodromyRelation_isNonFSemisimple_isAlgClosed [IsAlgClosed E]
    (hf : 0 < f) {q : E} (hq : q ≠ 0) (hqf : q ^ f ≠ 1) {M : Mat2ˣ}
    (hnss : IsNonFSemisimple M.1) {N : Mat2} (hrel : IsMonodromyRelation q M.1 N) : N = 0 := by
  obtain ⟨μ, hμ⟩ := exists_charRoot2_of_isAlgClosed (evalCoordMatrix (matrixPhiNorm M.1) ⟨0, hf⟩)
  obtain ⟨Q, α, hQ⟩ := (isNonFSemisimple_iff_exists_standard_lowerTri_basisIdemp hf M hμ
    fun u _ ↦ IsAlgClosed.exists_pow_nat_eq u hf).mp hnss
  have hrelQ := (isMonodromyRelation_semilinearConj_iff q Q M.1 N).mpr hrel
  rw [hQ] at hrelQ
  exact (linearConjUnit_eq_zero_iff Q⁻¹ N).mp
    (eq_zero_of_isMonodromyRelation_lowerTriMat2_const hf hq hqf α.ne_zero _ hrelQ)

end StandardFormMonodromy

/-! ### 4. Simultaneous $(\varphi, N)$ normal form -/

section SimultaneousNormalForm
variable {f : ℕ} {E : Type*} [Field E]

private def vecUnitOfNeZero (v : Fin f → E) (hv : ∀ i, v i ≠ 0) : (Fin f → E)ˣ :=
  ⟨v, fun i ↦ (v i)⁻¹, funext fun i ↦ mul_inv_cancel₀ (hv i),
    funext fun i ↦ inv_mul_cancel₀ (hv i)⟩

private lemma normal_form_lowerLeft_case {q α δ n : E} (hq : q ≠ 0) (hα : α ≠ 0) (hδ : δ ≠ 0)
    (hpow : α ^ f = q ^ f * δ ^ f) (hn : n ≠ 0) :
    ∃ (P : Mat2ˣ) (δ' : E), δ' ≠ 0 ∧
      semilinearConj P⁻¹ (diagMat2 (constVec f α) (constVec f δ)) =
        diagMat2 (constVec f (q * δ')) (constVec f δ') ∧
      linearConjUnit P (lowerLeftMat2 (n • geomVec f (α / (q * δ)))) =
        lowerLeftMat2 (constVec f 1) := by
  let μ : E := α / (q * δ)
  have hqδ : q * δ ≠ 0 := mul_ne_zero hq hδ
  have hμ : μ ≠ 0 := div_ne_zero hα hqδ
  have hμ_pow : μ ^ f = 1 := by
    simp only [μ, div_pow, hpow, ← mul_pow, div_self (pow_ne_zero f hqδ)]
  let v : Fin f → E := n • geomVec f μ
  have hv_ne : ∀ i : Fin f, v i ≠ 0 := fun i ↦ mul_ne_zero hn (geomVec_ne_zero_of_ne_zero hμ i)
  have hv_shift : frobShift v = constVec f μ * v := funext fun i ↦ by
    have hi := congr_fun (frobShift_geomVec_of_pow_eq_one hμ_pow) i
    simp only [v, frobShift_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, constVec_apply] at hi ⊢
    rw [hi]; ring
  let vu : (Fin f → E)ˣ := vecUnitOfNeZero v hv_ne
  let P : Mat2ˣ := diagMat2Unit 1 vu
  have hvu : vu⁻¹.1 * v = 1 := vu.inv_mul
  refine ⟨P, α / q, div_ne_zero hα hq, ?_, ?_⟩
  · rw [semilinearConj_def]
    change diagMat2 (1 : Fin f → E) vu⁻¹.1 * diagMat2 (constVec f α) (constVec f δ) *
      mapMatrixFrobShift (diagMat2 (1 : Fin f → E) vu.1) = _
    rw [mapMatrixFrobShift_diagMat2, diagMat2_mul, diagMat2_mul]
    congr 1
    · ext i; simp [mul_div_cancel₀ α hq]
    · have hδμ : δ * μ = α / q := by dsimp only [μ]; field_simp [hq, hδ]
      calc vu⁻¹.1 * constVec f δ * frobShift vu.1
          = vu⁻¹.1 * constVec f δ * (constVec f μ * v) := by rw [← hv_shift]; rfl
        _ = (vu⁻¹.1 * v) * (constVec f δ * constVec f μ) := by ring
        _ = constVec f (α / q) := by rw [hvu, one_mul, ← constVec_mul, hδμ]
  · rw [linearConjUnit_def]
    change diagMat2 (1 : Fin f → E) vu⁻¹.1 * lowerLeftMat2 v * diagMat2 (1 : Fin f → E) vu.1 = _
    rw [diagMat2_eq_lowerTriMat2, diagMat2_eq_lowerTriMat2, lowerLeftMat2_eq_lowerTriMat2,
      lowerLeftMat2_eq_lowerTriMat2, lowerTriMat2_mul, lowerTriMat2_mul]
    congr 1
    · simp
    · rw [zero_mul, mul_zero, zero_add, add_zero, mul_one, hvu, constVec_one]
    · simp

/-- Simultaneous normal form for `diagMat2 (constVec f α) (constVec f δ)` with nontrivial
nilpotent monodromy `N` (`semilinearConj P⁻¹` on Frobenius, `linearConjUnit P` on monodromy). -/
theorem exists_monodromy_normal_form_diagMat2 (hf : 0 < f) {q α δ : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (hα : α ≠ 0) (hδ : δ ≠ 0) {N : Mat2}
    (hrel : IsMonodromyRelation q (diagMat2 (constVec f α) (constVec f δ)) N)
    (hnil : IsNilpotent N) (hN : N ≠ 0) :
    ∃ (P : Mat2ˣ) (δ' : E), δ' ≠ 0 ∧
      semilinearConj P⁻¹ (diagMat2 (constVec f α) (constVec f δ)) =
        diagMat2 (constVec f (q * δ')) (constVec f δ') ∧
      linearConjUnit P N = lowerLeftMat2 (constVec f 1) := by
  rcases (isMonodromyRelation_diagMat2_and_isNilpotent_iff hf hq hqf hα hδ N).mp ⟨hrel, hnil⟩ with
    rfl | ⟨hpow, n, hn, rfl⟩ | ⟨hpow, n, hn, rfl⟩
  · exact absurd rfl hN
  · exact normal_form_lowerLeft_case hq hα hδ hpow hn
  · let S : Mat2ˣ := ⟨antiDiagMat2 1 1, antiDiagMat2 1 1, by simp, by simp⟩
    have hSM : semilinearConj S⁻¹ (diagMat2 (constVec f α) (constVec f δ)) =
        diagMat2 (constVec f δ) (constVec f α) := by
      change antiDiagMat2 1 1 * diagMat2 (constVec f α) (constVec f δ) *
        mapMatrixFrobShift (antiDiagMat2 (1 : Fin f → E) 1) = _; m2mul
    have hSN : linearConjUnit S (upperRightMat2 (n • geomVec f (δ / (q * α)))) =
        lowerLeftMat2 (n • geomVec f (δ / (q * α))) := by
      change antiDiagMat2 1 1 * upperRightMat2 (n • geomVec f (δ / (q * α))) *
        antiDiagMat2 1 1 = _; m2mul
    obtain ⟨P₁, δ', hδ', hM₁, hN₁⟩ := normal_form_lowerLeft_case hq hδ hα hpow hn
    exact ⟨S * P₁, δ', hδ', by rw [mul_inv_rev, semilinearConj_mul, hSM, hM₁],
      by rw [linearConjUnit_mul, hSN, hN₁]⟩

/-- Simultaneous normal form for any `IsStandardFrobMatrix M` with nontrivial nilpotent monodromy:
`M` is necessarily `F`-semisimple and non-`F`-scalar, and `(M, N)` conjugates to
`(diagMat2 (constVec f (q * δ')) (constVec f δ'), lowerLeftMat2 (constVec f 1))`. -/
theorem exists_monodromy_normal_form_of_isStandardFrobMatrix (hf : 0 < f) {q : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) {M N : Mat2} (hstd : IsStandardFrobMatrix M)
    (hrel : IsMonodromyRelation q M N) (hnil : IsNilpotent N) (hN : N ≠ 0) :
    IsFSemisimple M ∧ ¬ IsFScalar M ∧
      ∃ (P : Mat2ˣ) (δ' : E), δ' ≠ 0 ∧
        semilinearConj P⁻¹ M = diagMat2 (constVec f (q * δ')) (constVec f δ') ∧
        linearConjUnit P N = lowerLeftMat2 (constVec f 1) := by
  rcases hstd with ⟨α, δ, hne, rfl⟩ | ⟨α, rfl⟩ | ⟨α, u₀, _, rfl⟩
  · have hnsc : ¬ IsFScalar (diagMat2 (constVec f α.1) (constVec f δ.1)) := fun ⟨β, hβ⟩ ↦ by
      rw [matrixPhiNorm_diagMat2, phiNorm_constVec, phiNorm_constVec] at hβ
      rcases diagMat2_injective hβ with ⟨h0, h1⟩
      exact hne (constVec_injective hf (h0.trans h1.symm))
    exact ⟨isFSemisimple_diagMat2_constVec α δ, hnsc,
      exists_monodromy_normal_form_diagMat2 hf hq hqf α.ne_zero δ.ne_zero hrel hnil hN⟩
  · rw [diagMat2_eq_lowerTriMat2] at hrel
    exact absurd (eq_zero_of_isMonodromyRelation_lowerTriMat2_const hf hq hqf α.ne_zero 0 hrel) hN
  · exact absurd (eq_zero_of_isMonodromyRelation_lowerTriMat2_const hf hq hqf α.ne_zero u₀ hrel) hN

/-- Hypothesis-explicit simultaneous $(\varphi, N)$ normal form for any invertible Frobenius
matrix `M` over a field `E`. -/
theorem exists_monodromy_normal_form (hf : 0 < f) {q : E} (hq : q ≠ 0) (hqf : q ^ f ≠ 1)
    (M : Mat2ˣ) {N : Mat2} {μ : E}
    (hμ : let A := evalCoordMatrix (matrixPhiNorm M.1) ⟨0, hf⟩
      μ ^ 2 - (A 0 0 + A 1 1) * μ + A.det = 0)
    (h_roots : ∀ u : E, u ≠ 0 → ∃ r : E, r ^ f = u)
    (hrel : IsMonodromyRelation q M.1 N) (hnil : IsNilpotent N) (hN : N ≠ 0) :
    IsFSemisimple M.1 ∧ ¬ IsFScalar M.1 ∧
      ∃ (P : Mat2ˣ) (δ' : E), δ' ≠ 0 ∧
        (semilinearConjUnit P⁻¹ M).1 = diagMat2 (constVec f (q * δ')) (constVec f δ') ∧
        linearConjUnit P N = lowerLeftMat2 (constVec f 1) := by
  obtain ⟨Q₀, hstd₀⟩ := exists_standard_frob_form_basisIdemp hf M hμ h_roots
  have hmat₀ : IsStandardFrobMatrix (semilinearConj Q₀ M.1) := by
    rcases (isStandardFrobWith_iff _ _).mp hstd₀ with ⟨α, δ, hα, hδ, hne, h⟩ | ⟨α, hα, h⟩ |
      ⟨α, hα, h⟩
    · exact Or.inl ⟨Units.mk0 α hα, Units.mk0 δ hδ, hne, h⟩
    · exact Or.inr (Or.inl ⟨Units.mk0 α hα, h⟩)
    · exact Or.inr (Or.inr ⟨Units.mk0 α hα, basisIdemp ⟨0, hf⟩, ⟨Or.inr ⟨hf, rfl⟩, h⟩⟩)
  have hrel₀ : IsMonodromyRelation q (semilinearConj Q₀ M.1) (linearConjUnit Q₀⁻¹ N) :=
    (isMonodromyRelation_semilinearConj_iff q Q₀ M.1 N).mpr hrel
  have hnil₀ : IsNilpotent (linearConjUnit Q₀⁻¹ N) :=
    (isNilpotent_linearConjUnit_iff Q₀⁻¹ N).mpr hnil
  have hN₀ : linearConjUnit Q₀⁻¹ N ≠ 0 :=
    fun h0 ↦ hN ((linearConjUnit_eq_zero_iff Q₀⁻¹ N).mp h0)
  obtain ⟨hss₀, hnsc₀, P₁, δ', hδ', hM₁, hN₁⟩ :=
    exists_monodromy_normal_form_of_isStandardFrobMatrix hf hq hqf hmat₀ hrel₀ hnil₀ hN₀
  refine ⟨(isFSemisimple_semilinearConj_iff Q₀ M.1).mp hss₀,
    fun hsc ↦ hnsc₀ ((isFScalar_semilinearConj_iff Q₀ M.1).mpr hsc),
    Q₀⁻¹ * P₁, δ', hδ', ?_, ?_⟩
  · rw [semilinearConjUnit_val, mul_inv_rev, inv_inv, semilinearConj_mul, hM₁]
  · rw [linearConjUnit_mul, hN₁]

/-- Over an algebraically closed field `E`, every rank-two $(\varphi, N)$-module `(M, N)` with
`0 < f`, `q ≠ 0`, `q ^ f ≠ 1`, and nontrivial nilpotent monodromy `N ≠ 0` is `F`-semisimple,
non-`F`-scalar, and admits a basis in which `M` is `diagMat2 (constVec f (q * δ'))
(constVec f δ')` and `N` is `lowerLeftMat2 (constVec f 1)`. -/
theorem exists_monodromy_normal_form_isAlgClosed [IsAlgClosed E] (hf : 0 < f) {q : E}
    (hq : q ≠ 0) (hqf : q ^ f ≠ 1) (M : Mat2ˣ) {N : Mat2}
    (hrel : IsMonodromyRelation q M.1 N) (hnil : IsNilpotent N) (hN : N ≠ 0) :
    IsFSemisimple M.1 ∧ ¬ IsFScalar M.1 ∧
      ∃ (P : Mat2ˣ) (δ' : E), δ' ≠ 0 ∧
        (semilinearConjUnit P⁻¹ M).1 = diagMat2 (constVec f (q * δ')) (constVec f δ') ∧
        linearConjUnit P N = lowerLeftMat2 (constVec f 1) :=
  let ⟨_, hμ⟩ := exists_charRoot2_of_isAlgClosed (evalCoordMatrix (matrixPhiNorm M.1) ⟨0, hf⟩)
  exists_monodromy_normal_form hf hq hqf M hμ
    (fun u _ ↦ IsAlgClosed.exists_pow_nat_eq u hf) hrel hnil hN

/-- Converse verification: the simultaneous normal form `(diagMat2 (constVec f (q * δ'))
(constVec f δ'), lowerLeftMat2 (constVec f 1))` always satisfies `IsMonodromyRelation` and
`IsNilpotent`. -/
theorem isMonodromyRelation_normal_form (q δ' : E) :
    IsMonodromyRelation q (diagMat2 (constVec f (q * δ')) (constVec f δ'))
      (lowerLeftMat2 (constVec f 1)) ∧
    IsNilpotent (lowerLeftMat2 (constVec f (1 : E))) :=
  ⟨by rw [isMonodromyRelation_diagMat2_iff]; simp, isNilpotent_lowerLeftMat2 _⟩

end SimultaneousNormalForm

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Over `ℚ` with `f = 2`, `q = 2`, `α = -2`, `δ = 1`, we have `α ≠ q * δ` yet
`α ^ 2 = q ^ 2 * δ ^ 2`, giving nontrivial monodromy `N = lowerLeftMat2 ![1, -1]` that basis-changes
to the constant normal form `lowerLeftMat2 (constVec 2 1)`. -/
theorem witness_monodromy_nonconst_geomVec_rat :
    let M : Matrix (Fin 2) (Fin 2) (Fin 2 → ℚ) := diagMat2 (constVec 2 (-2)) (constVec 2 1)
    let N : Matrix (Fin 2) (Fin 2) (Fin 2 → ℚ) := lowerLeftMat2 ![(1 : ℚ), -1]
    (-2 : ℚ) ≠ 2 * 1 ∧ (-2 : ℚ) ^ 2 = 2 ^ 2 * (1 : ℚ) ^ 2 ∧
      IsMonodromyRelation (2 : ℚ) M N ∧ IsNilpotent N ∧ N ≠ 0 ∧
      ∃ (P : (Matrix (Fin 2) (Fin 2) (Fin 2 → ℚ))ˣ) (δ' : ℚ), δ' ≠ 0 ∧
        semilinearConj P⁻¹ M = diagMat2 (constVec 2 (2 * δ')) (constVec 2 δ') ∧
        linearConjUnit P N = lowerLeftMat2 (constVec 2 1) := by
  intro M N
  have hvec : (![(1 : ℚ), -1] : Fin 2 → ℚ) = (1 : ℚ) • geomVec 2 ((-2 : ℚ) / (2 * 1)) := by
    ext i; fin_cases i <;> norm_num [geomVec_apply]
  have hrel : IsMonodromyRelation (2 : ℚ) M N := by
    dsimp only [M, N]; rw [hvec]
    exact isMonodromyRelation_diagMat2_lowerLeftMat2_geomVec (by decide : 0 < 2)
      (by norm_num) (by norm_num) (by norm_num) 1
  have hnil : IsNilpotent N := isNilpotent_lowerLeftMat2 _
  have hN : N ≠ 0 := fun h0 ↦ by
    have := congr_fun (lowerLeftMat2_eq_zero_iff.mp h0) 0; norm_num at this
  exact ⟨by norm_num, by norm_num, hrel, hnil, hN,
    exists_monodromy_normal_form_diagMat2 (by decide : 0 < 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hrel hnil hN⟩

/-- Characteristic-2 nilpotency witness over `ZMod 2`: the all-ones $2 \times 2$ matrix has
nonzero diagonal entries, yet `A * A = 0`, `A.trace = 0`, and `A.det = 0`. -/
theorem witness_isNilpotent_char_two_zmod2 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 ∧ IsNilpotent A ∧ A * A = 0 ∧ A.trace = 0 ∧ A.det = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro A
  have h20 : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
  have hsq : A * A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, h20]
  have hnil : IsNilpotent A := (isNilpotent_iff_mul_self_eq_zero_fin_two_field A).mpr hsq
  exact ⟨by simp [A], by simp [A], hnil, hsq, trace_eq_zero_of_isNilpotent_fin_two hnil,
    det_eq_zero_of_isNilpotent_fin_two hnil⟩

/-- Sharpness of `IsNilpotent N` in the classification trichotomy when `q ^ f = -1`
(`E = ℚ`, `f = 1`, `q = -1`, `α = 1`, `δ = -1`): `antiDiagMat2` satisfies `IsMonodromyRelation`
with both off-diagonal entries nonzero because it is not nilpotent. -/
theorem witness_sharpness_isNilpotent_pow_eq_neg_one_rat :
    let M : Matrix (Fin 2) (Fin 2) (Fin 1 → ℚ) := diagMat2 (constVec 1 1) (constVec 1 (-1))
    let N : Matrix (Fin 2) (Fin 2) (Fin 1 → ℚ) := antiDiagMat2 (constVec 1 1) (constVec 1 1)
    (-1 : ℚ) ^ 1 ≠ 1 ∧ IsMonodromyRelation (-1 : ℚ) M N ∧ ¬ IsNilpotent N ∧
      N 0 1 ≠ 0 ∧ N 1 0 ≠ 0 := by
  intro M N
  refine ⟨by norm_num, ?_, ?_, fun h ↦ by have := congr_fun h 0; norm_num [N] at this,
    fun h ↦ by have := congr_fun h 0; norm_num [N] at this⟩
  · dsimp only [M, N]; rw [isMonodromyRelation_diagMat2_iff]
    refine ⟨by simp, ?_, ?_, by simp⟩ <;> ext i <;> simp
  · rw [isNilpotent_iff_mul_self_eq_zero_fin_two]; intro hsq
    have h00 := congr_fun (congr_fun (congr_fun hsq 0) 0) 0; simp [N] at h00

/-- Sharpness of `δ ^ f ≠ q ^ f * α ^ f` for lower-left monodromy classification when `q ^ f = -1`
(`E = ℚ`, `f = 1`, `q = -1`, `α = 1`, `δ = -1`): `α ^ 1 = q ^ 1 * δ ^ 1` holds, yet nilpotent
`upperRightMat2` also satisfies `IsMonodromyRelation`. -/
theorem witness_sharpness_part1b_pow_eq_neg_one_rat :
    let M : Matrix (Fin 2) (Fin 2) (Fin 1 → ℚ) := diagMat2 (constVec 1 1) (constVec 1 (-1))
    let N : Matrix (Fin 2) (Fin 2) (Fin 1 → ℚ) := upperRightMat2 (constVec 1 1)
    (1 : ℚ) ^ 1 = (-1 : ℚ) ^ 1 * (-1 : ℚ) ^ 1 ∧ IsMonodromyRelation (-1 : ℚ) M N ∧
      IsNilpotent N ∧ ∀ v : Fin 1 → ℚ, N ≠ lowerLeftMat2 v := by
  intro M N
  refine ⟨by norm_num, ?_, isNilpotent_upperRightMat2 _, fun v h ↦ ?_⟩
  · dsimp only [M, N]; rw [isMonodromyRelation_diagMat2_iff]
    refine ⟨by simp, by ext i; simp, by simp, by simp⟩
  · have h01 := congr_fun (congr_fun (congr_fun h 0) 1) 0; norm_num [N] at h01

/-- Sharpness of `q ^ f ≠ 1` (`E = ℚ`, `f = 1`, `q = 1`): when `q = 1`, diagonal entries of a
monodromy matrix need not vanish, and a non-`F`-semisimple Frobenius matrix admits a nonzero
nilpotent monodromy operator. -/
theorem witness_sharpness_pow_ne_one_rat :
    let Mdiag : Matrix (Fin 2) (Fin 2) (Fin 1 → ℚ) := diagMat2 (constVec 1 1) (constVec 1 1)
    let Ndiag : Matrix (Fin 2) (Fin 2) (Fin 1 → ℚ) := diagMat2 (constVec 1 1) 0
    let Mnss : Matrix (Fin 2) (Fin 2) (Fin 1 → ℚ) :=
      lowerTriMat2 (constVec 1 1) (constVec 1 1) (constVec 1 1)
    let Nnil : Matrix (Fin 2) (Fin 2) (Fin 1 → ℚ) := lowerLeftMat2 (constVec 1 1)
    IsMonodromyRelation (1 : ℚ) Mdiag Ndiag ∧ Ndiag 0 0 ≠ 0 ∧
      IsNonFSemisimple Mnss ∧ IsMonodromyRelation (1 : ℚ) Mnss Nnil ∧
      IsNilpotent Nnil ∧ Nnil ≠ 0 := by
  intro Mdiag Ndiag Mnss Nnil
  refine ⟨by dsimp only [Mdiag, Ndiag]; rw [isMonodromyRelation_diagMat2_iff]; simp,
    fun h ↦ by have := congr_fun h 0; norm_num [Ndiag] at this,
    isNonFSemisimple_lowerTriMat2_const (by decide : 0 < 1) (one_ne_zero (α := ℚ))
      (by rw [phiTrace_constVec_eq_natCast_mul]; norm_num),
    by dsimp only [Mnss, Nnil]; rw [isMonodromyRelation_iff_entries]; simp,
    isNilpotent_lowerLeftMat2 _,
    fun h ↦ by have := congr_fun (lowerLeftMat2_eq_zero_iff.mp h) 0; norm_num at this⟩

end Witnesses

end PadicHodge
