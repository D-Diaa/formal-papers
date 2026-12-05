/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicHodge.ProductRingFrobenius
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Frobenius Shifts, Semilinear Conjugation, and Twisted Matrix Norms

$2 \times 2$ matrix constructors and unit API (`diagMat2`, `lowerTriMat2`, `upperTriMat2`,
`antiDiagMat2`), pointwise coordinate evaluation, the entrywise cyclic Frobenius shift
`mapMatrixFrobShift`, $\varphi$-semilinear conjugation `semilinearConj`, and the twisted matrix
Frobenius norm $\mathrm{Nm}_\varphi(P) = P \varphi(P) \cdots \varphi^{f-1}(P)$ over product
rings $E^f$ (`Fin f → E`).

## Main declarations

* $2 \times 2$ constructors & units: `diagMat2`, `lowerTriMat2`, `upperTriMat2`, `antiDiagMat2`,
  `diagMat2Unit`, `lowerTriMat2Unit`, `unipLowerTriMat2Unit`, `det_*`, `isUnit_*_iff`.
* Evaluation & shift: `constMat`, `constMatRingHom`, `evalCoordMatrix`, `evalCoordMatrixRingHom`,
  `isUnit_matrix_iff_forall_evalCoordMatrix`, `isUnit_matrix_iff_forall_det_ne_zero`,
  `mapMatrixFrobShift`, `mapMatrixFrobShiftRingEquiv`, `det_evalCoordMatrix`,
  `det_mapMatrixFrobShift`, `mapMatrixFrobShift_inv`.
* Semilinear conjugation & matrix norm: `semilinearConj`, `semilinearConjUnit`,
  `semilinearConj_inv_of_mul_mapMatrixFrobShift`, `matrixPhiNormAux`, `matrixPhiNorm`,
  `mul_mapMatrixFrobShift_matrixPhiNorm`, `matrixPhiNorm_semilinearConj`, `matrixPhiNorm_diagMat2`,
  `matrixPhiNorm_lowerTriMat2_const`, `matrixPhiNorm_lowerTriMat2_const_one`,
  `phiTrace_basisIdemp`, `matrixPhiNorm_lowerTriMat2_basisIdemp`.
-/

@[expose] public section

namespace PadicHodge

local macro "MatN" : term =>
  `(Matrix (Fin $(Lean.mkIdent `n)) (Fin $(Lean.mkIdent `n))
    (Fin $(Lean.mkIdent `f) → $(Lean.mkIdent `E)))
local macro "MatE" : term =>
  `(Matrix (Fin $(Lean.mkIdent `n)) (Fin $(Lean.mkIdent `n)) $(Lean.mkIdent `E))
local macro "Mat2" : term =>
  `(Matrix (Fin 2) (Fin 2) (Fin $(Lean.mkIdent `f) → $(Lean.mkIdent `E)))
local macro "Mat2E" : term => `(Matrix (Fin 2) (Fin 2) $(Lean.mkIdent `E))
local macro "Mat2R" : term => `(Matrix (Fin 2) (Fin 2) $(Lean.mkIdent `R))
local macro "m2ext" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp))
local macro "m2mul" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]))

/-! ### 1. $2 \times 2$ matrix constructors and unit API -/

section Matrix2
variable {R : Type*}
/-- Diagonal $2 \times 2$ matrix with diagonal entries `a` and `d`. -/
def diagMat2 [Zero R] (a d : R) : Mat2R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 1, 1 => d | _, _ => 0

/-- Lower-triangular $2 \times 2$ matrix with entries `(0,0) = a`, `(1,0) = c`, `(1,1) = d`. -/
def lowerTriMat2 [Zero R] (a c d : R) : Mat2R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 1, 0 => c | 1, 1 => d | _, _ => 0

/-- Upper-triangular $2 \times 2$ matrix with entries `(0,0) = a`, `(0,1) = b`, `(1,1) = d`. -/
def upperTriMat2 [Zero R] (a b d : R) : Mat2R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 1 => d | _, _ => 0

/-- Anti-diagonal $2 \times 2$ matrix with entries `(0,1) = b`, `(1,0) = c`. -/
def antiDiagMat2 [Zero R] (b c : R) : Mat2R :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => b | 1, 0 => c | _, _ => 0

section
variable [Zero R]
theorem diagMat2_def (a d : R) : diagMat2 a d =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 1, 1 => d | _, _ => 0 := rfl

theorem lowerTriMat2_def (a c d : R) : lowerTriMat2 a c d =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 1, 0 => c | 1, 1 => d | _, _ => 0 := rfl

theorem upperTriMat2_def (a b d : R) : upperTriMat2 a b d =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 1 => d | _, _ => 0 := rfl

theorem antiDiagMat2_def (b c : R) : antiDiagMat2 b c =
    Matrix.of fun i j ↦ match i, j with | 0, 1 => b | 1, 0 => c | _, _ => 0 := rfl

@[simp, grind =] theorem diagMat2_apply_00 (a d : R) : diagMat2 a d 0 0 = a := rfl

@[simp, grind =] theorem diagMat2_apply_01 (a d : R) : diagMat2 a d 0 1 = 0 := rfl

@[simp, grind =] theorem diagMat2_apply_10 (a d : R) : diagMat2 a d 1 0 = 0 := rfl

@[simp, grind =] theorem diagMat2_apply_11 (a d : R) : diagMat2 a d 1 1 = d := rfl

@[simp, grind =] theorem lowerTriMat2_apply_00 (a c d : R) : lowerTriMat2 a c d 0 0 = a := rfl

@[simp, grind =] theorem lowerTriMat2_apply_01 (a c d : R) : lowerTriMat2 a c d 0 1 = 0 := rfl

@[simp, grind =] theorem lowerTriMat2_apply_10 (a c d : R) : lowerTriMat2 a c d 1 0 = c := rfl

@[simp, grind =] theorem lowerTriMat2_apply_11 (a c d : R) : lowerTriMat2 a c d 1 1 = d := rfl

@[simp, grind =] theorem upperTriMat2_apply_00 (a b d : R) : upperTriMat2 a b d 0 0 = a := rfl

@[simp, grind =] theorem upperTriMat2_apply_01 (a b d : R) : upperTriMat2 a b d 0 1 = b := rfl

@[simp, grind =] theorem upperTriMat2_apply_10 (a b d : R) : upperTriMat2 a b d 1 0 = 0 := rfl

@[simp, grind =] theorem upperTriMat2_apply_11 (a b d : R) : upperTriMat2 a b d 1 1 = d := rfl

@[simp, grind =] theorem antiDiagMat2_apply_00 (b c : R) : antiDiagMat2 b c 0 0 = 0 := rfl

@[simp, grind =] theorem antiDiagMat2_apply_01 (b c : R) : antiDiagMat2 b c 0 1 = b := rfl

@[simp, grind =] theorem antiDiagMat2_apply_10 (b c : R) : antiDiagMat2 b c 1 0 = c := rfl

@[simp, grind =] theorem antiDiagMat2_apply_11 (b c : R) : antiDiagMat2 b c 1 1 = 0 := rfl

theorem diagMat2_eq_lowerTriMat2 (a d : R) : diagMat2 a d = lowerTriMat2 a 0 d := by m2ext

@[simp, grind =] theorem diagMat2_zero : diagMat2 (0 : R) 0 = 0 := by m2ext

@[simp, grind =] theorem lowerTriMat2_zero : lowerTriMat2 (0 : R) 0 0 = 0 := by m2ext

@[simp, grind =] theorem diagMat2_one [One R] : diagMat2 (1 : R) 1 = 1 := by m2ext

@[simp, grind =] theorem lowerTriMat2_one [One R] : lowerTriMat2 (1 : R) 0 1 = 1 := by m2ext

theorem diagMat2_injective {a₁ d₁ a₂ d₂ : R} (h : diagMat2 a₁ d₁ = diagMat2 a₂ d₂) :
    a₁ = a₂ ∧ d₁ = d₂ := ⟨congr_fun (congr_fun h 0) 0, congr_fun (congr_fun h 1) 1⟩

theorem lowerTriMat2_injective {a₁ c₁ d₁ a₂ c₂ d₂ : R}
    (h : lowerTriMat2 a₁ c₁ d₁ = lowerTriMat2 a₂ c₂ d₂) : a₁ = a₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨congr_fun (congr_fun h 0) 0, congr_fun (congr_fun h 1) 0, congr_fun (congr_fun h 1) 1⟩
end

section
variable [Semiring R]
@[simp, grind =] theorem lowerTriMat2_mul (a₁ c₁ d₁ a₂ c₂ d₂ : R) : lowerTriMat2 a₁ c₁ d₁ *
    lowerTriMat2 a₂ c₂ d₂ = lowerTriMat2 (a₁ * a₂) (c₁ * a₂ + d₁ * c₂) (d₁ * d₂) := by m2mul

@[simp, grind =] theorem upperTriMat2_mul (a₁ b₁ d₁ a₂ b₂ d₂ : R) : upperTriMat2 a₁ b₁ d₁ *
    upperTriMat2 a₂ b₂ d₂ = upperTriMat2 (a₁ * a₂) (a₁ * b₂ + b₁ * d₂) (d₁ * d₂) := by m2mul

@[simp, grind =] theorem diagMat2_mul (a₁ d₁ a₂ d₂ : R) :
    diagMat2 a₁ d₁ * diagMat2 a₂ d₂ = diagMat2 (a₁ * a₂) (d₁ * d₂) := by m2mul

@[simp, grind =] theorem antiDiagMat2_mul (b₁ c₁ b₂ c₂ : R) :
    antiDiagMat2 b₁ c₁ * antiDiagMat2 b₂ c₂ = diagMat2 (b₁ * c₂) (c₁ * b₂) := by m2mul

/-- Diagonal unit in `(Matrix (Fin 2) (Fin 2) R)ˣ` from units `a d : Rˣ`. -/
def diagMat2Unit (a d : Rˣ) : Mat2Rˣ := ⟨diagMat2 a.1 d.1, diagMat2 a⁻¹.1 d⁻¹.1, by simp, by simp⟩

@[simp, grind =] theorem diagMat2Unit_val (a d : Rˣ) : (diagMat2Unit a d).1 = diagMat2 a.1 d.1 :=
  rfl

@[simp, grind =] theorem diagMat2Unit_inv_val (a d : Rˣ) :
    (diagMat2Unit a d)⁻¹.1 = diagMat2 a⁻¹.1 d⁻¹.1 := rfl
end

section
variable [Ring R]
@[simp, grind =] theorem lowerTriMat2_sub (a₁ c₁ d₁ a₂ c₂ d₂ : R) : lowerTriMat2 a₁ c₁ d₁ -
    lowerTriMat2 a₂ c₂ d₂ = lowerTriMat2 (a₁ - a₂) (c₁ - c₂) (d₁ - d₂) := by m2ext

@[simp, grind =] theorem diagMat2_sub (a₁ d₁ a₂ d₂ : R) :
    diagMat2 a₁ d₁ - diagMat2 a₂ d₂ = diagMat2 (a₁ - a₂) (d₁ - d₂) := by m2ext

/-- Lower-triangular unit in `(Matrix (Fin 2) (Fin 2) R)ˣ` from diagonal units `a d : Rˣ`. -/
def lowerTriMat2Unit (a d : Rˣ) (c : R) : Mat2Rˣ :=
  ⟨lowerTriMat2 a.1 c d.1, lowerTriMat2 a⁻¹.1 (-(d⁻¹.1 * c * a⁻¹.1)) d⁻¹.1,
    by rw [lowerTriMat2_mul, a.mul_inv, d.mul_inv, show c * a⁻¹.1 + d.1 * -(d⁻¹.1 * c * a⁻¹.1) = 0
        by rw [mul_neg, ← mul_assoc, ← mul_assoc, d.mul_inv, one_mul, add_neg_cancel]]; simp,
    by rw [lowerTriMat2_mul, a.inv_mul, d.inv_mul, show -(d⁻¹.1 * c * a⁻¹.1) * a.1 + d⁻¹.1 * c = 0
        by rw [neg_mul, mul_assoc (d⁻¹.1 * c), a.inv_mul, mul_one, neg_add_cancel]]; simp⟩

@[simp, grind =] theorem lowerTriMat2Unit_val (a d : Rˣ) (c : R) :
    (lowerTriMat2Unit a d c).1 = lowerTriMat2 a.1 c d.1 := rfl

@[simp, grind =] theorem lowerTriMat2Unit_inv_val (a d : Rˣ) (c : R) :
    (lowerTriMat2Unit a d c)⁻¹.1 = lowerTriMat2 a⁻¹.1 (-(d⁻¹.1 * c * a⁻¹.1)) d⁻¹.1 := rfl

/-- Unipotent lower-triangular unit `lowerTriMat2 1 c 1`. -/
def unipLowerTriMat2Unit (c : R) : Mat2Rˣ :=
  ⟨lowerTriMat2 1 c 1, lowerTriMat2 1 (-c) 1, by simp, by simp⟩

@[simp, grind =] theorem unipLowerTriMat2Unit_val (c : R) :
    (unipLowerTriMat2Unit c).1 = lowerTriMat2 1 c 1 := rfl

@[simp, grind =] theorem unipLowerTriMat2Unit_inv_val (c : R) :
    (unipLowerTriMat2Unit c)⁻¹.1 = lowerTriMat2 1 (-c) 1 := rfl
end

section
variable [CommRing R]
@[simp, grind =] theorem det_diagMat2 (a d : R) : (diagMat2 a d).det = a * d := by
  simp [Matrix.det_fin_two]

@[simp, grind =] theorem det_lowerTriMat2 (a c d : R) : (lowerTriMat2 a c d).det = a * d := by
  simp [Matrix.det_fin_two]

@[simp, grind =] theorem det_upperTriMat2 (a b d : R) : (upperTriMat2 a b d).det = a * d := by
  simp [Matrix.det_fin_two]

@[simp, grind =] theorem det_antiDiagMat2 (b c : R) : (antiDiagMat2 b c).det = -(b * c) := by
  simp [Matrix.det_fin_two]

@[simp, grind =] theorem isUnit_diagMat2_iff (a d : R) : IsUnit (diagMat2 a d) ↔
    IsUnit a ∧ IsUnit d := by rw [Matrix.isUnit_iff_isUnit_det, det_diagMat2, IsUnit.mul_iff]

@[simp, grind =] theorem isUnit_lowerTriMat2_iff (a c d : R) : IsUnit (lowerTriMat2 a c d) ↔
    IsUnit a ∧ IsUnit d := by rw [Matrix.isUnit_iff_isUnit_det, det_lowerTriMat2, IsUnit.mul_iff]

@[simp, grind =] theorem isUnit_upperTriMat2_iff (a b d : R) : IsUnit (upperTriMat2 a b d) ↔
    IsUnit a ∧ IsUnit d := by rw [Matrix.isUnit_iff_isUnit_det, det_upperTriMat2, IsUnit.mul_iff]

@[simp, grind =] theorem isUnit_antiDiagMat2_iff (b c : R) :
    IsUnit (antiDiagMat2 b c) ↔ IsUnit b ∧ IsUnit c := by
  rw [Matrix.isUnit_iff_isUnit_det, det_antiDiagMat2]
  exact (⟨fun h ↦ by simpa using h.neg, IsUnit.neg⟩ : IsUnit (-(b * c)) ↔ IsUnit (b * c)).trans
    IsUnit.mul_iff
end
end Matrix2

/-! ### 2. Pointwise evaluation, matrix Frobenius shift, semilinear conjugation, and norm -/

section MatrixFrobNorm
variable {n f : ℕ} {E : Type*}

/-- Constant matrix over `Fin f → E` obtained by applying `constVec f` entrywise to `A`. -/
def constMat (f : ℕ) (A : MatE) : MatN := A.map (constVec f)

/-- Evaluate a matrix over `Fin f → E` at coordinate `i : Fin f`. -/
def evalCoordMatrix (M : MatN) (i : Fin f) : MatE := M.map fun v ↦ v i

/-- Entrywise cyclic Frobenius shift `M ↦ M.map frobShift` on matrices over `Fin f → E`. -/
def mapMatrixFrobShift (M : MatN) : MatN := M.map frobShift

theorem constMat_def (A : MatE) : constMat f A = A.map (constVec f) := rfl

@[simp, grind =] theorem constMat_apply (A : MatE) (r c : Fin n) (i : Fin f) :
    constMat f A r c i = A r c := rfl

theorem evalCoordMatrix_def (M : MatN) (i : Fin f) :
    evalCoordMatrix M i = M.map fun v ↦ v i := rfl

@[simp, grind =] theorem evalCoordMatrix_apply (M : MatN) (i : Fin f) (r c : Fin n) :
    evalCoordMatrix M i r c = M r c i := rfl

@[simp, grind =] theorem evalCoordMatrix_constMat (A : MatE) (i : Fin f) :
    evalCoordMatrix (constMat f A) i = A := rfl

theorem matrix_ext_evalCoordMatrix {M₁ M₂ : MatN}
    (h : ∀ i : Fin f, evalCoordMatrix M₁ i = evalCoordMatrix M₂ i) : M₁ = M₂ :=
  Matrix.ext fun r c ↦ funext fun i ↦ congr_fun (congr_fun (h i) r) c

theorem mapMatrixFrobShift_def (M : MatN) : mapMatrixFrobShift M = M.map frobShift := rfl

@[simp, grind =] theorem mapMatrixFrobShift_apply (M : MatN) (r c : Fin n) :
    mapMatrixFrobShift M r c = frobShift (M r c) := rfl

@[simp, grind =] theorem evalCoordMatrix_mapMatrixFrobShift (M : MatN) (i : Fin f) :
    evalCoordMatrix (mapMatrixFrobShift M) i = evalCoordMatrix M (cyclicNext i) := rfl

@[simp, grind =] theorem mapMatrixFrobShift_constMat (A : MatE) :
    mapMatrixFrobShift (constMat f A) = constMat f A := by ext r c i; simp

@[simp, grind =] theorem mapMatrixFrobShift_iterate_apply (M : MatN) (k : ℕ) (r c : Fin n) :
    (mapMatrixFrobShift^[k] M) r c = frobShift^[k] (M r c) := by
  induction k generalizing M with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, mapMatrixFrobShift_apply,
      ← Function.iterate_succ_apply]

@[simp, grind =] theorem mapMatrixFrobShift_iterate_f (M : MatN) : mapMatrixFrobShift^[f] M = M :=
  Matrix.ext fun r c ↦ by rw [mapMatrixFrobShift_iterate_apply, frobShift_iterate_f]

section
variable [Zero E]
@[simp, grind =] theorem mapMatrixFrobShift_diagMat2 (a d : Fin f → E) :
    mapMatrixFrobShift (diagMat2 a d) = diagMat2 (frobShift a) (frobShift d) := by m2ext

@[simp, grind =] theorem mapMatrixFrobShift_lowerTriMat2 (a c d : Fin f → E) :
    mapMatrixFrobShift (lowerTriMat2 a c d) =
      lowerTriMat2 (frobShift a) (frobShift c) (frobShift d) := by m2ext

@[simp, grind =] theorem mapMatrixFrobShift_upperTriMat2 (a b d : Fin f → E) :
    mapMatrixFrobShift (upperTriMat2 a b d) =
      upperTriMat2 (frobShift a) (frobShift b) (frobShift d) := by m2ext

@[simp, grind =] theorem mapMatrixFrobShift_antiDiagMat2 (b c : Fin f → E) :
    mapMatrixFrobShift (antiDiagMat2 b c) = antiDiagMat2 (frobShift b) (frobShift c) := by m2ext

@[simp, grind =] theorem constMat_diagMat2 (a d : E) : constMat f (diagMat2 a d) =
    diagMat2 (constVec f a) (constVec f d) := by ext r c i; fin_cases r <;> fin_cases c <;> simp

@[simp, grind =] theorem constMat_lowerTriMat2 (a c d : E) : constMat f (lowerTriMat2 a c d) =
    lowerTriMat2 (constVec f a) (constVec f c) (constVec f d) := by
  ext r c' i; fin_cases r <;> fin_cases c' <;> simp

@[simp, grind =] theorem evalCoordMatrix_diagMat2 (a d : Fin f → E) (i : Fin f) :
    evalCoordMatrix (diagMat2 a d) i = diagMat2 (a i) (d i) := by m2ext

@[simp, grind =] theorem evalCoordMatrix_lowerTriMat2 (a c d : Fin f → E) (i : Fin f) :
    evalCoordMatrix (lowerTriMat2 a c d) i = lowerTriMat2 (a i) (c i) (d i) := by m2ext
end

/-- Bundled ring homomorphism `constMat f : Matrix (Fin n) (Fin n) E →+* ...`. -/
def constMatRingHom (n f : ℕ) (E : Type*) [Semiring E] : MatE →+* MatN :=
  (constVecRingHom f E).mapMatrix

/-- Coordinate evaluation `M ↦ evalCoordMatrix M i` bundled as a ring homomorphism. -/
def evalCoordMatrixRingHom (n f : ℕ) (E : Type*) [Semiring E] (i : Fin f) : MatN →+* MatE :=
  (Pi.evalRingHom (fun _ : Fin f ↦ E) i).mapMatrix

/-- `mapMatrixFrobShift` bundled as a ring automorphism. -/
def mapMatrixFrobShiftRingEquiv (n f : ℕ) (E : Type*) [Semiring E] : MatN ≃+* MatN :=
  (frobShiftRingEquiv f E).mapMatrix

section
variable [Semiring E]
@[simp, grind =] theorem constMatRingHom_apply (A : MatE) :
    constMatRingHom n f E A = constMat f A := rfl

@[simp, grind =] theorem evalCoordMatrixRingHom_apply (M : MatN) (i : Fin f) :
    evalCoordMatrixRingHom n f E i M = evalCoordMatrix M i := rfl

@[simp, grind =] theorem mapMatrixFrobShiftRingEquiv_apply (M : MatN) :
    mapMatrixFrobShiftRingEquiv n f E M = mapMatrixFrobShift M := rfl

@[simp, grind =] theorem constMat_zero : constMat f (0 : MatE) = 0 :=
  (constMatRingHom n f E).map_zero

@[simp, grind =] theorem constMat_one : constMat f (1 : MatE) = 1 := (constMatRingHom n f E).map_one

@[simp, grind =] theorem constMat_mul (A B : MatE) :
    constMat f (A * B) = constMat f A * constMat f B := (constMatRingHom n f E).map_mul A B

@[simp, grind =] theorem evalCoordMatrix_zero (i : Fin f) : evalCoordMatrix (0 : MatN) i = 0 :=
  (evalCoordMatrixRingHom n f E i).map_zero

@[simp, grind =] theorem evalCoordMatrix_one (i : Fin f) : evalCoordMatrix (1 : MatN) i = 1 :=
  (evalCoordMatrixRingHom n f E i).map_one

@[simp, grind =] theorem evalCoordMatrix_add (A B : MatN) (i : Fin f) : evalCoordMatrix (A + B) i =
    evalCoordMatrix A i + evalCoordMatrix B i := (evalCoordMatrixRingHom n f E i).map_add A B

@[simp, grind =] theorem evalCoordMatrix_mul (A B : MatN) (i : Fin f) : evalCoordMatrix (A * B) i =
    evalCoordMatrix A i * evalCoordMatrix B i := (evalCoordMatrixRingHom n f E i).map_mul A B

@[simp, grind =] theorem mapMatrixFrobShift_zero : mapMatrixFrobShift (0 : MatN) = 0 :=
  (mapMatrixFrobShiftRingEquiv n f E).map_zero

@[simp, grind =] theorem mapMatrixFrobShift_one : mapMatrixFrobShift (1 : MatN) = 1 :=
  (mapMatrixFrobShiftRingEquiv n f E).map_one

@[simp, grind =] theorem mapMatrixFrobShift_add (A B : MatN) : mapMatrixFrobShift (A + B) =
    mapMatrixFrobShift A + mapMatrixFrobShift B := (mapMatrixFrobShiftRingEquiv n f E).map_add A B

@[simp, grind =] theorem mapMatrixFrobShift_mul (A B : MatN) : mapMatrixFrobShift (A * B) =
    mapMatrixFrobShift A * mapMatrixFrobShift B := (mapMatrixFrobShiftRingEquiv n f E).map_mul A B

/-- A matrix over `Fin f → E` is a unit iff every coordinate matrix `evalCoordMatrix M i` is. -/
theorem isUnit_matrix_iff_forall_evalCoordMatrix (M : MatN) :
    IsUnit M ↔ ∀ i : Fin f, IsUnit (evalCoordMatrix M i) := by
  refine ⟨fun ⟨u, hu⟩ i ↦ hu ▸ (evalCoordMatrixRingHom n f E i).isUnit_map u.isUnit, fun h ↦ ?_⟩
  choose u hu using h
  exact ⟨⟨Matrix.of fun r c i ↦ (u i).1 r c, Matrix.of fun r c i ↦ (u i)⁻¹.1 r c,
    matrix_ext_evalCoordMatrix fun i ↦ by
      rw [evalCoordMatrix_mul, evalCoordMatrix_one]; exact (u i).val_inv,
    matrix_ext_evalCoordMatrix fun i ↦ by
      rw [evalCoordMatrix_mul, evalCoordMatrix_one]; exact (u i).inv_val⟩,
    matrix_ext_evalCoordMatrix fun i ↦ hu i⟩

theorem isUnit_mapMatrixFrobShift_iff (M : MatN) : IsUnit (mapMatrixFrobShift M) ↔ IsUnit M :=
  ⟨fun h ↦ (mapMatrixFrobShiftRingEquiv n f E).symm_apply_apply M ▸
      (mapMatrixFrobShiftRingEquiv n f E).symm.toRingHom.isUnit_map h,
   (mapMatrixFrobShiftRingEquiv n f E).toRingHom.isUnit_map⟩

/-- $\varphi$-semilinear change of basis `Q * P * φ(Q⁻¹)` for a matrix unit `Q`. -/
def semilinearConj (Q : MatNˣ) (P : MatN) : MatN := Q.1 * P * mapMatrixFrobShift Q⁻¹.1

theorem semilinearConj_def (Q : MatNˣ) (P : MatN) :
    semilinearConj Q P = Q.1 * P * mapMatrixFrobShift Q⁻¹.1 := rfl

@[simp, grind =] theorem semilinearConj_one (P : MatN) : semilinearConj 1 P = P := by
  simp [semilinearConj_def]

theorem semilinearConj_mul (Q₁ Q₂ : MatNˣ) (P : MatN) : semilinearConj (Q₁ * Q₂) P =
    semilinearConj Q₁ (semilinearConj Q₂ P) := by
  simp only [semilinearConj_def, Units.val_mul, mul_inv_rev, mapMatrixFrobShift_mul,
    Matrix.mul_assoc]

@[simp, grind =] theorem semilinearConj_inv_semilinearConj (Q : MatNˣ) (P : MatN) :
    semilinearConj Q⁻¹ (semilinearConj Q P) = P := by
  rw [← semilinearConj_mul, inv_mul_cancel, semilinearConj_one]

@[simp, grind =] theorem semilinearConj_semilinearConj_inv (Q : MatNˣ) (P : MatN) :
    semilinearConj Q (semilinearConj Q⁻¹ P) = P := by
  rw [← semilinearConj_mul, mul_inv_cancel, semilinearConj_one]

/-- Bundle `semilinearConj Q P.1` as a matrix unit when `P` is a unit. -/
def semilinearConjUnit (Q P : MatNˣ) : MatNˣ :=
  Q * P * (Units.map (mapMatrixFrobShiftRingEquiv n f E).toMonoidHom Q)⁻¹

@[simp, grind =] theorem semilinearConjUnit_val (Q P : MatNˣ) :
    (semilinearConjUnit Q P).1 = semilinearConj Q P.1 := rfl

theorem isUnit_semilinearConj_iff (Q : MatNˣ) (P : MatN) :
    IsUnit (semilinearConj Q P) ↔ IsUnit P :=
  ⟨fun h ↦ semilinearConj_inv_semilinearConj Q P ▸
      (Q⁻¹.isUnit.mul h).mul ((isUnit_mapMatrixFrobShift_iff _).mpr Q⁻¹⁻¹.isUnit),
   fun h ↦ (Q.isUnit.mul h).mul ((isUnit_mapMatrixFrobShift_iff _).mpr Q⁻¹.isUnit)⟩

/-- If `P * φ(M) = M * P'` for a matrix unit `M`, then `semilinearConj M⁻¹ P = P'`. -/
theorem semilinearConj_inv_of_mul_mapMatrixFrobShift {P P' : MatN} {M : MatNˣ}
    (h : P * mapMatrixFrobShift M.1 = M.1 * P') : semilinearConj M⁻¹ P = P' := by
  rw [semilinearConj_def, inv_inv, Matrix.mul_assoc, h, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul]

/-- Auxiliary $k$-step twisted matrix product `P * φ(P) * ... * φ^{k-1}(P)`. -/
def matrixPhiNormAux : ℕ → MatN → MatN
  | 0, _ => 1 | k + 1, P => P * mapMatrixFrobShift (matrixPhiNormAux k P)

@[simp, grind =] theorem matrixPhiNormAux_zero (P : MatN) : matrixPhiNormAux 0 P = 1 := rfl

@[simp, grind =] theorem matrixPhiNormAux_succ (k : ℕ) (P : MatN) :
    matrixPhiNormAux (k + 1) P = P * mapMatrixFrobShift (matrixPhiNormAux k P) := rfl

theorem matrixPhiNormAux_one (P : MatN) : matrixPhiNormAux 1 P = P := by simp

theorem matrixPhiNormAux_succ_right (k : ℕ) (P : MatN) :
    matrixPhiNormAux (k + 1) P = matrixPhiNormAux k P * (mapMatrixFrobShift^[k] P) := by
  induction k with
  | zero => simp
  | succ k ih => conv_lhs => rw [matrixPhiNormAux_succ, ih]
                 rw [mapMatrixFrobShift_mul, ← Matrix.mul_assoc, ← matrixPhiNormAux_succ,
                   Function.iterate_succ_apply']

/-- Twisted matrix Frobenius norm `P * φ(P) * ... * φ^{f-1}(P)`. -/
def matrixPhiNorm (P : MatN) : MatN := matrixPhiNormAux f P

theorem matrixPhiNorm_def (P : MatN) : matrixPhiNorm P = matrixPhiNormAux f P := rfl

theorem isUnit_matrixPhiNormAux {P : MatN} (hP : IsUnit P) :
    ∀ k : ℕ, IsUnit (matrixPhiNormAux k P)
  | 0 => isUnit_one
  | k + 1 => hP.mul ((isUnit_mapMatrixFrobShift_iff _).mpr (isUnit_matrixPhiNormAux hP k))

theorem isUnit_matrixPhiNorm {P : MatN} (hP : IsUnit P) : IsUnit (matrixPhiNorm P) :=
  isUnit_matrixPhiNormAux hP f

/-- Commutation relation `P * φ(matrixPhiNorm P) = matrixPhiNorm P * P`. -/
theorem mul_mapMatrixFrobShift_matrixPhiNorm (P : MatN) :
    P * mapMatrixFrobShift (matrixPhiNorm P) = matrixPhiNorm P * P :=
  (matrixPhiNormAux_succ_right f P).trans (by rw [mapMatrixFrobShift_iterate_f]; rfl)

private lemma matrixPhiNormAux_semilinearConj (Q : MatNˣ) (P : MatN) (k : ℕ) :
    matrixPhiNormAux k (semilinearConj Q P) =
      Q.1 * matrixPhiNormAux k P * (mapMatrixFrobShift^[k] Q⁻¹.1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : mapMatrixFrobShift Q⁻¹.1 * mapMatrixFrobShift Q.1 = 1 := by
      rw [← mapMatrixFrobShift_mul, Units.inv_mul, mapMatrixFrobShift_one]
    rw [matrixPhiNormAux_succ, ih, semilinearConj_def, mapMatrixFrobShift_mul,
      mapMatrixFrobShift_mul, Function.iterate_succ_apply']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mapMatrixFrobShift Q⁻¹.1), hs, Matrix.one_mul,
      ← Matrix.mul_assoc P, ← matrixPhiNormAux_succ]

/-- Semilinear conjugation conjugates `matrixPhiNorm`. -/
theorem matrixPhiNorm_semilinearConj (Q : MatNˣ) (P : MatN) :
    matrixPhiNorm (semilinearConj Q P) = Q.1 * matrixPhiNorm P * Q⁻¹.1 := by
  rw [matrixPhiNorm_def, matrixPhiNormAux_semilinearConj, mapMatrixFrobShift_iterate_f]; rfl

@[simp, grind =] theorem matrixPhiNorm_one : matrixPhiNorm (1 : MatN) = 1 :=
  Nat.rec (motive := fun k ↦ matrixPhiNormAux k (1 : MatN) = 1) rfl (fun _ ih ↦ by simp [ih]) f
end

section
variable [CommRing E]
@[simp, grind =] theorem det_evalCoordMatrix (M : MatN) (i : Fin f) :
    (evalCoordMatrix M i).det = M.det i := ((Pi.evalRingHom (fun _ : Fin f ↦ E) i).map_det M).symm

@[simp, grind =] theorem det_mapMatrixFrobShift (M : MatN) :
    (mapMatrixFrobShift M).det = frobShift M.det :=
  ((frobShiftRingEquiv f E).toRingHom.map_det M).symm

theorem mapMatrixFrobShift_inv {Q : MatN} (hQ : IsUnit Q.det) :
    (mapMatrixFrobShift Q)⁻¹ = mapMatrixFrobShift Q⁻¹ := Matrix.inv_eq_right_inv <| by
  rw [← mapMatrixFrobShift_mul, Matrix.mul_nonsing_inv Q hQ, mapMatrixFrobShift_one]

/-- Over a field `F`, a matrix over `Fin f → F` is a unit iff each coordinate `det` is nonzero. -/
theorem isUnit_matrix_iff_forall_det_ne_zero {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) (Fin f → F)) :
    IsUnit M ↔ ∀ i : Fin f, (evalCoordMatrix M i).det ≠ 0 :=
  (isUnit_matrix_iff_forall_evalCoordMatrix M).trans <| forall_congr' fun _ ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
end

section
variable [CommSemiring E]
private lemma matrixPhiNormAux_diagMat2 (a d : Fin f → E) (k : ℕ) :
    matrixPhiNormAux k (diagMat2 a d) = diagMat2 (∏ j ∈ Finset.range k, frobShift^[j] a)
      (∏ j ∈ Finset.range k, frobShift^[j] d) := by
  induction k with
  | zero => simp
  | succ k ih => rw [matrixPhiNormAux_succ_right, ih, show mapMatrixFrobShift^[k] (diagMat2 a d) =
      diagMat2 (frobShift^[k] a) (frobShift^[k] d) by m2ext,
      diagMat2_mul, Finset.prod_range_succ, Finset.prod_range_succ]

/-- The twisted Frobenius norm of `diagMat2 a d` is diagonal with entries `phiNorm a, phiNorm d`. -/
@[simp, grind =] theorem matrixPhiNorm_diagMat2 (a d : Fin f → E) :
    matrixPhiNorm (diagMat2 a d) = diagMat2 (constVec f (phiNorm a)) (constVec f (phiNorm d)) := by
  rw [matrixPhiNorm_def, matrixPhiNormAux_diagMat2,
    ← Fin.prod_univ_eq_prod_range (fun k ↦ frobShift^[k] a) f,
    ← Fin.prod_univ_eq_prod_range (fun k ↦ frobShift^[k] d) f,
    prod_frobShift_iterate_eq_constVec_phiNorm, prod_frobShift_iterate_eq_constVec_phiNorm]

private lemma matrixPhiNormAux_lowerTriMat2_const (α : E) (γ : Fin f → E) (k : ℕ) :
    matrixPhiNormAux k (lowerTriMat2 (constVec f α) γ (constVec f α)) =
      lowerTriMat2 (constVec f (α ^ k)) (if k = 0 then 0 else
        constVec f (α ^ (k - 1)) * ∑ j ∈ Finset.range k, frobShift^[j] γ) (constVec f (α ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [matrixPhiNormAux_succ_right, ih, show mapMatrixFrobShift^[k] (lowerTriMat2 (constVec f α)
        γ (constVec f α)) = lowerTriMat2 (constVec f α) (frobShift^[k] γ) (constVec f α) by m2ext,
      lowerTriMat2_mul]
    rcases k with _ | k
    · congr 1 <;> ext i <;> simp
    · congr 1; · ext i; simp [pow_succ]
      · ext i; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Pi.add_apply, Pi.mul_apply, constVec_apply, Finset.sum_apply,
          Finset.sum_range_succ, pow_succ]; ring
      · ext i; simp [pow_succ]

/-- Twisted Frobenius norm of `lowerTriMat2 (constVec f α) γ (constVec f α)` for `0 < f`. -/
theorem matrixPhiNorm_lowerTriMat2_const (hf : 0 < f) (α : E) (γ : Fin f → E) :
    matrixPhiNorm (lowerTriMat2 (constVec f α) γ (constVec f α)) = lowerTriMat2
      (constVec f (α ^ f)) (constVec f (α ^ (f - 1) * phiTrace γ)) (constVec f (α ^ f)) := by
  rw [matrixPhiNorm_def, matrixPhiNormAux_lowerTriMat2_const, ite_eq_right hf.ne',
    ← Fin.sum_univ_eq_sum_range (fun k ↦ frobShift^[k] γ) f,
    sum_frobShift_iterate_eq_constVec_phiTrace, constVec_mul]

/-- Specialization to `γ = constVec f 1`: lower-left entry is `(f : E) * α ^ (f - 1)`. -/
theorem matrixPhiNorm_lowerTriMat2_const_one (hf : 0 < f) (α : E) :
    matrixPhiNorm (lowerTriMat2 (constVec f α) (constVec f 1) (constVec f α)) = lowerTriMat2
      (constVec f (α ^ f)) (constVec f ((f : E) * α ^ (f - 1))) (constVec f (α ^ f)) := by
  rw [matrixPhiNorm_lowerTriMat2_const hf, phiTrace_constVec_eq_natCast_mul, mul_one, mul_comm]

theorem phiTrace_basisIdemp (i₀ : Fin f) : phiTrace (basisIdemp i₀ : Fin f → E) = 1 := by
  simp [phiTrace_def, basisIdemp_apply]

/-- Specialization to `γ = basisIdemp ⟨0, hf⟩`: lower-left entry is `α ^ (f - 1)`. -/
theorem matrixPhiNorm_lowerTriMat2_basisIdemp (hf : 0 < f) (α : E) :
    matrixPhiNorm (lowerTriMat2 (constVec f α) (basisIdemp ⟨0, hf⟩) (constVec f α)) =
      lowerTriMat2 (constVec f (α ^ f)) (constVec f (α ^ (f - 1))) (constVec f (α ^ f)) := by
  rw [matrixPhiNorm_lowerTriMat2_const hf, phiTrace_basisIdemp, mul_one]
end
end MatrixFrobNorm

end PadicHodge
