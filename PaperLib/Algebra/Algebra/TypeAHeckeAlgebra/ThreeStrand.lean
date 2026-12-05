/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.TemperleyLieb.MatrixModel
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.TemperleyLieb
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Eigenline
import TauCeti.GroupTheory.Perm.Poincare

/-!
# Three-Strand Matrix Model and Full Artin–Wedderburn Structure

This module constructs the standard `2 × 2` matrix model of `TauCeti.TypeAHeckeAlgebra R q 3` over
a commutative ring `R` and unit `q : Rˣ`, proves its Temperley–Lieb factorization, the sharp onset
of noncommutativity (`(∀ x y, x * y = y * x) ↔ n ≤ 2` for nontrivial `R`), the `6`-monomial Coxeter
basis identity, and the Artin–Wedderburn decomposition `TypeAHeckeAlgebra R q 3 ≃ₐ[R]
R × R × Matrix (Fin 2) (Fin 2) R` with field semisimplicity criterion.

## Main declarations

* `PaperLib.TypeAHeckeAlgebra.stdMatrixZero`, `PaperLib.TypeAHeckeAlgebra.stdMatrixOne`,
  `PaperLib.TypeAHeckeAlgebra.threeStrandStdRep`: standard `2 × 2` Hecke matrices and `3`-strand
  matrix representation.
* `PaperLib.TypeAHeckeAlgebra.threeStrandRep_comp_toTemperleyLieb`,
  `PaperLib.TypeAHeckeAlgebra.threeStrandStdRep_jonesRelator`,
  `PaperLib.TypeAHeckeAlgebra.forall_mul_comm_iff_le_two`,
  `PaperLib.TypeAHeckeAlgebra.coxeterMonomialsThree`,
  `PaperLib.TypeAHeckeAlgebra.coxeterMonomialsThree_eq_range_Tw`: Temperley–Lieb quotient
  factorization, sharp commutativity characterization, and `6`-monomial Coxeter basis set.
* `PaperLib.TypeAHeckeAlgebra.poincareDiscriminantThree`,
  `PaperLib.TypeAHeckeAlgebra.wedderburnHomThree`, `PaperLib.TypeAHeckeAlgebra.rowSymmetrizerThree`,
  `PaperLib.TypeAHeckeAlgebra.colSymmetrizerThree`, `PaperLib.TypeAHeckeAlgebra.wedderburnInvThree`,
  `PaperLib.TypeAHeckeAlgebra.wedderburnHomThree_bijective_tfae`,
  `PaperLib.TypeAHeckeAlgebra.wedderburnAlgEquivThree`,
  `PaperLib.TypeAHeckeAlgebra.isSemisimpleRing_three_iff`: Poincaré discriminant, canonical
  Artin–Wedderburn isomorphism, symmetrizers, explicit inverse, and field semisimplicity.
-/

public section

namespace PaperLib

namespace TypeAHeckeAlgebra

open TauCeti TauCeti.TypeAHeckeAlgebra

/-! ### 1. Standard two-by-two Hecke matrices and three-strand representation -/

section StdMatrices

variable {R : Type*} [CommRing R]

/-- First standard `2 × 2` Hecke generator matrix `[[q, 1], [0, -q⁻¹]]`. -/
def stdMatrixZero (q : Rˣ) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun
  | ⟨0, _⟩, ⟨0, _⟩ => (q : R) | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => -(↑q⁻¹ : R)

/-- Defining formula for `PaperLib.TypeAHeckeAlgebra.stdMatrixZero`. -/
theorem stdMatrixZero_def (q : Rˣ) : stdMatrixZero q = Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => (q : R) | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => -(↑q⁻¹ : R) := by rfl

/-- The `(0, 0)`-entry of `stdMatrixZero q` is `q`. -/
@[simp, grind =] theorem stdMatrixZero_apply_zero_zero (q : Rˣ) :
    stdMatrixZero q 0 0 = q := by rfl

/-- The `(0, 1)`-entry of `stdMatrixZero q` is `1`. -/
@[simp, grind =] theorem stdMatrixZero_apply_zero_one (q : Rˣ) :
    stdMatrixZero q 0 1 = 1 := by rfl

/-- The `(1, 0)`-entry of `stdMatrixZero q` is `0`. -/
@[simp, grind =] theorem stdMatrixZero_apply_one_zero (q : Rˣ) :
    stdMatrixZero q 1 0 = 0 := by rfl

/-- The `(1, 1)`-entry of `stdMatrixZero q` is `-q⁻¹`. -/
@[simp, grind =] theorem stdMatrixZero_apply_one_one (q : Rˣ) :
    stdMatrixZero q 1 1 = -(↑q⁻¹ : R) := by rfl

/-- Second standard `2 × 2` Hecke generator matrix `[[-q⁻¹, 0], [1, q]]`. -/
def stdMatrixOne (q : Rˣ) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun
  | ⟨0, _⟩, ⟨0, _⟩ => -(↑q⁻¹ : R) | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => (q : R)

/-- Defining formula for `PaperLib.TypeAHeckeAlgebra.stdMatrixOne`. -/
theorem stdMatrixOne_def (q : Rˣ) : stdMatrixOne q = Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => -(↑q⁻¹ : R) | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => (q : R) := by rfl

/-- The `(0, 0)`-entry of `stdMatrixOne q` is `-q⁻¹`. -/
@[simp, grind =] theorem stdMatrixOne_apply_zero_zero (q : Rˣ) :
    stdMatrixOne q 0 0 = -(↑q⁻¹ : R) := by rfl

/-- The `(0, 1)`-entry of `stdMatrixOne q` is `0`. -/
@[simp, grind =] theorem stdMatrixOne_apply_zero_one (q : Rˣ) :
    stdMatrixOne q 0 1 = 0 := by rfl

/-- The `(1, 0)`-entry of `stdMatrixOne q` is `1`. -/
@[simp, grind =] theorem stdMatrixOne_apply_one_zero (q : Rˣ) :
    stdMatrixOne q 1 0 = 1 := by rfl

/-- The `(1, 1)`-entry of `stdMatrixOne q` is `q`. -/
@[simp, grind =] theorem stdMatrixOne_apply_one_one (q : Rˣ) :
    stdMatrixOne q 1 1 = q := by rfl

/-- Shift identity relating `stdMatrixZero q` to `TemperleyLieb.stdMatrixLeft ((q : R) + ↑q⁻¹)`. -/
theorem stdMatrixZero_eq_stdMatrixLeft_sub (q : Rˣ) :
    stdMatrixZero q = TemperleyLieb.stdMatrixLeft ((q : R) + ↑q⁻¹) - (↑q⁻¹ : R) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- Shift identity relating `stdMatrixOne q` to `TemperleyLieb.stdMatrixRight ((q : R) + ↑q⁻¹)`. -/
theorem stdMatrixOne_eq_stdMatrixRight_sub (q : Rˣ) :
    stdMatrixOne q = TemperleyLieb.stdMatrixRight ((q : R) + ↑q⁻¹) - (↑q⁻¹ : R) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- Quadratic Hecke relation for `stdMatrixZero q`. -/
@[simp, grind =] theorem stdMatrixZero_mul_self (q : Rˣ) :
    stdMatrixZero q * stdMatrixZero q = ((q : R) - ↑q⁻¹) • stdMatrixZero q + 1 := by
  have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq, h01, h10, smul_eq_mul,
      stdMatrixZero_apply_zero_zero, stdMatrixZero_apply_zero_one,
      stdMatrixZero_apply_one_zero, stdMatrixZero_apply_one_one]
  · linear_combination q.mul_inv
  · ring
  · ring
  · linear_combination q.mul_inv

/-- Quadratic Hecke relation for `stdMatrixOne q`. -/
@[simp, grind =] theorem stdMatrixOne_mul_self (q : Rˣ) :
    stdMatrixOne q * stdMatrixOne q = ((q : R) - ↑q⁻¹) • stdMatrixOne q + 1 := by
  have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq, h01, h10, smul_eq_mul,
      stdMatrixOne_apply_zero_zero, stdMatrixOne_apply_zero_one,
      stdMatrixOne_apply_one_zero, stdMatrixOne_apply_one_one]
  · linear_combination q.mul_inv
  · ring
  · ring
  · linear_combination q.mul_inv

/-- Artin braid relation between `stdMatrixZero q` and `stdMatrixOne q`. -/
theorem stdMatrixZero_braid (q : Rˣ) :
    stdMatrixZero q * stdMatrixOne q * stdMatrixZero q =
      stdMatrixOne q * stdMatrixZero q * stdMatrixOne q := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      stdMatrixZero_apply_zero_zero, stdMatrixZero_apply_zero_one,
      stdMatrixZero_apply_one_zero, stdMatrixZero_apply_one_one,
      stdMatrixOne_apply_zero_zero, stdMatrixOne_apply_zero_one,
      stdMatrixOne_apply_one_zero, stdMatrixOne_apply_one_one]
  · linear_combination -((q : R) + ↑q⁻¹) * q.mul_inv
  · linear_combination -q.mul_inv
  · linear_combination q.mul_inv
  · linear_combination ((q : R) + ↑q⁻¹) * q.mul_inv

/-- Standard `2 × 2` matrix representation of `TypeAHeckeAlgebra R q 3`. -/
def threeStrandStdRep (q : Rˣ) : TypeAHeckeAlgebra R q 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  lift (fun i : Fin (3 - 1) ↦ match i with | ⟨0, _⟩ => stdMatrixZero q | ⟨1, _⟩ => stdMatrixOne q)
    (fun i ↦ by fin_cases i; exacts [stdMatrixZero_mul_self q, stdMatrixOne_mul_self q])
    (fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij; exact stdMatrixZero_braid q)
    (fun {i j} hij ↦ by omega)

/-- Defining formula for `PaperLib.TypeAHeckeAlgebra.threeStrandStdRep` via `lift`. -/
theorem threeStrandStdRep_def (q : Rˣ) : threeStrandStdRep q =
    lift (fun i : Fin (3 - 1) ↦ match i with | ⟨0, _⟩ => stdMatrixZero q | ⟨1, _⟩ => stdMatrixOne q)
      (fun i ↦ by fin_cases i; exacts [stdMatrixZero_mul_self q, stdMatrixOne_mul_self q])
      (fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij; exact stdMatrixZero_braid q)
      (fun {i j} hij ↦ by omega) := by rfl

/-- `threeStrandStdRep q` maps the first generator `T q 0` to `stdMatrixZero q`. -/
@[simp, grind =] theorem threeStrandStdRep_T_zero (q : Rˣ) :
    threeStrandStdRep q (T q 0) = stdMatrixZero q := by rw [threeStrandStdRep_def, lift_T]; rfl

/-- `threeStrandStdRep q` maps the second generator `T q 1` to `stdMatrixOne q`. -/
@[simp, grind =] theorem threeStrandStdRep_T_one (q : Rˣ) :
    threeStrandStdRep q (T q 1) = stdMatrixOne q := by rw [threeStrandStdRep_def, lift_T]; rfl

/-- Uniqueness of `threeStrandStdRep q` from its values on `T q 0` and `T q 1`. -/
theorem threeStrandStdRep_unique (q : Rˣ)
    {F : TypeAHeckeAlgebra R q 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R}
    (h0 : F (T q 0) = stdMatrixZero q) (h1 : F (T q 1) = stdMatrixOne q) :
    F = threeStrandStdRep q := by
  apply hom_ext; intro i; fin_cases i
  · simpa only [Fin.zero_eta, threeStrandStdRep_T_zero] using h0
  · simpa only [Fin.mk_one, threeStrandStdRep_T_one] using h1

/-- The trace of `stdMatrixZero q` is `(q : R) - ↑q⁻¹`. -/
@[simp, grind =] theorem trace_stdMatrixZero (q : Rˣ) :
    (stdMatrixZero q).trace = (q : R) - ↑q⁻¹ := by
  rw [Matrix.trace_fin_two, stdMatrixZero_apply_zero_zero, stdMatrixZero_apply_one_one,
    sub_eq_add_neg]

/-- The trace of `stdMatrixOne q` is `(q : R) - ↑q⁻¹`. -/
@[simp, grind =] theorem trace_stdMatrixOne (q : Rˣ) :
    (stdMatrixOne q).trace = (q : R) - ↑q⁻¹ := by
  rw [Matrix.trace_fin_two, stdMatrixOne_apply_zero_zero, stdMatrixOne_apply_one_one]; ring

/-- The determinant of `stdMatrixZero q` is `-1`. -/
@[simp, grind =] theorem det_stdMatrixZero (q : Rˣ) : (stdMatrixZero q).det = -1 := by
  rw [Matrix.det_fin_two]; simp only [stdMatrixZero_apply_zero_zero, stdMatrixZero_apply_zero_one,
    stdMatrixZero_apply_one_zero, stdMatrixZero_apply_one_one]; linear_combination -q.mul_inv

/-- The determinant of `stdMatrixOne q` is `-1`. -/
@[simp, grind =] theorem det_stdMatrixOne (q : Rˣ) : (stdMatrixOne q).det = -1 := by
  rw [Matrix.det_fin_two]; simp only [stdMatrixOne_apply_zero_zero, stdMatrixOne_apply_zero_one,
    stdMatrixOne_apply_one_zero, stdMatrixOne_apply_one_one]; linear_combination -q.mul_inv

/-- Conjugating `stdMatrixZero q` by `TemperleyLieb.stdMatrixSwap R` yields `stdMatrixOne q`. -/
@[simp, grind =] theorem stdMatrixSwap_mul_stdMatrixZero_mul_stdMatrixSwap (q : Rˣ) :
    TemperleyLieb.stdMatrixSwap R * stdMatrixZero q * TemperleyLieb.stdMatrixSwap R =
      stdMatrixOne q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating `stdMatrixOne q` by `TemperleyLieb.stdMatrixSwap R` yields `stdMatrixZero q`. -/
@[simp, grind =] theorem stdMatrixSwap_mul_stdMatrixOne_mul_stdMatrixSwap (q : Rˣ) :
    TemperleyLieb.stdMatrixSwap R * stdMatrixOne q * TemperleyLieb.stdMatrixSwap R =
      stdMatrixZero q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `2 × 2` product `stdMatrixZero q * stdMatrixOne q = [[0, q], [-q⁻¹, -1]]`. -/
theorem stdMatrixZero_mul_stdMatrixOne (q : Rˣ) :
    stdMatrixZero q * stdMatrixOne q = Matrix.of fun
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => (q : R)
      | ⟨1, _⟩, ⟨0, _⟩ => -(↑q⁻¹ : R) | ⟨1, _⟩, ⟨1, _⟩ => -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      stdMatrixZero_apply_zero_zero, stdMatrixZero_apply_zero_one,
      stdMatrixZero_apply_one_zero, stdMatrixZero_apply_one_one,
      stdMatrixOne_apply_zero_zero, stdMatrixOne_apply_zero_one,
      stdMatrixOne_apply_one_zero, stdMatrixOne_apply_one_one]
  · linear_combination -q.mul_inv
  · ring
  · ring
  · linear_combination -q.mul_inv

/-- Explicit `2 × 2` product `stdMatrixOne q * stdMatrixZero q = [[-1, -q⁻¹], [q, 0]]`. -/
theorem stdMatrixOne_mul_stdMatrixZero (q : Rˣ) :
    stdMatrixOne q * stdMatrixZero q = Matrix.of fun
      | ⟨0, _⟩, ⟨0, _⟩ => -1 | ⟨0, _⟩, ⟨1, _⟩ => -(↑q⁻¹ : R)
      | ⟨1, _⟩, ⟨0, _⟩ => (q : R) | ⟨1, _⟩, ⟨1, _⟩ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      stdMatrixZero_apply_zero_zero, stdMatrixZero_apply_zero_one,
      stdMatrixZero_apply_one_zero, stdMatrixZero_apply_one_one,
      stdMatrixOne_apply_zero_zero, stdMatrixOne_apply_zero_one,
      stdMatrixOne_apply_one_zero, stdMatrixOne_apply_one_one]
  · linear_combination -q.mul_inv
  · ring
  · ring
  · linear_combination -q.mul_inv

/-- The standard `3`-strand Hecke representation factors through Jones's Temperley–Lieb quotient
`toTemperleyLieb 3 hδ` at loop value `δ = (q : R) + ↑q⁻¹`. -/
theorem threeStrandRep_comp_toTemperleyLieb {q : Rˣ} {δ : R} (hδ : δ = (q : R) + ↑q⁻¹) :
    (TemperleyLieb.threeStrandRep δ).comp (toTemperleyLieb 3 hδ) = threeStrandStdRep q := by
  apply threeStrandStdRep_unique
  · rw [AlgHom.comp_apply, toTemperleyLieb_T, map_sub, TemperleyLieb.threeStrandRep_e_zero,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hδ, stdMatrixZero_eq_stdMatrixLeft_sub]
  · rw [AlgHom.comp_apply, toTemperleyLieb_T, map_sub, TemperleyLieb.threeStrandRep_e_one,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hδ, stdMatrixOne_eq_stdMatrixRight_sub]

/-- Pointwise Temperley–Lieb quotient factorization of `threeStrandStdRep q`. -/
@[simp, grind =] theorem threeStrandRep_toTemperleyLieb {q : Rˣ} {δ : R} (hδ : δ = (q : R) + ↑q⁻¹)
    (x : TypeAHeckeAlgebra R q 3) :
    TemperleyLieb.threeStrandRep δ (toTemperleyLieb 3 hδ x) = threeStrandStdRep q x :=
  DFunLike.congr_fun (threeStrandRep_comp_toTemperleyLieb hδ) x

/-- `threeStrandStdRep q` annihilates Jones's relator `jonesRelator q 0 1`. -/
@[simp, grind =] theorem threeStrandStdRep_jonesRelator (q : Rˣ) :
    threeStrandStdRep q (jonesRelator (R := R) (n := 3) q 0 1) = 0 := by
  rw [← threeStrandRep_toTemperleyLieb (δ := (q : R) + ↑q⁻¹) rfl,
    toTemperleyLieb_jonesRelator rfl (Or.inl rfl), map_zero]

end StdMatrices

/-! ### 2. Exact onset of noncommutativity and six Coxeter reduced-word monomials -/

section NoncommutativityAndSpanning

variable {R : Type*} [CommRing R]

/-- Over any nontrivial commutative ring `R`, `T q 0 ≠ T q 1` in `TypeAHeckeAlgebra R q 3`. -/
theorem T_zero_ne_T_one_three [Nontrivial R] (q : Rˣ) :
    T (R := R) (n := 3) q 0 ≠ T q 1 := by
  intro h; have h01 := congrArg (fun x ↦ threeStrandStdRep q x 0 1) h; simp at h01

/-- Over any nontrivial commutative ring `R`, `T q 0` and `T q 1` do not commute in
`TypeAHeckeAlgebra R q 3`. -/
theorem T_zero_mul_T_one_ne_comm_three [Nontrivial R] (q : Rˣ) :
    T (R := R) (n := 3) q 0 * T q 1 ≠ T q 1 * T q 0 := by
  intro h; have h00 := congrArg (fun x ↦ threeStrandStdRep q x 0 0) h
  simp [stdMatrixZero_mul_stdMatrixOne, stdMatrixOne_mul_stdMatrixZero] at h00

/-- Over any nontrivial commutative ring `R` and `n ≥ 3`, `TypeAHeckeAlgebra R q n` contains a
pair of noncommuting elements. -/
theorem exists_mul_ne_mul_of_three_le [Nontrivial R] (q : Rˣ) {n : ℕ} (hn : 3 ≤ n) :
    ∃ x y : TypeAHeckeAlgebra R q n, x * y ≠ y * x := by
  refine ⟨T q ⟨0, by omega⟩, T q ⟨1, by omega⟩,
    fun h ↦ T_zero_mul_T_one_ne_comm_three (R := R) q ?_⟩
  apply toInfinite_injective R q 3
  simpa only [map_mul, toInfinite_T, Fin.val_zero, Fin.val_one] using congrArg (toInfinite R q n) h

/-- Over any nontrivial commutative ring `R`, `TypeAHeckeAlgebra R q n` is commutative if and only
if `n ≤ 2`. -/
@[simp] theorem forall_mul_comm_iff_le_two [Nontrivial R] (q : Rˣ) (n : ℕ) :
    (∀ x y : TypeAHeckeAlgebra R q n, x * y = y * x) ↔ n ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ mul_comm_of_le_two hn⟩
  by_contra hgt
  obtain ⟨x, y, hne⟩ := exists_mul_ne_mul_of_three_le (R := R) q (by omega : 3 ≤ n)
  exact hne (h x y)

/-- Six Coxeter reduced-word monomials in `TypeAHeckeAlgebra R q 3`. -/
def coxeterMonomialsThree (q : Rˣ) : Set (TypeAHeckeAlgebra R q 3) :=
  {1, T q 0, T q 1, T q 0 * T q 1, T q 1 * T q 0, T q 0 * T q 1 * T q 0}

/-- Defining formula for `PaperLib.TypeAHeckeAlgebra.coxeterMonomialsThree`. -/
theorem coxeterMonomialsThree_def (q : Rˣ) : coxeterMonomialsThree (R := R) q =
    {1, T q 0, T q 1, T q 0 * T q 1, T q 1 * T q 0, T q 0 * T q 1 * T q 0} := by rfl

private def permThreeWords : List (List (Fin (3 - 1))) := [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]]

private theorem transposition_three_zero :
    BraidGroup.transposition (0 : Fin (3 - 1)) = Equiv.swap (0 : Fin 3) 1 := by
  rw [BraidGroup.transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)

private theorem transposition_three_one :
    BraidGroup.transposition (1 : Fin (3 - 1)) = Equiv.swap (1 : Fin 3) 2 := by
  rw [BraidGroup.transposition_eq_swap]; congr 1 <;> exact Fin.ext (by simp)

private theorem isReduced_permThreeWords :
    ∀ ω ∈ permThreeWords, (permCoxeterSystem 3).IsReduced ω := by
  rintro ω hω
  rw [CoxeterSystem.IsReduced, permCoxeterSystem_length_eq_card_inversion,
    permCoxeterSystem_wordProd]
  simp only [permThreeWords, List.mem_cons, List.not_mem_nil, or_false] at hω
  rcases hω with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_nil, List.map_cons, List.prod_nil, List.prod_cons, mul_one,
      transposition_three_zero, transposition_three_one] <;> decide

private theorem nodup_map_wordProd_permThreeWords :
    (permThreeWords.map (permCoxeterSystem 3).wordProd).Nodup := by
  have heq : permThreeWords.map (permCoxeterSystem 3).wordProd =
      [1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1)] := by
    simp only [permThreeWords, List.map_cons, List.map_nil, permCoxeterSystem_wordProd,
      List.prod_nil, List.prod_cons, mul_one, transposition_three_zero, transposition_three_one]
  rw [heq]; decide

private theorem univ_eq_toFinset_permThreeWords :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      (permThreeWords.map (permCoxeterSystem 3).wordProd).toFinset := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [List.toFinset_card_of_nodup nodup_map_wordProd_permThreeWords, List.length_map,
    Fintype.card_perm, Fintype.card_fin]; rfl

private theorem sum_univ_perm_three {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    (∑ σ : Equiv.Perm (Fin 3), f σ) =
      (permThreeWords.map fun ω ↦ f ((permCoxeterSystem 3).wordProd ω)).sum := by
  rw [univ_eq_toFinset_permThreeWords,
    List.sum_toFinset f nodup_map_wordProd_permThreeWords, List.map_map]; rfl

/-- The six Coxeter reduced-word monomials `coxeterMonomialsThree q` coincide with the six
Iwahori–Matsumoto basis elements `Set.range (Tw q (permCoxeterSystem 3))`. -/
theorem coxeterMonomialsThree_eq_range_Tw (q : Rˣ) :
    coxeterMonomialsThree (R := R) q = Set.range (Tw q (permCoxeterSystem 3)) := by
  ext x
  simp only [coxeterMonomialsThree_def, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, Tw_one (permCoxeterSystem 3)⟩
    · exact ⟨(permCoxeterSystem 3).simple 0, Tw_simple (permCoxeterSystem 3) 0⟩
    · exact ⟨(permCoxeterSystem 3).simple 1, Tw_simple (permCoxeterSystem 3) 1⟩
    · exact ⟨(permCoxeterSystem 3).wordProd [0, 1], by
        simpa using Tw_wordProd (permCoxeterSystem 3)
          (isReduced_permThreeWords [0, 1] (by simp [permThreeWords]))⟩
    · exact ⟨(permCoxeterSystem 3).wordProd [1, 0], by
        simpa using Tw_wordProd (permCoxeterSystem 3)
          (isReduced_permThreeWords [1, 0] (by simp [permThreeWords]))⟩
    · exact ⟨(permCoxeterSystem 3).wordProd [0, 1, 0], by
        simpa [mul_assoc] using Tw_wordProd (permCoxeterSystem 3)
          (isReduced_permThreeWords [0, 1, 0] (by simp [permThreeWords]))⟩
  · rintro ⟨σ, rfl⟩
    have hmem : σ ∈ permThreeWords.map (permCoxeterSystem 3).wordProd := by
      rw [← List.mem_toFinset, ← univ_eq_toFinset_permThreeWords]; exact Finset.mem_univ σ
    obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hmem
    have hTw := Tw_wordProd (R := R) (q := q) (permCoxeterSystem 3) (isReduced_permThreeWords ω hω)
    simp only [permThreeWords, List.mem_cons, List.not_mem_nil, or_false] at hω
    rcases hω with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simpa using hTw))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hTw)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hTw))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hTw)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [mul_assoc] using hTw)))))

/-- The six Coxeter reduced-word monomials `coxeterMonomialsThree q` span
`TypeAHeckeAlgebra R q 3` as an `R`-module. -/
theorem span_coxeterMonomialsThree (q : Rˣ) :
    Submodule.span R (coxeterMonomialsThree (R := R) q) = ⊤ := by
  rw [coxeterMonomialsThree_eq_range_Tw, span_range_Tw]

end NoncommutativityAndSpanning

/-! ### 3. Full three-strand Artin–Wedderburn decomposition and semisimplicity -/

section WedderburnThree

variable {R : Type*} [CommRing R]

/-- Three-strand Poincaré discriminant scalar `Δ_3(q) = (q + q⁻¹) * ((q + q⁻¹) ^ 2 - 1)` in `R`. -/
def poincareDiscriminantThree (q : Rˣ) : R := ((q : R) + ↑q⁻¹) * (((q : R) + ↑q⁻¹) ^ 2 - 1)

/-- Definitional unfolding of `poincareDiscriminantThree`. -/
theorem poincareDiscriminantThree_def (q : Rˣ) :
    poincareDiscriminantThree q = ((q : R) + ↑q⁻¹) * (((q : R) + ↑q⁻¹) ^ 2 - 1) := by rfl

/-- Expanded symmetric Laurent form `poincareDiscriminantThree q =
(q + q⁻¹) * (q ^ 2 + 1 + (q⁻¹) ^ 2)`. -/
theorem poincareDiscriminantThree_eq (q : Rˣ) :
    poincareDiscriminantThree q = ((q : R) + ↑q⁻¹) * ((q : R) ^ 2 + 1 + (↑q⁻¹ : R) ^ 2) := by
  rw [poincareDiscriminantThree_def]; linear_combination 2 * ((q : R) + ↑q⁻¹) * q.mul_inv

/-- Polynomial factorization `(q : R) ^ 3 * poincareDiscriminantThree q =
(1 + q ^ 2) * (1 + q ^ 2 + q ^ 4)`. -/
theorem cube_mul_poincareDiscriminantThree (q : Rˣ) :
    (q : R) ^ 3 * poincareDiscriminantThree q =
      (1 + (q : R) ^ 2) * (1 + (q : R) ^ 2 + (q : R) ^ 4) := by
  rw [poincareDiscriminantThree_eq]
  have h1 : (q : R) * ((q : R) + ↑q⁻¹) = 1 + (q : R) ^ 2 := by linear_combination q.mul_inv
  have h2 : (q : R) ^ 2 * ((q : R) ^ 2 + 1 + (↑q⁻¹ : R) ^ 2) = 1 + (q : R) ^ 2 + (q : R) ^ 4 := by
    linear_combination (1 + (q : R) * ↑q⁻¹) * q.mul_inv
  calc (q : R) ^ 3 * (((q : R) + ↑q⁻¹) * ((q : R) ^ 2 + 1 + (↑q⁻¹ : R) ^ 2))
      = ((q : R) * ((q : R) + ↑q⁻¹)) * ((q : R) ^ 2 * ((q : R) ^ 2 + 1 + (↑q⁻¹ : R) ^ 2)) := by
        ring
    _ = (1 + (q : R) ^ 2) * (1 + (q : R) ^ 2 + (q : R) ^ 4) := by rw [h1, h2]

/-- Evaluation of the symmetric-group Poincaré sum `∑ σ : Equiv.Perm (Fin 3), q ^ (2 * ℓ(σ))` as
`(1 + q ^ 2) * (1 + q ^ 2 + q ^ 4)`. -/
theorem sum_pow_permCoxeterSystem_three_eq (q : Rˣ) :
    (∑ σ : Equiv.Perm (Fin 3), (q : R) ^ (2 * (permCoxeterSystem 3).length σ)) =
      (1 + (q : R) ^ 2) * (1 + (q : R) ^ 2 + (q : R) ^ 4) := by
  have h := sum_pow_permCoxeterSystem_length ((q : R) ^ 2) 3
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  have lhs_eq : (∑ σ : Equiv.Perm (Fin 3), (q : R) ^ (2 * (permCoxeterSystem 3).length σ)) =
      ∑ σ : Equiv.Perm (Fin 3), ((q : R) ^ 2) ^ (permCoxeterSystem 3).length σ :=
    Finset.sum_congr rfl fun σ _ ↦ pow_mul (q : R) 2 ((permCoxeterSystem 3).length σ)
  rw [lhs_eq, h, hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- `(1 + q ^ 2) * (1 + q ^ 2 + q ^ 4)` is a unit in `R` iff `poincareDiscriminantThree q` is a
unit in `R`. -/
theorem isUnit_poly_three_iff_isUnit_poincareDiscriminantThree (q : Rˣ) :
    IsUnit ((1 + (q : R) ^ 2) * (1 + (q : R) ^ 2 + (q : R) ^ 4)) ↔
      IsUnit (poincareDiscriminantThree q) := by
  rw [← cube_mul_poincareDiscriminantThree, IsUnit.mul_iff]
  exact ⟨And.right, fun h ↦ ⟨q.isUnit.pow 3, h⟩⟩

/-- Canonical three-strand Artin–Wedderburn `R`-algebra homomorphism
`TypeAHeckeAlgebra R q 3 →ₐ[R] R × R × Matrix (Fin 2) (Fin 2) R`. -/
def wedderburnHomThree (q : Rˣ) :
    TypeAHeckeAlgebra R q 3 →ₐ[R] R × R × Matrix (Fin 2) (Fin 2) R :=
  ((InfiniteTypeAHeckeAlgebra.indexCharacter R q).comp (toInfinite R q 3)).prod
    (((InfiniteTypeAHeckeAlgebra.signCharacter R q).comp (toInfinite R q 3)).prod
      (threeStrandStdRep q))

/-- Definitional unfolding of `PaperLib.TypeAHeckeAlgebra.wedderburnHomThree`. -/
theorem wedderburnHomThree_def (q : Rˣ) : wedderburnHomThree q =
    ((InfiniteTypeAHeckeAlgebra.indexCharacter R q).comp (toInfinite R q 3)).prod
      (((InfiniteTypeAHeckeAlgebra.signCharacter R q).comp (toInfinite R q 3)).prod
        (threeStrandStdRep q)) := by rfl

/-- Pointwise evaluation of `wedderburnHomThree q x`. -/
theorem wedderburnHomThree_apply (q : Rˣ) (x : TypeAHeckeAlgebra R q 3) :
    wedderburnHomThree q x =
      (InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q 3 x),
        InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q 3 x),
        threeStrandStdRep q x) := by rfl

/-- First projection of `wedderburnHomThree q x` is the index character on `toInfinite R q 3 x`. -/
@[simp, grind =] theorem wedderburnHomThree_fst (q : Rˣ) (x : TypeAHeckeAlgebra R q 3) :
    (wedderburnHomThree q x).1 =
      InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q 3 x) := by rfl

/-- Second projection of `wedderburnHomThree q x` is the sign character on `toInfinite R q 3 x`. -/
@[simp, grind =] theorem wedderburnHomThree_snd_fst (q : Rˣ) (x : TypeAHeckeAlgebra R q 3) :
    (wedderburnHomThree q x).2.1 =
      InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q 3 x) := by rfl

/-- Matrix projection of `wedderburnHomThree q x` is `threeStrandStdRep q x`. -/
@[simp, grind =] theorem wedderburnHomThree_snd_snd (q : Rˣ) (x : TypeAHeckeAlgebra R q 3) :
    (wedderburnHomThree q x).2.2 = threeStrandStdRep q x := by rfl

/-- `wedderburnHomThree q` maps the first generator `T q 0` to `(q, -q⁻¹, stdMatrixZero q)`. -/
@[simp, grind =] theorem wedderburnHomThree_T_zero (q : Rˣ) :
    wedderburnHomThree q (T q 0) = ((q : R), -(↑q⁻¹ : R), stdMatrixZero q) := by
  rw [wedderburnHomThree_apply, toInfinite_T, InfiniteTypeAHeckeAlgebra.indexCharacter_T,
    InfiniteTypeAHeckeAlgebra.signCharacter_T, threeStrandStdRep_T_zero]

/-- `wedderburnHomThree q` maps the second generator `T q 1` to `(q, -q⁻¹, stdMatrixOne q)`. -/
@[simp, grind =] theorem wedderburnHomThree_T_one (q : Rˣ) :
    wedderburnHomThree q (T q 1) = ((q : R), -(↑q⁻¹ : R), stdMatrixOne q) := by
  rw [wedderburnHomThree_apply, toInfinite_T, InfiniteTypeAHeckeAlgebra.indexCharacter_T,
    InfiniteTypeAHeckeAlgebra.signCharacter_T, threeStrandStdRep_T_one]

/-- Full three-strand row `q`-symmetrizer `C_+ = C_{S_3}(q)` in `TypeAHeckeAlgebra R q 3`. -/
noncomputable def rowSymmetrizerThree (q : Rˣ) : TypeAHeckeAlgebra R q 3 :=
  parabolicEigenSum (permCoxeterSystem 3) Set.univ (q : R)

/-- Definitional unfolding of `rowSymmetrizerThree`. -/
theorem rowSymmetrizerThree_def (q : Rˣ) :
    rowSymmetrizerThree q = parabolicEigenSum (permCoxeterSystem 3) Set.univ (q : R) := by rfl

/-- Full three-strand column `q`-antisymmetrizer `C_- = C_{S_3}(-q⁻¹)` in
`TypeAHeckeAlgebra R q 3`. -/
noncomputable def colSymmetrizerThree (q : Rˣ) : TypeAHeckeAlgebra R q 3 :=
  parabolicEigenSum (permCoxeterSystem 3) Set.univ (-(↑q⁻¹ : R))

/-- Definitional unfolding of `colSymmetrizerThree`. -/
theorem colSymmetrizerThree_def (q : Rˣ) :
    colSymmetrizerThree q = parabolicEigenSum (permCoxeterSystem 3) Set.univ (-(↑q⁻¹ : R)) := by rfl

private theorem parabolicEigenSum_univ_perm_three (q : Rˣ) (a : R) :
    parabolicEigenSum (q := q) (permCoxeterSystem 3) Set.univ a =
      1 + a • T q 0 + a • T q 1 + a ^ 2 • (T q 0 * T q 1) +
        a ^ 2 • (T q 1 * T q 0) + a ^ 3 • (T q 0 * T q 1 * T q 0) := by
  let _ := Fintype.ofFinite ((permCoxeterSystem 3).parabolic Set.univ)
  rw [parabolicEigenSum_eq_sum, (permCoxeterSystem 3).sum_parabolic_univ
      (fun w ↦ a ^ (permCoxeterSystem 3).length w • Tw q (permCoxeterSystem 3) w),
    sum_univ_perm_three]
  have h0 := isReduced_permThreeWords [] (by simp [permThreeWords])
  have h1 := isReduced_permThreeWords [0] (by simp [permThreeWords])
  have h2 := isReduced_permThreeWords [1] (by simp [permThreeWords])
  have h3 := isReduced_permThreeWords [0, 1] (by simp [permThreeWords])
  have h4 := isReduced_permThreeWords [1, 0] (by simp [permThreeWords])
  have h5 := isReduced_permThreeWords [0, 1, 0] (by simp [permThreeWords])
  simp only [permThreeWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h0.eq, h1.eq, h2.eq, h3.eq, h4.eq, h5.eq,
    Tw_wordProd (permCoxeterSystem 3) h0, Tw_wordProd (permCoxeterSystem 3) h1,
    Tw_wordProd (permCoxeterSystem 3) h2, Tw_wordProd (permCoxeterSystem 3) h3,
    Tw_wordProd (permCoxeterSystem 3) h4, Tw_wordProd (permCoxeterSystem 3) h5,
    List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd, pow_zero, pow_one, one_smul,
    List.prod_nil, List.prod_cons, mul_one, ← mul_assoc]
  abel

/-- Explicit `6`-monomial expansion of `rowSymmetrizerThree q`. -/
theorem rowSymmetrizerThree_eq (q : Rˣ) : rowSymmetrizerThree q =
    1 + (q : R) • T q 0 + (q : R) • T q 1 + (q : R) ^ 2 • (T q 0 * T q 1) +
      (q : R) ^ 2 • (T q 1 * T q 0) + (q : R) ^ 3 • (T q 0 * T q 1 * T q 0) := by
  exact parabolicEigenSum_univ_perm_three q (q : R)

/-- Identification of `rowSymmetrizerThree q` with Jones's relator `jonesRelator q 0 1`. -/
theorem rowSymmetrizerThree_eq_jonesRelator (q : Rˣ) :
    rowSymmetrizerThree q = jonesRelator (R := R) (n := 3) q 0 1 := by
  rw [rowSymmetrizerThree_eq, jonesRelator_def (R := R) (q := q) (n := 3) 0 1]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; module

/-- Explicit `6`-monomial expansion of `colSymmetrizerThree q`. -/
theorem colSymmetrizerThree_eq (q : Rˣ) : colSymmetrizerThree q =
    1 - (↑q⁻¹ : R) • T q 0 - (↑q⁻¹ : R) • T q 1 + (↑q⁻¹ : R) ^ 2 • (T q 0 * T q 1) +
      (↑q⁻¹ : R) ^ 2 • (T q 1 * T q 0) - (↑q⁻¹ : R) ^ 3 • (T q 0 * T q 1 * T q 0) := by
  rw [colSymmetrizerThree_def, parabolicEigenSum_univ_perm_three]; module

/-- Under `wedderburnHomThree q`, `rowSymmetrizerThree q` maps to
`((q : R) ^ 3 * poincareDiscriminantThree q, 0, 0)`. -/
@[simp, grind =] theorem wedderburnHomThree_rowSymmetrizerThree (q : Rˣ) :
    wedderburnHomThree q (rowSymmetrizerThree q) =
      ((q : R) ^ 3 * poincareDiscriminantThree q, 0, 0) := by
  have hqq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [wedderburnHomThree_fst, rowSymmetrizerThree_eq]
    simp only [map_add, map_smul, map_one, map_mul, toInfinite_T,
      InfiniteTypeAHeckeAlgebra.indexCharacter_T, smul_eq_mul, cube_mul_poincareDiscriminantThree]
    ring
  · rw [wedderburnHomThree_snd_fst, rowSymmetrizerThree_eq]
    simp only [map_add, map_smul, map_one, map_mul, toInfinite_T,
      InfiniteTypeAHeckeAlgebra.signCharacter_T, smul_eq_mul]
    calc 1 + (q : R) * -(↑q⁻¹ : R) + (q : R) * -(↑q⁻¹ : R) +
          (q : R) ^ 2 * (-(↑q⁻¹ : R) * -(↑q⁻¹ : R)) +
          (q : R) ^ 2 * (-(↑q⁻¹ : R) * -(↑q⁻¹ : R)) +
          (q : R) ^ 3 * (-(↑q⁻¹ : R) * -(↑q⁻¹ : R) * -(↑q⁻¹ : R))
        = 1 - 2 * ((q : R) * ↑q⁻¹) + 2 * ((q : R) * ↑q⁻¹) ^ 2 - ((q : R) * ↑q⁻¹) ^ 3 := by ring
      _ = 0 := by rw [hqq]; ring
  · rw [wedderburnHomThree_snd_snd, rowSymmetrizerThree_eq_jonesRelator,
      threeStrandStdRep_jonesRelator]

/-- Under `wedderburnHomThree q`, `colSymmetrizerThree q` maps to
`(0, (↑q⁻¹ : R) ^ 3 * poincareDiscriminantThree q, 0)`. -/
@[simp, grind =] theorem wedderburnHomThree_colSymmetrizerThree (q : Rˣ) :
    wedderburnHomThree q (colSymmetrizerThree q) =
      (0, (↑q⁻¹ : R) ^ 3 * poincareDiscriminantThree q, 0) := by
  have hq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [wedderburnHomThree_fst, colSymmetrizerThree_eq]
    simp only [map_add, map_sub, map_smul, map_one, map_mul, toInfinite_T,
      InfiniteTypeAHeckeAlgebra.indexCharacter_T, smul_eq_mul]
    calc 1 - (↑q⁻¹ : R) * (q : R) - (↑q⁻¹ : R) * (q : R) +
          (↑q⁻¹ : R) ^ 2 * ((q : R) * (q : R)) +
          (↑q⁻¹ : R) ^ 2 * ((q : R) * (q : R)) -
          (↑q⁻¹ : R) ^ 3 * ((q : R) * (q : R) * (q : R))
        = 1 - 2 * ((q : R) * ↑q⁻¹) + 2 * ((q : R) * ↑q⁻¹) ^ 2 - ((q : R) * ↑q⁻¹) ^ 3 := by ring
      _ = 0 := by rw [hq]; ring
  · rw [wedderburnHomThree_snd_fst, colSymmetrizerThree_eq, poincareDiscriminantThree_eq]
    have hd1 : (↑q⁻¹ : R) * ((q : R) + ↑q⁻¹) = 1 + (↑q⁻¹ : R) ^ 2 := by linear_combination hq
    have hd2 : (↑q⁻¹ : R) ^ 2 * ((q : R) ^ 2 + 1 + (↑q⁻¹ : R) ^ 2) =
        1 + (↑q⁻¹ : R) ^ 2 + (↑q⁻¹ : R) ^ 4 := by
      linear_combination (1 + (q : R) * ↑q⁻¹) * hq
    simp only [map_add, map_sub, map_smul, map_one, map_mul, toInfinite_T,
      InfiniteTypeAHeckeAlgebra.signCharacter_T, smul_eq_mul]
    calc 1 - (↑q⁻¹ : R) * -(↑q⁻¹ : R) - (↑q⁻¹ : R) * -(↑q⁻¹ : R) +
          (↑q⁻¹ : R) ^ 2 * (-(↑q⁻¹ : R) * -(↑q⁻¹ : R)) +
          (↑q⁻¹ : R) ^ 2 * (-(↑q⁻¹ : R) * -(↑q⁻¹ : R)) -
          (↑q⁻¹ : R) ^ 3 * (-(↑q⁻¹ : R) * -(↑q⁻¹ : R) * -(↑q⁻¹ : R))
        = ((↑q⁻¹ : R) * ((q : R) + ↑q⁻¹)) *
            ((↑q⁻¹ : R) ^ 2 * ((q : R) ^ 2 + 1 + (↑q⁻¹ : R) ^ 2)) := by rw [hd1, hd2]; ring
      _ = (↑q⁻¹ : R) ^ 3 * (((q : R) + ↑q⁻¹) * ((q : R) ^ 2 + 1 + (↑q⁻¹ : R) ^ 2)) := by ring
  · rw [wedderburnHomThree_snd_snd, colSymmetrizerThree_eq]
    have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
    have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [map_add, map_sub, map_smul, map_one, map_mul, threeStrandStdRep_T_zero,
        threeStrandStdRep_T_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq,
        h01, h10, smul_eq_mul, stdMatrixZero_apply_zero_zero, stdMatrixZero_apply_zero_one,
        stdMatrixZero_apply_one_zero, stdMatrixZero_apply_one_one,
        stdMatrixOne_apply_zero_zero, stdMatrixOne_apply_zero_one,
        stdMatrixOne_apply_one_zero, stdMatrixOne_apply_one_one, Matrix.zero_apply]
    · linear_combination (-1 - 2 * (↑q⁻¹ : R) ^ 2 + (q : R) * (↑q⁻¹ : R) ^ 3) * hq
    · linear_combination ((↑q⁻¹ : R) + 2 * (↑q⁻¹ : R) ^ 3) * hq
    · linear_combination ((↑q⁻¹ : R) + (↑q⁻¹ : R) ^ 3) * hq
    · linear_combination (-1 - 2 * (↑q⁻¹ : R) ^ 2 - (↑q⁻¹ : R) ^ 4) * hq

/-- Four-monomial Temperley–Lieb matrix lift inside `TypeAHeckeAlgebra R q 3`. -/
def matrixLiftThree (q : Rˣ) (v : R) (M : Matrix (Fin 2) (Fin 2) R) : TypeAHeckeAlgebra R q 3 :=
  (v * (((q : R) + ↑q⁻¹) * M 0 0 - M 0 1)) • (T q 0 + (↑q⁻¹ : R) • 1) +
    (v * (((q : R) + ↑q⁻¹) * M 1 1 - M 1 0)) • (T q 1 + (↑q⁻¹ : R) • 1) +
    (v * (((q : R) + ↑q⁻¹) * M 0 1 - M 0 0)) •
      ((T q 0 + (↑q⁻¹ : R) • 1) * (T q 1 + (↑q⁻¹ : R) • 1)) +
    (v * (((q : R) + ↑q⁻¹) * M 1 0 - M 1 1)) •
      ((T q 1 + (↑q⁻¹ : R) • 1) * (T q 0 + (↑q⁻¹ : R) • 1))

/-- Definitional unfolding of `PaperLib.TypeAHeckeAlgebra.matrixLiftThree`. -/
theorem matrixLiftThree_def (q : Rˣ) (v : R) (M : Matrix (Fin 2) (Fin 2) R) :
    matrixLiftThree q v M =
      (v * (((q : R) + ↑q⁻¹) * M 0 0 - M 0 1)) • (T q 0 + (↑q⁻¹ : R) • 1) +
        (v * (((q : R) + ↑q⁻¹) * M 1 1 - M 1 0)) • (T q 1 + (↑q⁻¹ : R) • 1) +
        (v * (((q : R) + ↑q⁻¹) * M 0 1 - M 0 0)) •
          ((T q 0 + (↑q⁻¹ : R) • 1) * (T q 1 + (↑q⁻¹ : R) • 1)) +
        (v * (((q : R) + ↑q⁻¹) * M 1 0 - M 1 1)) •
          ((T q 1 + (↑q⁻¹ : R) • 1) * (T q 0 + (↑q⁻¹ : R) • 1)) := by rfl

/-- Explicit candidate inverse for `wedderburnHomThree q`, parameterized by `u : R`. -/
noncomputable def wedderburnInvThree (q : Rˣ) (u : R)
    (p : R × R × Matrix (Fin 2) (Fin 2) R) : TypeAHeckeAlgebra R q 3 :=
  ((p.1 - InfiniteTypeAHeckeAlgebra.indexCharacter R q
        (toInfinite R q 3 (matrixLiftThree q (((q : R) + ↑q⁻¹) * u) p.2.2))) *
      (↑q⁻¹ : R) ^ 3 * u) • rowSymmetrizerThree q +
    (p.2.1 * (q : R) ^ 3 * u) • colSymmetrizerThree q +
    matrixLiftThree q (((q : R) + ↑q⁻¹) * u) p.2.2

/-- Definitional unfolding of `PaperLib.TypeAHeckeAlgebra.wedderburnInvThree`. -/
theorem wedderburnInvThree_def (q : Rˣ) (u : R) (p : R × R × Matrix (Fin 2) (Fin 2) R) :
    wedderburnInvThree q u p =
      ((p.1 - InfiniteTypeAHeckeAlgebra.indexCharacter R q
            (toInfinite R q 3 (matrixLiftThree q (((q : R) + ↑q⁻¹) * u) p.2.2))) *
          (↑q⁻¹ : R) ^ 3 * u) • rowSymmetrizerThree q +
        (p.2.1 * (q : R) ^ 3 * u) • colSymmetrizerThree q +
        matrixLiftThree q (((q : R) + ↑q⁻¹) * u) p.2.2 := by rfl

private theorem signCharacter_toInfinite_matrixLiftThree (q : Rˣ) (v : R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q 3 (matrixLiftThree q v M)) = 0 := by
  rw [matrixLiftThree_def]
  simp only [map_add, map_smul, map_mul, map_one, toInfinite_T,
    InfiniteTypeAHeckeAlgebra.signCharacter_T, smul_eq_mul]; ring

private theorem toTemperleyLieb_matrixLiftThree (q : Rˣ) (v : R) (M : Matrix (Fin 2) (Fin 2) R) :
    toTemperleyLieb 3 (rfl : (q : R) + ↑q⁻¹ = (q : R) + ↑q⁻¹) (matrixLiftThree q v M) =
      TemperleyLieb.wedderburnInvThree ((q : R) + ↑q⁻¹) v (0, M) := by
  have hT (i : Fin (3 - 1)) :
      toTemperleyLieb 3 (rfl : (q : R) + ↑q⁻¹ = (q : R) + ↑q⁻¹) (T q i + (↑q⁻¹ : R) • 1) =
        TemperleyLieb.e ((q : R) + ↑q⁻¹) i := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      toTemperleyLieb_T_add_algebraMap (rfl : (q : R) + ↑q⁻¹ = (q : R) + ↑q⁻¹) i
  rw [matrixLiftThree_def, TemperleyLieb.wedderburnInvThree_def]
  simp only [zero_smul, zero_add, sub_zero, map_add, map_smul, map_mul, hT]

private theorem wedderburnHomThree_smul_add_smul_add (q : Rˣ) (c₁ c₂ : R)
    (m : TypeAHeckeAlgebra R q 3) :
    wedderburnHomThree q (c₁ • rowSymmetrizerThree q + c₂ • colSymmetrizerThree q + m) =
      (c₁ * ((q : R) ^ 3 * poincareDiscriminantThree q) +
          InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q 3 m),
        c₂ * ((↑q⁻¹ : R) ^ 3 * poincareDiscriminantThree q) +
          InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q 3 m),
        threeStrandStdRep q m) := by
  rw [map_add, map_add, map_smul, map_smul, wedderburnHomThree_rowSymmetrizerThree,
    wedderburnHomThree_colSymmetrizerThree, wedderburnHomThree_apply q m]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      mul_zero, zero_add]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, zero_add]

private theorem wedderburnHomThree_wedderburnInvThree_aux {q : Rˣ} {u : R}
    (hu : poincareDiscriminantThree q * u = 1) (a b : R) (m : TypeAHeckeAlgebra R q 3)
    (hm_sign : InfiniteTypeAHeckeAlgebra.signCharacter R q (toInfinite R q 3 m) = 0) :
    wedderburnHomThree q
        (((a - InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q 3 m)) *
              (↑q⁻¹ : R) ^ 3 * u) • rowSymmetrizerThree q +
          (b * (q : R) ^ 3 * u) • colSymmetrizerThree q + m) =
      (a, b, threeStrandStdRep q m) := by
  have hqq : (↑q⁻¹ : R) ^ 3 * (q : R) ^ 3 = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  rw [wedderburnHomThree_smul_add_smul_add, hm_sign, add_zero]
  set χm := InfiniteTypeAHeckeAlgebra.indexCharacter R q (toInfinite R q 3 m)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · linear_combination (a - χm) * u * poincareDiscriminantThree q * hqq + (a - χm) * hu
  · linear_combination b * u * poincareDiscriminantThree q * hqq + b * hu

/-- Right-inverse law for `wedderburnInvThree q u` when `poincareDiscriminantThree q * u = 1`. -/
theorem wedderburnHomThree_wedderburnInvThree {q : Rˣ} {u : R}
    (hu : poincareDiscriminantThree q * u = 1) (p : R × R × Matrix (Fin 2) (Fin 2) R) :
    wedderburnHomThree q (wedderburnInvThree q u p) = p := by
  have hv : (((q : R) + ↑q⁻¹) ^ 2 - 1) * (((q : R) + ↑q⁻¹) * u) = 1 := by
    rw [poincareDiscriminantThree_def] at hu; linear_combination hu
  have hm_std : threeStrandStdRep q (matrixLiftThree q (((q : R) + ↑q⁻¹) * u) p.2.2) = p.2.2 := by
    rw [← threeStrandRep_toTemperleyLieb (δ := (q : R) + ↑q⁻¹) rfl, toTemperleyLieb_matrixLiftThree]
    exact congrArg Prod.snd (TemperleyLieb.wedderburnHomThree_wedderburnInvThree hv (0, p.2.2))
  rw [wedderburnInvThree_def, wedderburnHomThree_wedderburnInvThree_aux hu p.1 p.2.1 _
      (signCharacter_toInfinite_matrixLiftThree q (((q : R) + ↑q⁻¹) * u) p.2.2), hm_std]

private noncomputable def sixCoordEquiv :
    (R × R × Matrix (Fin 2) (Fin 2) R) ≃ₗ[R] (Fin 6 → R) where
  toFun p | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2 0 0
          | ⟨3, _⟩ => p.2.2 0 1 | ⟨4, _⟩ => p.2.2 1 0 | ⟨5, _⟩ => p.2.2 1 1
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  invFun f := (f 0, f 1, Matrix.of fun | ⟨0, _⟩, ⟨0, _⟩ => f 2 | ⟨0, _⟩, ⟨1, _⟩ => f 3
                                       | ⟨1, _⟩, ⟨0, _⟩ => f 4 | ⟨1, _⟩, ⟨1, _⟩ => f 5)
  left_inv := fun ⟨_, _, _⟩ ↦
    Prod.ext rfl (Prod.ext rfl (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
  right_inv _ := by ext k; fin_cases k <;> rfl

private theorem bijective_wedderburnHomThree_of_surjective {q : Rˣ}
    (hsurj : Function.Surjective (wedderburnHomThree q)) :
    Function.Bijective (wedderburnHomThree q) := by
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  let eDom : TypeAHeckeAlgebra R q 3 ≃ₗ[R] (Fin 6 → R) :=
    (basisTw q (permCoxeterSystem 3)).equivFun.trans
      (LinearEquiv.piCongrLeft R (fun _ ↦ R) (Fintype.equivFinOfCardEq hcard))
  let φ : (Fin 6 → R) →ₗ[R] (Fin 6 → R) :=
    ((sixCoordEquiv (R := R)).toLinearMap.comp (wedderburnHomThree q).toLinearMap).comp
      eDom.symm.toLinearMap
  have hφ_inj : Function.Injective φ :=
    OrzechProperty.injective_of_surjective_endomorphism φ
      ((sixCoordEquiv (R := R)).surjective.comp (hsurj.comp eDom.symm.surjective))
  refine ⟨fun x y hxy ↦ eDom.injective (hφ_inj ?_), hsurj⟩
  simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, eDom.symm_apply_apply]
  exact congrArg (sixCoordEquiv (R := R)) hxy

/-- Left-inverse law for `wedderburnInvThree q u` when `poincareDiscriminantThree q * u = 1`. -/
theorem wedderburnInvThree_wedderburnHomThree {q : Rˣ} {u : R}
    (hu : poincareDiscriminantThree q * u = 1) (x : TypeAHeckeAlgebra R q 3) :
    wedderburnInvThree q u (wedderburnHomThree q x) = x := by
  have hsurj : Function.Surjective (wedderburnHomThree q) :=
    fun p ↦ ⟨wedderburnInvThree q u p, wedderburnHomThree_wedderburnInvThree hu p⟩
  exact (bijective_wedderburnHomThree_of_surjective hsurj).1
    (wedderburnHomThree_wedderburnInvThree hu (wedderburnHomThree q x))

/-- Four-way Artin–Wedderburn `List.TFAE` equivalence for `TypeAHeckeAlgebra R q 3`. -/
theorem wedderburnHomThree_bijective_tfae (q : Rˣ) :
    [Function.Bijective (wedderburnHomThree q),
      Function.Surjective (wedderburnHomThree q),
      IsUnit (poincareDiscriminantThree q),
      IsUnit ((1 + (q : R) ^ 2) * (1 + (q : R) ^ 2 + (q : R) ^ 4))].TFAE := by
  tfae_have 1 → 2 := Function.Bijective.surjective
  tfae_have 2 → 3 := by
    intro hsurj
    have hbij := bijective_wedderburnHomThree_of_surjective hsurj
    obtain ⟨e, he⟩ := hsurj (1, 0, 0)
    have hTe : ∀ i : Fin (3 - 1), T q i * e = (q : R) • e := fun i ↦ by
      apply hbij.1; rw [map_mul, map_smul, he]; fin_cases i
      · rw [Fin.zero_eta, wedderburnHomThree_T_zero]; ext <;> simp
      · rw [Fin.mk_one, wedderburnHomThree_T_one]; ext <;> simp
    have he_eq : e = (basisTw q (permCoxeterSystem 3)).repr e 1 • rowSymmetrizerThree q :=
      eq_smul_parabolicEigenSum_univ_of_forall_T_mul_eq_smul (cs := permCoxeterSystem 3) hTe
    have h1 := congrArg Prod.fst he
    rw [he_eq, map_smul, wedderburnHomThree_rowSymmetrizerThree] at h1
    simp only [Prod.smul_fst, smul_eq_mul] at h1
    refine isUnit_iff_exists_inv.mpr ⟨(basisTw q (permCoxeterSystem 3)).repr e 1 * (q : R) ^ 3, ?_⟩
    linear_combination h1
  tfae_have 3 ↔ 4 := (isUnit_poly_three_iff_isUnit_poincareDiscriminantThree q).symm
  tfae_have 3 → 1 := by
    rintro ⟨u, hu⟩
    have hinv : poincareDiscriminantThree q * (u⁻¹ : Rˣ) = 1 := by simpa only [← hu] using u.mul_inv
    exact Function.bijective_iff_has_inverse.mpr ⟨wedderburnInvThree q (u⁻¹ : Rˣ),
      wedderburnInvThree_wedderburnHomThree hinv, wedderburnHomThree_wedderburnInvThree hinv⟩
  tfae_finish

/-- `wedderburnHomThree q` is bijective if and only if `poincareDiscriminantThree q` is a unit in
`R`. -/
@[simp, grind =] theorem bijective_wedderburnHomThree_iff_isUnit_poincareDiscriminantThree
    (q : Rˣ) : Function.Bijective (wedderburnHomThree q) ↔ IsUnit (poincareDiscriminantThree q) :=
  (wedderburnHomThree_bijective_tfae q).out 1 3

/-- `wedderburnHomThree q` is bijective if and only if
`(1 + (q : R) ^ 2) * (1 + (q : R) ^ 2 + (q : R) ^ 4)` is a unit in `R`. -/
@[grind =] theorem bijective_wedderburnHomThree_iff_isUnit_poly (q : Rˣ) :
    Function.Bijective (wedderburnHomThree q) ↔
      IsUnit ((1 + (q : R) ^ 2) * (1 + (q : R) ^ 2 + (q : R) ^ 4)) :=
  (wedderburnHomThree_bijective_tfae q).out 1 4

/-- `wedderburnHomThree q` is surjective if and only if `poincareDiscriminantThree q` is a unit in
`R`. -/
@[simp, grind =] theorem surjective_wedderburnHomThree_iff_isUnit_poincareDiscriminantThree
    (q : Rˣ) : Function.Surjective (wedderburnHomThree q) ↔ IsUnit (poincareDiscriminantThree q) :=
  (wedderburnHomThree_bijective_tfae q).out 2 3

/-- Explicit three-strand Artin–Wedderburn `R`-algebra isomorphism when
`poincareDiscriminantThree q` is a unit in `R`. -/
noncomputable def wedderburnAlgEquivThree {q : Rˣ} (h : IsUnit (poincareDiscriminantThree q)) :
    TypeAHeckeAlgebra R q 3 ≃ₐ[R] R × R × Matrix (Fin 2) (Fin 2) R :=
  AlgEquiv.ofLinearEquiv
    { (wedderburnHomThree q).toLinearMap with
      invFun := wedderburnInvThree q (Ring.inverse (poincareDiscriminantThree q))
      left_inv := wedderburnInvThree_wedderburnHomThree (Ring.mul_inverse_cancel _ h)
      right_inv := wedderburnHomThree_wedderburnInvThree (Ring.mul_inverse_cancel _ h) }
    (map_one (wedderburnHomThree q)) (map_mul (wedderburnHomThree q))

/-- Forward evaluation of `wedderburnAlgEquivThree h` agrees with `wedderburnHomThree q`. -/
@[simp, grind =] theorem wedderburnAlgEquivThree_apply {q : Rˣ}
    (h : IsUnit (poincareDiscriminantThree q)) (x : TypeAHeckeAlgebra R q 3) :
    wedderburnAlgEquivThree h x = wedderburnHomThree q x := by rfl

/-- Inverse evaluation of `wedderburnAlgEquivThree h` agrees with `wedderburnInvThree q` at
`Ring.inverse (poincareDiscriminantThree q)`. -/
@[simp, grind =] theorem wedderburnAlgEquivThree_symm_apply {q : Rˣ}
    (h : IsUnit (poincareDiscriminantThree q)) (p : R × R × Matrix (Fin 2) (Fin 2) R) :
    (wedderburnAlgEquivThree h).symm p =
      wedderburnInvThree q (Ring.inverse (poincareDiscriminantThree q)) p := by rfl

/-- When `poincareDiscriminantThree q` is a unit, the normalized row symmetrizer idempotent maps
under `wedderburnHomThree q` to `(1, 0, 0)`. -/
theorem wedderburnHomThree_smul_rowSymmetrizerThree {q : Rˣ}
    (h : IsUnit (poincareDiscriminantThree q)) :
    wedderburnHomThree q
        (Ring.inverse ((q : R) ^ 3 * poincareDiscriminantThree q) • rowSymmetrizerThree q) =
      (1, 0, 0) := by
  have hunit : IsUnit ((q : R) ^ 3 * poincareDiscriminantThree q) := (q.isUnit.pow 3).mul h
  rw [map_smul, wedderburnHomThree_rowSymmetrizerThree]
  ext <;> simp [Ring.inverse_mul_cancel _ hunit]

/-- When `poincareDiscriminantThree q` is a unit, the normalized column antisymmetrizer idempotent
maps under `wedderburnHomThree q` to `(0, 1, 0)`. -/
theorem wedderburnHomThree_smul_colSymmetrizerThree {q : Rˣ}
    (h : IsUnit (poincareDiscriminantThree q)) :
    wedderburnHomThree q
        (Ring.inverse ((↑q⁻¹ : R) ^ 3 * poincareDiscriminantThree q) • colSymmetrizerThree q) =
      (0, 1, 0) := by
  have hunit : IsUnit ((↑q⁻¹ : R) ^ 3 * poincareDiscriminantThree q) := ((q⁻¹).isUnit.pow 3).mul h
  rw [map_smul, wedderburnHomThree_colSymmetrizerThree]
  ext <;> simp [Ring.inverse_mul_cancel _ hunit]

end WedderburnThree

/-! ### 4. Field semisimplicity characterization and non-vacuity witnesses -/

section SemisimpleThree

/-- Over any field `K` and unit `q : Kˣ`, `TypeAHeckeAlgebra K q 3` is a semisimple ring if and
only if `(1 + (q : K) ^ 2) * (1 + (q : K) ^ 2 + (q : K) ^ 4) ≠ 0`. -/
theorem isSemisimpleRing_three_iff {K : Type*} [Field K] (q : Kˣ) :
    IsSemisimpleRing (TypeAHeckeAlgebra K q 3) ↔
      (1 + (q : K) ^ 2) * (1 + (q : K) ^ 2 + (q : K) ^ 4) ≠ 0 := by
  constructor
  · intro hss
    have hne := sum_pow_length_ne_zero_of_isSemisimpleRing
      (K := K) (q := q) (cs := permCoxeterSystem 3)
    rwa [sum_pow_permCoxeterSystem_three_eq] at hne
  · intro hne
    have hdisc : IsUnit (poincareDiscriminantThree q) :=
      (isUnit_poly_three_iff_isUnit_poincareDiscriminantThree q).mp hne.isUnit
    exact (wedderburnAlgEquivThree hdisc).toRingEquiv.isSemisimpleRing_iff.mpr inferInstance

/-- Over any field `K` and unit `q : Kˣ`, `TypeAHeckeAlgebra K q 3` is a semisimple ring if and
only if `poincareDiscriminantThree q ≠ 0`. -/
theorem isSemisimpleRing_three_iff_poincareDiscriminantThree_ne_zero {K : Type*} [Field K]
    (q : Kˣ) :
    IsSemisimpleRing (TypeAHeckeAlgebra K q 3) ↔ poincareDiscriminantThree q ≠ 0 := by
  rw [isSemisimpleRing_three_iff, ← isUnit_iff_ne_zero, ← isUnit_iff_ne_zero,
    isUnit_poly_three_iff_isUnit_poincareDiscriminantThree]

/-- Positive non-vacuity witness over `ℚ`: `wedderburnHomThree (1 : ℚˣ)` is bijective. -/
theorem bijective_wedderburnHomThree_one_rat :
    Function.Bijective (wedderburnHomThree (1 : ℚˣ)) := by
  rw [bijective_wedderburnHomThree_iff_isUnit_poincareDiscriminantThree,
    poincareDiscriminantThree_def]; norm_num

/-- Positive non-vacuity witness over `ℚ`: `TypeAHeckeAlgebra ℚ 1 3` is a semisimple ring. -/
theorem isSemisimpleRing_three_one_rat : IsSemisimpleRing (TypeAHeckeAlgebra ℚ 1 3) := by
  rw [isSemisimpleRing_three_iff]; norm_num

/-- Negative non-vacuity witness: `TypeAHeckeAlgebra (ZMod 3) 1 3` is not semisimple. -/
theorem not_isSemisimpleRing_three_one_zmod_three :
    ¬ IsSemisimpleRing (TypeAHeckeAlgebra (ZMod 3) 1 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [isSemisimpleRing_three_iff]; decide

/-- Negative non-vacuity witness over `ℤ`: `wedderburnHomThree (1 : ℤˣ)` is not bijective. -/
theorem not_bijective_wedderburnHomThree_one_int :
    ¬ Function.Bijective (wedderburnHomThree (1 : ℤˣ)) := by
  rw [bijective_wedderburnHomThree_iff_isUnit_poincareDiscriminantThree,
    poincareDiscriminantThree_def]; norm_num [Int.isUnit_iff]

end SemisimpleThree

end TypeAHeckeAlgebra

end PaperLib
