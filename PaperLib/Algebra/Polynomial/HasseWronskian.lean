module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RingTheory.Polynomial.HasseWronskian

import PaperLib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Hasse--Schmidt Wronskians, Osculating Determinants, and Order Sequences

This module formalizes general operator-family Wronskian, osculating hyperplane, and Frobenius
Wronskian matrices and determinants over commutative rings (bridging to
`Polynomial.hasseWronskian` from `TauCeti.RingTheory.Polynomial.HasseWronskian` at classical order
sequences), together with Stöhr--Voloch classical and nonclassical order sequences:

1. Wronskian, osculating hyperplane, and `q`-power Frobenius Wronskian matrices and determinants in
   `Matrix` over commutative rings (and monoids), ring-homomorphism functoriality, factorial
   comparison between iterated ordinary derivatives and Hasse--Schmidt higher derivations on
   univariate polynomials, compatibility with `Polynomial.hasseWronskian`, and monomial Wronskian
   normalizations (`det W_{Hasse}(1, ..., X ^ M) = 1` and `det W_∂(1, ..., X ^ M) = ∏ i, i!`).
2. Basepoint-free order sequences (`ε 0 = 0` and `StrictMono ε`), classical and nonclassical order
   sequences in `Fin`, index deletion (`Fin.deleteOrderIndex`), non-terminal deletion from classical
   sequences, the prime binomial nonclassicality criterion, and specialization of osculating
   hyperplane determinants at `q`-power Frobenius coordinates to Frobenius Wronskians.

## Main declarations

* `Matrix.wronskianMatrix`, `Matrix.wronskianDet`, `Matrix.osculatingMatrix`,
  `Matrix.osculatingDet`, `Matrix.frobeniusWronskianMatrix`, `Matrix.frobeniusWronskianDet`:
  general operator-family Wronskian, osculating hyperplane, and `q`-power Frobenius Wronskian
  matrices and determinants.
* `Matrix.osculatingDet_eq_wronskianDet`, `Matrix.map_wronskianDet`,
  `Matrix.osculatingDet_frobeniusPoint_eq_frobeniusWronskianDet`: osculating comparison, ring-map
  functoriality, and Frobenius coordinate specialization.
* `Polynomial.monomialTuple`, `Polynomial.wronskianDet_hasseDeriv_classical_eq_hasseWronskian`,
  `Polynomial.wronskianDet_iterate_derivative_eq_prod_factorial_mul`,
  `Polynomial.wronskianDet_hasseDeriv_monomialTuple_eq_one`,
  `Polynomial.wronskianDet_iterate_derivative_monomialTuple_eq_prod`: standard monomial tuple,
  bridge to `Polynomial.hasseWronskian`, factorial comparison, and monomial normalizations.
* `Fin.IsOrderSequence`, `Fin.IsClassicalOrderSequence`, `Fin.IsNonclassicalOrderSequence`,
  `Fin.deleteOrderIndex`, `Fin.isNonclassicalOrderSequence_deleteOrderIndex_of_pos_of_lt_last`,
  `Fin.isNonclassicalOrderSequence_of_deleteOrderIndex`: Stöhr--Voloch order sequences, index
  deletion, prime binomial nonclassicality criterion, and non-vacuity witnesses on `Fin 3`.
-/

@[expose] public section

namespace Matrix

section WronskianAndOsculatingMatrices

variable {A : Type*} {M : ℕ}

/-- The `(M + 1) × (M + 1)` Wronskian matrix `(D (ε i) (φ j))` associated to an operator family
`D : ℕ → A → A`, order tuple `ε : Fin (M + 1) → ℕ`, and element tuple `φ : Fin (M + 1) → A`. -/
def wronskianMatrix (D : ℕ → A → A) (ε : Fin (M + 1) → ℕ) (φ : Fin (M + 1) → A) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) A :=
  Matrix.of fun i j ↦ D (ε i) (φ j)

/-- Definitional expansion of `Matrix.wronskianMatrix`. -/
theorem wronskianMatrix_def (D : ℕ → A → A) (ε : Fin (M + 1) → ℕ) (φ : Fin (M + 1) → A) :
    wronskianMatrix D ε φ = Matrix.of fun i j ↦ D (ε i) (φ j) := rfl

/-- The `(i, j)`-entry of `Matrix.wronskianMatrix D ε φ` is `D (ε i) (φ j)`. -/
@[simp, grind =]
theorem wronskianMatrix_apply (D : ℕ → A → A) (ε : Fin (M + 1) → ℕ)
    (φ : Fin (M + 1) → A) (i j : Fin (M + 1)) :
    wronskianMatrix D ε φ i j = D (ε i) (φ j) := rfl

/-- The `(M + 1) × (M + 1)` osculating hyperplane matrix with top row equal to the coordinate tuple
`X` and row `i.succ` (`i : Fin M`) equal to `c ↦ dφ (j (Fin.castSucc i)) c`. -/
def osculatingMatrix (X : Fin (M + 1) → A) (j : Fin (M + 1) → ℕ)
    (dφ : ℕ → Fin (M + 1) → A) : Matrix (Fin (M + 1)) (Fin (M + 1)) A :=
  Matrix.of (Fin.cases X fun i c ↦ dφ (j (Fin.castSucc i)) c)

/-- Definitional expansion of `Matrix.osculatingMatrix`. -/
theorem osculatingMatrix_def (X : Fin (M + 1) → A) (j : Fin (M + 1) → ℕ)
    (dφ : ℕ → Fin (M + 1) → A) :
    osculatingMatrix X j dφ = Matrix.of (Fin.cases X fun i c ↦ dφ (j (Fin.castSucc i)) c) := rfl

/-- The zeroth row of `Matrix.osculatingMatrix X j dφ` is the coordinate tuple `X`. -/
@[simp, grind =]
theorem osculatingMatrix_zero (X : Fin (M + 1) → A) (j : Fin (M + 1) → ℕ)
    (dφ : ℕ → Fin (M + 1) → A) (c : Fin (M + 1)) :
    osculatingMatrix X j dφ 0 c = X c := rfl

/-- Row `i.succ` (`i : Fin M`) of `Matrix.osculatingMatrix X j dφ` has `(i.succ, c)`-entry
`dφ (j (Fin.castSucc i)) c`. -/
@[simp, grind =]
theorem osculatingMatrix_succ (X : Fin (M + 1) → A) (j : Fin (M + 1) → ℕ)
    (dφ : ℕ → Fin (M + 1) → A) (i : Fin M) (c : Fin (M + 1)) :
    osculatingMatrix X j dφ i.succ c = dφ (j (Fin.castSucc i)) c := rfl

/-- When the zeroth row equals `c ↦ D 0 (φ c)` and the order tuples satisfy `ε 0 = 0` and
`j (Fin.castSucc i) = ε i.succ` for all `i : Fin M`, the osculating matrix coincides with
`Matrix.wronskianMatrix D ε φ`. -/
theorem osculatingMatrix_eq_wronskianMatrix (D : ℕ → A → A)
    (ε j : Fin (M + 1) → ℕ) (φ : Fin (M + 1) → A) (h0 : ε 0 = 0)
    (hsucc : ∀ i : Fin M, j (Fin.castSucc i) = ε i.succ) :
    osculatingMatrix (fun c ↦ D 0 (φ c)) j (fun r c ↦ D r (φ c)) = wronskianMatrix D ε φ := by
  ext r c
  refine Fin.cases ?_ (fun i ↦ ?_) r
  · simp [h0]
  · simp [hsucc i]

/-- Applying any map `ev : A → B` entrywise to `Matrix.wronskianMatrix D ε φ` yields
`Matrix.of fun i j ↦ ev (D (ε i) (φ j))`. -/
theorem map_wronskianMatrix {B : Type*} (ev : A → B) (D : ℕ → A → A)
    (ε : Fin (M + 1) → ℕ) (φ : Fin (M + 1) → A) :
    (wronskianMatrix D ε φ).map ev = Matrix.of fun i j ↦ ev (D (ε i) (φ j)) := rfl

end WronskianAndOsculatingMatrices

section FrobeniusWronskianMatrices

variable {A : Type*} [Monoid A] {M : ℕ}

/-- The `(M + 1) × (M + 1)` `q`-power Frobenius Wronskian matrix with top row `c ↦ φ c ^ q` and
row `i.succ` (`i : Fin M`) equal to `c ↦ D (ν i) (φ c)`. -/
def frobeniusWronskianMatrix (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ)
    (φ : Fin (M + 1) → A) : Matrix (Fin (M + 1)) (Fin (M + 1)) A :=
  Matrix.of (Fin.cases (fun c ↦ φ c ^ q) fun i c ↦ D (ν i) (φ c))

/-- Definitional expansion of `Matrix.frobeniusWronskianMatrix`. -/
theorem frobeniusWronskianMatrix_def (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ)
    (φ : Fin (M + 1) → A) :
    frobeniusWronskianMatrix D q ν φ =
      Matrix.of (Fin.cases (fun c ↦ φ c ^ q) fun i c ↦ D (ν i) (φ c)) := rfl

/-- The zeroth row of `Matrix.frobeniusWronskianMatrix D q ν φ` has `(0, c)`-entry `φ c ^ q`. -/
@[simp, grind =]
theorem frobeniusWronskianMatrix_zero (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ)
    (φ : Fin (M + 1) → A) (c : Fin (M + 1)) :
    frobeniusWronskianMatrix D q ν φ 0 c = φ c ^ q := rfl

/-- Row `i.succ` (`i : Fin M`) of `Matrix.frobeniusWronskianMatrix D q ν φ` has `(i.succ, c)`-entry
`D (ν i) (φ c)`. -/
@[simp, grind =]
theorem frobeniusWronskianMatrix_succ (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ)
    (φ : Fin (M + 1) → A) (i : Fin M) (c : Fin (M + 1)) :
    frobeniusWronskianMatrix D q ν φ i.succ c = D (ν i) (φ c) := rfl

/-- Specializing the top row of `Matrix.osculatingMatrix` to the `q`-th power coordinates
`c ↦ φ c ^ q` under `j (Fin.castSucc i) = ν i` (`i : Fin M`) yields
`Matrix.frobeniusWronskianMatrix D q ν φ`. -/
theorem osculatingMatrix_frobeniusPoint_eq_frobeniusWronskianMatrix
    (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ) (j : Fin (M + 1) → ℕ)
    (φ : Fin (M + 1) → A) (hj : ∀ i : Fin M, j (Fin.castSucc i) = ν i) :
    osculatingMatrix (fun c ↦ φ c ^ q) j (fun r c ↦ D r (φ c)) =
      frobeniusWronskianMatrix D q ν φ := by
  ext r c
  refine Fin.cases rfl (fun i ↦ ?_) r
  simp [hj i]

end FrobeniusWronskianMatrices

section WronskianDeterminants

variable {A : Type*} [CommRing A] {M : ℕ}

/-- The Wronskian determinant `(wronskianMatrix D ε φ).det` in `A`. -/
def wronskianDet (D : ℕ → A → A) (ε : Fin (M + 1) → ℕ) (φ : Fin (M + 1) → A) : A :=
  (wronskianMatrix D ε φ).det

/-- Definitional expansion of `Matrix.wronskianDet` as the determinant of
`Matrix.wronskianMatrix`. -/
@[simp, grind =]
theorem wronskianDet_eq_det (D : ℕ → A → A) (ε : Fin (M + 1) → ℕ)
    (φ : Fin (M + 1) → A) :
    wronskianDet D ε φ = (wronskianMatrix D ε φ).det := rfl

/-- The determinant of `Matrix.osculatingMatrix X j dφ`. -/
def osculatingDet (X : Fin (M + 1) → A) (j : Fin (M + 1) → ℕ) (dφ : ℕ → Fin (M + 1) → A) : A :=
  (osculatingMatrix X j dφ).det

/-- Definitional expansion of `Matrix.osculatingDet` as the determinant of
`Matrix.osculatingMatrix`. -/
@[simp, grind =]
theorem osculatingDet_eq_det (X : Fin (M + 1) → A) (j : Fin (M + 1) → ℕ)
    (dφ : ℕ → Fin (M + 1) → A) :
    osculatingDet X j dφ = (osculatingMatrix X j dφ).det := rfl

/-- The `q`-power Frobenius Wronskian determinant `(frobeniusWronskianMatrix D q ν φ).det`. -/
def frobeniusWronskianDet (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ) (φ : Fin (M + 1) → A) : A :=
  (frobeniusWronskianMatrix D q ν φ).det

/-- Definitional expansion of `Matrix.frobeniusWronskianDet` as the determinant of
`Matrix.frobeniusWronskianMatrix`. -/
@[simp, grind =]
theorem frobeniusWronskianDet_eq_det (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ)
    (φ : Fin (M + 1) → A) :
    frobeniusWronskianDet D q ν φ = (frobeniusWronskianMatrix D q ν φ).det := rfl

/-- Under `ε 0 = 0` and `j (Fin.castSucc i) = ε i.succ` for all `i : Fin M`, the osculating
determinant with top row `c ↦ D 0 (φ c)` equals `Matrix.wronskianDet D ε φ`. -/
theorem osculatingDet_eq_wronskianDet (D : ℕ → A → A)
    (ε j : Fin (M + 1) → ℕ) (φ : Fin (M + 1) → A) (h0 : ε 0 = 0)
    (hsucc : ∀ i : Fin M, j (Fin.castSucc i) = ε i.succ) :
    osculatingDet (fun c ↦ D 0 (φ c)) j (fun r c ↦ D r (φ c)) = wronskianDet D ε φ := by
  rw [osculatingDet_eq_det, wronskianDet_eq_det,
    osculatingMatrix_eq_wronskianMatrix D ε j φ h0 hsucc]

/-- Under a ring homomorphism `ev : A →+* B`, the image of `Matrix.wronskianDet D ε φ` equals
`(Matrix.of fun i j ↦ ev (D (ε i) (φ j))).det`. -/
theorem map_wronskianDet {B : Type*} [CommRing B] (ev : A →+* B)
    (D : ℕ → A → A) (ε : Fin (M + 1) → ℕ) (φ : Fin (M + 1) → A) :
    ev (wronskianDet D ε φ) = (Matrix.of fun i j ↦ ev (D (ε i) (φ j))).det := by
  rw [wronskianDet_eq_det, RingHom.map_det]
  rfl

/-- Evaluating `Matrix.osculatingDet` on the `q`-th power coordinates `c ↦ φ c ^ q` under
`j (Fin.castSucc i) = ν i` (`i : Fin M`) yields `Matrix.frobeniusWronskianDet D q ν φ`. -/
theorem osculatingDet_frobeniusPoint_eq_frobeniusWronskianDet
    (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ) (j : Fin (M + 1) → ℕ)
    (φ : Fin (M + 1) → A) (hj : ∀ i : Fin M, j (Fin.castSucc i) = ν i) :
    osculatingDet (fun c ↦ φ c ^ q) j (fun r c ↦ D r (φ c)) = frobeniusWronskianDet D q ν φ := by
  simp only [osculatingDet_eq_det, frobeniusWronskianDet_eq_det,
    osculatingMatrix_frobeniusPoint_eq_frobeniusWronskianMatrix D q ν j φ hj]

/-- Under `j (Fin.castSucc i) = ν i` (`i : Fin M`), `Matrix.osculatingDet` vanishes at the
`q`-power Frobenius coordinate tuple `c ↦ φ c ^ q` if and only if
`Matrix.frobeniusWronskianDet D q ν φ = 0`. -/
theorem osculatingDet_frobeniusPoint_eq_zero_iff
    (D : ℕ → A → A) (q : ℕ) (ν : Fin M → ℕ) (j : Fin (M + 1) → ℕ)
    (φ : Fin (M + 1) → A) (hj : ∀ i : Fin M, j (Fin.castSucc i) = ν i) :
    osculatingDet (fun c ↦ φ c ^ q) j (fun r c ↦ D r (φ c)) = 0 ↔
      frobeniusWronskianDet D q ν φ = 0 := by
  rw [osculatingDet_frobeniusPoint_eq_frobeniusWronskianDet D q ν j φ hj]

end WronskianDeterminants

end Matrix

namespace Polynomial

open Matrix

/-- The standard monomial tuple `(1, X, X ^ 2, ..., X ^ M)` of polynomials of degree at most `M`. -/
noncomputable def monomialTuple (R : Type*) [Semiring R] (M : ℕ) : Fin (M + 1) → R[X] :=
  fun j ↦ X ^ (j : ℕ)

/-- Definitional expansion of `Polynomial.monomialTuple`. -/
theorem monomialTuple_def (R : Type*) [Semiring R] (M : ℕ) :
    monomialTuple R M = fun j : Fin (M + 1) ↦ (X : R[X]) ^ (j : ℕ) := rfl

/-- The `j`-th entry of `Polynomial.monomialTuple R M` is `X ^ (j : ℕ)`. -/
@[simp, grind =]
theorem monomialTuple_apply (R : Type*) [Semiring R] (M : ℕ) (j : Fin (M + 1)) :
    monomialTuple R M j = X ^ (↑j : ℕ) := rfl

/-- Bridge to `TauCeti.RingTheory.Polynomial.HasseWronskian`: at the classical order sequence
`i ↦ (i : ℕ)`, `Matrix.wronskianDet` for `Polynomial.hasseDeriv` coincides with
`Polynomial.hasseWronskian`. -/
theorem wronskianDet_hasseDeriv_classical_eq_hasseWronskian {R : Type*} [CommRing R] {M : ℕ}
    (φ : Fin (M + 1) → R[X]) :
    wronskianDet (fun r (f : R[X]) ↦ hasseDeriv r f) (fun i : Fin (M + 1) ↦ (↑i : ℕ)) φ =
      hasseWronskian φ := by
  rw [wronskianDet_eq_det, hasseWronskian_def, wronskianMatrix_def]

/-- Over any semiring `R`, the classical Hasse--Schmidt Wronskian matrix of the standard monomial
tuple `Polynomial.monomialTuple R M` is upper triangular. -/
theorem blockTriangular_wronskianMatrix_hasseDeriv_monomialTuple {R : Type*} [Semiring R]
    (M : ℕ) :
    (wronskianMatrix (fun r (f : R[X]) ↦ hasseDeriv r f) (fun i : Fin (M + 1) ↦ (↑i : ℕ))
      (monomialTuple R M)).BlockTriangular id := by
  intro i j hij
  simp only [wronskianMatrix_apply, monomialTuple_apply, hasseDeriv_X_pow]
  have hlt : (↑j : ℕ) < (↑i : ℕ) := hij
  rw [Nat.choose_eq_zero_of_lt hlt]
  simp

/-- Over any commutative ring `R`, the iterated ordinary-derivative Wronskian determinant on `R[X]`
factors as `∏ i, (ε i)!` times the Hasse--Schmidt Wronskian determinant. -/
theorem wronskianDet_iterate_derivative_eq_prod_factorial_mul {R : Type*} [CommRing R] {M : ℕ}
    (ε : Fin (M + 1) → ℕ) (φ : Fin (M + 1) → R[X]) :
    wronskianDet (fun r (f : R[X]) ↦ derivative^[r] f) ε φ =
      (∏ i : Fin (M + 1), ((ε i).factorial : R[X])) *
        wronskianDet (fun r (f : R[X]) ↦ hasseDeriv r f) ε φ := by
  have hmat : wronskianMatrix (fun r (f : R[X]) ↦ derivative^[r] f) ε φ =
      Matrix.of fun i j ↦ ((ε i).factorial : R[X]) *
        wronskianMatrix (fun r (f : R[X]) ↦ hasseDeriv r f) ε φ i j := by
    ext i j
    simp only [wronskianMatrix_apply, Matrix.of_apply]
    have hfac := congr_fun (@factorial_smul_hasseDeriv R _ (ε i)) (φ j)
    rw [← hfac]
    simp [nsmul_eq_mul]
  rw [wronskianDet_eq_det, wronskianDet_eq_det, hmat, Matrix.det_mul_column]

/-- Over any commutative ring `R`, the classical Hasse--Schmidt Wronskian determinant of
`Polynomial.monomialTuple R M` in `R[X]` equals `1`. -/
theorem wronskianDet_hasseDeriv_monomialTuple_eq_one {R : Type*} [CommRing R] (M : ℕ) :
    wronskianDet (fun r (f : R[X]) ↦ hasseDeriv r f) (fun i : Fin (M + 1) ↦ (↑i : ℕ))
      (monomialTuple R M) = 1 := by
  rw [wronskianDet_eq_det,
    Matrix.det_of_isUpperTriangular (blockTriangular_wronskianMatrix_hasseDeriv_monomialTuple M)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [wronskianMatrix_apply, monomialTuple_apply, hasseDeriv_X_pow]

/-- Over any commutative ring `R`, `hasseWronskian (monomialTuple R M) = 1`. -/
@[simp]
theorem hasseWronskian_monomialTuple {R : Type*} [CommRing R] (M : ℕ) :
    hasseWronskian (monomialTuple R M) = 1 := by
  rw [← wronskianDet_hasseDeriv_classical_eq_hasseWronskian,
    wronskianDet_hasseDeriv_monomialTuple_eq_one]

/-- Over any commutative ring `R`, the classical iterated-derivative Wronskian determinant of
`Polynomial.monomialTuple R M` in `R[X]` equals `∏ i : Fin (M + 1), ((i : ℕ).factorial : R[X])`. -/
theorem wronskianDet_iterate_derivative_monomialTuple_eq_prod {R : Type*} [CommRing R]
    (M : ℕ) :
    wronskianDet (fun r (f : R[X]) ↦ derivative^[r] f)
      (fun i : Fin (M + 1) ↦ (↑i : ℕ)) (monomialTuple R M) =
      ∏ i : Fin (M + 1), ((↑i : ℕ).factorial : R[X]) := by
  rw [wronskianDet_iterate_derivative_eq_prod_factorial_mul,
    wronskianDet_hasseDeriv_monomialTuple_eq_one, mul_one]

end Polynomial

namespace Fin

/-- A sequence `ε : Fin (M + 1) → ℕ` is a basepoint-free order sequence if `ε 0 = 0` and
`StrictMono ε`. -/
def IsOrderSequence {M : ℕ} (ε : Fin (M + 1) → ℕ) : Prop :=
  ε 0 = 0 ∧ StrictMono ε

/-- Unfolding characterization of `Fin.IsOrderSequence`. -/
@[simp, grind =]
theorem isOrderSequence_iff {M : ℕ} {ε : Fin (M + 1) → ℕ} :
    IsOrderSequence ε ↔ ε 0 = 0 ∧ StrictMono ε := Iff.rfl

/-- The initial entry `ε 0` of an order sequence vanishes. -/
theorem IsOrderSequence.zero_eq {M : ℕ} {ε : Fin (M + 1) → ℕ} (h : IsOrderSequence ε) :
    ε 0 = 0 := h.1

/-- Every order sequence is strictly increasing. -/
theorem IsOrderSequence.strictMono {M : ℕ} {ε : Fin (M + 1) → ℕ} (h : IsOrderSequence ε) :
    StrictMono ε := h.2

/-- Every entry `ε i` of an order sequence satisfies `(i : ℕ) ≤ ε i`. -/
theorem IsOrderSequence.le_apply {M : ℕ} {ε : Fin (M + 1) → ℕ} (h : IsOrderSequence ε)
    (i : Fin (M + 1)) : (i : ℕ) ≤ ε i := by
  induction i using Fin.induction with
  | zero => simp [h.zero_eq]
  | succ k ih =>
    have hlt : ε k.castSucc < ε k.succ := h.strictMono Fin.castSucc_lt_succ
    rw [Fin.val_succ]
    rw [Fin.val_castSucc] at ih
    omega

/-- A tuple `ε : Fin m → ℕ` is the classical order sequence if `ε i = i` for all `i : Fin m`. -/
def IsClassicalOrderSequence {m : ℕ} (ε : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, ε i = i

/-- Unfolding characterization of `Fin.IsClassicalOrderSequence`. -/
@[simp, grind =]
theorem isClassicalOrderSequence_iff {m : ℕ} {ε : Fin m → ℕ} :
    IsClassicalOrderSequence ε ↔ ∀ i : Fin m, ε i = i := Iff.rfl

/-- A tuple `ε : Fin (M + 1) → ℕ` is a nonclassical order sequence if it is an order sequence
(`ε 0 = 0` and `StrictMono ε`) and is not classical. -/
def IsNonclassicalOrderSequence {M : ℕ} (ε : Fin (M + 1) → ℕ) : Prop :=
  IsOrderSequence ε ∧ ¬ IsClassicalOrderSequence ε

/-- Unfolding characterization of `Fin.IsNonclassicalOrderSequence`. -/
@[simp, grind =]
theorem isNonclassicalOrderSequence_iff {M : ℕ} {ε : Fin (M + 1) → ℕ} :
    IsNonclassicalOrderSequence ε ↔ IsOrderSequence ε ∧ ¬ IsClassicalOrderSequence ε := Iff.rfl

/-- Every classical sequence on `Fin (M + 1)` is an order sequence. -/
theorem isOrderSequence_of_isClassicalOrderSequence {M : ℕ} {ε : Fin (M + 1) → ℕ}
    (h : IsClassicalOrderSequence ε) : IsOrderSequence ε :=
  ⟨by simpa using h 0, fun a b hab ↦ by
    rw [h a, h b]
    exact hab⟩

/-- An order sequence `ε : Fin (M + 1) → ℕ` whose top entry satisfies `ε (Fin.last M) = M` is
classical. -/
theorem isClassicalOrderSequence_of_isOrderSequence_of_last_eq {M : ℕ} {ε : Fin (M + 1) → ℕ}
    (hε : IsOrderSequence ε) (hlast : ε (Fin.last M) = M) : IsClassicalOrderSequence ε := by
  have hmono : ∀ a b : Fin (M + 1), a ≤ b → ε a + ((b : ℕ) - (a : ℕ)) ≤ ε b := by
    intro a b hab
    induction b using Fin.induction with
    | zero =>
      have ha0 : a = 0 := Fin.le_zero_iff.mp hab
      subst ha0
      simp
    | succ k ih =>
      by_cases hak : a ≤ k.castSucc
      · have ihk := ih hak
        have hval_a : (a : ℕ) ≤ (k : ℕ) := hak
        have hstep : ε k.castSucc < ε k.succ := hε.strictMono Fin.castSucc_lt_succ
        rw [Fin.val_succ]
        rw [Fin.val_castSucc] at ihk
        omega
      · have heq : a = k.succ := le_antisymm hab (Fin.not_le.mp hak)
        subst heq
        simp
  intro i
  have h1 : (i : ℕ) ≤ ε i := hε.le_apply i
  have h2 := hmono i (Fin.last M) (Fin.le_last i)
  rw [hlast, Fin.val_last] at h2
  have hiM : (i : ℕ) ≤ M := Fin.le_last i
  omega

/-- A tuple `ε : Fin (M + 1) → ℕ` is classical if and only if `IsOrderSequence ε` and
`ε (Fin.last M) = M`. -/
theorem isClassicalOrderSequence_iff_isOrderSequence_and_last_eq {M : ℕ} (ε : Fin (M + 1) → ℕ) :
    IsClassicalOrderSequence ε ↔ IsOrderSequence ε ∧ ε (Fin.last M) = M :=
  ⟨fun h ↦ ⟨isOrderSequence_of_isClassicalOrderSequence h, by simpa using h (Fin.last M)⟩,
    fun ⟨hε, hlast⟩ ↦ isClassicalOrderSequence_of_isOrderSequence_of_last_eq hε hlast⟩

/-- The `I`-deleted tuple `∂_I ε : Fin M → ℕ` obtained from `ε : Fin (M + 1) → ℕ` by omitting
entry `I` via `I.succAbove`. -/
def deleteOrderIndex {M : ℕ} (ε : Fin (M + 1) → ℕ) (I : Fin (M + 1)) : Fin M → ℕ :=
  fun i ↦ ε (I.succAbove i)

/-- Definitional expansion of `Fin.deleteOrderIndex`. -/
theorem deleteOrderIndex_def {M : ℕ} (ε : Fin (M + 1) → ℕ) (I : Fin (M + 1)) :
    deleteOrderIndex ε I = fun i ↦ ε (I.succAbove i) := rfl

/-- The `i`-th entry of `Fin.deleteOrderIndex ε I` is `ε (I.succAbove i)`. -/
@[simp, grind =]
theorem deleteOrderIndex_apply {M : ℕ} (ε : Fin (M + 1) → ℕ) (I : Fin (M + 1))
    (i : Fin M) : deleteOrderIndex ε I i = ε (I.succAbove i) := rfl

/-- Deleting any index `I` from a strictly increasing sequence preserves strict monotonicity. -/
theorem strictMono_deleteOrderIndex {M : ℕ} {ε : Fin (M + 1) → ℕ} (hε : StrictMono ε)
    (I : Fin (M + 1)) : StrictMono (deleteOrderIndex ε I) :=
  hε.comp (Fin.strictMono_succAbove I)

/-- Deleting any positive index `0 < I` from an order sequence of length `M + 2` produces an order
sequence of length `M + 1`. -/
theorem isOrderSequence_deleteOrderIndex_of_pos {M : ℕ} {ε : Fin (M + 2) → ℕ}
    (hε : IsOrderSequence ε) {I : Fin (M + 2)} (hI : 0 < I) :
    IsOrderSequence (deleteOrderIndex ε I) := by
  refine ⟨?_, strictMono_deleteOrderIndex hε.strictMono I⟩
  rw [deleteOrderIndex_apply, Fin.succAbove_of_castSucc_lt I 0 (by simpa using hI)]
  exact hε.zero_eq

/-- Deleting the terminal index `Fin.last M` from a classical sequence on `Fin (M + 1)` yields the
classical sequence on `Fin M`. -/
theorem isClassicalOrderSequence_deleteOrderIndex_last {M : ℕ} {ε : Fin (M + 1) → ℕ}
    (hε : IsClassicalOrderSequence ε) :
    IsClassicalOrderSequence (deleteOrderIndex ε (Fin.last M)) := by
  intro i
  rw [deleteOrderIndex_apply, Fin.succAbove_last, hε i.castSucc, Fin.val_castSucc]

/-- Deleting any non-terminal index `I < Fin.last (M + 1)` from a classical sequence on
`Fin (M + 2)` yields a non-classical tuple on `Fin (M + 1)`. -/
theorem not_isClassicalOrderSequence_deleteOrderIndex_of_lt_last {M : ℕ} {ε : Fin (M + 2) → ℕ}
    (hε : IsClassicalOrderSequence ε) {I : Fin (M + 2)} (hI : I < Fin.last (M + 1)) :
    ¬ IsClassicalOrderSequence (deleteOrderIndex ε I) := by
  intro hcl
  have htop := hcl (Fin.last M)
  have hle : I ≤ (Fin.last M).castSucc := by
    rw [Fin.le_def, Fin.val_castSucc, Fin.val_last]
    have hlt : (I : ℕ) < M + 1 := hI
    omega
  rw [deleteOrderIndex_apply, Fin.succAbove_of_le_castSucc I (Fin.last M) hle,
    hε (Fin.last M).succ, Fin.val_succ, Fin.val_last] at htop
  omega

/-- Deleting any strictly interior index `0 < I < Fin.last (M + 1)` from a classical sequence on
`Fin (M + 2)` yields a nonclassical order sequence on `Fin (M + 1)`. -/
theorem isNonclassicalOrderSequence_deleteOrderIndex_of_pos_of_lt_last {M : ℕ}
    {ε : Fin (M + 2) → ℕ} (hε : IsClassicalOrderSequence ε) {I : Fin (M + 2)} (h0 : 0 < I)
    (hI : I < Fin.last (M + 1)) :
    IsNonclassicalOrderSequence (deleteOrderIndex ε I) :=
  ⟨isOrderSequence_deleteOrderIndex_of_pos (isOrderSequence_of_isClassicalOrderSequence hε) h0,
    not_isClassicalOrderSequence_deleteOrderIndex_of_lt_last hε hI⟩

/-- Prime binomial criterion (negated-classical form): if `M < p` for prime `p`, non-terminal
deletion satisfies `∃ J > I, p ∣ (ε J).choose (ε I)`, and `deleteOrderIndex ε I` is not classical,
then `ε` is not classical. -/
theorem not_isClassicalOrderSequence_of_deleteOrderIndex {M p : ℕ} (hp : p.Prime)
    (hpM : M < p) {ε : Fin (M + 1) → ℕ} {I : Fin (M + 1)}
    (hskip : I < Fin.last M → ∃ J : Fin (M + 1), I < J ∧ p ∣ (ε J).choose (ε I))
    (hFrob : ¬ IsClassicalOrderSequence (deleteOrderIndex ε I)) :
    ¬ IsClassicalOrderSequence ε := by
  intro hclass
  by_cases hI : I = Fin.last M
  · subst hI
    exact hFrob (isClassicalOrderSequence_deleteOrderIndex_last hclass)
  · rcases hskip (lt_of_le_of_ne (Fin.le_last I) hI) with ⟨J, hIJ, hdvd⟩
    rw [hclass J, hclass I] at hdvd
    have hle : (I : ℕ) ≤ (J : ℕ) := le_of_lt hIJ
    have hdvd_fact : p ∣ (J : ℕ).factorial := by
      refine dvd_trans hdvd ⟨(I : ℕ).factorial * ((J : ℕ) - (I : ℕ)).factorial, ?_⟩
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hle]
    have hple : p ≤ (J : ℕ) := (hp.dvd_factorial).mp hdvd_fact
    have hJM : (J : ℕ) ≤ M := Fin.le_last J
    omega

/-- Prime binomial nonclassicality criterion: if `ε : Fin (M + 1) → ℕ` is an order sequence,
`M < p` for prime `p`, non-terminal deletion satisfies `∃ J > I, p ∣ (ε J).choose (ε I)`, and
`deleteOrderIndex ε I` is not classical, then `ε` is a nonclassical order sequence. -/
theorem isNonclassicalOrderSequence_of_deleteOrderIndex {M p : ℕ} (hp : p.Prime)
    (hpM : M < p) {ε : Fin (M + 1) → ℕ} (hε : IsOrderSequence ε) {I : Fin (M + 1)}
    (hskip : I < Fin.last M → ∃ J : Fin (M + 1), I < J ∧ p ∣ (ε J).choose (ε I))
    (hFrob : ¬ IsClassicalOrderSequence (deleteOrderIndex ε I)) :
    IsNonclassicalOrderSequence ε :=
  ⟨hε, not_isClassicalOrderSequence_of_deleteOrderIndex hp hpM hskip hFrob⟩

/-- There exists an order sequence of length `3`, witnessed by `(0, 1, 2)`. -/
theorem exists_isOrderSequence : ∃ ε : Fin 3 → ℕ, IsOrderSequence ε :=
  ⟨fun i ↦ i, isOrderSequence_of_isClassicalOrderSequence fun _ ↦ rfl⟩

/-- Not every `3`-tuple of natural numbers is an order sequence, witnessed by `(1, 2, 3)`. -/
theorem exists_not_isOrderSequence : ∃ ε : Fin 3 → ℕ, ¬ IsOrderSequence ε := by
  refine ⟨![1, 2, 3], ?_⟩
  rintro ⟨h0, _⟩
  revert h0
  decide

/-- There exists a classical order sequence of length `3`, witnessed by `(0, 1, 2)`. -/
theorem exists_isClassicalOrderSequence : ∃ ε : Fin 3 → ℕ, IsClassicalOrderSequence ε :=
  ⟨fun i ↦ i, fun _ ↦ rfl⟩

/-- Not every `3`-tuple of natural numbers is the classical order sequence, witnessed by
`(0, 1, 3)`. -/
theorem exists_not_isClassicalOrderSequence : ∃ ε : Fin 3 → ℕ, ¬ IsClassicalOrderSequence ε := by
  refine ⟨![0, 1, 3], ?_⟩
  intro h
  have h2 := h 2
  revert h2
  decide

/-- There exists a nonclassical order sequence of length `3`, witnessed by `(0, 1, 3)`. -/
theorem exists_isNonclassicalOrderSequence : ∃ ε : Fin 3 → ℕ, IsNonclassicalOrderSequence ε := by
  refine ⟨![0, 1, 3], ⟨⟨rfl, fun a b hab ↦ ?_⟩, ?_⟩⟩
  · fin_cases a <;> fin_cases b <;> simp_all
  · intro h
    have h2 := h 2
    revert h2
    decide

/-- Not every `3`-tuple of natural numbers is a nonclassical order sequence, witnessed by
`(0, 1, 2)`. -/
theorem exists_not_isNonclassicalOrderSequence :
    ∃ ε : Fin 3 → ℕ, ¬ IsNonclassicalOrderSequence ε := by
  refine ⟨fun i ↦ i, ?_⟩
  rintro ⟨_, hnc⟩
  exact hnc fun _ ↦ rfl

end Fin
