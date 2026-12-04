/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.CatalanHankel
public import PaperLib.Combinatorics.Riordan.Subgroups
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Power Series Recurrences, Riordan Pairs, Barry's Central Transform, and Hankel Gram Matrices

This module develops foundational tools for formal power series, Riordan arrays, Barry's central
transform, and Hankel determinants over general commutative rings:

- **Unit-inverse identities and linear recurrence generating functions
  (`PaperLib.PowerSeries`)**: uniqueness and substitution invariance of `PowerSeries.invOfUnit A 1`,
  rational generating functions for sequences satisfying two-step and four-step constant-coefficient
  linear recurrences, and derivative constant-coefficient extraction.
- **Unbundled Riordan matrices, proper Riordan pairs, and Appell–binomial construction
  (`PaperLib.Combinatorics`)**: infinite Riordan matrices `PaperLib.Combinatorics.riordanMatrix`,
  lower-triangularity, equivalence `PaperLib.Combinatorics.properRiordanEquiv` between proper
  Riordan pairs and `Combinatorics.RiordanArray`, and the product
  `binomialRiordan * (appellRiordan g hg)⁻¹`.
- **Barry's central transform and Catalan closed form (`PaperLib.Combinatorics`)**:
  `PaperLib.Combinatorics.centralTransform g`, extraction as `(2n, n)`-entries of
  `binomialRiordan * (appellRiordan g hg)⁻¹`, square-root and ballot-convolution identities for the
  canonical Catalan generating series `Combinatorics.catalanSeriesRing`, and the square-root closed
  form `centralTransform g = (√(1 - 4 X) · g(X c(X)²))⁻¹` over any commutative ring in which `2`
  is invertible.
- **Hankel matrices, central moment functionals, and moment Gram matrices
  (`PaperLib.Combinatorics`)**: sequence Hankel matrices `PaperLib.Combinatorics.seqHankelMatrix`,
  Hankel determinants and transforms, central moment sequences and functionals, moment Gram matrices
  `PaperLib.Combinatorics.momentGramMatrix`, and monic change-of-basis invariance
  `PaperLib.Combinatorics.det_momentGramMatrix_eq_hankelDet`.
- **Symmetric tridiagonal determinant step (`PaperLib.Matrix`)**: two-term determinant recurrence
  `PaperLib.Matrix.det_tridiag_step` for symmetric matrices whose last row and column are supported
  on the diagonal and subdiagonal.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.riordanMatrix`, `PaperLib.Combinatorics.IsRiordanPair`,
  `PaperLib.Combinatorics.IsProperRiordanPair`, `PaperLib.Combinatorics.properRiordanEquiv`,
  `PaperLib.Combinatorics.appellRiordan`, `PaperLib.Combinatorics.binomialRiordan`: unbundled
  Riordan matrices, Riordan pairs, equivalence with `Combinatorics.RiordanArray`, and the
  normalized Appell and binomial Riordan arrays.
- `PaperLib.Combinatorics.centralTransform`: Barry's central transform on formal power series.
- `PaperLib.Combinatorics.seqHankelMatrix`, `PaperLib.Combinatorics.hankelDet`,
  `PaperLib.Combinatorics.hankelTransform`: sequence Hankel matrices, determinants, and transforms.
- `PaperLib.Combinatorics.centralMomentSeq`, `PaperLib.Combinatorics.centralMomentFunctional`,
  `PaperLib.Combinatorics.centralHankelDet`, `PaperLib.Combinatorics.hankelGenFun`,
  `PaperLib.Combinatorics.momentGramMatrix`: central moment functionals, central Hankel
  determinants, and polynomial moment Gram matrices.

## Main results

- `PaperLib.PowerSeries.eq_invOfUnit_one`, `PaperLib.PowerSeries.subst_invOfUnit_one`,
  `PaperLib.PowerSeries.mul_mk_of_twoStep_rec`, `PaperLib.PowerSeries.mk_eq_of_twoStep_rec`,
  `PaperLib.PowerSeries.mul_mk_of_fourStep_rec`, `PaperLib.PowerSeries.mk_eq_of_fourStep_rec`,
  `PaperLib.PowerSeries.constantCoeff_derivative_eq_coeff_one`: unit-inverse identities and
  rational generating functions for linear recurrences.
- `PaperLib.Combinatorics.riordanMatrix_eq_zero_of_lt`,
  `PaperLib.Combinatorics.isLowerTriangular_riordanMatrix`,
  `PaperLib.Combinatorics.isRiordanPair_iff_derivative`,
  `PaperLib.Combinatorics.binomialRiordan_mul_appellRiordan_inv_g`,
  `PaperLib.Combinatorics.binomialRiordan_mul_appellRiordan_inv_f`: Riordan pair equivalences
  and Appell–binomial product formulas.
- `PaperLib.Combinatorics.coeff_centralTransform_eq_riordan_entry`,
  `PaperLib.Combinatorics.two_mul_X_mul_catalanSeriesRing`,
  `PaperLib.Combinatorics.centralBinom_genFun`,
  `PaperLib.Combinatorics.coeff_catalanSeriesRing_pow_mul_invSqrt`,
  `PaperLib.Combinatorics.centralTransform_eq_closedForm`,
  `PaperLib.Combinatorics.centralTransform_eq_closedForm_field`: closed form of Barry's central
  transform via Catalan and ballot convolution series.
- `PaperLib.Combinatorics.seqHankelMatrix_eq_polynomialHankelMatrix`,
  `PaperLib.Combinatorics.momentGramMatrix_eq_gram`,
  `PaperLib.Combinatorics.det_momentGramMatrix_eq_hankelDet`,
  `PaperLib.Combinatorics.det_centralMomentGram_eq_centralHankelDet`: Hankel–Gram correspondence
  and monic change-of-basis invariance.
- `PaperLib.Matrix.det_tridiag_step`: two-step recurrence for symmetric tridiagonal-bottom
  determinants.

## References

* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), Addison-Wesley, Chapters 5 and 7, ISBN 978-0-201-55802-9.
* [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Classics in Mathematics, Chapters 3 and 7,
  doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, Chapter 0 and
  Section 7.2, ISBN 978-0-521-54823-6.

## Tags

formal power series, linear recurrence, Riordan array, central transform, Catalan numbers,
Hankel determinant, Gram matrix, tridiagonal matrix
-/

public section

open PaperLib.Polynomial

open scoped PowerSeries Polynomial Matrix

/-! ### 1. Unit Inverses and Linear Recurrence Generating Functions -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-- Uniqueness of `PowerSeries.invOfUnit A 1` when `A(0) = 1` and `A * B = 1`. -/
theorem eq_invOfUnit_one {R : Type*} [Ring R] {A B : R⟦X⟧}
    (hA : constantCoeff A = 1) (hAB : A * B = 1) :
    invOfUnit A 1 = B := by
  have hA' : constantCoeff A = ((1 : Rˣ) : R) := by simpa using hA
  calc
    invOfUnit A 1 = invOfUnit A 1 * (A * B) := by rw [hAB, mul_one]
    _ = (invOfUnit A 1 * A) * B := (mul_assoc _ _ _).symm
    _ = B := by rw [invOfUnit_mul A 1 hA', one_mul]

private theorem constantCoeff_subst_eq_one {R : Type*} [CommRing R] {g φ : R⟦X⟧}
    (hg : constantCoeff g = 1) (hφ : constantCoeff φ = 0) :
    constantCoeff (g.subst φ) = 1 := by
  have h0 : MvPowerSeries.constantCoeff φ = 0 := hφ
  exact (constantCoeff_subst_of_constantCoeff_zero h0 g).trans (by simp [hg])

/-- Substitution commutes with `PowerSeries.invOfUnit g 1` when `g(0) = 1` and `φ(0) = 0`. -/
theorem subst_invOfUnit_one {R : Type*} [CommRing R] {g φ : R⟦X⟧}
    (hg : constantCoeff g = 1) (hφ : constantCoeff φ = 0) :
    (invOfUnit g 1).subst φ = invOfUnit (g.subst φ) 1 := by
  have hs : HasSubst φ := .of_constantCoeff_zero' hφ
  have hg' : constantCoeff g = ((1 : Rˣ) : R) := by simpa using hg
  have hmul : g.subst φ * (invOfUnit g 1).subst φ = 1 := by
    rw [← subst_mul hs, mul_invOfUnit g 1 hg', subst_one]
  exact (eq_invOfUnit_one (constantCoeff_subst_eq_one hg hφ) hmul).symm

/-- Cleared-denominator generating-function identity for `h : ℕ → R` satisfying
`h n = c₁ * h (n - 1) - c₂ * h (n - 2)` for `n ≥ 2`. -/
theorem mul_mk_of_twoStep_rec {R : Type*} [CommRing R] {h : ℕ → R} {c₁ c₂ : R}
    (hrec : ∀ n ≥ 2, h n = c₁ * h (n - 1) - c₂ * h (n - 2)) :
    (1 - C c₁ * X + C c₂ * X ^ 2) * mk h =
      C (h 0) + C (h 1 - c₁ * h 0) * X := by
  rw [PowerSeries.ext_iff]
  intro n
  have hmul :
      (1 - C c₁ * X + C c₂ * X ^ 2) * mk h =
        mk h - X * (C c₁ * mk h) + X ^ 2 * (C c₂ * mk h) := by ring
  rw [hmul]
  rcases n with _ | _ | m
  · simp
  · simp [coeff_X_pow_mul']
  · change coeff (m + 2) _ = coeff (m + 2) _
    have hL : coeff (m + 2)
        (mk h - X * (C c₁ * mk h) + X ^ 2 * (C c₂ * mk h)) =
        h (m + 2) - c₁ * h (m + 1) + c₂ * h m := by
      simp only [map_add, map_sub, coeff_mk, coeff_succ_X_mul, coeff_X_pow_mul, coeff_C_mul]
    have hR : coeff (m + 2)
        (C (h 0) + C (h 1 - c₁ * h 0) * X) = 0 := by
      nth_rw 1 [← pow_one X]
      rw [map_add, coeff_C, coeff_C_mul_X_pow,
        ite_eq_right (by omega : m + 2 ≠ 0), ite_eq_right (by omega : m + 2 ≠ 1), add_zero]
    rw [hL, hR]
    have h2 : h (m + 2) = c₁ * h (m + 1) - c₂ * h m := by simpa using hrec (m + 2) (by omega)
    linear_combination h2

/-- Rational generating-function identity for `h : ℕ → R` satisfying
`h n = c₁ * h (n - 1) - c₂ * h (n - 2)` for `n ≥ 2`. -/
theorem mk_eq_of_twoStep_rec {R : Type*} [CommRing R] {h : ℕ → R} {c₁ c₂ : R}
    (hrec : ∀ n ≥ 2, h n = c₁ * h (n - 1) - c₂ * h (n - 2)) :
    mk h =
      (C (h 0) + C (h 1 - c₁ * h 0) * X) *
        invOfUnit (1 - C c₁ * X + C c₂ * X ^ 2) 1 := by
  let D : R⟦X⟧ := 1 - C c₁ * X + C c₂ * X ^ 2
  have hD : constantCoeff D = ((1 : Rˣ) : R) := by simp [D]
  calc
    mk h = (D * mk h) * invOfUnit D 1 := by
      rw [mul_comm D, mul_assoc, mul_invOfUnit D 1 hD, mul_one]
    _ = _ := by rw [mul_mk_of_twoStep_rec hrec]

/-- Cleared-denominator generating-function identity for `h : ℕ → R` satisfying
`h n = c₁ * h (n - 1) - c₂ * h (n - 2) + c₃ * h (n - 3) - c₄ * h (n - 4)` for `n ≥ 4`. -/
theorem mul_mk_of_fourStep_rec {R : Type*} [CommRing R] {h : ℕ → R} {c₁ c₂ c₃ c₄ : R}
    (hrec : ∀ n ≥ 4,
      h n = c₁ * h (n - 1) - c₂ * h (n - 2) + c₃ * h (n - 3) - c₄ * h (n - 4)) :
    (1 - C c₁ * X + C c₂ * X ^ 2 - C c₃ * X ^ 3 + C c₄ * X ^ 4) * mk h =
      C (h 0) + C (h 1 - c₁ * h 0) * X +
        C (h 2 - c₁ * h 1 + c₂ * h 0) * X ^ 2 +
        C (h 3 - c₁ * h 2 + c₂ * h 1 - c₃ * h 0) * X ^ 3 := by
  let r1 : R := h 1 - c₁ * h 0
  let r2 : R := h 2 - c₁ * h 1 + c₂ * h 0
  let r3 : R := h 3 - c₁ * h 2 + c₂ * h 1 - c₃ * h 0
  have hrhs :
      C (h 0) + C (h 1 - c₁ * h 0) * X +
          C (h 2 - c₁ * h 1 + c₂ * h 0) * X ^ 2 +
          C (h 3 - c₁ * h 2 + c₂ * h 1 - c₃ * h 0) * X ^ 3 =
        C (h 0) + X * C r1 + X ^ 2 * C r2 + X ^ 3 * C r3 := by
    dsimp [r1, r2, r3]; ring
  rw [hrhs, PowerSeries.ext_iff]
  intro n
  have hmul :
      (1 - C c₁ * X + C c₂ * X ^ 2 - C c₃ * X ^ 3 + C c₄ * X ^ 4) * mk h =
        mk h - X * (C c₁ * mk h) + X ^ 2 * (C c₂ * mk h) -
          X ^ 3 * (C c₃ * mk h) + X ^ 4 * (C c₄ * mk h) := by ring
  rw [hmul]
  rcases n with _ | _ | _ | _ | m
  · simp
  · simp [coeff_X_pow_mul', r1]
  · simp [coeff_X_pow_mul', coeff_X, r2]
  · simp [coeff_X_pow_mul', coeff_X, r3]
  · change coeff (m + 4) _ = coeff (m + 4) _
    have hm2 : m + 4 = (m + 2) + 2 := by omega
    have hm3 : m + 4 = (m + 1) + 3 := by omega
    have hL : coeff (m + 4)
        (mk h - X * (C c₁ * mk h) + X ^ 2 * (C c₂ * mk h) -
          X ^ 3 * (C c₃ * mk h) + X ^ 4 * (C c₄ * mk h)) =
        h (m + 4) - c₁ * h (m + 3) + c₂ * h (m + 2) - c₃ * h (m + 1) + c₄ * h m := by
      simp only [map_add, map_sub, coeff_mk, coeff_succ_X_mul, coeff_X_pow_mul, coeff_C_mul]
      rw [hm2, coeff_X_pow_mul, coeff_C_mul, coeff_mk,
        hm3, coeff_X_pow_mul, coeff_C_mul, coeff_mk,
        show m + 1 + 3 = m + 4 by omega]
    have hR : coeff (m + 4)
        (C (h 0) + X * C r1 + X ^ 2 * C r2 + X ^ 3 * C r3) = 0 := by
      simp only [map_add, coeff_succ_X_mul]
      rw [hm2, coeff_X_pow_mul, hm3, coeff_X_pow_mul]
      simp only [coeff_C, ite_eq_right (by omega : m + 1 + 3 ≠ 0),
        ite_eq_right (by omega : m + 3 ≠ 0), ite_eq_right (by omega : m + 2 ≠ 0),
        ite_eq_right (by omega : m + 1 ≠ 0), add_zero]
    rw [hL, hR]
    have h4 : h (m + 4) = c₁ * h (m + 3) - c₂ * h (m + 2) + c₃ * h (m + 1) - c₄ * h m := by
      simpa using hrec (m + 4) (by omega)
    linear_combination h4

/-- Rational generating-function identity for `h : ℕ → R` satisfying
`h n = c₁ * h (n - 1) - c₂ * h (n - 2) + c₃ * h (n - 3) - c₄ * h (n - 4)` for `n ≥ 4`. -/
theorem mk_eq_of_fourStep_rec {R : Type*} [CommRing R] {h : ℕ → R} {c₁ c₂ c₃ c₄ : R}
    (hrec : ∀ n ≥ 4,
      h n = c₁ * h (n - 1) - c₂ * h (n - 2) + c₃ * h (n - 3) - c₄ * h (n - 4)) :
    mk h =
      (C (h 0) + C (h 1 - c₁ * h 0) * X +
        C (h 2 - c₁ * h 1 + c₂ * h 0) * X ^ 2 +
        C (h 3 - c₁ * h 2 + c₂ * h 1 - c₃ * h 0) * X ^ 3) *
        invOfUnit
          (1 - C c₁ * X + C c₂ * X ^ 2 - C c₃ * X ^ 3 + C c₄ * X ^ 4) 1 := by
  let D : R⟦X⟧ :=
    1 - C c₁ * X + C c₂ * X ^ 2 - C c₃ * X ^ 3 + C c₄ * X ^ 4
  have hD : constantCoeff D = ((1 : Rˣ) : R) := by simp [D]
  calc
    mk h = (D * mk h) * invOfUnit D 1 := by
      rw [mul_comm D, mul_assoc, mul_invOfUnit D 1 hD, mul_one]
    _ = _ := by rw [mul_mk_of_fourStep_rec hrec]

/-- Over any commutative semiring, the constant coefficient of `d⁄dX f` equals `[X¹] f`. -/
theorem constantCoeff_derivative_eq_coeff_one {R : Type*} [CommSemiring R] (f : R⟦X⟧) :
    constantCoeff (derivative f) = coeff 1 f := by
  simpa using coeff_derivative f 0

end PaperLib.PowerSeries

/-! ### 2. Riordan Pairs, Central Transform, Hankel Transform, and Moment Gram Matrices -/

namespace PaperLib.Combinatorics

open _root_.Combinatorics

section Riordan

/-- Infinite matrix `([Xⁿ](d * f ^ k))_{n, k ≥ 0}` associated with formal power series `d, f`. -/
noncomputable def riordanMatrix {R : Type*} [Semiring R] (d f : R⟦X⟧) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ PowerSeries.coeff n (d * f ^ k)

/-- Unfolding formula for `riordanMatrix`. -/
theorem riordanMatrix_def {R : Type*} [Semiring R] (d f : R⟦X⟧) :
    riordanMatrix d f = Matrix.of fun n k ↦ PowerSeries.coeff n (d * f ^ k) := by rfl

/-- Entry evaluation for `riordanMatrix`. -/
@[simp, grind =]
theorem riordanMatrix_apply {R : Type*} [Semiring R] (d f : R⟦X⟧) (n k : ℕ) :
    riordanMatrix d f n k = PowerSeries.coeff n (d * f ^ k) := by rfl

/-- Above-diagonal entries of `riordanMatrix d f` vanish whenever `f(0) = 0`. -/
theorem riordanMatrix_eq_zero_of_lt {R : Type*} [Semiring R] {d f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {n k : ℕ} (h : n < k) :
    riordanMatrix d f n k = 0 := by
  rw [riordanMatrix_apply]
  refine PowerSeries.coeff_of_lt_order n ((Nat.cast_lt.mpr h).trans_le ?_)
  calc
    (k : ℕ∞) = 0 + (k : ℕ∞) := (zero_add _).symm
    _ ≤ d.order + (f ^ k).order :=
      add_le_add zero_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf)
    _ ≤ (d * f ^ k).order := PowerSeries.le_order_mul d _

/-- When `f(0) = 0`, `riordanMatrix d f` is lower triangular. -/
theorem isLowerTriangular_riordanMatrix {R : Type*} [Semiring R] {d f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    (riordanMatrix d f).IsLowerTriangular :=
  fun _ _ hij ↦ riordanMatrix_eq_zero_of_lt hf (OrderDual.toDual_lt_toDual.mp hij)

/-- Predicate stating that `(d, f)` defines a (not necessarily proper) Riordan array: `f(0) = 0`
and `[X¹] f` is a unit in `R`. -/
structure IsRiordanPair {R : Type*} [Semiring R] (d f : R⟦X⟧) : Prop where
  /-- Vanishing of `f(0)`. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 0
  /-- Invertibility of `[X¹] f` in `R`. -/
  isUnit_coeff_one_f : IsUnit (PowerSeries.coeff 1 f)

/-- Characterization of `PaperLib.Combinatorics.IsRiordanPair`. -/
@[grind =]
theorem isRiordanPair_iff {R : Type*} [Semiring R] {d f : R⟦X⟧} :
    IsRiordanPair d f ↔ PowerSeries.constantCoeff f = 0 ∧ IsUnit (PowerSeries.coeff 1 f) :=
  ⟨fun h ↦ ⟨h.constantCoeff_f, h.isUnit_coeff_one_f⟩,
    fun h ↦ ⟨h.1, h.2⟩⟩

/-- Propositional unfolding of `PaperLib.Combinatorics.IsRiordanPair`. -/
theorem isRiordanPair_def {R : Type*} [Semiring R] (d f : R⟦X⟧) :
    IsRiordanPair d f = (PowerSeries.constantCoeff f = 0 ∧ IsUnit (PowerSeries.coeff 1 f)) :=
  propext isRiordanPair_iff

/-- Equivalence between `PaperLib.Combinatorics.IsRiordanPair d f` and `f(0) = 0` with `f'(0)`
invertible. -/
theorem isRiordanPair_iff_derivative {R : Type*} [CommRing R] {d f : R⟦X⟧} :
    IsRiordanPair d f ↔
      PowerSeries.constantCoeff f = 0 ∧
        IsUnit (PowerSeries.constantCoeff (PowerSeries.derivative f)) := by
  rw [isRiordanPair_iff, PaperLib.PowerSeries.constantCoeff_derivative_eq_coeff_one]

/-- Predicate stating that `(d, f)` defines a proper Riordan array (`d(0)` also invertible). -/
def IsProperRiordanPair {R : Type*} [Semiring R] (d f : R⟦X⟧) : Prop :=
  IsRiordanPair d f ∧ IsUnit (PowerSeries.constantCoeff d)

/-- Definitional unfolding of `PaperLib.Combinatorics.IsProperRiordanPair`. -/
theorem isProperRiordanPair_def {R : Type*} [Semiring R] (d f : R⟦X⟧) :
    IsProperRiordanPair d f = (IsRiordanPair d f ∧ IsUnit (PowerSeries.constantCoeff d)) := by rfl

/-- Characterization of `PaperLib.Combinatorics.IsProperRiordanPair`. -/
@[grind =]
theorem isProperRiordanPair_iff {R : Type*} [Semiring R] {d f : R⟦X⟧} :
    IsProperRiordanPair d f ↔ IsRiordanPair d f ∧ IsUnit (PowerSeries.constantCoeff d) := by rfl

/-- Bundle a proper Riordan pair `(d, f)` into `Combinatorics.RiordanArray R`. -/
noncomputable def IsProperRiordanPair.toRiordanArray {R : Type*} [CommRing R] {d f : R⟦X⟧}
    (h : IsProperRiordanPair d f) : RiordanArray R where
  g := d
  f := f
  isUnit_constantCoeff_g := h.2
  constantCoeff_f := h.1.constantCoeff_f
  isUnit_coeff_one_f := h.1.isUnit_coeff_one_f

/-- First power series of `h.toRiordanArray`. -/
@[simp, grind =]
theorem IsProperRiordanPair.toRiordanArray_g {R : Type*} [CommRing R] {d f : R⟦X⟧}
    (h : IsProperRiordanPair d f) : h.toRiordanArray.g = d := by rfl

/-- Second power series of `h.toRiordanArray`. -/
@[simp, grind =]
theorem IsProperRiordanPair.toRiordanArray_f {R : Type*} [CommRing R] {d f : R⟦X⟧}
    (h : IsProperRiordanPair d f) : h.toRiordanArray.f = f := by rfl

/-- The infinite matrix of `h.toRiordanArray` coincides with `riordanMatrix d f`. -/
@[simp]
theorem IsProperRiordanPair.toRiordanArray_toMatrix {R : Type*} [CommRing R] {d f : R⟦X⟧}
    (h : IsProperRiordanPair d f) : h.toRiordanArray.toMatrix = riordanMatrix d f := by
  ext n k; simp [RiordanArray.entry_def]

/-- Every `D : RiordanArray R` satisfies `IsProperRiordanPair D.g D.f`. -/
theorem riordanArray_isProperRiordanPair {R : Type*} [CommRing R]
    (D : RiordanArray R) : IsProperRiordanPair D.g D.f :=
  ⟨⟨D.constantCoeff_f, D.isUnit_coeff_one_f⟩, D.isUnit_constantCoeff_g⟩

/-- The infinite matrix `D.toMatrix` equals `riordanMatrix D.g D.f`. -/
theorem riordanArray_toMatrix_eq_riordanMatrix {R : Type*} [CommRing R]
    (D : RiordanArray R) : D.toMatrix = riordanMatrix D.g D.f := by
  ext n k; simp [RiordanArray.entry_def]

/-- Canonical equivalence between proper Riordan pairs `(d, f)` and `RiordanArray R`. -/
noncomputable def properRiordanEquiv (R : Type*) [CommRing R] :
    { p : R⟦X⟧ × R⟦X⟧ // IsProperRiordanPair p.1 p.2 } ≃ RiordanArray R where
  toFun p := p.property.toRiordanArray
  invFun D := ⟨(D.g, D.f), riordanArray_isProperRiordanPair D⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := RiordanArray.ext rfl rfl

/-- Unfolding formula for `properRiordanEquiv`. -/
theorem properRiordanEquiv_def (R : Type*) [CommRing R]
    (p : { p : R⟦X⟧ × R⟦X⟧ // IsProperRiordanPair p.1 p.2 }) :
    properRiordanEquiv R p = p.property.toRiordanArray := by rfl

/-- Infinite matrix evaluation under `properRiordanEquiv`. -/
@[simp, grind =]
theorem properRiordanEquiv_apply_toMatrix (R : Type*) [CommRing R]
    (p : { p : R⟦X⟧ × R⟦X⟧ // IsProperRiordanPair p.1 p.2 }) :
    (properRiordanEquiv R p).toMatrix = riordanMatrix p.val.1 p.val.2 :=
  p.property.toRiordanArray_toMatrix

/-- Normalized Appell Riordan array `(g, X)` associated with `g ∈ R⟦X⟧` satisfying `g(0) = 1`. -/
noncomputable def appellRiordan {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) : RiordanArray R :=
  RiordanArray.appellOf g (by rw [hg]; exact isUnit_one)

/-- Unfolding formula for `appellRiordan`. -/
theorem appellRiordan_def {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) :
    appellRiordan g hg = RiordanArray.appellOf g (by rw [hg]; exact isUnit_one) := by
  rfl

/-- First generating series of `appellRiordan g hg`. -/
@[simp, grind =]
theorem appellRiordan_g {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) : (appellRiordan g hg).g = g := by rfl

/-- Second generating series of `appellRiordan g hg`. -/
@[simp, grind =]
theorem appellRiordan_f {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) : (appellRiordan g hg).f = PowerSeries.X := by rfl

/-- First generating series of `(appellRiordan g hg)⁻¹` is `PowerSeries.invOfUnit g 1`. -/
@[simp, grind =]
theorem appellRiordan_inv_g {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) :
    (appellRiordan g hg)⁻¹.g = PowerSeries.invOfUnit g 1 := by
  have hu : IsUnit (PowerSeries.constantCoeff g) := by rw [hg]; exact isUnit_one
  rw [appellRiordan_def, RiordanArray.appellOf_inv, RiordanArray.appellOf_g]
  exact congrArg _ (Units.ext (hu.unit_spec.trans hg))

/-- Second generating series of `(appellRiordan g hg)⁻¹` is `PowerSeries.X`. -/
@[grind =]
theorem appellRiordan_inv_f {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) :
    (appellRiordan g hg)⁻¹.f = PowerSeries.X := by
  rw [appellRiordan_def, RiordanArray.appellOf_inv, RiordanArray.appellOf_f]

private theorem invOneSubX_eq_invOfUnit (R : Type*) [CommRing R] :
    invOneSubX R = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 :=
  (PaperLib.PowerSeries.eq_invOfUnit_one (by simp) (one_sub_X_mul_invOneSubX R)).symm

/-- The binomial Riordan array `(1 / (1 - X), X / (1 - X))`. -/
noncomputable def binomialRiordan {R : Type*} [CommRing R] : RiordanArray R :=
  RiordanArray.pascal R

/-- Unfolding formula for `binomialRiordan`. -/
theorem binomialRiordan_def {R : Type*} [CommRing R] :
    (binomialRiordan : RiordanArray R) = RiordanArray.pascal R := by rfl

/-- First generating series of `binomialRiordan`. -/
@[simp, grind =]
theorem binomialRiordan_g {R : Type*} [CommRing R] :
    (binomialRiordan : RiordanArray R).g =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
  rw [binomialRiordan_def, RiordanArray.pascal_g, invOneSubX_eq_invOfUnit]

/-- Second generating series of `binomialRiordan`. -/
@[simp, grind =]
theorem binomialRiordan_f {R : Type*} [CommRing R] :
    (binomialRiordan : RiordanArray R).f =
      PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
  rw [binomialRiordan_def, RiordanArray.pascal_f, invOneSubX_eq_invOfUnit]

/-- First generating series of `binomialRiordan * (appellRiordan g hg)⁻¹`. -/
@[grind =]
theorem binomialRiordan_mul_appellRiordan_inv_g {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) :
    (binomialRiordan * (appellRiordan g hg)⁻¹).g =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
        PowerSeries.invOfUnit
          (g.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1)) 1 := by
  rw [RiordanArray.mul_g, binomialRiordan_g, binomialRiordan_f, appellRiordan_inv_g,
    PaperLib.PowerSeries.subst_invOfUnit_one hg (by simp)]

/-- Second generating series of `binomialRiordan * (appellRiordan g hg)⁻¹`. -/
@[grind =]
theorem binomialRiordan_mul_appellRiordan_inv_f {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 1) :
    (binomialRiordan * (appellRiordan g hg)⁻¹).f =
      PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
  rw [RiordanArray.mul_f, appellRiordan_inv_f,
    PowerSeries.subst_X binomialRiordan.hasSubst_f, binomialRiordan_f]

end Riordan

/-! ### 3. Barry's Central Transform and Catalan Closed Form -/

section CentralTransform

/-- Barry's central transform `𝒞(g)` of `g ∈ R⟦X⟧`, whose `n`-th coefficient is
`[X^{2n}] ((1 - X)⁻¹ · PowerSeries.invOfUnit (g(X / (1 - X))) 1 · (X / (1 - X))ⁿ)`. When
`g(0) = 1`, `PowerSeries.invOfUnit (g(X / (1 - X))) 1` equals `g(X / (1 - X))⁻¹`. -/
noncomputable def centralTransform {R : Type*} [CommRing R] (g : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    PowerSeries.coeff (2 * n)
      (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
        PowerSeries.invOfUnit
          (g.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1)) 1 *
        (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ n)

/-- Unfolding formula for `centralTransform`. -/
theorem centralTransform_def {R : Type*} [CommRing R] (g : R⟦X⟧) :
    centralTransform g =
      PowerSeries.mk fun n ↦
        PowerSeries.coeff (2 * n)
          (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
            PowerSeries.invOfUnit
              (g.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1)) 1 *
            (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ n) := by rfl

/-- Coefficient extraction for `centralTransform`. -/
@[grind =]
theorem coeff_centralTransform {R : Type*} [CommRing R] (g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (centralTransform g) =
      PowerSeries.coeff (2 * n)
        (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
          PowerSeries.invOfUnit
            (g.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1)) 1 *
          (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ n) :=
  PowerSeries.coeff_mk n _

/-- For `g(0) = 1`, `[Xⁿ] centralTransform g` is the `(2n, n)`-entry of
`binomialRiordan * (appellRiordan g hg)⁻¹`. -/
theorem coeff_centralTransform_eq_riordan_entry {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) (n : ℕ) :
    PowerSeries.coeff n (centralTransform g) =
      (binomialRiordan * (appellRiordan g hg)⁻¹).entry (2 * n) n := by
  rw [RiordanArray.entry_def, binomialRiordan_mul_appellRiordan_inv_g,
    binomialRiordan_mul_appellRiordan_inv_f, coeff_centralTransform]

/-- For `g(0) = 1`, the constant coefficient of `centralTransform g` is `1`. -/
@[simp, grind =]
theorem constantCoeff_centralTransform {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.constantCoeff (centralTransform g) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_centralTransform_eq_riordan_entry hg 0,
    RiordanArray.entry_def, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    binomialRiordan_mul_appellRiordan_inv_g g hg]
  simp

/-- Over any commutative ring `R` in which `2` is invertible, `2 X c(X) = 1 - √(1 - 4 X)`. -/
theorem two_mul_X_mul_catalanSeriesRing (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * catalanSeriesRing R = 1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X) := by
  rw [PowerSeries.posSqrt_one_sub_four_mul_X (R := R), ← catalanSeriesRing_def]; ring

/-- Generating function of central binomial coefficients:
`∑_{n ≥ 0} binom(2n, n) X^n = 1 / √(1 - 4 X)`. -/
theorem centralBinom_genFun (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (PowerSeries.mk fun n ↦ (Nat.centralBinom n : R)) =
      PowerSeries.invOfUnit (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) 1 := by
  let S : R⟦X⟧ := PowerSeries.posSqrt (1 - 4 * PowerSeries.X)
  have hder : 2 * S * PowerSeries.derivative S = -4 := by
    rw [PowerSeries.derivative_posSqrt (by simp), map_sub, PowerSeries.derivative_one,
      ← map_ofNat PowerSeries.C 4, Derivation.leibniz, PowerSeries.derivative_C,
      PowerSeries.derivative_X]
    simp
  have hC2 : PowerSeries.C (⅟(2 : R)) * (2 : R⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, invOf_mul_self, map_one]
  let B : R⟦X⟧ := -PowerSeries.C (⅟(2 : R)) * PowerSeries.derivative S
  have hSB : S * B = 1 := by
    dsimp [B]
    calc
      S * (-PowerSeries.C (⅟(2 : R)) * PowerSeries.derivative S)
          = (PowerSeries.C (⅟(2 : R)) * 2) *
              (S * (-PowerSeries.C (⅟(2 : R)) * PowerSeries.derivative S)) := by rw [hC2, one_mul]
      _ = (-PowerSeries.C (⅟(2 : R)) ^ 2) * (2 * S * PowerSeries.derivative S) := by ring
      _ = (-PowerSeries.C (⅟(2 : R)) ^ 2) * (-4) := by rw [hder]
      _ = (PowerSeries.C (⅟(2 : R)) * 2) ^ 2 := by ring
      _ = 1 := by rw [hC2, one_pow]
  have hmkB : (PowerSeries.mk fun n ↦ (Nat.centralBinom n : R)) = B := by
    ext n
    rw [PowerSeries.coeff_mk]
    dsimp [B, S]
    rw [neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_succ_posSqrt_one_sub_four_mul_X]
    have hcb : ((Nat.centralBinom n : ℕ) : R) = ((n + 1 : ℕ) : R) * (catalan n : R) := by
      rw [← succ_mul_catalan_eq_centralBinom n, Nat.cast_mul]
    rw [hcb]
    calc
      (((n + 1 : ℕ) : R) * (catalan n : R))
          = (⅟(2 : R) * 2) * (((n + 1 : ℕ) : R) * (catalan n : R)) := by
            rw [invOf_mul_self, one_mul]
      _ = -(⅟(2 : R) * (-(2 : R) * (catalan n : R) * ((n : R) + 1))) := by push_cast; ring
  rw [hmkB, PaperLib.PowerSeries.eq_invOfUnit_one (by simp [S]) hSB]

/-- Ballot-number coefficient formula `[Xᵐ] (c(X)ʳ / √(1 - 4 X)) = binom(2m + r, m)`. -/
theorem coeff_catalanSeriesRing_pow_mul_invSqrt {R : Type*} [CommRing R] [Invertible (2 : R)] :
    ∀ m r : ℕ,
      PowerSeries.coeff m
        (catalanSeriesRing R ^ r *
          PowerSeries.invOfUnit (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) 1) =
        ((2 * m + r).choose m : R) := by
  let F : ℕ → R⟦X⟧ := fun r ↦
    catalanSeriesRing R ^ r *
      PowerSeries.invOfUnit (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) 1
  change ∀ m r : ℕ, PowerSeries.coeff m (F r) = ((2 * m + r).choose m : R)
  have hrec : ∀ r : ℕ, F (r + 1) = F r + PowerSeries.X * F (r + 2) := fun r ↦ by
    dsimp [F]
    calc
      catalanSeriesRing R ^ (r + 1) *
            PowerSeries.invOfUnit (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) 1
          = catalanSeriesRing R ^ r * (1 + PowerSeries.X * catalanSeriesRing R ^ 2) *
              PowerSeries.invOfUnit (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) 1 := by
            rw [pow_succ, ← catalanSeriesRing_eq R]
      _ = F r + PowerSeries.X * F (r + 2) := by dsimp [F]; ring
  intro m
  induction m with
  | zero => intro r; dsimp [F]; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
  | succ m ih =>
    intro r
    induction r with
    | zero =>
      dsimp [F]
      rw [pow_zero, one_mul, ← centralBinom_genFun R, PowerSeries.coeff_mk,
        Nat.centralBinom_eq_two_mul_choose]
    | succ r ihr =>
      rw [hrec r, map_add, PowerSeries.coeff_succ_X_mul, ihr, ih (r + 2), ← Nat.cast_add]
      congr 1
      calc
        (2 * (m + 1) + r).choose (m + 1) + (2 * m + (r + 2)).choose m
            = (2 * m + r + 2).choose m + (2 * m + r + 2).choose (m + 1) := by
              rw [show 2 * (m + 1) + r = 2 * m + r + 2 by omega,
                show 2 * m + (r + 2) = 2 * m + r + 2 by omega, add_comm]
        _ = (2 * m + r + 2 + 1).choose (m + 1) := (Nat.choose_succ_succ _ _).symm
        _ = (2 * (m + 1) + (r + 1)).choose (m + 1) := by
              rw [show 2 * m + r + 2 + 1 = 2 * (m + 1) + (r + 1) by omega]

/-- Closed form of Barry's central transform over any commutative ring `R` in which `2` is
invertible: for `g(0) = 1`, `centralTransform g = (√(1 - 4 X) · g(X c(X)²))⁻¹`. -/
theorem centralTransform_eq_closedForm {R : Type*} [CommRing R] [Invertible (2 : R)] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    centralTransform g =
      PowerSeries.invOfUnit
        (PowerSeries.posSqrt (1 - 4 * PowerSeries.X) *
          g.subst (PowerSeries.X * catalanSeriesRing R ^ 2)) 1 := by
  -- Step 1: Invert `g` and factor the closed form into `S⁻¹ * d(X c(X)²)`.
  let d : R⟦X⟧ := PowerSeries.invOfUnit g 1
  let S : R⟦X⟧ := PowerSeries.posSqrt (1 - 4 * PowerSeries.X)
  let P := RiordanArray.pascal R
  have hd_sub_P :
      PowerSeries.invOfUnit
          (g.subst (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1)) 1 =
        d.subst P.f := by
    rw [RiordanArray.pascal_f, invOneSubX_eq_invOfUnit]
    exact (PaperLib.PowerSeries.subst_invOfUnit_one hg (by simp)).symm
  have hRHS_prod :
      PowerSeries.invOfUnit (S * g.subst (PowerSeries.X * catalanSeriesRing R ^ 2)) 1 =
        PowerSeries.invOfUnit S 1 * d.subst (PowerSeries.X * catalanSeriesRing R ^ 2) := by
    let ψ : R⟦X⟧ := PowerSeries.X * catalanSeriesRing R ^ 2
    have hψ : PowerSeries.constantCoeff ψ = 0 := by simp [ψ]
    have hsψ : PowerSeries.HasSubst ψ := .of_constantCoeff_zero' hψ
    have hg' : PowerSeries.constantCoeff g = ((1 : Rˣ) : R) := by simpa using hg
    have hgd : g.subst ψ * d.subst ψ = 1 := by
      rw [← PowerSeries.subst_mul hsψ, PowerSeries.mul_invOfUnit g 1 hg', PowerSeries.subst_one]
    have hc : PowerSeries.constantCoeff (g.subst ψ) = 1 :=
      PaperLib.PowerSeries.constantCoeff_subst_eq_one hg hψ
    have hS1 : S * PowerSeries.invOfUnit S 1 = 1 :=
      PowerSeries.mul_invOfUnit S 1 (by simp [S])
    have hc_prod : PowerSeries.constantCoeff (S * g.subst ψ) = 1 := by
      rw [map_mul, hc, mul_one]; simp [S]
    refine PaperLib.PowerSeries.eq_invOfUnit_one hc_prod ?_
    calc
      (S * g.subst ψ) * (PowerSeries.invOfUnit S 1 * d.subst ψ)
          = (S * PowerSeries.invOfUnit S 1) * (g.subst ψ * d.subst ψ) := by ring
      _ = 1 := by rw [hS1, hgd, mul_one]
  let C_arr : RiordanArray R :=
    { g := PowerSeries.invOfUnit S 1
      f := PowerSeries.X * catalanSeriesRing R ^ 2
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp }
  rw [hRHS_prod]
  ext n
  rw [coeff_centralTransform, hd_sub_P]
  -- Step 2: Expand the `(2n)`-th coefficient of the Pascal–Appell product via FTRA.
  have hLHS :
      PowerSeries.coeff (2 * n)
          (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * d.subst P.f *
            (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ n) =
        ∑ k ∈ Finset.range (n + 1), ((2 * n).choose (n - k) : R) * PowerSeries.coeff k d := by
    have hPf : PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 = P.f := by
      rw [RiordanArray.pascal_f, invOneSubX_eq_invOfUnit]
    have hPg : PowerSeries.invOfUnit (1 - PowerSeries.X) 1 = P.g := by
      rw [RiordanArray.pascal_g, invOneSubX_eq_invOfUnit]
    have hsub : d.subst P.f * P.f ^ n = (PowerSeries.X ^ n * d).subst P.f := by
      rw [PowerSeries.subst_mul P.hasSubst_f, PowerSeries.subst_pow P.hasSubst_f,
        PowerSeries.subst_X P.hasSubst_f, mul_comm]
    rw [hPf, hPg, mul_assoc, hsub, ← P.ltMulVec_toMatrix_apply (PowerSeries.X ^ n * d) (2 * n),
      show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add]
    have hz : ∑ j ∈ Finset.range n,
        P.entry (2 * n) j * PowerSeries.coeff j (PowerSeries.X ^ n * d) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)),
        mul_zero]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [RiordanArray.pascal_entry, ← Nat.choose_symm (by omega : n + k ≤ 2 * n),
      show 2 * n - (n + k) = n - k by omega, add_comm n k, PowerSeries.coeff_X_pow_mul]
  -- Step 3: Expand the `n`-th coefficient of `S⁻¹ * d(X c(X)²)` via the Catalan Riordan array.
  have hRHS :
      PowerSeries.coeff n (PowerSeries.invOfUnit S 1 *
          d.subst (PowerSeries.X * catalanSeriesRing R ^ 2)) =
        ∑ k ∈ Finset.range (n + 1), ((2 * n).choose (n - k) : R) * PowerSeries.coeff k d := by
    change PowerSeries.coeff n (C_arr.g * d.subst C_arr.f) = _
    rw [← C_arr.ltMulVec_toMatrix_apply d n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 1
    rw [RiordanArray.entry_def]
    dsimp [C_arr, S]
    have hpow :
        PowerSeries.invOfUnit (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) 1 *
            (PowerSeries.X * catalanSeriesRing R ^ 2) ^ k =
          PowerSeries.X ^ k *
            (catalanSeriesRing R ^ (2 * k) *
              PowerSeries.invOfUnit (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) 1) := by
      rw [mul_pow, ← pow_mul]; ring
    rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_left hk_le,
      coeff_catalanSeriesRing_pow_mul_invSqrt (n - k) (2 * k),
      show 2 * (n - k) + 2 * k = 2 * n by omega]
  rw [hLHS, hRHS]

/-- Field specialization of `PaperLib.Combinatorics.centralTransform_eq_closedForm` over a field `K`
in which `2` is invertible, written using formal power-series inversion `⁻¹`. -/
theorem centralTransform_eq_closedForm_field {K : Type*} [Field K] [Invertible (2 : K)] {g : K⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    centralTransform g =
      (PowerSeries.posSqrt (1 - 4 * PowerSeries.X) *
        g.subst (PowerSeries.X * catalanSeriesRing K ^ 2))⁻¹ := by
  rw [centralTransform_eq_closedForm hg]
  let ψ : K⟦X⟧ := PowerSeries.X * catalanSeriesRing K ^ 2
  have hψ : PowerSeries.constantCoeff ψ = 0 := by simp [ψ]
  have hsub : PowerSeries.constantCoeff (g.subst ψ) = 1 :=
    PaperLib.PowerSeries.constantCoeff_subst_eq_one hg hψ
  have h1 :
      PowerSeries.constantCoeff
        (PowerSeries.posSqrt (1 - 4 * PowerSeries.X) * g.subst ψ) = ((1 : Kˣ) : K) := by
    simp [hsub]
  rw [PowerSeries.invOfUnit_eq' _ 1 h1]

end CentralTransform

/-! ### 4. Hankel Transform and Central Moment Functional -/

section HankelTransform

/-- The `(n + 1) × (n + 1)` Hankel matrix `(μ (i + j))_{0 ≤ i, j ≤ n}` of `μ : ℕ → R`. -/
def seqHankelMatrix {R : Type*} (μ : ℕ → R) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ μ ((i : ℕ) + (j : ℕ))

/-- Unfolding formula for `seqHankelMatrix`. -/
theorem seqHankelMatrix_def {R : Type*} (μ : ℕ → R) (n : ℕ) :
    seqHankelMatrix μ n = Matrix.of fun i j : Fin (n + 1) ↦ μ ((i : ℕ) + (j : ℕ)) := by rfl

/-- Entry evaluation for `seqHankelMatrix`. -/
@[simp, grind =]
theorem seqHankelMatrix_apply {R : Type*} (μ : ℕ → R) (n : ℕ) (i j : Fin (n + 1)) :
    seqHankelMatrix μ n i j = μ ((i : ℕ) + (j : ℕ)) := by rfl

/-- Every `seqHankelMatrix μ n` is symmetric. -/
theorem isSymm_seqHankelMatrix {R : Type*} (μ : ℕ → R) (n : ℕ) :
    (seqHankelMatrix μ n).IsSymm := by ext i j; simp [add_comm]

/-- Agreement of `seqHankelMatrix μ n` with `PaperLib.Polynomial.hankelMatrix` at size `n + 1`. -/
theorem seqHankelMatrix_eq_polynomialHankelMatrix {R : Type*} [Semiring R] (μ : ℕ → R) (n : ℕ) :
    seqHankelMatrix μ n = hankelMatrix (momentFunctional μ) (n + 1) := by
  ext i j; simp

/-- The `n`-th Hankel determinant `det (μ_{i + j})_{0 ≤ i, j ≤ n}` of `μ : ℕ → R`. -/
def hankelDet {R : Type*} [CommRing R] (μ : ℕ → R) (n : ℕ) : R :=
  (seqHankelMatrix μ n).det

/-- Unfolding formula for `hankelDet`. -/
theorem hankelDet_def {R : Type*} [CommRing R] (μ : ℕ → R) (n : ℕ) :
    hankelDet μ n = (seqHankelMatrix μ n).det := by rfl

/-- Zeroth Hankel determinant: `hankelDet μ 0 = μ 0`. -/
@[simp, grind =]
theorem hankelDet_zero {R : Type*} [CommRing R] (μ : ℕ → R) : hankelDet μ 0 = μ 0 := by
  rw [hankelDet_def, Matrix.det_fin_one]; simp

/-- First Hankel determinant: `hankelDet μ 1 = μ 0 * μ 2 - μ 1 ^ 2`. -/
theorem hankelDet_one {R : Type*} [CommRing R] (μ : ℕ → R) :
    hankelDet μ 1 = μ 0 * μ 2 - μ 1 ^ 2 := by
  rw [hankelDet_def, Matrix.det_fin_two]
  simp only [seqHankelMatrix_apply, Fin.val_zero, Fin.val_one]; ring

/-- The Hankel transform `n ↦ hankelDet μ n` of `μ : ℕ → R`. -/
def hankelTransform {R : Type*} [CommRing R] (μ : ℕ → R) : ℕ → R := hankelDet μ

/-- Unfolding formula for `hankelTransform`. -/
theorem hankelTransform_def {R : Type*} [CommRing R] (μ : ℕ → R) :
    hankelTransform μ = hankelDet μ := by rfl

/-- Evaluation of `hankelTransform`. -/
@[grind =]
theorem hankelTransform_apply {R : Type*} [CommRing R] (μ : ℕ → R) (n : ℕ) :
    hankelTransform μ n = hankelDet μ n := by rfl

/-- Central-transform moment sequence `μ_n(g) = [z^n] centralTransform g`. -/
noncomputable def centralMomentSeq {R : Type*} [CommRing R] (g : R⟦X⟧) : ℕ → R :=
  fun n ↦ PowerSeries.coeff n (centralTransform g)

/-- Unfolding formula for `centralMomentSeq`. -/
theorem centralMomentSeq_def {R : Type*} [CommRing R] (g : R⟦X⟧) :
    centralMomentSeq g = fun n ↦ PowerSeries.coeff n (centralTransform g) := by rfl

/-- Evaluation of `centralMomentSeq`. -/
@[grind =]
theorem centralMomentSeq_apply {R : Type*} [CommRing R] (g : R⟦X⟧) (n : ℕ) :
    centralMomentSeq g n = PowerSeries.coeff n (centralTransform g) := by rfl

/-- For `g(0) = 1`, zeroth central moment `μ_0(g) = 1`. -/
@[simp, grind =]
theorem centralMomentSeq_zero {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    centralMomentSeq g 0 = 1 := by
  rw [centralMomentSeq_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_centralTransform hg]

/-- The `R`-linear moment functional `ℒ : R[X] →ₗ[R] R` sending `X^n` to `μ_n(g)`. -/
noncomputable def centralMomentFunctional {R : Type*} [CommRing R] (g : R⟦X⟧) : R[X] →ₗ[R] R :=
  PaperLib.Polynomial.momentFunctional (centralMomentSeq g)

/-- Unfolding formula for `centralMomentFunctional`. -/
theorem centralMomentFunctional_def {R : Type*} [CommRing R] (g : R⟦X⟧) :
    centralMomentFunctional g = PaperLib.Polynomial.momentFunctional (centralMomentSeq g) := by rfl

/-- Evaluation of `centralMomentFunctional g` on `X^n`. -/
@[simp, grind =]
theorem centralMomentFunctional_X_pow {R : Type*} [CommRing R] (g : R⟦X⟧) (n : ℕ) :
    centralMomentFunctional g (Polynomial.X ^ n) = PowerSeries.coeff n (centralTransform g) := by
  rw [centralMomentFunctional_def, momentFunctional_X_pow, centralMomentSeq_apply]

/-- Evaluation of `centralMomentFunctional g` on `X`. -/
@[simp]
theorem centralMomentFunctional_X {R : Type*} [CommRing R] (g : R⟦X⟧) :
    centralMomentFunctional g Polynomial.X = PowerSeries.coeff 1 (centralTransform g) := by
  simpa using centralMomentFunctional_X_pow g 1

/-- For `g(0) = 1`, evaluation of `centralMomentFunctional g` on constants `C c`. -/
@[simp]
theorem centralMomentFunctional_C {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) (c : R) :
    centralMomentFunctional g (Polynomial.C c) = c := by
  rw [centralMomentFunctional_def, PaperLib.Polynomial.momentFunctional_C, centralMomentSeq_zero hg,
    mul_one]

/-- For `g(0) = 1`, normalization `centralMomentFunctional g 1 = 1`. -/
@[simp, grind =]
theorem centralMomentFunctional_one {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    centralMomentFunctional g 1 = 1 := by
  rw [centralMomentFunctional_def, momentFunctional_one, centralMomentSeq_zero hg]

/-- The `n`-th Hankel determinant `h_n(g) = det (μ_{i+j}(g))_{0 ≤ i, j ≤ n}`. -/
noncomputable def centralHankelDet {R : Type*} [CommRing R] (g : R⟦X⟧) (n : ℕ) : R :=
  hankelDet (centralMomentSeq g) n

/-- Unfolding formula for `centralHankelDet`. -/
theorem centralHankelDet_def {R : Type*} [CommRing R] (g : R⟦X⟧) (n : ℕ) :
    centralHankelDet g n = hankelDet (centralMomentSeq g) n := by rfl

/-- For `g(0) = 1`, normalization `h_0(g) = 1`. -/
@[simp, grind =]
theorem centralHankelDet_zero {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    centralHankelDet g 0 = 1 := by
  rw [centralHankelDet_def, hankelDet_zero, centralMomentSeq_zero hg]

/-- For `g(0) = 1`, first Hankel determinant `h_1(g) = μ_2(g) - μ_1(g)^2`. -/
theorem centralHankelDet_one {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    centralHankelDet g 1 =
      PowerSeries.coeff 2 (centralTransform g) -
        PowerSeries.coeff 1 (centralTransform g) ^ 2 := by
  rw [centralHankelDet_def, hankelDet_one, centralMomentSeq_zero hg, one_mul,
    centralMomentSeq_apply, centralMomentSeq_apply]

/-- Generating function `H_g(x) = ∑_{n ≥ 0} h_n(g) x^n` of the Hankel determinants of `𝒞(g)`. -/
noncomputable def hankelGenFun {R : Type*} [CommRing R] (g : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (centralHankelDet g)

/-- Unfolding formula for `hankelGenFun`. -/
theorem hankelGenFun_def {R : Type*} [CommRing R] (g : R⟦X⟧) :
    hankelGenFun g = PowerSeries.mk (centralHankelDet g) := by rfl

/-- Coefficient extraction for `hankelGenFun`. -/
@[simp, grind =]
theorem coeff_hankelGenFun {R : Type*} [CommRing R] (g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (hankelGenFun g) = centralHankelDet g n :=
  PowerSeries.coeff_mk n _

/-- For `g(0) = 1`, constant coefficient of `hankelGenFun g` is `1`. -/
@[simp]
theorem constantCoeff_hankelGenFun {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.constantCoeff (hankelGenFun g) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hankelGenFun,
    centralHankelDet_zero hg]

end HankelTransform

/-! ### 5. Gram Matrices and Monic Change of Basis -/

section GramMatrix

/-- The `(n + 1) × (n + 1)` moment Gram matrix `(L (p i * p j))_{0 ≤ i, j ≤ n}` of `p : ℕ → R[X]`
with respect to `L : R[X] →ₗ[R] R`. -/
noncomputable def momentGramMatrix {R : Type*} [Semiring R] (L : R[X] →ₗ[R] R) (p : ℕ → R[X])
    (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ L (p i * p j)

/-- Unfolding formula for `momentGramMatrix`. -/
theorem momentGramMatrix_def {R : Type*} [Semiring R] (L : R[X] →ₗ[R] R) (p : ℕ → R[X])
    (n : ℕ) :
    momentGramMatrix L p n = Matrix.of fun i j : Fin (n + 1) ↦ L (p i * p j) := by rfl

/-- Entry evaluation for `momentGramMatrix`. -/
@[simp, grind =]
theorem momentGramMatrix_apply {R : Type*} [Semiring R] (L : R[X] →ₗ[R] R) (p : ℕ → R[X])
    (n : ℕ) (i j : Fin (n + 1)) :
    momentGramMatrix L p n i j = L (p i * p j) := by rfl

/-- Realization of `momentGramMatrix L p n` as `Matrix.gram` for `⟨f, g⟩_L = L (f * g)`. -/
theorem momentGramMatrix_eq_gram {R : Type*} [Semiring R] (L : R[X] →ₗ[R] R) (p : ℕ → R[X])
    (n : ℕ) :
    let _ : Inner R R[X] := ⟨fun f g ↦ L (f * g)⟩
    momentGramMatrix L p n = Matrix.gram R (fun i : Fin (n + 1) ↦ p i) := by
  intro _; rfl

/-- Symmetry of `momentGramMatrix L p n` over a commutative semiring. -/
theorem isSymm_momentGramMatrix {R : Type*} [CommSemiring R] (L : R[X] →ₗ[R] R) (p : ℕ → R[X])
    (n : ℕ) : (momentGramMatrix L p n).IsSymm := by ext i j; simp [mul_comm]

/-- In the monomial basis `X^k`, `momentGramMatrix` recovers `seqHankelMatrix`. -/
@[simp]
theorem momentGramMatrix_monomial {R : Type*} [Semiring R] (μ : ℕ → R) (n : ℕ) :
    momentGramMatrix (PaperLib.Polynomial.momentFunctional μ) (fun k ↦ Polynomial.X ^ k) n =
      seqHankelMatrix μ n := by ext i j; simp [← pow_add]

/-- Monic change-of-basis invariance of the Hankel determinant: if `p_j(X) = X^j +` terms of
degree `< j` for all `0 ≤ j ≤ n`, then `det (L(p_i p_j))_{0 ≤ i, j ≤ n} = hankelDet μ n`. -/
theorem det_momentGramMatrix_eq_hankelDet {R : Type*} [CommRing R] (μ : ℕ → R) (p : ℕ → R[X])
    (n : ℕ) (hp : ∀ j ≤ n, (p j - Polynomial.X ^ j).degree < (j : WithBot ℕ)) :
    (momentGramMatrix (PaperLib.Polynomial.momentFunctional μ) p n).det = hankelDet μ n := by
  have hdeg_le : ∀ i < n + 1, (p i).natDegree ≤ i := fun i hi ↦ by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
    have hlt : (p i - Polynomial.X ^ i).degree < (r : WithBot ℕ) :=
      (hp i (Nat.lt_succ_iff.mp hi)).trans (Nat.cast_lt.mpr hr)
    have hsub0 : (p i - Polynomial.X ^ i).coeff r = 0 := Polynomial.coeff_eq_zero_of_degree_lt hlt
    have hX0 : (Polynomial.X ^ i : R[X]).coeff r = 0 := by
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    rw [Polynomial.coeff_sub, hX0, sub_zero] at hsub0
    exact hsub0
  have hdiag : ∀ i : Fin (n + 1), (p i).coeff i = 1 := fun i ↦ by
    have hsub0 : (p i - Polynomial.X ^ (i : ℕ)).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (hp i (Nat.lt_succ_iff.mp i.isLt))
    rwa [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, sub_eq_zero] at hsub0
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R := PaperLib.Polynomial.coeffPrefixMatrix p (n + 1)
  have hfac :
      momentGramMatrix (momentFunctional μ) p n = U * seqHankelMatrix μ n * Uᵀ := by
    ext i j
    rw [momentGramMatrix_apply, seqHankelMatrix_eq_polynomialHankelMatrix,
      PaperLib.Polynomial.coeffPrefixMatrix_mul_hankelMatrix_mul_transpose_apply _ hdeg_le]
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U (isLowerTriangular_coeffPrefixMatrix hdeg_le)]
    exact Finset.prod_eq_one fun i _ ↦ hdiag i
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetU, one_mul, mul_one,
    hankelDet_def]

/-- Specialization of `det_momentGramMatrix_eq_hankelDet` to `centralMomentFunctional g`. -/
theorem det_centralMomentGram_eq_centralHankelDet {R : Type*} [CommRing R] (g : R⟦X⟧)
    (p : ℕ → R[X]) (n : ℕ)
    (hp : ∀ j ≤ n, (p j - Polynomial.X ^ j).degree < (j : WithBot ℕ)) :
    (momentGramMatrix (centralMomentFunctional g) p n).det = centralHankelDet g n :=
  det_momentGramMatrix_eq_hankelDet (centralMomentSeq g) p n hp

end GramMatrix

section Examples

/-- Concrete check: Pascal's triangle `(1 / (1 - X), X / (1 - X))` over `ℤ` is a proper Riordan
pair. -/
theorem isProperRiordanPair_pascal_int :
    IsProperRiordanPair (invOneSubX ℤ) (PowerSeries.X * invOneSubX ℤ) := by
  rw [← RiordanArray.pascal_f, ← RiordanArray.pascal_g]
  exact riordanArray_isProperRiordanPair (RiordanArray.pascal ℤ)

/-- Concrete evaluation: the quadratic coefficient of `centralTransform (1 : ℚ⟦X⟧)` is
`binom(4, 2) = 6`. -/
theorem centralTransform_one_coeff_two_rat :
    PowerSeries.coeff 2 (centralTransform (1 : ℚ⟦X⟧)) = 6 := by
  rw [centralTransform_eq_closedForm (by simp), PowerSeries.subst_one, mul_one,
    ← centralBinom_genFun ℚ, PowerSeries.coeff_mk]
  decide

end Examples

end PaperLib.Combinatorics

/-! ### 6. Tridiagonal Symmetric Determinant Step -/

namespace PaperLib.Matrix

open _root_.Matrix

/-- Two-term determinant recurrence when the last row/column of a symmetric `(n + 1) × (n + 1)`
matrix (`n ≥ 2`) has diagonal entry `d`, subdiagonal entry `e`, and zeros in columns `0 .. n - 2`.
-/
theorem det_tridiag_step {R : Type*} [CommRing R] (M : ℕ → ℕ → R)
    (hSymm : ∀ i j, M i j = M j i) {n : ℕ} (hn : 2 ≤ n) {d e : R}
    (hd : M n n = d) (he : M n (n - 1) = e) (hz : ∀ j, j + 2 ≤ n → M n j = 0) :
    (of fun i j : Fin (n + 1) ↦ M i j).det =
      d * (of fun i j : Fin n ↦ M i j).det -
        e ^ 2 * (of fun i j : Fin (n - 1) ↦ M i j).det := by
  -- Step 1: Write `n = m + 2` and Laplace-expand `det A` along the last row `m + 2`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  rw [hm1] at he ⊢
  let A : Matrix (Fin (m + 2 + 1)) (Fin (m + 2 + 1)) R := of fun i j ↦ M i j
  change A.det = _
  rw [det_succ_row A (Fin.last (m + 2)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hz_sum :
      ∑ l : Fin (m + 1),
        (-1 : R) ^ ((Fin.last (m + 2) : ℕ) + (l.castSucc.castSucc : ℕ)) *
          A (Fin.last (m + 2)) l.castSucc.castSucc *
          (A.submatrix (Fin.last (m + 2)).succAbove l.castSucc.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      have h0 : A (Fin.last (m + 2)) l.castSucc.castSucc = 0 := hz (l : ℕ) (by omega)
      rw [h0, mul_zero, zero_mul]
  rw [hz_sum, zero_add]
  -- Step 2: Evaluate the cofactor signs and the `(m + 2, m + 2)` leading minor.
  have hlast_sign : (-1 : R) ^ ((Fin.last (m + 2) : ℕ) + (Fin.last (m + 2) : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hprev_sign :
      (-1 : R) ^ ((Fin.last (m + 2) : ℕ) + ((Fin.last (m + 1)).castSucc : ℕ)) = -1 := by
    rw [Fin.val_last, Fin.val_castSucc, Fin.val_last,
      show m + 2 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      pow_one, one_mul]
  have hsub_last :
      A.submatrix (Fin.last (m + 2)).succAbove (Fin.last (m + 2)).succAbove =
        of fun i j : Fin (m + 2) ↦ M i j := by ext i j; simp [A, Fin.succAbove_last]
  -- Step 3: Laplace-expand the `(m + 2, m + 1)` minor `B` along its last column using symmetry.
  let B : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) R :=
    A.submatrix (Fin.last (m + 2)).succAbove ((Fin.last (m + 1)).castSucc).succAbove
  have hdetB : B.det = e * (of fun i j : Fin (m + 1) ↦ M i j).det := by
    rw [det_succ_column B (Fin.last (m + 1)), Fin.sum_univ_castSucc]
    have hBz :
        ∑ l : Fin (m + 1),
          (-1 : R) ^ ((l.castSucc : ℕ) + (Fin.last (m + 1) : ℕ)) *
            B l.castSucc (Fin.last (m + 1)) *
            (B.submatrix l.castSucc.succAbove (Fin.last (m + 1)).succAbove).det = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have h0 : B l.castSucc (Fin.last (m + 1)) = 0 := by
          dsimp [B, A]; rw [Fin.succAbove_last, Fin.succAbove_of_le_castSucc _ _ (le_refl _)]
          exact (hSymm (l : ℕ) (m + 2)).trans (hz (l : ℕ) (by omega))
        rw [h0, mul_zero, zero_mul]
    have hB_sign : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hB_last : B (Fin.last (m + 1)) (Fin.last (m + 1)) = e := by
      dsimp [B, A]; rw [Fin.succAbove_last, Fin.succAbove_of_le_castSucc _ _ (le_refl _)]
      exact (hSymm (m + 1) (m + 2)).trans he
    have hB_sub :
        B.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
          of fun i j : Fin (m + 1) ↦ M i j := by
      ext i j; dsimp [B, A]
      rw [Fin.succAbove_last, Fin.succAbove_last,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr j.isLt)]
      rfl
    rw [hBz, zero_add, hB_sign, one_mul, hB_last, hB_sub]
  have hA_last : A (Fin.last (m + 2)) (Fin.last (m + 2)) = d := hd
  have hA_prev : A (Fin.last (m + 2)) (Fin.last (m + 1)).castSucc = e := he
  change (-1 : R) ^ ((Fin.last (m + 2) : ℕ) + ((Fin.last (m + 1)).castSucc : ℕ)) *
      A (Fin.last (m + 2)) (Fin.last (m + 1)).castSucc * B.det +
    (-1 : R) ^ ((Fin.last (m + 2) : ℕ) + (Fin.last (m + 2) : ℕ)) *
      A (Fin.last (m + 2)) (Fin.last (m + 2)) *
      (A.submatrix (Fin.last (m + 2)).succAbove (Fin.last (m + 2)).succAbove).det = _
  rw [hprev_sign, hlast_sign, hA_prev, hA_last, hdetB, hsub_last]
  ring

-- Non-degenerate check: the `3 × 3` symmetric tridiagonal matrix over `ℤ` with diagonal `3`
-- and subdiagonal `1` satisfies the two-step recurrence `det = 3 * 8 - 1 ^ 2 * 3 = 21`.
example :
    let M : ℕ → ℕ → ℤ := fun i j ↦
      if i = j then 3 else if i + 1 = j ∨ j + 1 = i then 1 else 0
    (of fun i j : Fin 3 ↦ M i j).det = 21 := by
  intro M
  have hSymm : ∀ i j, M i j = M j i := fun i j ↦ by
    dsimp [M]; split_ifs <;> omega
  have hstep := det_tridiag_step M hSymm (n := 2) (by omega)
    (by decide : M 2 2 = 3) (by decide : M 2 1 = 1)
    fun j hj ↦ by
      have hj0 : j = 0 := by omega
      rw [hj0]
      decide
  rw [hstep, det_fin_two, det_fin_one]
  decide

end PaperLib.Matrix
