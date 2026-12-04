module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Roots

/-!
# Boubaker Polynomials and Monomial Transition Matrices

This module develops the algebraic and basis theory of the Boubaker polynomial sequence
`PaperLib.Polynomial.boubaker R n` (`B_n(X) ∈ R[X]`) and its `(N + 1) × (N + 1)` monomial transition
matrix `PaperLib.Polynomial.boubakerMatrix R N` over an arbitrary commutative ring `R`, together
with rational binomial formulas over characteristic-zero fields and real interval linear
independence:

1. **Boubaker polynomial sequence and recurrence API**: `PaperLib.Polynomial.boubaker` defined by
   `B_0(X) = 1`, `B_1(X) = X`, `B_2(X) = X^2 + 2`, and `B_{n+3}(X) = X B_{n+2}(X) - B_{n+1}(X)`,
   low-degree closed forms up to `B_5`, the modified `m = 2` identity `B_2 = X B_1 + 2 B_0` and
   its characteristic-zero sharpness witness `B_2 ≠ X B_1 - B_0`, ring-homomorphism functoriality,
   monicity, exact degree, parity, constant terms `B_n(0)`, and low-degree derivative expansions in
   the Boubaker basis.
2. **Closed-form integer and rational binomial expansions**: `PaperLib.Polynomial.boubakerCoeff`,
   its three-term Pascal recurrence, the characteristic-zero rational binomial formula
   `((n - 4p) / (n - p)) C(n - p, p) (-1)^p` for `1 ≤ n` and `p ≤ n / 2`, the monomial expansion
   `B_n(X) = ∑_{p=0}^{⌊n/2⌋} boubakerCoeff n p · X^{n - 2p}` for all `n : ℕ`, exact coefficient
   lookup `PaperLib.Polynomial.coeff_boubaker`, and the connection `B_{n+2} = u_{n+2} + 3 u_n`
   to the monic second-kind Chebyshev (Vieta–Fibonacci) polynomials
   `PaperLib.Polynomial.monicChebyshevU`.
3. **Boubaker-to-monomial transition matrix and polynomial bases**:
   `PaperLib.Polynomial.boubakerMatrix R N` as a lower-triangular matrix with unit diagonal,
   determinant `1`, and invertibility over any commutative ring `R`, the matrix-vector monomial
   identity `M *ᵥ (x ^ ·) = (B_·(x))` and its inverse, linear independence and degree-`≤ N` span of
   `{B_0, …, B_N}`, bundled module bases `PaperLib.Polynomial.boubakerBasisDegreeLE` and
   `PaperLib.Polynomial.boubakerBasis`, and linear independence of real evaluations on any
   nontrivial compact interval `[a, b]` (`a < b`).

## Main definitions

* `PaperLib.Polynomial.boubaker`, `PaperLib.Polynomial.boubakerSequence`,
  `PaperLib.Polynomial.boubakerCoeff`, `PaperLib.Polynomial.monicChebyshevU`,
  `PaperLib.Polynomial.boubakerMatrix`, `PaperLib.Polynomial.boubakerBasisDegreeLE`,
  `PaperLib.Polynomial.boubakerBasis`.

## Main results

* Sequence, recurrence, parity, and derivatives:
  `PaperLib.Polynomial.boubaker_zero`, `PaperLib.Polynomial.boubaker_one`,
  `PaperLib.Polynomial.boubaker_two`, `PaperLib.Polynomial.boubaker_add_three`,
  `PaperLib.Polynomial.boubaker_three`, `PaperLib.Polynomial.boubaker_four`,
  `PaperLib.Polynomial.boubaker_five`, `PaperLib.Polynomial.boubaker_eq_mul_sub_of_three_le`,
  `PaperLib.Polynomial.boubaker_two_eq_mul_add`, `PaperLib.Polynomial.boubaker_two_sub_mul_sub`,
  `PaperLib.Polynomial.boubaker_two_eq_mul_sub_iff`, `PaperLib.Polynomial.eval_boubaker_two_sub`,
  `PaperLib.Polynomial.boubaker_two_ne_mul_sub`, `PaperLib.Polynomial.map_boubaker`,
  `PaperLib.Polynomial.aeval_boubaker`, `PaperLib.Polynomial.monic_boubaker`,
  `PaperLib.Polynomial.natDegree_boubaker`, `PaperLib.Polynomial.degree_boubaker`,
  `PaperLib.Polynomial.boubaker_ne_zero`, `PaperLib.Polynomial.boubakerSequence_apply`,
  `PaperLib.Polynomial.boubaker_comp_neg`, `PaperLib.Polynomial.eval_neg_boubaker`,
  `PaperLib.Polynomial.eval_zero_boubaker_zero`, `PaperLib.Polynomial.eval_zero_boubaker_odd`,
  `PaperLib.Polynomial.eval_zero_boubaker_even_succ`,
  `PaperLib.Polynomial.derivative_boubaker_of_three_le`,
  `PaperLib.Polynomial.derivative_boubaker_zero`, `PaperLib.Polynomial.derivative_boubaker_one`,
  `PaperLib.Polynomial.derivative_boubaker_two`, `PaperLib.Polynomial.derivative_boubaker_three`,
  `PaperLib.Polynomial.derivative_boubaker_four`, `PaperLib.Polynomial.derivative_boubaker_five`.
* Closed-form binomial coefficients and Chebyshev bridge:
  `PaperLib.Polynomial.boubakerCoeff_def`, `PaperLib.Polynomial.boubakerCoeff_zero_right`,
  `PaperLib.Polynomial.boubakerCoeff_of_gt`, `PaperLib.Polynomial.boubakerCoeff_one_right`,
  `PaperLib.Polynomial.boubakerCoeff_two_mul_self`,
  `PaperLib.Polynomial.boubakerCoeff_add_three_succ`,
  `PaperLib.Polynomial.sub_cast_ne_zero_of_le_div_two`,
  `PaperLib.Polynomial.boubakerCoeff_cast_eq_div`, `PaperLib.Polynomial.mul_boubakerCoeff_eq`,
  `PaperLib.Polynomial.boubaker_eq_sum_range`, `PaperLib.Polynomial.boubaker_eq_sum_range_div`,
  `PaperLib.Polynomial.eval_boubaker_eq_sum_range`, `PaperLib.Polynomial.coeff_boubaker`,
  `PaperLib.Polynomial.coeff_boubaker_self`, `PaperLib.Polynomial.coeff_boubaker_of_lt`,
  `PaperLib.Polynomial.monicChebyshevU_zero`, `PaperLib.Polynomial.monicChebyshevU_one`,
  `PaperLib.Polynomial.monicChebyshevU_add_two`,
  `PaperLib.Polynomial.monicChebyshevU_eq_chebyshev_S`,
  `PaperLib.Polynomial.monicChebyshevU_comp_two_mul_X`,
  `PaperLib.Polynomial.boubaker_add_two_eq_monicChebyshevU`,
  `PaperLib.Polynomial.eval_two_monicChebyshevU`,
  `PaperLib.Polynomial.eval_two_boubaker_of_two_le`.
* Transition matrix and polynomial bases:
  `PaperLib.Polynomial.boubakerMatrix_def`, `PaperLib.Polynomial.boubakerMatrix_apply`,
  `PaperLib.Polynomial.boubakerMatrix_apply_eq_boubakerCoeff`,
  `PaperLib.Polynomial.boubakerMatrix_apply_of_lt`, `PaperLib.Polynomial.boubakerMatrix_apply_same`,
  `PaperLib.Polynomial.blockTriangular_boubakerMatrix`, `PaperLib.Polynomial.det_boubakerMatrix`,
  `PaperLib.Polynomial.isUnit_boubakerMatrix`, `PaperLib.Polynomial.boubakerMatrix_mul_inv`,
  `PaperLib.Polynomial.inv_mul_boubakerMatrix`,
  `PaperLib.Polynomial.boubaker_eq_sum_boubakerMatrix`,
  `PaperLib.Polynomial.X_pow_eq_sum_inv_boubakerMatrix`,
  `PaperLib.Polynomial.boubakerMatrix_mulVec_pow`,
  `PaperLib.Polynomial.inv_boubakerMatrix_mulVec_eval`,
  `PaperLib.Polynomial.linearIndependent_boubaker_fin`,
  `PaperLib.Polynomial.linearIndependent_boubaker`, `PaperLib.Polynomial.boubaker_mem_degreeLE`,
  `PaperLib.Polynomial.span_boubaker_eq_degreeLE`,
  `PaperLib.Polynomial.boubakerBasisDegreeLE_def`,
  `PaperLib.Polynomial.coe_boubakerBasisDegreeLE_apply`, `PaperLib.Polynomial.boubakerBasis_apply`,
  `PaperLib.Polynomial.linearIndependent_eval_boubaker_Icc`.

## References

* K. Boubaker, *On Modified Boubaker Polynomials: Some Differential and Analytical Properties of the
  New Polynomials Issued from an Attempt for Solving Bi-varied Heat Equation*, Trends Appl. Sci.
  Res. **2** (2007), 540–544, `doi:10.3923/tasr.2007.540.544`.
* K. Rabiei, Y. Ordokhani, and E. Babolian, *The Boubaker polynomials and their application to
  solve fractional optimal control problems*, Nonlinear Dyn. **88** (2017), 1013–1026,
  `doi:10.1007/s11071-016-3291-2`.
* G. M. Phillips, *Interpolation and Approximation by Polynomials*, CMS Books in Mathematics,
  Springer, 2003, `doi:10.1007/b97417`.
-/

public section

open Polynomial
open scoped Matrix

namespace PaperLib.Polynomial

/-! ### Section 1: Boubaker Polynomial Sequence, Recurrence, Parity, and Derivatives -/

section SequenceAndRecurrence

/-- The `n`-th Boubaker polynomial `B_n(X) ∈ R[X]` over a commutative ring `R`, defined by
`B_0(X) = 1`, `B_1(X) = X`, `B_2(X) = X ^ 2 + 2`, and the three-term recurrence
`B_{n + 3}(X) = X * B_{n + 2}(X) - B_{n + 1}(X)` for `n : ℕ`. -/
noncomputable def boubaker (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 + 2
  | n + 3 => X * boubaker R (n + 2) - boubaker R (n + 1)

@[simp, grind =]
theorem boubaker_zero (R : Type*) [CommRing R] : boubaker R 0 = 1 := by
  rfl

@[simp, grind =]
theorem boubaker_one (R : Type*) [CommRing R] : boubaker R 1 = X := by
  rfl

@[simp, grind =]
theorem boubaker_two (R : Type*) [CommRing R] : boubaker R 2 = X ^ 2 + 2 := by
  rfl

@[simp, grind =]
theorem boubaker_add_three (R : Type*) [CommRing R] (n : ℕ) :
    boubaker R (n + 3) = X * boubaker R (n + 2) - boubaker R (n + 1) := by
  rfl

section ImplicitRing

variable {R : Type*} [CommRing R]

/-- Closed form of the third Boubaker polynomial: `B_3(X) = X ^ 3 + X`. -/
theorem boubaker_three : boubaker R 3 = X ^ 3 + X := by
  change boubaker R (0 + 3) = _
  rw [boubaker_add_three, boubaker_two, boubaker_one]
  ring

/-- Closed form of the fourth Boubaker polynomial: `B_4(X) = X ^ 4 - 2`. -/
theorem boubaker_four : boubaker R 4 = X ^ 4 - 2 := by
  change boubaker R (1 + 3) = _
  rw [boubaker_add_three, boubaker_three, boubaker_two]
  ring

/-- Closed form of the fifth Boubaker polynomial: `B_5(X) = X ^ 5 - X ^ 3 - 3 * X`. -/
theorem boubaker_five : boubaker R 5 = X ^ 5 - X ^ 3 - 3 * X := by
  change boubaker R (2 + 3) = _
  rw [boubaker_add_three, boubaker_four, boubaker_three]
  ring

/-- Three-term recurrence `B_m(X) = X * B_{m - 1}(X) - B_{m - 2}(X)` for all `m ≥ 3`. -/
theorem boubaker_eq_mul_sub_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    boubaker R m = X * boubaker R (m - 1) - boubaker R (m - 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact boubaker_add_three R n

/-- Modified degree-`2` relation `B_2(X) = X * B_1(X) + 2 • B_0(X)`. -/
theorem boubaker_two_eq_mul_add : boubaker R 2 = X * boubaker R 1 + 2 • boubaker R 0 := by
  rw [boubaker_two, boubaker_one, boubaker_zero, two_smul]
  ring

/-- Exact discrepancy `B_2(X) - (X * B_1(X) - B_0(X)) = 3` at `m = 2`. -/
theorem boubaker_two_sub_mul_sub : boubaker R 2 - (X * boubaker R 1 - boubaker R 0) = 3 := by
  rw [boubaker_two, boubaker_one, boubaker_zero]
  ring

/-- Over any commutative ring `R`, `B_2(X) = X * B_1(X) - B_0(X)` holds if and only if
`(3 : R) = 0`. -/
theorem boubaker_two_eq_mul_sub_iff :
    boubaker R 2 = X * boubaker R 1 - boubaker R 0 ↔ (3 : R) = 0 := by
  rw [← sub_eq_zero, boubaker_two_sub_mul_sub]
  exact ⟨fun h ↦ by simpa using congr_arg (fun p : R[X] ↦ p.eval 0) h,
    fun h3 ↦ by rw [← C_ofNat, show (3 : R) = 0 from h3, map_zero]⟩

/-- Pointwise evaluation discrepancy `B_2(x) - (x * B_1(x) - B_0(x)) = 3` at `m = 2`. -/
theorem eval_boubaker_two_sub (x : R) :
    (boubaker R 2).eval x - (x * (boubaker R 1).eval x - (boubaker R 0).eval x) = 3 := by
  simp only [boubaker_two, boubaker_one, boubaker_zero, eval_add, eval_pow, eval_X, eval_ofNat,
    eval_one]
  ring

/-- Ring homomorphisms commute with `PaperLib.Polynomial.boubaker`. -/
@[simp]
theorem map_boubaker {S : Type*} [CommRing S] (f : R →+* S) :
    ∀ n : ℕ, (boubaker R n).map f = boubaker S n
  | 0 => by simp
  | 1 => by simp
  | 2 => by simp
  | n + 3 => by
    rw [boubaker_add_three, Polynomial.map_sub, Polynomial.map_mul, map_X,
      map_boubaker f (n + 2), map_boubaker f (n + 1), boubaker_add_three]

/-- Algebra evaluation of `boubaker R n` at `x : S` equals `(boubaker S n).eval x`. -/
@[simp, grind =]
theorem aeval_boubaker {S : Type*} [CommRing S] [Algebra R S] (x : S) (n : ℕ) :
    aeval x (boubaker R n) = (boubaker S n).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_boubaker]

end ImplicitRing

/-- Over any characteristic-zero commutative ring, the homogeneous recurrence fails at `m = 2`:
`B_2(X) ≠ X * B_1(X) - B_0(X)`. -/
theorem boubaker_two_ne_mul_sub (R : Type*) [CommRing R] [CharZero R] :
    boubaker R 2 ≠ X * boubaker R 1 - boubaker R 0 := by
  intro h
  have h3 : (3 : R[X]) = 0 := by
    rw [← boubaker_two_sub_mul_sub (R := R), h, sub_self]
  have heval : (3 : R) = 0 := by
    simpa using congr_arg (fun p : R[X] ↦ p.eval 0) h3
  exact (by norm_num : (3 : R) ≠ 0) heval

private lemma monic_and_natDegree_boubaker {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ n : ℕ, (boubaker R n).Monic ∧ (boubaker R n).natDegree = n
  | 0 => ⟨monic_one, natDegree_one⟩
  | 1 => ⟨monic_X, natDegree_X⟩
  | 2 => by
    have h2 : boubaker R 2 = X ^ 2 + C 2 := by rw [boubaker_two, C_ofNat]
    have hdeg : (C (2 : R)).degree < (X ^ 2 : R[X]).degree := by
      grw [degree_C_le]
      simp
    refine ⟨h2 ▸ (monic_X_pow 2).add_of_left hdeg, ?_⟩
    rw [h2, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
  | n + 3 => by
    obtain ⟨hm2, hd2⟩ := monic_and_natDegree_boubaker (R := R) (n + 2)
    obtain ⟨hm1, hd1⟩ := monic_and_natDegree_boubaker (R := R) (n + 1)
    have hXmul_monic : (X * boubaker R (n + 2)).Monic := monic_X.mul hm2
    have hXmul_deg : (X * boubaker R (n + 2)).natDegree = n + 3 := by
      rw [monic_X.natDegree_mul hm2, natDegree_X, hd2]
      omega
    have hlt_nat : (boubaker R (n + 1)).natDegree < (X * boubaker R (n + 2)).natDegree := by
      rw [hd1, hXmul_deg]
      omega
    have hlt : (boubaker R (n + 1)).degree < (X * boubaker R (n + 2)).degree := by
      rw [degree_eq_natDegree hm1.ne_zero, degree_eq_natDegree hXmul_monic.ne_zero]
      exact WithBot.coe_lt_coe.mpr hlt_nat
    rw [boubaker_add_three]
    refine ⟨hXmul_monic.sub_of_left hlt, ?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt_nat, hXmul_deg]

/-- Every Boubaker polynomial `B_n(X)` is monic. -/
theorem monic_boubaker (R : Type*) [CommRing R] (n : ℕ) : (boubaker R n).Monic := by
  nontriviality R
  exact (monic_and_natDegree_boubaker n).1

section DegreeAndParity

variable {R : Type*} [CommRing R]

/-- Over a nontrivial commutative ring, `boubaker R n` has natural degree `n`. -/
@[simp, grind =]
theorem natDegree_boubaker [Nontrivial R] (n : ℕ) : (boubaker R n).natDegree = n :=
  (monic_and_natDegree_boubaker n).2

/-- Over a nontrivial commutative ring, `boubaker R n` has degree `n`. -/
@[simp, grind =]
theorem degree_boubaker [Nontrivial R] (n : ℕ) : (boubaker R n).degree = n := by
  rw [degree_eq_natDegree (monic_boubaker R n).ne_zero, natDegree_boubaker]

/-- Over a nontrivial commutative ring, `boubaker R n` is nonzero. -/
theorem boubaker_ne_zero [Nontrivial R] (n : ℕ) : boubaker R n ≠ 0 :=
  (monic_boubaker R n).ne_zero

end DegreeAndParity

/-- `boubaker R` packaged as a `Polynomial.Sequence R` of exact-degree polynomials. -/
noncomputable def boubakerSequence (R : Type*) [CommRing R] [Nontrivial R] :
    Polynomial.Sequence R where
  elems' := boubaker R
  degree_eq' := degree_boubaker

@[simp, grind =]
theorem boubakerSequence_apply (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    boubakerSequence R n = boubaker R n := by
  rfl

/-- Definite parity of Boubaker polynomials: `B_n(-X) = (-1) ^ n * B_n(X)`. -/
theorem boubaker_comp_neg (R : Type*) [CommRing R] :
    ∀ n : ℕ, (boubaker R n).comp (-X) = (-1) ^ n * boubaker R n
  | 0 => by simp
  | 1 => by simp
  | 2 => by
    rw [boubaker_two]
    simp only [add_comp, pow_comp, X_comp, ofNat_comp]
    ring
  | n + 3 => by
    rw [boubaker_add_three, sub_comp, mul_comp, X_comp,
      boubaker_comp_neg R (n + 2), boubaker_comp_neg R (n + 1)]
    have hp2 : (-1 : R[X]) ^ (n + 2) = (-1) ^ (n + 1) * (-1) := pow_succ _ _
    have hp3 : (-1 : R[X]) ^ (n + 3) = (-1) ^ (n + 1) * ((-1) * (-1)) := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add, sq]
    rw [hp2, hp3]
    ring

section EvalAndDeriv

variable {R : Type*} [CommRing R]

/-- Pointwise parity of Boubaker polynomials: `B_n(-x) = (-1) ^ n * B_n(x)`. -/
theorem eval_neg_boubaker (x : R) (n : ℕ) :
    (boubaker R n).eval (-x) = (-1) ^ n * (boubaker R n).eval x := by
  have h := congr_arg (fun p : R[X] ↦ p.eval x) (boubaker_comp_neg R n)
  simpa [eval_comp] using h

/-- Constant term of `B_0`: `B_0(0) = 1`. -/
theorem eval_zero_boubaker_zero : (boubaker R 0).eval 0 = 1 := by
  simp

/-- Odd-degree Boubaker polynomials vanish at `0`: `B_{2k + 1}(0) = 0`. -/
theorem eval_zero_boubaker_odd (k : ℕ) : (boubaker R (2 * k + 1)).eval 0 = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, boubaker_add_three]
    simp [ih]

/-- Positive even-degree Boubaker polynomials at `0`: `B_{2(k + 1)}(0) = 2 * (-1) ^ k`. -/
theorem eval_zero_boubaker_even_succ (k : ℕ) :
    (boubaker R (2 * (k + 1))).eval 0 = 2 * (-1) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = (2 * m + 1) + 3 by omega, boubaker_add_three]
    simp only [eval_sub, eval_mul, eval_X, zero_mul, zero_sub]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, ih, pow_succ]
    ring

/-- Formal derivative recurrence `B_m' = B_{m - 1} + X * B_{m - 1}' - B_{m - 2}'` for `m ≥ 3`. -/
theorem derivative_boubaker_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    derivative (boubaker R m) =
      boubaker R (m - 1) + X * derivative (boubaker R (m - 1)) -
        derivative (boubaker R (m - 2)) := by
  rw [boubaker_eq_mul_sub_of_three_le hm, derivative_sub, derivative_mul, derivative_X, one_mul]

/-- Formal derivative of `B_0`: `B_0' = 0`. -/
theorem derivative_boubaker_zero : derivative (boubaker R 0) = 0 := by
  simp

/-- Formal derivative of `B_1`: `B_1' = B_0`. -/
theorem derivative_boubaker_one : derivative (boubaker R 1) = boubaker R 0 := by
  simp

/-- Formal derivative of `B_2`: `B_2' = 2 * B_1`. -/
theorem derivative_boubaker_two : derivative (boubaker R 2) = 2 * boubaker R 1 := by
  rw [boubaker_two, boubaker_one]
  simp only [derivative_add, derivative_X_pow, derivative_ofNat, Nat.cast_ofNat, C_ofNat, add_zero]
  ring

/-- Formal derivative of `B_3` in the Boubaker basis: `B_3' = -5 * B_0 + 3 * B_2`. -/
theorem derivative_boubaker_three :
    derivative (boubaker R 3) = -5 * boubaker R 0 + 3 * boubaker R 2 := by
  rw [boubaker_three, boubaker_zero, boubaker_two]
  simp only [derivative_add, derivative_X_pow, derivative_X, Nat.cast_ofNat, C_ofNat]
  ring

/-- Formal derivative of `B_4` in the Boubaker basis: `B_4' = -4 * B_1 + 4 * B_3`. -/
theorem derivative_boubaker_four :
    derivative (boubaker R 4) = -4 * boubaker R 1 + 4 * boubaker R 3 := by
  rw [boubaker_four, boubaker_one, boubaker_three]
  simp only [derivative_sub, derivative_X_pow, derivative_ofNat, Nat.cast_ofNat, C_ofNat, sub_zero]
  ring

/-- Formal derivative of `B_5` in the Boubaker basis: `B_5' = 13 * B_0 - 3 * B_2 + 5 * B_4`. -/
theorem derivative_boubaker_five :
    derivative (boubaker R 5) = 13 * boubaker R 0 - 3 * boubaker R 2 + 5 * boubaker R 4 := by
  rw [boubaker_five, boubaker_zero, boubaker_two, boubaker_four]
  simp only [derivative_sub, derivative_mul, derivative_X_pow, derivative_X, derivative_ofNat,
    Nat.cast_ofNat, C_ofNat, zero_mul, mul_one, zero_add]
  ring

end EvalAndDeriv

end SequenceAndRecurrence

/-! ### Section 2: Closed-Form Binomial Expansion and Chebyshev Connection -/

section BinomialAndChebyshev

/-- Explicit integer coefficient of `X ^ (n - 2 * p)` in the `n`-th Boubaker polynomial `B_n(X)`:
`1` for `p = 0`, `(-1) ^ p * (Nat.choose (n - p) p - 3 * Nat.choose (n - p - 1) (p - 1))` for
`1 ≤ p ≤ n / 2`, and `0` for `n / 2 < p`. -/
def boubakerCoeff (n p : ℕ) : ℤ :=
  if p = 0 then 1
  else if p ≤ n / 2 then
    (-1) ^ p * ((Nat.choose (n - p) p : ℤ) - 3 * (Nat.choose (n - p - 1) (p - 1) : ℤ))
  else 0

/-- Definitional unfolding of `PaperLib.Polynomial.boubakerCoeff`. -/
theorem boubakerCoeff_def (n p : ℕ) :
    boubakerCoeff n p =
      if p = 0 then 1
      else if p ≤ n / 2 then
        (-1) ^ p * ((Nat.choose (n - p) p : ℤ) - 3 * (Nat.choose (n - p - 1) (p - 1) : ℤ))
      else 0 := by
  rfl

@[simp, grind =]
theorem boubakerCoeff_zero_right (n : ℕ) : boubakerCoeff n 0 = 1 := by
  rfl

/-- For `n / 2 < p`, the Boubaker binomial coefficient `boubakerCoeff n p` vanishes. -/
theorem boubakerCoeff_of_gt {n p : ℕ} (hp : n / 2 < p) : boubakerCoeff n p = 0 := by
  rw [boubakerCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Subleading Boubaker coefficient (`p = 1`) for `n ≥ 2`: `boubakerCoeff n 1 = 4 - n`. -/
theorem boubakerCoeff_one_right {n : ℕ} (hn : 2 ≤ n) : boubakerCoeff n 1 = 4 - (n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [boubakerCoeff_def, ite_eq_right one_ne_zero, ite_eq_left (by omega)]
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 1 - 1 = k := by omega
  rw [h1, h2, pow_one, Nat.choose_one_right, Nat.choose_zero_right]
  push_cast
  ring

/-- Constant-term Boubaker coefficient (`p = k + 1`, `n = 2 * (k + 1)`):
`boubakerCoeff (2 * (k + 1)) (k + 1) = 2 * (-1) ^ k`. -/
theorem boubakerCoeff_two_mul_self (k : ℕ) :
    boubakerCoeff (2 * (k + 1)) (k + 1) = 2 * (-1) ^ k := by
  cases k with
  | zero =>
    rw [show 2 * (0 + 1) = 2 from rfl, boubakerCoeff_one_right (le_refl 2)]
    norm_num
  | succ m =>
    rw [boubakerCoeff_def, ite_eq_right (by omega), ite_eq_left (by omega)]
    have hsub1 : 2 * (m + 1 + 1) - (m + 1 + 1) = m + 1 + 1 := by omega
    have hsub2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub1, hsub2, Nat.choose_self, Nat.choose_self, pow_succ (-1 : ℤ) (m + 1)]
    push_cast
    ring

/-- Three-term Pascal recurrence for `PaperLib.Polynomial.boubakerCoeff`:
`boubakerCoeff (m + 3) (q + 1) = boubakerCoeff (m + 2) (q + 1) - boubakerCoeff (m + 1) q`. -/
theorem boubakerCoeff_add_three_succ (m q : ℕ) :
    boubakerCoeff (m + 3) (q + 1) =
      boubakerCoeff (m + 2) (q + 1) - boubakerCoeff (m + 1) q := by
  cases q with
  | zero =>
    rw [boubakerCoeff_one_right (by omega), boubakerCoeff_one_right (by omega),
      boubakerCoeff_zero_right]
    push_cast
    ring
  | succ r =>
    change boubakerCoeff (m + 3) (r + 2) =
      boubakerCoeff (m + 2) (r + 2) - boubakerCoeff (m + 1) (r + 1)
    by_cases h1 : 2 * (r + 2) ≤ m + 2
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + (r + 2) := ⟨m - (r + 2), by omega⟩
      rw [boubakerCoeff_def, ite_eq_right (by omega), ite_eq_left (by omega),
        boubakerCoeff_def, ite_eq_right (by omega), ite_eq_left (by omega),
        boubakerCoeff_def, ite_eq_right (by omega), ite_eq_left (by omega)]
      have hs1 : j + (r + 2) + 3 - (r + 2) = j + 2 + 1 := by omega
      have hs2 : j + (r + 2) + 2 - (r + 2) = j + 1 + 1 := by omega
      have hs3 : j + (r + 2) + 1 - (r + 1) = j + 1 + 1 := by omega
      have hr2 : r + 2 - 1 = r + 1 := by omega
      have hr1 : r + 1 - 1 = r := by omega
      rw [hs1, hs2, hs3, hr2, hr1]
      simp only [Nat.add_sub_cancel, show r + 2 = (r + 1) + 1 from rfl,
        Nat.choose_succ_succ, Nat.cast_add]
      rw [show (-1 : ℤ) ^ ((r + 1) + 1) = (-1) ^ (r + 1) * (-1) from pow_succ _ _]
      ring
    · by_cases h2 : m + 3 = 2 * (r + 2)
      · obtain rfl : m = 2 * r + 1 := by omega
        rw [boubakerCoeff_of_gt (n := 2 * r + 1 + 2) (p := r + 2) (by omega),
          boubakerCoeff_def, ite_eq_right (by omega), ite_eq_left (by omega),
          boubakerCoeff_def, ite_eq_right (by omega), ite_eq_left (by omega)]
        have ha : 2 * r + 1 + 3 - (r + 2) = r + 1 + 1 := by omega
        have hb : 2 * r + 1 + 1 - (r + 1) = r + 1 := by omega
        have hr2 : r + 2 - 1 = r + 1 := by omega
        have hr1 : r + 1 - 1 = r := by omega
        rw [ha, hb, hr2, hr1]
        simp only [show r + 2 = r + 1 + 1 from rfl, Nat.choose_self, Nat.cast_one]
        rw [show (-1 : ℤ) ^ (r + 1 + 1) = (-1) ^ (r + 1) * (-1) from pow_succ _ _]
        ring
      · rw [boubakerCoeff_of_gt (by omega), boubakerCoeff_of_gt (by omega),
          boubakerCoeff_of_gt (by omega), sub_zero]

/-- For `1 ≤ n` and `p ≤ n / 2`, the denominator `(n : K) - (p : K)` in the rational Boubaker
formula is nonzero in any characteristic-zero ring `K`. -/
theorem sub_cast_ne_zero_of_le_div_two {K : Type*} [Ring K] [CharZero K] {n p : ℕ}
    (hn : 1 ≤ n) (hp : p ≤ n / 2) : (n : K) - (p : K) ≠ 0 := by
  intro h
  have hnp : n = p := Nat.cast_injective (sub_eq_zero.mp h)
  omega

/-- Rational binomial formula for `PaperLib.Polynomial.boubakerCoeff` over any
characteristic-zero field `K`
for `1 ≤ n` and `p ≤ n / 2`:
`(boubakerCoeff n p : K) = ((n - 4 * p) / (n - p)) * Nat.choose (n - p) p * (-1) ^ p`. -/
theorem boubakerCoeff_cast_eq_div {K : Type*} [Field K] [CharZero K] {n p : ℕ}
    (hn : 1 ≤ n) (hp : p ≤ n / 2) :
    (boubakerCoeff n p : K) =
      ((n : K) - 4 * (p : K)) / ((n : K) - (p : K)) *
        (Nat.choose (n - p) p : K) * (-1 : K) ^ p := by
  have hne : (n : K) - (p : K) ≠ 0 := sub_cast_ne_zero_of_le_div_two hn hp
  cases p with
  | zero =>
    have hn0 : (n : K) ≠ 0 := by simpa using hne
    simp [hn0]
  | succ q =>
    rw [boubakerCoeff_def, ite_eq_right (Nat.succ_ne_zero q), ite_eq_left hp]
    have hle : q + 1 ≤ n := by omega
    have habsorb : (n - (q + 1)) * Nat.choose (n - (q + 1) - 1) q =
        Nat.choose (n - (q + 1)) (q + 1) * (q + 1) := by
      have hm : n - (q + 1) = (n - (q + 1) - 1) + 1 := by omega
      conv_lhs => rw [hm]
      conv_rhs => rw [hm]
      exact Nat.add_one_mul_choose_eq (n - (q + 1) - 1) q
    have habsorbK :
        ((n : K) - ((q + 1 : ℕ) : K)) * (Nat.choose (n - (q + 1) - 1) q : K) =
          (Nat.choose (n - (q + 1)) (q + 1) : K) * ((q + 1 : ℕ) : K) := by
      rw [← Nat.cast_sub hle]
      exact_mod_cast habsorb
    apply mul_right_cancel₀ hne
    have hrhs :
        ((n : K) - 4 * ((q + 1 : ℕ) : K)) / ((n : K) - ((q + 1 : ℕ) : K)) *
            (Nat.choose (n - (q + 1)) (q + 1) : K) * (-1 : K) ^ (q + 1) *
            ((n : K) - ((q + 1 : ℕ) : K)) =
          ((n : K) - 4 * ((q + 1 : ℕ) : K)) *
            (Nat.choose (n - (q + 1)) (q + 1) : K) * (-1 : K) ^ (q + 1) := by
      calc
        ((n : K) - 4 * ((q + 1 : ℕ) : K)) / ((n : K) - ((q + 1 : ℕ) : K)) *
            (Nat.choose (n - (q + 1)) (q + 1) : K) * (-1 : K) ^ (q + 1) *
            ((n : K) - ((q + 1 : ℕ) : K))
          = ((n : K) - 4 * ((q + 1 : ℕ) : K)) / ((n : K) - ((q + 1 : ℕ) : K)) *
              ((n : K) - ((q + 1 : ℕ) : K)) *
              ((Nat.choose (n - (q + 1)) (q + 1) : K) * (-1 : K) ^ (q + 1)) := by ring
        _ = ((n : K) - 4 * ((q + 1 : ℕ) : K)) *
              (Nat.choose (n - (q + 1)) (q + 1) : K) * (-1 : K) ^ (q + 1) := by
            rw [div_mul_cancel₀ _ hne]
            ring
    rw [hrhs]
    simp only [Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    push_cast at habsorbK ⊢
    linear_combination -3 * (-1 : K) ^ (q + 1) * habsorbK

/-- Integer absorption identity for `PaperLib.Polynomial.boubakerCoeff` when `1 ≤ n` and
`p ≤ n / 2`:
`((n : ℤ) - p) * boubakerCoeff n p = (-1) ^ p * ((n : ℤ) - 4 * p) * Nat.choose (n - p) p`. -/
theorem mul_boubakerCoeff_eq {n p : ℕ} (hn : 1 ≤ n) (hp : p ≤ n / 2) :
    ((n : ℤ) - (p : ℤ)) * boubakerCoeff n p =
      (-1 : ℤ) ^ p * ((n : ℤ) - 4 * (p : ℤ)) * (Nat.choose (n - p) p : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have hne : (n : ℚ) - (p : ℚ) ≠ 0 := sub_cast_ne_zero_of_le_div_two hn hp
  push_cast
  rw [boubakerCoeff_cast_eq_div (K := ℚ) hn hp]
  calc
    ((n : ℚ) - (p : ℚ)) *
        (((n : ℚ) - 4 * (p : ℚ)) / ((n : ℚ) - (p : ℚ)) *
          (Nat.choose (n - p) p : ℚ) * (-1 : ℚ) ^ p)
      = ((n : ℚ) - 4 * (p : ℚ)) / ((n : ℚ) - (p : ℚ)) * ((n : ℚ) - (p : ℚ)) *
          (Nat.choose (n - p) p : ℚ) * (-1 : ℚ) ^ p := by ring
    _ = (-1 : ℚ) ^ p * ((n : ℚ) - 4 * (p : ℚ)) * (Nat.choose (n - p) p : ℚ) := by
        rw [div_mul_cancel₀ _ hne]
        ring

/-- Closed-form monomial sum for the `n`-th Boubaker polynomial over any commutative ring `R` and
for all `n : ℕ`:
`B_n(X) = ∑ p ∈ Finset.range (n / 2 + 1), C (boubakerCoeff n p : R) * X ^ (n - 2 * p)`. -/
theorem boubaker_eq_sum_range (R : Type*) [CommRing R] :
    ∀ n : ℕ, boubaker R n =
      ∑ p ∈ Finset.range (n / 2 + 1), C (boubakerCoeff n p : R) * X ^ (n - 2 * p)
  | 0 => by simp
  | 1 => by simp
  | 2 => by
    rw [show (2 : ℕ) / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [boubaker_two, boubakerCoeff_zero_right, Int.cast_one, map_one, one_mul,
      Nat.mul_zero, Nat.sub_zero, boubakerCoeff_one_right (le_refl 2), Nat.cast_ofNat, mul_one,
      Nat.sub_self, pow_zero]
    norm_num
    simp [C_ofNat]
  | m + 3 => by
    let K := (m + 3) / 2
    have hK1 : (m + 1) / 2 + 1 = K := by omega
    have hK2 : (m + 2) / 2 + 1 ≤ K + 1 := by omega
    rw [boubaker_add_three, boubaker_eq_sum_range R (m + 2), boubaker_eq_sum_range R (m + 1),
      Finset.mul_sum]
    have hmul :
        ∑ p ∈ Finset.range ((m + 2) / 2 + 1),
            X * (C (boubakerCoeff (m + 2) p : R) * X ^ (m + 2 - 2 * p)) =
          ∑ p ∈ Finset.range ((m + 2) / 2 + 1),
            C (boubakerCoeff (m + 2) p : R) * X ^ (m + 3 - 2 * p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_le : 2 * p ≤ m + 2 := by
        have := Finset.mem_range.mp hp
        omega
      rw [show m + 3 - 2 * p = (m + 2 - 2 * p) + 1 by omega, pow_succ]
      ring
    have hext :
        ∑ p ∈ Finset.range ((m + 2) / 2 + 1),
            C (boubakerCoeff (m + 2) p : R) * X ^ (m + 3 - 2 * p) =
          ∑ p ∈ Finset.range (K + 1),
            C (boubakerCoeff (m + 2) p : R) * X ^ (m + 3 - 2 * p) := by
      refine Finset.sum_subset (Finset.range_mono hK2) fun p _ hpnot ↦ ?_
      have hgt : (m + 2) / 2 < p := by
        rw [Finset.mem_range] at hpnot
        omega
      simp [boubakerCoeff_of_gt hgt]
    rw [hmul, hext, hK1, show (m + 3) / 2 + 1 = K + 1 from rfl,
      Finset.sum_range_succ' _ K, Finset.sum_range_succ' _ K]
    simp only [boubakerCoeff_zero_right, Int.cast_one, map_one, one_mul, Nat.mul_zero,
      Nat.sub_zero]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hexp : m + 3 - 2 * (q + 1) = m + 1 - 2 * q := by omega
    rw [hexp, boubakerCoeff_add_three_succ m q, Int.cast_sub, map_sub, sub_mul]

/-- Rational binomial expansion of `boubaker K n` (`1 ≤ n`) over any characteristic-zero field `K`:
`B_n(X) = ∑ p ∈ Finset.range (n / 2 + 1),`
`C (((n - 4p) / (n - p)) * C(n - p, p) * (-1)^p) * X^(n - 2p)`. -/
theorem boubaker_eq_sum_range_div {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    boubaker K n =
      ∑ p ∈ Finset.range (n / 2 + 1),
        C (((n : K) - 4 * (p : K)) / ((n : K) - (p : K)) *
          (Nat.choose (n - p) p : K) * (-1 : K) ^ p) * X ^ (n - 2 * p) := by
  rw [boubaker_eq_sum_range K n]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [boubakerCoeff_cast_eq_div hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]

/-- Pointwise closed-form monomial sum for `(boubaker R n).eval x`. -/
theorem eval_boubaker_eq_sum_range {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (boubaker R n).eval x =
      ∑ p ∈ Finset.range (n / 2 + 1), (boubakerCoeff n p : R) * x ^ (n - 2 * p) := by
  rw [boubaker_eq_sum_range R n, eval_finsetSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp

/-- Exact degree-`k` coefficient of `boubaker R n`: equals `boubakerCoeff n ((n - k) / 2)` when
`k ≤ n` and `n - k` is even, and `0` otherwise. -/
theorem coeff_boubaker (R : Type*) [CommRing R] (n k : ℕ) :
    (boubaker R n).coeff k =
      if k ≤ n ∧ Even (n - k) then (boubakerCoeff n ((n - k) / 2) : R) else 0 := by
  rw [boubaker_eq_sum_range R n, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ n ∧ Even (n - k)
  · rw [ite_eq_left hk]
    rcases hk with ⟨hkle, m, hm⟩
    have hp0 : (n - k) / 2 = m := by omega
    rw [hp0, Finset.sum_eq_single m]
    · rw [ite_eq_left (by omega)]
    · intro p hp hpm
      have hp_le : 2 * p ≤ n := by
        have := Finset.mem_range.mp hp
        omega
      rw [ite_eq_right (by omega)]
    · intro hm_not
      exfalso
      exact hm_not (Finset.mem_range.mpr (by omega))
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_le : 2 * p ≤ n := by
      have := Finset.mem_range.mp hp
      omega
    rw [ite_eq_right]
    rintro rfl
    exact hk ⟨by omega, ⟨p, by omega⟩⟩

/-- Leading coefficient `(boubaker R n).coeff n = 1` over any commutative ring `R`. -/
@[simp, grind =]
theorem coeff_boubaker_self {R : Type*} [CommRing R] (n : ℕ) : (boubaker R n).coeff n = 1 := by
  rw [coeff_boubaker, ite_eq_left ⟨le_rfl, by simp⟩]
  simp

/-- Coefficients of `boubaker R n` strictly above degree `n` vanish. -/
theorem coeff_boubaker_of_lt {R : Type*} [CommRing R] {n k : ℕ} (h : n < k) :
    (boubaker R n).coeff k = 0 := by
  rw [coeff_boubaker, ite_eq_right (by omega)]

/-- The `n`-th monic Chebyshev polynomial of the second kind (Vieta–Fibonacci polynomial)
`u_n(X) ∈ R[X]` over a commutative ring `R`, defined by `u_0(X) = 1`, `u_1(X) = X`, and
`u_{n + 2}(X) = X * u_{n + 1}(X) - u_n(X)`. -/
noncomputable def monicChebyshevU (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * monicChebyshevU R (n + 1) - monicChebyshevU R n

@[simp, grind =]
theorem monicChebyshevU_zero (R : Type*) [CommRing R] : monicChebyshevU R 0 = 1 := by
  rfl

@[simp, grind =]
theorem monicChebyshevU_one (R : Type*) [CommRing R] : monicChebyshevU R 1 = X := by
  rfl

@[simp, grind =]
theorem monicChebyshevU_add_two (R : Type*) [CommRing R] (n : ℕ) :
    monicChebyshevU R (n + 2) = X * monicChebyshevU R (n + 1) - monicChebyshevU R n := by
  rfl

/-- `PaperLib.Polynomial.monicChebyshevU R n` agrees with Mathlib's Vieta–Fibonacci polynomial
`Polynomial.Chebyshev.S R n`. -/
theorem monicChebyshevU_eq_chebyshev_S (R : Type*) [CommRing R] :
    ∀ n : ℕ, monicChebyshevU R n = Polynomial.Chebyshev.S R n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [monicChebyshevU_add_two, monicChebyshevU_eq_chebyshev_S R (n + 1),
      monicChebyshevU_eq_chebyshev_S R n]
    simp

/-- Rescaling `PaperLib.Polynomial.monicChebyshevU R n` at `2 * X` recovers
`Polynomial.Chebyshev.U R n`. -/
theorem monicChebyshevU_comp_two_mul_X (R : Type*) [CommRing R] (n : ℕ) :
    (monicChebyshevU R n).comp (2 * X) = Polynomial.Chebyshev.U R n := by
  rw [monicChebyshevU_eq_chebyshev_S, Polynomial.Chebyshev.S_comp_two_mul_X]

/-- Connection between Boubaker polynomials and monic second-kind Chebyshev polynomials:
`B_{n + 2}(X) = u_{n + 2}(X) + 3 * u_n(X)` for all `n : ℕ`. -/
theorem boubaker_add_two_eq_monicChebyshevU {R : Type*} [CommRing R] :
    ∀ n : ℕ, boubaker R (n + 2) = monicChebyshevU R (n + 2) + 3 * monicChebyshevU R n
  | 0 => by
    rw [zero_add, boubaker_two, monicChebyshevU_add_two, monicChebyshevU_one, monicChebyshevU_zero]
    ring
  | 1 => by
    rw [show 1 + 2 = 3 from rfl, boubaker_three, show (3 : ℕ) = 1 + 2 from rfl,
      monicChebyshevU_add_two, show (1 + 1 : ℕ) = 0 + 2 from rfl, monicChebyshevU_add_two,
      monicChebyshevU_one, monicChebyshevU_zero]
    ring
  | n + 2 => by
    rw [show n + 2 + 2 = (n + 1) + 3 by omega, boubaker_add_three,
      show n + 1 + 2 = (n + 1) + 2 from rfl, boubaker_add_two_eq_monicChebyshevU (n + 1),
      show n + 1 + 1 = n + 2 from rfl, boubaker_add_two_eq_monicChebyshevU n,
      show (n + 1) + 3 = (n + 2) + 2 by omega, monicChebyshevU_add_two R (n + 2),
      monicChebyshevU_add_two R n]
    ring

/-- Evaluating `PaperLib.Polynomial.monicChebyshevU R n` at `2 : R` gives `n + 1`. -/
theorem eval_two_monicChebyshevU {R : Type*} [CommRing R] :
    ∀ n : ℕ, (monicChebyshevU R n).eval 2 = (n : R) + 1
  | 0 => by simp
  | 1 => by
    simp only [monicChebyshevU_one, eval_X, Nat.cast_one]
    ring
  | n + 2 => by
    rw [monicChebyshevU_add_two, eval_sub, eval_mul, eval_X,
      eval_two_monicChebyshevU (n + 1), eval_two_monicChebyshevU n]
    push_cast
    ring

/-- Evaluating `PaperLib.Polynomial.boubaker R n` at `2 : R` for `2 ≤ n` gives `4 * n - 2`. -/
theorem eval_two_boubaker_of_two_le {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (boubaker R n).eval 2 = 4 * (n : R) - 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [boubaker_add_two_eq_monicChebyshevU]
  simp only [eval_add, eval_mul, eval_ofNat]
  rw [eval_two_monicChebyshevU (k + 2), eval_two_monicChebyshevU k]
  push_cast
  ring

end BinomialAndChebyshev

/-! ### Section 3: Boubaker-to-Monomial Transition Matrix and Polynomial Bases -/

section TransitionMatrixAndBasis

/-- The `(N + 1) × (N + 1)` Boubaker-to-monomial transition matrix `M` over `R`, with `(i, j)`
entry equal to the `X ^ j` coefficient of `boubaker R i`. -/
noncomputable def boubakerMatrix (R : Type*) [CommRing R] (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun i j ↦ (boubaker R (i : ℕ)).coeff (j : ℕ)

/-- Definitional unfolding of `PaperLib.Polynomial.boubakerMatrix`. -/
theorem boubakerMatrix_def (R : Type*) [CommRing R] (N : ℕ) :
    boubakerMatrix R N = Matrix.of fun i j : Fin (N + 1) ↦ (boubaker R (i : ℕ)).coeff (j : ℕ) := by
  rfl

@[simp, grind =]
theorem boubakerMatrix_apply (R : Type*) [CommRing R] (N : ℕ) (i j : Fin (N + 1)) :
    boubakerMatrix R N i j = (boubaker R (i : ℕ)).coeff (j : ℕ) := by
  rfl

section MatrixEntries

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Explicit formula for `boubakerMatrix R N i j` in terms of
`PaperLib.Polynomial.boubakerCoeff`. -/
theorem boubakerMatrix_apply_eq_boubakerCoeff (i j : Fin (N + 1)) :
    boubakerMatrix R N i j =
      if (j : ℕ) ≤ (i : ℕ) ∧ Even ((i : ℕ) - (j : ℕ)) then
        (boubakerCoeff (i : ℕ) (((i : ℕ) - (j : ℕ)) / 2) : R)
      else 0 := by
  rw [boubakerMatrix_apply, coeff_boubaker]

/-- Strictly superdiagonal entries of `boubakerMatrix R N` vanish (`i < j`). -/
theorem boubakerMatrix_apply_of_lt {i j : Fin (N + 1)} (h : i < j) :
    boubakerMatrix R N i j = 0 := by
  rw [boubakerMatrix_apply, coeff_boubaker_of_lt h]

/-- Every diagonal entry of `boubakerMatrix R N` equals `1`. -/
@[simp high, grind =]
theorem boubakerMatrix_apply_same (i : Fin (N + 1)) : boubakerMatrix R N i i = 1 := by
  simp only [boubakerMatrix_apply, coeff_boubaker_self]

/-- `boubakerMatrix R N` is lower triangular (`BlockTriangular OrderDual.toDual`). -/
theorem blockTriangular_boubakerMatrix :
    (boubakerMatrix R N).BlockTriangular OrderDual.toDual :=
  fun _ _ hij ↦ boubakerMatrix_apply_of_lt hij

end MatrixEntries

/-- The determinant of `boubakerMatrix R N` is `1`. -/
@[simp, grind =]
theorem det_boubakerMatrix (R : Type*) [CommRing R] (N : ℕ) :
    (boubakerMatrix R N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ blockTriangular_boubakerMatrix]
  simp

/-- `boubakerMatrix R N` is an invertible matrix unit over any commutative ring `R`. -/
theorem isUnit_boubakerMatrix (R : Type*) [CommRing R] (N : ℕ) :
    IsUnit (boubakerMatrix R N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_boubakerMatrix]
  exact isUnit_one

/-- Right-inverse identity `M * M⁻¹ = 1` for `PaperLib.Polynomial.boubakerMatrix`. -/
@[grind =]
theorem boubakerMatrix_mul_inv (R : Type*) [CommRing R] (N : ℕ) :
    boubakerMatrix R N * (boubakerMatrix R N)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [det_boubakerMatrix]; exact isUnit_one)

/-- Left-inverse identity `M⁻¹ * M = 1` for `PaperLib.Polynomial.boubakerMatrix`. -/
@[grind =]
theorem inv_mul_boubakerMatrix (R : Type*) [CommRing R] (N : ℕ) :
    (boubakerMatrix R N)⁻¹ * boubakerMatrix R N = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [det_boubakerMatrix]; exact isUnit_one)

/-- Expansion of `boubaker R i` (`i : Fin (N + 1)`) in the monomial basis via `boubakerMatrix`. -/
theorem boubaker_eq_sum_boubakerMatrix (R : Type*) [CommRing R] (N : ℕ) (i : Fin (N + 1)) :
    boubaker R (i : ℕ) = ∑ j : Fin (N + 1), C (boubakerMatrix R N i j) * X ^ (j : ℕ) := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < N + 1
  · rw [Fintype.sum_eq_single (⟨k, hk⟩ : Fin (N + 1))]
    · simp
    · intro j hj
      rw [ite_eq_right]
      intro hkj
      exact hj (Fin.ext hkj.symm)
  · rw [coeff_boubaker_of_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right (by omega)]

/-- Inverse monomial expansion `X ^ j = ∑ i : Fin (N + 1), C ((M⁻¹)_{j, i}) * B_i(X)` over any
commutative ring `R`. -/
theorem X_pow_eq_sum_inv_boubakerMatrix (R : Type*) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    (X : R[X]) ^ (j : ℕ) =
      ∑ i : Fin (N + 1), C ((boubakerMatrix R N)⁻¹ j i) * boubaker R (i : ℕ) := by
  simp_rw [boubaker_eq_sum_boubakerMatrix R N, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum :
      ∑ k : Fin (N + 1),
          ∑ i : Fin (N + 1),
            C ((boubakerMatrix R N)⁻¹ j i) * (C (boubakerMatrix R N i k) * X ^ (k : ℕ)) =
        ∑ k : Fin (N + 1),
          C (((boubakerMatrix R N)⁻¹ * boubakerMatrix R N) j k) * X ^ (k : ℕ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, mul_assoc]
  rw [hsum, inv_mul_boubakerMatrix, Fintype.sum_eq_single j]
  · simp
  · intro k hkj
    rw [Matrix.one_apply_ne hkj.symm, map_zero, zero_mul]

/-- Matrix-vector evaluation identity `M *ᵥ [1, x, …, x ^ N]ᵀ = [B_0(x), …, B_N(x)]ᵀ`. -/
theorem boubakerMatrix_mulVec_pow (R : Type*) [CommRing R] (N : ℕ) (x : R) :
    boubakerMatrix R N *ᵥ (fun j : Fin (N + 1) ↦ x ^ (j : ℕ)) =
      fun i : Fin (N + 1) ↦ (boubaker R (i : ℕ)).eval x := by
  ext i
  rw [boubaker_eq_sum_boubakerMatrix R N i, eval_finsetSum]
  simp [Matrix.mulVec, dotProduct]

/-- Inverse transition identity `M⁻¹ *ᵥ [B_0(x), …, B_N(x)]ᵀ = [1, x, …, x ^ N]ᵀ`. -/
theorem inv_boubakerMatrix_mulVec_eval (R : Type*) [CommRing R] (N : ℕ) (x : R) :
    (boubakerMatrix R N)⁻¹ *ᵥ (fun i : Fin (N + 1) ↦ (boubaker R (i : ℕ)).eval x) =
      fun j : Fin (N + 1) ↦ x ^ (j : ℕ) := by
  rw [← boubakerMatrix_mulVec_pow, Matrix.mulVec_mulVec, inv_mul_boubakerMatrix,
    Matrix.one_mulVec]

section LinearIndependenceAndSpan

variable {R : Type*} [CommRing R]

/-- The first `N + 1` Boubaker polynomials `B_0, …, B_N` are linearly independent over any
commutative ring `R`. -/
theorem linearIndependent_boubaker_fin (N : ℕ) :
    LinearIndependent R (fun i : Fin (N + 1) ↦ boubaker R (i : ℕ)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Fintype.linearIndependent_iff]
    intro c _ i
    exact Subsingleton.elim _ _
  · induction N with
    | zero =>
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      have h0 := congr_arg (fun p : R[X] ↦ p.coeff (boubaker R 0).natDegree) hc
      simpa [coeff_natDegree, (monic_boubaker R 0).leadingCoeff] using h0
    | succ m ih =>
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have htop1 : (boubaker R (m + 1)).coeff (m + 1) = 1 := by
        rw [← (monic_boubaker R (m + 1)).leadingCoeff, leadingCoeff, natDegree_boubaker]
      have htop : c (Fin.last (m + 1)) = 0 := by
        have hcoeff := congr_arg (fun p : R[X] ↦ p.coeff (m + 1)) hc
        rw [finsetSum_coeff, coeff_zero, Fin.sum_univ_castSucc] at hcoeff
        have hinit :
            ∑ i : Fin (m + 1), (c i.castSucc • boubaker R (i.castSucc : ℕ)).coeff (m + 1) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [AddMonoidAlgebra.coeff_smul_apply, Fin.val_castSucc,
            coeff_boubaker_of_lt i.isLt, smul_zero]
        rw [hinit, zero_add, Fin.val_last, AddMonoidAlgebra.coeff_smul_apply,
          smul_eq_mul, htop1, mul_one] at hcoeff
        exact hcoeff
      have hrest : ∑ i : Fin (m + 1), c i.castSucc • boubaker R (i : ℕ) = 0 := by
        rw [Fin.sum_univ_castSucc, htop, zero_smul, add_zero] at hc
        exact hc
      have hc_init := Fintype.linearIndependent_iff.mp ih (fun i ↦ c i.castSucc) hrest
      intro i
      exact Fin.lastCases htop (fun j ↦ hc_init j) i

/-- The full sequence `PaperLib.Polynomial.boubaker R` is linearly independent over any
commutative ring
`R`. -/
theorem linearIndependent_boubaker :
    LinearIndependent R (boubaker R) := by
  rw [linearIndependent_iff']
  intro s c hsum n hn
  let N : ℕ := s.sup id
  have hmem : ∀ k ∈ s, k < N + 1 := fun k hk ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  let cFin : Fin (N + 1) → R := fun i ↦ if (i : ℕ) ∈ s then c (i : ℕ) else 0
  have hsumFin : ∑ i : Fin (N + 1), cFin i • boubaker R (i : ℕ) = 0 := by
    have hsub : s ⊆ (Finset.univ : Finset (Fin (N + 1))).image Fin.val := by
      intro k hk
      exact Finset.mem_image.mpr ⟨⟨k, hmem k hk⟩, Finset.mem_univ _, rfl⟩
    have himg :
        ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))).image Fin.val,
            (if k ∈ s then c k else 0) • boubaker R k =
          ∑ k ∈ s, c k • boubaker R k := by
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hk ↦ ⟨hsub hk, hk⟩⟩
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext hab)] at himg
    exact himg.trans hsum
  have hzero := Fintype.linearIndependent_iff.mp (linearIndependent_boubaker_fin N) cFin hsumFin
    ⟨n, hmem n hn⟩
  simpa [cFin, hn] using hzero

/-- Every `boubaker R n` with `n ≤ N` lies in `Polynomial.degreeLE R N`. -/
theorem boubaker_mem_degreeLE {N n : ℕ} (hn : n ≤ N) : boubaker R n ∈ degreeLE R N := by
  nontriviality R
  rw [mem_degreeLE, degree_boubaker]
  exact WithBot.coe_le_coe.mpr hn

end LinearIndependenceAndSpan

/-- The span of `B_0, …, B_N` equals `Polynomial.degreeLE R N` over any commutative ring `R`. -/
theorem span_boubaker_eq_degreeLE (R : Type*) [CommRing R] (N : ℕ) :
    Submodule.span R (Set.range fun i : Fin (N + 1) ↦ boubaker R (i : ℕ)) = degreeLE R N := by
  nontriviality R
  have hrange : (Set.range fun i : Fin (N + 1) ↦ boubaker R (i : ℕ)) =
      (boubakerSequence R) '' Set.Iic N := by
    ext p
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iic, boubakerSequence_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Nat.lt_succ_iff.mp i.isLt, hi⟩,
      fun ⟨k, hk, hp⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hp⟩⟩
  rw [hrange]
  exact (boubakerSequence R).span_degreeLE fun i _ ↦ by
    rw [boubakerSequence_apply, (monic_boubaker R i).leadingCoeff]
    exact isUnit_one

/-- Bundled `R`-basis of `Polynomial.degreeLE R N` formed by `B_0, …, B_N` over any commutative
ring `R`. -/
noncomputable def boubakerBasisDegreeLE (R : Type*) [CommRing R] (N : ℕ) :
    Module.Basis (Fin (N + 1)) R (degreeLE R N) :=
  (Module.Basis.span (linearIndependent_boubaker_fin (R := R) N)).map
    (LinearEquiv.ofEq _ _ (span_boubaker_eq_degreeLE R N))

theorem boubakerBasisDegreeLE_def (R : Type*) [CommRing R] (N : ℕ) :
    boubakerBasisDegreeLE R N =
      (Module.Basis.span (linearIndependent_boubaker_fin (R := R) N)).map
        (LinearEquiv.ofEq _ _ (span_boubaker_eq_degreeLE R N)) := by
  rfl

@[simp, grind =]
theorem coe_boubakerBasisDegreeLE_apply (R : Type*) [CommRing R] (N : ℕ)
    (i : Fin (N + 1)) :
    ((boubakerBasisDegreeLE R N i : degreeLE R N) : R[X]) = boubaker R (i : ℕ) := by
  simp [boubakerBasisDegreeLE]

/-- Bundled `R`-basis of `R[X]` formed by `PaperLib.Polynomial.boubaker R` over any commutative
ring `R`. -/
noncomputable def boubakerBasis (R : Type*) [CommRing R] :
    Module.Basis ℕ R R[X] :=
  Module.Basis.mk (linearIndependent_boubaker (R := R)) <| by
    intro p _
    have hmem : p ∈ degreeLE R p.natDegree := mem_degreeLE.mpr degree_le_natDegree
    rw [← span_boubaker_eq_degreeLE R p.natDegree] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩

@[simp, grind =]
theorem boubakerBasis_apply (R : Type*) [CommRing R] (n : ℕ) :
    boubakerBasis R n = boubaker R n :=
  Module.Basis.mk_apply _ _ _

/-- Linear independence of the real Boubaker polynomial functions `B_0, …, B_N` restricted to any
nontrivial compact interval `Set.Icc a b` (`a < b`). -/
theorem linearIndependent_eval_boubaker_Icc {a b : ℝ} (hab : a < b) (N : ℕ) :
    LinearIndependent ℝ
      (fun (i : Fin (N + 1)) (x : Set.Icc a b) ↦ (boubaker ℝ (i : ℕ)).eval x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : ℝ[X] := ∑ i : Fin (N + 1), c i • boubaker ℝ (i : ℕ)
  have hP : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite hab).mono fun x hx ↦ ?_
    have hx0 := congr_fun hc ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx0
    change P.eval x = 0
    rw [eval_finsetSum]
    simpa [smul_eq_C_mul] using hx0
  exact Fintype.linearIndependent_iff.mp (linearIndependent_boubaker_fin (R := ℝ) N) c hP

end TransitionMatrixAndBasis

end PaperLib.Polynomial
