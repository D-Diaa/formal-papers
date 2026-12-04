module

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Legendre Polynomials over Commutative Rings with `2` Invertible and Modulo `p`

Defines the Legendre polynomials `Polynomial.legendreModP R n ∈ R[X]` over any commutative ring
`R` in which `2` is invertible via the affine pullback
$P_n(X) = \widetilde{P}_n(\tfrac{1}{2}(1 - X))$ of Mathlib's `Polynomial.shiftedLegendre`.
Develops their functoriality, parity and endpoint evaluations, two explicit binomial formulas
(both over general `[CommRing R] [Invertible (2 : R)]` and specialized to
`PaperLib.Polynomial.legendre`
in `ℚ[X]`), the even-part factorization showing that $P_n(X)^2$ is a polynomial in $X^2$ of
$X^2$-degree at most $n$, and the characteristic-$p$ Ille--Schur base-$p$ factorization and
index-reflection symmetry $P_{p - 1 - r} = P_r$.

All results in this module are proved under standard Lean axioms.

## Main declarations

- Core & affine API: `Polynomial.legendreModP`, `Polynomial.legendreModP_def`,
  `Polynomial.legendreModP_zero`, `Polynomial.legendreModP_one`, `Polynomial.legendreModP_two`,
  `Polynomial.legendreModP_map`, `Polynomial.legendreModP_rat`,
  `Polynomial.legendreModP_eq_map_legendre`, `Polynomial.eval_legendreModP_eq_eval_shiftedLegendre`,
  `Polynomial.legendreModP_comp_neg`, `Polynomial.eval_neg_legendreModP`,
  `Polynomial.eval_one_legendreModP`, `Polynomial.eval_neg_one_legendreModP`,
  `Polynomial.eval_zero_legendreModP_of_odd`, `Polynomial.eval_zero_legendreModP_of_even`,
  `Polynomial.natDegree_legendreModP_le`, `Polynomial.coeff_legendreModP_of_parity_ne`.
- Explicit binomial formulas: `Polynomial.legendreModP_eq_sum_even_odd`,
  `Polynomial.legendreModP_eq_sum_filter_even_odd`, `Polynomial.legendre_eq_sum_even_odd`,
  `Polynomial.legendre_eq_sum_filter_even_odd`, `Polynomial.legendreModP_eq_sum_one_sub_sq`,
  `Polynomial.legendreModP_eq_sum_filter_one_sub_sq`, `Polynomial.legendre_eq_sum_one_sub_sq`,
  `Polynomial.legendre_eq_sum_filter_one_sub_sq`.
- Even-part factorization: `Polynomial.legendreModPEvenPart`,
  `Polynomial.legendreModPEvenPart_def`,
  `Polynomial.legendreModP_eq_X_pow_mod_mul_evenPart_comp_sq`,
  `Polynomial.natDegree_legendreModPEvenPart_le`, `Polynomial.legendreModP_sq_eq_comp_sq`,
  `Polynomial.natDegree_X_pow_mod_mul_legendreModPEvenPart_sq_le`.
- Modulo-$p$ congruences: `Polynomial.shiftedLegendre_mod_p_step`,
  `Polynomial.legendreModP_illeSchur_step`, `Polynomial.legendreModP_illeSchur`,
  `Polynomial.shiftedLegendre_mod_p_symm`, `Polynomial.legendreModP_symm`.
-/

public section

open PaperLib.Polynomial

namespace Polynomial

open scoped Nat

section Core

/-- The `n`-th Legendre polynomial `Pₙ ∈ R[X]` over a commutative ring `R` with `2` invertible,
defined as the affine pullback `Pₙ(X) = P̃ₙ(⅟2 * (1 - X))` of `Polynomial.shiftedLegendre n`. -/
noncomputable def legendreModP (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) : R[X] :=
  ((shiftedLegendre n).map (Int.castRingHom R)).comp (C (⅟(2 : R)) * (1 - X))

/-- Definitional equation for `Polynomial.legendreModP`. -/
theorem legendreModP_def (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    legendreModP R n =
      ((shiftedLegendre n).map (Int.castRingHom R)).comp (C (⅟(2 : R)) * (1 - X)) := by
  rfl

private theorem ringHom_map_invOf_two {R S : Type*} [CommRing R] [CommRing S]
    [Invertible (2 : R)] [Invertible (2 : S)] (f : R →+* S) :
    f (⅟(2 : R)) = ⅟(2 : S) := by
  symm
  apply invOf_eq_right_inv
  rw [← map_ofNat f 2, ← map_mul, mul_invOf_self, map_one]

/-- Functoriality of `Polynomial.legendreModP` under ring homomorphisms. -/
theorem legendreModP_map {R S : Type*} [CommRing R] [CommRing S]
    [Invertible (2 : R)] [Invertible (2 : S)] (f : R →+* S) (n : ℕ) :
    (legendreModP R n).map f = legendreModP S n := by
  rw [legendreModP_def, legendreModP_def, map_comp, map_map]
  have hcomp : f.comp (Int.castRingHom R) = Int.castRingHom S := RingHom.ext_int _ _
  rw [hcomp]
  congr 1
  simp [ringHom_map_invOf_two f]

private theorem shiftedLegendre_zero_eq : shiftedLegendre 0 = 1 := by
  ext k
  rw [coeff_shiftedLegendre]
  cases k with
  | zero => simp
  | succ k => simp [Nat.choose_eq_zero_of_lt, coeff_one]

private theorem shiftedLegendre_one_eq : shiftedLegendre 1 = 1 - 2 * X := by
  ext k
  rw [coeff_shiftedLegendre]
  match k with
  | 0 => simp
  | 1 => simp [coeff_one]
  | k + 2 =>
    have hlt : 1 < k + 2 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt, coeff_one, coeff_X]

private theorem shiftedLegendre_two_eq : shiftedLegendre 2 = 1 - 6 * X + 6 * X ^ 2 := by
  ext k
  rw [coeff_shiftedLegendre]
  match k with
  | 0 => simp
  | 1 => simp [coeff_one]
  | 2 =>
    simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_one, coeff_X, coeff_X_pow]
    decide
  | k + 3 =>
    have hlt : 2 < k + 3 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt, coeff_one, coeff_X, coeff_X_pow]

/-- The degree-0 Legendre polynomial is `1`. -/
@[simp]
theorem legendreModP_zero (R : Type*) [CommRing R] [Invertible (2 : R)] :
    legendreModP R 0 = 1 := by
  rw [legendreModP_def, shiftedLegendre_zero_eq]
  simp

/-- The degree-1 Legendre polynomial is `X`. -/
@[simp]
theorem legendreModP_one (R : Type*) [CommRing R] [Invertible (2 : R)] :
    legendreModP R 1 = X := by
  rw [legendreModP_def, shiftedLegendre_one_eq]
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat,
    map_X, sub_comp, one_comp, mul_comp, ofNat_comp, X_comp]
  have h2 : (2 : R[X]) * C (⅟(2 : R)) = 1 := by
    rw [← C_ofNat, ← C_mul, mul_invOf_self, map_one]
  calc
    1 - 2 * (C (⅟(2 : R)) * (1 - X)) = 1 - ((2 : R[X]) * C (⅟(2 : R))) * (1 - X) := by ring
    _ = X := by rw [h2]; ring

/-- The degree-2 Legendre polynomial is `(3 * ⅟2) * X ^ 2 - ⅟2`. -/
theorem legendreModP_two (R : Type*) [CommRing R] [Invertible (2 : R)] :
    legendreModP R 2 = C (3 * ⅟(2 : R)) * X ^ 2 - C (⅟(2 : R)) := by
  rw [legendreModP_def, shiftedLegendre_two_eq]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_pow, map_X, add_comp, sub_comp, one_comp, mul_comp,
    ofNat_comp, pow_comp, X_comp]
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  have hC : C (3 * ⅟(2 : R)) = C (3 : R) * C (⅟(2 : R)) := by rw [C_mul]
  have h2C : (2 : R[X]) * C (⅟(2 : R)) = 1 := by
    rw [← C_ofNat, ← C_mul, h2, map_one]
  calc
    1 - 6 * (C (⅟(2 : R)) * (1 - X)) + 6 * (C (⅟(2 : R)) * (1 - X)) ^ 2
        = 1 - 3 * ((2 : R[X]) * C (⅟(2 : R))) * (1 - X) +
            3 * ((2 : R[X]) * C (⅟(2 : R))) * C (⅟(2 : R)) * (1 - X) ^ 2 := by ring
    _ = 1 - 3 * (1 - X) + 3 * C (⅟(2 : R)) * (1 - X) ^ 2 := by rw [h2C]; ring
    _ = C (3 : R) * C (⅟(2 : R)) * X ^ 2 -
          ((4 : R[X]) * C (⅟(2 : R)) - 3 * C (⅟(2 : R))) +
          (3 * X - 3 * ((2 : R[X]) * C (⅟(2 : R))) * X) +
          (2 * ((2 : R[X]) * C (⅟(2 : R))) - 2) := by
            rw [C_ofNat]; ring
    _ = C (3 * ⅟(2 : R)) * X ^ 2 - C (⅟(2 : R)) := by
          rw [h2C, hC]; ring

/-- Over `ℚ`, `Polynomial.legendreModP ℚ n` agrees with `PaperLib.Polynomial.legendre n`. -/
theorem legendreModP_rat (n : ℕ) :
    legendreModP ℚ n = legendre n := by
  rw [legendreModP_def, legendre_def]
  have h : (⅟(2 : ℚ)) = (1 / 2 : ℚ) := by
    apply invOf_eq_right_inv
    norm_num
  rw [h]

/-- Over any `ℚ`-algebra `R` with `2` invertible, `legendreModP R n` is the scalar extension of
`PaperLib.Polynomial.legendre n`. -/
theorem legendreModP_eq_map_legendre {R : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    (n : ℕ) : legendreModP R n = (legendre n).map (algebraMap ℚ R) := by
  rw [← legendreModP_rat n, legendreModP_map (algebraMap ℚ R) n]

/-- Evaluation of `legendreModP R n` expressed via evaluation of `shiftedLegendre n`. -/
theorem eval_legendreModP_eq_eval_shiftedLegendre (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (x : R) :
    (legendreModP R n).eval x =
      ((shiftedLegendre n).map (Int.castRingHom R)).eval (⅟(2 : R) * (1 - x)) := by
  rw [legendreModP_def, eval_comp]
  simp

/-- Parity identity `Pₙ(-X) = (-1)^n Pₙ(X)` in `R[X]`. -/
theorem legendreModP_comp_neg (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    (legendreModP R n).comp (-X) = C ((-1 : R) ^ n) * legendreModP R n := by
  rw [legendreModP_def, comp_assoc]
  have hlin :
      (C (⅟(2 : R)) * (1 - X)).comp (-X) = (1 - X : R[X]).comp (C (⅟(2 : R)) * (1 - X)) := by
    simp only [mul_comp, C_comp, sub_comp, one_comp, X_comp]
    have h2C : (2 : R[X]) * C (⅟(2 : R)) = 1 := by
      rw [← C_ofNat, ← C_mul, mul_invOf_self, map_one]
    calc
      C (⅟(2 : R)) * (1 - -X) = C (⅟(2 : R)) * (1 + X) := by ring
      _ = ((2 : R[X]) * C (⅟(2 : R))) - C (⅟(2 : R)) * (1 - X) := by ring
      _ = 1 - C (⅟(2 : R)) * (1 - X) := by rw [h2C]
  rw [hlin, ← comp_assoc]
  have hsymm :
      ((shiftedLegendre n).map (Int.castRingHom R)).comp (1 - X) =
        C ((-1 : R) ^ n) * (shiftedLegendre n).map (Int.castRingHom R) := by
    have hZ := congrArg (Polynomial.map (Int.castRingHom R))
      (neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq n)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      map_comp, Polynomial.map_sub, map_X] at hZ
    have hmul :
        C ((-1 : R) ^ n) * ((shiftedLegendre n).map (Int.castRingHom R)).comp (1 - X) =
          (shiftedLegendre n).map (Int.castRingHom R) := by
      simpa [map_pow, map_neg, map_one] using hZ
    calc
      ((shiftedLegendre n).map (Int.castRingHom R)).comp (1 - X)
          = C ((-1 : R) ^ n) * (C ((-1 : R) ^ n) *
              ((shiftedLegendre n).map (Int.castRingHom R)).comp (1 - X)) := by
            rw [← mul_assoc, ← C_mul, ← mul_pow]; simp
      _ = C ((-1 : R) ^ n) * (shiftedLegendre n).map (Int.castRingHom R) := by rw [hmul]
  rw [hsymm, mul_comp, C_comp]

/-- Parity under negation: `Pₙ(-x) = (-1)^n Pₙ(x)`. -/
theorem eval_neg_legendreModP (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) (x : R) :
    (legendreModP R n).eval (-x) = (-1 : R) ^ n * (legendreModP R n).eval x := by
  have h := congrArg (eval x) (legendreModP_comp_neg R n)
  simpa [eval_comp] using h

/-- Endpoint value `Pₙ(1) = 1`. -/
@[simp]
theorem eval_one_legendreModP (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    (legendreModP R n).eval 1 = 1 := by
  rw [eval_legendreModP_eq_eval_shiftedLegendre, sub_self, mul_zero, ← coeff_zero_eq_eval_zero,
    coeff_map, coeff_shiftedLegendre]
  simp

/-- Endpoint value `Pₙ(-1) = (-1)^n`. -/
@[simp]
theorem eval_neg_one_legendreModP (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    (legendreModP R n).eval (-1) = (-1 : R) ^ n := by
  rw [eval_neg_legendreModP, eval_one_legendreModP, mul_one]

/-- For odd `n`, `Pₙ(0) = 0`. -/
theorem eval_zero_legendreModP_of_odd (R : Type*) [CommRing R] [Invertible (2 : R)]
    {n : ℕ} (hn : Odd n) : (legendreModP R n).eval 0 = 0 := by
  have h := eval_neg_legendreModP R n 0
  rw [neg_zero, hn.neg_one_pow, neg_one_mul] at h
  have h2 : (2 : R) * (legendreModP R n).eval 0 = 0 := by
    calc
      (2 : R) * (legendreModP R n).eval 0
          = (legendreModP R n).eval 0 + (legendreModP R n).eval 0 := two_mul _
      _ = -((legendreModP R n).eval 0) + (legendreModP R n).eval 0 :=
            congrArg (· + (legendreModP R n).eval 0) h
      _ = 0 := neg_add_cancel _
  calc
    (legendreModP R n).eval 0 = ⅟(2 : R) * ((2 : R) * (legendreModP R n).eval 0) := by
      rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = 0 := by rw [h2, mul_zero]

/-- Degree upper bound `(legendreModP R n).natDegree ≤ n`. -/
theorem natDegree_legendreModP_le (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    (legendreModP R n).natDegree ≤ n := by
  rw [legendreModP_def]
  calc
    (((shiftedLegendre n).map (Int.castRingHom R)).comp (C (⅟(2 : R)) * (1 - X))).natDegree
        ≤ ((shiftedLegendre n).map (Int.castRingHom R)).natDegree *
            (C (⅟(2 : R)) * (1 - X)).natDegree := natDegree_comp_le
    _ ≤ (shiftedLegendre n).natDegree * 1 := by
          apply Nat.mul_le_mul natDegree_map_le
          calc
            (C (⅟(2 : R)) * (1 - X)).natDegree
                ≤ (C (⅟(2 : R))).natDegree + (1 - X : R[X]).natDegree := natDegree_mul_le
            _ ≤ 0 + max (1 : R[X]).natDegree X.natDegree := by
                  rw [natDegree_C]
                  exact Nat.add_le_add_left (natDegree_sub_le _ _) _
            _ ≤ 1 := by simp [natDegree_X_le]
    _ = n := by rw [mul_one, natDegree_shiftedLegendre]

/-- Coefficients of `legendreModP R n` vanish whenever the index has opposite parity to `n`. -/
theorem coeff_legendreModP_of_parity_ne (R : Type*) [CommRing R] [Invertible (2 : R)]
    {n i : ℕ} (h : i % 2 ≠ n % 2) : (legendreModP R n).coeff i = 0 := by
  have hcomp := congrArg (fun p ↦ p.coeff i) (legendreModP_comp_neg R n)
  have hneg : ((legendreModP R n).comp (-X)).coeff i =
      (-1 : R) ^ i * (legendreModP R n).coeff i := by
    rw [show (-X : R[X]) = C (-1 : R) * X by simp, comp_C_mul_X_coeff]
    ring
  rw [hneg, coeff_C_mul] at hcomp
  have hpar : (-1 : R) ^ n = -((-1 : R) ^ i) := by
    rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd n with hn | hn
    · exfalso; apply h; rw [Nat.even_iff.mp hi, Nat.even_iff.mp hn]
    · rw [hi.neg_one_pow, hn.neg_one_pow]
    · rw [hi.neg_one_pow, hn.neg_one_pow, neg_neg]
    · exfalso; apply h; rw [Nat.odd_iff.mp hi, Nat.odd_iff.mp hn]
  rw [hpar, neg_mul] at hcomp
  have h2 : (2 : R) * ((-1 : R) ^ i * (legendreModP R n).coeff i) = 0 := by
    calc
      (2 : R) * ((-1 : R) ^ i * (legendreModP R n).coeff i)
          = (-1 : R) ^ i * (legendreModP R n).coeff i +
              (-1 : R) ^ i * (legendreModP R n).coeff i := two_mul _
      _ = -((-1 : R) ^ i * (legendreModP R n).coeff i) +
            (-1 : R) ^ i * (legendreModP R n).coeff i :=
              congrArg (· + (-1 : R) ^ i * (legendreModP R n).coeff i) hcomp
      _ = 0 := neg_add_cancel _
  have hmul0 : (-1 : R) ^ i * (legendreModP R n).coeff i = 0 := by
    calc
      (-1 : R) ^ i * (legendreModP R n).coeff i
          = ⅟(2 : R) * ((2 : R) * ((-1 : R) ^ i * (legendreModP R n).coeff i)) := by
            rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = 0 := by rw [h2, mul_zero]
  calc
    (legendreModP R n).coeff i
        = (-1 : R) ^ i * ((-1 : R) ^ i * (legendreModP R n).coeff i) := by
          rw [← mul_assoc, ← mul_pow]; simp
    _ = 0 := by rw [hmul0, mul_zero]

end Core

section ExplicitFormulas

/-- Integral numerator `2^r * P_r(X) ∈ ℤ[X]`, used to transfer identities proved over `ℚ`
into every commutative ring `R` with `2` invertible. -/
private noncomputable def scaledLegendreInt (r : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (r + 1),
    C ((shiftedLegendre r).coeff k) * C (2 : ℤ) ^ (r - k) * (1 - X) ^ k

private theorem C_two_pow_mul_legendreModP_eq_map_scaledLegendreInt
    (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    C ((2 : R) ^ r) * legendreModP R r = (scaledLegendreInt r).map (Int.castRingHom R) := by
  rw [legendreModP_def, scaledLegendreInt, Polynomial.map_sum]
  have hdeg : ((shiftedLegendre r).map (Int.castRingHom R)).natDegree ≤ r := by
    calc
      ((shiftedLegendre r).map (Int.castRingHom R)).natDegree
          ≤ (shiftedLegendre r).natDegree := natDegree_map_le
      _ = r := natDegree_shiftedLegendre r
  rw [comp_eq_sum_left, sum_eq_of_subset _ (fun _ ↦ by simp) (s := Finset.range (r + 1)) (by
    intro k hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((le_natDegree_of_mem_supp _ hk).trans hdeg))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    map_C, map_X, coeff_map, Int.coe_castRingHom, Int.cast_ofNat]
  rw [mul_pow, ← C_pow]
  have hpow : (2 : R) ^ r * (⅟(2 : R)) ^ k = (2 : R) ^ (r - k) := by
    calc
      (2 : R) ^ r * (⅟(2 : R)) ^ k
          = (2 : R) ^ (r - k + k) * (⅟(2 : R)) ^ k := by rw [Nat.sub_add_cancel hkr]
      _ = (2 : R) ^ (r - k) * ((2 : R) * ⅟(2 : R)) ^ k := by rw [pow_add, mul_pow]; ring
      _ = (2 : R) ^ (r - k) := by rw [mul_invOf_self, one_pow, mul_one]
  calc
    C ((2 : R) ^ r) * (C (((shiftedLegendre r).coeff k : ℤ) : R) *
        (C ((⅟(2 : R)) ^ k) * (1 - X) ^ k))
        = C (((shiftedLegendre r).coeff k : ℤ) : R) *
            C ((2 : R) ^ r * (⅟(2 : R)) ^ k) * (1 - X) ^ k := by
              rw [C_mul]; ring
    _ = C (((shiftedLegendre r).coeff k : ℤ) : R) * C (2 : R) ^ (r - k) * (1 - X) ^ k := by
          rw [hpow, C_pow]

private theorem legendreModP_eq_invOf_two_pow_mul_map_scaledLegendreInt
    (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    legendreModP R r = C ((⅟(2 : R)) ^ r) * (scaledLegendreInt r).map (Int.castRingHom R) := by
  rw [← C_two_pow_mul_legendreModP_eq_map_scaledLegendreInt R r, ← mul_assoc, ← C_mul,
    ← mul_pow, invOf_mul_self, one_pow, map_one, one_mul]

private theorem map_rat_scaledLegendreInt (r : ℕ) :
    (scaledLegendreInt r).map (Int.castRingHom ℚ) = C ((2 : ℚ) ^ r) * legendre r := by
  rw [← C_two_pow_mul_legendreModP_eq_map_scaledLegendreInt ℚ r, legendreModP_rat]

private theorem scaledLegendreInt_eq_sum_even_odd (r : ℕ) :
    scaledLegendreInt r =
      ∑ k ∈ Finset.range (r / 2 + 1),
        C ((-1 : ℤ) ^ k * (r.choose k : ℤ) * ((2 * r - 2 * k).choose (r - 2 * k) : ℤ)) *
          X ^ (r - 2 * k) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_rat_scaledLegendreInt]
  have hfac_ne : (C (r ! : ℚ) : ℚ[X]) ≠ 0 := by
    rw [ne_eq, C_eq_zero]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  apply mul_left_cancel₀ hfac_ne
  have hrod : C (r ! : ℚ) * (C ((2 : ℚ) ^ r) * legendre r) =
      derivative^[r] ((X ^ 2 - 1 : ℚ[X]) ^ r) := by
    rw [← mul_assoc, ← C_mul, mul_comm (r ! : ℚ), rodrigues_legendre]
  rw [hrod]
  have hexp : (X ^ 2 - 1 : ℚ[X]) ^ r =
      ∑ k ∈ Finset.range (r + 1),
        C ((-1 : ℚ) ^ k * (r.choose k : ℚ)) * X ^ (2 * r - 2 * k) := by
    rw [show (X ^ 2 - 1 : ℚ[X]) = (-1 : ℚ[X]) + X ^ 2 by ring, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← pow_mul, show 2 * (r - k) = 2 * r - 2 * k by omega]
    have hC : C ((-1 : ℚ) ^ k * (r.choose k : ℚ)) = (-1 : ℚ[X]) ^ k * (r.choose k : ℚ[X]) := by
      simp [map_mul, map_pow]
    rw [hC]
    ring
  rw [hexp, iterate_derivative_sum]
  have hsub : Finset.range (r / 2 + 1) ⊆ Finset.range (r + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 * k ≤ r := by
      have := Finset.mem_range.mp hk
      omega
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, Int.coe_castRingHom,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have hsub_r : 2 * r - 2 * k - r = r - 2 * k := by omega
    have hdesc : (2 * r - 2 * k).descFactorial r =
        r ! * (2 * r - 2 * k).choose (r - 2 * k) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      congr 1
      have hle : r ≤ 2 * r - 2 * k := by omega
      rw [← Nat.choose_symm hle, hsub_r]
    rw [hsub_r, hdesc, Nat.cast_mul]
    simp only [C_mul, C_pow, C_neg, C_1]
    ring
  · intro k hk hk'
    have hgt : 2 * r - 2 * k < r := by
      rw [Finset.mem_range] at hk hk'
      omega
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
      Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
    simp

/-- Explicit power-basis formula for `legendreModP R r` summed over `k ∈ Finset.range (r / 2 + 1)`.
-/
theorem legendreModP_eq_sum_even_odd (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    legendreModP R r =
      C ((⅟(2 : R)) ^ r) *
        ∑ k ∈ Finset.range (r / 2 + 1),
          C ((-1 : R) ^ k * (r.choose k : R) *
            ((2 * r - 2 * k).choose (r - 2 * k) : R)) * X ^ (r - 2 * k) := by
  rw [legendreModP_eq_invOf_two_pow_mul_map_scaledLegendreInt,
    scaledLegendreInt_eq_sum_even_odd, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.map_mul, Polynomial.map_pow, map_X]

/-- Explicit power-basis formula for `legendreModP R r` summed over indices `i ≤ r` of the same
parity as `r`. -/
theorem legendreModP_eq_sum_filter_even_odd (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    legendreModP R r =
      C ((⅟(2 : R)) ^ r) *
        ∑ i ∈ (Finset.range (r + 1)).filter (fun i ↦ i % 2 = r % 2),
          C ((-1 : R) ^ ((r - i) / 2) * (r.choose ((r - i) / 2) : R) *
            ((r + i).choose i : R)) * X ^ i := by
  rw [legendreModP_eq_sum_even_odd]
  congr 1
  refine Finset.sum_nbij (fun k ↦ r - 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    dsimp only at heq
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨(r - i) / 2, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]; omega
    · dsimp only; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have h1 : (r - (r - 2 * k)) / 2 = k := by omega
    have h2 : r + (r - 2 * k) = 2 * r - 2 * k := by omega
    rw [h1, h2]

/-- Explicit power-basis formula for `PaperLib.Polynomial.legendre r` in `ℚ[X]`. -/
theorem legendre_eq_sum_even_odd (r : ℕ) :
    legendre r =
      C ((2 : ℚ) ^ r)⁻¹ *
        ∑ k ∈ Finset.range (r / 2 + 1),
          C ((-1 : ℚ) ^ k * (r.choose k : ℚ) *
            ((2 * r - 2 * k).choose (r - 2 * k) : ℚ)) * X ^ (r - 2 * k) := by
  rw [← legendreModP_rat r, legendreModP_eq_sum_even_odd]
  have hinv : (⅟(2 : ℚ)) ^ r = ((2 : ℚ) ^ r)⁻¹ := by
    rw [invOf_eq_inv, inv_pow]
  rw [hinv]

/-- Parity-filtered explicit power-basis formula for `PaperLib.Polynomial.legendre r` in `ℚ[X]`. -/
theorem legendre_eq_sum_filter_even_odd (r : ℕ) :
    legendre r =
      C ((2 : ℚ) ^ r)⁻¹ *
        ∑ i ∈ (Finset.range (r + 1)).filter (fun i ↦ i % 2 = r % 2),
          C ((-1 : ℚ) ^ ((r - i) / 2) * (r.choose ((r - i) / 2) : ℚ) *
            ((r + i).choose i : ℚ)) * X ^ i := by
  rw [← legendreModP_rat r, legendreModP_eq_sum_filter_even_odd]
  have hinv : (⅟(2 : ℚ)) ^ r = ((2 : ℚ) ^ r)⁻¹ := by
    rw [invOf_eq_inv, inv_pow]
  rw [hinv]

/-- Constant-term evaluation at `0` for even index `n`. -/
theorem eval_zero_legendreModP_of_even (R : Type*) [CommRing R] [Invertible (2 : R)]
    {n : ℕ} (hn : Even n) :
    (legendreModP R n).eval 0 =
      (-1 : R) ^ (n / 2) * (n.choose (n / 2) : R) * (⅟(2 : R)) ^ n := by
  rw [legendreModP_eq_sum_even_odd, eval_mul, eval_C]
  have heval_sum :
      eval 0 (∑ k ∈ Finset.range (n / 2 + 1),
          C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
            X ^ (n - 2 * k)) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          eval 0 (C ((-1 : R) ^ k * (n.choose k : R) *
            ((2 * n - 2 * k).choose (n - 2 * k) : R)) * X ^ (n - 2 * k)) :=
    map_sum (evalRingHom 0) _ _
  rw [heval_sum]
  have hmem : n / 2 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  rw [Finset.sum_eq_single (n / 2)]
  · obtain ⟨m, rfl⟩ := hn
    have hdiv : (m + m) / 2 = m := by omega
    have hsub : m + m - 2 * m = 0 := by omega
    rw [hdiv, hsub]
    simp [mul_comm, mul_left_comm]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    obtain ⟨m, rfl⟩ := hn
    have hpos : m + m - 2 * k ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro hnot; exact absurd hmem hnot

private theorem scaledLegendreInt_eq_sum_binom_sq (r : ℕ) :
    scaledLegendreInt r =
      ∑ m ∈ Finset.range (r + 1),
        C ((r.choose m : ℤ) ^ 2) * (X - 1) ^ (r - m) * (X + 1) ^ m := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_rat_scaledLegendreInt]
  have hfac_ne : (C (r ! : ℚ) : ℚ[X]) ≠ 0 := by
    rw [ne_eq, C_eq_zero]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  apply mul_left_cancel₀ hfac_ne
  have hrod : C (r ! : ℚ) * (C ((2 : ℚ) ^ r) * legendre r) =
      derivative^[r] ((X + 1 : ℚ[X]) ^ r * (X - 1 : ℚ[X]) ^ r) := by
    rw [← mul_assoc, ← C_mul, mul_comm (r ! : ℚ), rodrigues_legendre, ← mul_pow]
    congr 2
    ring
  rw [hrod, iterate_derivative_mul, Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h1 : derivative^[r - m] ((X + 1 : ℚ[X]) ^ r) =
      (r.descFactorial (r - m)) • (X + 1 : ℚ[X]) ^ m := by
    have := iterate_derivative_X_add_pow (R := ℚ) r (r - m) 1
    simpa [Nat.sub_sub_self hmr] using this
  have h2 : derivative^[m] ((X - 1 : ℚ[X]) ^ r) =
      (r.descFactorial m) • (X - 1 : ℚ[X]) ^ (r - m) := by
    simpa using iterate_derivative_X_sub_pow (R := ℚ) r m 1
  rw [h1, h2]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_one, map_C, map_X, Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast,
    nsmul_eq_mul]
  have hcomb : r.choose m * r.descFactorial (r - m) * r.descFactorial m =
      r ! * r.choose m ^ 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm hmr]
    have hmul : (r - m)! * m ! * r.choose m = r ! := by
      have h := Nat.choose_mul_factorial_mul_factorial hmr
      linarith
    calc
      r.choose m * ((r - m)! * r.choose m) * (m ! * r.choose m)
          = ((r - m)! * m ! * r.choose m) * r.choose m ^ 2 := by ring
      _ = r ! * r.choose m ^ 2 := by rw [hmul]
  have hcomb_cast :
      (r.choose m : ℚ[X]) * (r.descFactorial (r - m) : ℚ[X]) * (r.descFactorial m : ℚ[X]) =
        C (r ! : ℚ) * C ((r.choose m : ℚ) ^ 2) := by
    have := congrArg (fun n : ℕ ↦ (n : ℚ[X])) hcomb
    simpa [map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow] using this
  calc
    (r.choose m : ℚ[X]) * ((r.descFactorial (r - m) : ℚ[X]) * (X + 1) ^ m *
        ((r.descFactorial m : ℚ[X]) * (X - 1) ^ (r - m)))
        = ((r.choose m : ℚ[X]) * (r.descFactorial (r - m) : ℚ[X]) * (r.descFactorial m : ℚ[X])) *
            (X - 1) ^ (r - m) * (X + 1) ^ m := by ring
    _ = C (r ! : ℚ) * (C ((r.choose m : ℚ) ^ 2) * (X - 1) ^ (r - m) * (X + 1) ^ m) := by
          rw [hcomb_cast]; ring

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (lcoeff R m) f s

private theorem coeff_X_sq_add_C_pow (R : Type*) [CommRing R] (c : R) (j : ℕ) :
    ((X ^ 2 + C c) ^ j).coeff j =
      if Even j then ((j.choose (j / 2) : R) * c ^ (j / 2)) else 0 := by
  rw [add_pow, coeff_finset_sum]
  split_ifs with hj
  · obtain ⟨k, rfl⟩ := hj
    have hk_mem : k ∈ Finset.range (k + k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · rw [← pow_mul, ← C_pow,
        show (X ^ (2 * k) * C (c ^ (k + k - k)) * ((k + k).choose k : R[X])) =
          C (((k + k).choose k : R) * c ^ k) * X ^ (k + k) by
            rw [show k + k - k = k by omega, show 2 * k = k + k by omega, C_mul, map_natCast]
            ring]
      rw [coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        show (k + k) / 2 = k by omega]
    · intro t ht hne
      rw [← pow_mul, ← C_pow,
        show (X ^ (2 * t) * C (c ^ (k + k - t)) * ((k + k).choose t : R[X])) =
          C (((k + k).choose t : R) * c ^ (k + k - t)) * X ^ (2 * t) by
            rw [C_mul, map_natCast]; ring]
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · intro hnot; exact absurd hk_mem hnot
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← pow_mul, ← C_pow,
      show (X ^ (2 * t) * C (c ^ (j - t)) * (j.choose t : R[X])) =
        C ((j.choose t : R) * c ^ (j - t)) * X ^ (2 * t) by
          rw [C_mul, map_natCast]; ring]
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun heq ↦ absurd ⟨t, by omega⟩ hj)]

private theorem sum_binom_sq_eq_sum_one_sub_sq (r : ℕ) :
    (∑ m ∈ Finset.range (r + 1),
        C ((r.choose m : ℤ) ^ 2) * (X - 1) ^ (r - m) * (X + 1) ^ m) =
      ∑ k ∈ Finset.range (r / 2 + 1),
        C ((-1 : ℤ) ^ k * (r.choose (r - 2 * k) : ℤ) * ((2 * k).choose k : ℤ)) *
          (1 - X ^ 2) ^ k * (2 * X) ^ (r - 2 * k) := by
  let A : ℤ[X] := X - 1
  let B : ℤ[X] := X + 1
  have hpoly : ((X + C A : (ℤ[X])[X]) * (X + C B)) ^ r =
      ((X ^ 2 + C (A * B)) + C (A + B) * X) ^ r := by
    congr 1
    simp only [map_mul, map_add]
    ring
  have hcoeff := congrArg (fun p : (ℤ[X])[X] ↦ p.coeff r) hpoly
  have hlhs : (((X + C A : (ℤ[X])[X]) * (X + C B)) ^ r).coeff r =
      ∑ m ∈ Finset.range (r + 1),
        C ((r.choose m : ℤ) ^ 2) * A ^ (r - m) * B ^ m := by
    rw [mul_pow, coeff_mul]
    have hant :
        ∑ x ∈ Finset.antidiagonal r, ((X + C A) ^ r).coeff x.1 * ((X + C B) ^ r).coeff x.2 =
          ∑ m ∈ Finset.range (r + 1),
            ((X + C A) ^ r).coeff m * ((X + C B) ^ r).coeff (r - m) :=
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ ((X + C A) ^ r).coeff i * ((X + C B) ^ r).coeff j) r
    rw [hant]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hc : ∀ (u : ℤ[X]) (i : ℕ), i ≤ r →
        ((X + C u : (ℤ[X])[X]) ^ r).coeff i = (r.choose i : ℤ[X]) * u ^ (r - i) := by
      intro u i hi
      rw [add_pow, coeff_finset_sum]
      have himem : i ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      rw [Finset.sum_eq_single i]
      · rw [← C_pow,
          show (X ^ i * C (u ^ (r - i)) * (r.choose i : (ℤ[X])[X])) =
            C ((r.choose i : ℤ[X]) * u ^ (r - i)) * X ^ i by
              rw [C_mul, map_natCast]; ring]
        rw [coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · intro t _ hne
        rw [← C_pow,
          show (X ^ t * C (u ^ (r - t)) * (r.choose t : (ℤ[X])[X])) =
            C ((r.choose t : ℤ[X]) * u ^ (r - t)) * X ^ t by
              rw [C_mul, map_natCast]; ring]
        rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)]
      · intro hnot; exact absurd himem hnot
    rw [hc A m hmr, hc B (r - m) (Nat.sub_le r m), Nat.sub_sub_self hmr,
      Nat.choose_symm hmr]
    rw [map_pow, map_natCast]
    ring
  have hrhs : (((X ^ 2 + C (A * B) : (ℤ[X])[X]) + C (A + B) * X) ^ r).coeff r =
      ∑ k ∈ Finset.range (r / 2 + 1),
        C ((-1 : ℤ) ^ k * (r.choose (r - 2 * k) : ℤ) * ((2 * k).choose k : ℤ)) *
          (1 - X ^ 2) ^ k * (2 * X) ^ (r - 2 * k) := by
    rw [add_pow, coeff_finset_sum]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (((X ^ 2 + C (A * B) : (ℤ[X])[X]) ^ j * (C (A + B) * X) ^ (r - j) *
            (r.choose j : (ℤ[X])[X])).coeff r) =
          if Even j then
            (r.choose j : ℤ[X]) * ((j.choose (j / 2) : ℤ[X]) * (A * B) ^ (j / 2)) *
              (A + B) ^ (r - j)
          else 0 := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow, ← C_pow]
      have hre :
          (X ^ 2 + C (A * B) : (ℤ[X])[X]) ^ j * (C ((A + B) ^ (r - j)) * X ^ (r - j)) *
              (r.choose j : (ℤ[X])[X]) =
            C ((r.choose j : ℤ[X]) * (A + B) ^ (r - j)) *
              ((X ^ 2 + C (A * B)) ^ j * X ^ (r - j)) := by
        rw [C_mul (a := (r.choose j : ℤ[X])), map_natCast]
        ring
      rw [hre, coeff_C_mul, coeff_mul_X_pow',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le r j) h),
        Nat.sub_sub_self hjr, coeff_X_sq_add_C_pow]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun k ↦ 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, even_two_mul k⟩
    · intro k₁ _ k₂ _ heq
      dsimp only at heq
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨k, rfl⟩ := hj.2
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hk2 : 2 * k ≤ r := by omega
      have hAB : A * B = -(1 - X ^ 2) := by dsimp only [A, B]; ring
      have hAaddB : A + B = 2 * X := by dsimp only [A, B]; ring
      rw [show (2 * k) / 2 = k by omega, Nat.choose_symm hk2, hAB, hAaddB,
        show (-(1 - X ^ 2) : ℤ[X]) ^ k = (-1 : ℤ[X]) ^ k * (1 - X ^ 2) ^ k by
          rw [← mul_pow]; congr 1; ring]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
  simpa only [A, B] using hlhs.symm.trans (hcoeff.trans hrhs)

private theorem scaledLegendreInt_eq_sum_one_sub_sq (r : ℕ) :
    scaledLegendreInt r =
      ∑ k ∈ Finset.range (r / 2 + 1),
        C ((-1 : ℤ) ^ k * (r.choose (r - 2 * k) : ℤ) * ((2 * k).choose k : ℤ)) *
          (1 - X ^ 2) ^ k * (2 * X) ^ (r - 2 * k) :=
  (scaledLegendreInt_eq_sum_binom_sq r).trans (sum_binom_sq_eq_sum_one_sub_sq r)

/-- Explicit expansion of `legendreModP R r` in powers of `1 - X ^ 2` and `2 * X`, summed over
`k ∈ Finset.range (r / 2 + 1)`. -/
theorem legendreModP_eq_sum_one_sub_sq (R : Type*) [CommRing R] [Invertible (2 : R)] (r : ℕ) :
    legendreModP R r =
      C ((⅟(2 : R)) ^ r) *
        ∑ k ∈ Finset.range (r / 2 + 1),
          C ((-1 : R) ^ k * (r.choose (r - 2 * k) : R) * ((2 * k).choose k : R)) *
            (1 - X ^ 2) ^ k * (2 * X) ^ (r - 2 * k) := by
  rw [legendreModP_eq_invOf_two_pow_mul_map_scaledLegendreInt,
    scaledLegendreInt_eq_sum_one_sub_sq, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_ofNat, map_X]

/-- Parity-filtered expansion of `legendreModP R r` in powers of `1 - X ^ 2` and `2 * X`. -/
theorem legendreModP_eq_sum_filter_one_sub_sq (R : Type*) [CommRing R] [Invertible (2 : R)]
    (r : ℕ) :
    legendreModP R r =
      C ((⅟(2 : R)) ^ r) *
        ∑ i ∈ (Finset.range (r + 1)).filter (fun i ↦ i % 2 = r % 2),
          C ((-1 : R) ^ ((r - i) / 2) * (r.choose i : R) *
            ((r - i).choose ((r - i) / 2) : R)) *
            (1 - X ^ 2) ^ ((r - i) / 2) * (2 * X) ^ i := by
  rw [legendreModP_eq_sum_one_sub_sq]
  congr 1
  refine Finset.sum_nbij (fun k ↦ r - 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    dsimp only at heq
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨(r - i) / 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have h1 : r - (r - 2 * k) = 2 * k := by omega
    have h2 : (r - (r - 2 * k)) / 2 = k := by omega
    rw [h2, h1]

/-- Explicit expansion of `PaperLib.Polynomial.legendre r` in powers of `1 - X ^ 2` and `2 * X` in
`ℚ[X]`.
-/
theorem legendre_eq_sum_one_sub_sq (r : ℕ) :
    legendre r =
      C ((2 : ℚ) ^ r)⁻¹ *
        ∑ k ∈ Finset.range (r / 2 + 1),
          C ((-1 : ℚ) ^ k * (r.choose (r - 2 * k) : ℚ) * ((2 * k).choose k : ℚ)) *
            (1 - X ^ 2) ^ k * (2 * X) ^ (r - 2 * k) := by
  rw [← legendreModP_rat r, legendreModP_eq_sum_one_sub_sq]
  have hinv : (⅟(2 : ℚ)) ^ r = ((2 : ℚ) ^ r)⁻¹ := by
    rw [invOf_eq_inv, inv_pow]
  rw [hinv]

/-- Parity-filtered expansion of `PaperLib.Polynomial.legendre r` in powers of `1 - X ^ 2` and `2 *
X`
in `ℚ[X]`. -/
theorem legendre_eq_sum_filter_one_sub_sq (r : ℕ) :
    legendre r =
      C ((2 : ℚ) ^ r)⁻¹ *
        ∑ i ∈ (Finset.range (r + 1)).filter (fun i ↦ i % 2 = r % 2),
          C ((-1 : ℚ) ^ ((r - i) / 2) * (r.choose i : ℚ) *
            ((r - i).choose ((r - i) / 2) : ℚ)) *
            (1 - X ^ 2) ^ ((r - i) / 2) * (2 * X) ^ i := by
  rw [← legendreModP_rat r, legendreModP_eq_sum_filter_one_sub_sq]
  have hinv : (⅟(2 : ℚ)) ^ r = ((2 : ℚ) ^ r)⁻¹ := by
    rw [invOf_eq_inv, inv_pow]
  rw [hinv]

end ExplicitFormulas

section EvenPart

/-- The reduced polynomial `Qₙ(T) ∈ R[T]` of degree at most `⌊n / 2⌋` satisfying
`Pₙ(X) = X ^ (n % 2) * Qₙ(X ^ 2)`. -/
noncomputable def legendreModPEvenPart (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    R[X] :=
  C ((⅟(2 : R)) ^ n) *
    ∑ k ∈ Finset.range (n / 2 + 1),
      C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
        X ^ (n / 2 - k)

/-- Definitional equation for `Polynomial.legendreModPEvenPart`. -/
theorem legendreModPEvenPart_def (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    legendreModPEvenPart R n =
      C ((⅟(2 : R)) ^ n) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
            X ^ (n / 2 - k) := by
  rfl

/-- Factorization `Pₙ(X) = X ^ (n % 2) * Qₙ(X ^ 2)`. -/
theorem legendreModP_eq_X_pow_mod_mul_evenPart_comp_sq (R : Type*) [CommRing R]
    [Invertible (2 : R)] (n : ℕ) :
    legendreModP R n = X ^ (n % 2) * (legendreModPEvenPart R n).comp (X ^ 2) := by
  rw [legendreModP_eq_sum_even_odd, legendreModPEvenPart_def, mul_comp, C_comp]
  have hsum_comp :
      (∑ k ∈ Finset.range (n / 2 + 1),
          C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
            X ^ (n / 2 - k)).comp (X ^ 2) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
            X ^ (n / 2 - k)).comp (X ^ 2) :=
    map_sum (compRingHom (X ^ 2 : R[X])) _ _
  rw [hsum_comp, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
  rw [mul_left_comm, ← pow_add, show n % 2 + 2 * (n / 2 - k) = n - 2 * k by omega]

/-- Degree bound `(legendreModPEvenPart R n).natDegree ≤ n / 2`. -/
theorem natDegree_legendreModPEvenPart_le (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    (legendreModPEvenPart R n).natDegree ≤ n / 2 := by
  rw [legendreModPEvenPart_def]
  calc
    (C ((⅟(2 : R)) ^ n) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
            X ^ (n / 2 - k)).natDegree
        ≤ (C ((⅟(2 : R)) ^ n)).natDegree +
            (∑ k ∈ Finset.range (n / 2 + 1),
              C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
                X ^ (n / 2 - k)).natDegree := natDegree_mul_le
    _ = (∑ k ∈ Finset.range (n / 2 + 1),
          C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
            X ^ (n / 2 - k)).natDegree := by rw [natDegree_C, zero_add]
    _ ≤ n / 2 := by
      refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
      calc
        (C ((-1 : R) ^ k * (n.choose k : R) * ((2 * n - 2 * k).choose (n - 2 * k) : R)) *
            X ^ (n / 2 - k)).natDegree
            ≤ (C ((-1 : R) ^ k * (n.choose k : R) *
                ((2 * n - 2 * k).choose (n - 2 * k) : R))).natDegree +
              (X ^ (n / 2 - k) : R[X]).natDegree := natDegree_mul_le
        _ ≤ 0 + (n / 2 - k) := Nat.add_le_add (by rw [natDegree_C]) (natDegree_X_pow_le _)
        _ ≤ n / 2 := by omega

/-- `Pₙ(X)^2` is always a polynomial in `X^2`: specifically
`Pₙ(X)^2 = (X ^ (n % 2) * Qₙ(X)^2).comp (X^2)`. -/
theorem legendreModP_sq_eq_comp_sq (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    legendreModP R n ^ 2 = (X ^ (n % 2) * legendreModPEvenPart R n ^ 2).comp (X ^ 2) := by
  conv_lhs => rw [legendreModP_eq_X_pow_mod_mul_evenPart_comp_sq]
  rw [mul_pow, ← pow_mul, mul_comm (n % 2) 2, pow_mul, mul_comp, pow_comp, X_comp, pow_comp]

/-- The `X^2`-degree of `Pₙ(X)^2` is at most `n`. -/
theorem natDegree_X_pow_mod_mul_legendreModPEvenPart_sq_le (R : Type*) [CommRing R]
    [Invertible (2 : R)] (n : ℕ) :
    (X ^ (n % 2) * legendreModPEvenPart R n ^ 2).natDegree ≤ n := by
  calc
    (X ^ (n % 2) * legendreModPEvenPart R n ^ 2).natDegree
        ≤ (X ^ (n % 2) : R[X]).natDegree + (legendreModPEvenPart R n ^ 2).natDegree :=
          natDegree_mul_le
    _ ≤ n % 2 + 2 * (legendreModPEvenPart R n).natDegree :=
          Nat.add_le_add (natDegree_X_pow_le _) natDegree_pow_le
    _ ≤ n % 2 + 2 * (n / 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 (natDegree_legendreModPEvenPart_le R n)) _
    _ = n := by omega

end EvenPart

section ModP

private theorem int_cast_pow_prime {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (z : ℤ) : (z : R) ^ p = (z : R) := by
  have h : (z : R) = ZMod.castHom (dvd_refl p) R (z : ZMod p) := by simp
  rw [h, ← map_pow, ZMod.pow_card]

private theorem map_int_pow_prime {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (f : ℤ[X]) :
    (f.map (Int.castRingHom R)) ^ p =
      ∑ j ∈ Finset.range (f.natDegree + 1),
        C ((f.coeff j : ℤ) : R) * X ^ (j * p) := by
  have hf : f.map (Int.castRingHom R) =
      ∑ j ∈ Finset.range (f.natDegree + 1), C ((f.coeff j : ℤ) : R) * X ^ j := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow f]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.map_mul, Polynomial.map_pow, map_X]
  rw [hf, sum_pow_char]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, ← C_pow, int_cast_pow_prime, ← pow_mul]

private theorem choose_add_modEq_lucas {p : ℕ} [hp : Fact p.Prime] {a b k : ℕ} (ha : a < p) :
    ((a + b * p) + k).choose (a + b * p) ≡
      (a + k % p).choose a * (b + k / p).choose b [MOD p] := by
  have hp_pos : 0 < p := hp.out.pos
  have hdiv : (a + b * p) / p = b := by
    rw [Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt ha, zero_add]
  have hmod : (a + b * p) % p = a := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hk : k = k % p + (k / p) * p := by
    rw [mul_comm, Nat.mod_add_div]
  have hsum : (a + b * p) + k = (a + k % p) + (b + k / p) * p := by
    conv_lhs => rw [hk]
    ring
  by_cases hcarry : a + k % p < p
  · have hsum_div : ((a + b * p) + k) / p = b + k / p := by
      rw [hsum, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hcarry, zero_add]
    have hsum_mod : ((a + b * p) + k) % p = a + k % p := by
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcarry]
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := (a + b * p) + k) (k := a + b * p)
    rwa [hsum_mod, hsum_div, hmod, hdiv] at hL
  · have hkmod : k % p < p := Nat.mod_lt k hp_pos
    have hmod_lt : (a + k % p) % p < a := by
      have hge : p ≤ a + k % p := Nat.le_of_not_lt hcarry
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := (a + b * p) + k) (k := a + b * p)
    have hsum_mod : ((a + b * p) + k) % p = (a + k % p) % p := by
      rw [hsum, Nat.add_mul_mod_self_right]
    rw [hsum_mod, hmod, Nat.choose_eq_zero_of_lt hmod_lt, zero_mul] at hL
    have hR := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := a + k % p) (k := a)
    rw [Nat.mod_eq_of_lt ha, Nat.choose_eq_zero_of_lt hmod_lt, zero_mul] at hR
    have hR' : (a + k % p).choose a * (b + k / p).choose b ≡ 0 [MOD p] := by
      simpa [zero_mul] using hR.mul_right ((b + k / p).choose b)
    exact hL.trans hR'.symm

private theorem neg_one_pow_mul_prime {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] (k₁ : ℕ) : (-1 : R) ^ (k₁ * p) = (-1 : R) ^ k₁ := by
  rw [mul_comm, pow_mul]
  rcases hp.out.eq_two_or_odd with rfl | hodd
  · have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hneg : (-1 : R) = 1 := by
      calc
        (-1 : R) = (-1 : R) + 2 := by rw [h2, add_zero]
        _ = 1 := by ring
    rw [hneg, one_pow, one_pow]
  · rw [(Nat.odd_iff.mpr hodd).neg_one_pow]

/-- One-step base-`p` congruence for shifted Legendre polynomials in characteristic `p`:
for `a < p`, `P̃_{a + b p}(X) = P̃_a(X) · P̃_b(X)^p` in `R[X]`. -/
theorem shiftedLegendre_mod_p_step {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] {a : ℕ} (ha : a < p) (b : ℕ) :
    (shiftedLegendre (a + b * p)).map (Int.castRingHom R) =
      (shiftedLegendre a).map (Int.castRingHom R) *
        ((shiftedLegendre b).map (Int.castRingHom R)) ^ p := by
  have hp_pos : 0 < p := hp.out.pos
  rw [map_int_pow_prime]
  ext k
  rw [coeff_map, coeff_shiftedLegendre, Finset.mul_sum, coeff_finset_sum]
  have hk_eq : k = k % p + (k / p) * p := by rw [mul_comm, Nat.mod_add_div]
  have hterm : ∀ j, (((shiftedLegendre a).map (Int.castRingHom R) *
      (C (((shiftedLegendre b).coeff j : ℤ) : R) * X ^ (j * p))).coeff k) =
      if j = k / p then
        (((shiftedLegendre a).coeff (k % p) : ℤ) : R) *
          (((shiftedLegendre b).coeff (k / p) : ℤ) : R)
      else 0 := by
    intro j
    rw [← mul_assoc, mul_comm _ (C _), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
    by_cases hj : j = k / p
    · subst hj
      have hle : k / p * p ≤ k := Nat.div_mul_le_self k p
      have hsub : k - k / p * p = k % p := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hsub, coeff_map, Int.coe_castRingHom, mul_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      split_ifs with hle
      · have hjlt : j < k / p := by
          by_contra hge
          have hge' : k / p + 1 ≤ j := by omega
          have h1 : k < (k / p + 1) * p := by
            rw [Nat.add_one_mul]
            have := Nat.mod_lt k hp_pos
            omega
          have h2 : (k / p + 1) * p ≤ j * p := Nat.mul_le_mul_right p hge'
          omega
        have hlt : a < k - j * p := by
          have h1 : (j + 1) * p ≤ k / p * p := Nat.mul_le_mul_right p (by omega)
          rw [Nat.add_one_mul] at h1
          have h2 : k / p * p ≤ k := Nat.div_mul_le_self k p
          omega
        rw [coeff_map, coeff_shiftedLegendre a, Nat.choose_eq_zero_of_lt hlt]
        simp
      · simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hdiv : (a + b * p) / p = b := by
    rw [Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt ha, zero_add]
  have hmod : (a + b * p) % p = a := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hL1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a + b * p) (k := k)
  rw [hmod, hdiv] at hL1
  have hL2 := choose_add_modEq_lucas (p := p) (b := b) (k := k) ha
  have hprod :
      ((a + b * p).choose k * ((a + b * p) + k).choose (a + b * p) : ℕ) ≡
        (a.choose (k % p) * b.choose (k / p)) *
          ((a + k % p).choose a * (b + k / p).choose b) [MOD p] :=
    hL1.mul hL2
  have hcast :
      (((a + b * p).choose k * ((a + b * p) + k).choose (a + b * p) : ℕ) : R) =
        (((a.choose (k % p) * b.choose (k / p)) *
          ((a + k % p).choose a * (b + k / p).choose b) : ℕ) : R) := by
    rw [← ZMod.natCast_eq_natCast_iff] at hprod
    have h1 := congrArg (ZMod.castHom (dvd_refl p) R) hprod
    simpa using h1
  by_cases hkb : k / p ≤ b
  · have hmem : k / p ∈ Finset.range ((shiftedLegendre b).natDegree + 1) := by
      rw [natDegree_shiftedLegendre, Finset.mem_range]
      omega
    rw [Finset.sum_ite_eq' _ (k / p), ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
      coeff_shiftedLegendre, coeff_shiftedLegendre]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    have hsign : (-1 : R) ^ k = (-1 : R) ^ (k % p) * (-1 : R) ^ (k / p) := by
      conv_lhs => rw [hk_eq, pow_add, neg_one_pow_mul_prime]
    rw [hsign]
    simp only [Nat.cast_mul] at hcast
    calc
      (-1 : R) ^ (k % p) * (-1 : R) ^ (k / p) * ((a + b * p).choose k : R) *
          (((a + b * p) + k).choose (a + b * p) : R)
          = (-1 : R) ^ (k % p) * (-1 : R) ^ (k / p) *
              (((a + b * p).choose k : R) * (((a + b * p) + k).choose (a + b * p) : R)) := by ring
      _ = (-1 : R) ^ (k % p) * (-1 : R) ^ (k / p) *
            (((a.choose (k % p) : R) * (b.choose (k / p) : R)) *
              (((a + k % p).choose a : R) * ((b + k / p).choose b : R))) := by rw [hcast]
      _ = ((-1 : R) ^ (k % p) * (a.choose (k % p) : R) * ((a + k % p).choose a : R)) *
            ((-1 : R) ^ (k / p) * (b.choose (k / p) : R) * ((b + k / p).choose b : R)) := by ring
  · have hnot : k / p ∉ Finset.range ((shiftedLegendre b).natDegree + 1) := by
      rw [natDegree_shiftedLegendre, Finset.mem_range]
      omega
    rw [Finset.sum_ite_eq' _ (k / p), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    have hb0 : b.choose (k / p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hb0, mul_zero, zero_mul, Nat.cast_zero] at hcast
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    rw [mul_assoc, ← Nat.cast_mul, hcast, mul_zero]

/-- One-step Ille--Schur congruence for Legendre polynomials in characteristic `p`:
for `a < p`, `P_{a + b p}(X) = P_a(X) · P_b(X)^p` in `R[X]`. -/
theorem legendreModP_illeSchur_step {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    [Invertible (2 : R)] {a : ℕ} (ha : a < p) (b : ℕ) :
    legendreModP R (a + b * p) = legendreModP R a * (legendreModP R b) ^ p := by
  rw [legendreModP_def, shiftedLegendre_mod_p_step ha b, mul_comp, pow_comp]
  rfl

/-- Ille--Schur base-`p` factorization theorem for Legendre polynomials in characteristic `p`:
if `r = ∑ i ∈ Finset.range m, d i * p ^ i` with `0 ≤ d i < p`, then
`P_r(X) = ∏ i ∈ Finset.range m, P_{d i}(X) ^ (p ^ i)`. -/
theorem legendreModP_illeSchur {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    [Invertible (2 : R)] {m : ℕ} {d : ℕ → ℕ} (hd : ∀ i < m, d i < p) :
    legendreModP R (∑ i ∈ Finset.range m, d i * p ^ i) =
      ∏ i ∈ Finset.range m, (legendreModP R (d i)) ^ (p ^ i) := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.prod_range_succ']
    have hsum :
        ∑ i ∈ Finset.range m, d (i + 1) * p ^ (i + 1) =
          (∑ i ∈ Finset.range m, d (i + 1) * p ^ i) * p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, mul_assoc]
    rw [hsum, pow_zero, mul_one, add_comm,
      legendreModP_illeSchur_step (hd 0 (Nat.zero_lt_succ m))]
    rw [ih (fun i hi ↦ hd (i + 1) (Nat.succ_lt_succ hi)), mul_comm, ← Finset.prod_pow]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, ← pow_succ]
    · rw [pow_one]

private theorem descFactorial_cast_eq_prod {S : Type*} [CommRing S] (n k : ℕ) :
    (n.descFactorial k : S) = ∏ j ∈ Finset.range k, ((n : S) - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn, mul_comm]
    · have hgt : n < k := Nat.lt_of_not_ge hkn
      have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      have hsub0 : n - k = 0 := Nat.sub_eq_zero_of_le (le_of_lt hgt)
      rw [h0, hsub0]
      simp

private theorem add_descFactorial_cast_eq_prod {S : Type*} [CommRing S] (n k : ℕ) :
    ((n + k).descFactorial k : S) = ∏ j ∈ Finset.range k, ((n : S) + 1 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hstep : (n + (k + 1)).descFactorial (k + 1) =
        (n + k + 1) * (n + k).descFactorial k := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.succ_descFactorial_succ]
    rw [hstep, Nat.cast_mul, ih, mul_comm]
    push_cast
    ring

private theorem factorial_sq_mul_choose_mul_choose (n k : ℕ) :
    (k !) ^ 2 * (n.choose k * (n + k).choose n) =
      n.descFactorial k * (n + k).descFactorial k := by
  have h1 : k ! * n.choose k = n.descFactorial k :=
    (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have h2 : k ! * (n + k).choose n = (n + k).descFactorial k := by
    rw [Nat.choose_symm_add, ← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    (k !) ^ 2 * (n.choose k * (n + k).choose n)
        = (k ! * n.choose k) * (k ! * (n + k).choose n) := by ring
    _ = n.descFactorial k * (n + k).descFactorial k := by rw [h1, h2]

/-- Index-reflection symmetry of shifted Legendre polynomials modulo `p`:
for `r ≤ p - 1`, `P̃_{p - 1 - r}(X) = P̃_r(X)` in `R[X]`. -/
theorem shiftedLegendre_mod_p_symm {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] {r : ℕ} (hr : r ≤ p - 1) :
    (shiftedLegendre (p - 1 - r)).map (Int.castRingHom R) =
      (shiftedLegendre r).map (Int.castRingHom R) := by
  ext k
  rw [coeff_map, coeff_map, coeff_shiftedLegendre, coeff_shiftedLegendre]
  suffices hZ :
      ((((p - 1 - r).choose k * ((p - 1 - r) + k).choose (p - 1 - r) : ℕ) : ZMod p)) =
        (((r.choose k * (r + k).choose r : ℕ) : ZMod p)) by
    have hR : (((p - 1 - r).choose k : R) * (((p - 1 - r) + k).choose (p - 1 - r) : R)) =
        ((r.choose k : R) * ((r + k).choose r : R)) := by
      have h1 := congrArg (ZMod.castHom (dvd_refl p) R) hZ
      simpa [Nat.cast_mul] using h1
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, mul_assoc]
    rw [hR]
  by_cases hkp : k < p
  · have hfac_ne : ((k ! : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := (Nat.Prime.dvd_factorial hp.out).mp hdvd
      omega
    have hfac2_ne : (((k ! : ℕ) : ZMod p) ^ 2) ≠ 0 := pow_ne_zero 2 hfac_ne
    apply mul_left_cancel₀ hfac2_ne
    have hq_eq : ((p - 1 - r : ℕ) : ZMod p) = -1 - (r : ZMod p) := by
      have hp1 : 1 ≤ p := hp.out.one_le
      have hadd : (p - 1 - r) + r + 1 = p := by omega
      have hcast : ((p - 1 - r : ℕ) : ZMod p) + (r : ZMod p) + 1 = 0 := by
        have := congrArg (fun m : ℕ ↦ (m : ZMod p)) hadd
        simpa [ZMod.natCast_self] using this
      linear_combination hcast
    have hprod_eq :
        (((p - 1 - r).descFactorial k : ZMod p) *
            (((p - 1 - r) + k).descFactorial k : ZMod p)) =
          ((r.descFactorial k : ZMod p) * ((r + k).descFactorial k : ZMod p)) := by
      rw [descFactorial_cast_eq_prod, add_descFactorial_cast_eq_prod,
        descFactorial_cast_eq_prod, add_descFactorial_cast_eq_prod,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hq_eq]
      ring
    have hL := congrArg (fun m : ℕ ↦ (m : ZMod p))
      (factorial_sq_mul_choose_mul_choose (p - 1 - r) k)
    have hR := congrArg (fun m : ℕ ↦ (m : ZMod p)) (factorial_sq_mul_choose_mul_choose r k)
    simp only [Nat.cast_mul, Nat.cast_pow] at hL hR ⊢
    rw [hL, hR, hprod_eq]
  · have hp1 : 1 ≤ p := hp.out.one_le
    have hlt1 : p - 1 - r < k := by omega
    have hlt2 : r < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

/-- Index-reflection symmetry of Legendre polynomials modulo `p`:
for `r ≤ p - 1`, `P_{p - 1 - r}(X) = P_r(X)` in `R[X]`. -/
theorem legendreModP_symm {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    [Invertible (2 : R)] {r : ℕ} (hr : r ≤ p - 1) :
    legendreModP R (p - 1 - r) = legendreModP R r := by
  rw [legendreModP_def, legendreModP_def, shiftedLegendre_mod_p_symm hr]

end ModP

end Polynomial
