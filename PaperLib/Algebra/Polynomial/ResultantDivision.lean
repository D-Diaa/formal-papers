module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Resultants, Discriminants, and Frobenius Trinomial Expansions

This module develops general polynomial resultant identities under Euclidean division and
polynomial splitting, relates the discriminant of a monic polynomial to the resultant with
its derivative, and establishes a Frobenius-type prime-power binomial expansion for
integer trinomials.

## Main results

* `Polynomial.resultant_eq_pow_mul_resultant_rem`: reduction of a Sylvester resultant under
  Euclidean division `f = g * q + r`.
* `Polynomial.resultant_eq_pow_mul_prod_eval`: root-product formula for `f.resultant g` when `g`
  splits over an integral domain.
* `Polynomial.discr_eq_neg_one_pow_mul_resultant_deriv`: discriminant of a monic polynomial in
  terms of the resultant of its derivative.
* `Polynomial.trinomial_comp_X_pow_prime_pow`: Frobenius prime-power expansion for integer
  trinomials.

All results are proved under standard Lean axioms.
-/

public section

open Polynomial

namespace Polynomial

/-- Euclidean-division reduction for resultants over an integral domain: if `f = g * q + r` with
`g ≠ 0` and `r.natDegree < g.natDegree`, then
`f.resultant g = (-1) ^ (g.natDegree * (f.natDegree - r.natDegree)) *`
`g.leadingCoeff ^ (f.natDegree - r.natDegree) * r.resultant g`. -/
theorem resultant_eq_pow_mul_resultant_rem {R : Type*} [CommRing R] [IsDomain R] {f g q r : R[X]}
    (hdiv : f = g * q + r) (hg0 : g ≠ 0) (hrlt : r.natDegree < g.natDegree) :
    f.resultant g =
      (-1) ^ (g.natDegree * (f.natDegree - r.natDegree)) *
        g.leadingCoeff ^ (f.natDegree - r.natDegree) * r.resultant g := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [mul_zero, zero_add] at hdiv
    subst hdiv
    simp
  · have hdeg_gq : (g * q).natDegree = g.natDegree + q.natDegree := natDegree_mul hg0 hq0
    have hfdeg : f.natDegree = g.natDegree + q.natDegree := by
      rw [hdiv, natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg_gq]
    have hk : r.natDegree ≤ f.natDegree := by omega
    have hqdeg : q.natDegree + g.natDegree ≤ f.natDegree := by omega
    have h1 : f.resultant g = r.resultant g f.natDegree g.natDegree := by
      rw [resultant, hdiv, add_comm (g * q) r]
      have hdeg_eq : (r + g * q).natDegree = f.natDegree := by
        rw [add_comm, ← hdiv]
      rw [hdeg_eq]
      exact resultant_add_mul_left r g q f.natDegree g.natDegree hqdeg le_rfl
    have hsub : r.natDegree + (f.natDegree - r.natDegree) = f.natDegree := Nat.add_sub_of_le hk
    rw [h1]
    conv_lhs => rw [← hsub]
    rw [resultant_add_left_deg r g r.natDegree g.natDegree (f.natDegree - r.natDegree) le_rfl,
      coeff_natDegree]

/-- Root-product formula for resultants over an integral domain when the second polynomial splits:
`f.resultant g = (-1) ^ (f.natDegree * g.natDegree) * g.leadingCoeff ^ f.natDegree *`
`(g.roots.map f.eval).prod`. -/
theorem resultant_eq_pow_mul_prod_eval {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hg : g.Splits) :
    f.resultant g =
      (-1) ^ (f.natDegree * g.natDegree) *
        g.leadingCoeff ^ f.natDegree * (g.roots.map f.eval).prod := by
  rw [resultant_comm f g f.natDegree g.natDegree,
    resultant_eq_prod_eval g f f.natDegree le_rfl hg]
  ring

/-- Discriminant of a monic polynomial over a ring without `ℕ`-torsion in terms of the resultant
of its derivative: `f.discr =
  (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.derivative.resultant f`. -/
theorem discr_eq_neg_one_pow_mul_resultant_deriv {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℕ R] {f : R[X]} (hf : f.Monic) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.derivative.resultant f := by
  nontriviality R
  have h1 := hf.resultant_deriv
  have hdeg_split : f.derivative.natDegree + ((f.natDegree - 1) - f.derivative.natDegree) =
      f.natDegree - 1 := Nat.add_sub_of_le (natDegree_derivative_le f)
  have hres_eq : f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      f.resultant f.derivative := by
    conv_lhs => rw [← hdeg_split]
    rw [resultant_add_right_deg f f.derivative f.natDegree f.derivative.natDegree
      ((f.natDegree - 1) - f.derivative.natDegree) le_rfl,
      coeff_natDegree, hf.leadingCoeff, one_pow, one_mul]
  rw [hres_eq, resultant_comm f f.derivative f.natDegree f.derivative.natDegree] at h1
  have hpar : (-1 : R) ^ (f.natDegree * f.derivative.natDegree) = 1 := by
    by_cases hn0 : f.natDegree = 0
    · simp [hn0]
    · have hn1 : f.natDegree - 1 + 1 = f.natDegree :=
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)
      have hcoeff_ne : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
        rw [coeff_derivative, hn1, coeff_natDegree, hf.leadingCoeff, one_mul,
          ← Nat.cast_add_one, hn1, ← mul_one (f.natDegree : R), ← nsmul_eq_mul]
        exact smul_ne_zero hn0 one_ne_zero
      have hdeg' : f.derivative.natDegree = f.natDegree - 1 :=
        le_antisymm (natDegree_derivative_le f) (le_natDegree_of_ne_zero hcoeff_ne)
      rw [hdeg', (Nat.even_mul_pred_self f.natDegree).neg_one_pow]
  rw [hpar, one_mul] at h1
  rw [h1, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Frobenius prime-power binomial expansion for an integer trinomial: for `h(X) = X^m + a X^s + b`,
prime `p`, and `k : ℕ`, there exists `T : ℤ[X]` with
`h(X^(p^k)) = h(X)^(p^k) + p * h(X) * T + (a X^(s * p^k) + b) + (-a X^s - b)^(p^k)`. -/
theorem trinomial_comp_X_pow_prime_pow (a b : ℤ) (m s : ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ T : ℤ[X],
      (X ^ (m * p ^ k) + C a * X ^ (s * p ^ k) + C b) =
        (X ^ m + C a * X ^ s + C b) ^ (p ^ k) +
          C (p : ℤ) * (X ^ m + C a * X ^ s + C b) * T +
          (C a * X ^ (s * p ^ k) + C b) + (-C a * X ^ s - C b) ^ (p ^ k) := by
  set h : ℤ[X] := X ^ m + C a * X ^ s + C b
  set u : ℤ[X] := -C a * X ^ s - C b
  have hXm : X ^ m = h + u := by
    simp only [h, u]
    ring
  have hpk_pos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have h1 : p ^ k = (p ^ k - 1) + 1 := by omega
  have hpow : X ^ (m * p ^ k) = (h + u) ^ (p ^ k) := by
    rw [pow_mul, hXm]
  have hsum :
      ∑ x ∈ Finset.range (p ^ k + 1), h ^ x * u ^ (p ^ k - x) * ((p ^ k).choose x : ℤ) =
        h ^ (p ^ k) + u ^ (p ^ k) +
          ∑ j ∈ Finset.range (p ^ k - 1),
            h ^ (j + 1) * u ^ (p ^ k - (j + 1)) * ((p ^ k).choose (j + 1) : ℤ) := by
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ', ← h1]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero,
      Nat.choose_zero_right, Nat.sub_zero, one_mul]
    ring
  have hmid :
      ∃ T : ℤ[X],
        ∑ j ∈ Finset.range (p ^ k - 1),
            h ^ (j + 1) * u ^ (p ^ k - (j + 1)) * ((p ^ k).choose (j + 1) : ℤ) =
          C (p : ℤ) * h * T := by
    refine ⟨∑ j ∈ Finset.range (p ^ k - 1),
      h ^ j * u ^ (p ^ k - (j + 1)) * C (((p ^ k).choose (j + 1) / p : ℕ) : ℤ), ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < p ^ k - 1 := Finset.mem_range.mp hj
    have hdvd : p ∣ (p ^ k).choose (j + 1) :=
      Nat.Prime.dvd_choose_pow Fact.out (by omega) (by omega)
    have hchoose : ((p ^ k).choose (j + 1) : ℤ) =
        (p : ℤ) * (((p ^ k).choose (j + 1) / p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [pow_succ', hchoose, Int.cast_mul]
    simp only [Int.cast_natCast, ← C_eq_natCast]
    ring
  obtain ⟨T, hT⟩ := hmid
  refine ⟨T, ?_⟩
  simp only [Int.cast_natCast] at hsum hT
  rw [hpow, add_pow, hsum, hT]
  ring

end Polynomial
