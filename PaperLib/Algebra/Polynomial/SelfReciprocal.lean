module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Polynomial.DivX
public import TauCeti.Algebra.Polynomial.Reverse

import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.Basic

/-!
# Self-Reciprocal Polynomials and the Joukowsky Reciprocal Lift and Trace

This module develops the algebraic theory of self-reciprocal (palindromic) univariate polynomials
built on `Polynomial.reverse` (complementing `TauCeti.Algebra.Polynomial.Reverse` and
`TauCeti.Algebra.Polynomial.DivX`) together with the `R`-linear Joukowsky reciprocal lift and trace
bijection between degree-`m` polynomials and even-degree-`2 * m` self-reciprocal polynomials.

## Main declarations

* `Polynomial.IsSelfReciprocal`: predicate `p.reverse = p` for self-reciprocal polynomials, with
  `Polynomial.isSelfReciprocal_iff`, `Polynomial.isSelfReciprocal_iff_coeff`, unit root duality,
  odd-degree factorization by `X + 1`, and `[Nontrivial R]` positive and negative witnesses.
* `Polynomial.reciprocalLift`: `R`-linear Joukowsky lift sending `Q` to
  `∑ j ∈ range (m + 1), C (Q.coeff j) * X ^ (m - j) * (X ^ 2 + 1) ^ j`.
* `Polynomial.divXLinearMap`: `R`-linear shift-division map sending `P` to `P.divX`, bridging to
  `TauCeti.Algebra.Polynomial.DivX` via `Polynomial.divXLinearMap_pow_apply`.
* `Polynomial.reciprocalTrace`: `R`-linear inverse extracting the unique degree-`m` trace
  polynomial of a degree-`2 * m` self-reciprocal polynomial.
* `Polynomial.reciprocalLift_mul`, `Polynomial.reciprocalLift_pow`: multiplicativity and power
  compatibility of `Polynomial.reciprocalLift`.
* `Polynomial.reciprocalTrace_reciprocalLift`, `Polynomial.reciprocalLift_reciprocalTrace`,
  `Polynomial.existsUnique_reciprocalLift_eq`: left/right inversion and uniqueness for the
  Joukowsky trace bijection.
-/

@[expose] public section

namespace Polynomial

section SelfReciprocalSemiring

variable {R : Type*} [Semiring R] {p q : R[X]}

variable (p) in
/-- A polynomial `p : R[X]` over a semiring `R` is self-reciprocal (palindromic) if it equals its
polynomial reversal `p.reverse`. -/
def IsSelfReciprocal : Prop := p.reverse = p

/-- A polynomial `p : R[X]` is self-reciprocal if and only if `p.reverse = p`. -/
@[simp, grind =]
theorem isSelfReciprocal_iff : p.IsSelfReciprocal ↔ p.reverse = p := Iff.rfl

/-- Every self-reciprocal polynomial `p : R[X]` equals `p.reverse`. -/
theorem IsSelfReciprocal.reverse_eq (hp : p.IsSelfReciprocal) : p.reverse = p := hp

/-- Over any semiring `R`, the zero polynomial `0 : R[X]` is self-reciprocal. -/
theorem isSelfReciprocal_zero : (0 : R[X]).IsSelfReciprocal := reverse_zero

/-- Over any semiring `R`, every constant polynomial `C a : R[X]` is self-reciprocal. -/
theorem isSelfReciprocal_C (a : R) : (C a).IsSelfReciprocal := reverse_C a

/-- Over any semiring `R`, the unit polynomial `1 : R[X]` is self-reciprocal. -/
theorem isSelfReciprocal_one : (1 : R[X]).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, ← C_1, reverse_C, C_1]

/-- Over any semiring `R`, the linear polynomial `X + 1 : R[X]` is self-reciprocal. -/
theorem isSelfReciprocal_X_add_one : (X + 1 : R[X]).IsSelfReciprocal := by
  nontriviality R
  have hXrev : (X : R[X]).reverse = 1 := by
    rw [← one_mul X, reverse_mul_X, ← C_1, reverse_C, C_1]
  rw [isSelfReciprocal_iff, ← C_1, reverse_add_C, natDegree_X, pow_one, hXrev, C_1, one_mul,
    add_comm]

/-- Non-vacuity witness: over `ℤ`, the quadratic polynomial `X ^ 2 + 1` satisfies
`Polynomial.IsSelfReciprocal`. -/
theorem isSelfReciprocal_X_sq_add_one_int : (X ^ 2 + 1 : ℤ[X]).IsSelfReciprocal := by
  have hd : (X ^ 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hXrev : (X ^ 2 : ℤ[X]).reverse = 1 := by
    rw [← one_mul (X ^ 2), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
  rw [isSelfReciprocal_iff, ← C_1, reverse_add_C, hd, hXrev, C_1, one_mul, add_comm]

/-- Non-tautology witness: over any nontrivial semiring `R`, `X : R[X]` does not satisfy
`Polynomial.IsSelfReciprocal`. -/
theorem not_isSelfReciprocal_X [Nontrivial R] : ¬ (X : R[X]).IsSelfReciprocal := fun h ↦ by
  have h0 := congr_arg (fun p : R[X] ↦ p.coeff 0) h.reverse_eq
  rw [coeff_zero_reverse, leadingCoeff_X, coeff_X_zero] at h0; exact one_ne_zero h0

/-- Over any nontrivial semiring `R`, there exists a positive-degree self-reciprocal polynomial. -/
theorem exists_isSelfReciprocal_of_nontrivial [Nontrivial R] :
    ∃ f : R[X], 0 < f.natDegree ∧ f.IsSelfReciprocal :=
  ⟨X + 1, by rw [← C_1, natDegree_X_add_C]; exact Nat.zero_lt_one, isSelfReciprocal_X_add_one⟩

/-- Over any nontrivial semiring `R`, there exists a polynomial that is not self-reciprocal. -/
theorem exists_not_isSelfReciprocal_of_nontrivial [Nontrivial R] :
    ∃ f : R[X], ¬ f.IsSelfReciprocal := ⟨X, not_isSelfReciprocal_X⟩

/-- For any self-reciprocal polynomial `p : R[X]` and `k ≤ p.natDegree`,
`p.coeff k = p.coeff (p.natDegree - k)`. -/
theorem IsSelfReciprocal.coeff_natDegree_sub (hp : p.IsSelfReciprocal) {k : ℕ}
    (hk : k ≤ p.natDegree) : p.coeff k = p.coeff (p.natDegree - k) := by
  conv_lhs => rw [← hp.reverse_eq]
  rw [coeff_reverse, revAt_le hk]

/-- A polynomial `p : R[X]` is self-reciprocal if and only if
`p.coeff k = p.coeff (p.natDegree - k)` for all `k ≤ p.natDegree`. -/
theorem isSelfReciprocal_iff_coeff :
    p.IsSelfReciprocal ↔ ∀ k ≤ p.natDegree, p.coeff k = p.coeff (p.natDegree - k) := by
  refine ⟨fun hp k hk ↦ hp.coeff_natDegree_sub hk, fun h ↦ ?_⟩
  rw [isSelfReciprocal_iff]
  ext k
  by_cases hk : k ≤ p.natDegree
  · rw [coeff_reverse, revAt_le hk, ← h k hk]
  · rw [not_le] at hk
    rw [coeff_reverse, revAt_eq_self_of_lt hk]

/-- For any self-reciprocal polynomial `p : R[X]`, `p.coeff 0 = p.leadingCoeff`. -/
theorem IsSelfReciprocal.coeff_zero_eq_leadingCoeff (hp : p.IsSelfReciprocal) :
    p.coeff 0 = p.leadingCoeff := by
  conv_lhs => rw [← hp.reverse_eq]; exact coeff_zero_reverse p

/-- Any nonzero self-reciprocal polynomial has nonzero constant coefficient. -/
theorem IsSelfReciprocal.coeff_zero_ne_zero (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0) :
    p.coeff 0 ≠ 0 :=
  hp.coeff_zero_eq_leadingCoeff ▸ leadingCoeff_ne_zero.mpr hp0

/-- Any nonzero self-reciprocal polynomial does not vanish at `0`. -/
theorem IsSelfReciprocal.eval_zero_ne_zero (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0) :
    p.eval 0 ≠ 0 := coeff_zero_eq_eval_zero p ▸ hp.coeff_zero_ne_zero hp0

/-- Every self-reciprocal polynomial `p : R[X]` has `p.natTrailingDegree = 0`. -/
theorem IsSelfReciprocal.natTrailingDegree_eq_zero (hp : p.IsSelfReciprocal) :
    p.natTrailingDegree = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  exact Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (hp.coeff_zero_ne_zero hp0))

/-- Over any semiring `R`, the product of two self-reciprocal polynomials `p, q : R[X]` whose
leading coefficients have nonzero product is self-reciprocal. -/
theorem IsSelfReciprocal.mul_of_leadingCoeff_mul_ne_zero (hp : p.IsSelfReciprocal)
    (hq : q.IsSelfReciprocal) (hlc : p.leadingCoeff * q.leadingCoeff ≠ 0) :
    (p * q).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse_mul hlc, hp.reverse_eq, hq.reverse_eq]

/-- Over a semiring `R` without zero divisors, the product of two self-reciprocal polynomials in
`R[X]` is self-reciprocal. -/
theorem IsSelfReciprocal.mul [NoZeroDivisors R] (hp : p.IsSelfReciprocal)
    (hq : q.IsSelfReciprocal) : (p * q).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse_mul_of_domain, hp.reverse_eq, hq.reverse_eq]

/-- Over a semiring `R` without zero divisors, every natural power `p ^ n` of a self-reciprocal
polynomial `p : R[X]` is self-reciprocal. -/
theorem IsSelfReciprocal.pow [NoZeroDivisors R] (hp : p.IsSelfReciprocal) (n : ℕ) :
    (p ^ n).IsSelfReciprocal := by
  induction n with
  | zero => rw [pow_zero]; exact isSelfReciprocal_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

end SelfReciprocalSemiring

section SelfReciprocalRing

/-- Over any ring `R`, the additive inverse `-p` of a self-reciprocal polynomial `p : R[X]` is
self-reciprocal. -/
theorem IsSelfReciprocal.neg {R : Type*} [Ring R] {p : R[X]} (hp : p.IsSelfReciprocal) :
    (-p).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse_neg, hp.reverse_eq]

end SelfReciprocalRing

section SelfReciprocalCommSemiring

/-- Over a commutative semiring `R` without zero divisors, for any `f : R[X]` with `f.coeff 0 ≠ 0`,
the product `f * f.reverse` is self-reciprocal. -/
theorem isSelfReciprocal_mul_reverse {R : Type*} [CommSemiring R] [NoZeroDivisors R] {f : R[X]}
    (hf0 : f.coeff 0 ≠ 0) : (f * f.reverse).IsSelfReciprocal := by
  have htrail : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hf0)
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hrev_rev : f.reverse.reverse = f := by rw [reverse, hrev_deg, reverse, reflect_reflect]
  rw [isSelfReciprocal_iff, reverse_mul_of_domain, hrev_rev, mul_comm]

/-- Over a commutative semiring `R`, evaluating a self-reciprocal polynomial `p` at a unit `x : Rˣ`
and at `x⁻¹` satisfies `(x : R) ^ p.natDegree * p.eval ↑x⁻¹ = p.eval ↑x`. -/
theorem IsSelfReciprocal.pow_mul_eval_unit_inv {R : Type*} [CommSemiring R] {p : R[X]}
    (hp : p.IsSelfReciprocal) (x : Rˣ) :
    (x : R) ^ p.natDegree * p.eval ((x⁻¹ : Rˣ) : R) = p.eval (x : R) := by
  let : Invertible (x : R) := x.invertible
  have h := eval₂_reverse_mul_pow (RingHom.id R) (x : R) p
  rw [eval₂_id, eval₂_id, hp.reverse_eq] at h
  have hinv : (⅟(x : R) : R) = ((x⁻¹ : Rˣ) : R) := rfl
  rwa [hinv, mul_comm] at h

/-- Reciprocal unit root duality: over any commutative semiring `R`, a unit `x : Rˣ` is a root of
a self-reciprocal polynomial `p` if and only if `x⁻¹` is a root of `p`. -/
theorem IsSelfReciprocal.eval_unit_eq_zero_iff {R : Type*} [CommSemiring R] {p : R[X]}
    (hp : p.IsSelfReciprocal) (x : Rˣ) :
    p.eval (x : R) = 0 ↔ p.eval ((x⁻¹ : Rˣ) : R) = 0 := by
  let : Invertible (x : R) := x.invertible
  have h := eval₂_reverse_eq_zero_iff (RingHom.id R) (x : R) p
  rw [eval₂_id, eval₂_id, hp.reverse_eq] at h
  exact h.symm

end SelfReciprocalCommSemiring

section SelfReciprocalCommRing

/-- Over any commutative ring `R`, every odd-degree self-reciprocal polynomial `p : R[X]` vanishes
at `-1`. -/
theorem IsSelfReciprocal.eval_neg_one_eq_zero_of_odd {R : Type*} [CommRing R] {p : R[X]}
    (hp : p.IsSelfReciprocal) (hodd : Odd p.natDegree) : p.eval (-1) = 0 := by
  obtain ⟨k, hk⟩ := hodd
  have hk2 : p.natDegree + 1 = (k + 1) + (k + 1) := by omega
  rw [eval_eq_sum_range, hk2, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun i ↦ p.coeff (k + 1 + i) * (-1 : R) ^ (k + 1 + i)) (k + 1),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hidx : k + 1 + (k + 1 - 1 - i) = p.natDegree - i := by omega
  have hcoeff : p.coeff (p.natDegree - i) = p.coeff i :=
    (hp.coeff_natDegree_sub (by omega)).symm
  have hmi : p.natDegree - i + i = 2 * k + 1 := by omega
  have hpow : (-1 : R) ^ (p.natDegree - i) = -((-1 : R) ^ i) := by
    calc (-1 : R) ^ (p.natDegree - i)
      _ = (-1 : R) ^ (p.natDegree - i) * ((-1 : R) ^ i * (-1 : R) ^ i) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : R) ^ (2 * k + 1) * (-1 : R) ^ i := by rw [← mul_assoc, ← pow_add, hmi]
      _ = -((-1 : R) ^ i) := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
  rw [hidx, hcoeff, hpow, mul_neg, add_neg_cancel]

/-- Over any commutative ring `R`, every odd-degree self-reciprocal polynomial is divisible by
`X + 1`. -/
theorem IsSelfReciprocal.X_add_one_dvd_of_odd {R : Type*} [CommRing R] {p : R[X]}
    (hp : p.IsSelfReciprocal) (hodd : Odd p.natDegree) : X + 1 ∣ p := by
  have hX1 : (X + 1 : R[X]) = X - C (-1) := by simp [sub_eq_add_neg]
  rw [hX1, dvd_iff_isRoot]
  exact hp.eval_neg_one_eq_zero_of_odd hodd

/-- Over any commutative ring `R`, every odd-degree self-reciprocal polynomial `p : R[X]` factors
as `p = (X + 1) * q` where `q : R[X]` is self-reciprocal of even degree `p.natDegree - 1`. -/
theorem IsSelfReciprocal.exists_eq_X_add_one_mul_of_odd {R : Type*} [CommRing R] {p : R[X]}
    (hp : p.IsSelfReciprocal) (hodd : Odd p.natDegree) :
    ∃ q : R[X], p = (X + 1) * q ∧ q.natDegree = p.natDegree - 1 ∧ Even q.natDegree ∧
      q.IsSelfReciprocal := by
  nontriviality R
  obtain ⟨q, hq⟩ := hp.X_add_one_dvd_of_odd hodd
  have hp0 : p ≠ 0 := by rintro rfl; simp at hodd
  have hmon : (X + 1 : R[X]).Monic := by rw [← C_1]; exact monic_X_add_C 1
  have hdegX1 : (X + 1 : R[X]).natDegree = 1 := by rw [← C_1]; exact natDegree_X_add_C 1
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp0)
  have hlc : (X + 1 : R[X]).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rw [hmon.leadingCoeff, one_mul]; exact leadingCoeff_ne_zero.mpr hq0
  have hdeg : p.natDegree = q.natDegree + 1 := by
    rw [hq, hmon.natDegree_mul' hq0, hdegX1, add_comm]
  obtain ⟨m, hm⟩ := hodd
  have hq_sr : q.IsSelfReciprocal := by
    rw [isSelfReciprocal_iff]
    have hrev := hp.reverse_eq
    rw [hq, reverse_mul hlc, isSelfReciprocal_X_add_one.reverse_eq] at hrev
    by_contra hne
    have hdiff : q.reverse - q ≠ 0 := sub_ne_zero.mpr hne
    have hmul0 : (X + 1 : R[X]) * (q.reverse - q) = 0 := by rw [mul_sub, hrev, sub_self]
    have hcoeff := congr_arg (fun f ↦ f.coeff ((q.reverse - q).natDegree + 1)) hmul0
    rw [add_mul, one_mul, coeff_add, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), add_zero, coeff_zero] at hcoeff
    exact leadingCoeff_ne_zero.mpr hdiff hcoeff
  exact ⟨q, hq, by omega, ⟨m, by omega⟩, hq_sr⟩

end SelfReciprocalCommRing

section SelfReciprocalField

/-- Reciprocal root duality over a field `K`: for any self-reciprocal polynomial `p : K[X]` and
nonzero `x : K`, `p.eval x = 0 ↔ p.eval x⁻¹ = 0`. -/
theorem IsSelfReciprocal.eval_inv_eq_zero_iff {K : Type*} [Field K] {p : K[X]}
    (hp : p.IsSelfReciprocal) {x : K} (hx : x ≠ 0) :
    p.eval x = 0 ↔ p.eval x⁻¹ = 0 := by
  simpa using hp.eval_unit_eq_zero_iff (Units.mk0 x hx)

/-- Over any field `K`, a nonzero element `x : K` satisfies `p.IsRoot x` for a self-reciprocal
polynomial `p : K[X]` if and only if `p.IsRoot x⁻¹`. -/
theorem IsSelfReciprocal.isRoot_inv_iff {K : Type*} [Field K] {p : K[X]}
    (hp : p.IsSelfReciprocal) {x : K} (hx : x ≠ 0) :
    p.IsRoot x ↔ p.IsRoot x⁻¹ := hp.eval_inv_eq_zero_iff hx

end SelfReciprocalField

section JoukowskyReciprocalLift

variable {R : Type*} [CommRing R]

/-- The `R`-linear Joukowsky reciprocal lift sending `Q : R[X]` to
`∑ j ∈ range (m + 1), C (Q.coeff j) * X ^ (m - j) * (X ^ 2 + 1) ^ j`, lifting `X ^ m * Q(X + X⁻¹)`
to `R[X]`. -/
noncomputable def reciprocalLift (m : ℕ) : R[X] →ₗ[R] R[X] :=
  ∑ j ∈ Finset.range (m + 1),
    LinearMap.mulRight R (X ^ (m - j) * (X ^ 2 + 1) ^ j) ∘ₗ
      Algebra.linearMap R R[X] ∘ₗ lcoeff R j

/-- Definitional expansion of `Polynomial.reciprocalLift`. -/
theorem reciprocalLift_def (m : ℕ) :
    (reciprocalLift m : R[X] →ₗ[R] R[X]) =
      ∑ j ∈ Finset.range (m + 1),
        LinearMap.mulRight R (X ^ (m - j) * (X ^ 2 + 1) ^ j) ∘ₗ
          Algebra.linearMap R R[X] ∘ₗ lcoeff R j :=
  rfl

/-- Explicit finite-sum formula for `Polynomial.reciprocalLift` at order `m` evaluated on `Q`. -/
theorem reciprocalLift_apply (m : ℕ) (Q : R[X]) :
    reciprocalLift m Q =
      ∑ j ∈ Finset.range (m + 1), C (Q.coeff j) * X ^ (m - j) * (X ^ 2 + 1) ^ j := by
  simp only [reciprocalLift, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    lcoeff_apply, Algebra.linearMap_apply, algebraMap_eq, LinearMap.mulRight_apply, mul_assoc]

/-- At order `0`, `reciprocalLift 0 Q = C (Q.coeff 0)`. -/
@[simp, grind =]
theorem reciprocalLift_zero_left (Q : R[X]) : reciprocalLift 0 Q = C (Q.coeff 0) := by
  rw [reciprocalLift_apply]; simp

/-- If `Q₁, Q₂ : R[X]` agree on coefficients of degree at most `m`, then
`reciprocalLift m Q₁ = reciprocalLift m Q₂`. -/
theorem reciprocalLift_congr {m : ℕ} {Q₁ Q₂ : R[X]}
    (h : ∀ j ≤ m, Q₁.coeff j = Q₂.coeff j) :
    reciprocalLift m Q₁ = reciprocalLift m Q₂ := by
  rw [reciprocalLift_apply, reciprocalLift_apply]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Step recurrence for `Polynomial.reciprocalLift`:
`reciprocalLift (m + 1) Q =
  X * reciprocalLift m Q + C (Q.coeff (m + 1)) * (X ^ 2 + 1) ^ (m + 1)`. -/
theorem reciprocalLift_succ (m : ℕ) (Q : R[X]) :
    reciprocalLift (m + 1) Q =
      X * reciprocalLift m Q + C (Q.coeff (m + 1)) * (X ^ 2 + 1) ^ (m + 1) := by
  rw [reciprocalLift_apply, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    reciprocalLift_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 1 - j = (m - j) + 1 := by omega
  rw [hsub, pow_succ']
  ring

private lemma monic_X_sq_add_one : (X ^ 2 + 1 : R[X]).Monic := by
  rw [← C_1]; exact monic_X_pow_add_C 1 two_ne_zero

private lemma natDegree_X_sq_add_one_pow [Nontrivial R] (j : ℕ) :
    ((X ^ 2 + 1 : R[X]) ^ j).natDegree = 2 * j := by
  have hd : (X ^ 2 + 1 : R[X]).natDegree = 2 := by rw [← C_1, natDegree_X_pow_add_C]
  rw [monic_X_sq_add_one.natDegree_pow, hd, mul_comm]

private lemma coeff_zero_X_sq_add_one_pow (j : ℕ) : ((X ^ 2 + 1 : R[X]) ^ j).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_pow, eval_X, eval_one,
    zero_pow two_ne_zero, zero_add, one_pow]

/-- For every `m : ℕ` and `Q : R[X]`, `(reciprocalLift m Q).natDegree ≤ 2 * m`. -/
theorem natDegree_reciprocalLift_le (m : ℕ) (Q : R[X]) :
    (reciprocalLift m Q).natDegree ≤ 2 * m := by
  nontriviality R
  rw [reciprocalLift_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc (C (Q.coeff j) * X ^ (m - j) * (X ^ 2 + 1) ^ j).natDegree
      ≤ (C (Q.coeff j) * X ^ (m - j)).natDegree + ((X ^ 2 + 1 : R[X]) ^ j).natDegree :=
        natDegree_mul_le
    _ ≤ (m - j) + 2 * j :=
        add_le_add (natDegree_C_mul_X_pow_le _ _) (natDegree_X_sq_add_one_pow j).le
    _ ≤ 2 * m := by omega

/-- For every `m : ℕ` and `Q : R[X]`, `(reciprocalLift m Q).coeff (2 * m) = Q.coeff m`. -/
@[simp, grind =]
theorem coeff_two_mul_reciprocalLift (m : ℕ) (Q : R[X]) :
    (reciprocalLift m Q).coeff (2 * m) = Q.coeff m := by
  induction m with
  | zero => simp
  | succ m _ =>
    nontriviality R
    rw [reciprocalLift_succ, coeff_add, coeff_C_mul]
    have hdeg1 : (X * reciprocalLift m Q).natDegree < 2 * (m + 1) := by
      calc (X * reciprocalLift m Q).natDegree
          ≤ (X : R[X]).natDegree + (reciprocalLift m Q).natDegree := natDegree_mul_le
        _ ≤ 1 + 2 * m := add_le_add natDegree_X_le (natDegree_reciprocalLift_le m Q)
        _ < 2 * (m + 1) := by omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg1, zero_add,
      ← natDegree_X_sq_add_one_pow (R := R) (m + 1), ← leadingCoeff,
      (monic_X_sq_add_one.pow (m + 1)).leadingCoeff, mul_one]

/-- For every `m : ℕ` and `Q : R[X]`, `(reciprocalLift m Q).coeff 0 = Q.coeff m`. -/
@[simp, grind =]
theorem coeff_zero_reciprocalLift (m : ℕ) (Q : R[X]) :
    (reciprocalLift m Q).coeff 0 = Q.coeff m := by
  induction m with
  | zero => simp
  | succ m _ =>
    rw [reciprocalLift_succ, coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul,
      coeff_zero_X_sq_add_one_pow, mul_one]

private lemma reflect_two_mul_X_sq_add_one_pow (j : ℕ) :
    reflect (2 * j) ((X ^ 2 + 1 : R[X]) ^ j) = (X ^ 2 + 1) ^ j := by
  nontriviality R
  induction j with
  | zero => simp
  | succ j ih =>
    have hd1 : ((X ^ 2 + 1 : R[X]) ^ j).natDegree ≤ 2 * j :=
      (natDegree_X_sq_add_one_pow j).le
    have hd2 : (X ^ 2 + 1 : R[X]).natDegree ≤ 2 := by
      have h := (natDegree_X_sq_add_one_pow (R := R) 1).le
      rwa [pow_one, mul_one] at h
    have h2 : reflect 2 (X ^ 2 + 1 : R[X]) = X ^ 2 + 1 := by
      rw [reflect_add, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero, reflect_one,
        add_comm]
    calc reflect (2 * (j + 1)) ((X ^ 2 + 1 : R[X]) ^ (j + 1))
        = reflect (2 * j + 2) ((X ^ 2 + 1 : R[X]) ^ j * (X ^ 2 + 1)) := by rw [pow_succ]; rfl
      _ = reflect (2 * j) ((X ^ 2 + 1) ^ j) * reflect 2 (X ^ 2 + 1) := reflect_mul _ _ hd1 hd2
      _ = (X ^ 2 + 1) ^ (j + 1) := by rw [ih, h2, ← pow_succ]

private lemma reflect_two_mul_reciprocalLift (m : ℕ) (Q : R[X]) :
    reflect (2 * m) (reciprocalLift m Q) = reciprocalLift m Q := by
  nontriviality R
  induction m with
  | zero => simp
  | succ m ih =>
    rw [reciprocalLift_succ, reflect_add, reflect_C_mul, reflect_two_mul_X_sq_add_one_pow]
    congr 1
    have h1 : (X : R[X]).natDegree ≤ 2 := natDegree_X_le.trans (by decide)
    have h2 : (reciprocalLift m Q).natDegree ≤ 2 * m := natDegree_reciprocalLift_le m Q
    have h2m : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [h2m, reflect_mul X (reciprocalLift m Q) h1 h2, ih]
    rw [← pow_one X, reflect_monomial, revAt_le (by decide : 1 ≤ 2)]

/-- When `Q.natDegree = m`, `(reciprocalLift m Q).natDegree = 2 * m`. -/
theorem natDegree_reciprocalLift {m : ℕ} {Q : R[X]} (hQ : Q.natDegree = m) :
    (reciprocalLift m Q).natDegree = 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.eq_zero_of_le_zero (natDegree_reciprocalLift_le 0 Q)
  · have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ; omega
    have hcm : (reciprocalLift m Q).coeff (2 * m) ≠ 0 := by
      rw [coeff_two_mul_reciprocalLift, ← hQ, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hQ0
    exact le_antisymm (natDegree_reciprocalLift_le m Q) (le_natDegree_of_ne_zero hcm)

/-- When `Q.natDegree = m`, `Polynomial.reciprocalLift` preserves the leading coefficient of `Q`. -/
theorem leadingCoeff_reciprocalLift {m : ℕ} {Q : R[X]} (hQ : Q.natDegree = m) :
    (reciprocalLift m Q).leadingCoeff = Q.leadingCoeff := by
  rw [leadingCoeff, natDegree_reciprocalLift hQ, coeff_two_mul_reciprocalLift, ← hQ, leadingCoeff]

/-- When `Q.natDegree = m`, `(reciprocalLift m Q).coeff 0 = Q.leadingCoeff`. -/
theorem coeff_zero_reciprocalLift_eq_leadingCoeff {m : ℕ} {Q : R[X]} (hQ : Q.natDegree = m) :
    (reciprocalLift m Q).coeff 0 = Q.leadingCoeff := by
  rw [coeff_zero_reciprocalLift, ← hQ, leadingCoeff]

/-- When `Q` is monic of degree `m`, `reciprocalLift m Q` is monic. -/
theorem monic_reciprocalLift {m : ℕ} {Q : R[X]} (hmon : Q.Monic) (hQ : Q.natDegree = m) :
    (reciprocalLift m Q).Monic := by rw [Monic, leadingCoeff_reciprocalLift hQ, hmon]

/-- When `Q.natDegree = m`, `reciprocalLift m Q` satisfies `Polynomial.IsSelfReciprocal`. -/
theorem isSelfReciprocal_reciprocalLift {m : ℕ} {Q : R[X]} (hQ : Q.natDegree = m) :
    (reciprocalLift m Q).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse, natDegree_reciprocalLift hQ]
  exact reflect_two_mul_reciprocalLift m Q

/-- Closed-form polynomial expansion of `Polynomial.reciprocalLift` at order `m = 1`. -/
theorem reciprocalLift_one (Q : R[X]) :
    reciprocalLift 1 Q = C (Q.coeff 1) * X ^ 2 + C (Q.coeff 0) * X + C (Q.coeff 1) := by
  rw [reciprocalLift_succ, reciprocalLift_zero_left]; ring

/-- Closed-form polynomial expansion of `Polynomial.reciprocalLift` at order `m = 2`. -/
theorem reciprocalLift_two (Q : R[X]) :
    reciprocalLift 2 Q = C (Q.coeff 2) * X ^ 4 + C (Q.coeff 1) * X ^ 3 +
      C (Q.coeff 0 + 2 * Q.coeff 2) * X ^ 2 + C (Q.coeff 1) * X + C (Q.coeff 2) := by
  rw [reciprocalLift_succ 1 Q, reciprocalLift_one, C_add, C_mul, C_ofNat]; ring

/-- Closed-form polynomial expansion of `Polynomial.reciprocalLift` at order `m = 3`. -/
theorem reciprocalLift_three (Q : R[X]) :
    reciprocalLift 3 Q = C (Q.coeff 3) * X ^ 6 + C (Q.coeff 2) * X ^ 5 +
      C (Q.coeff 1 + 3 * Q.coeff 3) * X ^ 4 + C (Q.coeff 0 + 2 * Q.coeff 2) * X ^ 3 +
      C (Q.coeff 1 + 3 * Q.coeff 3) * X ^ 2 + C (Q.coeff 2) * X + C (Q.coeff 3) := by
  rw [reciprocalLift_succ 2 Q, reciprocalLift_two]; simp only [C_add, C_mul, C_ofNat]; ring

/-- `Polynomial.reciprocalLift` commutes with polynomial coefficient mapping along any ring
homomorphism `f : R →+* S` between commutative rings. -/
theorem reciprocalLift_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (Q : R[X]) :
    (reciprocalLift m Q).map f = reciprocalLift m (Q.map f) := by
  rw [reciprocalLift_apply, reciprocalLift_apply, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [coeff_map]

/-- Multiplicativity of `Polynomial.reciprocalLift`: for `Q₁, Q₂ : R[X]` with
`Q₁.natDegree ≤ m₁` and `Q₂.natDegree ≤ m₂`,
`reciprocalLift (m₁ + m₂) (Q₁ * Q₂) = reciprocalLift m₁ Q₁ * reciprocalLift m₂ Q₂`. -/
theorem reciprocalLift_mul {m₁ m₂ : ℕ} {Q₁ Q₂ : R[X]} (h₁ : Q₁.natDegree ≤ m₁)
    (h₂ : Q₂.natDegree ≤ m₂) :
    reciprocalLift (m₁ + m₂) (Q₁ * Q₂) = reciprocalLift m₁ Q₁ * reciprocalLift m₂ Q₂ := by
  rw [reciprocalLift_apply, reciprocalLift_apply, reciprocalLift_apply, Finset.sum_mul_sum]
  have hprod : ∀ i ∈ Finset.range (m₁ + 1), ∀ j ∈ Finset.range (m₂ + 1),
      (C (Q₁.coeff i) * X ^ (m₁ - i) * (X ^ 2 + 1) ^ i) *
        (C (Q₂.coeff j) * X ^ (m₂ - j) * (X ^ 2 + 1) ^ j) =
      C (Q₁.coeff i * Q₂.coeff j) * X ^ (m₁ + m₂ - (i + j)) * (X ^ 2 + 1) ^ (i + j) := by
    intro i hi j hj
    have hi' : i ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : (m₁ - i) + (m₂ - j) = m₁ + m₂ - (i + j) := by omega
    rw [C_mul]
    calc (C (Q₁.coeff i) * X ^ (m₁ - i) * (X ^ 2 + 1) ^ i) *
          (C (Q₂.coeff j) * X ^ (m₂ - j) * (X ^ 2 + 1) ^ j)
        = C (Q₁.coeff i) * C (Q₂.coeff j) * (X ^ (m₁ - i) * X ^ (m₂ - j)) *
            ((X ^ 2 + 1) ^ i * (X ^ 2 + 1) ^ j) := by ring
      _ = C (Q₁.coeff i) * C (Q₂.coeff j) * X ^ (m₁ + m₂ - (i + j)) *
            (X ^ 2 + 1) ^ (i + j) := by
          rw [← pow_add, hexp, ← pow_add]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hprod i hi j hj]
  trans ∑ k ∈ Finset.range (m₁ + m₂ + 1),
      ∑ ij ∈ Finset.antidiagonal k,
        if ij.1 ≤ m₁ ∧ ij.2 ≤ m₂ then
          C (Q₁.coeff ij.1 * Q₂.coeff ij.2) * X ^ (m₁ + m₂ - k) * (X ^ 2 + 1) ^ k
        else 0
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_mul, map_sum C, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    split_ifs with hbound
    · rfl
    · rcases not_and_or.mp hbound with hi_gt | hj_gt
      · rw [coeff_eq_zero_of_natDegree_lt (h₁.trans_lt (not_le.mp hi_gt)), zero_mul, map_zero,
          zero_mul, zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (h₂.trans_lt (not_le.mp hj_gt)), mul_zero, map_zero,
          zero_mul, zero_mul]
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun x _ _ ↦ ⟨x.2.1, x.2.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, ⟨i, j⟩⟩ hmem hne
      simp only [Finset.mem_sigma, Finset.mem_range] at hmem ⊢
      by_contra hbad
      exact hne (ite_eq_right (by omega : ¬ (i ≤ m₁ ∧ j ≤ m₂)))
    · rintro ⟨k₁, ⟨i₁, j₁⟩⟩ hmem₁ _ ⟨k₂, ⟨i₂, j₂⟩⟩ hmem₂ _ heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hmem₁ hmem₂
      cases heq
      obtain rfl : k₁ = k₂ := by omega
      rfl
    · rintro ⟨i, j⟩ hmem hne
      simp only [Finset.mem_sigma, Finset.mem_range] at hmem
      have hi : i ≤ m₁ := Nat.lt_succ_iff.mp hmem.1
      have hj : j ≤ m₂ := Nat.lt_succ_iff.mp hmem.2
      refine ⟨⟨i + j, ⟨i, j⟩⟩, ?_, by rwa [ite_eq_left ⟨hi, hj⟩], rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · rintro ⟨k, ⟨i, j⟩⟩ hmem hne
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hmem
      rcases hmem with ⟨_, rfl⟩
      by_cases hb : i ≤ m₁ ∧ j ≤ m₂
      · exact ite_eq_left hb
      · exact (hne (ite_eq_right hb)).elim

/-- Power compatibility for `Polynomial.reciprocalLift`: if `Q.natDegree ≤ m`, then
`reciprocalLift (n * m) (Q ^ n) = (reciprocalLift m Q) ^ n` for every `n : ℕ`. -/
theorem reciprocalLift_pow {m : ℕ} {Q : R[X]} (hQ : Q.natDegree ≤ m) (n : ℕ) :
    reciprocalLift (n * m) (Q ^ n) = (reciprocalLift m Q) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdeg_pow : (Q ^ n).natDegree ≤ n * m :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left n hQ)
    rw [Nat.succ_mul, pow_succ, pow_succ, reciprocalLift_mul hdeg_pow hQ, ih]

end JoukowskyReciprocalLift

section JoukowskyReciprocalTrace

variable {R : Type*} [CommRing R]

/-- The `R`-linear shift-division map given by `Polynomial.divX`, dividing `P - C (P.coeff 0)`
by `X`. -/
noncomputable def divXLinearMap : R[X] →ₗ[R] R[X] where
  toFun := divX
  map_add' _ _ := divX_add
  map_smul' _ _ := iterate_divX_smul 1 _ _

/-- Definitional expansion of `Polynomial.divXLinearMap`. -/
theorem divXLinearMap_def :
    (divXLinearMap : R[X] →ₗ[R] R[X]) =
      { toFun := divX
        map_add' := fun _ _ ↦ divX_add
        map_smul' := fun _ _ ↦ iterate_divX_smul 1 _ _ } :=
  rfl

/-- Applying `Polynomial.divXLinearMap` to `P` yields `P.divX`. -/
@[simp, grind =]
theorem divXLinearMap_apply (P : R[X]) : divXLinearMap P = P.divX := rfl

/-- Iterates of `Polynomial.divXLinearMap` coincide with `divX^[m]` from
`TauCeti.Algebra.Polynomial.DivX`. -/
@[simp]
theorem divXLinearMap_pow_apply (m : ℕ) (P : R[X]) :
    ((divXLinearMap : Module.End R R[X]) ^ m) P = divX^[m] P :=
  pow_apply_eq_iterate divXLinearMap m P

/-- The `R`-linear Joukowsky trace polynomial map extracting the unique degree-`m` polynomial `Q`
whose image under `Polynomial.reciprocalLift m` equals `P` for every degree-`2 * m` self-reciprocal
polynomial `P`. -/
noncomputable def reciprocalTrace : ℕ → (R[X] →ₗ[R] R[X])
  | 0 => Algebra.linearMap R R[X] ∘ₗ lcoeff R 0
  | m + 1 =>
    reciprocalTrace m ∘ₗ divXLinearMap ∘ₗ
      (LinearMap.id - LinearMap.mulRight R ((X ^ 2 + 1) ^ (m + 1)) ∘ₗ
        Algebra.linearMap R R[X] ∘ₗ lcoeff R (2 * (m + 1))) +
    LinearMap.mulRight R (X ^ (m + 1)) ∘ₗ
      Algebra.linearMap R R[X] ∘ₗ lcoeff R (2 * (m + 1))

/-- Base case `m = 0` of `Polynomial.reciprocalTrace`: `reciprocalTrace 0 P = C (P.coeff 0)`. -/
@[simp, grind =]
theorem reciprocalTrace_zero (P : R[X]) : reciprocalTrace 0 P = C (P.coeff 0) := rfl

/-- Step recurrence for `Polynomial.reciprocalTrace` at order `m + 1` in terms of order `m` and
`Polynomial.divX`. -/
theorem reciprocalTrace_succ (m : ℕ) (P : R[X]) :
    reciprocalTrace (m + 1) P =
      reciprocalTrace m ((P - C (P.coeff (2 * (m + 1))) * (X ^ 2 + 1) ^ (m + 1)).divX) +
        C (P.coeff (2 * (m + 1))) * X ^ (m + 1) := by
  rw [reciprocalTrace, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    divXLinearMap_apply]
  rfl

/-- Closed-form formula for `Polynomial.reciprocalTrace` at `m = 1` (quadratics). -/
@[simp]
theorem reciprocalTrace_one (P : R[X]) :
    reciprocalTrace 1 P = C (P.coeff 2) * X + C (P.coeff 1) := by
  rw [reciprocalTrace_succ 0 P, reciprocalTrace_zero]
  have hc : ((P - C (P.coeff 2) * (X ^ 2 + 1) ^ 1).divX).coeff 0 = P.coeff 1 := by
    rw [coeff_divX, zero_add, pow_one, coeff_sub, coeff_C_mul]
    have h1 : (X ^ 2 + 1 : R[X]).coeff 1 = 0 := by simp [coeff_one]
    rw [h1, mul_zero, sub_zero]
  rw [hc, pow_one, add_comm]

/-- Closed-form formula for `Polynomial.reciprocalTrace` at `m = 2` (quartics). -/
@[simp]
theorem reciprocalTrace_two (P : R[X]) :
    reciprocalTrace 2 P =
      C (P.coeff 4) * X ^ 2 + C (P.coeff 3) * X + C (P.coeff 2 - 2 * P.coeff 4) := by
  rw [reciprocalTrace_succ 1 P, reciprocalTrace_one]
  set P' := (P - C (P.coeff 4) * (X ^ 2 + 1) ^ 2).divX with hP'
  have hexp : ((X ^ 2 + 1 : R[X]) ^ 2) = X ^ 4 + C 2 * X ^ 2 + 1 := by simp only [C_ofNat]; ring
  have hc2 : P'.coeff 2 = P.coeff 3 := by simp [hP', coeff_divX, hexp, coeff_one]
  have hc1 : P'.coeff 1 = P.coeff 2 - 2 * P.coeff 4 := by
    rw [hP', coeff_divX, hexp, coeff_sub, coeff_C_mul]
    have h2 : (X ^ 4 + C 2 * X ^ 2 + 1 : R[X]).coeff 2 = 2 := by simp [coeff_one]
    rw [h2]; ring
  rw [hc2, hc1]; ring

/-- Closed-form formula for `Polynomial.reciprocalTrace` at `m = 3` (sextics). -/
@[simp]
theorem reciprocalTrace_three (P : R[X]) :
    reciprocalTrace 3 P =
      C (P.coeff 6) * X ^ 3 + C (P.coeff 5) * X ^ 2 +
        C (P.coeff 4 - 3 * P.coeff 6) * X + C (P.coeff 3 - 2 * P.coeff 5) := by
  rw [reciprocalTrace_succ 2 P, reciprocalTrace_two]
  set P' := (P - C (P.coeff 6) * (X ^ 2 + 1) ^ 3).divX with hP'
  have hexp : ((X ^ 2 + 1 : R[X]) ^ 3) = X ^ 6 + C 3 * X ^ 4 + C 3 * X ^ 2 + 1 := by
    simp only [C_ofNat]; ring
  have hc4 : P'.coeff 4 = P.coeff 5 := by
    rw [hP', coeff_divX, hexp]
    simp [coeff_one]
  have hc3 : P'.coeff 3 = P.coeff 4 - 3 * P.coeff 6 := by
    rw [hP', coeff_divX, hexp, coeff_sub, coeff_C_mul]
    have h4 : (X ^ 6 + C 3 * X ^ 4 + C 3 * X ^ 2 + 1 : R[X]).coeff 4 = 3 := by simp [coeff_one]
    rw [h4]; ring
  have hc2 : P'.coeff 2 = P.coeff 3 := by
    rw [hP', coeff_divX, hexp]
    simp [coeff_one]
  rw [hc4, hc3, hc2]; ring

/-- For every `m : ℕ` and `P : R[X]`, `(reciprocalTrace m P).natDegree ≤ m`. -/
theorem natDegree_reciprocalTrace_le (m : ℕ) (P : R[X]) :
    (reciprocalTrace m P).natDegree ≤ m := by
  induction m generalizing P with
  | zero => rw [reciprocalTrace_zero]; exact (natDegree_C (P.coeff 0)).le
  | succ m ih =>
    rw [reciprocalTrace_succ]
    exact (natDegree_add_le _ _).trans
      (max_le ((ih _).trans (Nat.le_succ m)) (natDegree_C_mul_X_pow_le _ _))

/-- For every `m : ℕ` and `P : R[X]`, `(reciprocalTrace m P).coeff m = P.coeff (2 * m)`. -/
@[simp, grind =]
theorem coeff_reciprocalTrace_self (m : ℕ) (P : R[X]) :
    (reciprocalTrace m P).coeff m = P.coeff (2 * m) := by
  induction m generalizing P with
  | zero => simp
  | succ m _ =>
    have hlt : (reciprocalTrace m
        ((P - C (P.coeff (2 * (m + 1))) * (X ^ 2 + 1) ^ (m + 1)).divX)).natDegree < m + 1 :=
      (natDegree_reciprocalTrace_le m _).trans_lt (Nat.lt_succ_self m)
    rw [reciprocalTrace_succ, coeff_add, coeff_eq_zero_of_natDegree_lt hlt, zero_add,
      coeff_C_mul, coeff_X_pow_self, mul_one]

/-- Left inverse property: `Polynomial.reciprocalTrace m` recovers any `Q` with `Q.natDegree ≤ m`
from `reciprocalLift m Q`. -/
theorem reciprocalTrace_reciprocalLift {m : ℕ} {Q : R[X]} (hQ : Q.natDegree ≤ m) :
    reciprocalTrace m (reciprocalLift m Q) = Q := by
  induction m generalizing Q with
  | zero =>
    rw [reciprocalLift_zero_left, reciprocalTrace_zero, coeff_C_zero]
    exact (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)).symm
  | succ m ih =>
    set Q₀ : R[X] := Q.erase (m + 1)
    have hQ_decomp : Q₀ + C (Q.coeff (m + 1)) * X ^ (m + 1) = Q := by
      rw [add_comm, C_mul_X_pow_eq_monomial, monomial_add_erase]
    have hQ₀_deg : Q₀.natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_erase]
      split_ifs with hkm
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by omega))
    have hcongr : reciprocalLift m Q = reciprocalLift m Q₀ :=
      reciprocalLift_congr fun j hj ↦ by rw [coeff_erase, ite_eq_right (by omega)]
    have hdivX : (X * reciprocalLift m Q₀).divX = reciprocalLift m Q₀ := by
      ext n; rw [coeff_divX, coeff_X_mul]
    rw [reciprocalTrace_succ, coeff_two_mul_reciprocalLift, reciprocalLift_succ, hcongr,
      add_sub_cancel_right, hdivX, ih hQ₀_deg, hQ_decomp]

private lemma natDegree_divX_le_of_le_of_coeff_eq_zero {n : ℕ} {P : R[X]}
    (hdeg : P.natDegree ≤ n + 2) (htop : P.coeff (n + 2) = 0) :
    P.divX.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_divX]
  by_cases hk1 : k + 1 = n + 2
  · rw [hk1, htop]
  · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

private lemma reflect_divX_of_reflect {n : ℕ} {P : R[X]} (href : reflect (n + 2) P = P) :
    reflect n P.divX = P.divX := by
  ext k
  by_cases hk : k ≤ n
  · have hidx : n - k + 1 = n + 2 - (k + 1) := by omega
    rw [coeff_reflect, revAt_le hk, coeff_divX, coeff_divX, hidx,
      ← revAt_le (by omega : k + 1 ≤ n + 2), ← coeff_reflect, href]
  · rw [coeff_reflect, revAt_eq_self_of_lt (not_le.mp hk)]

private lemma reciprocalLift_reciprocalTrace_of_reflect {m : ℕ} {P : R[X]}
    (hdeg : P.natDegree ≤ 2 * m) (href : reflect (2 * m) P = P) :
    reciprocalLift m (reciprocalTrace m P) = P := by
  induction m generalizing P with
  | zero =>
    rw [reciprocalTrace_zero, reciprocalLift_zero_left, coeff_C_zero]
    exact (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)).symm
  | succ m ih =>
    nontriviality R
    set c := P.coeff (2 * (m + 1))
    set P' := P - C c * (X ^ 2 + 1) ^ (m + 1)
    have hP0 : P.coeff 0 = c := by conv_lhs => rw [← href]; rw [coeff_reflect, revAt_zero]
    have hP'0 : P'.coeff 0 = 0 := by simp [P', hP0, coeff_zero_X_sq_add_one_pow]
    have hlc_pow : ((X ^ 2 + 1 : R[X]) ^ (m + 1)).coeff (2 * (m + 1)) = 1 := by
      rw [← natDegree_X_sq_add_one_pow (R := R) (m + 1), ← leadingCoeff,
        (monic_X_sq_add_one.pow (m + 1)).leadingCoeff]
    have hP'top : P'.coeff (2 * (m + 1)) = 0 := by simp [P', c, hlc_pow]
    have hP'top' : P'.coeff (2 * m + 2) = 0 := hP'top
    have hP'deg : P'.natDegree ≤ 2 * m + 2 := by
      have hdeg' : P.natDegree ≤ 2 * m + 2 := hdeg
      refine (natDegree_sub_le _ _).trans (max_le hdeg' ?_)
      calc (C c * (X ^ 2 + 1) ^ (m + 1)).natDegree
          ≤ (C c).natDegree + ((X ^ 2 + 1 : R[X]) ^ (m + 1)).natDegree := natDegree_mul_le
        _ ≤ 0 + 2 * (m + 1) :=
            add_le_add (natDegree_C c).le (natDegree_X_sq_add_one_pow (m + 1)).le
        _ = 2 * m + 2 := by omega
    have hP'ref : reflect (2 * m + 2) P' = P' := by
      have href' : reflect (2 * (m + 1)) P' = P' := by
        simp only [P', reflect_sub, href, reflect_C_mul, reflect_two_mul_X_sq_add_one_pow]
      exact href'
    have hdiv_deg : P'.divX.natDegree ≤ 2 * m :=
      natDegree_divX_le_of_le_of_coeff_eq_zero hP'deg hP'top'
    have hdiv_ref : reflect (2 * m) P'.divX = P'.divX :=
      reflect_divX_of_reflect hP'ref
    set Q₀ := reciprocalTrace m P'.divX
    have hQ₀_deg : Q₀.natDegree ≤ m := natDegree_reciprocalTrace_le m P'.divX
    have hcongr : reciprocalLift m (Q₀ + C c * X ^ (m + 1)) = reciprocalLift m Q₀ := by
      refine reciprocalLift_congr fun j hj ↦ ?_
      rw [coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega : ¬ j = m + 1), mul_zero,
        add_zero]
    have htopQ : (Q₀ + C c * X ^ (m + 1)).coeff (m + 1) = c := by
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt (hQ₀_deg.trans_lt (Nat.lt_succ_self m)),
        zero_add, coeff_C_mul, coeff_X_pow_self, mul_one]
    have hXdiv : X * P'.divX = P' := by
      have h := X_mul_divX_add P'
      rwa [hP'0, map_zero, add_zero] at h
    rw [reciprocalTrace_succ, reciprocalLift_succ, hcongr, htopQ, ih hdiv_deg hdiv_ref, hXdiv,
      sub_add_cancel]

/-- Right inverse property: for every self-reciprocal polynomial `P : R[X]` of even degree `2 * m`,
`reciprocalLift m (reciprocalTrace m P) = P`. -/
theorem reciprocalLift_reciprocalTrace {m : ℕ} {P : R[X]} (hP : P.IsSelfReciprocal)
    (hdeg : P.natDegree = 2 * m) : reciprocalLift m (reciprocalTrace m P) = P :=
  reciprocalLift_reciprocalTrace_of_reflect hdeg.le (by rw [← hdeg, ← reverse, hP.reverse_eq])

/-- When `P : R[X]` has degree `2 * m`, `(reciprocalTrace m P).natDegree = m`. -/
theorem natDegree_reciprocalTrace {m : ℕ} {P : R[X]} (hdeg : P.natDegree = 2 * m) :
    (reciprocalTrace m P).natDegree = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.eq_zero_of_le_zero (natDegree_reciprocalTrace_le 0 P)
  · have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg; omega
    have hcm : (reciprocalTrace m P).coeff m ≠ 0 := by
      rw [coeff_reciprocalTrace_self, ← hdeg, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hP0
    exact le_antisymm (natDegree_reciprocalTrace_le m P) (le_natDegree_of_ne_zero hcm)

/-- When `P : R[X]` has even degree `2 * m`, `reciprocalTrace m` preserves the leading coefficient
of `P`. -/
theorem leadingCoeff_reciprocalTrace {m : ℕ} {P : R[X]} (hdeg : P.natDegree = 2 * m) :
    (reciprocalTrace m P).leadingCoeff = P.leadingCoeff := by
  rw [leadingCoeff, natDegree_reciprocalTrace hdeg, coeff_reciprocalTrace_self, ← hdeg,
    leadingCoeff]

/-- When `P : R[X]` is monic of even degree `2 * m`, `reciprocalTrace m P` is monic. -/
theorem monic_reciprocalTrace {m : ℕ} {P : R[X]} (hmon : P.Monic) (hdeg : P.natDegree = 2 * m) :
    (reciprocalTrace m P).Monic := by rw [Monic, leadingCoeff_reciprocalTrace hdeg, hmon]

/-- Surjectivity and uniqueness of the Joukowsky trace reduction: every self-reciprocal polynomial
`P : R[X]` of even degree `2 * m` is `reciprocalLift m Q` for a unique `Q : R[X]` of degree `m`,
namely `reciprocalTrace m P`. -/
theorem existsUnique_reciprocalLift_eq {m : ℕ} {P : R[X]} (hP : P.IsSelfReciprocal)
    (hdeg : P.natDegree = 2 * m) : ∃! Q : R[X], Q.natDegree = m ∧ reciprocalLift m Q = P :=
  ⟨reciprocalTrace m P, ⟨natDegree_reciprocalTrace hdeg, reciprocalLift_reciprocalTrace hP hdeg⟩,
    fun _ ⟨hQ_deg, hlift⟩ ↦ hlift ▸ (reciprocalTrace_reciprocalLift hQ_deg.le).symm⟩

end JoukowskyReciprocalTrace

end Polynomial
