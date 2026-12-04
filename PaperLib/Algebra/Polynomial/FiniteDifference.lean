module

public import Mathlib.Algebra.Group.ForwardDiff

import TauCeti.Algebra.Group.ForwardDiff

/-!
# Backward Finite Differences and Weighted Binomial Identities

This module develops the general backward finite-difference operator `backwardDiff h f m =
f m - f (m - h)` on difference-equipped domains and codomains, bridges between backward and
Mathlib's forward difference operator `fwdDiff`, alternating binomial sum expansions over
additive commutative groups and rings, polynomial degree-annihilation and leading-coefficient
evaluation laws over arbitrary commutative rings, and weighted binomial difference identities for
polynomials.

## Main declarations

* `backwardDiff`, `backwardDiff_def`, `backwardDiff_apply`, `backwardDiff_const`,
  `backwardDiff_add`, `backwardDiff_neg`, `backwardDiff_sub`, `backwardDiff_smul`,
  `backwardDiff_finsetSum`: backward finite-difference operator and its linearity API.
* `backwardDiff_eq_fwdDiff_sub`, `backwardDiff_eq_neg_fwdDiff_neg`,
  `backwardDiff_iter_eq_fwdDiff_iter_sub`,
  `backwardDiff_iter_eq_neg_one_pow_fwdDiff_iter_neg`: bridges between iterated backward and
  forward differences.
* `backwardDiff_iter_eq_sum_range`, `backwardDiff_iter_eq_sum_range_ring`: alternating binomial
  expansions of `(backwardDiff h)^[k] f m`.
* `Polynomial.backwardDiff_iter_eval_eq_zero_of_natDegree_lt`,
  `Polynomial.backwardDiff_iter_natDegree_eval`,
  `Polynomial.backwardDiff_iter_eval_eq_factorial_mul_coeff`,
  `Polynomial.backwardDiff_iter_X_pow_self`, `Polynomial.backwardDiff_iter_X_pow_eq_zero_of_lt`:
  iterated backward differences of polynomial evaluations and monomials.
* `Polynomial.sum_neg_one_pow_mul_choose_eval_sub_eq`,
  `Polynomial.sum_neg_one_pow_mul_choose_sub_pow_eq`: the weighted binomial difference identity
  extracting `((n + 1)!) * P.coeff n` for `P.natDegree ≤ n`.
* `sum_neg_one_pow_succ_mul_choose_add_pow_eq`,
  `exists_backwardDiff_ne_zero_and_eq_fwdDiff`, `backwardDiff_sq_zero_ne_fwdDiff_sq_zero`,
  `exists_backwardDiff_ne_fwdDiff_int`,
  `Polynomial.exists_sum_neg_one_pow_mul_choose_eval_sub_ne_zero`,
  `fwdDiff_iter_two_sq_zero_ne_neg_factorial`, `fwdDiff_iter_zero_pow_zero_ne_neg_factorial`,
  `neg_one_pow_two_mul_factorial_one_ne_neg_one`: nontriviality witnesses, operator separation,
  signed alternating forward-difference power identity, and even-order sign-separation witnesses.
-/

@[expose] public section

section Basic

/-- Backward finite difference operator `backwardDiff h f m = f m - f (m - h)` for step `h`. -/
def backwardDiff {M G : Type*} [Sub M] [Sub G] (h : M) (f : M → G) (m : M) : G :=
  f m - f (m - h)

theorem backwardDiff_def {M G : Type*} [Sub M] [Sub G] (h : M) (f : M → G) :
    backwardDiff h f = fun m ↦ f m - f (m - h) :=
  rfl

@[simp, grind =]
theorem backwardDiff_apply {M G : Type*} [Sub M] [Sub G] (h : M) (f : M → G) (m : M) :
    backwardDiff h f m = f m - f (m - h) :=
  rfl

@[simp]
theorem backwardDiff_zero {M G : Type*} [Sub M] [AddGroup G] (h : M) :
    backwardDiff h (0 : M → G) = 0 := by
  ext m
  simp

@[simp]
theorem backwardDiff_const {M G : Type*} [Sub M] [AddGroup G] (h : M) (g : G) :
    backwardDiff h (fun _ : M ↦ g) = 0 := by
  ext m
  simp

@[simp]
theorem backwardDiff_smul {M G R : Type*} [Sub M] [AddGroup G] [Monoid R] [DistribMulAction R G]
    (h : M) (r : R) (f : M → G) :
    backwardDiff h (r • f) = r • backwardDiff h f := by
  ext m
  simp [smul_sub]

@[simp]
theorem backwardDiff_iter_zero {M G : Type*} [Sub M] [AddGroup G] (h : M) (k : ℕ) :
    (backwardDiff h)^[k] (0 : M → G) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

@[simp]
theorem backwardDiff_iter_succ_const {M G : Type*} [Sub M] [AddGroup G] (h : M) (g : G) (k : ℕ) :
    (backwardDiff h)^[k + 1] (fun _ : M ↦ g) = 0 := by
  rw [Function.iterate_succ_apply, backwardDiff_const, backwardDiff_iter_zero]

@[simp]
theorem backwardDiff_iter_smul {M G R : Type*} [Sub M] [AddGroup G] [Monoid R]
    [DistribMulAction R G] (h : M) (r : R) (f : M → G) (k : ℕ) :
    (backwardDiff h)^[k] (r • f) = r • (backwardDiff h)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

end Basic

section AddCommGroup

variable {M G : Type*} [Sub M] [AddCommGroup G]

@[simp]
theorem backwardDiff_add (h : M) (f g : M → G) :
    backwardDiff h (f + g) = backwardDiff h f + backwardDiff h g := by
  ext m
  simp [add_sub_add_comm]

@[simp]
theorem backwardDiff_neg (h : M) (f : M → G) :
    backwardDiff h (-f) = -backwardDiff h f := by
  ext m
  simp [sub_eq_add_neg, add_comm]

@[simp]
theorem backwardDiff_sub (h : M) (f g : M → G) :
    backwardDiff h (f - g) = backwardDiff h f - backwardDiff h g := by
  rw [sub_eq_add_neg, backwardDiff_add, backwardDiff_neg, ← sub_eq_add_neg]

@[simp]
theorem backwardDiff_finsetSum {ι : Type*} (h : M) (s : Finset ι) (f : ι → M → G) :
    backwardDiff h (∑ i ∈ s, f i) = ∑ i ∈ s, backwardDiff h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

@[simp]
theorem backwardDiff_iter_add (h : M) (f g : M → G) (k : ℕ) :
    (backwardDiff h)^[k] (f + g) = (backwardDiff h)^[k] f + (backwardDiff h)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

@[simp]
theorem backwardDiff_iter_neg (h : M) (f : M → G) (k : ℕ) :
    (backwardDiff h)^[k] (-f) = -(backwardDiff h)^[k] f := by
  simpa using backwardDiff_iter_smul h (-1 : ℤ) f k

@[simp]
theorem backwardDiff_iter_sub (h : M) (f g : M → G) (k : ℕ) :
    (backwardDiff h)^[k] (f - g) = (backwardDiff h)^[k] f - (backwardDiff h)^[k] g := by
  simp only [sub_eq_add_neg, backwardDiff_iter_add, backwardDiff_iter_neg]

@[simp]
theorem backwardDiff_iter_finsetSum {ι : Type*} (h : M) (s : Finset ι)
    (f : ι → M → G) (k : ℕ) :
    (backwardDiff h)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (backwardDiff h)^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

end AddCommGroup

section ForwardBridge

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]

/-- One-step backward difference equals the forward difference shifted back by `h`. -/
theorem backwardDiff_eq_fwdDiff_sub (h : M) (f : M → G) (m : M) :
    backwardDiff h f m = fwdDiff h f (m - h) := by
  rw [backwardDiff_apply, fwdDiff, sub_add_cancel]

/-- One-step backward difference with step `h` equals minus the forward difference with step
`-h`. -/
theorem backwardDiff_eq_neg_fwdDiff_neg (h : M) (f : M → G) (m : M) :
    backwardDiff h f m = -fwdDiff (-h) f m := by
  rw [backwardDiff_apply, fwdDiff, neg_sub, sub_eq_add_neg m h]

/-- The `k`-th iterated backward difference at `m` equals the `k`-th iterated forward difference at
`m - k • h`. -/
theorem backwardDiff_iter_eq_fwdDiff_iter_sub (h : M) (f : M → G) (k : ℕ) (m : M) :
    (backwardDiff h)^[k] f m = (fwdDiff h)^[k] f (m - k • h) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hstep : backwardDiff h f = fun r ↦ fwdDiff h f (r + (-h)) := by
      ext r
      rw [backwardDiff_eq_fwdDiff_sub, sub_eq_add_neg]
    rw [Function.iterate_succ_apply, ih (backwardDiff h f), hstep, fwdDiff_iter_comp_add,
      ← Function.iterate_succ_apply, succ_nsmul, sub_add_eq_sub_sub,
      sub_eq_add_neg (m - k • h) h]

/-- The `k`-th iterated backward difference with step `h` equals `(-1 : ℤ) ^ k` times the `k`-th
iterated forward difference with step `-h`. -/
theorem backwardDiff_iter_eq_neg_one_pow_fwdDiff_iter_neg (h : M) (f : M → G) (k : ℕ) (m : M) :
    (backwardDiff h)^[k] f m = (-1 : ℤ) ^ k • (fwdDiff (-h))^[k] f m := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hstep : backwardDiff h f = (-1 : ℤ) • fwdDiff (-h) f := by
      ext r
      rw [backwardDiff_eq_neg_fwdDiff_neg, Pi.smul_apply, neg_one_zsmul]
    rw [Function.iterate_succ_apply, ih (backwardDiff h f), hstep, fwdDiff_iter_const_smul,
      Pi.smul_apply, smul_smul, ← pow_succ, ← Function.iterate_succ_apply]

/-- Alternating binomial sum formula for the `k`-th iterated backward difference over additive
commutative groups. -/
theorem backwardDiff_iter_eq_sum_range (h : M) (f : M → G) (k : ℕ) (m : M) :
    (backwardDiff h)^[k] f m =
      ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j * k.choose j) • f (m - j • h) := by
  rw [backwardDiff_iter_eq_neg_one_pow_fwdDiff_iter_neg,
    TauCeti.neg_one_pow_smul_fwdDiff_iter_eq_alternating_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_neg, ← sub_eq_add_neg]

end ForwardBridge

section Ring

/-- Alternating binomial sum formula for the `k`-th iterated backward difference of a ring-valued
function. -/
theorem backwardDiff_iter_eq_sum_range_ring {R : Type*} [Ring R] (h : R) (f : R → R)
    (k : ℕ) (m : R) :
    (backwardDiff h)^[k] f m =
      ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * f (m - j * h) := by
  rw [backwardDiff_iter_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  rfl

/-- Corrected alternating forward-difference sum for monomial powers `m ↦ m ^ l` over any ring:
weighting `(-1) ^ (j + 1) * C(k, j)` produces `(-1) ^ (k + 1)` times `(fwdDiff 1)^[k]`. -/
theorem sum_neg_one_pow_succ_mul_choose_add_pow_eq {R : Type*} [Ring R] (k l : ℕ) (m : R) :
    (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ (j + 1) * (k.choose j : R) * (m + j) ^ l) =
      (-1 : R) ^ (k + 1) * (fwdDiff (1 : R))^[k] (fun r : R ↦ r ^ l) m := by
  have h := TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum k (fun r : R ↦ r ^ l) 1 m
  have hneg := congrArg ((-1 : R) * ·) h
  rw [← mul_assoc, ← pow_succ', Finset.mul_sum] at hneg
  rw [hneg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [nsmul_eq_mul, mul_one, ← mul_assoc, ← pow_succ']

end Ring

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The `k`-th unit-step backward difference of a polynomial of degree strictly less than `k`
vanishes everywhere. -/
theorem backwardDiff_iter_eval_eq_zero_of_natDegree_lt {P : R[X]} {k : ℕ} (hP : P.natDegree < k)
    (m : R) :
    (backwardDiff (1 : R))^[k] P.eval m = 0 := by
  rw [backwardDiff_iter_eq_fwdDiff_iter_sub, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP,
    Pi.zero_apply]

/-- The `(P.natDegree)`-th unit-step backward difference of `P.eval` is constant and equals
`(P.natDegree)! * P.leadingCoeff`. -/
theorem backwardDiff_iter_natDegree_eval (P : R[X]) (m : R) :
    (backwardDiff (1 : R))^[P.natDegree] P.eval m =
      (P.natDegree.factorial : R) * P.leadingCoeff := by
  rw [backwardDiff_iter_eq_fwdDiff_iter_sub, Polynomial.fwdDiff_iter_degree_eq_factorial,
    Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- For `P.natDegree ≤ n`, the `n`-th unit-step backward difference of `P.eval` equals
`n! * P.coeff n`. -/
theorem backwardDiff_iter_eval_eq_factorial_mul_coeff {P : R[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    (m : R) :
    (backwardDiff (1 : R))^[n] P.eval m = (n.factorial : R) * P.coeff n := by
  rcases lt_or_eq_of_le hP with hlt | rfl
  · rw [backwardDiff_iter_eval_eq_zero_of_natDegree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · exact backwardDiff_iter_natDegree_eval P m

/-- The `k`-th unit-step backward difference of `m ↦ m ^ k` equals `k!`. -/
theorem backwardDiff_iter_X_pow_self (k : ℕ) (m : R) :
    (backwardDiff (1 : R))^[k] (fun r : R ↦ r ^ k) m = (k.factorial : R) := by
  rw [backwardDiff_iter_eq_fwdDiff_iter_sub, fwdDiff_iter_eq_factorial]
  rfl

/-- The `k`-th unit-step backward difference of `m ↦ m ^ j` vanishes whenever `j < k`. -/
theorem backwardDiff_iter_X_pow_eq_zero_of_lt {j k : ℕ} (hjk : j < k) (m : R) :
    (backwardDiff (1 : R))^[k] (fun r : R ↦ r ^ j) m = 0 := by
  rw [backwardDiff_iter_eq_fwdDiff_iter_sub, fwdDiff_iter_pow_eq_zero_of_lt hjk, Pi.zero_apply]

/-- **Weighted binomial difference identity**: for any polynomial `P : R[X]` of natural degree at
most `n`, the index-weighted alternating `(n + 1)`-st backward binomial combination of `P.eval`
extracts `(n + 1)! * P.coeff n`. -/
theorem sum_neg_one_pow_mul_choose_eval_sub_eq {P : R[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    (m : R) :
    (∑ j ∈ Finset.range (n + 2),
        (-1 : R) ^ (j + 1) * (j : R) * ((n + 1).choose j : R) * P.eval (m - (j : R))) =
      ((n + 1).factorial : R) * P.coeff n := by
  have hXP_deg : (X * P).natDegree ≤ n + 1 :=
    (natDegree_mul_le).trans (by have := natDegree_X_le (R := R); omega)
  have hXP_diff : (backwardDiff (1 : R))^[n + 1] (X * P).eval m =
      ((n + 1).factorial : R) * P.coeff n := by
    rw [backwardDiff_iter_eval_eq_factorial_mul_coeff hXP_deg, coeff_X_mul]
  have hP_diff : (backwardDiff (1 : R))^[n + 1] P.eval m = 0 :=
    backwardDiff_iter_eval_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hP) m
  have hcomb : (backwardDiff (1 : R))^[n + 1] (X * P).eval m -
      m * (backwardDiff (1 : R))^[n + 1] P.eval m = ((n + 1).factorial : R) * P.coeff n := by
    rw [hXP_diff, hP_diff, mul_zero, sub_zero]
  rw [← hcomb, backwardDiff_iter_eq_sum_range_ring, backwardDiff_iter_eq_sum_range_ring,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_one, eval_mul, eval_X, pow_succ]
  ring

/-- Monomial specialization of `Polynomial.sum_neg_one_pow_mul_choose_eval_sub_eq` for `k ≤ n`. -/
theorem sum_neg_one_pow_mul_choose_sub_pow_eq {k n : ℕ} (hk : k ≤ n) (m : R) :
    (∑ j ∈ Finset.range (n + 2),
        (-1 : R) ^ (j + 1) * (j : R) * ((n + 1).choose j : R) * (m - (j : R)) ^ k) =
      if k = n then ((n + 1).factorial : R) else 0 := by
  have hdeg : (X ^ k : R[X]).natDegree ≤ n := (natDegree_X_pow_le k).trans hk
  have hid := sum_neg_one_pow_mul_choose_eval_sub_eq hdeg m
  simp only [eval_pow, eval_X, coeff_X_pow, eq_comm (a := n) (b := k)] at hid
  rw [hid]
  split_ifs <;> simp

end CommRing

end Polynomial

section Witnesses

open Polynomial

/-- Over any nontrivial ring, `backwardDiff 1` is non-zero and agrees with `fwdDiff 1` on the
identity function. -/
theorem exists_backwardDiff_ne_zero_and_eq_fwdDiff {R : Type*} [Ring R] [Nontrivial R] :
    ∃ (f : R → R) (m : R),
      backwardDiff (1 : R) f m ≠ 0 ∧ backwardDiff (1 : R) f m = fwdDiff (1 : R) f m :=
  ⟨id, 0, by simp, by simp [fwdDiff]⟩

/-- Whenever `2 ≠ 0` in a ring `R`, `backwardDiff 1` and `fwdDiff 1` are separated at `0` on
`m ↦ m ^ 2`. -/
theorem backwardDiff_sq_zero_ne_fwdDiff_sq_zero {R : Type*} [Ring R] (h2 : (2 : R) ≠ 0) :
    backwardDiff (1 : R) (fun m : R ↦ m ^ 2) 0 ≠
      fwdDiff (1 : R) (fun m : R ↦ m ^ 2) 0 := by
  intro heq
  have hb : backwardDiff (1 : R) (fun m : R ↦ m ^ 2) 0 = -1 := by simp
  have hf : fwdDiff (1 : R) (fun m : R ↦ m ^ 2) 0 = 1 := by simp [fwdDiff]
  rw [hb, hf] at heq
  refine h2 ?_
  calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 - (-1) := (sub_neg_eq_add 1 1).symm
    _ = 1 - 1 := congrArg (1 - ·) heq
    _ = 0 := sub_self 1

/-- Concrete separation witness on `ℤ` showing `backwardDiff 1` differs from `fwdDiff 1` on
`m ↦ m ^ 2` at `0`. -/
theorem exists_backwardDiff_ne_fwdDiff_int :
    ∃ (f : ℤ → ℤ) (m : ℤ), backwardDiff (1 : ℤ) f m ≠ fwdDiff (1 : ℤ) f m :=
  ⟨fun m ↦ m ^ 2, 0, backwardDiff_sq_zero_ne_fwdDiff_sq_zero (by norm_num)⟩

/-- Non-vacuity witness for `Polynomial.sum_neg_one_pow_mul_choose_eval_sub_eq` over any
nontrivial commutative ring. -/
theorem Polynomial.exists_sum_neg_one_pow_mul_choose_eval_sub_ne_zero
    {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (n : ℕ) (m : R) (P : R[X]), P.natDegree ≤ n ∧
      (∑ j ∈ Finset.range (n + 2),
          (-1 : R) ^ (j + 1) * (j : R) * ((n + 1).choose j : R) *
            P.eval (m - (j : R))) ≠ 0 := by
  refine ⟨0, 0, 1, by simp, ?_⟩
  rw [Polynomial.sum_neg_one_pow_mul_choose_eval_sub_eq (by simp)]
  simp

/-- Sign-separation witness at `k = 2, l = 2, m = 0`: `(fwdDiff 1)^[2] (m ↦ m ^ 2) 0 = 2`,
whereas both sign-flipped variants with `(-1)^(j + 1)` and `(-1)^(2 + 1) * 2!` evaluate to `-2`. -/
theorem fwdDiff_iter_two_sq_zero_ne_neg_factorial :
    (fwdDiff (1 : ℤ))^[2] (fun m : ℤ ↦ m ^ 2) 0 = 2 ∧
      (∑ j ∈ Finset.range 3,
          (-1 : ℤ) ^ (j + 1) * (Nat.choose 2 j : ℤ) * (0 + (j : ℤ)) ^ 2) = -2 ∧
      (-1 : ℤ) ^ (2 + 1) * (Nat.factorial 2 : ℤ) = -2 ∧
      (fwdDiff (1 : ℤ))^[2] (fun m : ℤ ↦ m ^ 2) 0 ≠
        (∑ j ∈ Finset.range 3,
          (-1 : ℤ) ^ (j + 1) * (Nat.choose 2 j : ℤ) * (0 + (j : ℤ)) ^ 2) ∧
      (fwdDiff (1 : ℤ))^[2] (fun m : ℤ ↦ m ^ 2) 0 ≠
        (-1 : ℤ) ^ (2 + 1) * (Nat.factorial 2 : ℤ) := by
  have h1 : (fwdDiff (1 : ℤ))^[2] (fun m : ℤ ↦ m ^ 2) 0 = 2 := by
    simp [Function.iterate_succ_apply', fwdDiff]
  have h2 : (∑ j ∈ Finset.range 3,
      (-1 : ℤ) ^ (j + 1) * (Nat.choose 2 j : ℤ) * (0 + (j : ℤ)) ^ 2) = -2 := by
    decide
  have h3 : (-1 : ℤ) ^ (2 + 1) * (Nat.factorial 2 : ℤ) = -2 := by
    norm_num
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;> omega

/-- Sign-separation witness at `k = 0, l = 0, m = 0`: `(fwdDiff 1)^[0] (m ↦ m ^ 0) 0 = 1`,
whereas both sign-flipped variants with `(-1)^(j + 1)` and `(-1)^(0 + 1) * 0!` evaluate to `-1`. -/
theorem fwdDiff_iter_zero_pow_zero_ne_neg_factorial :
    (fwdDiff (1 : ℤ))^[0] (fun m : ℤ ↦ m ^ 0) 0 = 1 ∧
      (∑ j ∈ Finset.range 1,
          (-1 : ℤ) ^ (j + 1) * (Nat.choose 0 j : ℤ) * (0 + (j : ℤ)) ^ 0) = -1 ∧
      (-1 : ℤ) ^ (0 + 1) * (Nat.factorial 0 : ℤ) = -1 ∧
      (fwdDiff (1 : ℤ))^[0] (fun m : ℤ ↦ m ^ 0) 0 ≠
        (∑ j ∈ Finset.range 1,
          (-1 : ℤ) ^ (j + 1) * (Nat.choose 0 j : ℤ) * (0 + (j : ℤ)) ^ 0) ∧
      (fwdDiff (1 : ℤ))^[0] (fun m : ℤ ↦ m ^ 0) 0 ≠
        (-1 : ℤ) ^ (0 + 1) * (Nat.factorial 0 : ℤ) := by
  norm_num

/-- At `k = 1`, `(-1) ^ (1 + 1) * 1! = 1 ≠ -1`, whereas the standard `(-1) ^ j`-alternating sum
of `0 + j` is `-1`. -/
theorem neg_one_pow_two_mul_factorial_one_ne_neg_one :
    (-1 : ℤ) ^ (1 + 1) * (Nat.factorial 1 : ℤ) = 1 ∧
      (∑ j ∈ Finset.range 2,
          (-1 : ℤ) ^ j * (Nat.choose 1 j : ℤ) * (0 + (j : ℤ)) ^ 1) = -1 ∧
      (-1 : ℤ) ^ (1 + 1) * (Nat.factorial 1 : ℤ) ≠ -1 := by
  norm_num [Finset.sum_range_succ]

end Witnesses
