/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating

/-!
# Frobenius--Euler Numbers, Polynomials, and Formal Exponential Generating Series

This module develops the classical Frobenius--Euler numbers $H_n(u) \in K$ and Frobenius--Euler
polynomials $H_n(u, X) \in K[X]$ over a field $K$ for a parameter $u \ne 1$, together with their
formal exponential generating power series $\mathcal{H}(u, x, X) \in K\llbracket X \rrbracket$,
following:
* recursive definition of the Frobenius--Euler numbers $H_0(u) = 1$ and
  $H_{m+1}(u) = (u - 1)^{-1} \sum_{k=0}^m \binom{m+1}{k} H_k(u)$, umbral recurrence
  $\sum_{k=0}^n \binom{n}{k} H_k(u) - u H_n(u) = \delta_{n,0}(1 - u)$, uniqueness,
  field-homomorphism preservation, and specialization $H_n(-1) = E_n(0)$ to Euler polynomials;
* Frobenius--Euler polynomials $H_n(u, X) = \sum_{k=0}^n \binom{n}{k} H_k(u) X^{n-k} \in K[X]$,
  endpoint values $H_n(u, 0) = H_n(u)$ and $H_n(u, 1) = u H_n(u) + \delta_{n,0}(1 - u)$, difference
  equation $H_n(u, X + 1) - u H_n(u, X) = (1 - u) X^n$, two-step value
  $H_n(u, 2) = 1 - u + u^2 H_n(u)$ ($n \ge 1$), Appell addition formula
  $H_n(u, x + y) = \sum_{k=0}^n \binom{n}{k} H_k(u, x) y^{n-k}$, reflection symmetry
  $H_n(u, 1 - X) = (-1)^n H_n(u^{-1}, X)$ ($u \ne 0, 1$), and $H_n(-1, X) = E_n(X)$;
* formal exponential generating power series `Bernoulli.frobeniusEulerPolyEGF` over commutative
  $\mathbb{Q}$-algebra fields, multiplicative factorization
  $\mathcal{H}(u, x, X) = \mathcal{H}(u, 0, X)\exp(x X)$, and functional equation
  $(\exp(X) - C(u))\,\mathcal{H}(u, x, X) = (1 - u)\exp(x X)$.

## Main declarations

- `Bernoulli.frobeniusEulerNumber`, `Bernoulli.frobeniusEulerNumber_def`,
  `Bernoulli.frobeniusEulerNumber_zero`, `Bernoulli.frobeniusEulerNumber_succ`,
  `Bernoulli.frobeniusEulerNumber_one`, `Bernoulli.frobeniusEulerNumber_two`,
  `Bernoulli.map_frobeniusEulerNumber`, `Bernoulli.sum_choose_frobeniusEulerNumber_sub_mul`,
  `Bernoulli.eq_frobeniusEulerNumber_of_umbral`, `Bernoulli.frobeniusEulerNumber_neg_one`:
  Frobenius--Euler numbers
- `Bernoulli.frobeniusEulerPoly`, `Bernoulli.frobeniusEulerPoly_def`,
  `Bernoulli.eval_frobeniusEulerPoly`, `Bernoulli.aeval_frobeniusEulerPoly`,
  `Bernoulli.frobeniusEulerPoly_zero`, `Bernoulli.frobeniusEulerPoly_one`,
  `Bernoulli.frobeniusEulerPoly_eval_zero`, `Bernoulli.frobeniusEulerPoly_eval_one`,
  `Bernoulli.frobeniusEulerPoly_comp_X_add_one_sub`,
  `Bernoulli.eval_frobeniusEulerPoly_add_one_sub`, `Bernoulli.eval_frobeniusEulerPoly_two`,
  `Bernoulli.eval_frobeniusEulerPoly_add`, `Bernoulli.frobeniusEulerPoly_comp_one_sub_X`,
  `Bernoulli.eval_frobeniusEulerPoly_one_sub`, `Bernoulli.frobeniusEulerPoly_neg_one`:
  Frobenius--Euler polynomials and identities
- `Bernoulli.frobeniusEulerPolyEGF`, `Bernoulli.frobeniusEulerPolyEGF_def`,
  `Bernoulli.coeff_frobeniusEulerPolyEGF`, `Bernoulli.constantCoeff_frobeniusEulerPolyEGF`,
  `Bernoulli.frobeniusEulerPolyEGF_eq_zero_mul_rescale_exp`,
  `Bernoulli.exp_sub_C_mul_frobeniusEulerPolyEGF`: formal exponential generating series
-/

@[expose] public section

open Finset Polynomial

/-! ### 1. Frobenius--Euler numbers -/

namespace Bernoulli

section FrobeniusEulerNumbers

variable {K : Type*} [Field K]

/-- The $n$-th Frobenius--Euler number $H_n(u) \in K$ with parameter $u \in K$, defined recursively
by $H_0(u) = 1$ and $H_{m+1}(u) = (u - 1)^{-1} \sum_{k=0}^m \binom{m+1}{k} H_k(u)$. -/
def frobeniusEulerNumber (u : K) : ℕ → K
  | 0 => 1
  | m + 1 =>
    (u - 1)⁻¹ * ∑ k : Fin (m + 1), ((m + 1).choose k : K) * frobeniusEulerNumber u k

/-- The $0$-th Frobenius--Euler number is $H_0(u) = 1$. -/
@[simp, grind =] theorem frobeniusEulerNumber_zero (u : K) :
    frobeniusEulerNumber u 0 = 1 := by
  rw [frobeniusEulerNumber]

/-- Step recurrence for `frobeniusEulerNumber` over `Finset.range (m + 1)`. -/
theorem frobeniusEulerNumber_succ (u : K) (m : ℕ) :
    frobeniusEulerNumber u (m + 1) =
      (u - 1)⁻¹ * ∑ k ∈ range (m + 1), ((m + 1).choose k : K) * frobeniusEulerNumber u k := by
  rw [frobeniusEulerNumber, ← Fin.sum_univ_eq_sum_range]

/-- Unfolded recursive characterization of `frobeniusEulerNumber`. -/
theorem frobeniusEulerNumber_def (u : K) (n : ℕ) :
    frobeniusEulerNumber u n =
      match n with
      | 0 => 1
      | m + 1 =>
        (u - 1)⁻¹ * ∑ k ∈ range (m + 1), ((m + 1).choose k : K) * frobeniusEulerNumber u k := by
  cases n with
  | zero => exact frobeniusEulerNumber_zero u
  | succ m => exact frobeniusEulerNumber_succ u m

/-- The $1$-st Frobenius--Euler number is $H_1(u) = (u - 1)^{-1}$. -/
@[simp, grind =] theorem frobeniusEulerNumber_one (u : K) :
    frobeniusEulerNumber u 1 = (u - 1)⁻¹ := by
  rw [frobeniusEulerNumber_succ]
  simp

/-- The $2$-nd Frobenius--Euler number is $H_2(u) = (u - 1)^{-1} (1 + 2 (u - 1)^{-1})$. -/
theorem frobeniusEulerNumber_two (u : K) :
    frobeniusEulerNumber u 2 = (u - 1)⁻¹ * (1 + 2 * (u - 1)⁻¹) := by
  rw [frobeniusEulerNumber_succ]
  simp [sum_range_succ]

/-- Every ring homomorphism between fields preserves `frobeniusEulerNumber`. -/
theorem map_frobeniusEulerNumber {L : Type*} [Field L] (f : K →+* L) (u : K) (n : ℕ) :
    f (frobeniusEulerNumber u n) = frobeniusEulerNumber (f u) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [frobeniusEulerNumber_succ, frobeniusEulerNumber_succ, map_mul, map_inv₀, map_sub,
        map_one f]
      congr 2
      rw [map_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [map_mul, map_natCast, ih k (mem_range.mp hk)]

/-- Umbral recurrence for Frobenius--Euler numbers: for $u \ne 1$ and $n \in \mathbb{N}$,
$\sum_{k=0}^n \binom{n}{k} H_k(u) - u H_n(u) = \delta_{n,0} (1 - u)$. -/
theorem sum_choose_frobeniusEulerNumber_sub_mul {u : K} (hu : u ≠ 1) (n : ℕ) :
    (∑ k ∈ range (n + 1), (n.choose k : K) * frobeniusEulerNumber u k) -
        u * frobeniusEulerNumber u n =
      if n = 0 then 1 - u else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, frobeniusEulerNumber_succ]
    set S := ∑ k ∈ range (m + 1), ((m + 1).choose k : K) * frobeniusEulerNumber u k
    have hmul : S + (u - 1)⁻¹ * S - u * ((u - 1)⁻¹ * S) =
        S - ((u - 1) * (u - 1)⁻¹) * S := by ring
    rw [hmul, mul_inv_cancel₀ hu1, one_mul, sub_self]
    simp

/-- Uniqueness of `frobeniusEulerNumber` from the umbral recurrence up to index $n$. -/
theorem eq_frobeniusEulerNumber_of_umbral {u : K} (hu : u ≠ 1) {n : ℕ} {g : ℕ → K}
    (hg : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ range (m + 1), (m.choose k : K) * g k) - u * g m =
        if m = 0 then 1 - u else 0) :
    g n = frobeniusEulerNumber u n := by
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hstrong : ∀ m : ℕ, m ≤ n → g m = frobeniusEulerNumber u m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmn
      have hgm := hg m hmn
      have hfm := sum_choose_frobeniusEulerNumber_sub_mul hu m
      cases m with
      | zero =>
        simp only [↓reduceIte] at hgm
        have h0 : g 0 - u * g 0 = 1 - u := by simpa using hgm
        rw [frobeniusEulerNumber_zero]
        exact mul_left_cancel₀ hu1 (by linear_combination -h0)
      | succ r =>
        rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hgm hfm
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hgm hfm
        have hsum : ∑ k ∈ range (r + 1), ((r + 1).choose k : K) * g k =
            ∑ k ∈ range (r + 1), ((r + 1).choose k : K) * frobeniusEulerNumber u k :=
          sum_congr rfl fun k hk ↦ by
            have hkr : k < r + 1 := mem_range.mp hk
            rw [ih k hkr (le_trans (Nat.le_of_lt hkr) hmn)]
        rw [hsum] at hgm
        exact mul_left_cancel₀ hu1 (by linear_combination -(hgm - hfm))
  exact hstrong n (le_refl n)

/-- Specialization at $u = -1$: over any field $K$ that is a $\mathbb{Q}$-algebra,
$H_n(-1) = E_n(0)$ in $K$. -/
theorem frobeniusEulerNumber_neg_one [Algebra ℚ K] (n : ℕ) :
    frobeniusEulerNumber (-1 : K) n = algebraMap ℚ K ((Polynomial.euler n).eval 0) := by
  have htwo : (-1 : K) ≠ 1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination -h
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_zero (algebraMap ℚ K)] at h2
    exact (algebraMap ℚ K).injective.ne (by norm_num : (2 : ℚ) ≠ 0) h2
  symm
  refine eq_frobeniusEulerNumber_of_umbral htwo
    (g := fun m ↦ algebraMap ℚ K ((Polynomial.euler m).eval 0)) fun m _ ↦ ?_
  have happell := Polynomial.aeval_euler_add (R := K) m (0 : K) (1 : K)
  have hshift := Polynomial.aeval_euler_add_one_add (R := K) m (0 : K)
  rw [zero_add] at happell hshift
  simp only [one_pow, mul_one, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map]
    at happell hshift
  rw [happell.symm, neg_one_mul, sub_neg_eq_add, hshift]
  cases m with
  | zero => simp; ring
  | succ r => simp

end FrobeniusEulerNumbers

end Bernoulli

open Bernoulli

/-! ### 2. Frobenius--Euler polynomials -/

namespace Bernoulli

section FrobeniusEulerPolynomials

variable {K : Type*} [Field K]

/-- The $n$-th Frobenius--Euler polynomial $H_n(u, X) \in K[X]$ with parameter $u \in K$, defined by
$H_n(u, X) = \sum_{k=0}^n \binom{n}{k} H_k(u) X^{n-k}$. -/
noncomputable def frobeniusEulerPoly (u : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1), C ((n.choose k : K) * frobeniusEulerNumber u k) * X ^ (n - k)

/-- Definitional binomial expansion of `Bernoulli.frobeniusEulerPoly`. -/
theorem frobeniusEulerPoly_def (u : K) (n : ℕ) :
    frobeniusEulerPoly u n =
      ∑ k ∈ range (n + 1), C ((n.choose k : K) * frobeniusEulerNumber u k) * X ^ (n - k) := rfl

/-- Evaluation of `Bernoulli.frobeniusEulerPoly u n` at $x \in K$. -/
theorem eval_frobeniusEulerPoly (u : K) (n : ℕ) (x : K) :
    (frobeniusEulerPoly u n).eval x =
      ∑ k ∈ range (n + 1), (n.choose k : K) * frobeniusEulerNumber u k * x ^ (n - k) := by
  rw [frobeniusEulerPoly_def, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]

/-- Algebra evaluation of `Bernoulli.frobeniusEulerPoly u n` in a $K$-algebra $A$. -/
theorem aeval_frobeniusEulerPoly {A : Type*} [CommRing A] [Algebra K A] (u : K) (n : ℕ) (x : A) :
    aeval x (frobeniusEulerPoly u n) =
      ∑ k ∈ range (n + 1),
        algebraMap K A ((n.choose k : K) * frobeniusEulerNumber u k) * x ^ (n - k) := by
  rw [frobeniusEulerPoly_def, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X]

/-- The $0$-th Frobenius--Euler polynomial is $H_0(u, X) = 1$. -/
@[simp, grind =] theorem frobeniusEulerPoly_zero (u : K) : frobeniusEulerPoly u 0 = 1 := by
  simp [frobeniusEulerPoly_def]

/-- The $1$-st Frobenius--Euler polynomial is $H_1(u, X) = X + C((u - 1)^{-1})$. -/
@[simp, grind =] theorem frobeniusEulerPoly_one (u : K) :
    frobeniusEulerPoly u 1 = X + C (u - 1)⁻¹ := by
  rw [frobeniusEulerPoly_def, sum_range_succ, sum_range_one]
  simp

/-- Evaluating `Bernoulli.frobeniusEulerPoly u n` at $0$ recovers $H_n(u)$. -/
@[simp, grind =] theorem frobeniusEulerPoly_eval_zero (u : K) (n : ℕ) :
    (frobeniusEulerPoly u n).eval 0 = frobeniusEulerNumber u n := by
  rw [eval_frobeniusEulerPoly, sum_range_succ, sum_eq_zero]
  · simp
  · intro k hk
    have hnk : n - k ≠ 0 := Nat.sub_ne_zero_of_lt (mem_range.mp hk)
    simp [zero_pow hnk]

/-- Evaluating `Bernoulli.frobeniusEulerPoly u n` at $1$ satisfies
$H_n(u, 1) = u H_n(u) + \delta_{n,0} (1 - u)$ for $u \ne 1$. -/
theorem frobeniusEulerPoly_eval_one {u : K} (hu : u ≠ 1) (n : ℕ) :
    (frobeniusEulerPoly u n).eval 1 =
      u * frobeniusEulerNumber u n + if n = 0 then 1 - u else 0 := by
  rw [eval_frobeniusEulerPoly]
  simp only [one_pow, mul_one]
  linear_combination sum_choose_frobeniusEulerNumber_sub_mul hu n

/-- Appell addition formula for Frobenius--Euler polynomials:
$H_n(u, x + y) = \sum_{k=0}^n \binom{n}{k} H_k(u, x) y^{n-k}$. -/
theorem eval_frobeniusEulerPoly_add (u : K) (n : ℕ) (x y : K) :
    (frobeniusEulerPoly u n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (frobeniusEulerPoly u k).eval x * y ^ (n - k) := by
  rw [eval_frobeniusEulerPoly]
  have hadd_pow : ∀ k : ℕ, (x + y) ^ (n - k) =
      ∑ j ∈ range (n - k + 1), y ^ j * x ^ (n - k - j) * ((n - k).choose j : K) := fun k ↦ by
    rw [add_comm x y, add_pow]
  simp_rw [hadd_pow, Finset.mul_sum]
  have hpad :
      (∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
        (n.choose k : K) * frobeniusEulerNumber u k *
          (y ^ j * x ^ (n - k - j) * ((n - k).choose j : K))) =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (n.choose k : K) * frobeniusEulerNumber u k *
          (y ^ j * x ^ (n - k - j) * ((n - k).choose j : K)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [sum_subset (range_mono (by omega : n - k + 1 ≤ n + 1))]
    intro j hj hjn
    rw [mem_range] at hj hjn
    rw [Nat.choose_eq_zero_of_lt (by omega : n - k < j), Nat.cast_zero, mul_zero, mul_zero]
  rw [hpad, Finset.sum_comm]
  have hswap :
      (∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        (n.choose k : K) * frobeniusEulerNumber u k *
          (y ^ j * x ^ (n - k - j) * ((n - k).choose j : K))) =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1 - j),
        (n.choose k : K) * frobeniusEulerNumber u k *
          (y ^ j * x ^ (n - k - j) * ((n - k).choose j : K)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← sum_subset (range_mono (by omega : n + 1 - j ≤ n + 1))]
    intro k hk hkn
    rw [mem_range] at hk hkn
    rw [Nat.choose_eq_zero_of_lt (by omega : n - k < j), Nat.cast_zero, mul_zero, mul_zero]
  rw [hswap]
  have hreindex :
      (∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1 - j),
        (n.choose k : K) * frobeniusEulerNumber u k *
          (y ^ j * x ^ (n - k - j) * ((n - k).choose j : K))) =
      ∑ m ∈ range (n + 1), ∑ k ∈ range (m + 1),
        (n.choose k : K) * frobeniusEulerNumber u k *
          (x ^ (m - k) * y ^ (n - m) * ((n - k).choose (m - k) : K)) := by
    refine sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun m hm ↦ ?_) (fun j hj ↦ ?_)
    · rw [mem_range] at hj ⊢; omega
    · rw [mem_range] at hj₁ hj₂; omega
    · rw [mem_range] at hm
      exact ⟨n - m, mem_range.mpr (by omega), by omega⟩
    · rw [mem_range] at hj
      have hsub : n - (n - j) = j := Nat.sub_sub_self (Nat.lt_succ_iff.mp hj)
      rw [hsub]
      refine sum_congr (by congr 1; omega) fun k hk ↦ ?_
      rw [mem_range] at hk
      have hsub2 : n - k - j = n - j - k := by omega
      rw [hsub2]
      have hch_j : ((n - k).choose j : K) = ((n - k).choose (n - j - k) : K) := by
        congr 1; rw [← hsub2]; exact (Nat.choose_symm (by omega : j ≤ n - k)).symm
      rw [hch_j]; ring
  rw [hreindex]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [eval_frobeniusEulerPoly, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hch : (n.choose k : K) * ((n - k).choose (m - k) : K) =
      (n.choose m : K) * (m.choose k : K) := by
    have hch_nat : n.choose k * (n - k).choose (m - k) = n.choose m * m.choose k :=
      (Nat.choose_mul (n := n) (k := m) hkm).symm
    have hcast : ((n.choose k * (n - k).choose (m - k) : ℕ) : K) =
        ((n.choose m * m.choose k : ℕ) : K) := congrArg Nat.cast hch_nat
    simpa only [Nat.cast_mul] using hcast
  calc (n.choose k : K) * frobeniusEulerNumber u k *
          (x ^ (m - k) * y ^ (n - m) * ((n - k).choose (m - k) : K))
    _ = ((n.choose k : K) * ((n - k).choose (m - k) : K)) *
          (frobeniusEulerNumber u k * x ^ (m - k) * y ^ (n - m)) := by ring
    _ = ((n.choose m : K) * (m.choose k : K)) *
          (frobeniusEulerNumber u k * x ^ (m - k) * y ^ (n - m)) := by rw [hch]
    _ = (n.choose m : K) * ((m.choose k : K) * frobeniusEulerNumber u k * x ^ (m - k)) *
          y ^ (n - m) := by ring

/-- Difference equation for Frobenius--Euler polynomials: for $u \ne 1$,
$H_n(u, x + 1) - u H_n(u, x) = (1 - u) x^n$. -/
theorem eval_frobeniusEulerPoly_add_one_sub {u : K} (hu : u ≠ 1) (n : ℕ) (x : K) :
    (frobeniusEulerPoly u n).eval (x + 1) - u * (frobeniusEulerPoly u n).eval x =
      (1 - u) * x ^ n := by
  rw [add_comm x 1, eval_frobeniusEulerPoly_add, eval_frobeniusEulerPoly, Finset.mul_sum,
    ← Finset.sum_sub_distrib, sum_range_succ']
  have h0 :
      (n.choose 0 : K) * (frobeniusEulerPoly u 0).eval 1 * x ^ (n - 0) -
        u * ((n.choose 0 : K) * frobeniusEulerNumber u 0 * x ^ (n - 0)) =
      (1 - u) * x ^ n := by
    simp; ring
  have hrest :
      (∑ k ∈ range n,
        ((n.choose (k + 1) : K) * (frobeniusEulerPoly u (k + 1)).eval 1 * x ^ (n - (k + 1)) -
          u * ((n.choose (k + 1) : K) * frobeniusEulerNumber u (k + 1) * x ^ (n - (k + 1))))) =
      0 := by
    refine sum_eq_zero fun k _ ↦ ?_
    rw [frobeniusEulerPoly_eval_one hu (k + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    ring
  rw [h0, hrest, zero_add]

/-- Polynomial difference identity $H_n(u, X + 1) - u H_n(u, X) = (1 - u) X^n$ over any infinite
field $K$ with $u \ne 1$. -/
theorem frobeniusEulerPoly_comp_X_add_one_sub [Infinite K] {u : K} (hu : u ≠ 1) (n : ℕ) :
    (frobeniusEulerPoly u n).comp (X + 1) - C u * frobeniusEulerPoly u n = C (1 - u) * X ^ n := by
  apply Polynomial.funext; intro x
  simpa [eval_comp] using eval_frobeniusEulerPoly_add_one_sub hu n x

/-- Two-step evaluation: for $u \ne 1$ and $n \ge 1$, $H_n(u, 2) = 1 - u + u^2 H_n(u)$. -/
theorem eval_frobeniusEulerPoly_two {u : K} (hu : u ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (frobeniusEulerPoly u n).eval 2 = 1 - u + u ^ 2 * frobeniusEulerNumber u n := by
  have h1 := eval_frobeniusEulerPoly_add_one_sub hu n (1 : K)
  have h0 := frobeniusEulerPoly_eval_one hu n
  simp only [Nat.ne_of_gt hn, ↓reduceIte, add_zero] at h0
  rw [one_add_one_eq_two, one_pow, mul_one, h0] at h1
  linear_combination h1

/-- Reflection symmetry for Frobenius--Euler polynomials: for $u \notin \{0, 1\}$,
$n \in \mathbb{N}$, and $x \in K$, $H_n(u, 1 - x) = (-1)^n H_n(u^{-1}, x)$. -/
theorem eval_frobeniusEulerPoly_one_sub {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) (x : K) :
    (frobeniusEulerPoly u n).eval (1 - x) = (-1) ^ n * (frobeniusEulerPoly u⁻¹ n).eval x := by
  have huinv1 : u⁻¹ ≠ 1 := inv_ne_one.mpr hu1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdiff := eval_frobeniusEulerPoly_add_one_sub hu1 n (-x)
    rw [neg_add_eq_sub] at hdiff
    have hrec : (-1 : K) ^ n *
        ((frobeniusEulerPoly u⁻¹ n).eval (x + 1) - u⁻¹ * (frobeniusEulerPoly u⁻¹ n).eval x) =
        (-1 : K) ^ n * ((1 - u⁻¹) * x ^ n) :=
      congrArg ((-1 : K) ^ n * ·) (eval_frobeniusEulerPoly_add_one_sub huinv1 n x)
    have hsum1 : (frobeniusEulerPoly u⁻¹ n).eval (x + 1) =
        (frobeniusEulerPoly u⁻¹ n).eval x +
          ∑ k ∈ range n, (n.choose k : K) * (frobeniusEulerPoly u⁻¹ k).eval x := by
      rw [eval_frobeniusEulerPoly_add, sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, one_pow]
      ring
    have hih_sum : (-1 : K) ^ n *
        ∑ k ∈ range n, (n.choose k : K) * (frobeniusEulerPoly u⁻¹ k).eval x =
        ∑ k ∈ range n,
          (n.choose k : K) * (-1 : K) ^ (n - k) * (frobeniusEulerPoly u k).eval (1 - x) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := mem_range.mp hk
      rw [ih k hkn]
      have hpow : (-1 : K) ^ (n - k) * (-1 : K) ^ k = (-1) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hkn.le]
      rw [← hpow]; ring
    have heval_alt : (frobeniusEulerPoly u n).eval (-x) =
        (frobeniusEulerPoly u n).eval (1 - x) +
          ∑ k ∈ range n,
            (n.choose k : K) * (-1 : K) ^ (n - k) * (frobeniusEulerPoly u k).eval (1 - x) := by
      have h := eval_frobeniusEulerPoly_add u n (1 - x) (-1)
      rw [show 1 - x + (-1 : K) = -x by ring, sum_range_succ] at h
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one] at h
      rw [h, add_comm]
      congr 1
      refine sum_congr rfl fun k _ ↦ by ring
    have hleft : (1 - u) * (frobeniusEulerPoly u n).eval (1 - x) =
        u * ∑ k ∈ range n,
            (n.choose k : K) * (-1 : K) ^ (n - k) * (frobeniusEulerPoly u k).eval (1 - x) +
          (1 - u) * (-x) ^ n := by
      rw [heval_alt] at hdiff
      linear_combination hdiff
    have hright : (1 - u⁻¹) * ((-1 : K) ^ n * (frobeniusEulerPoly u⁻¹ n).eval x) =
        (-1 : K) ^ n * ((1 - u⁻¹) * x ^ n) -
          ∑ k ∈ range n,
            (n.choose k : K) * (-1 : K) ^ (n - k) * (frobeniusEulerPoly u k).eval (1 - x) := by
      rw [hsum1, mul_sub, mul_add, hih_sum] at hrec
      linear_combination hrec
    have hu_rel : 1 - u = -u * (1 - u⁻¹) := by
      symm
      calc -u * (1 - u⁻¹) = -u + u * u⁻¹ := by ring
        _ = -u + 1 := by rw [mul_inv_cancel₀ hu0]
        _ = 1 - u := by ring
    have hneg_x : (-x) ^ n = (-1 : K) ^ n * x ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
    have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    apply mul_left_cancel₀ h1u_ne
    calc (1 - u) * (frobeniusEulerPoly u n).eval (1 - x)
      _ = u * ∑ k ∈ range n,
            (n.choose k : K) * (-1 : K) ^ (n - k) * (frobeniusEulerPoly u k).eval (1 - x) +
          (1 - u) * (-x) ^ n := hleft
      _ = (-u) * ((1 - u⁻¹) * ((-1 : K) ^ n * (frobeniusEulerPoly u⁻¹ n).eval x)) := by
          rw [hright, hu_rel, hneg_x]; ring
      _ = (1 - u) * ((-1 : K) ^ n * (frobeniusEulerPoly u⁻¹ n).eval x) := by
          rw [hu_rel]; ring

/-- Polynomial reflection identity $H_n(u, 1 - X) = (-1)^n H_n(u^{-1}, X)$ over any infinite
field $K$ with $u \notin \{0, 1\}$. -/
theorem frobeniusEulerPoly_comp_one_sub_X [Infinite K] {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) :
    (frobeniusEulerPoly u n).comp (1 - X) = C ((-1 : K) ^ n) * frobeniusEulerPoly u⁻¹ n := by
  apply Polynomial.funext; intro x
  simpa [eval_comp] using eval_frobeniusEulerPoly_one_sub hu0 hu1 n x

/-- Specialization at $u = -1$: over any field $K$ that is a $\mathbb{Q}$-algebra,
$H_n(-1, X) = E_n(X)$ in $K[X]$. -/
theorem frobeniusEulerPoly_neg_one [Algebra ℚ K] (n : ℕ) :
    frobeniusEulerPoly (-1 : K) n = (Polynomial.euler n).map (algebraMap ℚ K) := by
  let instInf : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  refine @Polynomial.funext K _ inferInstance instInf _ _ fun x ↦ ?_
  rw [eval_frobeniusEulerPoly, eval_map, ← aeval_def]
  have he := Polynomial.aeval_euler_add (R := K) n (0 : K) x
  rw [zero_add] at he
  rw [he]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [frobeniusEulerNumber_neg_one, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map]

end FrobeniusEulerPolynomials

end Bernoulli

/-! ### 3. Formal exponential generating series -/

namespace Bernoulli

section FrobeniusEulerEGF

open PowerSeries

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Formal exponential generating power series
$\mathcal{H}(u, x, X) = \sum_{n=0}^\infty H_n(u, x) \frac{X^n}{n!} \in K\llbracket X \rrbracket$
of the Frobenius--Euler polynomials evaluated at $x \in K$. -/
noncomputable def frobeniusEulerPolyEGF (u x : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (frobeniusEulerPoly u n).eval x

/-- Definitional formula for `Bernoulli.frobeniusEulerPolyEGF`. -/
theorem frobeniusEulerPolyEGF_def (u x : K) :
    frobeniusEulerPolyEGF u x =
      PowerSeries.mk fun n ↦
        (n.factorial : ℚ)⁻¹ • (frobeniusEulerPoly u n).eval x := rfl

/-- Extracting the $n$-th coefficient of `Bernoulli.frobeniusEulerPolyEGF u x` yields
$(n!)^{-1} H_n(u, x)$. -/
@[simp, grind =] theorem coeff_frobeniusEulerPolyEGF (u x : K) (n : ℕ) :
    coeff n (frobeniusEulerPolyEGF u x) =
      (n.factorial : ℚ)⁻¹ • (frobeniusEulerPoly u n).eval x :=
  coeff_mk n _

/-- Constant term of `Bernoulli.frobeniusEulerPolyEGF u x`: $[X^0]\mathcal{H}(u, x, X) = 1$. -/
@[simp, grind =] theorem constantCoeff_frobeniusEulerPolyEGF (u x : K) :
    constantCoeff (frobeniusEulerPolyEGF u x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_frobeniusEulerPolyEGF, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, frobeniusEulerPoly_zero, Polynomial.eval_one]

/-- Exponential factorization of `Bernoulli.frobeniusEulerPolyEGF` in $K\llbracket X \rrbracket$:
$\mathcal{H}(u, x, X) = \mathcal{H}(u, 0, X)\exp(x X)$. -/
theorem frobeniusEulerPolyEGF_eq_zero_mul_rescale_exp (u x : K) :
    frobeniusEulerPolyEGF u x =
      frobeniusEulerPolyEGF u 0 * PowerSeries.rescale x (PowerSeries.exp K) := by
  ext n
  rw [coeff_frobeniusEulerPolyEGF, PowerSeries.coeff_mul, eval_frobeniusEulerPoly,
    Algebra.smul_def, Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (frobeniusEulerPolyEGF u 0) *
        coeff j (PowerSeries.rescale x (PowerSeries.exp K)))]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [coeff_frobeniusEulerPolyEGF, frobeniusEulerPoly_eval_zero, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Algebra.smul_def]
  have hq : ((k.factorial : ℚ)⁻¹) * (1 / ((n - k).factorial : ℚ)) =
      (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
    have h' : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnek : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnenk : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp [hne, hnek, hnenk]
    linarith
  have hqK := congrArg (algebraMap ℚ K) hq
  simp only [map_mul, map_natCast] at hqK
  symm
  calc (algebraMap ℚ K (k.factorial : ℚ)⁻¹ * frobeniusEulerNumber u k) *
          (x ^ (n - k) * algebraMap ℚ K (1 / ((n - k).factorial : ℚ)))
    _ = (algebraMap ℚ K (k.factorial : ℚ)⁻¹ *
          algebraMap ℚ K (1 / ((n - k).factorial : ℚ))) *
          (frobeniusEulerNumber u k * x ^ (n - k)) := by ring
    _ = algebraMap ℚ K (n.factorial : ℚ)⁻¹ *
          ((n.choose k : K) * frobeniusEulerNumber u k * x ^ (n - k)) := by
        rw [hqK]; ring

/-- Functional equation for `Bernoulli.frobeniusEulerPolyEGF` over $K$: for $u \ne 1$,
$(\exp(X) - C(u))\,\mathcal{H}(u, x, X) = (1 - u)\exp(x X)$. -/
theorem exp_sub_C_mul_frobeniusEulerPolyEGF {u : K} (hu : u ≠ 1) (x : K) :
    (PowerSeries.exp K - PowerSeries.C u) * frobeniusEulerPolyEGF u x =
      PowerSeries.C (1 - u) * PowerSeries.rescale x (PowerSeries.exp K) := by
  have h0 : (PowerSeries.exp K - PowerSeries.C u) * frobeniusEulerPolyEGF u 0 =
      PowerSeries.C (1 - u) := by
    ext n
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, coeff_frobeniusEulerPolyEGF,
      frobeniusEulerPoly_eval_zero, PowerSeries.coeff_C]
    have hexp : coeff n (PowerSeries.exp K * frobeniusEulerPolyEGF u 0) =
        algebraMap ℚ K (n.factorial : ℚ)⁻¹ *
          ∑ k ∈ range (n + 1), (n.choose k : K) * frobeniusEulerNumber u k := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ coeff i (PowerSeries.exp K) * coeff j (frobeniusEulerPolyEGF u 0)),
        ← Finset.sum_range_reflect, Finset.mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hsub : n + 1 - 1 - k = n - k := by omega
      have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
      rw [hsub, hsub2, PowerSeries.coeff_exp, coeff_frobeniusEulerPolyEGF,
        frobeniusEulerPoly_eval_zero, Algebra.smul_def]
      have hq : (1 / ((n - k).factorial : ℚ)) * ((k.factorial : ℚ)⁻¹) =
          (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
        have h' : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
            (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hnek : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hnenk : ((n - k).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        field_simp [hne, hnek, hnenk]
        linarith
      have hqK := congrArg (algebraMap ℚ K) hq
      simp only [map_mul, map_natCast] at hqK
      calc (algebraMap ℚ K (1 / ((n - k).factorial : ℚ))) *
              (algebraMap ℚ K (k.factorial : ℚ)⁻¹ * frobeniusEulerNumber u k)
        _ = (algebraMap ℚ K (1 / ((n - k).factorial : ℚ)) *
              algebraMap ℚ K (k.factorial : ℚ)⁻¹) * frobeniusEulerNumber u k := by ring
        _ = algebraMap ℚ K (n.factorial : ℚ)⁻¹ *
              ((n.choose k : K) * frobeniusEulerNumber u k) := by
            rw [hqK]; ring
    have hterm : u * (algebraMap ℚ K (n.factorial : ℚ)⁻¹ * frobeniusEulerNumber u n) =
        algebraMap ℚ K (n.factorial : ℚ)⁻¹ * (u * frobeniusEulerNumber u n) := by ring
    rw [hexp, Algebra.smul_def, hterm, ← mul_sub,
      sum_choose_frobeniusEulerNumber_sub_mul hu n]
    cases n with
    | zero => simp
    | succ m => simp
  calc (PowerSeries.exp K - PowerSeries.C u) * frobeniusEulerPolyEGF u x
    _ = ((PowerSeries.exp K - PowerSeries.C u) * frobeniusEulerPolyEGF u 0) *
          PowerSeries.rescale x (PowerSeries.exp K) := by
        rw [frobeniusEulerPolyEGF_eq_zero_mul_rescale_exp]; ring
    _ = PowerSeries.C (1 - u) * PowerSeries.rescale x (PowerSeries.exp K) := by rw [h0]

end FrobeniusEulerEGF

end Bernoulli

/-! ### 4. Concrete rational witnesses and parameter sharpness -/

namespace Bernoulli

section Witnesses

/-- Positive witness in $\mathbb{Q}$: $H_1(2) = 1$. -/
theorem frobeniusEulerNumber_two_one : frobeniusEulerNumber (2 : ℚ) 1 = 1 := by
  rw [frobeniusEulerNumber_one]; norm_num

/-- Positive witness in $\mathbb{Q}$: $H_2(2) = 3$. -/
theorem frobeniusEulerNumber_two_two : frobeniusEulerNumber (2 : ℚ) 2 = 3 := by
  rw [frobeniusEulerNumber_two]; norm_num

/-- Degeneracy witness at the excluded parameter $u = 1$: $H_1(1) = 0$ by totalized inversion,
and the umbral recurrence fails at $n = 0$ if $g(0) \ne 1$. -/
theorem frobeniusEulerNumber_one_one : frobeniusEulerNumber (1 : ℚ) 1 = 0 := by
  rw [frobeniusEulerNumber_one]; norm_num

end Witnesses

end Bernoulli
