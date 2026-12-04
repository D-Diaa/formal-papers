module

public import Mathlib.Data.Nat.Fib.Basic
public import PaperLib.Algebra.LinearRecurrence.Minimal

import Mathlib.Tactic.LinearCombination

/-!
# $k$-Step Fibonacci Sequences, Characteristic Polynomials, and Minimal Recurrences

This module develops the algebraic and recurrence-theoretic foundations of the $k$-step Fibonacci
sequences `PaperLib.Nat.kStepFib k` ($k \in \mathbb{N}$), their characteristic polynomials
`PaperLib.Polynomial.kStepFibPoly R k`, and their homogeneous linear recurrences
`PaperLib.LinearRecurrence.kStepFibRecurrence R k`.

For $k \ge 1$, the $k$-step Fibonacci sequence $(F_n^{(k)})_{n \ge 0}$ is initialized by
$F_0^{(k)} = 1$ and $F_n^{(k)} = 2^{n-1}$ for $1 \le n \le k$, and satisfies
$F_{n+k}^{(k)} = \sum_{i=0}^{k-1} F_{n+i}^{(k)}$ for all $n \ge 0$ (including $n = 0$, where
$1 + \sum_{i=0}^{k-2} 2^i = 2^{k-1}$). For $k = 0$, $F_n^{(0)}$ is the indicator of $n = 0$.
Over any commutative ring $R$,
`(X - 1) * PaperLib.Polynomial.kStepFibPoly R k = X ^ (k + 1) - 2 * X ^ k + 1`. Over any
characteristic-zero field $K$ and for every $k \ge 1$, `PaperLib.Polynomial.kStepFibPoly K k` is
the exact minimal characteristic polynomial `LinearRecurrence.minCharPoly` of the cast sequence
$n \mapsto (F_n^{(k)} : K)$.

## Main definitions

* `PaperLib.Nat.kStepFib`: the $k$-step Fibonacci sequence $F_n^{(k)}$.
* `PaperLib.Polynomial.kStepFibPoly`: the characteristic polynomial
  $X^k - \sum_{i=0}^{k-1} X^i$ over a ring $R$.
* `PaperLib.LinearRecurrence.kStepFibRecurrence`: the canonical order-$k$ homogeneous linear
  recurrence with all coefficients equal to $1$.

## Main results

* `PaperLib.Nat.kStepFib_zero`, `PaperLib.Nat.kStepFib_of_le`, `PaperLib.Nat.kStepFib_one`,
  `PaperLib.Nat.kStepFib_add_order`, `PaperLib.Nat.kStepFib_add_order_sub`,
  `PaperLib.Nat.kStepFib_add_one_eq_two_pow_sub_one`, `PaperLib.Nat.kStepFib_pos`,
  `PaperLib.Nat.kStepFib_one_left`, `PaperLib.Nat.kStepFib_two_eq_fib`,
  `PaperLib.Nat.kStepFib_le_two_pow`: recurrence identities, positivity, small-$k$
  specializations, and $2^n$ upper bound for `PaperLib.Nat.kStepFib`.
* `PaperLib.Polynomial.kStepFibPoly_map`, `PaperLib.Polynomial.kStepFibPoly_monic`,
  `PaperLib.Polynomial.kStepFibPoly_natDegree`, `PaperLib.Polynomial.kStepFibPoly_coeff`,
  `PaperLib.Polynomial.kStepFibPoly_coeff_zero`, `PaperLib.Polynomial.kStepFibPoly_eval`,
  `PaperLib.Polynomial.X_sub_one_mul_kStepFibPoly`,
  `PaperLib.Polynomial.eval_X_sub_one_mul_kStepFibPoly`, `PaperLib.Polynomial.kStepFibPoly_two`:
  base-change compatibility, monicity, degree, coefficients, evaluation, and the $(X - 1)$
  telescoping identity.
* `PaperLib.LinearRecurrence.charPoly_kStepFibRecurrence`,
  `PaperLib.LinearRecurrence.isSolution_kStepFib`,
  `PaperLib.LinearRecurrence.minCharPoly_kStepFib`: characteristic polynomial, solution property,
  and minimality of `PaperLib.Polynomial.kStepFibPoly K k` over characteristic-zero fields.

## References

* E. P. Miles, *Generalized Fibonacci Numbers and Associated Matrices*, Amer. Math. Monthly 67
  (1960), 745–752, doi:10.1080/00029890.1960.11989593.
* I. Flores, *Direct Calculation of $k$-Generalized Fibonacci Numbers*, Fibonacci Quart. 5 (1967),
  259–266, doi:10.1080/00150517.1967.12431301.
* D. Kalman, *Generalized Fibonacci Numbers by Matrix Methods*, Fibonacci Quart. 20 (1982),
  73–76, doi:10.1080/00150517.1982.12430034.
* D. A. Wolfram, *Solving Generalized Fibonacci Recurrences*, Fibonacci Quart. 36 (1998),
  129–145, doi:10.1080/00150517.1998.12428948.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  doi:10.1002/9781118033067.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs 104, AMS, 2003, doi:10.1090/surv/104.
-/

public section

/-! ### $k$-step Fibonacci natural number sequences -/

namespace PaperLib.Nat

/-- The `k`-step Fibonacci sequence `F_n^(k)`: for `k = 0`, the indicator of `n = 0`; for
`k ≥ 1`, initialized by `1` at `n ≤ 1` and `2 ^ (n - 1)` for `1 < n ≤ k`, and satisfying
`F_n^(k) = ∑ i : Fin k, F_(n - k + i)^(k)` for `k < n`. -/
@[expose]
def kStepFib (k : ℕ) : ℕ → ℕ
  | n =>
    if k = 0 then
      if n = 0 then 1 else 0
    else if n ≤ 1 then 1
    else if n ≤ k then 2 ^ (n - 1)
    else ∑ i : Fin k, kStepFib k (n - k + i)
termination_by n => n
decreasing_by
  have hi : (i : ℕ) < k := i.isLt
  omega

/-- Unfolding equation for `PaperLib.Nat.kStepFib`. -/
theorem kStepFib_def (k n : ℕ) :
    kStepFib k n =
      if k = 0 then (if n = 0 then 1 else 0)
      else if n ≤ 1 then 1
      else if n ≤ k then 2 ^ (n - 1)
      else ∑ i : Fin k, kStepFib k (n - k + i) := by
  rw [kStepFib]

/-- At `n = 0`, `PaperLib.Nat.kStepFib k 0 = 1` for every `k : ℕ`. -/
@[simp, grind =]
theorem kStepFib_zero (k : ℕ) : kStepFib k 0 = 1 := by
  by_cases hk : k = 0 <;> simp [kStepFib_def, hk]

/-- For `1 ≤ k` and `1 ≤ n ≤ k`, `PaperLib.Nat.kStepFib k n = 2 ^ (n - 1)`. -/
theorem kStepFib_of_le {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    kStepFib k n = 2 ^ (n - 1) := by
  rw [kStepFib_def]
  have hk0 : k ≠ 0 := by omega
  rw [ite_eq_right hk0]
  split_ifs with hn
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    simp
  · rfl

/-- For `1 ≤ k`, `PaperLib.Nat.kStepFib k 1 = 1`. -/
@[simp]
theorem kStepFib_one {k : ℕ} (hk : 1 ≤ k) : kStepFib k 1 = 1 := by
  simpa using kStepFib_of_le hk le_rfl hk

private lemma one_add_sum_two_pow (m : ℕ) :
    1 + ∑ i : Fin m, 2 ^ (i : ℕ) = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← add_assoc, ih, pow_succ']
    ring

/-- For `1 ≤ k`, `PaperLib.Nat.kStepFib k` satisfies the `k`-step Fibonacci recurrence from every
index `n : ℕ`. -/
theorem kStepFib_add_order {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kStepFib k (n + k) = ∑ i : Fin k, kStepFib k (n + i) := by
  rcases n with _ | n
  · obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [zero_add, kStepFib_of_le hk hk le_rfl, _root_.Nat.succ_sub_one, Fin.sum_univ_succ]
    simp only [zero_add, Fin.val_zero, kStepFib_zero, Fin.val_succ]
    have hterms : ∑ i : Fin m, kStepFib (m + 1) ((i : ℕ) + 1) = ∑ i : Fin m, 2 ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
      have hik : (i : ℕ) + 1 ≤ m + 1 := by omega
      rw [kStepFib_of_le hk hi1 hik, _root_.Nat.add_sub_cancel]
    rw [hterms, one_add_sum_two_pow m]
  · rw [kStepFib_def]
    have hk0 : k ≠ 0 := by omega
    have hn1 : ¬ (n + 1 + k ≤ 1) := by omega
    have hnk : ¬ (n + 1 + k ≤ k) := by omega
    rw [ite_eq_right hk0, ite_eq_right hn1, ite_eq_right hnk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.Nat.add_sub_cancel]

/-- Subtraction-indexed form of the `k`-step Fibonacci recurrence for `1 ≤ k` and `k ≤ n`. -/
theorem kStepFib_add_order_sub {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    kStepFib k n = ∑ i : Fin k, kStepFib k (n - k + i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, (_root_.Nat.sub_add_cancel hn).symm⟩
  simpa only [_root_.Nat.add_sub_cancel] using kStepFib_add_order hk m

/-- For `1 ≤ k`, `PaperLib.Nat.kStepFib k (k + 1) = 2 ^ k - 1`. -/
theorem kStepFib_add_one_eq_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    kStepFib k (k + 1) = 2 ^ k - 1 := by
  rw [add_comm k 1, kStepFib_add_order hk 1]
  have hterms : ∑ i : Fin k, kStepFib k (1 + (i : ℕ)) = ∑ i : Fin k, 2 ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : 1 ≤ 1 + (i : ℕ) := by omega
    have hik : 1 + (i : ℕ) ≤ k := by omega
    rw [kStepFib_of_le hk hi1 hik, _root_.Nat.add_sub_cancel_left]
  rw [hterms]
  have hpow := one_add_sum_two_pow k
  omega

/-- For `1 ≤ k`, `PaperLib.Nat.kStepFib k n` is strictly positive for all `n : ℕ`. -/
theorem kStepFib_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 < kStepFib k n := by
  induction n using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn1
    · rcases _root_.Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp
      · simp [hk]
    · rcases le_or_gt n k with hnk | hnk
      · rw [kStepFib_of_le hk hn1.le hnk]
        exact pow_pos (by omega) _
      · rw [kStepFib_add_order_sub hk hnk.le]
        have hlt : n - k + 0 < n := by omega
        have h0 : 0 < kStepFib k (n - k + (⟨0, hk⟩ : Fin k)) := ih _ hlt
        exact lt_of_lt_of_le h0
          (Finset.single_le_sum (f := fun i : Fin k ↦ kStepFib k (n - k + i))
            (fun _ _ ↦ _root_.Nat.zero_le _) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))

/-- The `1`-step Fibonacci sequence is identically `1`. -/
theorem kStepFib_one_left (n : ℕ) : kStepFib 1 n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [kStepFib_add_order le_rfl n, Fin.sum_univ_one]
    simpa using ih

/-- The `2`-step Fibonacci sequence equals the shifted standard Fibonacci sequence
`Nat.fib (n + 1)`. -/
theorem kStepFib_two_eq_fib (n : ℕ) : kStepFib 2 n = _root_.Nat.fib (n + 1) := by
  induction n using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [kStepFib_add_order (by omega : 1 ≤ 2) n, Fin.sum_univ_two]
      simp only [Fin.val_zero, add_zero, Fin.val_one]
      rw [ih n (by omega), ih (n + 1) (by omega), ← _root_.Nat.fib_add_two]

/-- For `1 ≤ k`, `PaperLib.Nat.kStepFib k n ≤ 2 ^ n` for all `n : ℕ`. -/
theorem kStepFib_le_two_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : kStepFib k n ≤ 2 ^ n := by
  induction n using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn1
    · rcases _root_.Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · simp
      · simp [hk]
    · rcases le_or_gt n k with hnk | hnk
      · rw [kStepFib_of_le hk hn1.le hnk]
        exact _root_.Nat.pow_le_pow_right (by omega) (_root_.Nat.sub_le n 1)
      · rw [kStepFib_add_order_sub hk hnk.le]
        calc
          ∑ i : Fin k, kStepFib k (n - k + i)
              ≤ ∑ i : Fin k, 2 ^ (n - k + (i : ℕ)) := by
                refine Finset.sum_le_sum fun i _ ↦ ih _ ?_
                have hi : (i : ℕ) < k := i.isLt
                omega
          _ = 2 ^ (n - k) * ∑ i : Fin k, 2 ^ (i : ℕ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ pow_add 2 (n - k) i
          _ ≤ 2 ^ (n - k) * 2 ^ k := by
                have hpow : ∑ i : Fin k, 2 ^ (i : ℕ) ≤ 2 ^ k := by
                  have h := one_add_sum_two_pow k
                  omega
                exact _root_.Nat.mul_le_mul_left (2 ^ (n - k)) hpow
          _ = 2 ^ n := by
                rw [← pow_add, _root_.Nat.sub_add_cancel hnk.le]

end PaperLib.Nat

/-! ### Characteristic polynomials of $k$-step Fibonacci sequences -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The `k`-step Fibonacci characteristic polynomial `X ^ k - ∑ i : Fin k, X ^ i` over a
ring `R`. -/
@[expose]
noncomputable def kStepFibPoly (R : Type*) [Ring R] (k : ℕ) : R[X] :=
  X ^ k - ∑ i : Fin k, X ^ (i : ℕ)

/-- Explicit formula for `PaperLib.Polynomial.kStepFibPoly`. -/
theorem kStepFibPoly_def (R : Type*) [Ring R] (k : ℕ) :
    kStepFibPoly R k = X ^ k - ∑ i : Fin k, X ^ (i : ℕ) :=
  rfl

/-- Mapping coefficients along a ring homomorphism preserves `PaperLib.Polynomial.kStepFibPoly`. -/
@[simp]
theorem kStepFibPoly_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : ℕ) :
    (kStepFibPoly R k).map f = kStepFibPoly S k := by
  simp only [kStepFibPoly_def, _root_.Polynomial.map_sub, _root_.Polynomial.map_pow,
    _root_.Polynomial.map_X, _root_.Polynomial.map_sum]

private lemma degree_sum_X_pow_lt {R : Type*} [Ring R] [Nontrivial R] (k : ℕ) :
    (∑ i : Fin k, (X ^ (i : ℕ) : R[X])).degree < (X ^ k : R[X]).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le Finset.univ fun i : Fin k ↦ (X ^ (i : ℕ) : R[X])).trans_lt ?_
  rw [Finset.sup_lt_iff]
  · intro i _
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr i.isLt
  · exact WithBot.bot_lt_coe k

/-- `PaperLib.Polynomial.kStepFibPoly R k` is monic over any ring `R`. -/
theorem kStepFibPoly_monic {R : Type*} [Ring R] (k : ℕ) :
    (kStepFibPoly R k).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Monic, Subsingleton.elim ((kStepFibPoly R k).leadingCoeff) 1]
  · rw [kStepFibPoly_def]
    exact (monic_X_pow k).sub_of_left (degree_sum_X_pow_lt k)

/-- `PaperLib.Polynomial.kStepFibPoly R k` has `natDegree` equal to `k` over any nontrivial
ring `R`. -/
theorem kStepFibPoly_natDegree {R : Type*} [Ring R] [Nontrivial R] (k : ℕ) :
    (kStepFibPoly R k).natDegree = k := by
  have hdeg : (kStepFibPoly R k).degree = (k : WithBot ℕ) := by
    rw [kStepFibPoly_def, degree_sub_eq_left_of_degree_lt (degree_sum_X_pow_lt k), degree_X_pow]
  exact natDegree_eq_of_degree_eq_some hdeg

/-- Coefficient formula for `PaperLib.Polynomial.kStepFibPoly R k`: `-1` in degrees `< k`, `1` in
degree `k`, and `0` in degrees `> k`. -/
theorem kStepFibPoly_coeff {R : Type*} [Ring R] (k m : ℕ) :
    (kStepFibPoly R k).coeff m = if m < k then -1 else if m = k then 1 else 0 := by
  rw [kStepFibPoly_def, coeff_sub, coeff_X_pow, finsetSum_coeff]
  have hsum : ∑ i : Fin k, (X ^ (i : ℕ) : R[X]).coeff m = if m < k then 1 else 0 := by
    simp only [coeff_X_pow]
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro i _ hne
        rw [ite_eq_right]
        exact fun hval ↦ hne (Fin.ext hval.symm)
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ite_eq_right]
      exact fun hval ↦ hm (hval ▸ i.isLt)
  rw [hsum]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

/-- For `1 ≤ k`, the constant coefficient of `PaperLib.Polynomial.kStepFibPoly R k` is `-1`. -/
theorem kStepFibPoly_coeff_zero {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    (kStepFibPoly R k).coeff 0 = -1 := by
  rw [kStepFibPoly_coeff, ite_eq_left (by omega : 0 < k)]

/-- Evaluation formula for `PaperLib.Polynomial.kStepFibPoly R k` at any `x : R`. -/
theorem kStepFibPoly_eval {R : Type*} [Ring R] (k : ℕ) (x : R) :
    (kStepFibPoly R k).eval x = x ^ k - ∑ i : Fin k, x ^ (i : ℕ) := by
  simp only [kStepFibPoly_def, eval_sub, eval_X_pow, eval_finsetSum]

/-- Fundamental telescoping identity
`(X - 1) * PaperLib.Polynomial.kStepFibPoly R k = X ^ (k + 1) - 2 * X ^ k + 1` over any
commutative ring `R`. -/
theorem X_sub_one_mul_kStepFibPoly {R : Type*} [CommRing R] (k : ℕ) :
    (X - 1) * kStepFibPoly R k = X ^ (k + 1) - 2 * X ^ k + 1 := by
  have hsum : (X - 1 : R[X]) * ∑ i : Fin k, X ^ (i : ℕ) = X ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  rw [kStepFibPoly_def, mul_sub, hsum]
  ring

/-- Scalar evaluation of
`(X - 1) * PaperLib.Polynomial.kStepFibPoly R k = X ^ (k + 1) - 2 * X ^ k + 1`. -/
theorem eval_X_sub_one_mul_kStepFibPoly {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (x - 1) * (kStepFibPoly R k).eval x = x ^ (k + 1) - 2 * x ^ k + 1 := by
  have h := congrArg (eval x) (X_sub_one_mul_kStepFibPoly (R := R) k)
  simpa [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one] using h

/-- For `k = 2`, `PaperLib.Polynomial.kStepFibPoly R 2` is the classical Fibonacci polynomial
`X ^ 2 - X - 1`. -/
theorem kStepFibPoly_two {R : Type*} [Ring R] :
    kStepFibPoly R 2 = X ^ 2 - X - 1 := by
  rw [kStepFibPoly_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
  rw [add_comm 1 X, sub_add_eq_sub_sub]

end PaperLib.Polynomial

/-! ### Homogeneous linear recurrence and minimality -/

namespace PaperLib.LinearRecurrence

open _root_.LinearRecurrence _root_.Polynomial

/-- The order-`k` homogeneous linear recurrence `u (n + k) = ∑ i : Fin k, u (n + i)` over a
commutative semiring `R`. -/
@[expose]
def kStepFibRecurrence (R : Type*) [CommSemiring R] (k : ℕ) : _root_.LinearRecurrence R :=
  ⟨k, fun _ ↦ 1⟩

/-- Explicit constructor formula for `PaperLib.LinearRecurrence.kStepFibRecurrence`. -/
theorem kStepFibRecurrence_def (R : Type*) [CommSemiring R] (k : ℕ) :
    kStepFibRecurrence R k = ⟨k, fun _ ↦ 1⟩ :=
  rfl

/-- The order of `PaperLib.LinearRecurrence.kStepFibRecurrence R k` is `k`. -/
@[simp, grind =]
theorem kStepFibRecurrence_order {R : Type*} [CommSemiring R] (k : ℕ) :
    (kStepFibRecurrence R k).order = k :=
  rfl

/-- All recurrence coefficients of `PaperLib.LinearRecurrence.kStepFibRecurrence R k` equal `1`. -/
@[simp, grind =]
theorem kStepFibRecurrence_coeffs {R : Type*} [CommSemiring R] (k : ℕ)
    (i : Fin (kStepFibRecurrence R k).order) :
    (kStepFibRecurrence R k).coeffs i = 1 :=
  rfl

/-- The characteristic polynomial of `PaperLib.LinearRecurrence.kStepFibRecurrence R k` is
`PaperLib.Polynomial.kStepFibPoly R k`. -/
@[simp]
theorem charPoly_kStepFibRecurrence {R : Type*} [CommRing R] (k : ℕ) :
    (kStepFibRecurrence R k).charPoly = PaperLib.Polynomial.kStepFibPoly R k := by
  rw [_root_.LinearRecurrence.charPoly, PaperLib.Polynomial.kStepFibPoly_def]
  simp only [← _root_.Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kStepFibRecurrence_coeffs k i, map_one, one_mul]

/-- For `1 ≤ k`, the `k`-step Fibonacci sequence cast to any commutative ring `R` solves
`PaperLib.LinearRecurrence.kStepFibRecurrence R k`. -/
theorem isSolution_kStepFib {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (kStepFibRecurrence R k).IsSolution (fun n ↦ (PaperLib.Nat.kStepFib k n : R)) := by
  intro n
  change (PaperLib.Nat.kStepFib k (n + k) : R) =
    ∑ i : Fin k, (1 : R) * (PaperLib.Nat.kStepFib k (n + i) : R)
  simp only [one_mul, ← Nat.cast_sum]
  exact congrArg Nat.cast (PaperLib.Nat.kStepFib_add_order hk n)

private lemma aeval_funLeft_apply {K : Type*} [Field K] (Q : K[X]) (u : ℕ → K) (m : ℕ) :
    aeval (LinearMap.funLeft K K Nat.succ) Q u m =
      ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * u (m + j) := by
  conv_lhs => rw [Q.as_sum_range]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.smul_apply, funLeft_succ_pow_apply, Pi.smul_apply, smul_eq_mul]

/-- For `1 ≤ k`, the minimal characteristic polynomial of the `k`-step Fibonacci sequence over a
characteristic-zero field `K` is `PaperLib.Polynomial.kStepFibPoly K k`. -/
theorem minCharPoly_kStepFib {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) :
    minCharPoly (fun n : ℕ ↦ (PaperLib.Nat.kStepFib k n : K)) =
      PaperLib.Polynomial.kStepFibPoly K k := by
  let u : ℕ → K := fun n ↦ (PaperLib.Nat.kStepFib k n : K)
  change minCharPoly u = PaperLib.Polynomial.kStepFibPoly K k
  have hsol : (kStepFibRecurrence K k).IsSolution u := isSolution_kStepFib hk
  have hQ_monic : (minCharPoly u).Monic := monic_minCharPoly hsol.isCFinite
  have hP_monic : (PaperLib.Polynomial.kStepFibPoly K k).Monic :=
    PaperLib.Polynomial.kStepFibPoly_monic k
  have hdvd : minCharPoly u ∣ PaperLib.Polynomial.kStepFibPoly K k := by
    rw [← charPoly_kStepFibRecurrence (R := K) k, minCharPoly_dvd_charPoly_iff]
    exact hsol
  refine (_root_.Polynomial.eq_of_monic_of_dvd_of_natDegree_le hQ_monic hP_monic hdvd ?_).symm
  rw [PaperLib.Polynomial.kStepFibPoly_natDegree k]
  by_contra! hlt
  set Q := minCharPoly u
  set d := Q.natDegree
  have hQ_ann : ∀ m : ℕ, ∑ j ∈ Finset.range (d + 1), Q.coeff j * u (m + j) = 0 := by
    intro m
    rw [← aeval_funLeft_apply Q u m]
    have hmem : Q ∈ annihilatorIdeal u := minCharPoly_dvd_iff_mem_annihilatorIdeal.mp dvd_rfl
    rw [mem_annihilatorIdeal_iff] at hmem
    rw [hmem, Pi.zero_apply]
  have hm1 : ∑ j ∈ Finset.range (d + 1), Q.coeff j * (2 : K) ^ j = 0 := by
    have h1 := hQ_ann 1
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm.trans h1
    have hj_lt : j < d + 1 := Finset.mem_range.mp hj
    have hj1 : 1 ≤ 1 + j := by omega
    have hjk : 1 + j ≤ k := by omega
    simp only [u, PaperLib.Nat.kStepFib_of_le hk hj1 hjk, Nat.add_sub_cancel_left, Nat.cast_pow,
      Nat.cast_ofNat]
  have hmk : ∑ j ∈ Finset.range (d + 1), Q.coeff j * u (k + 1 - d + j) = 0 := hQ_ann (k + 1 - d)
  rw [Finset.sum_range_succ] at hmk hm1
  have hprefix : ∑ j ∈ Finset.range d, Q.coeff j * u (k + 1 - d + j) =
      (2 : K) ^ (k - d) * ∑ j ∈ Finset.range d, Q.coeff j * (2 : K) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < d := Finset.mem_range.mp hj
    have hlo : 1 ≤ k + 1 - d + j := by omega
    have hhi : k + 1 - d + j ≤ k := by omega
    have hexp : k + 1 - d + j - 1 = k - d + j := by omega
    simp only [u, PaperLib.Nat.kStepFib_of_le hk hlo hhi, hexp, pow_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  have hlast : Q.coeff d * u (k + 1 - d + d) = (2 : K) ^ (k - d) * (2 : K) ^ d - 1 := by
    have hidx : k + 1 - d + d = k + 1 := by omega
    have hlead : Q.coeff d = 1 := hQ_monic.coeff_natDegree
    have hpow_split : (2 : K) ^ k = (2 : K) ^ (k - d) * (2 : K) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    simp only [u, hidx, hlead, one_mul, PaperLib.Nat.kStepFib_add_one_eq_two_pow_sub_one hk,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow_split]
  rw [hprefix, hlast] at hmk
  have hcomb : (2 : K) ^ (k - d) *
      (∑ j ∈ Finset.range d, Q.coeff j * (2 : K) ^ j + Q.coeff d * (2 : K) ^ d) - 1 = 0 := by
    have hlead : Q.coeff d = 1 := hQ_monic.coeff_natDegree
    rw [hlead, one_mul]
    linear_combination hmk
  rw [hm1, mul_zero, zero_sub] at hcomb
  exact neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0) hcomb

end PaperLib.LinearRecurrence
