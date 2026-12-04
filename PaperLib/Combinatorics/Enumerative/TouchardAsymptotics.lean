module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-Asymptotic Saddle-Point Bounds and Root Asymptotics of Touchard Polynomials

This module develops positivity, monotonicity, sharp non-asymptotic upper and lower bounds, and the
exact root asymptotics of the Touchard (single-variable exponential Bell) polynomials
$T_n(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ for real parameters $x > 0$, under
standard Lean axioms.

Combining the twelvefold-way Stirling inequalities
$\frac{k^n}{k!} - \frac{(k - 1)^n}{(k - 1)!} \le \genfrac{\{}{\}}{0pt}{}{n}{k} \le \frac{k^n}{k!}$
with an elementary saddle-point bound on $k^n u^{-k}$ at $u = n / \log n$ and a single-term lower
bound at $k_n = \lfloor n / \log n \rfloor$ yields the Kouider--Ou / de Bruijn--Lovász root
asymptotic equivalence
$$T_n(x)^{1 / n} \sim \frac{n}{e \log n} \qquad (n \to \infty)$$
for every fixed real parameter $x > 0$ (recovering in particular the classical Bell-number root
asymptotics $B_n^{1 / n} \sim n / (e \log n)$ at $x = 1$).

## Main declarations

- `Combinatorics.touchardBellPoly_succ_eq_sum_Icc`, `Combinatorics.touchardBellPoly_eq_sum_Icc`,
  `Combinatorics.touchardBellPoly_zero_right`, `Combinatorics.touchardBellPoly_one_left`,
  `Combinatorics.touchardBellPoly_two_left`, `Combinatorics.touchardBellPoly_three_left`,
  `Combinatorics.touchardBellPoly_nonneg`, `Combinatorics.touchardBellPoly_pos`,
  `Combinatorics.touchardBellPoly_mono_right`: positive-index summation, small-degree formulas,
  nonnegativity, strict positivity, and monotonicity on ordered semirings.
- `Combinatorics.mul_log_sub_mul_log_le_mul_log_div`,
  `Combinatorics.pow_mul_inv_pow_le_div_exp_log_pow`,
  `Combinatorics.pow_div_pow_le_div_exp_log_pow`,
  `Combinatorics.touchardBellPoly_le_div_exp_log_pow_mul_exp`,
  `Combinatorics.touchardBellPoly_rpow_inv_le`,
  `Combinatorics.touchardBellPoly_rpow_inv_le_at_div_log`: non-asymptotic saddle-point upper bounds
  for $n \log k - k \log u$, $k^n u^{-k}$, $T_n(x)$, and $T_n(x)^{1 / n}$, together with the
  $u = n / \log n$ specialization valid for all $n \ge 2$ and $x \ge 0$.
- `Combinatorics.factorial_le_exp_mul_pow_div_exp`,
  `Combinatorics.pow_div_factorial_sub_mul_le_touchardBellPoly`: elementary factorial upper bound
  $k! \le e k^{k + 1} / e^k$ ($k \ge 1$) and single-term Touchard lower bound.
- `Combinatorics.tendsto_touchardBellPoly_rpow_inv_div`,
  `Combinatorics.isEquivalent_touchardBellPoly_rpow_inv`,
  `Combinatorics.exists_touchardBellPoly_asymptotics_witness`: root ratio limit
  $T_n(x)^{1 / n} / (n / (e \log n)) \to 1$, asymptotic equivalence
  $T_n(x)^{1 / n} \sim n / (e \log n)$ for $x > 0$, and concrete sharpness/non-vacuity witnesses.
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Combinatorics

/-! ### Positive-index summation, basic evaluations, positivity, and monotonicity -/

section BasicAndOrder

/-- For every $n \in \mathbb{N}$ and $x$ in a semiring $R$, the $k = 0$ term of $T_{n + 1}(x)$
vanishes and $T_{n + 1}(x) = \sum_{k=1}^{n+1} \genfrac{\{}{\}}{0pt}{}{n + 1}{k} x^k$. -/
theorem touchardBellPoly_succ_eq_sum_Icc {R : Type*} [Semiring R] (n : ℕ) (x : R) :
    touchardBellPoly (n + 1) x =
      ∑ k ∈ Finset.Icc 1 (n + 1), (Nat.stirlingSecond (n + 1) k : R) * x ^ k := by
  rw [touchardBellPoly_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n + 1)),
    Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, zero_add,
    show Finset.Ico 1 (n + 1 + 1) = Finset.Icc 1 (n + 1) by ext; simp]

/-- For $n \ge 1$ and $x$ in a semiring $R$, the Touchard polynomial restricts to $1 \le k \le n$:
$T_n(x) = \sum_{k=1}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$. -/
theorem touchardBellPoly_eq_sum_Icc {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) (x : R) :
    touchardBellPoly n x = ∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : R) * x ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact touchardBellPoly_succ_eq_sum_Icc m x

/-- At $x = 0$, every positive-degree Touchard polynomial $T_{n + 1}(0)$ vanishes. -/
@[simp, grind =]
theorem touchardBellPoly_zero_right {R : Type*} [Semiring R] (n : ℕ) :
    touchardBellPoly (n + 1) (0 : R) = 0 := by
  rw [touchardBellPoly_succ_eq_sum_Icc]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [zero_pow hk0, mul_zero]

/-- Degree-$1$ evaluation $T_1(x) = x$ over any semiring $R$. -/
@[simp, grind =]
theorem touchardBellPoly_one_left {R : Type*} [Semiring R] (x : R) :
    touchardBellPoly 1 x = x := by
  rw [touchardBellPoly_succ_eq_sum_Icc, Finset.Icc_self, Finset.sum_singleton,
    Nat.stirlingSecond_self, Nat.cast_one, one_mul, pow_one]

/-- Degree-$2$ evaluation $T_2(x) = x + x^2$ over any semiring $R$. -/
theorem touchardBellPoly_two_left {R : Type*} [Semiring R] (x : R) :
    touchardBellPoly 2 x = x + x ^ 2 := by
  rw [touchardBellPoly_succ_eq_sum_Icc, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), Nat.stirlingSecond_one_right, Nat.stirlingSecond_self,
    Nat.cast_one, one_mul, one_mul, pow_one]

/-- Degree-$3$ evaluation $T_3(x) = x + 3 x^2 + x^3$ over any semiring $R$. -/
theorem touchardBellPoly_three_left {R : Type*} [Semiring R] (x : R) :
    touchardBellPoly 3 x = x + 3 * x ^ 2 + x ^ 3 := by
  have h32 : Nat.stirlingSecond 3 2 = 3 := by decide
  rw [touchardBellPoly_succ_eq_sum_Icc, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Nat.stirlingSecond_one_right, h32,
    Nat.stirlingSecond_self, Nat.cast_one, Nat.cast_ofNat, one_mul, one_mul, pow_one, ← add_assoc]

/-- Nonnegativity of Touchard polynomials on an ordered semiring: $0 \le x$ implies
$0 \le T_n(x)$ for all $n \in \mathbb{N}$. -/
theorem touchardBellPoly_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n : ℕ) {x : R} (hx : 0 ≤ x) : 0 ≤ touchardBellPoly n x := by
  rw [touchardBellPoly_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx k)

/-- Strict positivity of Touchard polynomials on a strictly ordered semiring: $0 < x$ implies
$0 < T_n(x)$ for all $n \in \mathbb{N}$. -/
theorem touchardBellPoly_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (n : ℕ) {x : R} (hx : 0 < x) : 0 < touchardBellPoly n x := by
  cases n with
  | zero => rw [touchardBellPoly_zero]; exact zero_lt_one
  | succ m =>
    rw [touchardBellPoly_succ_eq_sum_Icc]
    have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩
    have hterm : 0 < (Nat.stirlingSecond (m + 1) (m + 1) : R) * x ^ (m + 1) := by
      rw [Nat.stirlingSecond_self, Nat.cast_one, one_mul]
      exact pow_pos hx (m + 1)
    exact hterm.trans_le
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le k)) hmem)

/-- Monotonicity of Touchard polynomials on $[0, \infty)$ in an ordered semiring: if
$0 \le x \le y$, then $T_n(x) \le T_n(y)$ for all $n \in \mathbb{N}$. -/
theorem touchardBellPoly_mono_right {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n : ℕ) {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) :
    touchardBellPoly n x ≤ touchardBellPoly n y := by
  rw [touchardBellPoly_def, touchardBellPoly_def]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (Nat.cast_nonneg _)

end BasicAndOrder

/-! ### Sharp non-asymptotic saddle-point upper bounds -/

section SaddlePointUpperBound

/-- Logarithmic saddle-point inequality: for $n \ge 1$, $k \ge 1$, and $u > 1$, applying
$\log y \le y - 1$ at $y = k \log u / n > 0$ gives
$n \log k - k \log u \le n \log (n / (e \log u))$. -/
theorem mul_log_sub_mul_log_le_mul_log_div {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {u : ℝ}
    (hu : 1 < u) :
    (n : ℝ) * Real.log k - (k : ℝ) * Real.log u ≤
      (n : ℝ) * Real.log ((n : ℝ) / (Real.exp 1 * Real.log u)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlogu : 0 < Real.log u := Real.log_pos hu
  have hy : 0 < (k : ℝ) * Real.log u / (n : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hy
  have hExpandL : Real.log ((k : ℝ) * Real.log u / (n : ℝ)) =
      Real.log k + Real.log (Real.log u) - Real.log n := by
    rw [Real.log_div (by positivity) hn0.ne', Real.log_mul hk0.ne' hlogu.ne']
  have hExpandR : Real.log ((n : ℝ) / (Real.exp 1 * Real.log u)) =
      Real.log n - 1 - Real.log (Real.log u) := by
    rw [Real.log_div hn0.ne' (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' hlogu.ne', Real.log_exp]
    ring
  rw [hExpandL] at hlog
  rw [hExpandR]
  have hmul := mul_le_mul_of_nonneg_left hlog hn0.le
  have hcancel : (n : ℝ) * ((k : ℝ) * Real.log u / (n : ℝ) - 1) =
      (k : ℝ) * Real.log u - (n : ℝ) := by field_simp
  rw [hcancel] at hmul
  linarith

/-- Elementary saddle-point bound in quotient form: for $n \ge 1$, every $k \in \mathbb{N}$, and
every real $u > 1$, one has $k^n / u^k \le (n / (e \log u))^n$. -/
theorem pow_div_pow_le_div_exp_log_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {u : ℝ} (hu : 1 < u) :
    (k : ℝ) ^ n / u ^ k ≤ ((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, zero_pow (by omega : n ≠ 0), zero_div]
    have hlogu : 0 < Real.log u := Real.log_pos hu
    positivity
  · have hu0 : 0 < u := by linarith
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlogu : 0 < Real.log u := Real.log_pos hu
    have hexp := Real.exp_le_exp.mpr (mul_log_sub_mul_log_le_mul_log_div hn hk hu)
    have hL : Real.exp ((n : ℝ) * Real.log k - (k : ℝ) * Real.log u) = (k : ℝ) ^ n / u ^ k := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hk0, Real.exp_nat_mul, Real.exp_log hu0]
    have hR : Real.exp ((n : ℝ) * Real.log ((n : ℝ) / (Real.exp 1 * Real.log u))) =
        ((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rwa [hL, hR] at hexp

/-- Saddle-point bound in real-power form: for $n \ge 1$, every $k \in \mathbb{N}$, and $u > 1$,
one has $k^n u^{-k} \le (n / (e \log u))^n$. -/
theorem pow_mul_inv_pow_le_div_exp_log_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {u : ℝ} (hu : 1 < u) :
    (k : ℝ) ^ n * u ^ (-(k : ℝ)) ≤ ((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n := by
  have hu0 : 0 ≤ u := by linarith
  rw [Real.rpow_neg hu0, Real.rpow_natCast, ← div_eq_mul_inv]
  exact pow_div_pow_le_div_exp_log_pow hn k hu

/-- Sharp non-asymptotic saddle-point upper bound for Touchard polynomials: for every $n \ge 1$,
$x \ge 0$, and $u > 1$,
$$T_n(x) \le \left(\frac{n}{e \log u}\right)^n e^{x u}.$$ -/
theorem touchardBellPoly_le_div_exp_log_pow_mul_exp {n : ℕ} (hn : 1 ≤ n) {x u : ℝ} (hx : 0 ≤ x)
    (hu : 1 < u) :
    touchardBellPoly n x ≤ ((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n * Real.exp (x * u) := by
  have hu0 : 0 < u := by linarith
  have hlogu : 0 < Real.log u := Real.log_pos hu
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [touchardBellPoly_eq_sum_Icc hn x]
  calc
    ∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : ℝ) * x ^ k
      ≤ ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ n / (k.factorial : ℝ)) * x ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (Nat.stirlingSecond_le_pow_div_factorial n k)
          (pow_nonneg hx k)
    _ = ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ n / u ^ k) * ((x * u) ^ k / (k.factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have huk : u ^ k ≠ 0 := (pow_pos hu0 k).ne'
        have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        rw [mul_pow]
        field_simp
    _ ≤ ∑ k ∈ Finset.Icc 1 n,
          ((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n * ((x * u) ^ k / (k.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (pow_div_pow_le_div_exp_log_pow hn k hu) (by positivity)
    _ = ((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n *
          ∑ k ∈ Finset.Icc 1 n, (x * u) ^ k / (k.factorial : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n *
          ∑ k ∈ Finset.range (n + 1), (x * u) ^ k / (k.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ by positivity
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    _ ≤ ((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n * Real.exp (x * u) := by
        exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (n + 1))
          (by positivity)

/-- Non-asymptotic $n$-th root upper bound for Touchard polynomials: for every $n \ge 1$,
$x \ge 0$, and $u > 1$,
$$T_n(x)^{1 / n} \le \frac{n}{e \log u} \exp\!\left(\frac{x u}{n}\right).$$ -/
theorem touchardBellPoly_rpow_inv_le {n : ℕ} (hn : 1 ≤ n) {x u : ℝ} (hx : 0 ≤ x) (hu : 1 < u) :
    (touchardBellPoly n x) ^ (1 / (n : ℝ)) ≤
      ((n : ℝ) / (Real.exp 1 * Real.log u)) * Real.exp (x * u / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogu : 0 < Real.log u := Real.log_pos hu
  have hA : 0 < (n : ℝ) / (Real.exp 1 * Real.log u) := by positivity
  have hbase : 0 ≤ touchardBellPoly n x := touchardBellPoly_nonneg n hx
  calc
    (touchardBellPoly n x) ^ (1 / (n : ℝ))
      ≤ (((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n * Real.exp (x * u)) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow hbase (touchardBellPoly_le_div_exp_log_pow_mul_exp hn hx hu)
          (by positivity)
    _ = (((n : ℝ) / (Real.exp 1 * Real.log u)) ^ n) ^ (1 / (n : ℝ)) *
          (Real.exp (x * u)) ^ (1 / (n : ℝ)) :=
        Real.mul_rpow (pow_nonneg hA.le n) (Real.exp_nonneg _)
    _ = ((n : ℝ) / (Real.exp 1 * Real.log u)) * Real.exp (x * u / (n : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast hA.le (by omega : n ≠ 0), ← Real.exp_mul,
          ← div_eq_mul_inv]

private lemma exp_one_le_div_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Real.exp 1 ≤ (n : ℝ) / Real.log n := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hle := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / Real.exp 1 by positivity)
  rw [Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp] at hle
  have hlog_le : Real.log n * Real.exp 1 ≤ (n : ℝ) :=
    (le_div_iff₀ (Real.exp_pos 1)).mp (by linarith)
  rw [le_div_iff₀ hlogn]
  linarith

/-- Concrete non-asymptotic $n$-th root upper bound at the saddle-point choice $u = n / \log n$:
for every $n \ge 2$ and $x \ge 0$, one has $u = n / \log n \ge e > 1$ and
$$T_n(x)^{1 / n} \le \frac{n}{e \log (n / \log n)} \exp\!\left(\frac{x}{\log n}\right).$$ -/
theorem touchardBellPoly_rpow_inv_le_at_div_log {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (touchardBellPoly n x) ^ (1 / (n : ℝ)) ≤
      ((n : ℝ) / (Real.exp 1 * Real.log ((n : ℝ) / Real.log n))) *
        Real.exp (x / Real.log n) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hu : 1 < (n : ℝ) / Real.log n := hexp1.trans_le (exp_one_le_div_log_of_two_le hn)
  have hbound := touchardBellPoly_rpow_inv_le hn1 hx hu
  have hcancel : x * ((n : ℝ) / Real.log n) / (n : ℝ) = x / Real.log n := by field_simp
  rwa [hcancel] at hbound

end SaddlePointUpperBound

/-! ### Elementary factorial upper bound and single-term Touchard lower bound -/

section FactorialAndLowerBound

/-- Elementary non-asymptotic Stirling upper bound on factorials: for every integer $k \ge 1$,
$$k! \le \frac{e \, k^{k + 1}}{e^k}.$$ -/
theorem factorial_le_exp_mul_pow_div_exp {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) ^ (k + 1) / Real.exp 1 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let a : ℝ := ((m + 1 : ℕ) : ℝ)
    have ha0 : 0 < a := by positivity
    have ha1 : 0 < a + 1 := by positivity
    have hstep1 : a / (a + 1) ≤ Real.exp (-(1 / (a + 1))) := by
      have hsub : a / (a + 1) = 1 - 1 / (a + 1) := by field_simp; ring
      rw [hsub]
      exact Real.one_sub_le_exp_neg (1 / (a + 1))
    have hpow := pow_le_pow_left₀ (by positivity) hstep1 (m + 2)
    have hm2 : ((m + 2 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
    rw [div_pow, ← Real.exp_nat_mul, hm2,
      show (a + 1) * -(1 / (a + 1)) = -1 by field_simp, Real.exp_neg] at hpow
    have hcross : a ^ (m + 2) * Real.exp 1 ≤ (a + 1) ^ (m + 2) := by
      have hmul := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (pow_pos ha1 (m + 2))).mp hpow) (Real.exp_pos 1).le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
    rw [Nat.factorial_succ (m + 1), Nat.cast_mul, hm2]
    change (a + 1) * ((m + 1).factorial : ℝ) ≤
      Real.exp 1 * (a + 1) ^ (m + 2 + 1) / Real.exp 1 ^ (m + 2)
    calc
      (a + 1) * ((m + 1).factorial : ℝ)
        ≤ (a + 1) * (Real.exp 1 * a ^ (m + 2) / Real.exp 1 ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left ih ha1.le
      _ = Real.exp 1 * (a + 1) * (a ^ (m + 2) * Real.exp 1) / Real.exp 1 ^ (m + 2) := by
          rw [pow_succ (Real.exp 1) (m + 1)]
          have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp
      _ ≤ Real.exp 1 * (a + 1) * (a + 1) ^ (m + 2) / Real.exp 1 ^ (m + 2) := by
          gcongr
      _ = Real.exp 1 * (a + 1) ^ (m + 2 + 1) / Real.exp 1 ^ (m + 2) := by
          rw [pow_succ']
          ring

/-- Quantitative single-term lower bound for Touchard polynomials: for $1 \le k \le n$ and
$x \ge 0$,
$$\left(\frac{k^n}{k!} - \frac{(k - 1)^n}{(k - 1)!}\right) x^k \le T_n(x).$$ -/
theorem pow_div_factorial_sub_mul_le_touchardBellPoly {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : ℝ} (hx : 0 ≤ x) :
    ((k : ℝ) ^ n / (k.factorial : ℝ) - ((k : ℝ) - 1) ^ n / ((k - 1).factorial : ℝ)) * x ^ k ≤
      touchardBellPoly n x := by
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
  calc
    ((k : ℝ) ^ n / (k.factorial : ℝ) - ((k : ℝ) - 1) ^ n / ((k - 1).factorial : ℝ)) * x ^ k
      ≤ (Nat.stirlingSecond n k : ℝ) * x ^ k :=
        mul_le_mul_of_nonneg_right (Nat.pow_div_factorial_sub_le_stirlingSecond n hk)
          (pow_nonneg hx k)
    _ ≤ touchardBellPoly n x := by
        rw [touchardBellPoly_def]
        exact Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx j)) hmem

end FactorialAndLowerBound

/-! ### Kouider--Ou / de Bruijn--Lovász root asymptotics for Touchard polynomials -/

section RootAsymptotics

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at h
  linarith

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_natCast_nhds_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

private lemma tendsto_log_log_div_log_natCast_nhds_zero :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_log_natCast_atTop
  simpa [Function.comp_def] using h

private lemma tendsto_div_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hpos : 0 < (max B 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_right B 1))
  have hev1 := (tendsto_order.mp tendsto_log_div_natCast_nhds_zero).2 _ hpos
  filter_upwards [hev1, eventually_ge_atTop 2] with n hlt hn2
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have h1 : max B 1 ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have hlt' : Real.log (n : ℝ) < (max B 1)⁻¹ * (n : ℝ) := by
      rwa [div_lt_iff₀ hn0] at hlt
    have hmpos : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
    rw [le_div_iff₀ hlogn]
    have hmul := mul_lt_mul_of_pos_left hlt' hmpos
    rw [← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul] at hmul
    exact hmul.le
  exact (le_max_left B 1).trans h1

private lemma tendsto_floor_div_div_log :
    Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) /
      ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_log_div_natCast_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hq : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn0 hlogn
    have hlt : (n : ℝ) / Real.log (n : ℝ) - 1 < (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))]
    calc
      1 - Real.log (n : ℝ) / (n : ℝ)
        = ((n : ℝ) / Real.log (n : ℝ) - 1) / ((n : ℝ) / Real.log (n : ℝ)) := by
            rw [sub_div, div_self hq.ne', one_div_div]
      _ ≤ (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hlt.le hq.le
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hq : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn0 hlogn
    exact (div_le_one hq).mpr (Nat.floor_le hq.le)

private lemma tendsto_log_floor_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 + Real.log (1 / 2 : ℝ) / Real.log (n : ℝ) -
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (1 / 2 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    simpa using (tendsto_const_nhds.add h1).sub tendsto_log_log_div_log_natCast_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · have hev3 := tendsto_div_log_natCast_atTop.eventually_ge_atTop (3 : ℝ)
    filter_upwards [hev3, eventually_ge_atTop 2] with n h3 hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlt : (n : ℝ) / Real.log (n : ℝ) - 1 < (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))]
    have hhalf : (1 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) := by linarith
    have hlog_le := Real.log_le_log (by positivity) hhalf
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div hn0.ne' hlogn.ne'] at hlog_le
    calc
      1 + Real.log (1 / 2 : ℝ) / Real.log (n : ℝ) -
          Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
        = (Real.log (1 / 2 : ℝ) + (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)))) /
            Real.log (n : ℝ) := by
            have hne : Real.log (n : ℝ) ≠ 0 := hlogn.ne'
            field_simp
            ring
      _ ≤ Real.log (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hlogn.le
  · have hev3 := tendsto_div_log_natCast_atTop.eventually_ge_atTop (3 : ℝ)
    filter_upwards [hev3, eventually_ge_atTop 3] with n h3 hn3
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlogn1 : 1 ≤ Real.log (n : ℝ) :=
      one_le_log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
    have hfloor_pos : (0 : ℝ) < (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) := by
      have : (2 : ℝ) < (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))]
      linarith
    have hfloor_le : (⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
      (Nat.floor_le (by positivity)).trans (div_le_self hn0.le hlogn1)
    exact (div_le_one hlogn).mpr (Real.log_le_log hfloor_pos hfloor_le)

private lemma single_term_lower_rpow {n k : ℕ} {x : ℝ} (hn : 3 ≤ n) (hk3 : 3 ≤ k)
    (hlogn2 : 2 < Real.log (n : ℝ)) (hk_le : (k : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ))
    (hx : 0 < x) :
    (k : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) *
        Real.exp (1 - (k : ℝ) / (n : ℝ) * Real.log (k : ℝ) +
          (k : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
          Real.log (2 * Real.exp 1 * (k : ℝ)) / (n : ℝ)) ≤
      (touchardBellPoly n x) ^ (1 / (n : ℝ)) / ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hlogn0 : 0 < Real.log (n : ℝ) := by linarith
  have hk_lt_n : (k : ℝ) < (n : ℝ) := by
    calc (k : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := hk_le
      _ < (n : ℝ) / 1 := div_lt_div_of_pos_left hn0 one_pos (by linarith)
      _ = (n : ℝ) := div_one _
  have hkn : k ≤ n := (Nat.cast_lt.mp hk_lt_n).le
  -- Step 1: bound `1 - k * (1 - 1 / k) ^ n ≥ 1 / 2`
  have hbase_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk1) hk0.le
    linarith
  have hpow_exp : (1 - 1 / (k : ℝ)) ^ n ≤ (n : ℝ)⁻¹ := by
    calc
      (1 - 1 / (k : ℝ)) ^ n
        ≤ (Real.exp (-(1 / (k : ℝ)))) ^ n :=
          pow_le_pow_left₀ hbase_nonneg (Real.one_sub_le_exp_neg _) n
      _ = Real.exp (-((n : ℝ) / (k : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-Real.log (n : ℝ)) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          rw [le_div_iff₀ hk0]
          have := (le_div_iff₀ hlogn0).mp hk_le
          linarith
      _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn0]
  have hkn_half : (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n ≤ 1 / 2 := by
    calc
      (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n
        ≤ (k : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow_exp hk0.le
      _ = (k : ℝ) / (n : ℝ) := div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hk_le hn0.le
      _ = 1 / Real.log (n : ℝ) := by field_simp
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hlogn2.le
  -- Step 2: combine with `pow_div_factorial_sub_mul_le_touchardBellPoly` and factorial bound
  have hfac_eq : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  have hdiff_eq : (k : ℝ) ^ n / (k.factorial : ℝ) - ((k : ℝ) - 1) ^ n / ((k - 1).factorial : ℝ) =
      (1 - (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n) * ((k : ℝ) ^ n / (k.factorial : ℝ)) := by
    have hpred_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - 1).factorial_ne_zero
    have hsub_div : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp
    rw [hsub_div, div_pow, hfac_eq]
    field_simp
  have hT_ge1 : (1 / 2 : ℝ) * ((k : ℝ) ^ n / (k.factorial : ℝ)) * x ^ k ≤ touchardBellPoly n x := by
    calc
      (1 / 2 : ℝ) * ((k : ℝ) ^ n / (k.factorial : ℝ)) * x ^ k
        ≤ (1 - (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n) * ((k : ℝ) ^ n / (k.factorial : ℝ)) * x ^ k := by
          have h12 : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) * (1 - 1 / (k : ℝ)) ^ n := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 (by positivity))
            (by positivity)
      _ = ((k : ℝ) ^ n / (k.factorial : ℝ) - ((k : ℝ) - 1) ^ n / ((k - 1).factorial : ℝ)) *
            x ^ k := by rw [hdiff_eq]
      _ ≤ touchardBellPoly n x := pow_div_factorial_sub_mul_le_touchardBellPoly hk1 hkn hx.le
  have hfac_ub := factorial_le_exp_mul_pow_div_exp hk1
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  set B : ℝ := (2 * Real.exp 1 * (k : ℝ))⁻¹ * (k : ℝ) ^ n * (Real.exp 1 * x / (k : ℝ)) ^ k
  have hB_pos : 0 < B := by positivity
  have hB_le_T : B ≤ touchardBellPoly n x := by
    have hB_eq : B = (1 / 2 : ℝ) *
        ((k : ℝ) ^ n / (Real.exp 1 * (k : ℝ) ^ (k + 1) / Real.exp 1 ^ k)) * x ^ k := by
      simp only [B, pow_succ', div_pow, mul_pow]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hkp : (k : ℝ) ^ k ≠ 0 := (pow_pos hk0 k).ne'
      field_simp
    rw [hB_eq]
    refine le_trans ?_ hT_ge1
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_ub
  -- Step 3: take `(1 / n)`-th power and divide by `n / (e * log n)`
  have hBrpow_le : B ^ (1 / (n : ℝ)) ≤ (touchardBellPoly n x) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow hB_pos.le hB_le_T (by positivity)
  have hlogB : Real.log B = -Real.log (2 * Real.exp 1 * (k : ℝ)) + (n : ℝ) * Real.log (k : ℝ) +
      (k : ℝ) * (Real.log (Real.exp 1 * x) - Real.log (k : ℝ)) := by
    have h1 : (2 * Real.exp 1 * (k : ℝ))⁻¹ ≠ 0 := by positivity
    have h2 : (k : ℝ) ^ n ≠ 0 := by positivity
    have h3 : (Real.exp 1 * x / (k : ℝ)) ^ k ≠ 0 := by positivity
    simp only [B]
    rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Real.log_inv,
      Real.log_pow, Real.log_pow, Real.log_div (by positivity) hk0.ne']
  have hBrpow_eq : B ^ (1 / (n : ℝ)) = (k : ℝ) *
      Real.exp (-(k : ℝ) / (n : ℝ) * Real.log (k : ℝ) +
        (k : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
        Real.log (2 * Real.exp 1 * (k : ℝ)) / (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hB_pos, hlogB]
    have hexp_split : ((-Real.log (2 * Real.exp 1 * (k : ℝ)) + (n : ℝ) * Real.log (k : ℝ) +
        (k : ℝ) * (Real.log (Real.exp 1 * x) - Real.log (k : ℝ))) * (1 / (n : ℝ))) =
        Real.log (k : ℝ) + (-(k : ℝ) / (n : ℝ) * Real.log (k : ℝ) +
          (k : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
          Real.log (2 * Real.exp 1 * (k : ℝ)) / (n : ℝ)) := by
      field_simp
      ring
    rw [hexp_split, Real.exp_add, Real.exp_log hk0]
  have hden_pos : 0 < (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) := by positivity
  calc
    (k : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) *
        Real.exp (1 - (k : ℝ) / (n : ℝ) * Real.log (k : ℝ) +
          (k : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
          Real.log (2 * Real.exp 1 * (k : ℝ)) / (n : ℝ))
      = B ^ (1 / (n : ℝ)) / ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) := by
        rw [hBrpow_eq, show (1 - (k : ℝ) / (n : ℝ) * Real.log (k : ℝ) +
          (k : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
          Real.log (2 * Real.exp 1 * (k : ℝ)) / (n : ℝ)) =
          1 + (-(k : ℝ) / (n : ℝ) * Real.log (k : ℝ) +
            (k : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
            Real.log (2 * Real.exp 1 * (k : ℝ)) / (n : ℝ)) by ring, Real.exp_add]
        have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hln : Real.log (n : ℝ) ≠ 0 := hlogn0.ne'
        field_simp
    _ ≤ (touchardBellPoly n x) ^ (1 / (n : ℝ)) / ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) :=
        div_le_div_of_nonneg_right hBrpow_le hden_pos.le

/-- Exact Kouider--Ou / de Bruijn--Lovász root ratio limit for Touchard polynomials: for every fixed
real parameter $x > 0$,
$$\lim_{n \to \infty} \frac{T_n(x)^{1 / n}}{n / (e \log n)} = 1.$$ -/
theorem tendsto_touchardBellPoly_rpow_inv_div {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun n : ℕ ↦
        (touchardBellPoly n x) ^ (1 / (n : ℝ)) / ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))))
      atTop (𝓝 1) := by
  let k : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊
  let upper : ℕ → ℝ := fun n ↦
    (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))⁻¹ * Real.exp (x / Real.log (n : ℝ))
  let lower : ℕ → ℝ := fun n ↦
    (k n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) *
      Real.exp (1 - (k n : ℝ) / (n : ℝ) * Real.log (k n : ℝ) +
        (k n : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
        Real.log (2 * Real.exp 1 * (k n : ℝ)) / (n : ℝ))
  -- Upper sequence tends to 1
  have hupper_lim : Tendsto upper atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))⁻¹)
        atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub tendsto_log_log_div_log_natCast_nhds_zero
      simpa using hsub.inv₀ one_ne_zero
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (x / Real.log (n : ℝ))) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ x / Real.log (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
      have hexp0 := (Real.continuous_exp.tendsto 0).comp hdiv
      rwa [Real.exp_zero] at hexp0
    simpa [upper] using h1.mul h2
  -- Lower sequence tends to 1
  have hk_div_n : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hinv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_log ?_ ?_
    · filter_upwards with n; positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      calc
        (k n : ℝ) / (n : ℝ)
          ≤ ((n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hn0.le
        _ = 1 / Real.log (n : ℝ) := by field_simp
  have hkn_log : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) * Real.log (k n : ℝ)) atTop (𝓝 1) := by
    have hprod := tendsto_floor_div_div_log.mul tendsto_log_floor_div_log
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn : (Real.log (n : ℝ)) ≠ 0 := (Real.log_pos hn1).ne'
    dsimp only [k]
    field_simp
  have hlog2ek : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.exp 1 * (k n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.exp 1) / (n : ℝ) +
        Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.exp 1) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add tendsto_log_div_natCast_nhds_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [tendsto_div_log_natCast_atTop.eventually_ge_atTop 3,
        eventually_ge_atTop 2] with n h3 hn2
      have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by
        dsimp only [k]
        linarith [Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))]
      have h2e : 1 ≤ 2 * Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
      have hge1 : 1 ≤ 2 * Real.exp 1 * (k n : ℝ) := by nlinarith
      exact div_nonneg (Real.log_nonneg hge1) (Nat.cast_nonneg n)
    · filter_upwards [tendsto_div_log_natCast_atTop.eventually_ge_atTop 3,
        eventually_ge_atTop 3] with n h3 hn3
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn1 : 1 ≤ Real.log (n : ℝ) :=
        one_le_log_three.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
      have hk_pos : (0 : ℝ) < (k n : ℝ) := by
        dsimp only [k]
        linarith [Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))]
      have hk_le_n : (k n : ℝ) ≤ (n : ℝ) :=
        (Nat.floor_le (by positivity)).trans (div_le_self hn0.le hlogn1)
      have hlog_le : Real.log (2 * Real.exp 1 * (k n : ℝ)) ≤
          Real.log (2 * Real.exp 1) + Real.log (n : ℝ) := by
        calc
          Real.log (2 * Real.exp 1 * (k n : ℝ))
            ≤ Real.log (2 * Real.exp 1 * (n : ℝ)) :=
              Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hk_le_n (by positivity))
          _ = Real.log (2 * Real.exp 1) + Real.log (n : ℝ) :=
              Real.log_mul (by positivity) hn0.ne'
      exact (div_le_div_of_nonneg_right hlog_le hn0.le).trans_eq (add_div _ _ _)
  have hlower_lim : Tendsto lower atTop (𝓝 1) := by
    have hexp_arg : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / (n : ℝ) * Real.log (k n : ℝ) +
        (k n : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
        Real.log (2 * Real.exp 1 * (k n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / (n : ℝ) * Real.log (k n : ℝ))
          atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hkn_log
      have h2 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x))
          atTop (𝓝 0) := by simpa using hk_div_n.mul_const (Real.log (Real.exp 1 * x))
      simpa using (h1.add h2).sub hlog2ek
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (1 - (k n : ℝ) / (n : ℝ) * Real.log (k n : ℝ) +
        (k n : ℝ) / (n : ℝ) * Real.log (Real.exp 1 * x) -
        Real.log (2 * Real.exp 1 * (k n : ℝ)) / (n : ℝ))) atTop (𝓝 1) := by
      have hexp0 := (Real.continuous_exp.tendsto 0).comp hexp_arg
      rwa [Real.exp_zero] at hexp0
    simpa [lower] using tendsto_floor_div_div_log.mul hexp
  -- Squeeze between `lower` and `upper`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [tendsto_div_log_natCast_atTop.eventually_ge_atTop 4,
      tendsto_log_natCast_atTop.eventually_gt_atTop 2, eventually_ge_atTop 3] with n h4 hlog2 hn3
    have hk3 : 3 ≤ k n := by
      dsimp only [k]
      exact Nat.le_floor (by linarith)
    have hk_le : (k n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le (by linarith)
    exact single_term_lower_rpow hn3 hk3 hlog2 hk_le hx
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hden : 0 < (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) := by positivity
    have hdiv_log : 0 < (n : ℝ) / Real.log (n : ℝ) := by positivity
    have hlog_u_pos : 0 < Real.log ((n : ℝ) / Real.log (n : ℝ)) := by
      have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      exact Real.log_pos (hexp1.trans_le (exp_one_le_div_log_of_two_le hn2))
    have hub := touchardBellPoly_rpow_inv_le_at_div_log hn2 hx.le
    calc
      (touchardBellPoly n x) ^ (1 / (n : ℝ)) / ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)))
        ≤ (((n : ℝ) / (Real.exp 1 * Real.log ((n : ℝ) / Real.log (n : ℝ)))) *
            Real.exp (x / Real.log (n : ℝ))) /
            ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) :=
          div_le_div_of_nonneg_right hub hden.le
      _ = upper n := by
          dsimp only [upper]
          have hlog_eq : Real.log ((n : ℝ) / Real.log (n : ℝ)) =
              Real.log (n : ℝ) * (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
            rw [Real.log_div hn0.ne' hlogn.ne']
            have hne : Real.log (n : ℝ) ≠ 0 := hlogn.ne'
            field_simp
          have hsub_ne : 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≠ 0 := by
            intro hz
            rw [hlog_eq, hz, mul_zero] at hlog_u_pos
            exact lt_irrefl 0 hlog_u_pos
          rw [hlog_eq]
          have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          have hne : Real.log (n : ℝ) ≠ 0 := hlogn.ne'
          field_simp

/-- Kouider--Ou / de Bruijn--Lovász root asymptotic equivalence for Touchard polynomials: for every
fixed real parameter $x > 0$,
$$T_n(x)^{1 / n} \sim \frac{n}{e \log n} \qquad (n \to \infty).$$ -/
theorem isEquivalent_touchardBellPoly_rpow_inv {x : ℝ} (hx : 0 < x) :
    (fun n : ℕ ↦ (touchardBellPoly n x) ^ (1 / (n : ℝ))) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_touchardBellPoly_rpow_inv_div hx)

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity and sharpness witnesses for Touchard polynomial bounds and root asymptotics:
- explicit degree-$3$ evaluations $T_3(1) = 5$ (the third Bell number) and $T_3(2) = 22$;
- strict finite-$n$ exceedance $(3 / (e \log 3))^3 < T_3(2)$, demonstrating that the asymptotic
  main term $n / (e \log n)$ is not an unscaled finite-$n$ upper bound without the $(1 + o(1))$
  factor;
- asymptotic equivalence $T_n(2)^{1 / n} \sim n / (e \log n)$ at $x = 2 > 0$ (and $T_n(1)^{1 / n}
  \sim n / (e \log n)$ at $x = 1 > 0$);
- failure of the root ratio limit at $x = 0$, establishing sharpness of $x > 0$ in
  `Combinatorics.tendsto_touchardBellPoly_rpow_inv_div`. -/
theorem exists_touchardBellPoly_asymptotics_witness :
    touchardBellPoly 3 (1 : ℝ) = 5 ∧
      touchardBellPoly 3 (2 : ℝ) = 22 ∧
      ((3 : ℝ) / (Real.exp 1 * Real.log 3)) ^ 3 < touchardBellPoly 3 (2 : ℝ) ∧
      ((fun n : ℕ ↦ (touchardBellPoly n (1 : ℝ)) ^ (1 / (n : ℝ))) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)))) ∧
      ((fun n : ℕ ↦ (touchardBellPoly n (2 : ℝ)) ^ (1 / (n : ℝ))) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)))) ∧
      ¬Tendsto
        (fun n : ℕ ↦
          (touchardBellPoly n (0 : ℝ)) ^ (1 / (n : ℝ)) /
            ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))))
        atTop (𝓝 1) := by
  have hT31 : touchardBellPoly 3 (1 : ℝ) = 5 := by rw [touchardBellPoly_three_left]; norm_num
  have hT32 : touchardBellPoly 3 (2 : ℝ) = 22 := by rw [touchardBellPoly_three_left]; norm_num
  refine ⟨hT31, hT32, ?_, isEquivalent_touchardBellPoly_rpow_inv one_pos,
    isEquivalent_touchardBellPoly_rpow_inv two_pos, ?_⟩
  · rw [hT32]
    have hlog3 : 1 ≤ Real.log 3 := one_le_log_three
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hprod : 2 ≤ Real.exp 1 * Real.log 3 := by nlinarith
    have hdiv : (3 : ℝ) / (Real.exp 1 * Real.log 3) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hpow : ((3 : ℝ) / (Real.exp 1 * Real.log 3)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hdiv 3
    linarith [show ((3 / 2 : ℝ) ^ 3) < 22 by norm_num]
  · intro htend
    have hzero : Tendsto
        (fun n : ℕ ↦
          (touchardBellPoly n (0 : ℝ)) ^ (1 / (n : ℝ)) /
            ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hne : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≠ 0 := one_div_ne_zero (by positivity)
      rw [touchardBellPoly_zero_right, Real.zero_rpow hne, zero_div]
    exact zero_ne_one (tendsto_nhds_unique hzero htend)

end RootAsymptotics

end Combinatorics
