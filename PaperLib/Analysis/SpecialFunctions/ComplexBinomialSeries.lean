module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Complex-Order Generalized Binomial Coefficients and Boundary Binomial Series

This module develops the algebraic, asymptotic, and analytic properties of complex-order generalized
binomial coefficients $\binom{\alpha}{n}$ (`Ring.choose (α : ℂ) n`) and rising-index fractional
difference kernels $\binom{n + \alpha - 1}{n}$ needed for causal Wiener convolution algebras and
discrete fractional calculus on $\mathbb{N}$:

* Falling-factorial product representations, step recurrences, Euler Gamma quotient formulas, sign
  reflection $\binom{n + \alpha - 1}{n} = (-1)^n \binom{-\alpha}{n}$, and Chu--Vandermonde discrete
  convolution identities.
* Sharp $\ell^1(\mathbb{N})$ summability of $\binom{\alpha}{k}$ for $\mathrm{Re}(\alpha) > 0$,
  harmonic lower bound and divergence of
  $\sum_{k=0}^\infty \left\|\binom{k + \alpha - 1}{k}\right\|$ for $\mathrm{Re}(\alpha) \ge 0$
  with $\alpha \ne 0$, and $c_0(\mathbb{N})$ decay $\binom{k - \alpha}{k} \to 0$ for
  $\mathrm{Re}(\alpha) > 0$.
* Closed-disk continuity of $z \mapsto (1 - z)^\alpha$, boundary convergence of Newton's binomial
  series $\sum_{k=0}^\infty (-1)^k \binom{\alpha}{k} z^k = (1 - z)^\alpha$ on $\|z\| \le 1$ for
  $\mathrm{Re}(\alpha) > 0$, exterior $Z$-transform evaluation of $\binom{j + \alpha - 1}{j} z^{-j}$
  on $\|z\| > 1$, and the sharp exterior domain characterization $\|z\| > 1$ of absolute
  $Z$-transform convergence when $\mathrm{Re}(\alpha) > 0$.

## Main declarations

* `Complex.ringChoose_eq_prod_div_factorial`, `Complex.ringChoose_succ_right`:
  falling-factorial product formula and step recurrence for $\binom{\mu}{n}$.
* `Complex.ringChoose_eq_Gamma_div`, `Complex.ringChoose_add_sub_one_eq_Gamma_div`,
  `Complex.ringChoose_add_sub_one_eq_Gamma_div_of_re_pos`:
  Euler Gamma quotient representations of $\binom{\mu}{n}$ and $\binom{n + \alpha - 1}{n}$.
* `Complex.ringChoose_add_sub_one_eq_neg_one_pow`,
  `Complex.sum_range_ringChoose_add_sub_one_mul`,
  `Complex.sum_range_ringChoose_add_sub_one_mul_one_sub`,
  `Complex.sum_range_ringChoose_add_sub_one_mul_neg`:
  sign reflection and Chu--Vandermonde convolution identities for $\binom{n + \alpha - 1}{n}$.
* `Complex.summable_norm_ringChoose_of_re_pos`,
  `Complex.div_le_norm_ringChoose_add_sub_one_of_re_nonneg`,
  `Complex.not_summable_norm_ringChoose_add_sub_one_of_re_nonneg`,
  `Complex.tendsto_ringChoose_sub_atTop_zero`:
  sharp $\ell^1(\mathbb{N})$ summability, harmonic lower bound, $\ell^1(\mathbb{N})$ divergence,
  and $c_0(\mathbb{N})$ decay of complex-order binomial sequences.
* `Complex.continuousOn_one_sub_cpow_closedBall`,
  `Complex.hasSum_neg_one_pow_mul_ringChoose_mul_pow`,
  `Complex.tsum_neg_one_pow_mul_ringChoose_mul_pow`:
  continuity of $(1 - z)^\alpha$ and boundary binomial series on the closed unit disk $\|z\| \le 1$.
* `Complex.hasSum_ringChoose_add_sub_one_mul_zpow_neg`,
  `Complex.hasSum_ringChoose_add_sub_one_mul_zpow_neg_cpow_neg`,
  `Complex.tsum_ringChoose_add_sub_one_mul_zpow_neg`,
  `Complex.tsum_ringChoose_add_sub_one_mul_zpow_neg_cpow_neg`,
  `Complex.summable_norm_ringChoose_add_sub_one_mul_zpow_neg`,
  `Complex.summable_norm_ringChoose_add_sub_one_mul_zpow_neg_iff`:
  exterior $Z$-transform evaluation and sharp absolute-convergence region $\|z\| > 1$.
-/

public section

open Filter Set
open scoped Topology

namespace Complex

/-! ### Falling-factorial, Euler Gamma, and Chu--Vandermonde identities -/

private lemma smeval_descPochhammer_eq_prod (μ : ℂ) (n : ℕ) :
    (descPochhammer ℤ n).smeval μ = ∏ k ∈ Finset.range n, (μ - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, ih,
      Finset.prod_range_succ]

/-- Falling-factorial product formula for complex generalized binomial coefficients:
for every $\mu \in \mathbb{C}$ and $n \in \mathbb{N}$,
$$\binom{\mu}{n} = \frac{1}{n!} \prod_{k=0}^{n-1} (\mu - k).$$ -/
theorem ringChoose_eq_prod_div_factorial (μ : ℂ) (n : ℕ) :
    Ring.choose μ n = (∏ k ∈ Finset.range n, (μ - k)) / (n.factorial : ℂ) := by
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac, mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    smeval_descPochhammer_eq_prod]

/-- Step recurrence in the lower index for complex generalized binomial coefficients:
for every $\mu \in \mathbb{C}$ and $n \in \mathbb{N}$,
$$\binom{\mu}{n + 1} = \frac{\mu - n}{n + 1} \binom{\mu}{n}.$$ -/
theorem ringChoose_succ_right (μ : ℂ) (n : ℕ) :
    Ring.choose μ (n + 1) = ((μ - n) / (n + 1 : ℂ)) * Ring.choose μ n := by
  rw [ringChoose_eq_prod_div_factorial, ringChoose_eq_prod_div_factorial, Finset.prod_range_succ,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm _ (μ - n),
    ← div_mul_div_comm]

private lemma gamma_add_nat_eq_prod_mul {s : ℂ} (n : ℕ) (hs : ∀ k : ℕ, s + k ≠ 0) :
    Complex.Gamma (s + n) = (∏ k ∈ Finset.range n, (s + k)) * Complex.Gamma s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one (s + n) (hs n), ih,
      Finset.prod_range_succ]
    ring

/-- Euler Gamma quotient representation of $\binom{\mu}{n}$ away from the non-positive integer poles
of $\Gamma(\mu - n + 1)$: if $\mu - n + 1 + k \ne 0$ for every $k \in \mathbb{N}$, then
$$\binom{\mu}{n} = \frac{\Gamma(\mu + 1)}{n!\,\Gamma(\mu - n + 1)}.$$ -/
theorem ringChoose_eq_Gamma_div {μ : ℂ} (n : ℕ) (hμ : ∀ k : ℕ, μ - n + 1 + k ≠ 0) :
    Ring.choose μ n = Complex.Gamma (μ + 1) / ((n.factorial : ℂ) * Complex.Gamma (μ - n + 1)) := by
  have hGamma_ne : Complex.Gamma (μ - n + 1) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ hμ m ?_
    rw [hm, neg_add_cancel]
  have hprod : ∏ k ∈ Finset.range n, (μ - n + 1 + k) = ∏ k ∈ Finset.range n, (μ - k) := by
    rw [← Finset.prod_range_reflect (fun k ↦ μ - k) n]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkn : 1 + k ≤ n := Nat.add_comm k 1 ▸ Finset.mem_range.mp hk
    have hsub : ((n - 1 - k : ℕ) : ℂ) = (n : ℂ) - 1 - k := by
      rw [Nat.sub_sub, Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsub]
    ring
  have hGamma_step := gamma_add_nat_eq_prod_mul n hμ
  rw [show μ - n + 1 + (n : ℂ) = μ + 1 by ring, hprod] at hGamma_step
  rw [ringChoose_eq_prod_div_factorial, hGamma_step, mul_div_mul_right _ _ hGamma_ne]

/-- Rising-index Euler Gamma representation of $\binom{n + \alpha - 1}{n}$ away from the poles of
$\Gamma(\alpha)$: if $\alpha + k \ne 0$ for every $k \in \mathbb{N}$, then
$$\binom{n + \alpha - 1}{n} = \frac{\Gamma(\alpha + n)}{\Gamma(\alpha)\,\Gamma(n + 1)}.$$ -/
theorem ringChoose_add_sub_one_eq_Gamma_div {α : ℂ} (n : ℕ) (hα : ∀ k : ℕ, α + k ≠ 0) :
    Ring.choose (n + α - 1) n =
      Complex.Gamma (α + n) / (Complex.Gamma α * Complex.Gamma (n + 1)) := by
  have hμ : ∀ k : ℕ, (n : ℂ) + α - 1 - n + 1 + k ≠ 0 := by
    intro k
    simpa [show (n : ℂ) + α - 1 - n + 1 + k = α + k by ring] using hα k
  rw [ringChoose_eq_Gamma_div n hμ, show (n : ℂ) + α - 1 + 1 = α + n by ring,
    show (n : ℂ) + α - 1 - n + 1 = α by ring, Complex.Gamma_nat_eq_factorial, mul_comm]

/-- Rising-index Euler Gamma representation of $\binom{n + \alpha - 1}{n}$ in the right half-plane
$\mathrm{Re}(\alpha) > 0$: for every $n \in \mathbb{N}$,
$$\binom{n + \alpha - 1}{n} = \frac{\Gamma(\alpha + n)}{\Gamma(\alpha)\,\Gamma(n + 1)}.$$ -/
theorem ringChoose_add_sub_one_eq_Gamma_div_of_re_pos {α : ℂ} (hα : 0 < α.re) (n : ℕ) :
    Ring.choose (n + α - 1) n =
      Complex.Gamma (α + n) / (Complex.Gamma α * Complex.Gamma (n + 1)) := by
  refine ringChoose_add_sub_one_eq_Gamma_div n fun k hk ↦ ?_
  have hre : (α + k).re = 0 := by rw [hk, zero_re]
  simp only [add_re, natCast_re] at hre
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- Sign-reflection identity relating rising-index kernels to generalized binomial coefficients:
for every $\alpha \in \mathbb{C}$ and $n \in \mathbb{N}$,
$$\binom{n + \alpha - 1}{n} = (-1)^n \binom{-\alpha}{n}.$$ -/
theorem ringChoose_add_sub_one_eq_neg_one_pow (α : ℂ) (n : ℕ) :
    Ring.choose (n + α - 1) n = (-1 : ℂ) ^ n * Ring.choose (-α) n := by
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow, zpow_natCast,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, add_comm (n : ℂ) α]

private lemma ringChoose_add_sub_one_succ (α : ℂ) (k : ℕ) :
    Ring.choose (((k + 1 : ℕ) : ℂ) + α - 1) (k + 1) =
      ((α + k) / (k + 1 : ℂ)) * Ring.choose (k + α - 1) k := by
  rw [ringChoose_add_sub_one_eq_neg_one_pow, ringChoose_add_sub_one_eq_neg_one_pow,
    ringChoose_succ_right (-α) k, pow_succ]
  ring

/-- Discrete Chu--Vandermonde convolution identity for rising-index complex binomial kernels:
for all $\alpha, \beta \in \mathbb{C}$ and $n \in \mathbb{N}$,
$$\sum_{s=0}^n \binom{n - s + \alpha - 1}{n - s} \binom{s + \beta - 1}{s}
  = \binom{n + (\alpha + \beta) - 1}{n}.$$ -/
theorem sum_range_ringChoose_add_sub_one_mul (α β : ℂ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1),
      Ring.choose ((n - s : ℕ) + α - 1) (n - s) * Ring.choose (s + β - 1) s =
    Ring.choose (n + (α + β) - 1) n := by
  have hterm : ∀ s ∈ Finset.range (n + 1),
      Ring.choose ((n - s : ℕ) + α - 1) (n - s) * Ring.choose (s + β - 1) s =
        (-1 : ℂ) ^ n * (Ring.choose (-α) (n - s) * Ring.choose (-β) s) := by
    intro s hs
    have hsn : n - s + s = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    rw [ringChoose_add_sub_one_eq_neg_one_pow, ringChoose_add_sub_one_eq_neg_one_pow]
    calc
      ((-1 : ℂ) ^ (n - s) * Ring.choose (-α) (n - s)) * ((-1 : ℂ) ^ s * Ring.choose (-β) s)
          = ((-1 : ℂ) ^ (n - s) * (-1 : ℂ) ^ s) *
              (Ring.choose (-α) (n - s) * Ring.choose (-β) s) := by ring
      _ = (-1 : ℂ) ^ n * (Ring.choose (-α) (n - s) * Ring.choose (-β) s) := by
          rw [← pow_add, hsn]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_range_reflect (fun s ↦ Ring.choose (-α) (n - s) * Ring.choose (-β) s) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  have hsub : ∑ s ∈ Finset.range (n + 1),
      Ring.choose (-α) (n - (n - s)) * Ring.choose (-β) (n - s) =
      ∑ s ∈ Finset.range (n + 1), Ring.choose (-α) s * Ring.choose (-β) (n - s) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  rw [hsub, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Ring.choose (-α) i * Ring.choose (-β) j) n,
    ← Ring.add_choose_eq n (Commute.all (-α) (-β)), ← neg_add,
    ← ringChoose_add_sub_one_eq_neg_one_pow]

/-- Complementary-order Chu--Vandermonde identity: for all $\alpha \in \mathbb{C}$ and
$n \in \mathbb{N}$,
$$\sum_{s=0}^n \binom{n - s + \alpha - 1}{n - s} \binom{s + (1 - \alpha) - 1}{s} = 1.$$ -/
theorem sum_range_ringChoose_add_sub_one_mul_one_sub (α : ℂ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1),
      Ring.choose ((n - s : ℕ) + α - 1) (n - s) * Ring.choose (s + (1 - α) - 1) s = 1 := by
  rw [sum_range_ringChoose_add_sub_one_mul, show (n : ℂ) + (α + (1 - α)) - 1 = (n : ℂ) by ring,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- Convolution inverse identity for rising-index complex binomial kernels: for all
$\alpha \in \mathbb{C}$ and $n \in \mathbb{N}$,
$$\sum_{s=0}^n \binom{n - s + \alpha - 1}{n - s} \binom{s - \alpha - 1}{s}
  = \begin{cases} 1, & n = 0, \\ 0, & n \ne 0. \end{cases}$$ -/
theorem sum_range_ringChoose_add_sub_one_mul_neg (α : ℂ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1),
      Ring.choose ((n - s : ℕ) + α - 1) (n - s) * Ring.choose (s - α - 1) s =
    if n = 0 then 1 else 0 := by
  have heq : ∑ s ∈ Finset.range (n + 1),
      Ring.choose ((n - s : ℕ) + α - 1) (n - s) * Ring.choose (s - α - 1) s =
      ∑ s ∈ Finset.range (n + 1),
        Ring.choose ((n - s : ℕ) + α - 1) (n - s) * Ring.choose (s + (-α) - 1) s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sub_eq_add_neg (s : ℂ) α]
  rw [heq, sum_range_ringChoose_add_sub_one_mul, add_neg_cancel,
    ringChoose_add_sub_one_eq_neg_one_pow 0 n, neg_zero, Ring.choose_zero_ite]
  split_ifs with hn
  · simp [hn]
  · simp

/-! ### Sharp $\ell^1(\mathbb{N})$, divergence, and $c_0(\mathbb{N})$ asymptotics -/

/-- Absolute summability of complex-order binomial coefficients in the right half-plane:
for every $\alpha \in \mathbb{C}$ with $\mathrm{Re}(\alpha) > 0$,
$$\sum_{k=0}^\infty \left\|\binom{\alpha}{k}\right\| < \infty.$$ -/
theorem summable_norm_ringChoose_of_re_pos {α : ℂ} (hα : 0 < α.re) :
    Summable fun k : ℕ ↦ ‖Ring.choose α k‖ := by
  let u : ℝ := α.re
  let v : ℝ := α.im
  have hu : 0 < u := hα
  let N : ℕ := max (Nat.ceil (((1 + u) ^ 2 + v ^ 2) / u) + 1) (Nat.ceil (4 / u + 1) + 1)
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
  let b : ℕ → ℝ := fun k ↦ ‖Ring.choose α k‖ * (k : ℝ) ^ (1 + u / 4)
  have hanti : ∀ k : ℕ, N ≤ k → b (k + 1) ≤ b k := by
    intro k hk
    have hk_pos_nat : 0 < k := lt_of_lt_of_le hN_pos hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_quad : ((1 + u) ^ 2 + v ^ 2) / u ≤ (k : ℝ) := by
      have h1 : ((1 + u) ^ 2 + v ^ 2) / u ≤ Nat.ceil (((1 + u) ^ 2 + v ^ 2) / u) := Nat.le_ceil _
      have h2 : Nat.ceil (((1 + u) ^ 2 + v ^ 2) / u) ≤ k :=
        (Nat.le_succ _).trans ((le_max_left _ _).trans hk)
      exact h1.trans (Nat.cast_le.mpr h2)
    have hk_lin : 4 / u + 1 ≤ (k : ℝ) := by
      have h1 : 4 / u + 1 ≤ Nat.ceil (4 / u + 1) := Nat.le_ceil _
      have h2 : Nat.ceil (4 / u + 1) ≤ k := (Nat.le_succ _).trans ((le_max_right _ _).trans hk)
      exact h1.trans (Nat.cast_le.mpr h2)
    have hstep_norm : ‖(α - k) / (k + 1 : ℂ)‖ ≤ Real.exp (-(1 + u / 2) / (k + 1 : ℝ)) := by
      have hnorm_div : ‖(α - k) / (k + 1 : ℂ)‖ = ‖α - k‖ / (k + 1 : ℝ) := by
        rw [norm_div, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      rw [hnorm_div]
      have hsq_num : ‖α - k‖ ^ 2 ≤ ((k : ℝ) + 1) ^ 2 - (2 + u) * ((k : ℝ) + 1) := by
        have hnsq : ‖α - k‖ ^ 2 = (u - k) ^ 2 + v ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [u, v, sq]
        have hquad_mul : (1 + u) ^ 2 + v ^ 2 ≤ u * ((k : ℝ) + 1) := by
          have := (div_le_iff₀ hu).mp hk_quad
          linarith
        rw [hnsq]
        nlinarith
      have hsq : (‖α - k‖ / (k + 1 : ℝ)) ^ 2 ≤
          (Real.exp (-(1 + u / 2) / (k + 1 : ℝ))) ^ 2 := by
        rw [div_pow, ← Real.exp_nat_mul]
        calc
          ‖α - k‖ ^ 2 / ((k : ℝ) + 1) ^ 2
              ≤ (((k : ℝ) + 1) ^ 2 - (2 + u) * ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right hsq_num (by positivity)
          _ = -(2 + u) / ((k : ℝ) + 1) + 1 := by field_simp; ring
          _ ≤ Real.exp (-(2 + u) / ((k : ℝ) + 1)) := Real.add_one_le_exp _
          _ = Real.exp ((2 : ℕ) * (-(1 + u / 2) / ((k : ℝ) + 1))) := by
            congr 1; push_cast; ring
      exact (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mp hsq
    have hrpow : (((k : ℝ) + 1) / k) ^ (1 + u / 4) ≤ Real.exp ((1 + u / 4) / k) := by
      calc
        (((k : ℝ) + 1) / k) ^ (1 + u / 4) = (1 + 1 / (k : ℝ)) ^ (1 + u / 4) := by
          congr 1; field_simp
        _ ≤ (Real.exp (1 / (k : ℝ))) ^ (1 + u / 4) :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) (by positivity)
        _ = Real.exp ((1 + u / 4) / k) := by rw [← Real.exp_mul]; congr 1; ring
    have hexp_nonpos : -(1 + u / 2) / ((k : ℝ) + 1) + (1 + u / 4) / (k : ℝ) ≤ 0 := by
      have hku : 4 + u ≤ u * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk_lin hu.le
        field_simp [hu.ne'] at this
        linarith
      rw [div_add_div _ _ hk1_pos.ne' hk_pos.ne']
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hratio : ‖(α - k) / (k + 1 : ℂ)‖ * (((k : ℝ) + 1) / k) ^ (1 + u / 4) ≤ 1 := by
      calc
        ‖(α - k) / (k + 1 : ℂ)‖ * (((k : ℝ) + 1) / k) ^ (1 + u / 4)
            ≤ Real.exp (-(1 + u / 2) / ((k : ℝ) + 1)) * Real.exp ((1 + u / 4) / k) :=
          mul_le_mul hstep_norm hrpow (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(1 + u / 2) / ((k : ℝ) + 1) + (1 + u / 4) / k) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_nonpos
        _ = 1 := Real.exp_zero
    dsimp only [b]
    rw [ringChoose_succ_right, norm_mul, Nat.cast_add, Nat.cast_one]
    have hsplit : ((k : ℝ) + 1) ^ (1 + u / 4) =
        (((k : ℝ) + 1) / k) ^ (1 + u / 4) * (k : ℝ) ^ (1 + u / 4) := by
      rw [← Real.mul_rpow (by positivity) hk_pos.le, div_mul_cancel₀ _ hk_pos.ne']
    rw [hsplit]
    calc
      ‖(α - k) / (k + 1 : ℂ)‖ * ‖Ring.choose α k‖ *
          ((((k : ℝ) + 1) / k) ^ (1 + u / 4) * (k : ℝ) ^ (1 + u / 4))
          = (‖(α - k) / (k + 1 : ℂ)‖ * (((k : ℝ) + 1) / k) ^ (1 + u / 4)) *
              (‖Ring.choose α k‖ * (k : ℝ) ^ (1 + u / 4)) := by ring
      _ ≤ 1 * (‖Ring.choose α k‖ * (k : ℝ) ^ (1 + u / 4)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ‖Ring.choose α k‖ * (k : ℝ) ^ (1 + u / 4) := one_mul _
  have hle_bN : ∀ j : ℕ, b (N + j) ≤ b N := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => exact (hanti (N + j) (Nat.le_add_right N j)).trans ih
  rw [← summable_nat_add_iff N]
  have hp : Summable fun j : ℕ ↦ b N * ((j + N : ℕ) : ℝ) ^ (-(1 + u / 4)) := by
    refine ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + u / 4)).comp_injective
      (add_left_injective N)).mul_left (b N) |>.congr fun j ↦ ?_
    rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]
  refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hpos : (0 : ℝ) < ((j + N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_right j hN_pos)
  have hle := hle_bN j
  dsimp only [b] at hle
  rw [add_comm N j] at hle
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
  exact hle

/-- Harmonic lower bound for rising-index complex binomial coefficients in the closed right
half-plane: for every $\alpha \in \mathbb{C}$ with $\mathrm{Re}(\alpha) \ge 0$ and every
$k \ge 1$,
$$\frac{\|\alpha\|}{k} \le \left\|\binom{k + \alpha - 1}{k}\right\|.$$ -/
theorem div_le_norm_ringChoose_add_sub_one_of_re_nonneg {α : ℂ} (hα : 0 ≤ α.re)
    {k : ℕ} (hk : 0 < k) :
    ‖α‖ / (k : ℝ) ≤ ‖Ring.choose (k + α - 1) k‖ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hk_pos, mul_comm]
  have hlow : ∀ n : ℕ,
      ‖α‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖Ring.choose (((n + 1 : ℕ) : ℂ) + α - 1) (n + 1)‖ := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Nat.cast_one, add_sub_cancel_left, Ring.choose_one_right, one_mul,
        le_rfl]
    | succ n ih =>
      have hn1 : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
      rw [ringChoose_add_sub_one_succ α (n + 1), norm_mul, norm_div,
        ← Nat.cast_add_one, Complex.norm_natCast, ← mul_assoc, mul_div_cancel₀ _ hn1.ne']
      have hnorm_ge : ((n + 1 : ℕ) : ℝ) ≤ ‖α + ((n + 1 : ℕ) : ℂ)‖ := by
        have hre := Complex.re_le_norm (α + ((n + 1 : ℕ) : ℂ))
        simp only [add_re, natCast_re] at hre
        linarith
      exact ih.trans (mul_le_mul_of_nonneg_right hnorm_ge (norm_nonneg _))
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m => exact hlow m

/-- Divergence of the rising-index binomial norm series in the closed right half-plane:
for every $\alpha \in \mathbb{C}$ with $\mathrm{Re}(\alpha) \ge 0$ and $\alpha \ne 0$,
$$\sum_{k=0}^\infty \left\|\binom{k + \alpha - 1}{k}\right\| = \infty.$$ -/
theorem not_summable_norm_ringChoose_add_sub_one_of_re_nonneg {α : ℂ} (hα : 0 ≤ α.re)
    (hα0 : α ≠ 0) :
    ¬ Summable fun k : ℕ ↦ ‖Ring.choose (k + α - 1) k‖ := by
  intro hsum
  have hshift : Summable fun m : ℕ ↦ ‖Ring.choose (((m + 1 : ℕ) : ℂ) + α - 1) (m + 1)‖ :=
    (summable_nat_add_iff 1).mpr hsum
  have hinv_mul : Summable fun m : ℕ ↦ ‖α‖ * (((m + 1 : ℕ) : ℝ))⁻¹ := by
    refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    rw [← div_eq_mul_inv]
    exact div_le_norm_ringChoose_add_sub_one_of_re_nonneg hα (Nat.succ_pos m)
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hinv_shift : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ := by
    simpa [inv_mul_cancel_left₀ hα_pos.ne'] using hinv_mul.mul_left ‖α‖⁻¹
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv_shift)

/-- Decay to zero in $c_0(\mathbb{N})$ of the fractional-difference binomial coefficients
$\binom{k - \alpha}{k}$ when $\mathrm{Re}(\alpha) > 0$:
$$\lim_{k \to \infty} \binom{k - \alpha}{k} = 0.$$ -/
theorem tendsto_ringChoose_sub_atTop_zero {α : ℂ} (hα : 0 < α.re) :
    Tendsto (fun k : ℕ ↦ Ring.choose (k - α) k) atTop (𝓝 0) := by
  let u : ℝ := α.re
  let v : ℝ := α.im
  have hu : 0 < u := hα
  let N : ℕ := Nat.ceil ((u ^ 2 + v ^ 2) / u) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let c : ℕ → ℝ := fun k ↦ ‖Ring.choose (k - α) k‖ * (k : ℝ) ^ (u / 4)
  have hrec : ∀ k : ℕ,
      Ring.choose (((k + 1 : ℕ) : ℂ) - α) (k + 1) =
        (((k + 1 : ℂ) - α) / (k + 1 : ℂ)) * Ring.choose (k - α) k := by
    intro k
    have h := ringChoose_add_sub_one_succ (1 - α) k
    rw [show ((k + 1 : ℕ) : ℂ) + (1 - α) - 1 = ((k + 1 : ℕ) : ℂ) - α by ring,
      show (k : ℂ) + (1 - α) - 1 = (k : ℂ) - α by ring,
      show 1 - α + (k : ℂ) = (k + 1 : ℂ) - α by ring] at h
    exact h
  have hanti : ∀ k : ℕ, N ≤ k → c (k + 1) ≤ c k := by
    intro k hk
    have hk_pos_nat : 0 < k := lt_of_lt_of_le hN_pos hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk_pos_nat
    have hk_quad : (u ^ 2 + v ^ 2) / u ≤ (k : ℝ) + 1 := by
      have h1 : (u ^ 2 + v ^ 2) / u ≤ Nat.ceil ((u ^ 2 + v ^ 2) / u) := Nat.le_ceil _
      have h2 : (Nat.ceil ((u ^ 2 + v ^ 2) / u) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans hk
      linarith
    have hstep_norm : ‖((k + 1 : ℂ) - α) / (k + 1 : ℂ)‖ ≤ Real.exp (-(u / 2) / ((k : ℝ) + 1)) := by
      have hnorm_div : ‖((k + 1 : ℂ) - α) / (k + 1 : ℂ)‖ = ‖(k + 1 : ℂ) - α‖ / ((k : ℝ) + 1) := by
        rw [norm_div, ← Nat.cast_add_one, Complex.norm_natCast]
        push_cast
        rfl
      rw [hnorm_div]
      have hsq_num : ‖(k + 1 : ℂ) - α‖ ^ 2 ≤ ((k : ℝ) + 1) ^ 2 - u * ((k : ℝ) + 1) := by
        have hnsq : ‖(k + 1 : ℂ) - α‖ ^ 2 = ((k : ℝ) + 1 - u) ^ 2 + v ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [u, v, sq]
        have hquad_mul := (div_le_iff₀ hu).mp hk_quad
        rw [hnsq]
        nlinarith
      have hsq : (‖(k + 1 : ℂ) - α‖ / ((k : ℝ) + 1)) ^ 2 ≤
          (Real.exp (-(u / 2) / ((k : ℝ) + 1))) ^ 2 := by
        rw [div_pow, ← Real.exp_nat_mul]
        calc
          ‖(k + 1 : ℂ) - α‖ ^ 2 / ((k : ℝ) + 1) ^ 2
              ≤ (((k : ℝ) + 1) ^ 2 - u * ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right hsq_num (by positivity)
          _ = -u / ((k : ℝ) + 1) + 1 := by field_simp; ring
          _ ≤ Real.exp (-u / ((k : ℝ) + 1)) := Real.add_one_le_exp _
          _ = Real.exp ((2 : ℕ) * (-(u / 2) / ((k : ℝ) + 1))) := by
            congr 1; push_cast; ring
      exact (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mp hsq
    have hrpow : (((k : ℝ) + 1) / k) ^ (u / 4) ≤ Real.exp ((u / 4) / k) := by
      calc
        (((k : ℝ) + 1) / k) ^ (u / 4) = (1 + 1 / (k : ℝ)) ^ (u / 4) := by
          congr 1; field_simp
        _ ≤ (Real.exp (1 / (k : ℝ))) ^ (u / 4) :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) (by positivity)
        _ = Real.exp ((u / 4) / k) := by rw [← Real.exp_mul]; congr 1; ring
    have hexp_nonpos : -(u / 2) / ((k : ℝ) + 1) + (u / 4) / (k : ℝ) ≤ 0 := by
      rw [div_add_div _ _ hk1_pos.ne' hk_pos.ne']
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hratio : ‖((k + 1 : ℂ) - α) / (k + 1 : ℂ)‖ * (((k : ℝ) + 1) / k) ^ (u / 4) ≤ 1 := by
      calc
        ‖((k + 1 : ℂ) - α) / (k + 1 : ℂ)‖ * (((k : ℝ) + 1) / k) ^ (u / 4)
            ≤ Real.exp (-(u / 2) / ((k : ℝ) + 1)) * Real.exp ((u / 4) / k) :=
          mul_le_mul hstep_norm hrpow (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(u / 2) / ((k : ℝ) + 1) + (u / 4) / k) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_nonpos
        _ = 1 := Real.exp_zero
    dsimp only [c]
    rw [hrec k, norm_mul, Nat.cast_add, Nat.cast_one]
    have hsplit : ((k : ℝ) + 1) ^ (u / 4) =
        (((k : ℝ) + 1) / k) ^ (u / 4) * (k : ℝ) ^ (u / 4) := by
      rw [← Real.mul_rpow (by positivity) hk_pos.le, div_mul_cancel₀ _ hk_pos.ne']
    rw [hsplit]
    calc
      ‖((k + 1 : ℂ) - α) / (k + 1 : ℂ)‖ * ‖Ring.choose (k - α) k‖ *
          ((((k : ℝ) + 1) / k) ^ (u / 4) * (k : ℝ) ^ (u / 4))
          = (‖((k + 1 : ℂ) - α) / (k + 1 : ℂ)‖ * (((k : ℝ) + 1) / k) ^ (u / 4)) *
              (‖Ring.choose (k - α) k‖ * (k : ℝ) ^ (u / 4)) := by ring
      _ ≤ 1 * (‖Ring.choose (k - α) k‖ * (k : ℝ) ^ (u / 4)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ‖Ring.choose (k - α) k‖ * (k : ℝ) ^ (u / 4) := one_mul _
  have hle_cN : ∀ k : ℕ, N ≤ k → c k ≤ c N := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => simp
    | succ j ih =>
      exact (hanti (N + j) (Nat.le_add_right N j)).trans (ih (Nat.le_add_right N j))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htend_upper : Tendsto (fun k : ℕ ↦ c N * (k : ℝ) ^ (-(u / 4))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop (by positivity : 0 < u / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul (c N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hk)
  have hle := hle_cN k hk
  dsimp only [c] at hle
  rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)]
  exact hle

/-! ### Closed-disk boundary binomial series and exterior Z-transform -/

/-- Continuity of $z \mapsto (1 - z)^\alpha$ on the closed unit disk
$\{z \in \mathbb{C} : \|z\| \le 1\}$ when $\mathrm{Re}(\alpha) > 0$. -/
theorem continuousOn_one_sub_cpow_closedBall {α : ℂ} (hα : 0 < α.re) :
    ContinuousOn (fun z : ℂ ↦ (1 - z) ^ α) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hre : 0 ≤ (1 - z).re := by
    rw [sub_re, one_re]
    linarith [Complex.re_le_norm z]
  exact ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre) hα).comp
    (continuous_const.sub continuous_id).continuousAt).continuousWithinAt

/-- Boundary binomial series on the closed unit disk: for every $\alpha \in \mathbb{C}$ with
$\mathrm{Re}(\alpha) > 0$ and every $z \in \mathbb{C}$ with $\|z\| \le 1$,
$$\sum_{k=0}^\infty (-1)^k \binom{\alpha}{k} z^k = (1 - z)^\alpha.$$ -/
theorem hasSum_neg_one_pow_mul_ringChoose_mul_pow {α : ℂ} (hα : 0 < α.re) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * Ring.choose α k * z ^ k) ((1 - z) ^ α) := by
  have hsum : Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * Ring.choose α k * z ^ k := by
    refine Summable.of_norm ((summable_norm_ringChoose_of_re_pos hα).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  have h1 : Tendsto
      (fun r : ℝ ↦ ∑' k : ℕ, (-1 : ℂ) ^ k * Ring.choose α k * ((r : ℂ) * z) ^ k) (𝓝[<] 1)
      (𝓝 (∑' k : ℕ, (-1 : ℂ) ^ k * Ring.choose α k * z ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_norm_ringChoose_of_re_pos hα) (fun k ↦ ?_) ?_
    · have hc : Continuous fun r : ℝ ↦
          (-1 : ℂ) ^ k * Ring.choose α k * ((r : ℂ) * z) ^ k := by fun_prop
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr k
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (mul_nonneg hr.1.le (norm_nonneg z)) (by nlinarith [hr.2, norm_nonneg z]))
  have h2 : Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * z) ^ α) (𝓝[<] 1) (𝓝 ((1 - z) ^ α)) := by
    have hre : 0 ≤ (1 - z).re := by
      rw [sub_re, one_re]
      linarith [Complex.re_le_norm z]
    have hc : ContinuousAt (fun w : ℂ ↦ w ^ α) (1 - z) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre) hα
    have ht : Tendsto (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * z) (𝓝[<] 1) (𝓝 (1 - z)) := by
      have hcont : Continuous fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * z := by fun_prop
      simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp ht
  have hev :
      (fun r : ℝ ↦ ∑' k : ℕ, (-1 : ℂ) ^ k * Ring.choose α k * ((r : ℂ) * z) ^ k) =ᶠ[𝓝[<] 1]
        fun r : ℝ ↦ (1 - (r : ℂ) * z) ^ α := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hball : (-(r : ℂ) * z) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      have hmul : r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.1.le
      linarith [hr.2]
    have hhs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hball
    rw [zero_add, show (1 : ℂ) + -(r : ℂ) * z = 1 - (r : ℂ) * z by ring] at hhs
    rw [← hhs.tsum_eq]
    congr 1
    funext k
    rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
      show -(r : ℂ) * z = (-1 : ℂ) * ((r : ℂ) * z) by ring, mul_pow]
    ring
  have hlim_eq : (∑' k : ℕ, (-1 : ℂ) ^ k * Ring.choose α k * z ^ k) = (1 - z) ^ α :=
    tendsto_nhds_unique (h1.congr' hev) h2
  exact hlim_eq ▸ hsum.hasSum

/-- Infinite-sum (`tsum`) form of the boundary binomial series on the closed unit disk:
for $\mathrm{Re}(\alpha) > 0$ and $\|z\| \le 1$,
$$\sum_{k=0}^\infty (-1)^k \binom{\alpha}{k} z^k = (1 - z)^\alpha.$$ -/
theorem tsum_neg_one_pow_mul_ringChoose_mul_pow {α : ℂ} (hα : 0 < α.re) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * Ring.choose α k * z ^ k) = (1 - z) ^ α :=
  (hasSum_neg_one_pow_mul_ringChoose_mul_pow hα hz).tsum_eq

private lemma z_inv_mem_eball_one {z : ℂ} (hz : 1 < ‖z‖) : z⁻¹ ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one, norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

private lemma ofScalars_ringChoose_apply (α z : ℂ) (j : ℕ) :
    (FormalMultilinearSeries.ofScalars ℂ fun n ↦ Ring.choose (α + n - 1) n) j (fun _ ↦ z⁻¹) =
      Ring.choose (j + α - 1) j * z ^ (-(j : ℤ)) := by
  rw [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, add_comm α (j : ℂ), inv_pow, zpow_neg, zpow_natCast]

/-- Exterior $Z$-transform of the rising-index binomial kernel $\binom{j + \alpha - 1}{j}$ in
quotient form: for every $\alpha \in \mathbb{C}$ and every $z \in \mathbb{C}$ with $\|z\| > 1$,
$$\sum_{j=0}^\infty \binom{j + \alpha - 1}{j} z^{-j} = \frac{1}{(1 - z^{-1})^\alpha}.$$ -/
theorem hasSum_ringChoose_add_sub_one_mul_zpow_neg (α : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun j : ℕ ↦ Ring.choose (j + α - 1) j * z ^ (-(j : ℤ))) (1 / (1 - z⁻¹) ^ α) := by
  have hhs := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α).hasSum
    (z_inv_mem_eball_one hz)
  rw [zero_add] at hhs
  exact hhs.congr_fun fun j ↦ (ofScalars_ringChoose_apply α z j).symm

/-- Exterior $Z$-transform of the rising-index binomial kernel $\binom{j + \alpha - 1}{j}$ in
negative-exponent form: for every $\alpha \in \mathbb{C}$ and every $z \in \mathbb{C}$ with
$\|z\| > 1$,
$$\sum_{j=0}^\infty \binom{j + \alpha - 1}{j} z^{-j} = (1 - z^{-1})^{-\alpha}.$$ -/
theorem hasSum_ringChoose_add_sub_one_mul_zpow_neg_cpow_neg (α : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun j : ℕ ↦ Ring.choose (j + α - 1) j * z ^ (-(j : ℤ))) ((1 - z⁻¹) ^ (-α)) := by
  rw [Complex.cpow_neg, ← one_div]
  exact hasSum_ringChoose_add_sub_one_mul_zpow_neg α hz

/-- Infinite-sum (`tsum`) evaluation of the exterior $Z$-transform of $\binom{j + \alpha - 1}{j}$
in quotient form for $\|z\| > 1$. -/
theorem tsum_ringChoose_add_sub_one_mul_zpow_neg (α : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    (∑' j : ℕ, Ring.choose (j + α - 1) j * z ^ (-(j : ℤ))) = 1 / (1 - z⁻¹) ^ α :=
  (hasSum_ringChoose_add_sub_one_mul_zpow_neg α hz).tsum_eq

/-- Infinite-sum (`tsum`) evaluation of the exterior $Z$-transform of $\binom{j + \alpha - 1}{j}$
in negative-exponent form for $\|z\| > 1$. -/
theorem tsum_ringChoose_add_sub_one_mul_zpow_neg_cpow_neg (α : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    (∑' j : ℕ, Ring.choose (j + α - 1) j * z ^ (-(j : ℤ))) = (1 - z⁻¹) ^ (-α) :=
  (hasSum_ringChoose_add_sub_one_mul_zpow_neg_cpow_neg α hz).tsum_eq

/-- Absolute summability of the exterior $Z$-transform
$\sum_{j=0}^\infty \binom{j + \alpha - 1}{j} z^{-j}$ for every $\alpha \in \mathbb{C}$ and every
$z \in \mathbb{C}$ with $\|z\| > 1$. -/
theorem summable_norm_ringChoose_add_sub_one_mul_zpow_neg (α : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    Summable fun j : ℕ ↦ ‖Ring.choose (j + α - 1) j * z ^ (-(j : ℤ))‖ := by
  have hp := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α
  have hsum :=
    (FormalMultilinearSeries.ofScalars ℂ fun j ↦ Ring.choose (α + j - 1) j).summable_norm_apply
      (Metric.eball_subset_eball hp.r_le (z_inv_mem_eball_one hz))
  exact hsum.congr fun j ↦ congrArg norm (ofScalars_ringChoose_apply α z j)

/-- Sharp exterior region of absolute convergence for the $Z$-transform of
$\binom{j + \alpha - 1}{j}$ when $\mathrm{Re}(\alpha) > 0$: for every nonzero $z \in \mathbb{C}$,
$$\sum_{j=0}^\infty \left\|\binom{j + \alpha - 1}{j} z^{-j}\right\| < \infty \iff \|z\| > 1.$$ -/
theorem summable_norm_ringChoose_add_sub_one_mul_zpow_neg_iff {α : ℂ} (hα : 0 < α.re)
    {z : ℂ} (hz : z ≠ 0) :
    Summable (fun j : ℕ ↦ ‖Ring.choose (j + α - 1) j * z ^ (-(j : ℤ))‖) ↔ 1 < ‖z‖ := by
  constructor
  · intro hsum
    by_contra hle
    push Not at hle
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hinv_ge : 1 ≤ ‖z‖⁻¹ := one_le_inv₀ hz_pos |>.mpr hle
    have hα0 : α ≠ 0 := by
      rintro rfl
      simp at hα
    have hcomp : Summable fun j : ℕ ↦ ‖Ring.choose (j + α - 1) j‖ := by
      refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hinv_ge)
    exact not_summable_norm_ringChoose_add_sub_one_of_re_nonneg hα.le hα0 hcomp
  · exact summable_norm_ringChoose_add_sub_one_mul_zpow_neg α

end Complex
