module

public import Mathlib.Analysis.Real.Pi.Wallis

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Sharp Central Binomial Bounds and Damped Squared-Binomial Sums

This module establishes sharp two-sided Wallis/Elkies bounds for central binomial coefficients and
develops the analytic and monotonicity theory of the exponentially damped squared-binomial sum
$$F_n(\alpha) = e^{-2 n \alpha} \sum_{r=0}^{n} \binom{n}{r}^2 \alpha^{2 r}.$$

Using the Wallis product sequence
$W_n = \frac{4^{2n}}{(2n+1)\binom{2n}{n}^2} \nearrow \frac{\pi}{2}$
and the companion upper Wallis sequence $U_n = \frac{2n+1}{2n} W_n =
\frac{4^{2n}}{2n\binom{2n}{n}^2} \searrow \frac{\pi}{2}$ ($n \ge 1$), we obtain the sharp
two-sided inequality
$$\frac{4^n}{\sqrt{\pi (n + 1 / 2)}} < \binom{2n}{n} < \frac{4^n}{\sqrt{\pi n}} \qquad (n \ge 1),$$
with the lower bound holding for every $n \in \mathbb{N}$. For the damped squared-binomial sum
$F_n(\alpha)$, we prove smoothness, strict positivity, the exponential binomial upper bound
$F_n(\alpha) \le e^{-2n\alpha}(1 + \alpha)^{2n}$ for $\alpha \ge 0$, and global strict
anti-monotonicity on $\mathbb{R}$ for every $n \ge 1$ via a Pascal--absorption identity for
$F_n'(\alpha)$.

## Main declarations

- `Nat.wallis_W_eq_four_pow_div_centralBinom_sq`: expresses `Real.Wallis.W n` directly in terms of
  `Nat.centralBinom n`.
- `Nat.wallis_W_lt_pi_div_two`, `Nat.pi_div_two_lt_four_pow_div_two_mul_centralBinom_sq`:
  strict two-sided Wallis inequalities for $\pi / 2$.
- `Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul`, `Nat.centralBinom_le_four_pow_div_sqrt_pi_mul`,
  `Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul`,
  `Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul`: sharp Wallis/Elkies upper bounds
  $\binom{2n}{n} < 4^n / \sqrt{\pi n}$ for $n \ge 1$.
- `Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom`,
  `Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose`: sharp Wallis lower bound
  $4^n / \sqrt{\pi (n + 1 / 2)} < \binom{2n}{n}$ for all $n \in \mathbb{N}$.
- `Combinatorics.dampedSqBinom`, `Combinatorics.dampedSqBinom_def`,
  `Combinatorics.dampedSqBinom_zero_left`, `Combinatorics.dampedSqBinom_zero_right`,
  `Combinatorics.dampedSqBinom_one_right`, `Combinatorics.dampedSqBinom_pos`: definition, boundary
  evaluations, and strict positivity of $F_n(\alpha)$.
- `Combinatorics.hasDerivAt_dampedSqBinom`, `Combinatorics.differentiable_dampedSqBinom`,
  `Combinatorics.continuous_dampedSqBinom`: explicit derivative, differentiability, and continuity.
- `Combinatorics.strictAnti_dampedSqBinom`, `Combinatorics.dampedSqBinom_le_one`,
  `Combinatorics.dampedSqBinom_lt_one`: global strict anti-monotonicity of $F_n$ on $\mathbb{R}$ for
  $n \ge 1$ and unit upper bounds on $[0, \infty)$.
- `Combinatorics.sum_range_choose_sq_mul_pow_le_one_add_pow`,
  `Combinatorics.dampedSqBinom_le_exp_mul_one_add_pow`: binomial upper bounds for the
  squared-binomial sum and for $F_n(\alpha)$ when $\alpha \ge 0$.
- `Combinatorics.dampedSqBinom_one`, `Combinatorics.dampedSqBinom_two`,
  `Combinatorics.centralBinom_dampedSqBinom_witnesses`: explicit small-$n$ evaluations and
  non-vacuity/sharpness witnesses.
-/

@[expose] public section

open scoped Nat Topology

namespace Nat

/-! ### Sharp Wallis / Elkies bounds for central binomial coefficients -/

/-- The `n`-th Wallis partial product equals
$4^{2n} / ((2n + 1) \binom{2n}{n}^2)$ for every $n \in \mathbb{N}$. -/
theorem wallis_W_eq_four_pow_div_centralBinom_sq (n : ℕ) :
    Real.Wallis.W n = 4 ^ (2 * n) / ((2 * n + 1 : ℝ) * (n.centralBinom : ℝ) ^ 2) := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  have hfac_nat : n.centralBinom * n ! * n ! = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
    rw [show 2 * n - n = n by omega] at h
    exact h
  have hfac : ((2 * n)! : ℝ) = (n.centralBinom : ℝ) * (n ! : ℝ) ^ 2 := by
    have h : (n.centralBinom : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
      exact_mod_cast hfac_nat
    linarith [show (n.centralBinom : ℝ) * (n ! : ℝ) * (n ! : ℝ) =
      (n.centralBinom : ℝ) * (n ! : ℝ) ^ 2 by ring]
  have h4 : (2 : ℝ) ^ (4 * n) = (4 : ℝ) ^ (2 * n) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hcb_ne : (n.centralBinom : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.centralBinom_ne_zero
  have hodd_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac, h4]
  field_simp [hfac_ne, hcb_ne, hodd_ne]

/-- The `n`-th Wallis partial product is strictly less than $\pi / 2$ for every
$n \in \mathbb{N}$. -/
theorem wallis_W_lt_pi_div_two (n : ℕ) : Real.Wallis.W n < Real.pi / 2 := by
  have hstep : Real.Wallis.W n < Real.Wallis.W (n + 1) := by
    rw [Real.Wallis.W_succ]
    refine lt_mul_of_one_lt_right (Real.Wallis.W_pos n) ?_
    have h1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
    rw [_root_.div_mul_div_comm, one_lt_div (mul_pos h1 h3)]
    nlinarith
  exact hstep.trans_le (Real.Wallis.W_le (n + 1))

private noncomputable def upperWallis (n : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) * Real.Wallis.W n

private lemma upperWallis_eq {n : ℕ} (hn : 1 ≤ n) :
    upperWallis n = 4 ^ (2 * n) / (2 * (n : ℝ) * (n.centralBinom : ℝ) ^ 2) := by
  unfold upperWallis
  rw [wallis_W_eq_four_pow_div_centralBinom_sq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hcb_ne : (n.centralBinom : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.centralBinom_ne_zero
  have hodd_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn_pos.ne', hcb_ne, hodd_ne]

private lemma upperWallis_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    upperWallis (n + 1) < upperWallis n := by
  unfold upperWallis
  rw [Real.Wallis.W_succ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hW_pos : 0 < Real.Wallis.W n := Real.Wallis.W_pos n
  have h1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have h3 : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  have hsimp :
      ((2 * ((n + 1 : ℕ) : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) *
          (Real.Wallis.W n * ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) *
            ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3)))) =
        ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) * Real.Wallis.W n := by
    push_cast
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  rw [hsimp]
  refine mul_lt_mul_of_pos_right ?_ hW_pos
  rw [div_lt_div_iff₀ h1 (by positivity)]
  nlinarith

private lemma tendsto_upperWallis :
    Filter.Tendsto upperWallis Filter.atTop (𝓝 (Real.pi / 2)) := by
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (2 * (n : ℝ)))
      Filter.atTop (𝓝 (1 : ℝ)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (2 * (n : ℝ)))
        Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (2 * (n : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      positivity
    field_simp [hn_ne]
  have hmul := hratio.mul Real.Wallis.tendsto_W_nhds_pi_div_two
  rw [one_mul] at hmul
  exact hmul.congr fun _ ↦ rfl

/-- For every $n \ge 1$, the upper Wallis ratio satisfies
$\pi / 2 < 4^{2n} / (2 n \binom{2n}{n}^2)$. -/
theorem pi_div_two_lt_four_pow_div_two_mul_centralBinom_sq {n : ℕ} (hn : 1 ≤ n) :
    Real.pi / 2 < 4 ^ (2 * n) / (2 * (n : ℝ) * (n.centralBinom : ℝ) ^ 2) := by
  rw [← upperWallis_eq hn]
  let f : ℕ → ℝ := fun k ↦ upperWallis (k + 1)
  have hf_anti : StrictAnti f :=
    strictAnti_nat_of_succ_lt fun k ↦ upperWallis_succ_lt (Nat.succ_le_succ (Nat.zero_le k))
  have hf_tendsto : Filter.Tendsto f Filter.atTop (𝓝 (Real.pi / 2)) :=
    tendsto_upperWallis.comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hle : Real.pi / 2 ≤ f (k + 1) :=
    le_of_tendsto hf_tendsto
      (Filter.eventually_atTop.2 ⟨k + 1, fun j hj ↦ hf_anti.antitone hj⟩)
  exact hle.trans_lt (hf_anti (Nat.lt_succ_self k))

/-- Sharp Wallis/Elkies upper bound on the central binomial coefficient:
$\binom{2n}{n} < 4^n / \sqrt{\pi n}$ for every $n \ge 1$. -/
theorem centralBinom_lt_four_pow_div_sqrt_pi_mul {n : ℕ} (hn : 1 ≤ n) :
    (n.centralBinom : ℝ) < 4 ^ n / Real.sqrt (Real.pi * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpin_pos : (0 : ℝ) < Real.pi * n := mul_pos hpi_pos hn_pos
  have hcb_pos : (0 : ℝ) < n.centralBinom := Nat.cast_pos.2 n.centralBinom_pos
  have hw := pi_div_two_lt_four_pow_div_two_mul_centralBinom_sq hn
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) * (n.centralBinom : ℝ) ^ 2 := by positivity
  have hmul : Real.pi * (n : ℝ) * (n.centralBinom : ℝ) ^ 2 < ((4 : ℝ) ^ n) ^ 2 := by
    have h1 := (lt_div_iff₀ hden_pos).1 hw
    have hpow : (4 : ℝ) ^ (2 * n) = ((4 : ℝ) ^ n) ^ 2 := by
      rw [mul_comm, pow_mul]
    linarith
  have hsq : (n.centralBinom : ℝ) ^ 2 < (4 ^ n / Real.sqrt (Real.pi * n)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpin_pos.le, lt_div_iff₀ hpin_pos]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- Non-strict Wallis/Elkies upper bound on the central binomial coefficient:
$\binom{2n}{n} \le 4^n / \sqrt{\pi n}$ for every $n \ge 1$. -/
theorem centralBinom_le_four_pow_div_sqrt_pi_mul {n : ℕ} (hn : 1 ≤ n) :
    (n.centralBinom : ℝ) ≤ 4 ^ n / Real.sqrt (Real.pi * n) :=
  (centralBinom_lt_four_pow_div_sqrt_pi_mul hn).le

/-- Sharp Wallis/Elkies upper bound written in `Nat.choose` form:
$\binom{2n}{n} < 4^n / \sqrt{\pi n}$ for every $n \ge 1$. -/
theorem two_mul_choose_lt_four_pow_div_sqrt_pi_mul {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n).choose n : ℝ) < 4 ^ n / Real.sqrt (Real.pi * n) :=
  centralBinom_lt_four_pow_div_sqrt_pi_mul hn

/-- Non-strict Wallis/Elkies upper bound written in `Nat.choose` form:
$\binom{2n}{n} \le 4^n / \sqrt{\pi n}$ for every $n \ge 1$. -/
theorem two_mul_choose_le_four_pow_div_sqrt_pi_mul {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n).choose n : ℝ) ≤ 4 ^ n / Real.sqrt (Real.pi * n) :=
  (centralBinom_lt_four_pow_div_sqrt_pi_mul hn).le

/-- Sharp Wallis lower bound on the central binomial coefficient:
$4^n / \sqrt{\pi (n + 1 / 2)} < \binom{2n}{n}$ for every $n \in \mathbb{N}$. -/
theorem four_pow_div_sqrt_pi_mul_lt_centralBinom (n : ℕ) :
    4 ^ n / Real.sqrt (Real.pi * (n + 1 / 2)) < (n.centralBinom : ℝ) := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hhalf_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hpih_pos : (0 : ℝ) < Real.pi * ((n : ℝ) + 1 / 2) := mul_pos hpi_pos hhalf_pos
  have hcb_pos : (0 : ℝ) < n.centralBinom := Nat.cast_pos.2 n.centralBinom_pos
  have hw := wallis_W_lt_pi_div_two n
  rw [wallis_W_eq_four_pow_div_centralBinom_sq] at hw
  have hden_pos : (0 : ℝ) < (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) ^ 2 := by positivity
  have hmul : ((4 : ℝ) ^ n) ^ 2 < Real.pi * ((n : ℝ) + 1 / 2) * (n.centralBinom : ℝ) ^ 2 := by
    have h1 := (div_lt_iff₀ hden_pos).1 hw
    have hpow : (4 : ℝ) ^ (2 * n) = ((4 : ℝ) ^ n) ^ 2 := by
      rw [mul_comm, pow_mul]
    linarith
  have hsq : (4 ^ n / Real.sqrt (Real.pi * (n + 1 / 2))) ^ 2 < (n.centralBinom : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpih_pos.le, div_lt_iff₀ hpih_pos]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hcb_pos.le hsq

/-- Sharp Wallis lower bound written in `Nat.choose` form:
$4^n / \sqrt{\pi (n + 1 / 2)} < \binom{2n}{n}$ for every $n \in \mathbb{N}$. -/
theorem four_pow_div_sqrt_pi_mul_lt_two_mul_choose (n : ℕ) :
    4 ^ n / Real.sqrt (Real.pi * (n + 1 / 2)) < ((2 * n).choose n : ℝ) :=
  four_pow_div_sqrt_pi_mul_lt_centralBinom n

end Nat

namespace Combinatorics

/-! ### Exponentially damped squared-binomial sums -/

/-- The exponentially damped squared-binomial sum
$F_n(\alpha) = e^{-2 n \alpha} \sum_{r=0}^{n} \binom{n}{r}^2 \alpha^{2 r}$. -/
noncomputable def dampedSqBinom (n : ℕ) (α : ℝ) : ℝ :=
  Real.exp (-2 * (n : ℝ) * α) * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * α ^ (2 * r)

/-- Definitional expansion of `Combinatorics.dampedSqBinom`. -/
theorem dampedSqBinom_def (n : ℕ) (α : ℝ) :
    dampedSqBinom n α =
      Real.exp (-2 * (n : ℝ) * α) *
        ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * α ^ (2 * r) :=
  rfl

@[simp, grind =]
theorem dampedSqBinom_zero_left (α : ℝ) : dampedSqBinom 0 α = 1 := by
  simp [dampedSqBinom_def]

@[simp, grind =]
theorem dampedSqBinom_zero_right (n : ℕ) : dampedSqBinom n 0 = 1 := by
  simp [dampedSqBinom_def, Finset.sum_range_succ']

/-- Evaluating `Combinatorics.dampedSqBinom n` at `α = 1` recovers $e^{-2n} \binom{2n}{n}$. -/
theorem dampedSqBinom_one_right (n : ℕ) :
    dampedSqBinom n 1 = Real.exp (-2 * (n : ℝ)) * ((2 * n).choose n : ℝ) := by
  rw [dampedSqBinom_def, mul_one]
  congr 1
  simpa only [one_pow, mul_one] using
    (by exact_mod_cast Nat.sum_range_choose_sq n :
      ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 = ((2 * n).choose n : ℝ))

private lemma one_le_sum_range_choose_sq_mul_pow (n : ℕ) (α : ℝ) :
    1 ≤ ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * α ^ (2 * r) := by
  have h0 :
      (1 : ℝ) = (n.choose 0 : ℝ) ^ 2 * α ^ (2 * 0) := by simp
  rw [h0]
  refine Finset.single_le_sum (f := fun r ↦ (n.choose r : ℝ) ^ 2 * α ^ (2 * r)) ?_
    (Finset.mem_range.2 (Nat.zero_lt_succ n))
  intro r _
  have hpow : 0 ≤ α ^ (2 * r) := by
    rw [mul_comm, pow_mul]
    exact sq_nonneg (α ^ r)
  exact mul_nonneg (sq_nonneg _) hpow

/-- The damped squared-binomial sum `Combinatorics.dampedSqBinom n α` is strictly positive for all
$n \in \mathbb{N}$ and $\alpha \in \mathbb{R}$. -/
theorem dampedSqBinom_pos (n : ℕ) (α : ℝ) : 0 < dampedSqBinom n α := by
  rw [dampedSqBinom_def]
  exact mul_pos (Real.exp_pos _)
    (lt_of_lt_of_le zero_lt_one (one_le_sum_range_choose_sq_mul_pow n α))

/-- Explicit derivative of `Combinatorics.dampedSqBinom n` at any $\alpha \in \mathbb{R}$. -/
theorem hasDerivAt_dampedSqBinom (n : ℕ) (α : ℝ) :
    HasDerivAt (dampedSqBinom n)
      (2 * Real.exp (-2 * (n : ℝ) * α) *
        (∑ r ∈ Finset.range n,
            ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) ^ 2 * α ^ (2 * r + 1) -
          (n : ℝ) * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * α ^ (2 * r))) α := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * (n : ℝ) * x))
      (Real.exp (-2 * (n : ℝ) * α) * (-2 * (n : ℝ))) α := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -2 * (n : ℝ) * x) (-2 * (n : ℝ)) α := by
      simpa using (hasDerivAt_id α).const_mul (-2 * (n : ℝ))
    exact hlin.exp
  have hpoly : HasDerivAt
      (fun x : ℝ ↦ ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * x ^ (2 * r))
      (∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) ^ 2 * (((2 * r : ℕ) : ℝ) * α ^ (2 * r - 1))) α := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    exact (hasDerivAt_pow (2 * r) α).const_mul ((n.choose r : ℝ) ^ 2)
  have hsum_deriv :
      ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * (((2 * r : ℕ) : ℝ) * α ^ (2 * r - 1)) =
        2 * ∑ r ∈ Finset.range n,
          ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) ^ 2 * α ^ (2 * r + 1) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [hsub]
    push_cast
    ring
  have hprod := hexp.mul hpoly
  rw [hsum_deriv] at hprod
  convert hprod using 1
  · ext x
    exact dampedSqBinom_def n x
  · ring

/-- For every $n \in \mathbb{N}$, `Combinatorics.dampedSqBinom n` is differentiable on
$\mathbb{R}$. -/
theorem differentiable_dampedSqBinom (n : ℕ) : Differentiable ℝ (dampedSqBinom n) :=
  fun α ↦ (hasDerivAt_dampedSqBinom n α).differentiableAt

/-- For every $n \in \mathbb{N}$, `Combinatorics.dampedSqBinom n` is continuous on $\mathbb{R}$. -/
theorem continuous_dampedSqBinom (n : ℕ) : Continuous (dampedSqBinom n) :=
  (differentiable_dampedSqBinom n).continuous

private lemma pascal_absorption_identity (m : ℕ) (α : ℝ) :
    ((m + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (m + 2), ((m + 1).choose r : ℝ) ^ 2 * α ^ (2 * r) -
      ∑ r ∈ Finset.range (m + 1),
        ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) ^ 2 * α ^ (2 * r + 1) =
    ((m + 1 : ℕ) : ℝ) *
      ((α ^ 2 - α + 1) * ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * α ^ k) ^ 2 +
        (2 * α - 1) * ∑ k ∈ Finset.range m,
          ((m.choose k : ℝ) * α ^ k) * ((m.choose (k + 1) : ℝ) * α ^ (k + 1))) := by
  let u : ℕ → ℝ := fun k ↦ (m.choose k : ℝ) * α ^ k
  have hu_zero : u 0 = 1 := by simp [u]
  have hu_top : u (m + 1) = 0 := by simp [u, Nat.choose_succ_self]
  have hpascal : ∀ k : ℕ, ((m + 1).choose (k + 1) : ℝ) * α ^ (k + 1) = α * u k + u (k + 1) := by
    intro k
    dsimp only [u]
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, pow_succ']
    ring
  have hA_sq : ∑ r ∈ Finset.range (m + 1), u (r + 1) ^ 2 + u 0 ^ 2 =
      ∑ k ∈ Finset.range (m + 1), u k ^ 2 := by
    have h1 : ∑ k ∈ Finset.range (m + 2), u k ^ 2 =
        ∑ r ∈ Finset.range (m + 1), u (r + 1) ^ 2 + u 0 ^ 2 :=
      Finset.sum_range_succ' (fun k ↦ u k ^ 2) (m + 1)
    have h2 : ∑ k ∈ Finset.range (m + 2), u k ^ 2 =
        ∑ k ∈ Finset.range (m + 1), u k ^ 2 + u (m + 1) ^ 2 :=
      Finset.sum_range_succ (fun k ↦ u k ^ 2) (m + 1)
    rw [hu_top, zero_pow two_ne_zero, add_zero] at h2
    linarith
  have hcross : ∑ r ∈ Finset.range (m + 1), u r * u (r + 1) =
      ∑ k ∈ Finset.range m, u k * u (k + 1) := by
    rw [Finset.sum_range_succ, hu_top, mul_zero, add_zero]
  have hA :
      ∑ r ∈ Finset.range (m + 2), ((m + 1).choose r : ℝ) ^ 2 * α ^ (2 * r) =
        (α ^ 2 + 1) * ∑ k ∈ Finset.range (m + 1), u k ^ 2 +
          2 * α * ∑ k ∈ Finset.range m, u k * u (k + 1) := by
    rw [Finset.sum_range_succ']
    have hterm : ∀ r : ℕ,
        ((m + 1).choose (r + 1) : ℝ) ^ 2 * α ^ (2 * (r + 1)) =
          α ^ 2 * u r ^ 2 + 2 * α * (u r * u (r + 1)) + u (r + 1) ^ 2 := by
      intro r
      have hsq :
          ((m + 1).choose (r + 1) : ℝ) ^ 2 * α ^ (2 * (r + 1)) =
            (((m + 1).choose (r + 1) : ℝ) * α ^ (r + 1)) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (r + 1) 2]
      rw [hsq, hpascal r]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : ((m + 1).choose 0 : ℝ) ^ 2 * α ^ (2 * 0) = u 0 ^ 2 := by simp [hu_zero]
    rw [h0, hcross]
    linarith
  have hB :
      ∑ r ∈ Finset.range (m + 1),
          ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) ^ 2 * α ^ (2 * r + 1) =
        ((m + 1 : ℕ) : ℝ) *
          (α * ∑ k ∈ Finset.range (m + 1), u k ^ 2 +
            ∑ k ∈ Finset.range m, u k * u (k + 1)) := by
    have hterm : ∀ r : ℕ,
        ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) ^ 2 * α ^ (2 * r + 1) =
          ((m + 1 : ℕ) : ℝ) * (α * u r ^ 2 + u r * u (r + 1)) := by
      intro r
      have habs : ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) := by
        have h : (m + 1) * m.choose r = (m + 1).choose (r + 1) * (r + 1) :=
          Nat.add_one_mul_choose_eq m r
        have h' : ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) =
            ((m + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
          exact_mod_cast h
        linarith
      calc
        ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) ^ 2 * α ^ (2 * r + 1)
          = (((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) * α ^ r) *
              (((m + 1).choose (r + 1) : ℝ) * α ^ (r + 1)) := by
            rw [show 2 * r + 1 = r + (r + 1) by omega, pow_add]
            ring
        _ = (((m + 1 : ℕ) : ℝ) * u r) * (α * u r + u (r + 1)) := by
            rw [habs, hpascal r]
            dsimp only [u]
            ring
        _ = ((m + 1 : ℕ) : ℝ) * (α * u r ^ 2 + u r * u (r + 1)) := by ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
  rw [hA, hB]
  dsimp only [u]
  ring

private lemma dampedSqBinom_deriv_neg {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    2 * Real.exp (-2 * (n : ℝ) * α) *
      (∑ r ∈ Finset.range n,
          ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) ^ 2 * α ^ (2 * r + 1) -
        (n : ℝ) * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * α ^ (2 * r)) < 0 := by
  have hexp : 0 < 2 * Real.exp (-2 * (n : ℝ) * α) := by positivity
  refine mul_neg_of_pos_of_neg hexp ?_
  rw [sub_lt_zero]
  rcases le_or_gt α 0 with hα | hα
  · have hfirst :
        ∑ r ∈ Finset.range n,
            ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) ^ 2 * α ^ (2 * r + 1) ≤ 0 := by
      refine Finset.sum_nonpos fun r _ ↦ ?_
      have hpow : α ^ (2 * r + 1) ≤ 0 := by
        rw [pow_succ, mul_comm 2 r, pow_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (α ^ r)) hα
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpow
    have hsecond :
        (1 : ℝ) ≤ (n : ℝ) * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * α ^ (2 * r) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsum1 := one_le_sum_range_choose_sq_mul_pow n α
      nlinarith
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [← sub_pos]
    rw [pascal_absorption_identity m α]
    refine mul_pos (by positivity) ?_
    let u : ℕ → ℝ := fun k ↦ (m.choose k : ℝ) * α ^ k
    have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ by dsimp only [u]; positivity
    have hu0 : u 0 = 1 := by simp [u]
    have hS_ge_one : 1 ≤ ∑ k ∈ Finset.range (m + 1), u k ^ 2 := by
      have h0 : (1 : ℝ) = u 0 ^ 2 := by simp [hu0]
      rw [h0]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k))
        (Finset.mem_range.2 (Nat.zero_lt_succ m))
    change 0 < (α ^ 2 - α + 1) * ∑ k ∈ Finset.range (m + 1), u k ^ 2 +
      (2 * α - 1) * ∑ k ∈ Finset.range m, u k * u (k + 1)
    rcases le_or_gt (1 / 2 : ℝ) α with hhalf | hhalf
    · have hcross_nonneg : 0 ≤ ∑ k ∈ Finset.range m, u k * u (k + 1) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hu_nonneg k) (hu_nonneg (k + 1))
      have hquad : (3 / 4 : ℝ) ≤ α ^ 2 - α + 1 := by nlinarith
      nlinarith
    · have hdiff_nonneg : 0 ≤ ∑ k ∈ Finset.range m, (u k - u (k + 1)) ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      have hexpand :
          ∑ k ∈ Finset.range m, (u k - u (k + 1)) ^ 2 =
            2 * ∑ k ∈ Finset.range (m + 1), u k ^ 2 - u 0 ^ 2 - u m ^ 2 -
              2 * ∑ k ∈ Finset.range m, u k * u (k + 1) := by
        have hsq_term : ∀ k : ℕ, (u k - u (k + 1)) ^ 2 =
            u k ^ 2 + u (k + 1) ^ 2 - 2 * (u k * u (k + 1)) := fun k ↦ by ring
        simp_rw [hsq_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hleft : ∑ k ∈ Finset.range (m + 1), u k ^ 2 =
            ∑ k ∈ Finset.range m, u k ^ 2 + u m ^ 2 :=
          Finset.sum_range_succ (fun k ↦ u k ^ 2) m
        have hright : ∑ k ∈ Finset.range (m + 1), u k ^ 2 =
            ∑ k ∈ Finset.range m, u (k + 1) ^ 2 + u 0 ^ 2 :=
          Finset.sum_range_succ' (fun k ↦ u k ^ 2) m
        linarith
      have hcross_le :
          2 * ∑ k ∈ Finset.range m, u k * u (k + 1) ≤
            2 * ∑ k ∈ Finset.range (m + 1), u k ^ 2 - u 0 ^ 2 - u m ^ 2 := by
        linarith
      have h1m2a : 0 < 1 - 2 * α := by linarith
      have hu_end : 0 ≤ u 0 ^ 2 + u m ^ 2 := by positivity
      nlinarith

/-- For every $n \ge 1$, the damped squared-binomial sum `Combinatorics.dampedSqBinom n` is
strictly decreasing on all of $\mathbb{R}$. -/
theorem strictAnti_dampedSqBinom {n : ℕ} (hn : 1 ≤ n) : StrictAnti (dampedSqBinom n) :=
  strictAnti_of_hasDerivAt_neg (hasDerivAt_dampedSqBinom n) (dampedSqBinom_deriv_neg hn)

/-- For every $n \in \mathbb{N}$ and $\alpha \ge 0$, `Combinatorics.dampedSqBinom n α ≤ 1`. -/
theorem dampedSqBinom_le_one {n : ℕ} {α : ℝ} (hα : 0 ≤ α) : dampedSqBinom n α ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simpa only [dampedSqBinom_zero_right] using (strictAnti_dampedSqBinom hn).antitone hα

/-- For every $n \ge 1$ and $\alpha > 0$, `Combinatorics.dampedSqBinom n α < 1`. -/
theorem dampedSqBinom_lt_one {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (hα : 0 < α) :
    dampedSqBinom n α < 1 := by
  simpa only [dampedSqBinom_zero_right] using strictAnti_dampedSqBinom hn hα

/-- In any ordered commutative semiring, for $\alpha \ge 0$, the squared-binomial sum is bounded
above by $(1 + \alpha)^{2n}$:
$\sum_{r=0}^{n} \binom{n}{r}^2 \alpha^{2 r} \le (1 + \alpha)^{2 n}$. -/
theorem sum_range_choose_sq_mul_pow_le_one_add_pow {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {n : ℕ} {α : R} (hα : 0 ≤ α) :
    ∑ r ∈ Finset.range (n + 1), (n.choose r : R) ^ 2 * α ^ (2 * r) ≤ (1 + α) ^ (2 * n) := by
  have hsq_eq :
      ∑ r ∈ Finset.range (n + 1), (n.choose r : R) ^ 2 * α ^ (2 * r) =
        ∑ r ∈ Finset.range (n + 1), ((n.choose r : R) * α ^ r) ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm r 2]
  have hbinom : ∑ r ∈ Finset.range (n + 1), (n.choose r : R) * α ^ r = (1 + α) ^ n := by
    rw [add_comm 1 α, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  rw [hsq_eq, mul_comm 2 n, pow_mul, ← hbinom]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun r _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα r)

/-- Upper bound on `Combinatorics.dampedSqBinom n α` for $\alpha \ge 0$:
$F_n(\alpha) \le e^{-2 n \alpha} (1 + \alpha)^{2 n}$. -/
theorem dampedSqBinom_le_exp_mul_one_add_pow {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    dampedSqBinom n α ≤ Real.exp (-2 * (n : ℝ) * α) * (1 + α) ^ (2 * n) := by
  rw [dampedSqBinom_def]
  exact mul_le_mul_of_nonneg_left (sum_range_choose_sq_mul_pow_le_one_add_pow hα)
    (Real.exp_pos _).le

/-! ### Explicit small-degree evaluations and witnesses -/

/-- Explicit evaluation of `Combinatorics.dampedSqBinom` at $n = 1$:
$F_1(\alpha) = e^{-2\alpha} (1 + \alpha^2)$. -/
theorem dampedSqBinom_one (α : ℝ) :
    dampedSqBinom 1 α = Real.exp (-2 * α) * (1 + α ^ 2) := by
  rw [dampedSqBinom_def]
  norm_num [Finset.sum_range_succ]

/-- Explicit evaluation of `Combinatorics.dampedSqBinom` at $n = 2$:
$F_2(\alpha) = e^{-4\alpha} (1 + 4\alpha^2 + \alpha^4)$. -/
theorem dampedSqBinom_two (α : ℝ) :
    dampedSqBinom 2 α = Real.exp (-4 * α) * (1 + 4 * α ^ 2 + α ^ 4) := by
  rw [dampedSqBinom_def]
  norm_num [Finset.sum_range_succ]

/-- Concrete non-vacuity and sharpness witnesses for the Wallis/Elkies central binomial bounds and
the damped squared-binomial sum `Combinatorics.dampedSqBinom`. -/
theorem centralBinom_dampedSqBinom_witnesses :
    (4 / Real.sqrt (Real.pi * (3 / 2)) < (2 : ℝ) ∧ (2 : ℝ) < 4 / Real.sqrt Real.pi) ∧
      (16 / Real.sqrt (Real.pi * (5 / 2)) < (6 : ℝ) ∧ (6 : ℝ) < 16 / Real.sqrt (Real.pi * 2)) ∧
      dampedSqBinom 1 1 < dampedSqBinom 1 0 ∧
      dampedSqBinom 2 1 < dampedSqBinom 2 (1 / 2) ∧
      ¬ StrictAnti (dampedSqBinom 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom 1
    norm_num [Nat.centralBinom] at h ⊢
    exact h
  · simpa [Nat.centralBinom] using
      Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul (n := 1) le_rfl
  · have h := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom 2
    norm_num [Nat.centralBinom] at h ⊢
    exact h
  · have h := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul (n := 2) (by decide)
    norm_num [Nat.centralBinom] at h ⊢
    exact h
  · exact strictAnti_dampedSqBinom le_rfl zero_lt_one
  · exact strictAnti_dampedSqBinom (by decide) (by norm_num : (1 / 2 : ℝ) < 1)
  · intro h
    have hlt : dampedSqBinom 0 1 < dampedSqBinom 0 0 := h zero_lt_one
    simp at hlt

end Combinatorics
