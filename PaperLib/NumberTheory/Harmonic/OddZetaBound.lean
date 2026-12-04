module

public import PaperLib.NumberTheory.Harmonic.OddHarmonic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Telescoping Tail Bounds and Rational Enclosures for Zeta Values

This module develops the tail series `Harmonic.oddZetaTail` of the odd Riemann zeta series
$\lambda(s) = \sum_{k=0}^\infty (2k + 1)^{-s}$, general telescoping comparison theorems for
convergent real series and their tails, general first-order reciprocal power bounds on
`Harmonic.oddZetaTail` for all $s \ge 2$, twelfth- and fourteenth-order midpoint Euler–Maclaurin
rational enclosures of `Harmonic.oddZetaTail` at odd weights $s \in \{3, 5, 7, 9\}$ for all
$N \ge 1$, and certified $10^{-20}$ and $10^{-19}$ rational lower and upper bounds for $\lambda(s)$
and $\mathrm{Re}\,\zeta(s)$ across even and odd weights, following.

## Main declarations

- `Harmonic.oddZetaTail`, `Harmonic.oddZeta_eq_sum_range_add_oddZetaTail`,
  `Harmonic.oddZeta_eq_oddHarmonic_add_oddZetaTail`: tail series
  $\sum_{k=0}^\infty (2(k + N) + 1)^{-s}$ of `Harmonic.oddZeta`, with convergence, divergence for
  $s < 2$, splitting, positivity, strict antitonicity, and vanishing limit
- `Harmonic.le_tsum_nat_add_of_tendsto_zero_of_sub_le`,
  `Harmonic.tsum_nat_add_le_of_tendsto_zero_of_le_sub`,
  `Harmonic.sum_range_add_le_tsum_of_tendsto_zero_of_sub_le`,
  `Harmonic.tsum_le_sum_range_add_of_tendsto_zero_of_le_sub`,
  `Harmonic.le_tsum_of_tendsto_zero_of_sub_le`, `Harmonic.tsum_le_of_tendsto_zero_of_le_sub`:
  general telescoping comparison theorems for convergent series and their tails
- `Harmonic.one_div_two_mul_sub_one_mul_pow_le_oddZetaTail`,
  `Harmonic.oddZetaTail_le_one_div_two_mul_sub_one_mul_pow`: first-order reciprocal power bounds on
  `Harmonic.oddZetaTail` for all $s \ge 2$
- `Harmonic.le_oddZetaTail_three`, `Harmonic.oddZetaTail_three_le`, `Harmonic.le_oddZetaTail_five`,
  `Harmonic.oddZetaTail_five_le`, `Harmonic.le_oddZetaTail_seven`, `Harmonic.oddZetaTail_seven_le`,
  `Harmonic.le_oddZetaTail_nine`, `Harmonic.oddZetaTail_nine_le`: midpoint rational bounds on
  `Harmonic.oddZetaTail` for all $N \ge 1$
- `Harmonic.riemannZeta_three_re_gt_d20`, `Harmonic.riemannZeta_three_re_lt_d20`,
  `Harmonic.riemannZeta_five_re_gt_d20`, `Harmonic.riemannZeta_five_re_lt_d20`,
  `Harmonic.riemannZeta_seven_re_gt_d20`, `Harmonic.riemannZeta_seven_re_lt_d20`,
  `Harmonic.riemannZeta_nine_re_gt_d20`, `Harmonic.riemannZeta_nine_re_lt_d20`,
  `Harmonic.riemannZeta_two_re_gt_d20`, `Harmonic.riemannZeta_two_re_lt_d20`,
  `Harmonic.riemannZeta_four_re_gt_d20`, `Harmonic.riemannZeta_four_re_lt_d20`: certified
  $10^{-20}$ rational enclosures of real Riemann zeta values
-/

@[expose] public section

namespace Harmonic

/-! ### Odd Zeta Tail Series and Structural Properties -/

section OddZetaTail

open Filter Finset
open scoped Topology

/-- For $s, N \in \mathbb{N}$, the odd zeta tail $R_s(N)$ is the infinite series
$\sum_{k=0}^\infty \frac{1}{(2(k + N) + 1)^s} = \sum_{m=N}^\infty \frac{1}{(2m + 1)^s}$. -/
noncomputable def oddZetaTail (s N : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / (2 * ((k + N : ℕ) : ℝ) + 1) ^ s

/-- Definitional expansion of `Harmonic.oddZetaTail`. -/
lemma oddZetaTail_def (s N : ℕ) :
    oddZetaTail s N = ∑' k : ℕ, 1 / (2 * ((k + N : ℕ) : ℝ) + 1) ^ s := rfl

/-- For every integer $s \ge 2$ and $N \in \mathbb{N}$, the shifted odd reciprocal series
$\sum_{k=0}^\infty \frac{1}{(2(k + N) + 1)^s}$ is summable. -/
theorem summable_oddZetaTail {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    Summable (fun k : ℕ ↦ 1 / (2 * ((k + N : ℕ) : ℝ) + 1) ^ s) :=
  (summable_nat_add_iff N).mpr (summable_one_div_two_mul_add_one_pow hs)

/-- For every integer $s \ge 2$ and $N \in \mathbb{N}$, the series
$\sum_{k=0}^\infty \frac{1}{(2(k + N) + 1)^s}$ has sum `Harmonic.oddZetaTail` at $(s, N)$. -/
theorem hasSum_oddZetaTail {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / (2 * ((k + N : ℕ) : ℝ) + 1) ^ s) (oddZetaTail s N) :=
  (summable_oddZetaTail hs N).hasSum

/-- For $s < 2$ and every $N \in \mathbb{N}$, the series
$\sum_{k=0}^\infty \frac{1}{(2(k + N) + 1)^s}$ is not summable. -/
theorem not_summable_oddZetaTail_of_lt_two {s : ℕ} (hs : s < 2) (N : ℕ) :
    ¬ Summable (fun k : ℕ ↦ 1 / (2 * ((k + N : ℕ) : ℝ) + 1) ^ s) := by
  intro hsum
  have hbase : Summable (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ s) :=
    (summable_nat_add_iff N).mp hsum
  have hle : Summable (fun k : ℕ ↦ (1 / 2 ^ s : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ s)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hbase
    have hk : 2 * (k : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow : (2 * (k : ℝ) + 1) ^ s ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ s :=
      pow_le_pow_left₀ (by positivity) hk s
    rw [mul_pow] at hpow
    calc (1 / 2 ^ s : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ s)
        = 1 / ((2 : ℝ) ^ s * ((k + 1 : ℕ) : ℝ) ^ s) := by ring
      _ ≤ 1 / (2 * (k : ℝ) + 1) ^ s := one_div_le_one_div_of_le (by positivity) hpow
  have hnat : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ s) :=
    (hle.mul_left ((2 : ℝ) ^ s)).congr fun _ ↦ by field_simp
  have hp : 1 < s := Real.summable_one_div_nat_pow.mp ((summable_nat_add_iff 1).mp hnat)
  omega

/-- At $N = 0$ and $s \ge 2$, `Harmonic.oddZetaTail` equals `Harmonic.oddZeta` at $s$. -/
lemma oddZetaTail_zero_right {s : ℕ} (hs : 2 ≤ s) :
    oddZetaTail s 0 = oddZeta s := by
  rw [oddZetaTail_def, ← tsum_one_div_two_mul_add_one_pow_eq_oddZeta hs]
  exact tsum_congr fun _ ↦ by simp

/-- At $N = 0$ and $s = m + 2$, `Harmonic.oddZetaTail` simplifies to `Harmonic.oddZeta`. -/
@[simp, grind =]
lemma oddZetaTail_add_two_zero (m : ℕ) :
    oddZetaTail (m + 2) 0 = oddZeta (m + 2) :=
  oddZetaTail_zero_right (by omega)

/-- For every integer $s \ge 2$ and $N \in \mathbb{N}$, `Harmonic.oddZeta` splits into its $N$-term
finite partial sum plus `Harmonic.oddZetaTail` at $(s, N)$. -/
theorem oddZeta_eq_sum_range_add_oddZetaTail {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    oddZeta s = (∑ k ∈ range N, 1 / (2 * (k : ℝ) + 1) ^ s) + oddZetaTail s N := by
  rw [← tsum_one_div_two_mul_add_one_pow_eq_oddZeta hs, oddZetaTail_def,
    ← (summable_one_div_two_mul_add_one_pow hs).sum_add_tsum_nat_add N]

/-- For every integer $s \ge 2$ and $N \in \mathbb{N}$, `Harmonic.oddZeta` equals the odd
generalized harmonic number `Harmonic.oddHarmonic` at $(N, s)$ plus `Harmonic.oddZetaTail` at
$(s, N)$. -/
theorem oddZeta_eq_oddHarmonic_add_oddZetaTail {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    oddZeta s = oddHarmonic N s + oddZetaTail s N := by
  rw [oddZeta_eq_sum_range_add_oddZetaTail hs N, oddHarmonic_natCast_eq_sum_range]

/-- For every integer $s \ge 2$ and $N \in \mathbb{N}$, `Harmonic.oddZetaTail` equals
`Harmonic.oddZeta` minus `Harmonic.oddHarmonic` at $(N, s)$. -/
theorem oddZetaTail_eq_oddZeta_sub_oddHarmonic {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    oddZetaTail s N = oddZeta s - oddHarmonic N s := by
  linarith [oddZeta_eq_oddHarmonic_add_oddZetaTail hs N]

/-- Step recursion reducing `Harmonic.oddZetaTail` at $N + 1$ to `Harmonic.oddZetaTail` at $N$ for
$s \ge 2$. -/
lemma oddZetaTail_succ {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    oddZetaTail s (N + 1) = oddZetaTail s N - 1 / (2 * (N : ℝ) + 1) ^ s := by
  have h1 := oddZeta_eq_sum_range_add_oddZetaTail hs N
  have h2 := oddZeta_eq_sum_range_add_oddZetaTail hs (N + 1)
  rw [sum_range_succ] at h2
  linarith

/-- Forward one-step splitting of `Harmonic.oddZetaTail` at $(s, N)$ for $s \ge 2$. -/
theorem oddZetaTail_eq_add_oddZetaTail_succ {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    oddZetaTail s N = 1 / (2 * (N : ℝ) + 1) ^ s + oddZetaTail s (N + 1) := by
  linarith [oddZetaTail_succ hs N]

/-- For every integer $s \ge 2$ and $N \in \mathbb{N}$, `Harmonic.oddZetaTail` is strictly
positive. -/
theorem oddZetaTail_pos {s : ℕ} (hs : 2 ≤ s) (N : ℕ) : 0 < oddZetaTail s N := by
  rw [oddZetaTail_def]
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * ((0 + N : ℕ) : ℝ) + 1) ^ s) ?_
  exact (summable_oddZetaTail hs N).le_tsum 0 fun _ _ ↦ by positivity

/-- For every integer $s \ge 2$ and $N \in \mathbb{N}$, `Harmonic.oddZetaTail` is nonnegative. -/
theorem oddZetaTail_nonneg {s : ℕ} (hs : 2 ≤ s) (N : ℕ) : 0 ≤ oddZetaTail s N :=
  (oddZetaTail_pos hs N).le

/-- For every integer $s \ge 2$, `Harmonic.oddZetaTail` is strictly decreasing in the truncation
index $N$. -/
theorem oddZetaTail_strictAnti_right {s : ℕ} (hs : 2 ≤ s) : StrictAnti (oddZetaTail s) :=
  strictAnti_nat_of_succ_lt fun N ↦ by
    rw [oddZetaTail_succ hs N]
    have hpos : (0 : ℝ) < 1 / (2 * (N : ℝ) + 1) ^ s := by positivity
    linarith

/-- For $2 \le s_1 \le s_2$ and every $N \in \mathbb{N}$, `Harmonic.oddZetaTail` is antitone in the
exponent $s$. -/
theorem oddZetaTail_le_oddZetaTail_of_le_left {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (hs : s₁ ≤ s₂)
    (N : ℕ) : oddZetaTail s₂ N ≤ oddZetaTail s₁ N := by
  have hs₂ : 2 ≤ s₂ := le_trans hs₁ hs
  rw [oddZetaTail_def, oddZetaTail_def]
  refine (summable_oddZetaTail hs₂ N).tsum_le_tsum (fun k ↦ ?_) (summable_oddZetaTail hs₁ N)
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k + N)]) hs

/-- For every integer $s \ge 2$, the tail `Harmonic.oddZetaTail` at $(s, N)$ tends to $0$ as
$N \to \infty$. -/
theorem tendsto_oddZetaTail_atTop {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (oddZetaTail s) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ oddZeta s -
      ∑ k ∈ range N, 1 / (2 * (k : ℝ) + 1) ^ s) atTop (𝓝 0) := by
    simpa [sub_self, one_div] using (tendsto_const_nhds (x := oddZeta s)).sub
      (hasSum_one_div_two_mul_add_one_pow_oddZeta hs).tendsto_sum_nat
  refine hlim.congr fun N ↦ ?_
  linarith [oddZeta_eq_sum_range_add_oddZetaTail hs N]

end OddZetaTail

/-! ### Telescoping Series Comparison and First-Order Tail Bounds -/

section TelescopingSeriesComparison

open Filter Finset
open scoped Topology

/-- General telescoping lower bound for a series tail: if $\sum_{k=0}^\infty a_k$ is summable,
$b_k \to 0$ as $k \to \infty$, and $b_k - b_{k+1} \le a_k$ for all $k \ge N$, then
$b_N \le \sum_{j=0}^\infty a_{j+N}$. -/
theorem le_tsum_nat_add_of_tendsto_zero_of_sub_le {a b : ℕ → ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 0)) {N : ℕ} (hstep : ∀ k, N ≤ k → b k - b (k + 1) ≤ a k) :
    b N ≤ ∑' j : ℕ, a (j + N) := by
  have htel : ∀ M : ℕ, b N - b (N + M) ≤ ∑ j ∈ range M, a (j + N) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ]
      have hs := hstep (N + M) (Nat.le_add_right N M)
      have hidx1 : N + (M + 1) = N + M + 1 := by omega
      have hidx2 : M + N = N + M := by omega
      rw [hidx1, hidx2]; linarith
  have hlim_lhs : Tendsto (fun M : ℕ ↦ b N - b (N + M)) atTop (𝓝 (b N)) := by
    have hcomp : Tendsto (fun M : ℕ ↦ b (N + M)) atTop (𝓝 0) := by
      have heq : (fun M : ℕ ↦ b (N + M)) = fun M : ℕ ↦ b (M + N) :=
        funext fun M ↦ congrArg b (add_comm N M)
      rw [heq]; exact hb.comp (tendsto_add_atTop_nat N)
    simpa using tendsto_const_nhds.sub hcomp
  exact le_of_tendsto_of_tendsto hlim_lhs
    ((summable_nat_add_iff N).mpr ha).hasSum.tendsto_sum_nat (Eventually.of_forall htel)

/-- General telescoping upper bound for a series tail: if $\sum_{k=0}^\infty a_k$ is summable,
$b_k \to 0$ as $k \to \infty$, and $a_k \le b_k - b_{k+1}$ for all $k \ge N$, then
$\sum_{j=0}^\infty a_{j+N} \le b_N$. -/
theorem tsum_nat_add_le_of_tendsto_zero_of_le_sub {a b : ℕ → ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 0)) {N : ℕ} (hstep : ∀ k, N ≤ k → a k ≤ b k - b (k + 1)) :
    (∑' j : ℕ, a (j + N)) ≤ b N := by
  have h := le_tsum_nat_add_of_tendsto_zero_of_sub_le ha.neg (by simpa using hb.neg)
    (N := N) fun k hk ↦ by linarith [hstep k hk]
  rw [tsum_neg] at h; linarith

/-- General partial-sum plus telescoping-tail lower bound: if $\sum_{k=0}^\infty a_k$ is summable,
$b_k \to 0$ as $k \to \infty$, and $b_k - b_{k+1} \le a_k$ for all $k \ge N$, then
$\sum_{k=0}^{N-1} a_k + b_N \le \sum_{k=0}^\infty a_k$. -/
theorem sum_range_add_le_tsum_of_tendsto_zero_of_sub_le {a b : ℕ → ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 0)) {N : ℕ} (hstep : ∀ k, N ≤ k → b k - b (k + 1) ≤ a k) :
    (∑ k ∈ range N, a k) + b N ≤ ∑' k : ℕ, a k := by
  rw [← ha.sum_add_tsum_nat_add N]
  linarith [le_tsum_nat_add_of_tendsto_zero_of_sub_le ha hb hstep]

/-- General partial-sum plus telescoping-tail upper bound: if $\sum_{k=0}^\infty a_k$ is summable,
$b_k \to 0$ as $k \to \infty$, and $a_k \le b_k - b_{k+1}$ for all $k \ge N$, then
$\sum_{k=0}^\infty a_k \le \sum_{k=0}^{N-1} a_k + b_N$. -/
theorem tsum_le_sum_range_add_of_tendsto_zero_of_le_sub {a b : ℕ → ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 0)) {N : ℕ} (hstep : ∀ k, N ≤ k → a k ≤ b k - b (k + 1)) :
    (∑' k : ℕ, a k) ≤ (∑ k ∈ range N, a k) + b N := by
  rw [← ha.sum_add_tsum_nat_add N]
  linarith [tsum_nat_add_le_of_tendsto_zero_of_le_sub ha hb hstep]

/-- General telescoping lower bound for a convergent series: if $\sum_{k=0}^\infty a_k$ is
summable, $b_k \to 0$ as $k \to \infty$, and $b_k - b_{k+1} \le a_k$ for all $k \in \mathbb{N}$,
then $b_0 \le \sum_{k=0}^\infty a_k$. -/
theorem le_tsum_of_tendsto_zero_of_sub_le {a b : ℕ → ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 0)) (hstep : ∀ k, b k - b (k + 1) ≤ a k) :
    b 0 ≤ ∑' k : ℕ, a k := by
  simpa using sum_range_add_le_tsum_of_tendsto_zero_of_sub_le ha hb (N := 0) fun k _ ↦ hstep k

/-- General telescoping upper bound for a convergent series: if $\sum_{k=0}^\infty a_k$ is
summable, $b_k \to 0$ as $k \to \infty$, and $a_k \le b_k - b_{k+1}$ for all $k \in \mathbb{N}$,
then $\sum_{k=0}^\infty a_k \le b_0$. -/
theorem tsum_le_of_tendsto_zero_of_le_sub {a b : ℕ → ℝ} (ha : Summable a)
    (hb : Tendsto b atTop (𝓝 0)) (hstep : ∀ k, a k ≤ b k - b (k + 1)) :
    (∑' k : ℕ, a k) ≤ b 0 := by
  simpa using tsum_le_sum_range_add_of_tendsto_zero_of_le_sub ha hb (N := 0) fun k _ ↦ hstep k

/-- Telescoping lower bound for `Harmonic.oddZetaTail`: if $s \ge 2$, $b_k \to 0$, and
$b_k - b_{k+1} \le (2k + 1)^{-s}$ for all $k \ge N$, then $b_N \le R_s(N)$. -/
theorem le_oddZetaTail_of_tendsto_zero_of_sub_le {s N : ℕ} (hs : 2 ≤ s) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (hstep : ∀ k, N ≤ k → b k - b (k + 1) ≤ 1 / (2 * (k : ℝ) + 1) ^ s) :
    b N ≤ oddZetaTail s N := by
  rw [oddZetaTail_def]
  exact le_tsum_nat_add_of_tendsto_zero_of_sub_le
    (summable_one_div_two_mul_add_one_pow hs) hb hstep

/-- Telescoping upper bound for `Harmonic.oddZetaTail`: if $s \ge 2$, $b_k \to 0$, and
$(2k + 1)^{-s} \le b_k - b_{k+1}$ for all $k \ge N$, then $R_s(N) \le b_N$. -/
theorem oddZetaTail_le_of_tendsto_zero_of_le_sub {s N : ℕ} (hs : 2 ≤ s) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (hstep : ∀ k, N ≤ k → 1 / (2 * (k : ℝ) + 1) ^ s ≤ b k - b (k + 1)) :
    oddZetaTail s N ≤ b N := by
  rw [oddZetaTail_def]
  exact tsum_nat_add_le_of_tendsto_zero_of_le_sub
    (summable_one_div_two_mul_add_one_pow hs) hb hstep

private lemma tendsto_one_div_two_mul_affine_pow {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ 1 / (2 * (m : ℝ) * (2 * (k : ℝ) + c) ^ m)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + c) atTop atTop :=
    Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
      tendsto_const_nhds
  have hpow : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + c) ^ m) atTop atTop :=
    (tendsto_pow_atTop (by omega : m ≠ 0)).comp hlin
  have hinv : Tendsto (fun k : ℕ ↦ (1 / (2 * (m : ℝ))) * ((2 * (k : ℝ) + c) ^ m)⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul (1 / (2 * (m : ℝ)))
  exact hinv.congr fun _ ↦ by ring

private lemma geom_sum₂_le_geom_sum₂ {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (m : ℕ) :
    ∑ i ∈ range m, x₁ ^ i * y₁ ^ (m - 1 - i) ≤ ∑ i ∈ range m, x₂ ^ i * y₂ ^ (m - 1 - i) :=
  sum_le_sum fun i _ ↦ mul_le_mul (pow_le_pow_left₀ hx₁ hx i)
    (pow_le_pow_left₀ hy₁ hy (m - 1 - i)) (pow_nonneg hy₁ _) (pow_nonneg (hx₁.trans hx) _)

private lemma add_two_pow_sub_pow_eq (u : ℝ) (m : ℕ) :
    (u + 2) ^ m - u ^ m = 2 * ∑ i ∈ range m, (u + 2) ^ i * u ^ (m - 1 - i) := by
  rw [← geom_sum₂_mul (u + 2) u m]; ring

private lemma add_two_pow_sub_pow_le {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    (u + 2) ^ m - u ^ m ≤ 2 * (m : ℝ) * (u + 2) ^ (m - 1) := by
  have hle := geom_sum₂_le_geom_sum₂ (x₂ := u + 2) (y₂ := u + 2)
    (by positivity) hu le_rfl (by linarith) m
  rw [geom_sum₂_self] at hle
  linarith [add_two_pow_sub_pow_eq u m]

private lemma le_add_two_pow_sub_pow {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    2 * (m : ℝ) * u ^ (m - 1) ≤ (u + 2) ^ m - u ^ m := by
  have hle := geom_sum₂_le_geom_sum₂ (x₂ := u + 2) (y₂ := u) hu hu (by linarith) le_rfl m
  rw [geom_sum₂_self] at hle
  linarith [add_two_pow_sub_pow_eq u m]

private lemma one_div_two_mul_pow_sub_eq {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u) :
    1 / (2 * (m : ℝ) * u ^ m) - 1 / (2 * (m : ℝ) * (u + 2) ^ m) =
      ((u + 2) ^ m - u ^ m) / (2 * (m : ℝ) * u ^ m * (u + 2) ^ m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu0 : u ≠ 0 := hu.ne'
  have hv0 : u + 2 ≠ 0 := by linarith
  field_simp

/-- General first-order reciprocal power lower bound on `Harmonic.oddZetaTail`: for every integer
$s \ge 2$ and every $N \in \mathbb{N}$, $\frac{1}{2(s - 1)(2N + 1)^{s-1}} \le R_s(N)$. -/
theorem one_div_two_mul_sub_one_mul_pow_le_oddZetaTail {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    1 / (2 * ((s : ℝ) - 1) * (2 * (N : ℝ) + 1) ^ (s - 1)) ≤ oddZetaTail s N := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hsub : q + 2 - 1 = q + 1 := by omega
  have hscast : ((q + 2 : ℕ) : ℝ) - 1 = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hsub, hscast]
  refine le_oddZetaTail_of_tendsto_zero_of_sub_le (by omega)
    (tendsto_one_div_two_mul_affine_pow (Nat.succ_pos q) 1) fun k _ ↦ ?_
  set u : ℝ := 2 * (k : ℝ) + 1
  have hu : 0 < u := by positivity
  have hv_eq : 2 * ((k + 1 : ℕ) : ℝ) + 1 = u + 2 := by dsimp only [u]; push_cast; ring
  rw [hv_eq, one_div_two_mul_pow_sub_eq (Nat.succ_pos q) hu,
    div_le_div_iff₀ (by positivity) (pow_pos hu _)]
  have hnonneg : 0 ≤ (u + 2) ^ (q + 1) - u ^ (q + 1) :=
    sub_nonneg.mpr (pow_le_pow_left₀ hu.le (by linarith) _)
  have hmul : u * ((u + 2) ^ (q + 1) - u ^ (q + 1)) ≤
      2 * ((q + 1 : ℕ) : ℝ) * (u + 2) ^ (q + 1) := by
    calc u * ((u + 2) ^ (q + 1) - u ^ (q + 1))
        ≤ (u + 2) * (2 * ((q + 1 : ℕ) : ℝ) * (u + 2) ^ q) :=
          mul_le_mul (by linarith) (add_two_pow_sub_pow_le hu.le (q + 1)) hnonneg (by positivity)
      _ = 2 * ((q + 1 : ℕ) : ℝ) * (u + 2) ^ (q + 1) := by rw [pow_succ]; ring
  calc ((u + 2) ^ (q + 1) - u ^ (q + 1)) * u ^ (q + 2)
      = u ^ (q + 1) * (u * ((u + 2) ^ (q + 1) - u ^ (q + 1))) := by rw [pow_succ]; ring
    _ ≤ u ^ (q + 1) * (2 * ((q + 1 : ℕ) : ℝ) * (u + 2) ^ (q + 1)) :=
        mul_le_mul_of_nonneg_left hmul (pow_nonneg hu.le _)
    _ = 1 * (2 * ((q + 1 : ℕ) : ℝ) * u ^ (q + 1) * (u + 2) ^ (q + 1)) := by ring

/-- General first-order reciprocal power upper bound on `Harmonic.oddZetaTail`: for every integer
$s \ge 2$ and every integer $N \ge 1$, $R_s(N) \le \frac{1}{2(s - 1)(2N - 1)^{s-1}}$. -/
theorem oddZetaTail_le_one_div_two_mul_sub_one_mul_pow {s : ℕ} (hs : 2 ≤ s) {N : ℕ}
    (hN : 1 ≤ N) :
    oddZetaTail s N ≤ 1 / (2 * ((s : ℝ) - 1) * (2 * (N : ℝ) - 1) ^ (s - 1)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hsub : q + 2 - 1 = q + 1 := by omega
  have hscast : ((q + 2 : ℕ) : ℝ) - 1 = ((q + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hsub, hscast]
  refine oddZetaTail_le_of_tendsto_zero_of_le_sub (by omega)
    (b := fun k : ℕ ↦ 1 / (2 * ((q + 1 : ℕ) : ℝ) * (2 * (k : ℝ) - 1) ^ (q + 1)))
    (by simpa only [sub_eq_add_neg] using
      tendsto_one_div_two_mul_affine_pow (Nat.succ_pos q) (-1))
    fun k hk ↦ ?_
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hN hk
  set u : ℝ := 2 * (k : ℝ) - 1
  have hu : 0 < u := by dsimp only [u]; linarith
  have hv1 : 2 * (k : ℝ) + 1 = u + 2 := by dsimp only [u]; ring
  have hv2 : 2 * ((k + 1 : ℕ) : ℝ) - 1 = u + 2 := by dsimp only [u]; push_cast; ring
  rw [hv1, hv2, one_div_two_mul_pow_sub_eq (Nat.succ_pos q) hu,
    div_le_div_iff₀ (pow_pos (by linarith) _) (by positivity)]
  have hmul : 2 * ((q + 1 : ℕ) : ℝ) * u ^ (q + 1) ≤
      (u + 2) * ((u + 2) ^ (q + 1) - u ^ (q + 1)) := by
    calc 2 * ((q + 1 : ℕ) : ℝ) * u ^ (q + 1)
        = u * (2 * ((q + 1 : ℕ) : ℝ) * u ^ q) := by rw [pow_succ]; ring
      _ ≤ (u + 2) * ((u + 2) ^ (q + 1) - u ^ (q + 1)) :=
          mul_le_mul (by linarith) (le_add_two_pow_sub_pow hu.le (q + 1))
            (by positivity) (by positivity)
  calc 1 * (2 * ((q + 1 : ℕ) : ℝ) * u ^ (q + 1) * (u + 2) ^ (q + 1))
      = (u + 2) ^ (q + 1) * (2 * ((q + 1 : ℕ) : ℝ) * u ^ (q + 1)) := by ring
    _ ≤ (u + 2) ^ (q + 1) * ((u + 2) * ((u + 2) ^ (q + 1) - u ^ (q + 1))) :=
        mul_le_mul_of_nonneg_left hmul (pow_nonneg (by positivity) _)
    _ = ((u + 2) ^ (q + 1) - u ^ (q + 1)) * (u + 2) ^ (q + 2) := by rw [pow_succ]; ring

end TelescopingSeriesComparison

/-! ### High-Order Midpoint Rational Enclosures for Odd Zeta Tails -/

section OddZetaMidpointTailBounds

open Filter Finset
open scoped Topology

private noncomputable def oddMidpointApprox
    (c2 c4 c6 c8 c10 c12 c14 : ℝ) (k : ℕ) : ℝ :=
  let t : ℝ := 2 * (k : ℝ)
  c2 / t ^ 2 + c4 / t ^ 4 + c6 / t ^ 6 + c8 / t ^ 8 +
    c10 / t ^ 10 + c12 / t ^ 12 + c14 / t ^ 14

private lemma tendsto_oddMidpointApprox (c2 c4 c6 c8 c10 c12 c14 : ℝ) :
    Tendsto (oddMidpointApprox c2 c4 c6 c8 c10 c12 c14) atTop (𝓝 0) := by
  have hp : ∀ {p : ℕ}, 1 ≤ p → Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ)) ^ p) atTop (𝓝 0) :=
    fun {p} hp ↦ by
      have hlin : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
      have hpow : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ)) ^ p) atTop atTop :=
        (tendsto_pow_atTop (by omega : p ≠ 0)).comp hlin
      exact (tendsto_inv_atTop_zero.comp hpow).congr fun _ ↦ by simp [one_div]
  have ht := (((((((hp (p := 2) (by omega)).const_mul c2).add
    ((hp (p := 4) (by omega)).const_mul c4)).add
    ((hp (p := 6) (by omega)).const_mul c6)).add
    ((hp (p := 8) (by omega)).const_mul c8)).add
    ((hp (p := 10) (by omega)).const_mul c10)).add
    ((hp (p := 12) (by omega)).const_mul c12)).add
    ((hp (p := 14) (by omega)).const_mul c14)
  norm_num at ht
  exact ht.congr fun _ ↦ by dsimp only [oddMidpointApprox]; ring

private lemma oddMidpointApprox_le_oddZetaTail {s N : ℕ} (hs : 2 ≤ s) (hN : 1 ≤ N)
    (c2 c4 c6 c8 c10 c12 c14 : ℝ)
    (hstep : ∀ m : ℕ,
      oddMidpointApprox c2 c4 c6 c8 c10 c12 c14 (m + 1) -
        oddMidpointApprox c2 c4 c6 c8 c10 c12 c14 (m + 2) ≤
        1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ s) :
    oddMidpointApprox c2 c4 c6 c8 c10 c12 c14 N ≤ oddZetaTail s N := by
  refine le_oddZetaTail_of_tendsto_zero_of_sub_le hs
    (tendsto_oddMidpointApprox c2 c4 c6 c8 c10 c12 c14) fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hN hk)
  exact hstep m

private lemma oddZetaTail_le_oddMidpointApprox {s N : ℕ} (hs : 2 ≤ s) (hN : 1 ≤ N)
    (c2 c4 c6 c8 c10 c12 c14 : ℝ)
    (hstep : ∀ m : ℕ,
      1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ s ≤
        oddMidpointApprox c2 c4 c6 c8 c10 c12 c14 (m + 1) -
          oddMidpointApprox c2 c4 c6 c8 c10 c12 c14 (m + 2)) :
    oddZetaTail s N ≤ oddMidpointApprox c2 c4 c6 c8 c10 c12 c14 N := by
  refine oddZetaTail_le_of_tendsto_zero_of_le_sub hs
    (tendsto_oddMidpointApprox c2 c4 c6 c8 c10 c12 c14) fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hN hk)
  exact hstep m

/-- Twelfth-order midpoint rational lower bound on `Harmonic.oddZetaTail` at $s = 3$ for all
$N \ge 1$. -/
theorem le_oddZetaTail_three {N : ℕ} (hN : 1 ≤ N) :
    1 / 4 / (2 * (N : ℝ)) ^ 2 - 1 / 4 / (2 * (N : ℝ)) ^ 4 +
      7 / 12 / (2 * (N : ℝ)) ^ 6 - 31 / 12 / (2 * (N : ℝ)) ^ 8 +
      381 / 20 / (2 * (N : ℝ)) ^ 10 - 2555 / 12 / (2 * (N : ℝ)) ^ 12 ≤
      oddZetaTail 3 N := by
  refine (oddMidpointApprox_le_oddZetaTail (by omega) hN (1 / 4) (-1 / 4) (7 / 12) (-31 / 12)
    (381 / 20) (-2555 / 12) 0 fun m ↦ ?_).trans_eq' (by dsimp only [oddMidpointApprox]; ring)
  dsimp only [oddMidpointApprox]; push_cast; rw [← sub_nonneg]; field_simp; ring_nf; positivity

/-- Fourteenth-order midpoint rational upper bound on `Harmonic.oddZetaTail` at $s = 3$ for all
$N \ge 1$. -/
theorem oddZetaTail_three_le {N : ℕ} (hN : 1 ≤ N) :
    oddZetaTail 3 N ≤
      1 / 4 / (2 * (N : ℝ)) ^ 2 - 1 / 4 / (2 * (N : ℝ)) ^ 4 +
        7 / 12 / (2 * (N : ℝ)) ^ 6 - 31 / 12 / (2 * (N : ℝ)) ^ 8 +
        381 / 20 / (2 * (N : ℝ)) ^ 10 - 2555 / 12 / (2 * (N : ℝ)) ^ 12 +
        1414477 / 420 / (2 * (N : ℝ)) ^ 14 := by
  refine (oddZetaTail_le_oddMidpointApprox (by omega) hN (1 / 4) (-1 / 4) (7 / 12) (-31 / 12)
    (381 / 20) (-2555 / 12) (1414477 / 420) fun m ↦ ?_).trans_eq
    (by dsimp only [oddMidpointApprox]; ring)
  dsimp only [oddMidpointApprox]; push_cast; rw [← sub_nonneg]; field_simp; ring_nf; positivity

/-- Fourteenth-order midpoint rational lower bound on `Harmonic.oddZetaTail` at $s = 5$ for all
$N \ge 1$. -/
theorem le_oddZetaTail_five {N : ℕ} (hN : 1 ≤ N) :
    1 / 8 / (2 * (N : ℝ)) ^ 4 - 5 / 12 / (2 * (N : ℝ)) ^ 6 +
      49 / 24 / (2 * (N : ℝ)) ^ 8 - 31 / 2 / (2 * (N : ℝ)) ^ 10 +
      1397 / 8 / (2 * (N : ℝ)) ^ 12 - 33215 / 12 / (2 * (N : ℝ)) ^ 14 ≤
      oddZetaTail 5 N := by
  refine (oddMidpointApprox_le_oddZetaTail (by omega) hN 0 (1 / 8) (-5 / 12) (49 / 24) (-31 / 2)
    (1397 / 8) (-33215 / 12) fun m ↦ ?_).trans_eq' (by dsimp only [oddMidpointApprox]; ring)
  dsimp only [oddMidpointApprox]; push_cast; rw [← sub_nonneg]; field_simp; ring_nf; positivity

/-- Twelfth-order midpoint rational upper bound on `Harmonic.oddZetaTail` at $s = 5$ for all
$N \ge 1$. -/
theorem oddZetaTail_five_le {N : ℕ} (hN : 1 ≤ N) :
    oddZetaTail 5 N ≤
      1 / 8 / (2 * (N : ℝ)) ^ 4 - 5 / 12 / (2 * (N : ℝ)) ^ 6 +
        49 / 24 / (2 * (N : ℝ)) ^ 8 - 31 / 2 / (2 * (N : ℝ)) ^ 10 +
        1397 / 8 / (2 * (N : ℝ)) ^ 12 := by
  refine (oddZetaTail_le_oddMidpointApprox (by omega) hN 0 (1 / 8) (-5 / 12) (49 / 24) (-31 / 2)
    (1397 / 8) 0 fun m ↦ ?_).trans_eq (by dsimp only [oddMidpointApprox]; ring)
  dsimp only [oddMidpointApprox]; push_cast; rw [← sub_nonneg]; field_simp; ring_nf; positivity

/-- Twelfth-order midpoint rational lower bound on `Harmonic.oddZetaTail` at $s = 7$ for all
$N \ge 1$. -/
theorem le_oddZetaTail_seven {N : ℕ} (hN : 1 ≤ N) :
    1 / 12 / (2 * (N : ℝ)) ^ 6 - 7 / 12 / (2 * (N : ℝ)) ^ 8 +
      49 / 10 / (2 * (N : ℝ)) ^ 10 - 341 / 6 / (2 * (N : ℝ)) ^ 12 ≤
      oddZetaTail 7 N := by
  refine (oddMidpointApprox_le_oddZetaTail (by omega) hN 0 0 (1 / 12) (-7 / 12) (49 / 10) (-341 / 6)
    0 fun m ↦ ?_).trans_eq' (by dsimp only [oddMidpointApprox]; ring)
  dsimp only [oddMidpointApprox]; push_cast; rw [← sub_nonneg]; field_simp; ring_nf; positivity

/-- Fourteenth-order midpoint rational upper bound on `Harmonic.oddZetaTail` at $s = 7$ for all
$N \ge 1$. -/
theorem oddZetaTail_seven_le {N : ℕ} (hN : 1 ≤ N) :
    oddZetaTail 7 N ≤
      1 / 12 / (2 * (N : ℝ)) ^ 6 - 7 / 12 / (2 * (N : ℝ)) ^ 8 +
        49 / 10 / (2 * (N : ℝ)) ^ 10 - 341 / 6 / (2 * (N : ℝ)) ^ 12 +
        18161 / 20 / (2 * (N : ℝ)) ^ 14 := by
  refine (oddZetaTail_le_oddMidpointApprox (by omega) hN 0 0 (1 / 12) (-7 / 12) (49 / 10) (-341 / 6)
    (18161 / 20) fun m ↦ ?_).trans_eq (by dsimp only [oddMidpointApprox]; ring)
  dsimp only [oddMidpointApprox]; push_cast; rw [← sub_nonneg]; field_simp; ring_nf; positivity

/-- Fourteenth-order midpoint rational lower bound on `Harmonic.oddZetaTail` at $s = 9$ for all
$N \ge 1$. -/
theorem le_oddZetaTail_nine {N : ℕ} (hN : 1 ≤ N) :
    1 / 16 / (2 * (N : ℝ)) ^ 8 - 3 / 4 / (2 * (N : ℝ)) ^ 10 +
      77 / 8 / (2 * (N : ℝ)) ^ 12 - 4433 / 28 / (2 * (N : ℝ)) ^ 14 ≤
      oddZetaTail 9 N := by
  refine (oddMidpointApprox_le_oddZetaTail (by omega) hN 0 0 0 (1 / 16) (-3 / 4) (77 / 8)
    (-4433 / 28) fun m ↦ ?_).trans_eq' (by dsimp only [oddMidpointApprox]; ring)
  dsimp only [oddMidpointApprox]; push_cast; rw [← sub_nonneg]; field_simp; ring_nf; positivity

/-- Twelfth-order midpoint rational upper bound on `Harmonic.oddZetaTail` at $s = 9$ for all
$N \ge 1$. -/
theorem oddZetaTail_nine_le {N : ℕ} (hN : 1 ≤ N) :
    oddZetaTail 9 N ≤
      1 / 16 / (2 * (N : ℝ)) ^ 8 - 3 / 4 / (2 * (N : ℝ)) ^ 10 +
        77 / 8 / (2 * (N : ℝ)) ^ 12 := by
  refine (oddZetaTail_le_oddMidpointApprox (by omega) hN 0 0 0 (1 / 16) (-3 / 4) (77 / 8) 0
    fun m ↦ ?_).trans_eq (by dsimp only [oddMidpointApprox]; ring)
  dsimp only [oddMidpointApprox]; push_cast; rw [← sub_nonneg]; field_simp; ring_nf; positivity

end OddZetaMidpointTailBounds

/-! ### Certified Decimal Enclosures for Odd Zeta Values -/

section OddZetaDecimalEnclosures

open Finset

private lemma oddZeta_gt_of_le_oddZetaTail {s m : ℕ} (hs : 2 ≤ s) {lo b : ℝ}
    (htail : b ≤ oddZetaTail s (m + m))
    (hnum : lo < ((∑ k ∈ range m, 1 / (2 * (k : ℝ) + 1) ^ s) +
      ∑ k ∈ range m, 1 / (2 * ((m + k : ℕ) : ℝ) + 1) ^ s) + b) :
    lo < oddZeta s := by
  rw [oddZeta_eq_sum_range_add_oddZetaTail hs (m + m), sum_range_add]
  linarith

private lemma oddZeta_lt_of_oddZetaTail_le {s m : ℕ} (hs : 2 ≤ s) {hi b : ℝ}
    (htail : oddZetaTail s (m + m) ≤ b)
    (hnum : ((∑ k ∈ range m, 1 / (2 * (k : ℝ) + 1) ^ s) +
      ∑ k ∈ range m, 1 / (2 * ((m + k : ℕ) : ℝ) + 1) ^ s) + b < hi) :
    oddZeta s < hi := by
  rw [oddZeta_eq_sum_range_add_oddZetaTail hs (m + m), sum_range_add]
  linarith

private lemma oddZeta_three_gt_d21 :
    (1051799790264644999723 : ℝ) / 10 ^ 21 < oddZeta 3 :=
  oddZeta_gt_of_le_oddZetaTail (by omega) (le_oddZetaTail_three (N := 14 + 14) (by omega))
    (by norm_num [sum_range_succ])

private lemma oddZeta_three_lt_d21 :
    oddZeta 3 < (1051799790264644999725 : ℝ) / 10 ^ 21 :=
  oddZeta_lt_of_oddZetaTail_le (by omega) (oddZetaTail_three_le (N := 14 + 14) (by omega))
    (by norm_num [sum_range_succ])

private lemma oddZeta_five_gt_d21 :
    (1004523762795139616133 : ℝ) / 10 ^ 21 < oddZeta 5 :=
  oddZeta_gt_of_le_oddZetaTail (by omega) (le_oddZetaTail_five (N := 13 + 13) (by omega))
    (by norm_num [sum_range_succ])

private lemma oddZeta_five_lt_d21 :
    oddZeta 5 < (1004523762795139616137 : ℝ) / 10 ^ 21 :=
  oddZeta_lt_of_oddZetaTail_le (by omega) (oddZetaTail_five_le (N := 13 + 13) (by omega))
    (by norm_num [sum_range_succ])

private lemma oddZeta_seven_gt_d21 :
    (1000471548652376554752 : ℝ) / 10 ^ 21 < oddZeta 7 :=
  oddZeta_gt_of_le_oddZetaTail (by omega) (le_oddZetaTail_seven (N := 12 + 12) (by omega))
    (by norm_num [sum_range_succ])

private lemma oddZeta_seven_lt_d22 :
    oddZeta 7 < (10004715486523765547553 : ℝ) / 10 ^ 22 :=
  oddZeta_lt_of_oddZetaTail_le (by omega) (oddZetaTail_seven_le (N := 12 + 12) (by omega))
    (by norm_num [sum_range_succ])

private lemma oddZeta_nine_gt_d21 :
    (1000051345183843772592 : ℝ) / 10 ^ 21 < oddZeta 9 :=
  oddZeta_gt_of_le_oddZetaTail (by omega) (le_oddZetaTail_nine (N := 13 + 13) (by omega))
    (by norm_num [sum_range_succ])

private lemma oddZeta_nine_lt_d21 :
    oddZeta 9 < (1000051345183843772593 : ℝ) / 10 ^ 21 :=
  oddZeta_lt_of_oddZetaTail_le (by omega) (oddZetaTail_nine_le (N := 13 + 13) (by omega))
    (by norm_num [sum_range_succ])

/-- Certified $10^{-20}$ rational lower bound on `Harmonic.oddZeta` at $3$. -/
theorem oddZeta_three_gt_d20 :
    (105179979026464499972 : ℝ) / 10 ^ 20 < oddZeta 3  := by linarith [oddZeta_three_gt_d21]

/-- Certified $10^{-20}$ rational upper bound on `Harmonic.oddZeta` at $3$. -/
theorem oddZeta_three_lt_d20 :
    oddZeta 3 < (105179979026464499973 : ℝ) / 10 ^ 20  := by linarith [oddZeta_three_lt_d21]

/-- Certified $10^{-20}$ rational lower bound on $\mathrm{Re}\,\zeta(3)$. -/
theorem riemannZeta_three_re_gt_d20 :
    (120205690315959428539 : ℝ) / 10 ^ 20 < (riemannZeta 3).re := by
  have h := oddZeta_three_gt_d21
  rw [oddZeta_def] at h; norm_num at h; linarith

/-- Certified $10^{-20}$ rational upper bound on $\mathrm{Re}\,\zeta(3)$. -/
theorem riemannZeta_three_re_lt_d20 :
    (riemannZeta 3).re < (120205690315959428540 : ℝ) / 10 ^ 20 := by
  have h := oddZeta_three_lt_d21
  rw [oddZeta_def] at h; norm_num at h; linarith

/-- Certified $10^{-19}$ rational lower bound on $\mathrm{Re}\,\zeta(3)$. -/
theorem riemannZeta_three_re_gt_d19 :
    (12020569031595942853 : ℝ) / 10 ^ 19 < (riemannZeta 3).re := by
  linarith [riemannZeta_three_re_gt_d20]

/-- Certified $10^{-19}$ rational upper bound on $\mathrm{Re}\,\zeta(3)$. -/
theorem riemannZeta_three_re_lt_d19 :
    (riemannZeta 3).re < (12020569031595942854 : ℝ) / 10 ^ 19 := by
  linarith [riemannZeta_three_re_lt_d20]

/-- Certified $10^{-20}$ rational lower bound on `Harmonic.oddZeta` at $5$. -/
theorem oddZeta_five_gt_d20 :
    (100452376279513961613 : ℝ) / 10 ^ 20 < oddZeta 5  := by linarith [oddZeta_five_gt_d21]

/-- Certified $10^{-20}$ rational upper bound on `Harmonic.oddZeta` at $5$. -/
theorem oddZeta_five_lt_d20 :
    oddZeta 5 < (100452376279513961614 : ℝ) / 10 ^ 20  := by linarith [oddZeta_five_lt_d21]

/-- Certified $10^{-20}$ rational lower bound on $\mathrm{Re}\,\zeta(5)$. -/
theorem riemannZeta_five_re_gt_d20 :
    (103692775514336992633 : ℝ) / 10 ^ 20 < (riemannZeta 5).re := by
  have h := oddZeta_five_gt_d21
  rw [oddZeta_def] at h; norm_num at h; linarith

/-- Certified $10^{-20}$ rational upper bound on $\mathrm{Re}\,\zeta(5)$. -/
theorem riemannZeta_five_re_lt_d20 :
    (riemannZeta 5).re < (103692775514336992634 : ℝ) / 10 ^ 20 := by
  have h := oddZeta_five_lt_d21
  rw [oddZeta_def] at h; norm_num at h; linarith

/-- Certified $10^{-19}$ rational lower bound on $\mathrm{Re}\,\zeta(5)$. -/
theorem riemannZeta_five_re_gt_d19 :
    (10369277551433699263 : ℝ) / 10 ^ 19 < (riemannZeta 5).re := by
  linarith [riemannZeta_five_re_gt_d20]

/-- Certified $10^{-19}$ rational upper bound on $\mathrm{Re}\,\zeta(5)$. -/
theorem riemannZeta_five_re_lt_d19 :
    (riemannZeta 5).re < (10369277551433699264 : ℝ) / 10 ^ 19 := by
  linarith [riemannZeta_five_re_lt_d20]

/-- Certified $10^{-20}$ rational lower bound on `Harmonic.oddZeta` at $7$. -/
theorem oddZeta_seven_gt_d20 :
    (100047154865237655475 : ℝ) / 10 ^ 20 < oddZeta 7  := by linarith [oddZeta_seven_gt_d21]

/-- Certified $10^{-20}$ rational upper bound on `Harmonic.oddZeta` at $7$. -/
theorem oddZeta_seven_lt_d20 :
    oddZeta 7 < (100047154865237655476 : ℝ) / 10 ^ 20  := by linarith [oddZeta_seven_lt_d22]

/-- Certified $10^{-20}$ rational lower bound on $\mathrm{Re}\,\zeta(7)$. -/
theorem riemannZeta_seven_re_gt_d20 :
    (100834927738192282683 : ℝ) / 10 ^ 20 < (riemannZeta 7).re := by
  have h := oddZeta_seven_gt_d21
  rw [oddZeta_def] at h; norm_num at h; linarith

/-- Certified $10^{-20}$ rational upper bound on $\mathrm{Re}\,\zeta(7)$. -/
theorem riemannZeta_seven_re_lt_d20 :
    (riemannZeta 7).re < (100834927738192282684 : ℝ) / 10 ^ 20 := by
  have h := oddZeta_seven_lt_d22
  rw [oddZeta_def] at h; norm_num at h; linarith

/-- Certified $10^{-19}$ rational lower bound on $\mathrm{Re}\,\zeta(7)$. -/
theorem riemannZeta_seven_re_gt_d19 :
    (10083492773819228268 : ℝ) / 10 ^ 19 < (riemannZeta 7).re := by
  linarith [riemannZeta_seven_re_gt_d20]

/-- Certified $10^{-19}$ rational upper bound on $\mathrm{Re}\,\zeta(7)$. -/
theorem riemannZeta_seven_re_lt_d19 :
    (riemannZeta 7).re < (10083492773819228269 : ℝ) / 10 ^ 19 := by
  linarith [riemannZeta_seven_re_lt_d20]

/-- Certified $10^{-20}$ rational lower bound on `Harmonic.oddZeta` at $9$. -/
theorem oddZeta_nine_gt_d20 :
    (100005134518384377259 : ℝ) / 10 ^ 20 < oddZeta 9  := by linarith [oddZeta_nine_gt_d21]

/-- Certified $10^{-20}$ rational upper bound on `Harmonic.oddZeta` at $9$. -/
theorem oddZeta_nine_lt_d20 :
    oddZeta 9 < (100005134518384377260 : ℝ) / 10 ^ 20  := by linarith [oddZeta_nine_lt_d21]

/-- Certified $10^{-20}$ rational lower bound on $\mathrm{Re}\,\zeta(9)$. -/
theorem riemannZeta_nine_re_gt_d20 :
    (100200839282608221441 : ℝ) / 10 ^ 20 < (riemannZeta 9).re := by
  have h := oddZeta_nine_gt_d21
  rw [oddZeta_def] at h; norm_num at h; linarith

/-- Certified $10^{-20}$ rational upper bound on $\mathrm{Re}\,\zeta(9)$. -/
theorem riemannZeta_nine_re_lt_d20 :
    (riemannZeta 9).re < (100200839282608221442 : ℝ) / 10 ^ 20 := by
  have h := oddZeta_nine_lt_d21
  rw [oddZeta_def] at h; norm_num at h; linarith

/-- Certified $10^{-19}$ rational lower bound on $\mathrm{Re}\,\zeta(9)$. -/
theorem riemannZeta_nine_re_gt_d19 :
    (10020083928260822144 : ℝ) / 10 ^ 19 < (riemannZeta 9).re := by
  linarith [riemannZeta_nine_re_gt_d20]

/-- Certified $10^{-19}$ rational upper bound on $\mathrm{Re}\,\zeta(9)$. -/
theorem riemannZeta_nine_re_lt_d19 :
    (riemannZeta 9).re < (10020083928260822145 : ℝ) / 10 ^ 19 := by
  linarith [riemannZeta_nine_re_lt_d20]

end OddZetaDecimalEnclosures

/-! ### Certified Rational Enclosures for $\pi$ and Even Zeta Values -/

section EvenZetaEnclosures

/-- Certified $10^{-20}$ rational lower bound on $\pi$. -/
theorem pi_gt_d20_rat : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
  have h := Real.pi_gt_d20; norm_num at h; linarith

/-- Certified $10^{-20}$ rational upper bound on $\pi$. -/
theorem pi_lt_d20_rat : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
  have h := Real.pi_lt_d20; norm_num at h; linarith

/-- Certified rational lower bound on $\mathrm{Re}\,\zeta(2) = \frac{\pi^2}{6}$ from
`Harmonic.pi_gt_d20_rat`. -/
theorem riemannZeta_two_re_gt_sq_div_six :
    ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 2 / 6 < (riemannZeta 2).re := by
  rw [riemannZeta_two_re]
  have hp : ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ pi_gt_d20_rat (by norm_num) (by omega)
  linarith

/-- Certified rational upper bound on $\mathrm{Re}\,\zeta(2) = \frac{\pi^2}{6}$ from
`Harmonic.pi_lt_d20_rat`. -/
theorem riemannZeta_two_re_lt_sq_div_six :
    (riemannZeta 2).re < ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 2 / 6 := by
  rw [riemannZeta_two_re]
  have hp : Real.pi ^ 2 < ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 2 :=
    pow_lt_pow_left₀ pi_lt_d20_rat Real.pi_pos.le (by omega)
  linarith

/-- Certified rational lower bound on $\mathrm{Re}\,\zeta(4) = \frac{\pi^4}{90}$ from
`Harmonic.pi_gt_d20_rat`. -/
theorem riemannZeta_four_re_gt_pow_four_div_ninety :
    ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 4 / 90 < (riemannZeta 4).re := by
  rw [riemannZeta_four_re]
  have hp : ((314159265358979323846 : ℝ) / 10 ^ 20) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ pi_gt_d20_rat (by norm_num) (by omega)
  linarith

/-- Certified rational upper bound on $\mathrm{Re}\,\zeta(4) = \frac{\pi^4}{90}$ from
`Harmonic.pi_lt_d20_rat`. -/
theorem riemannZeta_four_re_lt_pow_four_div_ninety :
    (riemannZeta 4).re < ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 4 / 90 := by
  rw [riemannZeta_four_re]
  have hp : Real.pi ^ 4 < ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 4 :=
    pow_lt_pow_left₀ pi_lt_d20_rat Real.pi_pos.le (by omega)
  linarith

/-- Certified $10^{-20}$ decimal lower bound on $\mathrm{Re}\,\zeta(2)$. -/
theorem riemannZeta_two_re_gt_d20 :
    (164493406684822643646 : ℝ) / 10 ^ 20 < (riemannZeta 2).re :=
  lt_trans (by norm_num) riemannZeta_two_re_gt_sq_div_six

/-- Certified $10^{-20}$ decimal upper bound on $\mathrm{Re}\,\zeta(2)$. -/
theorem riemannZeta_two_re_lt_d20 :
    (riemannZeta 2).re < (164493406684822643649 : ℝ) / 10 ^ 20 :=
  lt_trans riemannZeta_two_re_lt_sq_div_six (by norm_num)

/-- Certified $10^{-20}$ decimal lower bound on `Harmonic.oddZeta` at $2$. -/
theorem oddZeta_two_gt_d20 :
    (123370055013616982735 : ℝ) / 10 ^ 20 < oddZeta 2 := by
  rw [oddZeta_two]
  have h := riemannZeta_two_re_gt_sq_div_six
  have hn : (123370055013616982735 : ℝ) / 10 ^ 20 <
      3 / 4 * (((314159265358979323846 : ℝ) / 10 ^ 20) ^ 2 / 6) := by norm_num
  linarith

/-- Certified $10^{-20}$ decimal upper bound on `Harmonic.oddZeta` at $2$. -/
theorem oddZeta_two_lt_d20 :
    oddZeta 2 < (123370055013616982737 : ℝ) / 10 ^ 20 := by
  rw [oddZeta_two]
  have h := riemannZeta_two_re_lt_sq_div_six
  have hn : 3 / 4 * (((314159265358979323847 : ℝ) / 10 ^ 20) ^ 2 / 6) <
      (123370055013616982737 : ℝ) / 10 ^ 20 := by norm_num
  linarith

/-- Certified $10^{-20}$ decimal lower bound on $\mathrm{Re}\,\zeta(4)$. -/
theorem riemannZeta_four_re_gt_d20 :
    (108232323371113819151 : ℝ) / 10 ^ 20 < (riemannZeta 4).re :=
  lt_trans (by norm_num) riemannZeta_four_re_gt_pow_four_div_ninety

/-- Certified $10^{-20}$ decimal upper bound on $\mathrm{Re}\,\zeta(4)$. -/
theorem riemannZeta_four_re_lt_d20 :
    (riemannZeta 4).re < (108232323371113819153 : ℝ) / 10 ^ 20 :=
  lt_trans riemannZeta_four_re_lt_pow_four_div_ninety (by norm_num)

/-- Certified $10^{-20}$ decimal lower bound on `Harmonic.oddZeta` at $4$. -/
theorem oddZeta_four_gt_d20 :
    (101467803160419205454 : ℝ) / 10 ^ 20 < oddZeta 4 := by
  rw [oddZeta_four]
  have h := riemannZeta_four_re_gt_pow_four_div_ninety
  have hn : (101467803160419205454 : ℝ) / 10 ^ 20 <
      15 / 16 * (((314159265358979323846 : ℝ) / 10 ^ 20) ^ 4 / 90) := by norm_num
  linarith

/-- Certified $10^{-20}$ decimal upper bound on `Harmonic.oddZeta` at $4$. -/
theorem oddZeta_four_lt_d20 :
    oddZeta 4 < (101467803160419205456 : ℝ) / 10 ^ 20 := by
  rw [oddZeta_four]
  have h := riemannZeta_four_re_lt_pow_four_div_ninety
  have hn : 15 / 16 * (((314159265358979323847 : ℝ) / 10 ^ 20) ^ 4 / 90) <
      (101467803160419205456 : ℝ) / 10 ^ 20 := by norm_num
  linarith

end EvenZetaEnclosures

end Harmonic
