/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Cutting-Plane Contraction Recurrences, Cycle Complexity, and Tail Averaging

Domain-agnostic scalar analysis for proximal bundle and cutting-plane optimization methods under
standard Lean axioms: one-step quadratic-linear lower bounds, contracting affine-geometric
recurrences, proximal bundle contraction rates and sharp logarithmic stopping-index bounds,
second-half and full-horizon proximal telescoping averages, and explicit iteration-complexity
thresholds.

## Main definitions

- `PaperLib.Optimization.geomDecayStep`: contracting affine-geometric recurrence sequence
  $s_{n+1} = \tau s_n + (1 - \tau) b_{n+1}$.
- `PaperLib.Optimization.bundleRate`: proximal bundle null-step contraction factor
  $\theta K / (\theta K + 1)$.
- `PaperLib.Optimization.minGeomSteps`: minimal positive geometric stopping index $m \ge 1$
  achieving $A \tau^m \le C$.

## Main results

- Quadratic-linear bounds & recurrences:
  `PaperLib.Optimization.neg_sq_div_two_mul_le_half_mul_sq_sub`,
  `PaperLib.Optimization.half_mul_sq_sub_at_div`,
  `PaperLib.Optimization.half_mul_sq_sub_eq_neg_sq_div_two_mul_iff`,
  `PaperLib.Optimization.neg_add_sq_div_le_half_mul_sq_sub`,
  `PaperLib.Optimization.geomDecayStep_eq`, `PaperLib.Optimization.le_geomDecayStep_of_rec`,
  `PaperLib.Optimization.geomDecayStep_mono`,
  `PaperLib.Optimization.le_pow_mul_add_one_sub_mul_sum_of_rec`,
  `PaperLib.Optimization.one_sub_mul_sum_pow_Icc_eq`,
  `PaperLib.Optimization.one_sub_mul_sum_pow_Icc_nonneg`,
  `PaperLib.Optimization.one_sub_mul_sum_pow_Icc_le_one`,
  `PaperLib.Optimization.one_sub_mul_sum_pow_Icc_add_two_le_one`.
- Contraction rate & stopping-index bounds:
  `PaperLib.Optimization.one_sub_le_log_inv`,
  `PaperLib.Optimization.exists_one_le_and_mul_pow_le`,
  `PaperLib.Optimization.minGeomSteps_le_iff`,
  `PaperLib.Optimization.monotoneOn_log_div_add_one`,
  `PaperLib.Optimization.strictConcaveOn_log_div_add_one`,
  `PaperLib.Optimization.concaveOn_log_div_add_one`,
  `PaperLib.Optimization.cast_minGeomSteps_add_one_le_log_add_two`,
  `PaperLib.Optimization.minGeomSteps_add_one_le_ceil_log_add_one`,
  `PaperLib.Optimization.minGeomSteps_zero_add_one_gt_ceil_log_add_one`,
  `PaperLib.Optimization.cast_minGeomSteps_add_one_gt_log_add_one_of_lt_one`,
  `PaperLib.Optimization.exists_pos_cast_minGeomSteps_add_one_gt_log_add_one`.
- Tail averaging & complexity thresholds:
  `PaperLib.Optimization.log_four_le_three_halves`,
  `PaperLib.Optimization.sum_sub_pred_Icc`,
  `PaperLib.Optimization.sum_inv_Icc_half_le_log_four`,
  `PaperLib.Optimization.sum_inv_Icc_half_le_three_halves`,
  `PaperLib.Optimization.sum_inv_Icc_one_le_log_add_one`,
  `PaperLib.Optimization.half_le_cast_sub_half`,
  `PaperLib.Optimization.card_Icc_half_add_one`,
  `PaperLib.Optimization.natCeil_half_eq_sub_half`,
  `PaperLib.Optimization.tail_avg_sub_le_of_prox_telescoping_exact`,
  `PaperLib.Optimization.tail_avg_sub_le_of_prox_telescoping`,
  `PaperLib.Optimization.tail_avg_sub_le_of_prox_telescoping_sq`,
  `PaperLib.Optimization.full_avg_sub_le_of_prox_telescoping`,
  `PaperLib.Optimization.full_avg_sub_le_of_prox_telescoping_const`,
  `PaperLib.Optimization.div_lt_of_floor_add_one_le`,
  `PaperLib.Optimization.div_lt_of_eq_floor_add_one`,
  `PaperLib.Optimization.div_le_of_eq_floor_add_one`,
  `PaperLib.Optimization.div_add_sq_div_sq_lt_of_floor_add_one_le`,
  `PaperLib.Optimization.div_add_sq_div_sq_lt_of_eq_floor_add_one`,
  `PaperLib.Optimization.div_add_sq_div_sq_le_of_eq_floor_add_one`.

## References

- J. E. Kelley, *The Cutting-Plane Method for Solving Convex Programs*,
  Journal of the Society for Industrial and Applied Mathematics (1960),
  DOI: `10.1137/0108053`.
- K. C. Kiwiel, *Methods of Descent for Nondifferentiable Optimization*, Springer (1985),
  DOI: `10.1007/bfb0074500`.
- K. C. Kiwiel, *A Proximal Bundle Method with Approximate Subgradient Linearizations*,
  SIAM Journal on Optimization (2006), DOI: `10.1137/040603929`.
- J. F. Bonnans, J. C. Gilbert, C. Lemaréchal, and C. A. Sagastizábal, *Numerical Optimization*,
  Springer (2006), DOI: `10.1007/978-3-540-35447-5`.
- W. de Oliveira, C. Sagastizábal, and C. Lemaréchal, *Convex proximal bundle methods in depth:
  a unified analysis for inexact oracles*, Mathematical Programming (2014),
  DOI: `10.1007/s10107-014-0809-6`.
- Y. Nesterov, *Lectures on Convex Optimization*, Springer (2018),
  DOI: `10.1007/978-3-319-91578-4`.
-/

public section

open Finset Set

namespace PaperLib.Optimization

/-! ### Quadratic-Linear Lower Bounds and Affine-Geometric Recurrences -/

section QuadLinAndRecurrence

/-- One-step Young/Fenchel quadratic-linear lower bound: for $\alpha > 0$ and $c, d \in \mathbb{R}$,
$-c^2 / (2\alpha) \le (\alpha / 2) d^2 - c d$. -/
theorem neg_sq_div_two_mul_le_half_mul_sq_sub {α : ℝ} (hα : 0 < α) (c d : ℝ) :
    -(c ^ 2) / (2 * α) ≤ (α / 2) * d ^ 2 - c * d := by
  rw [div_le_iff₀ (show 0 < 2 * α by positivity)]
  nlinarith [sq_nonneg (α * d - c)]

/-- Exact attainment of the quadratic-linear lower bound at $d = c / \alpha$ for $\alpha \ne 0$. -/
theorem half_mul_sq_sub_at_div {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    (α / 2) * (c / α) ^ 2 - c * (c / α) = -(c ^ 2) / (2 * α) := by
  field_simp [hα]; ring

/-- Equality characterization for `neg_sq_div_two_mul_le_half_mul_sq_sub`: for $\alpha > 0$,
$(\alpha / 2) d^2 - c d = -c^2 / (2\alpha)$ if and only if $d = c / \alpha$. -/
theorem half_mul_sq_sub_eq_neg_sq_div_two_mul_iff {α : ℝ} (hα : 0 < α) (c d : ℝ) :
    (α / 2) * d ^ 2 - c * d = -(c ^ 2) / (2 * α) ↔ d = c / α := by
  constructor
  · intro heq
    have hmul : (2 * α) * ((α / 2) * d ^ 2 - c * d) = -(c ^ 2) := by rw [heq]; field_simp [hα.ne']
    have hlin : α * d - c = 0 := sq_eq_zero_iff.mp (by nlinarith)
    exact eq_div_of_mul_eq hα.ne' (by linarith)
  · rintro rfl; exact half_mul_sq_sub_at_div hα.ne' c

/-- Split quadratic-linear lower bound: for $\alpha > 0$ and $a, b, d \in \mathbb{R}$,
$-(a^2 + b^2) / \alpha \le (\alpha / 2) d^2 - (a + b) d$. -/
theorem neg_add_sq_div_le_half_mul_sq_sub {α : ℝ} (hα : 0 < α) (a b d : ℝ) :
    -(a ^ 2 + b ^ 2) / α ≤ (α / 2) * d ^ 2 - (a + b) * d := by
  refine (le_trans ?_ (neg_sq_div_two_mul_le_half_mul_sq_sub hα (a + b) d))
  rw [div_le_div_iff₀ hα (by positivity)]
  nlinarith [sq_nonneg (a - b)]

/-- Contracting affine-geometric recurrence sequence: $s_0 = t_0$ and
$s_{n+1} = \tau s_n + (1 - \tau) b_{n+1}$. -/
def geomDecayStep (τ t₀ : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => t₀
  | n + 1 => τ * geomDecayStep τ t₀ b n + (1 - τ) * b (n + 1)

/-- Definitional unfolding of `geomDecayStep`. -/
theorem geomDecayStep_def (τ t₀ : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    geomDecayStep τ t₀ b n = match n with
      | 0 => t₀
      | k + 1 => τ * geomDecayStep τ t₀ b k + (1 - τ) * b (k + 1) := by
  cases n <;> rfl

@[simp, grind =]
theorem geomDecayStep_zero (τ t₀ : ℝ) (b : ℕ → ℝ) : geomDecayStep τ t₀ b 0 = t₀ := by rfl

@[simp, grind =]
theorem geomDecayStep_succ (τ t₀ : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    geomDecayStep τ t₀ b (n + 1) = τ * geomDecayStep τ t₀ b n + (1 - τ) * b (n + 1) := by rfl

private theorem Icc_succ_eq_insert {a b : ℕ} (h : a ≤ b) :
    Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Closed-form geometric-weight expansion of `geomDecayStep`:
$s_n = \tau^n t_0 + (1 - \tau) \sum_{i=1}^{n} \tau^{n - i} b_i$. -/
theorem geomDecayStep_eq (τ t₀ : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    geomDecayStep τ t₀ b n =
      τ ^ n * t₀ + (1 - τ) * ∑ i ∈ Finset.Icc 1 n, τ ^ (n - i) * b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geomDecayStep_succ, ih, Icc_succ_eq_insert (Nat.zero_le n),
      Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul]
    have hsum :
        ∑ i ∈ Finset.Icc 1 n, τ ^ (n + 1 - i) * b i =
          τ * ∑ i ∈ Finset.Icc 1 n, τ ^ (n - i) * b i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ']; ring
    rw [hsum, pow_succ']; ring

/-- Geometric weight sum identity on an integer interval: for all $i_0 \le j$ and
$\tau \in \mathbb{R}$,
$(1 - \tau) \sum_{i = i_0 + 1}^{j} \tau^{j - i} = 1 - \tau^{j - i_0}$. -/
theorem one_sub_mul_sum_pow_Icc_eq (τ : ℝ) {i₀ j : ℕ} (h : i₀ ≤ j) :
    (1 - τ) * ∑ i ∈ Finset.Icc (i₀ + 1) j, τ ^ (j - i) = 1 - τ ^ (j - i₀) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Icc_succ_eq_insert hj, Finset.sum_insert (by simp), Nat.sub_self, pow_zero]
    have hsum :
        ∑ i ∈ Finset.Icc (i₀ + 1) j, τ ^ (j + 1 - i) =
          τ * ∑ i ∈ Finset.Icc (i₀ + 1) j, τ ^ (j - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ j := (Finset.mem_Icc.mp hi).2
      rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ']
    rw [hsum, mul_add, mul_one, ← mul_assoc, mul_comm (1 - τ) τ, mul_assoc, ih,
      show j + 1 - i₀ = (j - i₀) + 1 by omega, pow_succ']
    ring

/-- Closed form of `geomDecayStep` for a constant driving sequence. -/
theorem geomDecayStep_const (τ t₀ c : ℝ) (n : ℕ) :
    geomDecayStep τ t₀ (fun _ ↦ c) n = τ ^ n * t₀ + (1 - τ ^ n) * c := by
  rw [geomDecayStep_eq, ← Finset.sum_mul, ← mul_assoc]
  simpa using congrArg (fun x ↦ τ ^ n * t₀ + x * c) (one_sub_mul_sum_pow_Icc_eq τ (Nat.zero_le n))

/-- Comparison principle for `geomDecayStep`: any sequence $t$ with $t_0 \le s_0$ satisfying
$t_{k+1} \le \tau t_k + (1 - \tau) b_{k+1}$ for all $k < n$ with $\tau \ge 0$ satisfies
$t_n \le \mathrm{geomDecayStep}(\tau, s_0, b, n)$. -/
theorem le_geomDecayStep_of_rec {τ t₀ : ℝ} {t b : ℕ → ℝ} {n : ℕ}
    (hτ : 0 ≤ τ) (h0 : t 0 ≤ t₀)
    (hrec : ∀ k, k < n → t (k + 1) ≤ τ * t k + (1 - τ) * b (k + 1)) :
    t n ≤ geomDecayStep τ t₀ b n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [geomDecayStep_succ]
    linarith [mul_le_mul_of_nonneg_left (ih fun k hk ↦ hrec k (Nat.lt_succ_of_lt hk)) hτ,
      hrec n (Nat.lt_succ_self n)]

/-- Monotonicity of `geomDecayStep` in the initial value and driving sequence when
$0 \le \tau \le 1$. -/
theorem geomDecayStep_mono {τ t₀ t₀' : ℝ} {b b' : ℕ → ℝ} {n : ℕ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ht₀ : t₀ ≤ t₀')
    (hb : ∀ i ∈ Finset.Icc 1 n, b i ≤ b' i) :
    geomDecayStep τ t₀ b n ≤ geomDecayStep τ t₀' b' n := by
  refine le_geomDecayStep_of_rec hτ0 (by simpa using ht₀) fun k hk ↦ ?_
  rw [geomDecayStep_succ]
  linarith [mul_le_mul_of_nonneg_left
    (hb (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (sub_nonneg.mpr hτ1)]

/-- Interval comparison principle for affine-geometric recurrences: if $\tau \ge 0$ and
$t_j \le \tau t_{j-1} + (1 - \tau) b_j$ for all $i_0 < j \le j_1$, then for every
$i_0 \le j \le j_1$,
$t_j \le \tau^{j - i_0} t_{i_0} + (1 - \tau) \sum_{i = i_0 + 1}^{j} \tau^{j - i} b_i$. -/
theorem le_pow_mul_add_one_sub_mul_sum_of_rec {τ : ℝ} {t b : ℕ → ℝ} {i₀ j₁ : ℕ}
    (hτ : 0 ≤ τ)
    (hrec : ∀ j, i₀ < j → j ≤ j₁ → t j ≤ τ * t (j - 1) + (1 - τ) * b j) :
    ∀ j, i₀ ≤ j → j ≤ j₁ →
      t j ≤ τ ^ (j - i₀) * t i₀ +
        (1 - τ) * ∑ i ∈ Finset.Icc (i₀ + 1) j, τ ^ (j - i) * b i := by
  intro j hij hjj₁
  set n := j - i₀
  have hshift := le_geomDecayStep_of_rec (τ := τ) (t₀ := t i₀)
    (t := fun k ↦ t (i₀ + k)) (b := fun k ↦ b (i₀ + k)) (n := n) hτ (by simp)
    (fun k hk ↦ by
      simpa [show i₀ + (k + 1) - 1 = i₀ + k by omega] using
        hrec (i₀ + (k + 1)) (by omega) (by omega))
  rw [geomDecayStep_eq] at hshift
  have hsum :
      ∑ k ∈ Finset.Icc 1 n, τ ^ (n - k) * b (i₀ + k) =
        ∑ i ∈ Finset.Icc (i₀ + 1) j, τ ^ (j - i) * b i :=
    Finset.sum_bij (fun k _ ↦ i₀ + k)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hk; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - i₀, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hi; omega),
        by simp only [Finset.mem_Icc] at hi; omega⟩)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [show j - (i₀ + k) = n - k by omega])
  rwa [Nat.add_sub_of_le hij, hsum] at hshift

/-- Nonnegativity of the geometric interval weights when $0 \le \tau \le 1$. -/
theorem one_sub_mul_sum_pow_Icc_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (i₀ j : ℕ) :
    0 ≤ (1 - τ) * ∑ i ∈ Finset.Icc (i₀ + 1) j, τ ^ (j - i) :=
  mul_nonneg (sub_nonneg.mpr hτ1) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hτ0 _)

/-- Upper bound $(1 - \tau) \sum_{i = i_0 + 1}^{j} \tau^{j - i} \le 1$ for $\tau \ge 0$. -/
theorem one_sub_mul_sum_pow_Icc_le_one {τ : ℝ} (hτ : 0 ≤ τ) (i₀ j : ℕ) :
    (1 - τ) * ∑ i ∈ Finset.Icc (i₀ + 1) j, τ ^ (j - i) ≤ 1 := by
  by_cases h : i₀ ≤ j
  · rw [one_sub_mul_sum_pow_Icc_eq τ h]; linarith [pow_nonneg hτ (j - i₀)]
  · simp [Finset.Icc_eq_empty (show ¬i₀ + 1 ≤ j by omega)]

/-- Shifted upper bound $(1 - \tau) \sum_{i = i_0 + 2}^{j} \tau^{j - i} \le 1$ for
$\tau \ge 0$. -/
theorem one_sub_mul_sum_pow_Icc_add_two_le_one {τ : ℝ} (hτ : 0 ≤ τ) (i₀ j : ℕ) :
    (1 - τ) * ∑ i ∈ Finset.Icc (i₀ + 2) j, τ ^ (j - i) ≤ 1 :=
  one_sub_mul_sum_pow_Icc_le_one hτ (i₀ + 1) j

end QuadLinAndRecurrence

/-! ### Bundle Contraction Rate and Logarithmic Stopping-Index Bounds -/

section CycleLogBound

/-- Proximal bundle null-step contraction factor $\tau = \frac{\theta K}{\theta K + 1}$. -/
noncomputable def bundleRate (θ : ℝ) (K : ℕ) : ℝ :=
  (θ * (K : ℝ)) / (θ * (K : ℝ) + 1)

/-- Definitional unfolding of `bundleRate`. -/
theorem bundleRate_def (θ : ℝ) (K : ℕ) :
    bundleRate θ K = (θ * (K : ℝ)) / (θ * (K : ℝ) + 1) := by rfl

@[simp, grind =]
theorem bundleRate_zero_left (K : ℕ) : bundleRate 0 K = 0 := by simp [bundleRate_def]

@[simp, grind =]
theorem bundleRate_zero_right (θ : ℝ) : bundleRate θ 0 = 0 := by simp [bundleRate_def]

/-- Nonnegativity of `bundleRate θ K` for $\theta \ge 0$. -/
theorem bundleRate_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (K : ℕ) : 0 ≤ bundleRate θ K := by
  rw [bundleRate_def]; positivity

/-- Positivity of `bundleRate θ K` for $\theta > 0$ and $K > 0$. -/
theorem bundleRate_pos {θ : ℝ} {K : ℕ} (hθ : 0 < θ) (hK : 0 < K) : 0 < bundleRate θ K := by
  rw [bundleRate_def]; have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK; positivity

/-- Strict contraction bound `bundleRate θ K < 1` for $\theta \ge 0$. -/
theorem bundleRate_lt_one {θ : ℝ} (hθ : 0 ≤ θ) (K : ℕ) : bundleRate θ K < 1 := by
  rw [bundleRate_def, div_lt_one (by positivity)]; linarith

/-- Complement identity $1 - \mathrm{bundleRate}(\theta, K) = (\theta K + 1)^{-1}$ for
$\theta \ge 0$. -/
theorem one_sub_bundleRate {θ : ℝ} (hθ : 0 ≤ θ) (K : ℕ) :
    1 - bundleRate θ K = 1 / (θ * (K : ℝ) + 1) := by
  rw [bundleRate_def]; have hden : θ * (K : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Positivity of $1 - \mathrm{bundleRate}(\theta, K)$ for $\theta \ge 0$. -/
theorem one_sub_bundleRate_pos {θ : ℝ} (hθ : 0 ≤ θ) (K : ℕ) : 0 < 1 - bundleRate θ K :=
  sub_pos.mpr (bundleRate_lt_one hθ K)

/-- Upper bound $1 - \mathrm{bundleRate}(\theta, K) \le (\theta K)^{-1}$ for $\theta > 0$
and $K > 0$. -/
theorem one_sub_bundleRate_le {θ : ℝ} {K : ℕ} (hθ : 0 < θ) (hK : 0 < K) :
    1 - bundleRate θ K ≤ 1 / (θ * (K : ℝ)) := by
  rw [one_sub_bundleRate hθ.le K]; have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Elementary logarithmic inequality $1 - \tau \le \log(\tau^{-1})$ for $\tau > 0$. -/
theorem one_sub_le_log_inv {τ : ℝ} (hτ : 0 < τ) : 1 - τ ≤ Real.log (τ⁻¹) := by
  simpa [inv_inv] using Real.one_sub_inv_le_log_of_pos (inv_pos.mpr hτ)

/-- Lower bound $(\theta K + 1)^{-1} \le \log(\mathrm{bundleRate}(\theta, K)^{-1})$ for
$\theta > 0$ and $K > 0$. -/
theorem one_div_add_one_le_log_inv_bundleRate {θ : ℝ} {K : ℕ} (hθ : 0 < θ) (hK : 0 < K) :
    1 / (θ * (K : ℝ) + 1) ≤ Real.log ((bundleRate θ K)⁻¹) := by
  rw [← one_sub_bundleRate hθ.le K]; exact one_sub_le_log_inv (bundleRate_pos hθ hK)

/-- Existence of a positive geometric stopping index: whenever $0 \le \tau < 1$, $C > 0$,
and $A \in \mathbb{R}$, there exists $m \ge 1$ with $A \tau^m \le C$. -/
theorem exists_one_le_and_mul_pow_le {τ C : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hC : 0 < C)
    (A : ℝ) : ∃ m : ℕ, 1 ≤ m ∧ A * τ ^ m ≤ C := by
  by_cases hA : A ≤ 0
  · exact ⟨1, le_rfl, by linarith [mul_nonpos_of_nonpos_of_nonneg hA (pow_nonneg hτ0 1)]⟩
  · push Not at hA
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hC hA) hτ1
    refine ⟨max N 1, le_max_right N 1, ?_⟩
    have hlt := (pow_le_pow_of_le_one hτ0 hτ1.le (le_max_left N 1)).trans_lt hN
    have hmul := mul_lt_mul_of_pos_left hlt hA
    rw [mul_div_cancel₀ _ hA.ne'] at hmul
    exact hmul.le

/-- Minimal positive stopping index $m \ge 1$ achieving $A \tau^m \le C$ when
$0 \le \tau < 1$ and $C > 0$, defaulting to $1$ outside that domain. -/
noncomputable def minGeomSteps (τ A C : ℝ) : ℕ := by
  classical
  exact if h : 0 ≤ τ ∧ τ < 1 ∧ 0 < C then
    Nat.find (exists_one_le_and_mul_pow_le h.1 h.2.1 h.2.2 A)
  else 1

/-- Definitional unfolding of `minGeomSteps`. -/
theorem minGeomSteps_def (τ A C : ℝ) :
    minGeomSteps τ A C = (by
      classical
      exact if h : 0 ≤ τ ∧ τ < 1 ∧ 0 < C then
        Nat.find (exists_one_le_and_mul_pow_le h.1 h.2.1 h.2.2 A)
      else 1) := by rfl

/-- `minGeomSteps` is always at least $1$. -/
theorem one_le_minGeomSteps (τ A C : ℝ) : 1 ≤ minGeomSteps τ A C := by
  classical
  rw [minGeomSteps_def]
  split_ifs with h
  · exact (Nat.find_spec (exists_one_le_and_mul_pow_le h.1 h.2.1 h.2.2 A)).1
  · exact le_rfl

/-- At the stopping index `minGeomSteps τ A C`, the threshold $A \tau^m \le C$ holds. -/
theorem mul_pow_minGeomSteps_le {τ A C : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hC : 0 < C) :
    A * τ ^ minGeomSteps τ A C ≤ C := by
  classical
  have h : 0 ≤ τ ∧ τ < 1 ∧ 0 < C := ⟨hτ0, hτ1, hC⟩
  simp only [minGeomSteps_def, h]
  exact (Nat.find_spec (exists_one_le_and_mul_pow_le h.1 h.2.1 h.2.2 A)).2

/-- Strict minimality of `minGeomSteps`: for every $1 \le m < \mathrm{minGeomSteps}(\tau, A, C)$,
we have $C < A \tau^m$. -/
theorem lt_mul_pow_of_lt_minGeomSteps {τ A C : ℝ} {m : ℕ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hC : 0 < C)
    (hm1 : 1 ≤ m) (hmlt : m < minGeomSteps τ A C) :
    C < A * τ ^ m := by
  classical
  have h : 0 ≤ τ ∧ τ < 1 ∧ 0 < C := ⟨hτ0, hτ1, hC⟩
  simp only [minGeomSteps_def, h] at hmlt
  have hnot := Nat.find_min (exists_one_le_and_mul_pow_le h.1 h.2.1 h.2.2 A) hmlt
  push Not at hnot
  exact hnot hm1

/-- Order characterization of `minGeomSteps`: for $0 \le \tau < 1$, $C > 0$, and $m \ge 1$,
$\mathrm{minGeomSteps}(\tau, A, C) \le m$ if and only if $A \tau^m \le C$. -/
theorem minGeomSteps_le_iff {τ A C : ℝ} {m : ℕ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hC : 0 < C) (hm1 : 1 ≤ m) :
    minGeomSteps τ A C ≤ m ↔ A * τ ^ m ≤ C := by
  constructor
  · intro hle
    by_cases hA : A ≤ 0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hA (pow_nonneg hτ0 m)]
    · push Not at hA
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0 hτ1.le hle) hA.le).trans
        (mul_pow_minGeomSteps_le hτ0 hτ1 hC)
  · intro hle
    classical
    have h : 0 ≤ τ ∧ τ < 1 ∧ 0 < C := ⟨hτ0, hτ1, hC⟩
    simp only [minGeomSteps_def, h]
    exact Nat.find_min' (exists_one_le_and_mul_pow_le h.1 h.2.1 h.2.2 A) ⟨hm1, hle⟩

/-- Characterization of when `minGeomSteps` equals $1$. -/
theorem minGeomSteps_eq_one_iff {τ A C : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hC : 0 < C) :
    minGeomSteps τ A C = 1 ↔ A * τ ≤ C := by
  rw [le_antisymm_iff, and_iff_left (one_le_minGeomSteps τ A C),
    minGeomSteps_le_iff hτ0 hτ1 hC le_rfl, pow_one]

/-- When $A \le 0$, `minGeomSteps τ A C` equals $1$. -/
theorem minGeomSteps_eq_one_of_nonpos {τ A C : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hC : 0 < C) (hA : A ≤ 0) :
    minGeomSteps τ A C = 1 :=
  (minGeomSteps_eq_one_iff hτ0 hτ1 hC).mpr (by linarith [mul_nonpos_of_nonpos_of_nonneg hA hτ0])

/-- Monotonicity of `minGeomSteps` in the initial gap $A$. -/
theorem minGeomSteps_mono_left {τ A₁ A₂ C : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hC : 0 < C) (hA : A₁ ≤ A₂) :
    minGeomSteps τ A₁ C ≤ minGeomSteps τ A₂ C := by
  rw [minGeomSteps_le_iff hτ0 hτ1 hC (one_le_minGeomSteps τ A₂ C)]
  exact (mul_le_mul_of_nonneg_right hA (pow_nonneg hτ0 _)).trans
    (mul_pow_minGeomSteps_le hτ0 hτ1 hC)

/-- Monotonicity of $u \mapsto \log(u / C + 1)$ on $[0, \infty)$ for $C > 0$. -/
theorem monotoneOn_log_div_add_one {C : ℝ} (hC : 0 < C) :
    MonotoneOn (fun u : ℝ ↦ Real.log (u / C + 1)) (Set.Ici 0) :=
  fun _ hu _ _ huv ↦ Real.log_le_log (by linarith [div_nonneg (Set.mem_Ici.mp hu) hC.le])
    (by gcongr)

/-- Strict concavity of $u \mapsto \log(u / C + 1)$ on $[0, \infty)$ for $C > 0$. -/
theorem strictConcaveOn_log_div_add_one {C : ℝ} (hC : 0 < C) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun u : ℝ ↦ Real.log (u / C + 1)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx' : x / C + 1 ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (by linarith [div_nonneg (Set.mem_Ici.mp hx) hC.le])
  have hy' : y / C + 1 ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (by linarith [div_nonneg (Set.mem_Ici.mp hy) hC.le])
  have hne : x / C + 1 ≠ y / C + 1 := fun heq ↦ hxy ((div_left_inj₀ hC.ne').mp (by linarith))
  have hcomb : (a • x + b • y) / C + 1 = a • (x / C + 1) + b • (y / C + 1) := by
    simp only [smul_eq_mul]
    calc (a * x + b * y) / C + 1 = (a * x + b * y) / C + (a + b) := by rw [hab]
      _ = a * (x / C + 1) + b * (y / C + 1) := by ring
  dsimp only; rw [hcomb]
  exact strictConcaveOn_log_Ioi.2 hx' hy' hne ha hb hab

/-- Concavity of $u \mapsto \log(u / C + 1)$ on $[0, \infty)$ for $C > 0$. -/
theorem concaveOn_log_div_add_one {C : ℝ} (hC : 0 < C) :
    ConcaveOn ℝ (Set.Ici 0) (fun u : ℝ ↦ Real.log (u / C + 1)) :=
  (strictConcaveOn_log_div_add_one hC).concaveOn

private theorem pos_and_sub_one_lt_log_of_two_le_minGeomSteps
    {θ A C : ℝ} {K : ℕ} (hθ : 0 < θ) (hK : 0 < K) (hC : 0 < C)
    (hm : 2 ≤ minGeomSteps (bundleRate θ K) A C) :
    0 < A ∧ ((minGeomSteps (bundleRate θ K) A C - 1 : ℕ) : ℝ) <
      (θ * (K : ℝ) + 1) * Real.log (A / C + 1) := by
  set τ := bundleRate θ K
  set m := minGeomSteps τ A C
  have hτ_pos : 0 < τ := bundleRate_pos hθ hK
  have hgt : C < A * τ ^ (m - 1) :=
    lt_mul_pow_of_lt_minGeomSteps hτ_pos.le (bundleRate_lt_one hθ.le K) hC (by omega) (by omega)
  have hpow_pos : 0 < τ ^ (m - 1) := pow_pos hτ_pos (m - 1)
  have hA : 0 < A := by
    by_contra hA_le; push Not at hA_le
    linarith [mul_nonpos_of_nonpos_of_nonneg hA_le hpow_pos.le]
  refine ⟨hA, ?_⟩
  have hinv_lt : (τ⁻¹) ^ (m - 1) < A / C := by
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ hpow_pos hC]; linarith
  have hlog_lt : Real.log ((τ⁻¹) ^ (m - 1)) < Real.log (A / C + 1) :=
    Real.log_lt_log (pow_pos (inv_pos.mpr hτ_pos) (m - 1)) (by linarith)
  rw [Real.log_pow] at hlog_lt
  have hmul_le := mul_le_mul_of_nonneg_left (one_div_add_one_le_log_inv_bundleRate hθ hK)
    (Nat.cast_nonneg (m - 1))
  have hstrict : ((m - 1 : ℕ) : ℝ) / (θ * (K : ℝ) + 1) < Real.log (A / C + 1) := by
    simpa [div_eq_mul_inv] using hmul_le.trans_lt hlog_lt
  rw [div_lt_iff₀ (by positivity)] at hstrict
  linarith

/-- Universal logarithmic stopping-index bound for the proximal bundle contraction rate
$\tau = \frac{\theta K}{\theta K + 1}$, valid for all $A \in \mathbb{R}$:
$m + 1 \le (\theta K + 1) \log(\max(A, 0) / C + 1) + 2$. -/
theorem cast_minGeomSteps_add_one_le_log_add_two {θ A C : ℝ} {K : ℕ}
    (hθ : 0 < θ) (hK : 0 < K) (hC : 0 < C) :
    (minGeomSteps (bundleRate θ K) A C : ℝ) + 1 ≤
      (θ * (K : ℝ) + 1) * Real.log (max A 0 / C + 1) + 2 := by
  set m := minGeomSteps (bundleRate θ K) A C
  by_cases hm2 : 2 ≤ m
  · obtain ⟨hA, hlt⟩ := pos_and_sub_one_lt_log_of_two_le_minGeomSteps hθ hK hC hm2
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at hlt
    rw [max_eq_left hA.le]; linarith
  · have hm1 : m = 1 := by have := one_le_minGeomSteps (bundleRate θ K) A C; omega
    have hlog := Real.log_nonneg (show 1 ≤ max A 0 / C + 1 by
      linarith [div_nonneg (le_max_right A 0) hC.le])
    rw [hm1]; norm_num
    linarith [mul_nonneg (show 0 ≤ θ * (K : ℝ) + 1 by positivity) hlog]

/-- Sharpened integer ceiling stopping-index bound in the strictly positive regime $A > 0$:
$m + 1 \le \lceil (\theta K + 1) \log(A / C + 1) \rceil + 1$. -/
theorem minGeomSteps_add_one_le_ceil_log_add_one {θ A C : ℝ} {K : ℕ}
    (hθ : 0 < θ) (hK : 0 < K) (hC : 0 < C) (hA : 0 < A) :
    minGeomSteps (bundleRate θ K) A C + 1 ≤
      Nat.ceil ((θ * (K : ℝ) + 1) * Real.log (A / C + 1)) + 1 := by
  apply Nat.add_le_add_right
  set m := minGeomSteps (bundleRate θ K) A C
  by_cases hm2 : 2 ≤ m
  · obtain ⟨_, hlt⟩ := pos_and_sub_one_lt_log_of_two_le_minGeomSteps hθ hK hC hm2
    have hceil_gt : m - 1 < Nat.ceil ((θ * (K : ℝ) + 1) * Real.log (A / C + 1)) := by
      by_contra hle; push Not at hle
      have hcast :
          (Nat.ceil ((θ * (K : ℝ) + 1) * Real.log (A / C + 1)) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle
      linarith [Nat.le_ceil ((θ * (K : ℝ) + 1) * Real.log (A / C + 1))]
    omega
  · have hm1 : m = 1 := by have := one_le_minGeomSteps (bundleRate θ K) A C; omega
    have hprod : 0 < (θ * (K : ℝ) + 1) * Real.log (A / C + 1) :=
      mul_pos (by positivity) (Real.log_pos (by linarith [div_pos hA hC]))
    rw [hm1]
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by linarith [Nat.ceil_eq_zero.mp h0]

/-- Sharpness witness for `minGeomSteps_add_one_le_ceil_log_add_one`: at $A = 0$, the stopping
count gives $m + 1 = 2$ while the ceiling bound evaluates to $1$, showing that $0 < A$ cannot
be weakened to $0 \le A$. -/
theorem minGeomSteps_zero_add_one_gt_ceil_log_add_one {θ C : ℝ} {K : ℕ}
    (hθ : 0 < θ) (hC : 0 < C) :
    minGeomSteps (bundleRate θ K) 0 C + 1 = 2 ∧
      Nat.ceil ((θ * (K : ℝ) + 1) * Real.log (0 / C + 1)) + 1 = 1 ∧
      Nat.ceil ((θ * (K : ℝ) + 1) * Real.log (0 / C + 1)) + 1 <
        minGeomSteps (bundleRate θ K) 0 C + 1 := by
  have h1 : minGeomSteps (bundleRate θ K) 0 C = 1 :=
    minGeomSteps_eq_one_of_nonpos (bundleRate_nonneg hθ.le K) (bundleRate_lt_one hθ.le K) hC le_rfl
  have h2 : Nat.ceil ((θ * (K : ℝ) + 1) * Real.log (0 / C + 1)) = 0 := by simp
  omega

/-- Sharpness of the additive $+2$ constant in `cast_minGeomSteps_add_one_le_log_add_two`
before taking ceilings: whenever $A > 0$ satisfies $(\theta K + 1) \log(A / C + 1) < 1$,
we have $m + 1 = 2 > (\theta K + 1) \log(A / C + 1) + 1$. -/
theorem cast_minGeomSteps_add_one_gt_log_add_one_of_lt_one {θ A C : ℝ} {K : ℕ}
    (hθ : 0 < θ) (hK : 0 < K) (hC : 0 < C) (hA : 0 < A)
    (hsmall : (θ * (K : ℝ) + 1) * Real.log (A / C + 1) < 1) :
    (minGeomSteps (bundleRate θ K) A C : ℝ) + 1 = 2 ∧
      (θ * (K : ℝ) + 1) * Real.log (A / C + 1) + 1 <
        (minGeomSteps (bundleRate θ K) A C : ℝ) + 1 := by
  have hceil : Nat.ceil ((θ * (K : ℝ) + 1) * Real.log (A / C + 1)) ≤ 1 :=
    Nat.ceil_le.mpr (by simpa using hsmall.le)
  have hm_le := minGeomSteps_add_one_le_ceil_log_add_one hθ hK hC hA
  have hm_ge := one_le_minGeomSteps (bundleRate θ K) A C
  rw [show minGeomSteps (bundleRate θ K) A C = 1 by omega]
  exact ⟨by norm_num, by linarith⟩

/-- Explicit positive witness showing that for every $\theta > 0$, $K > 0$, and $C > 0$,
there exists $A > 0$ violating the unceiled $+1$ bound. -/
theorem exists_pos_cast_minGeomSteps_add_one_gt_log_add_one {θ C : ℝ} {K : ℕ}
    (hθ : 0 < θ) (hK : 0 < K) (hC : 0 < C) :
    ∃ A > 0, (θ * (K : ℝ) + 1) * Real.log (A / C + 1) + 1 <
      (minGeomSteps (bundleRate θ K) A C : ℝ) + 1 := by
  have hden : 0 < θ * (K : ℝ) + 1 := by positivity
  set A := C / (2 * (θ * (K : ℝ) + 1))
  have hA : 0 < A := by positivity
  refine ⟨A, hA, ?_⟩
  have hdiv : A / C = 1 / (2 * (θ * (K : ℝ) + 1)) := by
    dsimp only [A]; field_simp [hC.ne', hden.ne']
  have hlog : Real.log (A / C + 1) ≤ 1 / (2 * (θ * (K : ℝ) + 1)) := by
    rw [hdiv]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (θ * (K : ℝ) + 1)) + 1 by positivity)]
  have hsmall : (θ * (K : ℝ) + 1) * Real.log (A / C + 1) < 1 := by
    have heq : (θ * (K : ℝ) + 1) * (1 / (2 * (θ * (K : ℝ) + 1))) = 1 / 2 := by field_simp [hden.ne']
    linarith [mul_le_mul_of_nonneg_left hlog hden.le]
  exact (cast_minGeomSteps_add_one_gt_log_add_one_of_lt_one hθ hK hC hA hsmall).2

end CycleLogBound

/-! ### Outer Proximal Telescoping, Second-Half Tail Averaging, and Complexity Thresholds -/

section TailAverageAndThresholds

/-- Elementary numerical bound $\log 4 \le 3 / 2$. -/
theorem log_four_le_three_halves : Real.log 4 ≤ 3 / 2 := by
  rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]

/-- Telescoping identity on an integer interval:
$\sum_{k = a + 1}^{b} (f(k - 1) - f(k)) = f(a) - f(b)$ for $a \le b$. -/
theorem sum_sub_pred_Icc (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (f (k - 1) - f k) = f a - f b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Icc_succ_eq_insert hb, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

private theorem inv_le_log_sub_log_pred {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hk1_pos)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne', inv_div] at hlog
  have hsub : 1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = (1 : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ k by omega)]; field_simp [hk_pos.ne']; ring
  linarith

/-- Logarithmic bound on the second-half harmonic tail: for every $K \ge 2$,
$\sum_{k = \lfloor K/2 \rfloor + 1}^{K} 1 / k \le \log 4$. -/
theorem sum_inv_Icc_half_le_log_four {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Icc (K / 2 + 1) K, (1 : ℝ) / (k : ℝ) ≤ Real.log 4 := by
  have hle :
      ∑ k ∈ Finset.Icc (K / 2 + 1) K, (1 : ℝ) / (k : ℝ) ≤
        ∑ k ∈ Finset.Icc (K / 2 + 1) K, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun _ hk ↦
      inv_le_log_sub_log_pred (by have := (Finset.mem_Icc.mp hk).1; omega)
  have htel :
      ∑ k ∈ Finset.Icc (K / 2 + 1) K, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
        Real.log (K : ℝ) - Real.log ((K / 2 : ℕ) : ℝ) := by
    simpa [sub_eq_add_neg, add_comm] using
      sum_sub_pred_Icc (fun n : ℕ ↦ -Real.log (n : ℝ)) (Nat.div_le_self K 2)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf_pos : (0 : ℝ) < ((K / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [htel, ← Real.log_div hK_pos.ne' hhalf_pos.ne'] at hle
  have hratio : (K : ℝ) / ((K / 2 : ℕ) : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hhalf_pos]; exact_mod_cast (show K ≤ 4 * (K / 2) by omega)
  exact hle.trans (Real.log_le_log (div_pos hK_pos hhalf_pos) hratio)

/-- Uniform constant bound on the second-half harmonic tail: for every $K \in \mathbb{N}$,
$\sum_{k = \lfloor K/2 \rfloor + 1}^{K} 1 / k \le 3 / 2$. -/
theorem sum_inv_Icc_half_le_three_halves (K : ℕ) :
    ∑ k ∈ Finset.Icc (K / 2 + 1) K, (1 : ℝ) / (k : ℝ) ≤ 3 / 2 := by
  by_cases hK : 2 ≤ K
  · exact (sum_inv_Icc_half_le_log_four hK).trans log_four_le_three_halves
  · rcases show K = 0 ∨ K = 1 by omega with rfl | rfl <;> norm_num

/-- Standard logarithmic upper bound on the full harmonic sum: for every $K \ge 1$,
$\sum_{k = 1}^{K} 1 / k \le \log K + 1$. -/
theorem sum_inv_Icc_one_le_log_add_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ Real.log (K : ℝ) + 1 := by
  have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have htail :
      ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (k : ℝ) ≤
        ∑ k ∈ Finset.Icc 2 K, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun _ hk ↦ inv_le_log_sub_log_pred (Finset.mem_Icc.mp hk).1
  have htel :
      ∑ k ∈ Finset.Icc 2 K, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
        Real.log (K : ℝ) - Real.log ((1 : ℕ) : ℝ) := by
    simpa [sub_eq_add_neg, add_comm] using sum_sub_pred_Icc (fun n : ℕ ↦ -Real.log (n : ℝ)) hK
  rw [htel] at htail; norm_num at htail ⊢; linarith

/-- Lower bound $K / 2 \le K - \lfloor K / 2 \rfloor$ in $\mathbb{R}$. -/
theorem half_le_cast_sub_half (K : ℕ) : (K : ℝ) / 2 ≤ ((K - K / 2 : ℕ) : ℝ) := by
  have hreal : (K : ℝ) ≤ 2 * ((K - K / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show K ≤ 2 * (K - K / 2) by omega)
  linarith

/-- Cardinality of the second-half index window $\mathrm{Icc}(\lfloor K/2 \rfloor + 1, K)$. -/
theorem card_Icc_half_add_one (K : ℕ) : (Finset.Icc (K / 2 + 1) K).card = K - K / 2 := by
  rw [Nat.card_Icc]; omega

/-- Ceiling identity $\lceil K / 2 \rceil = K - \lfloor K / 2 \rfloor$. -/
theorem natCeil_half_eq_sub_half (K : ℕ) : Nat.ceil ((K : ℝ) / 2) = K - K / 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · rw [Nat.ceil_eq_iff (show K - K / 2 ≠ 0 by omega)]
    refine ⟨?_, half_le_cast_sub_half K⟩
    rw [Nat.cast_sub (show 1 ≤ K - K / 2 by omega), Nat.cast_one]
    have hreal : 2 * ((K - K / 2 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast (show 2 * (K - K / 2) ≤ K + 1 by omega)
    linarith

private theorem avg_sub_le_of_prox_telescoping_Icc
    {uHat dSq : ℕ → ℝ} {φStar lam C₁ C₂ H : ℝ} {a b : ℕ}
    (hab : a < b) (hlam : 0 < lam) (hC₁ : 0 ≤ C₁)
    (hstep : ∀ k ∈ Finset.Icc (a + 1) b,
      uHat k - φStar ≤ C₁ / (lam * (k : ℝ)) + C₂ + (dSq (k - 1) - dSq k) / (2 * lam))
    (hd : 0 ≤ dSq b)
    (hharm : ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ≤ H) :
    (1 / ((b - a : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc (a + 1) b, uHat k) - φStar ≤
      C₁ * H / (lam * ((b - a : ℕ) : ℝ)) + C₂ +
        dSq a / (2 * lam * ((b - a : ℕ) : ℝ)) := by
  set S := Finset.Icc (a + 1) b
  set M := b - a
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : (S.card : ℝ) = (M : ℝ) := by
    exact_mod_cast (show S.card = M by dsimp only [S, M]; rw [Nat.card_Icc]; omega)
  have hsum := Finset.sum_le_sum hstep
  have hlhs : ∑ k ∈ S, (uHat k - φStar) = (∑ k ∈ S, uHat k) - (M : ℝ) * φStar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have hrhs1 : ∑ k ∈ S, C₁ / (lam * (k : ℝ)) ≤ C₁ * H / lam := by
    have hfact : ∑ k ∈ S, C₁ / (lam * (k : ℝ)) = (C₁ / lam) * ∑ k ∈ S, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfact]
    calc (C₁ / lam) * ∑ k ∈ S, (1 : ℝ) / (k : ℝ) ≤ (C₁ / lam) * H :=
          mul_le_mul_of_nonneg_left hharm (div_nonneg hC₁ hlam.le)
      _ = C₁ * H / lam := by ring
  have hrhs2 : ∑ _ ∈ S, C₂ = (M : ℝ) * C₂ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hrhs3 : ∑ k ∈ S, (dSq (k - 1) - dSq k) / (2 * lam) ≤ dSq a / (2 * lam) := by
    have hpull : ∑ k ∈ S, (dSq (k - 1) - dSq k) / (2 * lam) =
        (∑ k ∈ S, (dSq (k - 1) - dSq k)) / (2 * lam) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hpull, sum_sub_pred_Icc dSq hab.le]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hcomb :
      (∑ k ∈ S, uHat k) - (M : ℝ) * φStar ≤
        C₁ * H / lam + (M : ℝ) * C₂ + dSq a / (2 * lam) := by
    simp only [Finset.sum_add_distrib] at hsum; linarith
  calc
    (1 / (M : ℝ)) * (∑ k ∈ S, uHat k) - φStar =
        ((∑ k ∈ S, uHat k) - (M : ℝ) * φStar) / (M : ℝ) := by field_simp [hM_pos.ne']
    _ ≤ (C₁ * H / lam + (M : ℝ) * C₂ + dSq a / (2 * lam)) / (M : ℝ) :=
      div_le_div_of_nonneg_right hcomb hM_pos.le
    _ = C₁ * H / (lam * (M : ℝ)) + C₂ + dSq a / (2 * lam * (M : ℝ)) := by
      field_simp [hM_pos.ne', hlam.ne']

/-- Exact-denominator second-half tail-averaged proximal telescoping bound: requires only
$d_K \ge 0$ (no sign assumption on $d_{\lfloor K/2 \rfloor}$). -/
theorem tail_avg_sub_le_of_prox_telescoping_exact
    {uHat dSq : ℕ → ℝ} {φStar lam C₁ C₂ : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hlam : 0 < lam) (hC₁ : 0 ≤ C₁)
    (hstep : ∀ k ∈ Finset.Icc (K / 2 + 1) K,
      uHat k - φStar ≤ C₁ / (lam * (k : ℝ)) + C₂ + (dSq (k - 1) - dSq k) / (2 * lam))
    (hdK : 0 ≤ dSq K) :
    (1 / ((K - K / 2 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc (K / 2 + 1) K, uHat k) - φStar ≤
      3 * C₁ / (2 * lam * ((K - K / 2 : ℕ) : ℝ)) + C₂ +
        dSq (K / 2) / (2 * lam * ((K - K / 2 : ℕ) : ℝ)) := by
  have h := avg_sub_le_of_prox_telescoping_Icc (show K / 2 < K by omega) hlam hC₁ hstep hdK
    (sum_inv_Icc_half_le_three_halves K)
  have heq : C₁ * (3 / 2) / (lam * ((K - K / 2 : ℕ) : ℝ)) =
      3 * C₁ / (2 * lam * ((K - K / 2 : ℕ) : ℝ)) := by ring
  linarith

/-- Second-half tail-averaged proximal telescoping bound: under per-step progress inequalities
with $1 / (\lambda k)$ error and nonnegative squared distances $d_{\lfloor K/2 \rfloor}, d_K \ge 0$,
the second-half average satisfies an $O(1 / (\lambda K))$ bound. (Note that
$d_{\lfloor K/2 \rfloor} \ge 0$ is necessary when relaxing $2(K - \lfloor K/2 \rfloor)$ to $K$
for odd $K$; see `tail_avg_sub_le_of_prox_telescoping_exact` for the unrelaxed denominator.) -/
theorem tail_avg_sub_le_of_prox_telescoping
    {uHat dSq : ℕ → ℝ} {φStar lam C₁ C₂ : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hlam : 0 < lam) (hC₁ : 0 ≤ C₁)
    (hstep : ∀ k ∈ Finset.Icc (K / 2 + 1) K,
      uHat k - φStar ≤ C₁ / (lam * (k : ℝ)) + C₂ + (dSq (k - 1) - dSq k) / (2 * lam))
    (hdHalf : 0 ≤ dSq (K / 2)) (hdK : 0 ≤ dSq K) :
    (1 / ((K - K / 2 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc (K / 2 + 1) K, uHat k) - φStar ≤
      3 * C₁ / (lam * (K : ℝ)) + C₂ + dSq (K / 2) / (lam * (K : ℝ)) := by
  have hexact := tail_avg_sub_le_of_prox_telescoping_exact hK hlam hC₁ hstep hdK
  have hden_pos : 0 < lam * (K : ℝ) := mul_pos hlam (Nat.cast_pos.mpr (by omega))
  have hden_le : lam * (K : ℝ) ≤ 2 * lam * ((K - K / 2 : ℕ) : ℝ) := by
    nlinarith [half_le_cast_sub_half K]
  linarith [div_le_div_of_nonneg_left (show 0 ≤ 3 * C₁ by positivity) hden_pos hden_le,
    div_le_div_of_nonneg_left hdHalf hden_pos hden_le]

/-- Specialization of the second-half tail-averaged proximal bound when
$d_{\lfloor K/2 \rfloor} \le D^2$. -/
theorem tail_avg_sub_le_of_prox_telescoping_sq
    {uHat dSq : ℕ → ℝ} {φStar lam C₁ C₂ D : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hlam : 0 < lam) (hC₁ : 0 ≤ C₁)
    (hstep : ∀ k ∈ Finset.Icc (K / 2 + 1) K,
      uHat k - φStar ≤ C₁ / (lam * (k : ℝ)) + C₂ + (dSq (k - 1) - dSq k) / (2 * lam))
    (hdD : dSq (K / 2) ≤ D ^ 2) (hdK : 0 ≤ dSq K) :
    (1 / ((K - K / 2 : ℕ) : ℝ)) * (∑ k ∈ Finset.Icc (K / 2 + 1) K, uHat k) - φStar ≤
      3 * C₁ / (lam * (K : ℝ)) + C₂ + D ^ 2 / (lam * (K : ℝ)) := by
  have hexact := tail_avg_sub_le_of_prox_telescoping_exact hK hlam hC₁ hstep hdK
  have hden_pos : 0 < lam * (K : ℝ) := mul_pos hlam (Nat.cast_pos.mpr (by omega))
  have hM_pos : (0 : ℝ) < ((K - K / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_le : lam * (K : ℝ) ≤ 2 * lam * ((K - K / 2 : ℕ) : ℝ) := by
    nlinarith [half_le_cast_sub_half K]
  linarith [div_le_div_of_nonneg_left (show 0 ≤ 3 * C₁ by positivity) hden_pos hden_le,
    div_le_div_of_nonneg_right hdD (show 0 ≤ 2 * lam * ((K - K / 2 : ℕ) : ℝ) by positivity),
    div_le_div_of_nonneg_left (sq_nonneg D) hden_pos hden_le]

/-- Full-horizon proximal telescoping average starting from $d_0$: under per-step bounds with
$1 / (\lambda k)$ error, the full average over $k = 1, \dots, K$ incurs the harmonic factor
$\log K + 1$. -/
theorem full_avg_sub_le_of_prox_telescoping
    {uHat dSq : ℕ → ℝ} {φStar lam C₁ C₂ : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hlam : 0 < lam) (hC₁ : 0 ≤ C₁)
    (hstep : ∀ k ∈ Finset.Icc 1 K,
      uHat k - φStar ≤ C₁ / (lam * (k : ℝ)) + C₂ + (dSq (k - 1) - dSq k) / (2 * lam))
    (hdK : 0 ≤ dSq K) :
    (1 / (K : ℝ)) * (∑ k ∈ Finset.Icc 1 K, uHat k) - φStar ≤
      C₁ * (Real.log (K : ℝ) + 1) / (lam * (K : ℝ)) + C₂ + dSq 0 / (2 * lam * (K : ℝ)) := by
  simpa using avg_sub_le_of_prox_telescoping_Icc (show 0 < K by omega) hlam hC₁ hstep hdK
    (sum_inv_Icc_one_le_log_add_one hK)

/-- Full-horizon proximal telescoping average starting from $d_0$ when the per-step error is
constant ($C_1 = 0$). -/
theorem full_avg_sub_le_of_prox_telescoping_const
    {uHat dSq : ℕ → ℝ} {φStar lam C₂ : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hlam : 0 < lam)
    (hstep : ∀ k ∈ Finset.Icc 1 K,
      uHat k - φStar ≤ C₂ + (dSq (k - 1) - dSq k) / (2 * lam))
    (hdK : 0 ≤ dSq K) :
    (1 / (K : ℝ)) * (∑ k ∈ Finset.Icc 1 K, uHat k) - φStar ≤
      C₂ + dSq 0 / (2 * lam * (K : ℝ)) := by
  simpa using full_avg_sub_le_of_prox_telescoping (C₁ := 0) hK hlam le_rfl
    (fun k hk ↦ by simpa using hstep k hk) hdK

/-- Iteration-complexity threshold for an $O(1 / K)$ rate: any
$K \ge \lfloor A / \varepsilon \rfloor + 1$ satisfies $K > 0$ and $A / K < \varepsilon$. -/
theorem div_lt_of_floor_add_one_le {A ε : ℝ} {K : ℕ}
    (hε : 0 < ε) (hK : Nat.floor (A / ε) + 1 ≤ K) :
    0 < K ∧ A / (K : ℝ) < ε := by
  have hK_pos : 0 < K := by omega
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hgt : A / ε < (K : ℝ) := by
    have hcast : ((Nat.floor (A / ε) + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
    push_cast at hcast; linarith [Nat.lt_floor_add_one (A / ε)]
  rw [div_lt_iff₀ hε] at hgt
  exact ⟨hK_pos, (div_lt_iff₀ hK_real).mpr (by linarith)⟩

/-- Explicit complexity threshold for an $O(1 / K)$ rate at
$K = \lfloor A / \varepsilon \rfloor + 1$: $0 < K$ and $A / K < \varepsilon$. -/
theorem div_lt_of_eq_floor_add_one {A ε : ℝ} {K : ℕ}
    (hε : 0 < ε) (hK : K = Nat.floor (A / ε) + 1) :
    0 < K ∧ A / (K : ℝ) < ε :=
  div_lt_of_floor_add_one_le hε hK.ge

/-- Non-strict $O(1 / K)$ complexity threshold at $K = \lfloor A / \varepsilon \rfloor + 1$. -/
theorem div_le_of_eq_floor_add_one {A ε : ℝ} {K : ℕ}
    (hε : 0 < ε) (hK : K = Nat.floor (A / ε) + 1) :
    0 < K ∧ A / (K : ℝ) ≤ ε :=
  let h := div_lt_of_eq_floor_add_one hε hK; ⟨h.1, h.2.le⟩

/-- Iteration-complexity threshold for a mixed $O(1 / K + 1 / K^2)$ rate: for $A, B \ge 0$ and
$\varepsilon > 0$, any $K \ge \lfloor A / \varepsilon + B / \sqrt{\varepsilon} \rfloor + 1$
satisfies $K > 0$ and $A / K + B^2 / K^2 < \varepsilon$. -/
theorem div_add_sq_div_sq_lt_of_floor_add_one_le {A B ε : ℝ} {K : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (hK : Nat.floor (A / ε + B / Real.sqrt ε) + 1 ≤ K) :
    0 < K ∧ A / (K : ℝ) + B ^ 2 / (K : ℝ) ^ 2 < ε := by
  have hK_pos : 0 < K := by omega
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hgt : A / ε + B / Real.sqrt ε < (K : ℝ) := by
    have hcast : ((Nat.floor (A / ε + B / Real.sqrt ε) + 1 : ℕ) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr hK
    push_cast at hcast; linarith [Nat.lt_floor_add_one (A / ε + B / Real.sqrt ε)]
  set u := (A / ε) / (K : ℝ)
  set v := (B / Real.sqrt ε) / (K : ℝ)
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have huv : u + v < 1 := by
    rw [show u + v = (A / ε + B / Real.sqrt ε) / (K : ℝ) by ring, div_lt_one hK_real]; exact hgt
  have hv_sq : v ^ 2 ≤ v := by nlinarith
  have hmul : (u + v ^ 2) * ε < ε := by nlinarith
  have hident : (u + v ^ 2) * ε = A / (K : ℝ) + B ^ 2 / (K : ℝ) ^ 2 := by
    dsimp only [u, v]
    have h1 : (A / ε) / (K : ℝ) * ε = A / (K : ℝ) := by field_simp [hε.ne', hK_real.ne']
    have h2 : ((B / Real.sqrt ε) / (K : ℝ)) ^ 2 * ε = B ^ 2 / (K : ℝ) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne', hK_real.ne']
    rw [add_mul, h1, h2]
  exact ⟨hK_pos, hident ▸ hmul⟩

/-- Explicit complexity threshold for a mixed $O(1 / K + 1 / K^2)$ rate at
$K = \lfloor A / \varepsilon + B / \sqrt{\varepsilon} \rfloor + 1$: $0 < K$ and
$A / K + B^2 / K^2 < \varepsilon$. -/
theorem div_add_sq_div_sq_lt_of_eq_floor_add_one {A B ε : ℝ} {K : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (hK : K = Nat.floor (A / ε + B / Real.sqrt ε) + 1) :
    0 < K ∧ A / (K : ℝ) + B ^ 2 / (K : ℝ) ^ 2 < ε :=
  div_add_sq_div_sq_lt_of_floor_add_one_le hA hB hε hK.ge

/-- Non-strict $O(1 / K + 1 / K^2)$ complexity threshold at
$K = \lfloor A / \varepsilon + B / \sqrt{\varepsilon} \rfloor + 1$. -/
theorem div_add_sq_div_sq_le_of_eq_floor_add_one {A B ε : ℝ} {K : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (hK : K = Nat.floor (A / ε + B / Real.sqrt ε) + 1) :
    0 < K ∧ A / (K : ℝ) + B ^ 2 / (K : ℝ) ^ 2 ≤ ε :=
  let h := div_add_sq_div_sq_lt_of_eq_floor_add_one hA hB hε hK; ⟨h.1, h.2.le⟩

end TailAverageAndThresholds

end PaperLib.Optimization
