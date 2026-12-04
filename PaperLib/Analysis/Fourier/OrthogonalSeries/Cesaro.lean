module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cesàro Binomial Coefficients and Normalized Kernel Weights

This module develops the real-order Cesàro binomial coefficients
$$A_n^{(\alpha)} = \frac{\prod_{j=0}^{n-1} (j + 1 + \alpha)}{n!}
  = \prod_{j=0}^{n-1} \left(1 + \frac{\alpha}{j + 1}\right)$$
and normalized Cesàro summability kernel weights $w_{n, k}^{(\alpha)} = A_{n - k}^{(\alpha)} /
A_n^{(\alpha)}$ for $\alpha \in \mathbb{R}$ and $n, k \in \mathbb{N}$.

We establish algebraic recurrences, hockey-stick summation and forward-difference identities,
positivity for $\alpha > -1$ (together with sharpness at the threshold $\alpha = -1$), strict and
weak monotonicity for $\alpha > 0$ and $\alpha \ge 0$, the two-sided Andersen–Zygmund asymptotic
power bounds $C_1 n^\alpha < A_n^{(\alpha)} < C_2 n^\alpha$ for $n \ge 1$, unit-interval bounds on
$w_{n, k}^{(\alpha)}$, and the pointwise Toeplitz regularity limit
$\lim_{n \to \infty} w_{n, k}^{(\alpha)} = 1$ for fixed $k \in \mathbb{N}$.

## Main declarations

* `PaperLib.Real.cesaroCoeff`: the Cesàro binomial coefficient $A_n^{(\alpha)}$.
* `PaperLib.Real.cesaroCoeff_eq_prod`: multiplicative representation
  $A_n^{(\alpha)} = \prod_{j=0}^{n-1} (1 + \alpha / (j + 1))$.
* `PaperLib.Real.cesaroCoeff_pos`, `PaperLib.Real.cesaroCoeff_neg_one_one`: strict positivity for
  $\alpha > -1$ and vanishing witness $A_1^{(-1)} = 0$ at the critical endpoint $\alpha = -1$.
* `PaperLib.Real.cesaroCoeff_strictMono`, `PaperLib.Real.cesaroCoeff_mono`: monotonicity in $n$
  for $\alpha > 0$ and $\alpha \ge 0$.
* `PaperLib.Real.sum_cesaroCoeff_range_succ`, `PaperLib.Real.cesaroCoeff_succ_sub`: hockey-stick
  identity $\sum_{k=0}^n A_k^{(\alpha)} = A_n^{(\alpha + 1)}$ and forward difference
  $A_{n+1}^{(\alpha)} - A_n^{(\alpha)} = A_{n+1}^{(\alpha - 1)}$.
* `PaperLib.Real.exists_pos_mul_rpow_lt_cesaroCoeff`: two-sided Andersen–Zygmund power bounds
  $C_1 n^\alpha < A_n^{(\alpha)} < C_2 n^\alpha$ for $n \ge 1$.
* `PaperLib.Real.cesaroWeight`: the normalized Cesàro kernel weight
  $w_{n, k}^{(\alpha)} = A_{n - k}^{(\alpha)} / A_n^{(\alpha)}$.
* `PaperLib.Real.cesaroWeight_pos`, `PaperLib.Real.cesaroWeight_le_one`,
  `PaperLib.Real.cesaroWeight_lt_one`: positivity and upper bounds on normalized Cesàro weights.
* `PaperLib.Real.tendsto_cesaroWeight_atTop`: pointwise limit
  $\lim_{n \to \infty} w_{n, k}^{(\alpha)} = 1$ for fixed $k \in \mathbb{N}$.
-/

public section

open scoped BigOperators

namespace PaperLib.Real

/-! ### 1. Cesàro Binomial Coefficients -/

/-- The Cesàro binomial coefficient of real order $\alpha \in \mathbb{R}$ and degree $n \in
\mathbb{N}$, defined by
$$A_n^{(\alpha)} = \frac{\prod_{j=0}^{n-1} (j + 1 + \alpha)}{n!}.$$ -/
noncomputable def cesaroCoeff (α : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, ((j : ℝ) + 1 + α)) / (n.factorial : ℝ)

theorem cesaroCoeff_def (α : ℝ) (n : ℕ) :
    cesaroCoeff α n = (∏ j ∈ Finset.range n, ((j : ℝ) + 1 + α)) / (n.factorial : ℝ) := by
  rfl

@[simp, grind =]
theorem cesaroCoeff_zero (α : ℝ) : cesaroCoeff α 0 = 1 := by
  simp [cesaroCoeff]

/-- Multiplicative step recurrence $A_{n+1}^{(\alpha)} = A_n^{(\alpha)} \frac{n + 1 + \alpha}{n +
1}$ for Cesàro binomial coefficients. -/
theorem cesaroCoeff_succ (α : ℝ) (n : ℕ) :
    cesaroCoeff α (n + 1) = cesaroCoeff α n * ((n : ℝ) + 1 + α) / ((n : ℝ) + 1) := by
  rw [cesaroCoeff, cesaroCoeff, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_comm ((n : ℝ) + 1), ← div_div, mul_div_right_comm]

@[simp, grind =]
theorem cesaroCoeff_one (α : ℝ) : cesaroCoeff α 1 = 1 + α := by
  rw [cesaroCoeff_succ, cesaroCoeff_zero, Nat.cast_zero, zero_add, div_one, one_mul, add_comm]

/-- Product representation $A_n^{(\alpha)} = \prod_{j=0}^{n-1} (1 + \alpha / (j + 1))$ of the
Cesàro binomial coefficient. -/
theorem cesaroCoeff_eq_prod (α : ℝ) (n : ℕ) :
    cesaroCoeff α n = ∏ j ∈ Finset.range n, (1 + α / ((j : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [cesaroCoeff_succ, ih, Finset.prod_range_succ, mul_div_assoc, add_div, div_self hn]

@[simp, grind =]
theorem cesaroCoeff_zero_left (n : ℕ) : cesaroCoeff 0 n = 1 := by
  rw [cesaroCoeff_eq_prod]
  simp

@[simp, grind =]
theorem cesaroCoeff_one_left (n : ℕ) : cesaroCoeff 1 n = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [cesaroCoeff_succ, ih, mul_div_right_comm, div_self hn, one_mul, Nat.cast_add,
      Nat.cast_one]

/-- Endpoint witness at $\alpha = -1$: the degree-one Cesàro coefficient $A_1^{(-1)}$ vanishes,
showing that the hypothesis $-1 < \alpha$ for strict positivity of `cesaroCoeff` is sharp. -/
theorem cesaroCoeff_neg_one_one : cesaroCoeff (-1) 1 = 0 := by
  rw [cesaroCoeff_one]
  ring

/-- At the critical order $\alpha = -1$, all Cesàro binomial coefficients of degree $n \ge 1$
vanish. -/
theorem cesaroCoeff_neg_one_of_pos {n : ℕ} (hn : 1 ≤ n) : cesaroCoeff (-1) n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact cesaroCoeff_neg_one_one
  | succ m _ ih => rw [cesaroCoeff_succ, ih, zero_mul, zero_div]

/-- Forward difference of consecutive Cesàro coefficients in terms of the preceding term:
$A_{n+1}^{(\alpha)} - A_n^{(\alpha)} = A_n^{(\alpha)} \frac{\alpha}{n + 1}$. -/
theorem cesaroCoeff_succ_sub_self (α : ℝ) (n : ℕ) :
    cesaroCoeff α (n + 1) - cesaroCoeff α n = cesaroCoeff α n * α / ((n : ℝ) + 1) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [cesaroCoeff_succ]
  field_simp [hn]
  ring

/-- Shifted-index recurrence $(1 + \alpha) A_n^{(\alpha + 1)} = (n + 1 + \alpha) A_n^{(\alpha)}$. -/
theorem one_add_mul_cesaroCoeff_add_one (α : ℝ) (n : ℕ) :
    (1 + α) * cesaroCoeff (α + 1) n = ((n : ℝ) + 1 + α) * cesaroCoeff α n := by
  induction n with
  | zero =>
    rw [cesaroCoeff_zero, cesaroCoeff_zero, Nat.cast_zero, zero_add]
  | succ n ih =>
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [cesaroCoeff_succ, cesaroCoeff_succ, ← mul_div_assoc, ← mul_assoc, ih, Nat.cast_add,
      Nat.cast_one]
    field_simp [hn]
    ring

/-- Hockey-stick summation identity $\sum_{k=0}^n A_k^{(\alpha)} = A_n^{(\alpha + 1)}$ for all
$\alpha \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem sum_cesaroCoeff_range_succ (α : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), cesaroCoeff α k = cesaroCoeff (α + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ih, cesaroCoeff_succ (α + 1) n, cesaroCoeff_succ α n]
    have hshift := one_add_mul_cesaroCoeff_add_one α n
    field_simp [hn]
    linarith

/-- Order-lowering forward-difference identity $A_{n+1}^{(\alpha)} - A_n^{(\alpha)} =
A_{n+1}^{(\alpha - 1)}$. -/
theorem cesaroCoeff_succ_sub (α : ℝ) (n : ℕ) :
    cesaroCoeff α (n + 1) - cesaroCoeff α n = cesaroCoeff (α - 1) (n + 1) := by
  have h1 := sum_cesaroCoeff_range_succ (α - 1) n
  have h2 := sum_cesaroCoeff_range_succ (α - 1) (n + 1)
  rw [sub_add_cancel] at h1 h2
  rw [Finset.sum_range_succ (f := cesaroCoeff (α - 1)) (n + 1), h1] at h2
  linarith

/-- For every $\alpha > -1$ and $n \in \mathbb{N}$, the Cesàro binomial coefficient $A_n^{(\alpha)}$
is strictly positive. -/
theorem cesaroCoeff_pos {α : ℝ} (hα : -1 < α) (n : ℕ) : 0 < cesaroCoeff α n := by
  induction n with
  | zero =>
    rw [cesaroCoeff_zero]
    exact zero_lt_one
  | succ n ih =>
    rw [cesaroCoeff_succ]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_pos (mul_pos ih (by linarith [hn0])) (by linarith [hn0])

/-- For every $\alpha \ge -1$ and $n \in \mathbb{N}$, the Cesàro binomial coefficient
$A_n^{(\alpha)}$ is nonnegative. -/
theorem cesaroCoeff_nonneg {α : ℝ} (hα : -1 ≤ α) (n : ℕ) : 0 ≤ cesaroCoeff α n := by
  induction n with
  | zero =>
    rw [cesaroCoeff_zero]
    exact zero_le_one
  | succ n ih =>
    rw [cesaroCoeff_succ]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonneg (mul_nonneg ih (by linarith [hn0])) (by linarith [hn0])

/-- For every $\alpha > -1$ and $n \in \mathbb{N}$, $A_n^{(\alpha)} \neq 0$. -/
theorem cesaroCoeff_ne_zero {α : ℝ} (hα : -1 < α) (n : ℕ) : cesaroCoeff α n ≠ 0 :=
  (cesaroCoeff_pos hα n).ne'

/-- When $\alpha > 0$, the sequence $n \mapsto A_n^{(\alpha)}$ is strictly increasing. -/
theorem cesaroCoeff_strictMono {α : ℝ} (hα : 0 < α) : StrictMono (cesaroCoeff α) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hpos : 0 < cesaroCoeff α n := cesaroCoeff_pos (by linarith) n
  have hdiff := cesaroCoeff_succ_sub_self α n
  have hquot : 0 < cesaroCoeff α n * α / ((n : ℝ) + 1) :=
    div_pos (mul_pos hpos hα) (by positivity)
  linarith

/-- When $\alpha \ge 0$, the sequence $n \mapsto A_n^{(\alpha)}$ is monotone nondecreasing. -/
theorem cesaroCoeff_mono {α : ℝ} (hα : 0 ≤ α) : Monotone (cesaroCoeff α) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hpos : 0 < cesaroCoeff α n := cesaroCoeff_pos (by linarith) n
  have hdiff := cesaroCoeff_succ_sub_self α n
  have hquot : 0 ≤ cesaroCoeff α n * α / ((n : ℝ) + 1) :=
    div_nonneg (mul_nonneg hpos.le hα) (by positivity)
  linarith

/-- For $\alpha \ge 0$ and every $n \in \mathbb{N}$, $1 \le A_n^{(\alpha)}$. -/
theorem one_le_cesaroCoeff {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 1 ≤ cesaroCoeff α n := by
  simpa only [cesaroCoeff_zero] using cesaroCoeff_mono hα (Nat.zero_le n)

/-- For $\alpha > 0$ and every $n \ge 1$, $1 < A_n^{(\alpha)}$. -/
theorem one_lt_cesaroCoeff {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    1 < cesaroCoeff α n := by
  simpa only [cesaroCoeff_zero] using cesaroCoeff_strictMono hα hn

/-! ### 2. Two-Sided Andersen–Zygmund Power Bounds -/

private lemma sub_log_one_add_bounds {x : ℝ} (hx : 0 < 1 + x) :
    0 ≤ x - Real.log (1 + x) ∧ x - Real.log (1 + x) ≤ x ^ 2 / (1 + x) := by
  have hupper : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos hx]
  have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr hx
  have hlower_raw : Real.log (1 + x)⁻¹ ≤ (1 + x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlower_raw
  have hident : x + ((1 + x)⁻¹ - 1) = x ^ 2 / (1 + x) := by
    have hne : 1 + x ≠ 0 := hx.ne'
    field_simp [hne]
    ring
  exact ⟨by linarith, by linarith⟩

private lemma sum_inv_sq_range_succ_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (1 / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hstep : 1 / ((m : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ hm1.ne' hm2.ne']
      have hden : 0 < ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) := mul_pos hm1 hm2
      rw [div_le_div_iff₀ (sq_pos_of_pos hm2) hden]
      nlinarith
    rw [Nat.cast_add, Nat.cast_one]
    linarith

private lemma sum_inv_sq_range_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hpos : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith [sum_inv_sq_range_succ_le m]

private lemma log_add_one_le_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hquot : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
      field_simp [hn1.ne']
    have hlog : Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
      rw [← Real.log_div hn2.ne' hn1.ne']
      linarith [hquot]
    linarith

private lemma harmonic_succ_le_one_add_log (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (1 / ((j : ℝ) + 1)) ≤ 1 + Real.log ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hinv : ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) = 1 - 1 / ((m : ℝ) + 1 + 1) := by
      field_simp [hm2.ne']
      ring
    have hlog : 1 / ((m : ℝ) + 1 + 1) ≤ Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
      rw [Real.log_div hm1.ne' hm2.ne', hinv] at hle
      linarith
    linarith

private lemma harmonic_sub_log_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1))) - Real.log (n : ℝ) ∧
      (∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1))) - Real.log (n : ℝ) ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlog_mono : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
    Real.log_le_log hm_pos (by linarith)
  have hlow := log_add_one_le_harmonic (m + 1)
  have hhigh := harmonic_succ_le_one_add_log m
  rw [Nat.cast_add, Nat.cast_one] at hm_pos hlog_mono hlow ⊢
  exact ⟨by linarith, by linarith⟩

/-- General Andersen–Zygmund two-sided power bounds for all orders $\alpha > -1$: there exist
constants $C_1, C_2 > 0$ depending only on $\alpha$ such that
$C_1 n^\alpha < A_n^{(\alpha)} < C_2 n^\alpha$ for every integer $n \ge 1$. -/
theorem exists_pos_mul_rpow_lt_cesaroCoeff_of_neg_one_lt {α : ℝ} (hα : -1 < α) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ α < cesaroCoeff α n ∧ cesaroCoeff α n < C₂ * (n : ℝ) ^ α := by
  let δ : ℝ := min 1 (1 + α)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  let B : ℝ := |α| + 2 * α ^ 2 / δ + 1
  refine ⟨Real.exp (-B), Real.exp_pos (-B), Real.exp B, Real.exp_pos B, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact Nat.cast_pos.mpr this
  have hterm_ge : ∀ j : ℕ, δ ≤ 1 + α / ((j : ℝ) + 1) := fun j ↦ by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rcases le_or_gt 0 α with hα0 | hα0
    · have hdiv : 0 ≤ α / ((j : ℝ) + 1) := div_nonneg hα0 (by linarith [hj1])
      exact le_trans (min_le_left 1 (1 + α)) (by linarith)
    · have hdiv : α ≤ α / ((j : ℝ) + 1) := by
        rw [le_div_iff₀ (by linarith [hj1])]
        nlinarith [hj1]
      exact le_trans (min_le_right 1 (1 + α)) (by linarith)
  have hterm_pos : ∀ j ∈ Finset.range n, 1 + α / ((j : ℝ) + 1) ≠ 0 := fun j _ ↦
    (lt_of_lt_of_le hδ (hterm_ge j)).ne'
  have hlog_eq : Real.log (cesaroCoeff α n) =
      ∑ j ∈ Finset.range n, Real.log (1 + α / ((j : ℝ) + 1)) := by
    rw [cesaroCoeff_eq_prod, Real.log_prod hterm_pos]
  let H : ℝ := ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1))
  have hαH : ∑ j ∈ Finset.range n, (α / ((j : ℝ) + 1)) = α * H := by
    simp only [H, div_eq_mul_inv, one_mul, Finset.mul_sum]
  have hdiff_nonneg : 0 ≤ α * H - Real.log (cesaroCoeff α n) := by
    rw [← hαH, hlog_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun j _ ↦
      (sub_log_one_add_bounds (lt_of_lt_of_le hδ (hterm_ge j))).1
  have hdiff_le : α * H - Real.log (cesaroCoeff α n) ≤ 2 * α ^ 2 / δ := by
    rw [← hαH, hlog_eq, ← Finset.sum_sub_distrib]
    calc
      ∑ j ∈ Finset.range n, (α / ((j : ℝ) + 1) - Real.log (1 + α / ((j : ℝ) + 1)))
          ≤ ∑ j ∈ Finset.range n, ((α / ((j : ℝ) + 1)) ^ 2 / δ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_pos : 0 < 1 + α / ((j : ℝ) + 1) := lt_of_lt_of_le hδ (hterm_ge j)
        exact le_trans (sub_log_one_add_bounds hj_pos).2
          (div_le_div_of_nonneg_left (sq_nonneg _) hδ (hterm_ge j))
      _ = (α ^ 2 / δ) * ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_pow]
        ring
      _ ≤ (α ^ 2 / δ) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_range_le n) (div_nonneg (sq_nonneg α) hδ.le)
      _ = 2 * α ^ 2 / δ := by ring
  have hharm := harmonic_sub_log_bounds hn
  have hharm_abs : |H - Real.log (n : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hharm.1], hharm.2⟩
  have hα_harm_abs : |α * H - α * Real.log (n : ℝ)| ≤ |α| := by
    rw [← mul_sub, abs_mul]
    calc
      |α| * |H - Real.log (n : ℝ)| ≤ |α| * 1 :=
        mul_le_mul_of_nonneg_left hharm_abs (abs_nonneg α)
      _ = |α| := mul_one |α|
  have habs_α_harm := abs_le.mp hα_harm_abs
  have hlow_log : -B + α * Real.log (n : ℝ) < Real.log (cesaroCoeff α n) := by
    dsimp only [B]
    linarith [habs_α_harm.1]
  have hhigh_log : Real.log (cesaroCoeff α n) < B + α * Real.log (n : ℝ) := by
    dsimp only [B]
    linarith [habs_α_harm.2]
  have hcoeff_pos : 0 < cesaroCoeff α n := cesaroCoeff_pos hα n
  have hrpow : Real.exp (α * Real.log (n : ℝ)) = (n : ℝ) ^ α := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  constructor
  · have hexp := Real.exp_lt_exp.mpr hlow_log
    rwa [Real.exp_add, hrpow, Real.exp_log hcoeff_pos] at hexp
  · have hexp := Real.exp_lt_exp.mpr hhigh_log
    rwa [Real.exp_add, hrpow, Real.exp_log hcoeff_pos] at hexp

/-- Two-sided Andersen–Zygmund power bounds for $\alpha > 0$: there exist constants $C_1, C_2 > 0$
depending only on $\alpha$ such that $C_1 n^\alpha < A_n^{(\alpha)} < C_2 n^\alpha$ for every
integer $n \ge 1$. -/
theorem exists_pos_mul_rpow_lt_cesaroCoeff {α : ℝ} (hα : 0 < α) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ α < cesaroCoeff α n ∧ cesaroCoeff α n < C₂ * (n : ℝ) ^ α :=
  exists_pos_mul_rpow_lt_cesaroCoeff_of_neg_one_lt (by linarith)

/-! ### 3. Normalized Cesàro Kernel Weights -/

/-- The normalized Cesàro summability kernel weight
$$w_{n, k}^{(\alpha)} = \frac{A_{n - k}^{(\alpha)}}{A_n^{(\alpha)}}$$
for order $\alpha \in \mathbb{R}$ and indices $n, k \in \mathbb{N}$ (with truncated natural-number
subtraction $n - k = 0$ when $k > n$). -/
noncomputable def cesaroWeight (α : ℝ) (n k : ℕ) : ℝ :=
  cesaroCoeff α (n - k) / cesaroCoeff α n

theorem cesaroWeight_def (α : ℝ) (n k : ℕ) :
    cesaroWeight α n k = cesaroCoeff α (n - k) / cesaroCoeff α n := by
  rfl

@[simp, grind =]
theorem cesaroWeight_zero_right {α : ℝ} (hα : -1 < α) (n : ℕ) :
    cesaroWeight α n 0 = 1 := by
  rw [cesaroWeight, Nat.sub_zero, div_self (cesaroCoeff_ne_zero hα n)]

@[simp, grind =]
theorem cesaroWeight_zero_left (n k : ℕ) : cesaroWeight 0 n k = 1 := by
  simp [cesaroWeight]

/-- At order $\alpha = 1$, for $k \le n$ the normalized Cesàro weight reduces to the Fejér kernel
weight $\frac{n - k + 1}{n + 1}$. -/
theorem cesaroWeight_one_left {n k : ℕ} (hk : k ≤ n) :
    cesaroWeight 1 n k = ((n : ℝ) - k + 1) / ((n : ℝ) + 1) := by
  rw [cesaroWeight, cesaroCoeff_one_left, cesaroCoeff_one_left, Nat.cast_sub hk]

/-- On the diagonal $k = n$, the normalized Cesàro weight equals $(A_n^{(\alpha)})^{-1}$. -/
theorem cesaroWeight_self (α : ℝ) (n : ℕ) :
    cesaroWeight α n n = (cesaroCoeff α n)⁻¹ := by
  rw [cesaroWeight, Nat.sub_self, cesaroCoeff_zero, one_div]

/-- For every $\alpha > -1$ and $n, k \in \mathbb{N}$, the normalized Cesàro weight
$w_{n, k}^{(\alpha)}$ is strictly positive. -/
theorem cesaroWeight_pos {α : ℝ} (hα : -1 < α) (n k : ℕ) :
    0 < cesaroWeight α n k :=
  div_pos (cesaroCoeff_pos hα (n - k)) (cesaroCoeff_pos hα n)

/-- For every $\alpha > -1$ and $n, k \in \mathbb{N}$, $w_{n, k}^{(\alpha)} \ge 0$. -/
theorem cesaroWeight_nonneg {α : ℝ} (hα : -1 < α) (n k : ℕ) :
    0 ≤ cesaroWeight α n k :=
  (cesaroWeight_pos hα n k).le

/-- For $\alpha \ge 0$ and all $n, k \in \mathbb{N}$, $w_{n, k}^{(\alpha)} \le 1$. -/
theorem cesaroWeight_le_one {α : ℝ} (hα : 0 ≤ α) (n k : ℕ) :
    cesaroWeight α n k ≤ 1 := by
  rw [cesaroWeight, div_le_one (cesaroCoeff_pos (by linarith) n)]
  exact cesaroCoeff_mono hα (Nat.sub_le n k)

/-- For $\alpha > 0$ and $n, k \ge 1$, the normalized Cesàro weight satisfies the strict upper
bound $w_{n, k}^{(\alpha)} < 1$. -/
theorem cesaroWeight_lt_one {α : ℝ} (hα : 0 < α) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    cesaroWeight α n k < 1 := by
  rw [cesaroWeight, div_lt_one (cesaroCoeff_pos (by linarith) n)]
  exact cesaroCoeff_strictMono hα (Nat.sub_lt hn hk)

/-- When $\alpha \ge 0$, for each fixed $n \in \mathbb{N}$ the weight
$k \mapsto w_{n, k}^{(\alpha)}$ is antitone. -/
theorem cesaroWeight_antitone_right {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Antitone (cesaroWeight α n) := by
  intro k₁ k₂ hk
  rw [cesaroWeight, cesaroWeight]
  exact div_le_div_of_nonneg_right
    (cesaroCoeff_mono hα (Nat.sub_le_sub_left hk n))
    (cesaroCoeff_pos (by linarith) n).le

/-- Forward difference of normalized Cesàro weights in the summation index $k < n$:
$w_{n, k}^{(\alpha)} - w_{n, k + 1}^{(\alpha)} = A_{n - k}^{(\alpha - 1)} / A_n^{(\alpha)}$. -/
theorem cesaroWeight_sub_succ (α : ℝ) {n k : ℕ} (hk : k < n) :
    cesaroWeight α n k - cesaroWeight α n (k + 1) =
      cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n := by
  obtain ⟨m, hm⟩ : ∃ m, n - (k + 1) = m := ⟨n - (k + 1), rfl⟩
  have hnk : n - k = m + 1 := by omega
  rw [cesaroWeight, cesaroWeight, hnk, hm, ← sub_div, cesaroCoeff_succ_sub]

/-- Simultaneous index-shift identity $w_{n + 1, k + 1}^{(\alpha)} = w_{n, k}^{(\alpha)}
\frac{n + 1}{n + 1 + \alpha}$ for $\alpha > -1$ and all $n, k \in \mathbb{N}$. -/
theorem cesaroWeight_succ_succ {α : ℝ} (hα : -1 < α) (n k : ℕ) :
    cesaroWeight α (n + 1) (k + 1) =
      cesaroWeight α n k * (((n : ℝ) + 1) / ((n : ℝ) + 1 + α)) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hnα : ((n : ℝ) + 1 + α) ≠ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hc : cesaroCoeff α n ≠ 0 := cesaroCoeff_ne_zero hα n
  rw [cesaroWeight, cesaroWeight, Nat.succ_sub_succ_eq_sub, cesaroCoeff_succ]
  field_simp [hn1, hnα, hc]

/-- For every $\alpha > -1$ and fixed $k \in \mathbb{N}$, the normalized Cesàro weight
$w_{n, k}^{(\alpha)}$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_cesaroWeight_atTop_of_neg_one_lt {α : ℝ} (hα : -1 < α) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ cesaroWeight α n k) Filter.atTop (nhds 1) := by
  induction k with
  | zero =>
    simp_rw [cesaroWeight_zero_right hα]
    exact tendsto_const_nhds
  | succ k ih =>
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp_rw [cesaroWeight_succ_succ hα]
    have hinv : Filter.Tendsto (fun n : ℕ ↦ α / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hden : Filter.Tendsto (fun n : ℕ ↦ 1 + α / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    have hfac : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 1 + α))
        Filter.atTop (nhds 1) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 1 + α)) =
          fun n : ℕ ↦ (1 + α / ((n : ℝ) + 1))⁻¹ := by
        ext n
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn1]
      rw [heq]
      simpa only [inv_one] using hden.inv₀ one_ne_zero
    simpa only [mul_one] using ih.mul hfac

/-- Pointwise Toeplitz regularity of Cesàro weights: for $\alpha > 0$ and fixed $k \in \mathbb{N}$,
$\lim_{n \to \infty} w_{n, k}^{(\alpha)} = 1$. -/
theorem tendsto_cesaroWeight_atTop {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ cesaroWeight α n k) Filter.atTop (nhds 1) :=
  tendsto_cesaroWeight_atTop_of_neg_one_lt (by linarith) k

end PaperLib.Real
