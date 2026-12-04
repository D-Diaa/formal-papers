/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Guzmán Sánchez–Luca Exponential–Logarithmic Elimination Lemma

This module proves the elementary transcendental elimination inequality of Pethő–de Weger and
Guzmán Sánchez–Luca (2014, Lemma 7), used to derive explicit upper bounds on integer parameters in
Baker's method from inequalities of the form $x / (\log x)^m < T$.

## Main declarations

- `Real.guzmanSanchezLuca_rpow`: real-exponent form: if $m \ge 1$, $T > (4 m^2)^m$, and
  $x / (\log x)^m < T$, then $x < 2^m T (\log T)^m$.
- `Real.guzmanSanchezLuca`: natural-exponent form for $m \in \mathbb{N}$ with $1 \le m$.
- `Real.guzmanSanchezLuca_lt_of_lt_mul_rpow`, `Real.guzmanSanchezLuca_lt_of_lt_mul_pow`:
  cleared-denominator variants assuming $x < T (\log x)^m$ (and $1 < x$).
- `Real.exists_guzmanSanchezLuca_witness`: non-vacuity witness at $(m, T, x) = (1, 5, 6)$.
- `Real.exists_not_guzmanSanchezLuca_of_le_threshold`,
  `Real.exists_not_guzmanSanchezLuca_of_le_one`: sharpness counterexamples showing that neither
  the threshold $T > (4 m^2)^m$ (failing at $m = 2$, $T = 3 > e$, $x = 15$) nor $T > 1$ (failing
  at $m = 1$, $T = 1/2$, $x = 1/2$) can be omitted.
-/

public section

namespace Real

private lemma log_two_lt_one : log 2 < 1 :=
  log_two_lt_d9.trans (by norm_num)

private lemma log_sub_log_le_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a - log a ≤ b - log b := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hlog : log (b / a) ≤ b / a - 1 := log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [log_div hb_pos.ne' ha_pos.ne'] at hlog
  have hdiv : (b - a) / a ≤ b - a := div_le_self (sub_nonneg.mpr hab) ha
  have hsub : b / a - 1 = (b - a) / a := by field_simp [ha_pos.ne']
  linarith

private lemma two_mul_log_lt_self {m : ℝ} (hm : 1 ≤ m) : log (2 * m) < m := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  rw [log_mul two_ne_zero hm_pos.ne']
  have hlogm : log m ≤ m - 1 := log_le_sub_one_of_pos hm_pos
  linarith [log_two_lt_one]

/-- **Guzmán Sánchez–Luca exponential–logarithmic elimination lemma (real exponent)**:
if $m \ge 1$, $T > (4 m^2)^m$, and $x / (\log x)^m < T$, then $x < 2^m T (\log T)^m$. -/
theorem guzmanSanchezLuca_rpow {m T x : ℝ} (hm : 1 ≤ m) (hT : (4 * m ^ 2) ^ m < T)
    (hx : x / (log x) ^ m < T) :
    x < (2 : ℝ) ^ m * T * (log T) ^ m := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have h4m2_ge4 : (4 : ℝ) ≤ 4 * m ^ 2 := by nlinarith
  have h4m2_pos : 0 < 4 * m ^ 2 := by linarith
  have hexp1_lt4 : exp 1 < 4 := exp_one_lt_d9.trans (by norm_num)
  have hw0_gt1 : 1 < log (4 * m ^ 2) := by
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ < log 4 := log_lt_log (exp_pos 1) hexp1_lt4
      _ ≤ log (4 * m ^ 2) := log_le_log (by norm_num) h4m2_ge4
  have hT_gt_exp : exp m < T := by
    calc exp m = (exp 1) ^ m := by rw [rpow_def_of_pos (exp_pos 1), log_exp, one_mul]
      _ ≤ (4 * m ^ 2) ^ m := rpow_le_rpow (exp_pos 1).le (hexp1_lt4.le.trans h4m2_ge4) hm_pos.le
      _ < T := hT
  have hT_pos : 0 < T := (exp_pos m).trans hT_gt_exp
  have hlogT_gt_m : m < log T := by
    have h := log_lt_log (exp_pos m) hT_gt_exp
    rwa [log_exp] at h
  have hlogT_gt1 : 1 < log T := hm.trans_lt hlogT_gt_m
  let x₀ : ℝ := (2 : ℝ) ^ m * T * (log T) ^ m
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_gt_exp : exp 1 < x₀ := by
    have h1 : (2 : ℝ) ^ m ≥ 2 := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ m := rpow_le_rpow_of_exponent_le one_le_two hm
    have h2 : (log T) ^ m ≥ 1 := one_le_rpow hlogT_gt1.le hm_pos.le
    have hT_gt4 : (4 : ℝ) < T := by
      have h4_le : (4 : ℝ) ≤ (4 * m ^ 2) ^ m := by
        calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (rpow_one 4).symm
          _ ≤ (4 : ℝ) ^ m := rpow_le_rpow_of_exponent_le (by norm_num) hm
          _ ≤ (4 * m ^ 2) ^ m := rpow_le_rpow (by norm_num) h4m2_ge4 hm_pos.le
      exact h4_le.trans_lt hT
    have h12 : 8 < (2 : ℝ) ^ m * T := by nlinarith
    have hx₀_gt8 : 8 < x₀ := by
      change 8 < (2 : ℝ) ^ m * T * (log T) ^ m
      nlinarith
    exact hexp1_lt4.trans (by linarith)
  by_contra hle
  push Not at hle
  have hx_gt_exp : exp 1 < x := hx₀_gt_exp.trans_le hle
  have hx_pos : 0 < x := (exp_pos 1).trans hx_gt_exp
  have hlogx_gt1 : 1 < log x := by
    have h := log_lt_log (exp_pos 1) hx_gt_exp
    rwa [log_exp] at h
  have hlogx_pow_pos : 0 < (log x) ^ m := rpow_pos_of_pos (zero_lt_one.trans hlogx_gt1) m
  have hx_lt_mul : x < T * (log x) ^ m := (div_lt_iff₀ hlogx_pow_pos).mp hx
  have hlog_ub : log x < log T + m * log (log x) := by
    have h := log_lt_log hx_pos hx_lt_mul
    rwa [log_mul hT_pos.ne' hlogx_pow_pos.ne', log_rpow (zero_lt_one.trans hlogx_gt1)] at h
  have hlog_lb : log x₀ ≤ log x := log_le_log hx₀_pos hle
  have hlogx₀_eq : log x₀ = m * log 2 + log T + m * log (log T) := by
    change log ((2 : ℝ) ^ m * T * (log T) ^ m) = _
    have hlogT_pos : 0 < log T := zero_lt_one.trans hlogT_gt1
    rw [log_mul (mul_pos (rpow_pos_of_pos zero_lt_two m) hT_pos).ne'
        (rpow_pos_of_pos hlogT_pos m).ne',
      log_mul (rpow_pos_of_pos zero_lt_two m).ne' hT_pos.ne',
      log_rpow zero_lt_two, log_rpow hlogT_pos]
  let z : ℝ := log x / m
  let z₀ : ℝ := log x₀ / m
  have hz₀_eq : z₀ = log T / m + log (2 * log T) := by
    dsimp [z₀]
    rw [hlogx₀_eq, log_mul two_ne_zero (zero_lt_one.trans hlogT_gt1).ne']
    field_simp [hm_pos.ne']
    ring
  have hz₀_ge1 : 1 ≤ z₀ := by
    rw [hz₀_eq]
    have h1 : 1 ≤ log T / m := (one_le_div hm_pos).mpr hlogT_gt_m.le
    have h2 : 0 ≤ log (2 * log T) := log_nonneg (by linarith)
    linarith
  have hz_ge : z₀ ≤ z := div_le_div_of_nonneg_right hlog_lb hm_pos.le
  have hz_sub_log : z₀ - log z₀ ≤ z - log z := log_sub_log_le_of_one_le hz₀_ge1 hz_ge
  have hz_ub : z - log z < log T / m + log m := by
    have hlog_z : log (log x) = log m + log z := by
      rw [show log x = m * z by exact (mul_div_cancel₀ (log x) hm_pos.ne').symm,
        log_mul hm_pos.ne' (div_pos (zero_lt_one.trans hlogx_gt1) hm_pos).ne']
    rw [hlog_z] at hlog_ub
    have hdiv : log x / m < (log T + m * (log m + log z)) / m :=
      div_lt_div_of_pos_right hlog_ub hm_pos
    have hrhs : (log T + m * (log m + log z)) / m = log T / m + log m + log z := by
      field_simp [hm_pos.ne']
      ring
    change z < _ at hdiv
    rw [hrhs] at hdiv
    linarith
  let w : ℝ := log T / m
  let w₀ : ℝ := log (4 * m ^ 2)
  have hw₀_gt_w : w₀ < w := by
    have h4pow : m * w₀ < log T := by
      have h := log_lt_log (rpow_pos_of_pos h4m2_pos m) hT
      rwa [log_rpow h4m2_pos] at h
    exact (lt_div_iff₀ hm_pos).mpr (by linarith)
  have hw_sub_log : w₀ - log w₀ ≤ w - log w :=
    log_sub_log_le_of_one_le hw0_gt1.le hw₀_gt_w.le
  have hw₀_eq : w₀ = 2 * log (2 * m) := by
    dsimp [w₀]
    rw [show (4 : ℝ) * m ^ 2 = (2 * m) ^ 2 by ring, log_pow]
    norm_num
  have h2m_gt1 : 1 < 2 * m := by linarith
  have hlog2m_pos : 0 < log (2 * m) := log_pos h2m_gt1
  have hlog2m_lt_m : log (2 * m) < m := two_mul_log_lt_self hm
  have hw₀_bound : log (2 * m) ≤ w₀ - log w₀ := by
    have hlog_w₀ : log w₀ < log (2 * m) := by
      rw [hw₀_eq]
      exact log_lt_log (by positivity) (by linarith)
    rw [hw₀_eq] at *
    linarith
  have hm_z₀_le : m * z₀ ≤ 2 * log T := by
    have h1 : log (2 * m) ≤ w - log w := hw₀_bound.trans hw_sub_log
    have hlog_eq : log (2 * m) + log w = log (2 * log T) := by
      rw [← log_mul (by linarith) (div_pos (zero_lt_one.trans hlogT_gt1) hm_pos).ne']
      change log (2 * m * (log T / m)) = log (2 * log T)
      congr 1
      field_simp [hm_pos.ne']
    have hstep : log (2 * log T) ≤ log T / m := by
      change log (2 * m) ≤ log T / m - log (log T / m) at h1
      change log (2 * m) + log (log T / m) = log (2 * log T) at hlog_eq
      linarith
    have hm_mul := mul_le_mul_of_nonneg_left hstep hm_pos.le
    rw [mul_div_cancel₀ _ hm_pos.ne'] at hm_mul
    rw [hz₀_eq, mul_add, mul_div_cancel₀ _ hm_pos.ne']
    linarith
  have hm_z₀_pos : 0 < m * z₀ := mul_pos hm_pos (zero_lt_one.trans_le hz₀_ge1)
  have hlog_mz₀ : log (m * z₀) ≤ log (2 * log T) :=
    log_le_log hm_z₀_pos hm_z₀_le
  rw [log_mul hm_pos.ne' (zero_lt_one.trans_le hz₀_ge1).ne'] at hlog_mz₀
  linarith

/-- **Guzmán Sánchez–Luca exponential–logarithmic elimination lemma (natural exponent)**:
if $m \in \mathbb{N}$ satisfies $1 \le m$, $T > (4 m^2)^m$, and $x / (\log x)^m < T$, then
$x < 2^m T (\log T)^m$. -/
theorem guzmanSanchezLuca {m : ℕ} {T x : ℝ} (hm : 1 ≤ m) (hT : (4 * (m : ℝ) ^ 2) ^ m < T)
    (hx : x / (log x) ^ m < T) :
    x < (2 : ℝ) ^ m * T * (log T) ^ m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hT' : (4 * (m : ℝ) ^ 2) ^ (m : ℝ) < T := by simpa [rpow_natCast] using hT
  have hx' : x / (log x) ^ (m : ℝ) < T := by simpa [rpow_natCast] using hx
  simpa [rpow_natCast] using guzmanSanchezLuca_rpow hmR hT' hx'

/-- Cleared-denominator real-exponent form of `Real.guzmanSanchezLuca_rpow`:
if $m \ge 1$, $T > (4 m^2)^m$, $1 < x$, and $x < T (\log x)^m$, then
$x < 2^m T (\log T)^m$. -/
theorem guzmanSanchezLuca_lt_of_lt_mul_rpow {m T x : ℝ} (hm : 1 ≤ m) (hT : (4 * m ^ 2) ^ m < T)
    (hx1 : 1 < x) (hx : x < T * (log x) ^ m) :
    x < (2 : ℝ) ^ m * T * (log T) ^ m :=
  guzmanSanchezLuca_rpow hm hT ((div_lt_iff₀ (rpow_pos_of_pos (log_pos hx1) m)).mpr hx)

/-- Cleared-denominator natural-exponent form of `Real.guzmanSanchezLuca`:
if $m \in \mathbb{N}$ satisfies $1 \le m$, $T > (4 m^2)^m$, $1 < x$, and $x < T (\log x)^m$, then
$x < 2^m T (\log T)^m$. -/
theorem guzmanSanchezLuca_lt_of_lt_mul_pow {m : ℕ} {T x : ℝ} (hm : 1 ≤ m)
    (hT : (4 * (m : ℝ) ^ 2) ^ m < T) (hx1 : 1 < x) (hx : x < T * (log x) ^ m) :
    x < (2 : ℝ) ^ m * T * (log T) ^ m :=
  guzmanSanchezLuca hm hT ((div_lt_iff₀ (pow_pos (log_pos hx1) m)).mpr hx)

/-- Non-vacuity witness for `Real.guzmanSanchezLuca`: at $(m, T, x) = (1, 5, 6)$,
all hypotheses hold jointly and $6 < 2^1 \cdot 5 \cdot \log 5$. -/
theorem exists_guzmanSanchezLuca_witness :
    ∃ (m : ℕ) (T x : ℝ),
      1 ≤ m ∧ (4 * (m : ℝ) ^ 2) ^ m < T ∧ 1 < x ∧ x / (log x) ^ m < T ∧
      x < (2 : ℝ) ^ m * T * (log T) ^ m := by
  refine ⟨1, 5, 6, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
  · have hlog6 : (6 / 5 : ℝ) < log 6 := by
      have h5 : (exp 1) ^ 6 < (6 : ℝ) ^ 5 := by
        have h : exp 1 < 2.72 := exp_one_lt_d9.trans (by norm_num)
        calc (exp 1) ^ 6 < (2.72 : ℝ) ^ 6 := pow_lt_pow_left₀ h (exp_pos 1).le (by decide)
          _ < (6 : ℝ) ^ 5 := by norm_num
      have hlog := log_lt_log (pow_pos (exp_pos 1) 6) h5
      rw [log_pow, log_pow, log_exp, mul_one] at hlog
      norm_num at hlog
      linarith
    rw [pow_one, div_lt_iff₀ (by linarith)]
    linarith
  · have hlog5 : 1 < log 5 := by
      calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
        _ < log 5 := log_lt_log (exp_pos 1) (exp_one_lt_d9.trans (by norm_num))
    rw [pow_one, pow_one]
    linarith

/-- **Sharpness of the threshold $T > (4 m^2)^m$**: even assuming $T > e$ and $x > e$ (hence
$\log T > 1$ and $\log x > 1$), the hypothesis $(4 m^2)^m < T$ cannot be omitted, as shown at
$(m, T, x) = (2, 3, 15)$ where $15 / (\log 15)^2 < 3$ yet $15 > 2^2 \cdot 3 \cdot (\log 3)^2$. -/
theorem exists_not_guzmanSanchezLuca_of_le_threshold :
    ∃ (m : ℕ) (T x : ℝ),
      1 ≤ m ∧ exp 1 < T ∧ T ≤ (4 * (m : ℝ) ^ 2) ^ m ∧ exp 1 < x ∧
      x / (log x) ^ m < T ∧ (2 : ℝ) ^ m * T * (log T) ^ m ≤ x := by
  refine ⟨2, 3, 15, by decide, exp_one_lt_d9.trans (by norm_num), by norm_num,
    exp_one_lt_d9.trans (by norm_num), ?_, ?_⟩
  · have hexp_lt : (exp 1) ^ 5 < (15 : ℝ) ^ 2 := by
      have h := exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 2.72)
      have h5 : (exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ h (exp_pos 1).le (by decide)
      norm_num at h5 ⊢
      linarith
    have hlog5 : (5 : ℝ) < 2 * log 15 := by
      have h := log_lt_log (pow_pos (exp_pos 1) 5) hexp_lt
      rw [log_pow, log_pow, log_exp, mul_one] at h
      norm_num at h
      linarith
    have hlog_sq : (5 : ℝ) < (log 15) ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · have hlog3_pos : 0 < log 3 := log_pos (by norm_num)
    have hlog3_lt : log 3 < 1.1 := log_three_lt_d9.trans (by norm_num)
    have hsq : (log 3) ^ 2 ≤ 5 / 4 := by nlinarith
    norm_num
    linarith

/-- **Sharpness of $T > 1$**: at $(m, T, x) = (1, 1/2, 1/2)$, one has $m \ge 1$, $T > 0$,
$x > 0$, $x \ne 1$, and $x / (\log x)^m < T$ (negative left-hand side), yet
$2^m T (\log T)^m < 0 < x$. -/
theorem exists_not_guzmanSanchezLuca_of_le_one :
    ∃ (m : ℕ) (T x : ℝ),
      1 ≤ m ∧ 0 < T ∧ T < 1 ∧ 0 < x ∧ x ≠ 1 ∧
      x / (log x) ^ m < T ∧ (2 : ℝ) ^ m * T * (log T) ^ m ≤ x := by
  refine ⟨1, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hlog : log (1 / 2 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
    have hneg : (1 / 2 : ℝ) / log (1 / 2 : ℝ) < 0 := div_neg_of_pos_of_neg (by norm_num) hlog
    rw [pow_one]
    linarith
  · have hlog : log (1 / 2 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
    rw [pow_one, pow_one]
    linarith

end Real
