module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Euler Power Comparison Inequalities

This module establishes the strict tangent-line lower bound for the real exponential function,
Euler's power comparison inequality $b^a < a^b$ for real numbers $e \le a < b$, its
specializations at base $a = e$ ($b^e < e^b$) and at $(a, b) = (e, \pi)$ ($\pi^e < e^\pi$),
and boundary examples on the diagonal $a = b$ and below $e$.

## Main declarations

* `Real.add_one_lt_exp_of_ne_zero`: strict tangent-line bound $x + 1 < \exp(x)$ for $x \ne 0$
  (alias for `Real.add_one_lt_exp`).
* `Real.mul_log_lt_mul_log_of_exp_one_le`: logarithmic form $a \log b < b \log a$ for
  $\exp(1) \le a < b$.
* `Real.rpow_lt_rpow_of_exp_one_le`: Euler's power inequality $b^a < a^b$ for $\exp(1) \le a < b$.
* `Real.rpow_exp_one_lt_exp`, `Real.rpow_exp_one_lt_exp_one_rpow`: specializations
  $b^{\exp(1)} < \exp(b)$ and $b^{\exp(1)} < \exp(1)^b$ for $\exp(1) < b$.
* `Real.pi_rpow_exp_one_lt_exp_pi`, `Real.pi_rpow_exp_one_lt_exp_one_rpow_pi`: classical
  comparisons $\pi^{\exp(1)} < \exp(\pi)$ and $\pi^{\exp(1)} < \exp(1)^\pi$.
* `Real.exp_one_lt_pi`: the comparison $\exp(1) < \pi$.
* `Real.not_rpow_lt_self`, `Real.one_rpow_two_lt_two_rpow_one`,
  `Real.two_rpow_three_lt_three_rpow_two`, `Real.four_rpow_two_eq_two_rpow_four`:
  boundary examples at $a = b$ and in the regime $a < \exp(1)$.
-/

public section

namespace Real

/-- Strict tangent-line inequality at the origin: for every nonzero real number `x`,
`x + 1 < Real.exp x`. -/
theorem add_one_lt_exp_of_ne_zero {x : ℝ} (hx : x ≠ 0) : x + 1 < Real.exp x :=
  Real.add_one_lt_exp hx

/-- Logarithmic form of Euler's power inequality: if `Real.exp 1 ≤ a` and `a < b`, then
`a * Real.log b < b * Real.log a` (equivalently `(Real.log b) / b < (Real.log a) / a`). -/
theorem mul_log_lt_mul_log_of_exp_one_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    a * Real.log b < b * Real.log a := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hdiv_gt : 1 < b / a := (one_lt_div ha_pos).mpr hab
  have htan : b / a < Real.exp (b / a - 1) := by
    have h := Real.add_one_lt_exp (sub_ne_zero.mpr hdiv_gt.ne')
    linarith
  have hlog_div : Real.log b - Real.log a < b / a - 1 := by
    have hlog := Real.log_lt_log (div_pos hb_pos ha_pos) htan
    rw [Real.log_exp, Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
    exact hlog
  have hmul_sub : a * Real.log b - a * Real.log a < b - a := by
    have hmul := mul_lt_mul_of_pos_left hlog_div ha_pos
    have hrhs : a * (b / a - 1) = b - a := by
      rw [mul_sub, mul_div_cancel₀ b ha_pos.ne', mul_one]
    linarith
  have hlog_ge : 1 ≤ Real.log a := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) ha
  have hba_le : b - a ≤ b * Real.log a - a * Real.log a := by
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    nlinarith
  linarith

/-- Euler's power comparison inequality: for all real numbers `a` and `b` satisfying
`Real.exp 1 ≤ a` and `a < b`, one has `b ^ a < a ^ b`. -/
theorem rpow_lt_rpow_of_exp_one_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a < b) :
    b ^ a < a ^ b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_trans ha_pos hab
  rw [Real.rpow_def_of_pos hb_pos, Real.rpow_def_of_pos ha_pos, mul_comm (Real.log b) a,
    mul_comm (Real.log a) b]
  exact Real.exp_lt_exp.mpr (mul_log_lt_mul_log_of_exp_one_le ha hab)

/-- Euler's exponential-power comparison: for every real `b` with `Real.exp 1 < b`,
`b ^ Real.exp 1 < Real.exp b`. -/
theorem rpow_exp_one_lt_exp {b : ℝ} (hb : Real.exp 1 < b) : b ^ Real.exp 1 < Real.exp b := by
  have h := rpow_lt_rpow_of_exp_one_le le_rfl hb
  rwa [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul] at h

/-- `Real.rpow` form of Euler's exponential-power comparison: for every real `b` with
`Real.exp 1 < b`, `b ^ Real.exp 1 < (Real.exp 1) ^ b`. -/
theorem rpow_exp_one_lt_exp_one_rpow {b : ℝ} (hb : Real.exp 1 < b) :
    b ^ Real.exp 1 < (Real.exp 1) ^ b :=
  rpow_lt_rpow_of_exp_one_le le_rfl hb

/-- Classical constant comparison `Real.exp 1 < Real.pi`. -/
theorem exp_one_lt_pi : Real.exp 1 < Real.pi :=
  lt_trans Real.exp_one_lt_three Real.pi_gt_three

/-- Classical comparison between `π^e` and `e^π`: `Real.pi ^ Real.exp 1 < Real.exp Real.pi`. -/
theorem pi_rpow_exp_one_lt_exp_pi : Real.pi ^ Real.exp 1 < Real.exp Real.pi :=
  rpow_exp_one_lt_exp exp_one_lt_pi

/-- `Real.rpow` comparison between `π^e` and `e^π`:
`Real.pi ^ Real.exp 1 < (Real.exp 1) ^ Real.pi`. -/
theorem pi_rpow_exp_one_lt_exp_one_rpow_pi : Real.pi ^ Real.exp 1 < (Real.exp 1) ^ Real.pi :=
  rpow_exp_one_lt_exp_one_rpow exp_one_lt_pi

/-- On the diagonal `a = b`, the strict inequality `b ^ a < a ^ b` fails. -/
theorem not_rpow_lt_self (a : ℝ) : ¬ (a ^ a < a ^ a) :=
  lt_irrefl (a ^ a)

/-- Below `Real.exp 1`, taking `a = 1 < b = 2` reverses the inequality:
`(1 : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ (1 : ℝ)`. -/
theorem one_rpow_two_lt_two_rpow_one : (1 : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by
  norm_num

/-- Even when `Real.exp 1 < b`, taking `a = 2 < Real.exp 1` and `b = 3` reverses the inequality:
`(2 : ℝ) ^ (3 : ℝ) < (3 : ℝ) ^ (2 : ℝ)`. -/
theorem two_rpow_three_lt_three_rpow_two : (2 : ℝ) ^ (3 : ℝ) < (3 : ℝ) ^ (2 : ℝ) := by
  norm_num

/-- At `a = 2 < Real.exp 1 < 4 = b`, equality `(4 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (4 : ℝ)` holds. -/
theorem four_rpow_two_eq_two_rpow_four : (4 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by
  norm_num

end Real
