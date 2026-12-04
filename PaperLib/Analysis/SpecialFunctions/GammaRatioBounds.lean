module

public import Mathlib.Probability.Distributions.Beta

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Explicit Non-Asymptotic Stirling Bounds for Real Gamma Ratios and Beta Functions

This module establishes explicit, non-asymptotic two-sided Stirling bounds for the shifted real
Gamma quotient `Real.Gamma y / Real.Gamma (y + s)` and the Euler Beta function
`ProbabilityTheory.beta y s` in the regime `1 < y` and `0 < s`:

* `Real.gamma_div_gamma_add_le`:
  `Real.Gamma y / Real.Gamma (y + s) ≤ Real.exp (s + 4) / y ^ s`.
* `Real.le_gamma_div_gamma_add`:
  `Real.exp (-(s ^ 2 + 4)) / y ^ s ≤ Real.Gamma y / Real.Gamma (y + s)`.
* `Real.beta_le_exp_div_rpow`:
  `ProbabilityTheory.beta y s ≤ Real.Gamma s * Real.exp (s + 4) / y ^ s`.
* `Real.exp_div_rpow_le_beta`:
  `Real.Gamma s * Real.exp (-(s ^ 2 + 4)) / y ^ s ≤ ProbabilityTheory.beta y s`.
-/

public section

namespace Real

private lemma stirling_gamma_log_le {z : ℝ} (hz : 1 < z) :
    |Real.log (Real.Gamma z) -
      ((z - 1 / 2) * Real.log z - z + Real.log (2 * Real.pi) / 2)| ≤ 2 := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (z : ℂ))
    (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg hz0.le, abs_zero]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr hz0.ne')
  have hnorm_g : ‖Complex.Gamma (z : ℂ)‖ = Real.Gamma z := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hz0).le]
  have hnorm_z : ‖(z : ℂ)‖ = z := by
    rw [Complex.norm_real, Real.norm_of_nonneg hz0.le]
  rw [hnorm_g, hnorm_z, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  exact hst.trans (div_le_self zero_le_two hz.le)

/-- Explicit non-asymptotic Stirling upper bound
`Real.Gamma y / Real.Gamma (y + s) ≤ Real.exp (s + 4) / y ^ s` for `1 < y` and `0 < s`. -/
theorem gamma_div_gamma_add_le {y s : ℝ} (hy : 1 < y) (hs : 0 < s) :
    Real.Gamma y / Real.Gamma (y + s) ≤ Real.exp (s + 4) / y ^ s := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hys0 : 0 < y + s := by linarith
  have hys1 : 1 < y + s := by linarith
  obtain ⟨hy_low, hy_high⟩ := abs_sub_le_iff.mp (stirling_gamma_log_le hy)
  obtain ⟨hys_low, hys_high⟩ := abs_sub_le_iff.mp (stirling_gamma_log_le hys1)
  have hlog_le : Real.log y ≤ Real.log (y + s) := Real.log_le_log hy0 (by linarith)
  have hmul_le : (y - 1 / 2) * Real.log y ≤ (y - 1 / 2) * Real.log (y + s) :=
    mul_le_mul_of_nonneg_left hlog_le (by linarith)
  have hs_le : s * Real.log y ≤ s * Real.log (y + s) :=
    mul_le_mul_of_nonneg_left hlog_le hs.le
  have hlog_ratio :
      Real.log (Real.Gamma y / Real.Gamma (y + s)) ≤ (s + 4) - s * Real.log y := by
    rw [Real.log_div (Real.Gamma_pos_of_pos hy0).ne' (Real.Gamma_pos_of_pos hys0).ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ratio
  have hratio_pos : 0 < Real.Gamma y / Real.Gamma (y + s) :=
    div_pos (Real.Gamma_pos_of_pos hy0) (Real.Gamma_pos_of_pos hys0)
  rw [Real.exp_log hratio_pos, Real.exp_sub, mul_comm s (Real.log y),
    ← Real.rpow_def_of_pos hy0] at hexp
  exact hexp

/-- Explicit non-asymptotic Stirling lower bound
`Real.exp (-(s ^ 2 + 4)) / y ^ s ≤ Real.Gamma y / Real.Gamma (y + s)`
for `1 < y` and `0 < s`. -/
theorem le_gamma_div_gamma_add {y s : ℝ} (hy : 1 < y) (hs : 0 < s) :
    Real.exp (-(s ^ 2 + 4)) / y ^ s ≤ Real.Gamma y / Real.Gamma (y + s) := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hys0 : 0 < y + s := by linarith
  have hys1 : 1 < y + s := by linarith
  obtain ⟨hy_low, hy_high⟩ := abs_sub_le_iff.mp (stirling_gamma_log_le hy)
  obtain ⟨hys_low, hys_high⟩ := abs_sub_le_iff.mp (stirling_gamma_log_le hys1)
  have hdiv_pos : 0 < (y + s) / y := div_pos hys0 hy0
  have hlog_div : Real.log ((y + s) / y) ≤ s / y := by
    have h := Real.log_le_sub_one_of_pos hdiv_pos
    refine h.trans_eq ?_
    field_simp [hy0.ne']
    ring
  have hlog_sub : Real.log (y + s) - Real.log y = Real.log ((y + s) / y) :=
    (Real.log_div hys0.ne' hy0.ne').symm
  have hlog_nn : 0 ≤ Real.log ((y + s) / y) :=
    Real.log_nonneg ((one_le_div hy0).mpr (by linarith))
  have hmul_diff : (y - 1 / 2) * (Real.log (y + s) - Real.log y) ≤ s := by
    rw [hlog_sub]
    calc
      (y - 1 / 2) * Real.log ((y + s) / y) ≤ y * (s / y) :=
        mul_le_mul (by linarith) hlog_div hlog_nn hy0.le
      _ = s := mul_div_cancel₀ s hy0.ne'
  have hlog_ys : Real.log (y + s) ≤ Real.log y + s := by
    have hsy : s / y ≤ s := div_le_self hs.le hy.le
    linarith
  have hs_mul : s * Real.log (y + s) ≤ s * Real.log y + s ^ 2 := by nlinarith
  have hlog_ratio :
      -(s ^ 2 + 4) - s * Real.log y ≤ Real.log (Real.Gamma y / Real.Gamma (y + s)) := by
    rw [Real.log_div (Real.Gamma_pos_of_pos hy0).ne' (Real.Gamma_pos_of_pos hys0).ne']
    have hsplit : (y - 1 / 2) * Real.log y - (y + s - 1 / 2) * Real.log (y + s) =
        -(y - 1 / 2) * (Real.log (y + s) - Real.log y) - s * Real.log (y + s) := by ring
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ratio
  have hratio_pos : 0 < Real.Gamma y / Real.Gamma (y + s) :=
    div_pos (Real.Gamma_pos_of_pos hy0) (Real.Gamma_pos_of_pos hys0)
  rw [Real.exp_log hratio_pos, Real.exp_sub, mul_comm s (Real.log y),
    ← Real.rpow_def_of_pos hy0] at hexp
  exact hexp

/-- Explicit non-asymptotic Stirling upper bound for the Euler Beta function:
`ProbabilityTheory.beta y s ≤ Real.Gamma s * Real.exp (s + 4) / y ^ s`
for `1 < y` and `0 < s`. -/
theorem beta_le_exp_div_rpow {y s : ℝ} (hy : 1 < y) (hs : 0 < s) :
    ProbabilityTheory.beta y s ≤ Real.Gamma s * Real.exp (s + 4) / y ^ s := by
  have hGs : 0 ≤ Real.Gamma s := (Real.Gamma_pos_of_pos hs).le
  calc
    ProbabilityTheory.beta y s
      = Real.Gamma s * (Real.Gamma y / Real.Gamma (y + s)) := by
        rw [ProbabilityTheory.beta]; ring
    _ ≤ Real.Gamma s * (Real.exp (s + 4) / y ^ s) :=
        mul_le_mul_of_nonneg_left (gamma_div_gamma_add_le hy hs) hGs
    _ = Real.Gamma s * Real.exp (s + 4) / y ^ s := by ring

/-- Explicit non-asymptotic Stirling lower bound for the Euler Beta function:
`Real.Gamma s * Real.exp (-(s ^ 2 + 4)) / y ^ s ≤ ProbabilityTheory.beta y s`
for `1 < y` and `0 < s`. -/
theorem exp_div_rpow_le_beta {y s : ℝ} (hy : 1 < y) (hs : 0 < s) :
    Real.Gamma s * Real.exp (-(s ^ 2 + 4)) / y ^ s ≤ ProbabilityTheory.beta y s := by
  have hGs : 0 ≤ Real.Gamma s := (Real.Gamma_pos_of_pos hs).le
  calc
    Real.Gamma s * Real.exp (-(s ^ 2 + 4)) / y ^ s
      = Real.Gamma s * (Real.exp (-(s ^ 2 + 4)) / y ^ s) := by ring
    _ ≤ Real.Gamma s * (Real.Gamma y / Real.Gamma (y + s)) :=
        mul_le_mul_of_nonneg_left (le_gamma_div_gamma_add hy hs) hGs
    _ = ProbabilityTheory.beta y s := by
        rw [ProbabilityTheory.beta]; ring

end Real

end
