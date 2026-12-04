/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Stirling
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Quantitative Bounds and Moment Expansions for Stirling and Bell Numbers

This module develops (under standard Lean axioms) falling-factorial power expansions over positive
indices, exponential-type upper bounds on Bell numbers and Stirling numbers of the second kind, a
sharp exponential lower bound on falling factorials, and finite-sum moment-expansion identities
governed by Stirling numbers of the second kind.

## Main results

- `Nat.sum_Icc_stirlingSecond_mul_descFactorial`,
  `Nat.sum_Icc_stirlingSecond_mul_factorial_div`: positive-index falling-factorial and
  factorial-ratio power expansions
  `m ^ s = ∑ j ∈ Finset.Icc 1 s, s.stirlingSecond j * m.descFactorial j`.
- `Nat.sum_Icc_stirlingSecond_le_factorial_div_mul_exp`,
  `Nat.bell_le_div_log_pow`, `Nat.stirlingSecond_le_div_log_pow`: Dobinski-type exponential
  generating bound and the explicit upper bound
  `∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) ≤ (s / Real.log s) ^ s` for `3 ≤ s`.
- `Nat.pow_le_exp_mul_descFactorial`: exponential lower bound
  `(m : ℝ) ^ j ≤ Real.exp j * (m.descFactorial j : ℝ)` whenever `3 * j ≤ 2 * m`.
- `Finset.sum_indicator_pow_eq_stirlingSecond`, `Finset.sum_prod_image_eq_stirlingSecond`:
  exact moment-expansion identities for powers of indicator sums and image-product sums over
  tuples `Fin s → S`.
- `Nat.stirlingSecondBounds_witnesses`: concrete non-vacuity witnesses at `s = 3` and `s = 4`.

## References

- L. Comtet, *Advanced Combinatorics*, Springer, 1974, doi:10.1007/978-94-010-2196-8.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  doi:10.1017/cbo9780511801655.
- C. A. Charalambides, *Combinatorial Methods in Discrete Distributions*, Wiley, 2005,
  doi:10.1002/0471733180.
- G.-C. Rota, *The Number of Partitions of a Set*, The American Mathematical Monthly (1964),
  doi:10.1080/00029890.1964.11992270.
- N. M. Temme, *Asymptotic Estimates of Stirling Numbers*, Studies in Applied Mathematics (1993),
  doi:10.1002/sapm1993893233.

## Tags

Stirling numbers, Bell numbers, falling factorial, moment expansion
-/

public section

open scoped Finset

/-! ### Falling-factorial power expansions -/

namespace Nat

private lemma range_succ_eq_insert_zero_Icc (s : ℕ) :
    Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
  ext j
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma stirlingSecond_zero_of_one_le {s : ℕ} (hs : 1 ≤ s) : s.stirlingSecond 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact Nat.stirlingSecond_succ_zero k

/-- Positive-index falling-factorial expansion
$\sum_{j=1}^{s} \genfrac{\{}{\}}{0pt}{}{s}{j} \, m^{\underline{j}} = m^s$ for all $s \ge 1$ and
$m \in \mathbb{N}$. -/
theorem sum_Icc_stirlingSecond_mul_descFactorial {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 s, s.stirlingSecond j * m.descFactorial j = m ^ s := by
  have hpow := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m s
  rw [range_succ_eq_insert_zero_Icc, Finset.sum_insert (by simp),
    stirlingSecond_zero_of_one_le hs, zero_mul, zero_add] at hpow
  exact hpow.symm

/-- Real factorial-ratio power expansion
$\sum_{j=1}^{s} \genfrac{\{}{\}}{0pt}{}{s}{j} \frac{m!}{(m - j)!} = m^s$ for all $1 \le s \le m$. -/
theorem sum_Icc_stirlingSecond_mul_factorial_div {s m : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) :
    ∑ j ∈ Finset.Icc 1 s,
      (s.stirlingSecond j : ℝ) * ((m.factorial : ℝ) / ((m - j).factorial : ℝ)) = (m : ℝ) ^ s := by
  have hcast :
      ∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) * (m.descFactorial j : ℝ) = (m : ℝ) ^ s := by
    exact_mod_cast sum_Icc_stirlingSecond_mul_descFactorial hs m
  rw [← hcast]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := le_trans (Finset.mem_Icc.mp hj).2 hsm
  have hfac_ne : (((m - j).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
  have hmul : (((m - j).factorial : ℕ) : ℝ) * (m.descFactorial j : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hjm
  congr 1
  exact (div_eq_iff hfac_ne).mpr (by linarith)

/-! ### Exponential upper bounds for Bell and Stirling numbers of the second kind -/

/-- Dobinski-type exponential generating bound
$\sum_{j=1}^{s} \genfrac{\{}{\}}{0pt}{}{s}{j} \le \frac{s!}{x^s} \exp(e^x - 1)$ for all
$s \in \mathbb{N}$ and $x > 0$. -/
theorem sum_Icc_stirlingSecond_le_factorial_div_mul_exp (s : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) ≤
      (s.factorial : ℝ) / x ^ s * Real.exp (Real.exp x - 1) := by
  have hterm : ∀ j : ℕ,
      (s.stirlingSecond j : ℝ) * x ^ s / (s.factorial : ℝ) ≤
        (Real.exp x - 1) ^ j / (j.factorial : ℝ) := fun j ↦ by
    have hsum := Real.hasSum_stirlingSecond_div_factorial j x
    exact le_hasSum hsum s fun n _ ↦ by positivity
  have hnonneg : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx.le)
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) * x ^ s / (s.factorial : ℝ) ≤
        Real.exp (Real.exp x - 1) := by
    calc
      ∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) * x ^ s / (s.factorial : ℝ)
          ≤ ∑ j ∈ Finset.Icc 1 s, (Real.exp x - 1) ^ j / (j.factorial : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ ∑ j ∈ Finset.range (s + 1), (Real.exp x - 1) ^ j / (j.factorial : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ by positivity)
            simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
            omega
      _ ≤ Real.exp (Real.exp x - 1) := Real.sum_le_exp_of_nonneg hnonneg (s + 1)
  have hfactor :
      ∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) * x ^ s / (s.factorial : ℝ) =
        (∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ)) * (x ^ s / (s.factorial : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfactor] at hsum_le
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hpow_pos : (0 : ℝ) < x ^ s := pow_pos hx s
  have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hfac_pos.le hpow_pos.le)
  have hcancel :
      (s.factorial : ℝ) / x ^ s *
          ((∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ)) * (x ^ s / (s.factorial : ℝ))) =
        ∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) := by
    field_simp [hfac_pos.ne', hpow_pos.ne']
  linarith

private lemma factorial_mul_exp_neg_one_le {s : ℕ} (hs : 1 ≤ s) :
    (s.factorial : ℝ) * Real.exp (-1) ≤ Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hanti : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hs_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hden_pos :
      (0 : ℝ) < Real.sqrt (2 * (k + 1 : ℕ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    positivity
  have h1 : (((k + 1).factorial : ℕ) : ℝ) ≤
      Real.exp 1 / Real.sqrt 2 *
        (Real.sqrt (2 * (k + 1 : ℕ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) :=
    (div_le_iff₀ hden_pos).mp hanti
  have hsqrt : Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (k + 1 : ℕ) :=
    Real.sqrt_mul (by norm_num) _
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h2 : (((k + 1).factorial : ℕ) : ℝ) ≤
      Real.exp 1 * Real.sqrt (k + 1 : ℕ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    rw [hsqrt] at h1
    have hsimp :
        Real.exp 1 / Real.sqrt 2 *
            (Real.sqrt 2 * Real.sqrt (k + 1 : ℕ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) =
          Real.exp 1 * Real.sqrt (k + 1 : ℕ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
      field_simp [hsqrt2_ne]
    linarith
  have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-1)).le
  have hexp_cancel : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (((k + 1).factorial : ℕ) : ℝ) * Real.exp (-1)
        ≤ Real.exp 1 * Real.sqrt (k + 1 : ℕ) *
            (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) * Real.exp (-1) := hmul
    _ = (Real.exp 1 * Real.exp (-1)) *
          (Real.sqrt (k + 1 : ℕ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := by ring
    _ = Real.sqrt (k + 1 : ℕ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          rw [hexp_cancel, one_mul]

private lemma bell_le_div_log_pow_of_ge_sixteen {s : ℕ} (hs : 16 ≤ s) :
    (∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ)) ≤ ((s : ℝ) / Real.log s) ^ s := by
  -- Step 1: apply the Dobinski generating bound at `x = log (s / 2)` and Stirling's upper bound.
  have hs_real : (16 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs2_gt1 : (1 : ℝ) < (s : ℝ) / 2 := by linarith
  have hx_pos : 0 < Real.log ((s : ℝ) / 2) := Real.log_pos hs2_gt1
  have hlog_s_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hdob := sum_Icc_stirlingSecond_le_factorial_div_mul_exp s hx_pos
  have hexp_x : Real.exp (Real.log ((s : ℝ) / 2)) = (s : ℝ) / 2 :=
    Real.exp_log (by linarith)
  have hfac := factorial_mul_exp_neg_one_le (by omega : 1 ≤ s)
  have hstep1 :
      (s.factorial : ℝ) / Real.log ((s : ℝ) / 2) ^ s *
          Real.exp (Real.exp (Real.log ((s : ℝ) / 2)) - 1) ≤
        Real.sqrt s * ((s : ℝ) / (Real.exp 1 * Real.log ((s : ℝ) / 2))) ^ s *
          Real.exp ((s : ℝ) / 2) := by
    rw [hexp_x, Real.exp_sub]
    have hrewrite :
        (s.factorial : ℝ) / Real.log ((s : ℝ) / 2) ^ s * (Real.exp ((s : ℝ) / 2) / Real.exp 1) =
          ((s.factorial : ℝ) * Real.exp (-1)) *
            (Real.exp ((s : ℝ) / 2) / Real.log ((s : ℝ) / 2) ^ s) := by
      rw [Real.exp_neg]
      ring
    rw [hrewrite]
    have hcoeff_nonneg : 0 ≤ Real.exp ((s : ℝ) / 2) / Real.log ((s : ℝ) / 2) ^ s := by positivity
    refine (mul_le_mul_of_nonneg_right hfac hcoeff_nonneg).trans_eq ?_
    rw [div_pow, div_pow, mul_pow]
    ring
  -- Step 2: bound `log (log s / log (s / 2)) ≤ 1 / 3` and `log s ≤ s / 3` for `s ≥ 16`.
  have hlog_ge : 3 * Real.log 2 ≤ Real.log ((s : ℝ) / 2) := by
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ (s : ℝ) / 2 := by linarith
    calc
      3 * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log ((s : ℝ) / 2) := Real.log_le_log (by positivity) h8
  have hlog_split : Real.log s = Real.log 2 + Real.log ((s : ℝ) / 2) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    congr 1
    ring
  have hratio_le : Real.log s / Real.log ((s : ℝ) / 2) - 1 ≤ 1 / 3 := by
    have hdiv : Real.log s / Real.log ((s : ℝ) / 2) - 1 = Real.log 2 / Real.log ((s : ℝ) / 2) := by
      rw [hlog_split, add_div, div_self hx_pos.ne']
      ring
    rw [hdiv, div_le_iff₀ hx_pos]
    linarith
  have hlog_ratio : Real.log (Real.log s / Real.log ((s : ℝ) / 2)) ≤ 1 / 3 :=
    (Real.log_le_sub_one_of_pos (_root_.div_pos hlog_s_pos hx_pos)).trans hratio_le
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc
      Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4e
      _ = 2 := Real.log_exp 2
  have hlog_s_le : Real.log s ≤ (s : ℝ) / 3 := by
    have hsplit4 : Real.log s = Real.log 4 + Real.log ((s : ℝ) / 4) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      congr 1
      ring
    have hle4 : Real.log ((s : ℝ) / 4) ≤ (s : ℝ) / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    linarith
  -- Step 3: show the cofactor `√s * (log s / (e * log (s / 2)))^s * exp (s / 2)` is at most `1`.
  have hexp_neg :
      Real.log (Real.sqrt s * (Real.log s / (Real.exp 1 * Real.log ((s : ℝ) / 2))) ^ s *
        Real.exp ((s : ℝ) / 2)) ≤ 0 := by
    have hterm_pos : 0 < Real.log s / (Real.exp 1 * Real.log ((s : ℝ) / 2)) := by positivity
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.sqrt_pos.mpr hs_pos).ne' (pow_pos hterm_pos s).ne',
      Real.log_sqrt hs_pos.le, Real.log_pow, Real.log_exp]
    have hlog_quot :
        Real.log (Real.log s / (Real.exp 1 * Real.log ((s : ℝ) / 2))) =
          Real.log (Real.log s / Real.log ((s : ℝ) / 2)) - 1 := by
      rw [show Real.log s / (Real.exp 1 * Real.log ((s : ℝ) / 2)) =
            (Real.log s / Real.log ((s : ℝ) / 2)) / Real.exp 1 by ring,
        Real.log_div (_root_.div_pos hlog_s_pos hx_pos).ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog_quot]
    nlinarith
  have hfactor_le_one :
      Real.sqrt s * (Real.log s / (Real.exp 1 * Real.log ((s : ℝ) / 2))) ^ s *
        Real.exp ((s : ℝ) / 2) ≤ 1 := by
    have hprod_pos :
        0 < Real.sqrt s * (Real.log s / (Real.exp 1 * Real.log ((s : ℝ) / 2))) ^ s *
          Real.exp ((s : ℝ) / 2) := by positivity
    have hle := Real.exp_le_exp.mpr hexp_neg
    rwa [Real.exp_log hprod_pos, Real.exp_zero] at hle
  have hstep2 :
      Real.sqrt s * ((s : ℝ) / (Real.exp 1 * Real.log ((s : ℝ) / 2))) ^ s *
          Real.exp ((s : ℝ) / 2) ≤ ((s : ℝ) / Real.log s) ^ s := by
    have hmul := mul_le_mul_of_nonneg_left hfactor_le_one
      (pow_nonneg (div_nonneg hs_pos.le hlog_s_pos.le) s)
    refine le_trans (le_of_eq ?_) (hmul.trans (by rw [mul_one]))
    rw [div_pow, div_pow, div_pow]
    field_simp [hlog_s_pos.ne', (Real.exp_pos 1).ne', hx_pos.ne']
  exact hdob.trans (hstep1.trans hstep2)

private lemma bell_eq_sum_Icc_stirlingSecond {s : ℕ} (hs : 1 ≤ s) :
    s.bell = ∑ j ∈ Finset.Icc 1 s, s.stirlingSecond j := by
  rw [Nat.bell_eq_sum_stirlingSecond, range_succ_eq_insert_zero_Icc, Finset.sum_insert (by simp),
    stirlingSecond_zero_of_one_le hs, zero_add]

private lemma bell_le_div_log_pow_of_small {s p : ℕ} (hs : 3 ≤ s) (hp : 1 ≤ p)
    (hlog : (s : ℝ) ^ (2 : ℕ) ≤ ((27 : ℝ) / 10) ^ p)
    (hbell : s.bell * p ^ s ≤ (2 * s) ^ s) :
    (∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ)) ≤ ((s : ℝ) / Real.log s) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_s_pos : 0 < Real.log s := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_ge : (27 : ℝ) / 10 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hs2_le_exp : (s : ℝ) ^ (2 : ℕ) ≤ Real.exp p := by
    calc
      (s : ℝ) ^ (2 : ℕ) ≤ ((27 : ℝ) / 10) ^ p := hlog
      _ ≤ (Real.exp 1) ^ p := pow_le_pow_left₀ (by norm_num) he_ge p
      _ = Real.exp p := by rw [← Real.exp_nat_mul, mul_one]
  have hlog_le : Real.log s ≤ (p : ℝ) / 2 := by
    have h1 : Real.log ((s : ℝ) ^ (2 : ℕ)) ≤ Real.log (Real.exp p) :=
      Real.log_le_log (by positivity) hs2_le_exp
    rw [Real.log_pow, Real.log_exp] at h1
    norm_num at h1
    linarith
  have hdiv_le : (2 * (s : ℝ)) / (p : ℝ) ≤ (s : ℝ) / Real.log s := by
    rw [div_le_div_iff₀ hp_pos hlog_s_pos]
    nlinarith
  have hbell_real : (s.bell : ℝ) ≤ ((2 * (s : ℝ)) / (p : ℝ)) ^ s := by
    rw [div_pow, le_div_iff₀ (pow_pos hp_pos s)]
    exact_mod_cast hbell
  have hsum_eq : ∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) = (s.bell : ℝ) := by
    exact_mod_cast (bell_eq_sum_Icc_stirlingSecond (by omega : 1 ≤ s)).symm
  rw [hsum_eq]
  exact hbell_real.trans (pow_le_pow_left₀ (by positivity) hdiv_le s)

private lemma bell_succ_range (n : ℕ) :
    (n + 1).bell =
      ∑ i ∈ Finset.range (n + 1), (n.descFactorial i / i.factorial) * (n - i).bell := by
  rw [Nat.bell_succ, Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.choose_eq_descFactorial_div_factorial]

private def bellTable : List ℕ :=
  [1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147, 115975, 678570, 4213597, 27644437, 190899322,
    1382958545]

private lemma bell_eq_bellTable {n : ℕ} (hn : n ≤ 15) : n.bell = bellTable.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact Nat.bell_zero
    | succ k =>
      rw [bell_succ_range]
      have hcongr :
          ∑ i ∈ Finset.range (k + 1), (k.descFactorial i / i.factorial) * (k - i).bell =
            ∑ i ∈ Finset.range (k + 1),
              (k.descFactorial i / i.factorial) * bellTable.getD (k - i) 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k + 1 := Finset.mem_range.mp hi
        rw [ih (k - i) (by omega) (by omega)]
      rw [hcongr]
      have hk : k ≤ 14 := by omega
      interval_cases k <;> decide

private def smallBellExponent (s : ℕ) : ℕ :=
  if s ≤ 4 then 3 else if s ≤ 7 then 4 else if s ≤ 11 then 5 else 6

private lemma bell_le_div_log_pow_of_lt_sixteen {s : ℕ} (hs3 : 3 ≤ s) (hs16 : s < 16) :
    (∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ)) ≤ ((s : ℝ) / Real.log s) ^ s := by
  refine bell_le_div_log_pow_of_small (p := smallBellExponent s) hs3 ?_ ?_ ?_
  · interval_cases s <;> decide
  · interval_cases s <;> norm_num [smallBellExponent]
  · rw [bell_eq_bellTable (by omega)]
    interval_cases s <;> decide

/-- Exponential-type upper bound on the $s$-th Bell number (written as the positive-index sum of
Stirling numbers of the second kind):
$\sum_{j=1}^{s} \genfrac{\{}{\}}{0pt}{}{s}{j} \le (s / \log s)^s$ for every integer $s \ge 3$. -/
theorem bell_le_div_log_pow {s : ℕ} (hs : 3 ≤ s) :
    (∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ)) ≤ ((s : ℝ) / Real.log s) ^ s := by
  by_cases h16 : 16 ≤ s
  · exact bell_le_div_log_pow_of_ge_sixteen h16
  · exact bell_le_div_log_pow_of_lt_sixteen hs (by omega)

/-- Upper bound $\genfrac{\{}{\}}{0pt}{}{s}{j} \le (s / \log s)^s$ on every Stirling number of the
second kind with $3 \le s$ and $1 \le j \le s$. -/
theorem stirlingSecond_le_div_log_pow {s j : ℕ} (hs : 3 ≤ s) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    (s.stirlingSecond j : ℝ) ≤ ((s : ℝ) / Real.log s) ^ s := by
  have hsingle : (s.stirlingSecond j : ℝ) ≤ ∑ k ∈ Finset.Icc 1 s, (s.stirlingSecond k : ℝ) :=
    Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨hj1, hjs⟩)
  exact hsingle.trans (bell_le_div_log_pow hs)

/-! ### Exponential lower bound on falling factorials -/

/-- Exponential lower bound $m^j \le e^j \, m^{\underline{j}}$ on falling factorials whenever
$3 j \le 2 m$. -/
theorem pow_le_exp_mul_descFactorial {m j : ℕ} (hjm : 3 * j ≤ 2 * m) :
    (m : ℝ) ^ j ≤ Real.exp j * (m.descFactorial j : ℝ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp
  -- Step 1: rewrite `m ^ j / m.descFactorial j` as the product `∏ r < j, m / (m - r)`.
  have hmj_nat : j < m := by omega
  have hmj_pos : (0 : ℝ) < (m : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (m : ℝ) := by exact_mod_cast hmj_nat
    linarith
  have hmj_ge : (j : ℝ) / 2 ≤ (m : ℝ) - (j : ℝ) := by
    have : 3 * (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hjm
    linarith
  have hdesc_eq : (m.descFactorial j : ℝ) = ∏ r ∈ Finset.range j, ((m : ℝ) - (r : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := le_trans (Nat.le_of_lt (Finset.mem_range.mp hr)) hmj_nat.le
    exact Nat.cast_sub hrm
  have hdesc_pos : (0 : ℝ) < (m.descFactorial j : ℝ) := by
    rw [hdesc_eq]
    refine Finset.prod_pos fun r hr ↦ ?_
    have hrj : (r : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
    linarith
  have hratio_eq :
      (m : ℝ) ^ j / (m.descFactorial j : ℝ) =
        ∏ r ∈ Finset.range j, ((m : ℝ) / ((m : ℝ) - (r : ℝ))) := by
    rw [hdesc_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  -- Step 2: apply `1 + u ≤ exp u` factorwise and bound the resulting exponent sum by `j`.
  have hprod_le :
      ∏ r ∈ Finset.range j, ((m : ℝ) / ((m : ℝ) - (r : ℝ))) ≤
        ∏ r ∈ Finset.range j, Real.exp ((r : ℝ) / ((m : ℝ) - (r : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hrj : (r : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
      have hmr_pos : (0 : ℝ) < (m : ℝ) - (r : ℝ) := by linarith
      exact div_nonneg (Nat.cast_nonneg m) hmr_pos.le
    · have hrj : (r : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
      have hmr_pos : (0 : ℝ) < (m : ℝ) - (r : ℝ) := by linarith
      have hrewrite : (m : ℝ) / ((m : ℝ) - (r : ℝ)) = (r : ℝ) / ((m : ℝ) - (r : ℝ)) + 1 := by
        field_simp [hmr_pos.ne']
        ring
      rw [hrewrite]
      exact Real.add_one_le_exp _
  have hsum_le : ∑ r ∈ Finset.range j, (r : ℝ) / ((m : ℝ) - (r : ℝ)) ≤ (j : ℝ) := by
    have hstep1 :
        ∑ r ∈ Finset.range j, (r : ℝ) / ((m : ℝ) - (r : ℝ)) ≤
          ∑ r ∈ Finset.range j, (r : ℝ) / ((m : ℝ) - (j : ℝ)) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrj : (r : ℝ) < (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) hmj_pos (by linarith)
    have hsum_id : ∑ r ∈ Finset.range j, (r : ℝ) ≤ (j : ℝ) * (j : ℝ) / 2 := by
      have hnat : 2 * ∑ r ∈ Finset.range j, r = j * (j - 1) := by
        rw [mul_comm]
        exact Finset.sum_range_id_mul_two j
      have hreal : 2 * ∑ r ∈ Finset.range j, (r : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
        have h1 : (2 : ℝ) * ∑ r ∈ Finset.range j, (r : ℝ) = ((j * (j - 1) : ℕ) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using
            congrArg (Nat.cast (R := ℝ)) hnat
        rw [h1, Nat.cast_mul, Nat.cast_sub hj_pos, Nat.cast_one]
      nlinarith
    have hstep2 :
        ∑ r ∈ Finset.range j, (r : ℝ) / ((m : ℝ) - (j : ℝ)) ≤ (j : ℝ) := by
      rw [← Finset.sum_div, div_le_iff₀ hmj_pos]
      have hj_real : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
      nlinarith
    exact hstep1.trans hstep2
  -- Step 3: combine the product and exponent bounds and clear the positive denominator.
  have hratio_le : (m : ℝ) ^ j / (m.descFactorial j : ℝ) ≤ Real.exp j := by
    calc
      (m : ℝ) ^ j / (m.descFactorial j : ℝ)
          = ∏ r ∈ Finset.range j, ((m : ℝ) / ((m : ℝ) - (r : ℝ))) := hratio_eq
      _ ≤ ∏ r ∈ Finset.range j, Real.exp ((r : ℝ) / ((m : ℝ) - (r : ℝ))) := hprod_le
      _ = Real.exp (∑ r ∈ Finset.range j, (r : ℝ) / ((m : ℝ) - (r : ℝ))) :=
            (Real.exp_sum _ _).symm
      _ ≤ Real.exp j := Real.exp_le_exp.mpr hsum_le
  exact (div_le_iff₀ hdesc_pos).mp hratio_le

end Nat

/-! ### Moment-expansion identities for indicator sums and image products -/

namespace Finset

/-- Stirling moment-expansion identity for a sum of indicators: for any finite set `S`, decidable
predicate `P`, and $s \ge 1$,
$\left(\sum_{a \in S} \mathbf{1}_{P(a)}\right)^s =
\sum_{j=1}^{s} \genfrac{\{}{\}}{0pt}{}{s}{j} j!
\sum_{T \subseteq S,\ |T| = j} \mathbf{1}_{T \subseteq P}$. -/
theorem sum_indicator_pow_eq_stirlingSecond {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] {s : ℕ} (hs : 1 ≤ s) :
    (∑ a ∈ S, if P a then (1 : ℝ) else 0) ^ s =
      ∑ j ∈ Finset.Icc 1 s,
        (s.stirlingSecond j : ℝ) * (j.factorial : ℝ) *
          ∑ T ∈ S.powersetCard j, if ∀ a ∈ T, P a then (1 : ℝ) else 0 := by
  set m : ℕ := #(S.filter P) with hm_def
  have hlhs : (∑ a ∈ S, if P a then (1 : ℝ) else 0) = (m : ℝ) := by
    rw [Finset.sum_boole, hm_def]
  rw [hlhs]
  have hinner : ∀ j : ℕ,
      (∑ T ∈ S.powersetCard j, if ∀ a ∈ T, P a then (1 : ℝ) else 0) = (m.choose j : ℝ) := by
    intro j
    rw [Finset.sum_boole]
    have hfilt :
        (S.powersetCard j).filter (fun T ↦ ∀ a ∈ T, P a) = (S.filter P).powersetCard j := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
      constructor
      · rintro ⟨⟨hTS, hcard⟩, hP⟩
        exact ⟨fun a ha ↦ ⟨hTS ha, hP a ha⟩, hcard⟩
      · rintro ⟨hT, hcard⟩
        exact ⟨⟨fun a ha ↦ (hT ha).1, hcard⟩, fun a ha ↦ (hT ha).2⟩
    rw [hfilt, Finset.card_powersetCard, hm_def]
  simp_rw [hinner]
  have hcast :
      (m : ℝ) ^ s = ∑ j ∈ Finset.Icc 1 s, (s.stirlingSecond j : ℝ) * (m.descFactorial j : ℝ) := by
    exact_mod_cast (Nat.sum_Icc_stirlingSecond_mul_descFactorial hs m).symm
  rw [hcast]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

/-- Exact Stirling expansion of image-product sums over tuples `Fin s → S`: for any finite set `S`,
function `f : α → ℝ`, and $s \ge 1$,
$\sum_{g : \mathrm{Fin}\, s \to S} \prod_{a \in \mathrm{im}(g)} f(a) =
\sum_{j=1}^{s} \genfrac{\{}{\}}{0pt}{}{s}{j} j!
\sum_{T \subseteq S,\ |T| = j} \prod_{a \in T} f(a)$. -/
theorem sum_prod_image_eq_stirlingSecond {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (∑ g : Fin s → S, ∏ a ∈ Finset.univ.image (fun i ↦ (g i : α)), f a) =
      ∑ j ∈ Finset.Icc 1 s,
        (s.stirlingSecond j : ℝ) * (j.factorial : ℝ) *
          ∑ T ∈ S.powersetCard j, ∏ a ∈ T, f a := by
  -- Step 1: group tuples by their nonempty image `T ⊆ S` of cardinality `1 ≤ j ≤ s`.
  let img : (Fin s → S) → Finset α := fun g ↦ Finset.univ.image (fun i ↦ (g i : α))
  let U : Finset (Finset α) := (Finset.Icc 1 s).biUnion fun j ↦ S.powersetCard j
  have hmaps : ∀ g ∈ (Finset.univ : Finset (Fin s → S)), img g ∈ U := fun g _ ↦ by
    have hsub : img g ⊆ S := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact (g i).2
    have hpos : 1 ≤ #(img g) := by
      have hne : (img g).Nonempty :=
        ⟨(g ⟨0, by omega⟩ : α), Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      exact Finset.one_le_card.mpr hne
    have hle : #(img g) ≤ s :=
      (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
    exact Finset.mem_biUnion.mpr
      ⟨#(img g), Finset.mem_Icc.mpr ⟨hpos, hle⟩, Finset.mem_powersetCard.mpr ⟨hsub, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 s : Set ℕ) fun j ↦ S.powersetCard j := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ hne ?_
    exact (Finset.mem_powersetCard.mp hT₁).2.symm.trans (Finset.mem_powersetCard.mp hT₂).2
  -- Step 2: count each fiber via bijection with surjections `Fin s ↠ T`.
  have hfiber_card : ∀ j ∈ Finset.Icc 1 s, ∀ T ∈ S.powersetCard j,
      #{g : Fin s → S | img g = T} = j.factorial * s.stirlingSecond j := by
    intro j _ T hT
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rw [← Fintype.card_subtype]
    let e : {g : Fin s → S // img g = T} ≃ {h : Fin s → T // Function.Surjective h} :=
      { toFun := fun ⟨g, hg⟩ ↦
          ⟨fun i ↦ ⟨(g i : α), by
            rw [← hg]
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩,
          fun ⟨a, ha⟩ ↦ by
            have ha' : a ∈ img g := hg.symm ▸ ha
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha'
            exact ⟨i, Subtype.ext hi⟩⟩
        invFun := fun ⟨h, hh⟩ ↦
          ⟨fun i ↦ ⟨(h i : α), hTS (h i).2⟩, by
            ext a
            simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              exact (h i).2
            · intro ha
              obtain ⟨i, hi⟩ := hh ⟨a, ha⟩
              exact ⟨i, congrArg Subtype.val hi⟩⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl)
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl) }
    rw [Fintype.card_congr e, Fintype.card_surjective, Fintype.card_coe, Fintype.card_fin, hTcard]
  -- Step 3: sum over fibers and substitute the surjection count `j! * S(s, j)`.
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hconst :
      ∑ g ∈ Finset.univ with img g = T, ∏ a ∈ img g, f a =
        ∑ g ∈ Finset.univ with img g = T, ∏ a ∈ T, f a :=
    Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  rw [hconst, Finset.sum_const, hfiber_card j hj T hT, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  ring

end Finset

/-! ### Non-vacuity witnesses at `s = 3` and `s = 4` -/

namespace Nat

/-- Concrete non-vacuity witnesses at $s = 3$ and $s = 4$ verifying the falling-factorial and
factorial-ratio power expansions, the $(s / \log s)^s$ upper bounds on Bell and Stirling numbers
of the second kind, the falling-factorial lower bound, and both Stirling moment-expansion
identities on nontrivial finite sets. -/
theorem stirlingSecondBounds_witnesses :
    (∑ j ∈ Finset.Icc 1 3, Nat.stirlingSecond 3 j * Nat.descFactorial 5 j = 5 ^ 3) ∧
    (∑ j ∈ Finset.Icc 1 4,
      (Nat.stirlingSecond 4 j : ℝ) * ((Nat.factorial 5 : ℝ) / ((5 - j).factorial : ℝ)) =
        (5 : ℝ) ^ 4) ∧
    (∑ j ∈ Finset.Icc 1 3, (Nat.stirlingSecond 3 j : ℝ) ≤ ((3 : ℝ) / Real.log 3) ^ 3) ∧
    (∑ j ∈ Finset.Icc 1 4, (Nat.stirlingSecond 4 j : ℝ) ≤ ((4 : ℝ) / Real.log 4) ^ 4) ∧
    ((Nat.stirlingSecond 4 2 : ℝ) ≤ ((4 : ℝ) / Real.log 4) ^ 4) ∧
    ((6 : ℝ) ^ 4 ≤ Real.exp 4 * (Nat.descFactorial 6 4 : ℝ)) ∧
    ((∑ a ∈ ({0, 1, 2} : Finset ℕ), if a < 2 then (1 : ℝ) else 0) ^ 3 =
      ∑ j ∈ Finset.Icc 1 3,
        (Nat.stirlingSecond 3 j : ℝ) * (j.factorial : ℝ) *
          ∑ T ∈ ({0, 1, 2} : Finset ℕ).powersetCard j, if ∀ a ∈ T, a < 2 then (1 : ℝ) else 0) ∧
    ((∑ g : Fin 3 → ({1, 2} : Finset ℕ),
        ∏ a ∈ Finset.univ.image (fun i ↦ (g i : ℕ)), (a : ℝ)) =
      ∑ j ∈ Finset.Icc 1 3,
        (Nat.stirlingSecond 3 j : ℝ) * (j.factorial : ℝ) *
          ∑ T ∈ ({1, 2} : Finset ℕ).powersetCard j, ∏ a ∈ T, (a : ℝ)) := by
  exact ⟨sum_Icc_stirlingSecond_mul_descFactorial (by decide) 5,
    sum_Icc_stirlingSecond_mul_factorial_div (by decide) (by decide),
    bell_le_div_log_pow (by decide),
    bell_le_div_log_pow (by decide),
    stirlingSecond_le_div_log_pow (by decide) (by decide) (by decide),
    pow_le_exp_mul_descFactorial (by decide),
    Finset.sum_indicator_pow_eq_stirlingSecond ({0, 1, 2} : Finset ℕ) (· < 2) (by decide),
    Finset.sum_prod_image_eq_stirlingSecond ({1, 2} : Finset ℕ) (fun a ↦ (a : ℝ)) (by decide)⟩

end Nat
