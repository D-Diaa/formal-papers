module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.UniformRadius

import PaperLib.NumberTheory.Analytic.SelbergDelange.Coefficients
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Majorant-Transfer Selberg–Delange Theorem

This module proves the uniform Selberg–Delange leading asymptotic
`PaperLib.AnalyticNumberTheory.selberg_delange_of_majorant` for arithmetic sequences `a : ℕ → ℂ`
dominated by a nonnegative real majorant `b : ℕ → ℝ` (`‖a n‖ ≤ b n`), where `a` and `b` satisfy
`HasPropertyP` with complex exponent `‖w‖ ≤ B`, nonnegative real majorant exponent `0 ≤ w_b ≤ B`
(`w.re ≤ w_b`), and `L`-series polynomial majorant growth of order `K_L`. All results hold under
standard Lean axioms.

## Main results

- `PaperLib.AnalyticNumberTheory.selberg_delange_of_majorant`: uniform unsmoothed asymptotic
  `∑_{1 ≤ n ≤ x} a n = x μ_0(G, w) (log x)^{w - 1} + O((M + M_b + M_L) x (log x)^{w_b - 2})`
  for all `3 ≤ x`.

## References

- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. 163, Amer. Math. Soc., 2015, Ch. II.5, Theorem 5.2, ISBN 978-0-8218-9854-3.
-/

public section

open AnalyticNumberTheory

namespace PaperLib.AnalyticNumberTheory

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Part 1: Elementary Cesàro-1 Majorant Unsmoothing Inequalities -/

private noncomputable def cesaroSumC (f : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * ((y - (n : ℝ) : ℝ) : ℂ)

private noncomputable def cesaroSumR (b : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (y - (n : ℝ))

private lemma cesaroSumC_ofReal (b : ℕ → ℝ) (y : ℝ) :
    cesaroSumC (fun n ↦ (b n : ℂ)) y = (cesaroSumR b y : ℂ) := by
  simp only [cesaroSumC, cesaroSumR, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma cesaroSumC_diff_eq (f : ℕ → ℂ) {y h : ℝ} (hh : 0 ≤ h) :
    (cesaroSumC f (y + h) - cesaroSumC f y) - (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) * (h : ℂ) =
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, f n * (((y + h) - (n : ℝ) : ℝ) : ℂ) := by
  have hfl : ⌊y⌋₊ ≤ ⌊y + h⌋₊ := Nat.floor_mono (by linarith)
  have hsub_set : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊y + h⌋₊ :=
    Finset.Icc_subset_Icc_right hfl
  have hsdiff : Finset.Icc 1 ⌊y + h⌋₊ \ Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊ := by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsplit : cesaroSumC f (y + h) =
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (((y + h) - (n : ℝ) : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, f n * (((y + h) - (n : ℝ) : ℝ) : ℂ) := by
    dsimp only [cesaroSumC]; rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub_set]; ring
  have hdiff_lo :
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n * (((y + h) - (n : ℝ) : ℝ) : ℂ)) - cesaroSumC f y =
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n) * (h : ℂ) := by
    dsimp only [cesaroSumC]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; push_cast; ring
  rw [hsplit]; linear_combination hdiff_lo

private lemma norm_sum_sub_cesaroDiff_le_majorant {a : ℕ → ℂ} {b : ℕ → ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ b n) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
        (cesaroSumC a (x + h) - cesaroSumC a x) / (h : ℂ)‖ ≤
      (∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, b n) - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n) := by
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hsub_set : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
    Finset.Icc_subset_Icc_right hfl
  have hsdiff : Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hrew : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
      (cesaroSumC a (x + h) - cesaroSumC a x) / (h : ℂ) =
      -(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)) / (h : ℂ) := by
    have hdiff := cesaroSumC_diff_eq a hh.le (y := x)
    have hmul : cesaroSumC a (x + h) - cesaroSumC a x =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * (h : ℂ) +
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ) := by
      linear_combination hdiff
    rw [hmul, add_div, mul_div_cancel_right₀ _ hhC]; ring
  have hsum_le :
      ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)‖ ≤
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, b n) * h := by
    calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n * (((x + h) - (n : ℝ) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, b n * h := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ioc] at hn
          have hxn : x < (n : ℝ) := (Nat.floor_lt hx).mp hn.1
          have hnx : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hn.2
          have hb0 : 0 ≤ b n := (norm_nonneg (a n)).trans (ha n)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          exact mul_le_mul (ha n) (by linarith) (by linarith) hb0
      _ = (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, b n) * h := (Finset.sum_mul _ _ _).symm
  have hb_diff :
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, b n =
        (∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, b n) - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n) := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub_set]
  rw [hrew, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hh.le, div_le_iff₀ hh]
  exact hsum_le.trans_eq (by rw [hb_diff])

private lemma cesaroDiff_real_bounds {b : ℕ → ℝ} (hb : ∀ n : ℕ, 0 ≤ b n) {y h : ℝ}
    (hy : 0 ≤ y) (hh : 0 < h) :
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n) ≤ (cesaroSumR b (y + h) - cesaroSumR b y) / h ∧
      (cesaroSumR b (y + h) - cesaroSumR b y) / h ≤ ∑ n ∈ Finset.Icc 1 ⌊y + h⌋₊, b n := by
  have hfl : ⌊y⌋₊ ≤ ⌊y + h⌋₊ := Nat.floor_mono (by linarith)
  have hsub_set : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊y + h⌋₊ :=
    Finset.Icc_subset_Icc_right hfl
  have hsdiff : Finset.Icc 1 ⌊y + h⌋₊ \ Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊ := by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdiffC := cesaroSumC_diff_eq (fun n ↦ (b n : ℂ)) hh.le (y := y)
  simp_rw [cesaroSumC_ofReal] at hdiffC
  have hdiffR : (cesaroSumR b (y + h) - cesaroSumR b y) -
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n) * h =
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, b n * (y + h - (n : ℝ)) := by
    exact_mod_cast hdiffC
  have htail_nn : 0 ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, b n * (y + h - (n : ℝ)) :=
    Finset.sum_nonneg fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn
      have hny : (n : ℝ) ≤ y + h := (Nat.le_floor_iff (by linarith)).mp hn.2
      exact mul_nonneg (hb n) (by linarith)
  have htail_hi : ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, b n * (y + h - (n : ℝ)) ≤
      (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, b n) * h := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    have hyn : y < (n : ℝ) := (Nat.floor_lt hy).mp hn.1
    exact mul_le_mul_of_nonneg_left (by linarith) (hb n)
  have hb_sum : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n) + ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, b n =
      ∑ n ∈ Finset.Icc 1 ⌊y + h⌋₊, b n := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub_set]; ring
  refine ⟨(le_div_iff₀ hh).mpr (by linarith), (div_le_iff₀ hh).mpr ?_⟩
  nlinarith [hb_sum, hdiffR, htail_hi]

private lemma sum_diff_le_cesaroSecondDiff {b : ℕ → ℝ} (hb : ∀ n : ℕ, 0 ≤ b n) {x h : ℝ}
    (hh : 0 < h) (hx : h ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, b n) - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n) ≤
      (cesaroSumR b (x + 2 * h) - cesaroSumR b (x + h)) / h -
        (cesaroSumR b x - cesaroSumR b (x - h)) / h := by
  have hhi := (cesaroDiff_real_bounds hb (y := x + h) (by linarith) hh).1
  have hlo := (cesaroDiff_real_bounds hb (y := x - h) (by linarith) hh).2
  rw [show x + h + h = x + 2 * h by ring] at hhi
  rw [show x - h + h = x by ring] at hlo
  linarith

/-! ### Part 2: Smooth Term FTC Bounds on `[x / 2, 2 x]` -/

private noncomputable def cesaroTerm (α : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ 2 * (Real.log y : ℂ) ^ α

private noncomputable def cesaroTermDeriv (α : ℂ) (y : ℝ) : ℂ :=
  2 * (y : ℂ) * (Real.log y : ℂ) ^ α + α * (y : ℂ) * (Real.log y : ℂ) ^ (α - 1)

private noncomputable def cesaroTermDeriv2 (α : ℂ) (y : ℝ) : ℂ :=
  2 * (Real.log y : ℂ) ^ α + 3 * α * (Real.log y : ℂ) ^ (α - 1) +
    α * (α - 1) * (Real.log y : ℂ) ^ (α - 2)

private lemma hasDerivAt_ofReal_log_cpow {y : ℝ} (hy : 1 < y) (α : ℂ) :
    HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ) ^ α)
      (α * (Real.log y : ℂ) ^ (α - 1) * ((y : ℂ)⁻¹)) y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hslit : (Real.log y : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hlog)
  have hcpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ α)
      (α * (Real.log y : ℂ) ^ (α - 1)) (Real.log y) :=
    (Complex.hasStrictDerivAt_cpow_const (x := (Real.log y : ℂ)) (c := α)
      hslit).hasDerivAt.comp_ofReal
  refine (hcpow.scomp y (Real.hasDerivAt_log hy0.ne')).congr_deriv ?_
  rw [Complex.real_smul, Complex.ofReal_inv, mul_comm]

private lemma hasDerivAt_cesaroTerm {y : ℝ} (hy : 1 < y) (α : ℂ) :
    HasDerivAt (cesaroTerm α) (cesaroTermDeriv α y) y := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hy).ne'
  have hsq : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    have h := (hasDerivAt_pow 2 y).ofReal_comp
    have hfn : (fun u : ℝ ↦ ((u ^ 2 : ℝ) : ℂ)) = fun u : ℝ ↦ (u : ℂ) ^ 2 :=
      funext fun u ↦ by simp
    rw [hfn] at h
    exact h.congr_deriv (by simp)
  refine (hsq.mul (hasDerivAt_ofReal_log_cpow hy α)).congr_deriv ?_
  unfold cesaroTermDeriv; field_simp [hy0]

private lemma hasDerivAt_cesaroTermDeriv {y : ℝ} (hy : 1 < y) (α : ℂ) :
    HasDerivAt (cesaroTermDeriv α) (cesaroTermDeriv2 α y) y := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hy).ne'
  have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have h1 := (hid.const_mul (2 : ℂ)).mul (hasDerivAt_ofReal_log_cpow hy α)
  have h2 := (hid.const_mul α).mul (hasDerivAt_ofReal_log_cpow hy (α - 1))
  refine (h1.add h2).congr_deriv ?_
  unfold cesaroTermDeriv2
  have hsub : α - 1 - 1 = α - 2 := by ring
  rw [hsub]; field_simp [hy0]; ring

private lemma two_lt_log_nine : 2 < Real.log 9 := by
  rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_three_gt_d9]

private lemma log_interval_bounds {x u : ℝ} (hx : 9 ≤ x) (hlo : x / 2 ≤ u) (hhi : u ≤ 2 * x) :
    1 < Real.log u ∧ (1 / 2 : ℝ) * Real.log x ≤ Real.log u ∧ Real.log u ≤ 2 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 < Real.log u :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hu3)
  have hsqrt_le : Real.sqrt x ≤ x / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hlog_lo : (1 / 2 : ℝ) * Real.log x ≤ Real.log u := by
    calc (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) := by
          rw [Real.log_sqrt hx0.le]; ring
      _ ≤ Real.log u := Real.log_le_log (Real.sqrt_pos.mpr hx0) (hsqrt_le.trans hlo)
  have hlog_hi : Real.log u ≤ 2 * Real.log x := by
    have hux2 : u ≤ x ^ 2 := hhi.trans (by nlinarith)
    calc Real.log u ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hux2
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  exact ⟨hu1, hlog_lo, hlog_hi⟩

private lemma rpow_log_interval_le {B x u e : ℝ} (hx : 9 ≤ x)
    (hlo : x / 2 ≤ u) (hhi : u ≤ 2 * x) (he_lo : -B - 5 ≤ e) (he_hi : e ≤ B) :
    (Real.log u) ^ e ≤ 2 ^ (B + 5) * (Real.log x) ^ e := by
  have hx0 : 0 < x := by linarith
  have hL1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9])
      (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos : 0 < Real.log x := zero_lt_one.trans hL1
  obtain ⟨_, hlog_lo, hlog_hi⟩ := log_interval_bounds hx hlo hhi
  rcases le_or_gt 0 e with he0 | he0
  · calc (Real.log u) ^ e ≤ (2 * Real.log x) ^ e :=
          Real.rpow_le_rpow (by linarith [Real.log_pos (by linarith : 1 < u)]) hlog_hi he0
      _ = 2 ^ e * (Real.log x) ^ e := Real.mul_rpow zero_le_two hL_pos.le
      _ ≤ 2 ^ (B + 5) * (Real.log x) ^ e :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) (by linarith))
            (Real.rpow_nonneg hL_pos.le _)
  · have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.log x := by positivity
    calc (Real.log u) ^ e ≤ ((1 / 2 : ℝ) * Real.log x) ^ e :=
          Real.rpow_le_rpow_of_nonpos hhalf_pos hlog_lo he0.le
      _ = (2 : ℝ)⁻¹ ^ e * (Real.log x) ^ e := by
          rw [one_div, Real.mul_rpow (by norm_num) hL_pos.le]
      _ = 2 ^ (-e) * (Real.log x) ^ e := by
        rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
      _ ≤ 2 ^ (B + 5) * (Real.log x) ^ e :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) (by linarith))
            (Real.rpow_nonneg hL_pos.le _)

private noncomputable def cesaroFtcConst (B : ℝ) : ℝ :=
  (2 + 3 * (B + 3) + (B + 3) * (B + 4)) * 2 ^ (B + 5)

private lemma cesaroFtcConst_pos {B : ℝ} (hB : 0 ≤ B) : 0 < cesaroFtcConst B := by
  dsimp only [cesaroFtcConst]; positivity

private lemma norm_cesaroTermDeriv2_le_of_bound {B : ℝ} (hB : 0 ≤ B) {α : ℂ}
    (hα : ‖α‖ ≤ B + 3) (hα_lo : -B - 5 ≤ α.re) (hα_hi : α.re ≤ B)
    {x u : ℝ} (hx : 9 ≤ x) (hlo : x / 2 ≤ u) (hhi : u ≤ 2 * x) :
    ‖cesaroTermDeriv2 α u‖ ≤ cesaroFtcConst B * (Real.log x) ^ α.re := by
  obtain ⟨hu1, _, _⟩ := log_interval_bounds hx hlo hhi
  have hlu_pos : 0 < Real.log u := zero_lt_one.trans hu1
  have hpow_le : ∀ m : ℝ, 0 ≤ m → ‖(Real.log u : ℂ) ^ (α - (m : ℂ))‖ ≤ (Real.log u) ^ α.re := by
    intro m hm
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hlu_pos]
    exact Real.rpow_le_rpow_of_exponent_le hu1.le (by simp; linarith)
  have hα0 : ‖(Real.log u : ℂ) ^ α‖ ≤ (Real.log u) ^ α.re := by simpa using hpow_le 0 le_rfl
  have hα1 : ‖(Real.log u : ℂ) ^ (α - 1)‖ ≤ (Real.log u) ^ α.re := by
    simpa using hpow_le 1 zero_le_one
  have hα2 : ‖(Real.log u : ℂ) ^ (α - 2)‖ ≤ (Real.log u) ^ α.re := by
    simpa using hpow_le 2 (by norm_num)
  have hnα1 : ‖α - 1‖ ≤ B + 4 := (norm_sub_le α 1).trans (by simp only [norm_one]; linarith)
  unfold cesaroTermDeriv2
  have h1 : ‖2 * (Real.log u : ℂ) ^ α‖ ≤ 2 * (Real.log u) ^ α.re := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr
  have h2 : ‖3 * α * (Real.log u : ℂ) ^ (α - 1)‖ ≤ 3 * (B + 3) * (Real.log u) ^ α.re := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    exact mul_le_mul (by linarith) hα1 (norm_nonneg _) (by positivity)
  have h3 : ‖α * (α - 1) * (Real.log u : ℂ) ^ (α - 2)‖ ≤
      (B + 3) * (B + 4) * (Real.log u) ^ α.re := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hα hnα1 (norm_nonneg _) (by positivity)) hα2
      (norm_nonneg _) (by positivity)
  have hsum : ‖2 * (Real.log u : ℂ) ^ α + 3 * α * (Real.log u : ℂ) ^ (α - 1) +
      α * (α - 1) * (Real.log u : ℂ) ^ (α - 2)‖ ≤
      (2 + 3 * (B + 3) + (B + 3) * (B + 4)) * (Real.log u) ^ α.re :=
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  have hrpow := rpow_log_interval_le hx hlo hhi hα_lo hα_hi
  exact hsum.trans <| (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq <| by
    dsimp only [cesaroFtcConst]; ring

private lemma continuousOn_ofReal_log_cpow {x a b : ℝ} (hx : 9 ≤ x) (hlo : x / 2 ≤ a)
    (hab : a ≤ b) (β : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (Real.log u : ℂ) ^ β) (Set.uIcc a b) := fun u hu ↦ by
  rw [Set.uIcc_of_le hab] at hu
  have hu1 : 1 < u := by linarith [hu.1]
  exact (hasDerivAt_ofReal_log_cpow hu1 β).continuousAt.continuousWithinAt

private lemma norm_cesaroTermDeriv_sub_le_of_bound {B : ℝ} (hB : 0 ≤ B) {α : ℂ}
    (hα : ‖α‖ ≤ B + 3) (hα_lo : -B - 5 ≤ α.re) (hα_hi : α.re ≤ B)
    {x y y' : ℝ} (hx : 9 ≤ x) (hy_lo : x / 2 ≤ y) (hyy' : y ≤ y') (hy'_hi : y' ≤ 2 * x) :
    ‖cesaroTermDeriv α y' - cesaroTermDeriv α y‖ ≤
      cesaroFtcConst B * (Real.log x) ^ α.re * (y' - y) := by
  have hd2_int : IntervalIntegrable (cesaroTermDeriv2 α) volume y y' := by
    have hcont : ContinuousOn (cesaroTermDeriv2 α) (Set.uIcc y y') := by
      unfold cesaroTermDeriv2
      exact ((continuousOn_const.mul (continuousOn_ofReal_log_cpow hx hy_lo hyy' α)).add
        (continuousOn_const.mul (continuousOn_ofReal_log_cpow hx hy_lo hyy' (α - 1)))).add
        (continuousOn_const.mul (continuousOn_ofReal_log_cpow hx hy_lo hyy' (α - 2)))
    exact hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦
    hasDerivAt_cesaroTermDeriv (by rw [Set.uIcc_of_le hyy'] at hu; linarith [hu.1]) α) hd2_int
  rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (f := cesaroTermDeriv2 α)
    (C := cesaroFtcConst B * (Real.log x) ^ α.re) fun u hu ↦ by
      rw [Set.uIoc_of_le hyy'] at hu
      exact norm_cesaroTermDeriv2_le_of_bound hB hα hα_lo hα_hi hx
        (by linarith [hu.1]) (by linarith [hu.2])
  simpa [abs_of_nonneg (sub_nonneg.mpr hyy')] using hbd

private lemma norm_cesaroTerm_diff_sub_deriv_le_of_bound {B : ℝ} (hB : 0 ≤ B) {α : ℂ}
    (hα : ‖α‖ ≤ B + 3) (hα_lo : -B - 5 ≤ α.re) (hα_hi : α.re ≤ B)
    {x y y' : ℝ} (hx : 9 ≤ x) (hy_lo : x / 2 ≤ y) (hyy' : y < y') (hy'_hi : y' ≤ 2 * x) :
    ‖(cesaroTerm α y' - cesaroTerm α y) / ((y' - y : ℝ) : ℂ) - cesaroTermDeriv α y‖ ≤
      cesaroFtcConst B * (Real.log x) ^ α.re * (y' - y) := by
  have hd1_int : IntervalIntegrable (fun t : ℝ ↦ cesaroTermDeriv α t - cesaroTermDeriv α y)
      volume y y' := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.sub ?_ continuousOn_const)
    unfold cesaroTermDeriv
    have hofR : ContinuousOn (fun u : ℝ ↦ (u : ℂ)) (Set.uIcc y y') := by fun_prop
    exact ((continuousOn_const.mul hofR).mul
      (continuousOn_ofReal_log_cpow hx hy_lo hyy'.le α)).add
      ((continuousOn_const.mul hofR).mul
      (continuousOn_ofReal_log_cpow hx hy_lo hyy'.le (α - 1)))
  have hftc1 : ∫ t in y..y', (cesaroTermDeriv α t - cesaroTermDeriv α y) =
      (cesaroTerm α y' - cesaroTerm α y) - ((y' - y : ℝ) : ℂ) * cesaroTermDeriv α y := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ cesaroTerm α u - (u : ℂ) * cesaroTermDeriv α y)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le hyy'.le] at hu
        have hlin : HasDerivAt (fun v : ℝ ↦ (v : ℂ) * cesaroTermDeriv α y)
            (cesaroTermDeriv α y) u := by
          simpa using ((hasDerivAt_id u).ofReal_comp).mul_const (cesaroTermDeriv α y)
        exact (hasDerivAt_cesaroTerm (by linarith [hu.1]) α).sub hlin) hd1_int
    rw [h1]; push_cast; ring
  have hmain :
      ‖(cesaroTerm α y' - cesaroTerm α y) - ((y' - y : ℝ) : ℂ) * cesaroTermDeriv α y‖ ≤
        cesaroFtcConst B * (Real.log x) ^ α.re * (y' - y) * (y' - y) := by
    rw [← hftc1]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := cesaroFtcConst B * (Real.log x) ^ α.re * (y' - y)) fun t ht ↦ by
        rw [Set.uIoc_of_le hyy'.le] at ht
        have hsub := norm_cesaroTermDeriv_sub_le_of_bound hB hα hα_lo hα_hi hx hy_lo ht.1.le
          (ht.2.trans hy'_hi)
        have hle : t - y ≤ y' - y := by linarith [ht.2]
        exact hsub.trans (mul_le_mul_of_nonneg_left hle
          (mul_nonneg (cesaroFtcConst_pos hB).le (Real.rpow_nonneg
            (Real.log_nonneg (by linarith : 1 ≤ x)) _)))
    simpa [abs_of_pos (sub_pos.mpr hyy')] using hbd
  have hdy : ((y' - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hyy').ne'
  rw [show (cesaroTerm α y' - cesaroTerm α y) / ((y' - y : ℝ) : ℂ) - cesaroTermDeriv α y =
      ((cesaroTerm α y' - cesaroTerm α y) - ((y' - y : ℝ) : ℂ) * cesaroTermDeriv α y) /
        ((y' - y : ℝ) : ℂ) by field_simp [hdy]]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hyy'.le),
    div_le_iff₀ (sub_pos.mpr hyy')]
  exact hmain

private lemma norm_cesaroTermDeriv_le_of_bound {B : ℝ} (hB : 0 ≤ B) {α : ℂ}
    (hα : ‖α‖ ≤ B + 3) (hα_lo : -B - 5 ≤ α.re) (hα_hi : α.re ≤ B)
    {x y : ℝ} (hx : 9 ≤ x) (hy_lo : x / 2 ≤ y) (hy_hi : y ≤ 2 * x) :
    ‖cesaroTermDeriv α y‖ ≤ (2 * (B + 5) * 2 ^ (B + 5)) * x * (Real.log x) ^ α.re := by
  obtain ⟨hy1, _, _⟩ := log_interval_bounds hx hy_lo hy_hi
  have hly_pos : 0 < Real.log y := zero_lt_one.trans hy1
  have hα0 : ‖(Real.log y : ℂ) ^ α‖ = (Real.log y) ^ α.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hly_pos α
  have hα1 : ‖(Real.log y : ℂ) ^ (α - 1)‖ ≤ (Real.log y) ^ α.re := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hly_pos (α - 1)]
    exact Real.rpow_le_rpow_of_exponent_le hy1.le
      (by simp only [sub_re, one_re, sub_le_self_iff]; exact zero_le_one)
  have hy_nn : 0 ≤ y := by linarith
  unfold cesaroTermDeriv
  have h1 : ‖2 * (y : ℂ) * (Real.log y : ℂ) ^ α‖ ≤ 2 * y * (Real.log y) ^ α.re := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_of_nonneg hy_nn, hα0]
  have h2 : ‖α * (y : ℂ) * (Real.log y : ℂ) ^ (α - 1)‖ ≤
      (B + 3) * y * (Real.log y) ^ α.re := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_nn]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hα hy_nn) hα1 (norm_nonneg _) (by positivity)
  have hsum : ‖2 * (y : ℂ) * (Real.log y : ℂ) ^ α + α * (y : ℂ) * (Real.log y : ℂ) ^ (α - 1)‖ ≤
      (B + 5) * (2 * x) * (Real.log y) ^ α.re := by
    calc _ ≤ (B + 5) * y * (Real.log y) ^ α.re := (norm_add_le _ _).trans (by linarith)
      _ ≤ (B + 5) * (2 * x) * (Real.log y) ^ α.re := by gcongr
  have hrpow := rpow_log_interval_le hx hy_lo hy_hi hα_lo hα_hi
  exact hsum.trans <| (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by ring)

private lemma norm_cesaroTerm_diff_le_of_bound {B : ℝ} (hB : 0 ≤ B) {α : ℂ}
    (hα : ‖α‖ ≤ B + 3) (hα_lo : -B - 5 ≤ α.re) (hα_hi : α.re ≤ B)
    {x y y' : ℝ} (hx : 9 ≤ x) (hy_lo : x / 2 ≤ y) (hyy' : y < y') (hy'_hi : y' ≤ 2 * x)
    (hstep : y' - y ≤ x / 8) :
    ‖(cesaroTerm α y' - cesaroTerm α y) / ((y' - y : ℝ) : ℂ)‖ ≤
      (cesaroFtcConst B / 8 + 2 * (B + 5) * 2 ^ (B + 5)) * x * (Real.log x) ^ α.re := by
  have hy_hi : y ≤ 2 * x := by linarith
  have hftc := norm_cesaroTerm_diff_sub_deriv_le_of_bound hB hα hα_lo hα_hi hx hy_lo hyy' hy'_hi
  have hdrv := norm_cesaroTermDeriv_le_of_bound hB hα hα_lo hα_hi hx hy_lo hy_hi
  have h1 : cesaroFtcConst B * (Real.log x) ^ α.re * (y' - y) ≤
      (cesaroFtcConst B / 8) * x * (Real.log x) ^ α.re := by
    have hr_nn : 0 ≤ (Real.log x) ^ α.re := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    have hftc_nn : 0 ≤ cesaroFtcConst B := (cesaroFtcConst_pos hB).le
    calc cesaroFtcConst B * (Real.log x) ^ α.re * (y' - y)
        ≤ cesaroFtcConst B * (Real.log x) ^ α.re * (x / 8) :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg hftc_nn hr_nn)
      _ = (cesaroFtcConst B / 8) * x * (Real.log x) ^ α.re := by ring
  have htri : ‖(cesaroTerm α y' - cesaroTerm α y) / ((y' - y : ℝ) : ℂ)‖ ≤
      ‖(cesaroTerm α y' - cesaroTerm α y) / ((y' - y : ℝ) : ℂ) - cesaroTermDeriv α y‖ +
        ‖cesaroTermDeriv α y‖ := by
    have heq : (cesaroTerm α y' - cesaroTerm α y) / ((y' - y : ℝ) : ℂ) =
        ((cesaroTerm α y' - cesaroTerm α y) / ((y' - y : ℝ) : ℂ) - cesaroTermDeriv α y) +
          cesaroTermDeriv α y := by ring
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  calc ‖(cesaroTerm α y' - cesaroTerm α y) / ((y' - y : ℝ) : ℂ)‖
      ≤ (cesaroFtcConst B * (Real.log x) ^ α.re * (y' - y)) +
          (2 * (B + 5) * 2 ^ (B + 5)) * x * (Real.log x) ^ α.re :=
        htri.trans (add_le_add hftc hdrv)
    _ ≤ (cesaroFtcConst B / 8) * x * (Real.log x) ^ α.re +
          (2 * (B + 5) * 2 ^ (B + 5)) * x * (Real.log x) ^ α.re :=
        add_le_add h1 le_rfl
    _ = (cesaroFtcConst B / 8 + 2 * (B + 5) * 2 ^ (B + 5)) * x * (Real.log x) ^ α.re := by ring

/-! ### Part 3: Large-`x` and Small-`x` Transfer Estimates -/

private noncomputable def cesaroMainTwo (G : ℂ → ℂ) (w : ℂ) (y : ℝ) : ℂ :=
  selbergDelangeCesaroMu G w 0 * cesaroTerm (w - 1) y +
    selbergDelangeCesaroMu G w 1 * cesaroTerm (w - 2) y

private lemma cesaroMainTwo_eq_sum (G : ℂ → ℂ) (w : ℂ) (y : ℝ) :
    cesaroMainTwo G w y = (y : ℂ) ^ 2 * ∑ k ∈ Finset.range 2,
      selbergDelangeCesaroMu G w k * ((Real.log y : ℂ) ^ (w - 1 - (k : ℂ))) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  dsimp only [cesaroMainTwo, cesaroTerm]
  rw [Nat.cast_zero, Nat.cast_one, sub_zero, show w - 1 - (1 : ℂ) = w - 2 by ring]
  ring

private lemma two_mul_cesaroMu_zero_eq_mu_zero (G : ℂ → ℂ) (w : ℂ) :
    2 * selbergDelangeCesaroMu G w 0 = selbergDelangeMu G w 0 := by
  rw [selbergDelangeCesaroMu_zero, selbergDelangeMu_zero]
  by_cases hΓ : Gamma w = 0
  · simp [hΓ]
  · field_simp [hΓ]

private lemma large_x_E_div_bound {B c₀ δ C_ces M_L w_b x y : ℝ} (_hB : 0 ≤ B)
    (hC_ces : 0 < C_ces) (hML : 0 ≤ M_L) (hx : 9 ≤ x) (hy_lo : x / 2 ≤ y) (hy_hi : y ≤ 2 * x)
    {f : ℕ → ℂ} {Gf : ℂ → ℂ} {wf : ℂ} {Mf : ℝ} (hPf : HasPropertyP f Gf wf c₀ δ Mf)
    (hre_lo : -B - 5 ≤ wf.re - 3) (hre_hi : wf.re - 3 ≤ B) (hwfw : wf.re ≤ w_b)
    (hces : ‖cesaroSumC f y - (y : ℂ) ^ 2 * ∑ k ∈ Finset.range 2,
        selbergDelangeCesaroMu Gf wf k * ((Real.log y : ℂ) ^ (wf - 1 - (k : ℂ)))‖ ≤
      C_ces * (Mf + M_L) * y ^ 2 * (Real.log y) ^ (wf.re - 1 - (2 : ℕ))) :
    ‖(cesaroSumC f y - cesaroMainTwo Gf wf y) / ((x / (4 * Real.log x) : ℝ) : ℂ)‖ ≤
      (16 * 2 ^ (B + 5) * C_ces) * (Mf + M_L) * x * (Real.log x) ^ (w_b - 2) := by
  set L : ℝ := Real.log x
  set h : ℝ := x / (4 * L)
  have hL2 : 2 < L := lt_of_lt_of_le two_lt_log_nine (Real.log_le_log (by norm_num) hx)
  have hL1 : 1 < L := by linarith
  have hL_pos : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hh_pos : 0 < h := by positivity
  have hMf : 0 ≤ Mf := hPf.hM
  rw [← cesaroMainTwo_eq_sum] at hces
  rw [show wf.re - 1 - ((2 : ℕ) : ℝ) = wf.re - 3 by push_cast; ring] at hces
  have hpow_le : (Real.log y) ^ (wf.re - 3) ≤ 2 ^ (B + 5) * L ^ (wf.re - 3) :=
    rpow_log_interval_le hx hy_lo hy_hi hre_lo hre_hi
  have hy2 : y ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have hr_nn : 0 ≤ (Real.log y) ^ (wf.re - 3) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hE_pt : ‖cesaroSumC f y - cesaroMainTwo Gf wf y‖ ≤
      (4 * 2 ^ (B + 5) * C_ces) * (Mf + M_L) * x ^ 2 * L ^ (wf.re - 3) :=
    calc ‖cesaroSumC f y - cesaroMainTwo Gf wf y‖
        ≤ C_ces * (Mf + M_L) * (4 * x ^ 2) * (2 ^ (B + 5) * L ^ (wf.re - 3)) :=
          hces.trans (mul_le_mul (mul_le_mul_of_nonneg_left hy2 (by positivity)) hpow_le hr_nn
            (by positivity))
      _ = (4 * 2 ^ (B + 5) * C_ces) * (Mf + M_L) * x ^ 2 * L ^ (wf.re - 3) := by ring
  have hL_le : L ^ (wf.re - 3) ≤ L ^ (w_b - 3) :=
    Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hL_pow : L ^ (w_b - 3) * L = L ^ (w_b - 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL_pos]; congr 1; ring
  have hxh : x ^ 2 * L ^ (w_b - 3) = 4 * x * L ^ (w_b - 2) * h := by
    dsimp only [h]; field_simp [hx0.ne', hL_pos.ne']
    exact hL_pow
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh_pos.le, div_le_iff₀ hh_pos]
  calc ‖cesaroSumC f y - cesaroMainTwo Gf wf y‖
      ≤ (4 * 2 ^ (B + 5) * C_ces) * (Mf + M_L) * x ^ 2 * L ^ (wf.re - 3) := hE_pt
    _ ≤ (4 * 2 ^ (B + 5) * C_ces) * (Mf + M_L) * x ^ 2 * L ^ (w_b - 3) := by gcongr
    _ = (4 * 2 ^ (B + 5) * C_ces) * (Mf + M_L) * (x ^ 2 * L ^ (w_b - 3)) := by ring
    _ = (16 * 2 ^ (B + 5) * C_ces) * (Mf + M_L) * x * L ^ (w_b - 2) * h := by
        rw [hxh]; ring

private lemma large_x_a_main_bound {B C_mu0 C_mu1 : ℝ} (hB : 0 ≤ B)
    (hC_mu0 : 0 ≤ C_mu0) (hC_mu1 : 0 ≤ C_mu1)
    {G : ℂ → ℂ} {w : ℂ} {w_b M x : ℝ} (hw : ‖w‖ ≤ B) (hre_le : w.re ≤ w_b) (hM : 0 ≤ M)
    (hx : 9 ≤ x)
    (hμ0 : ‖selbergDelangeCesaroMu G w 0‖ ≤ C_mu0 * M)
    (hμ1 : ‖selbergDelangeCesaroMu G w 1‖ ≤ C_mu1 * M) :
    ‖(cesaroMainTwo G w (x + x / (4 * Real.log x)) - cesaroMainTwo G w x) /
          ((x / (4 * Real.log x) : ℝ) : ℂ) -
        (x : ℂ) * selbergDelangeMu G w 0 * ((Real.log x : ℂ) ^ (w - 1))‖ ≤
      (C_mu0 * (cesaroFtcConst B / 4 + (B + 1)) +
        C_mu1 * (cesaroFtcConst B / 8 + 2 * (B + 5) * 2 ^ (B + 5))) *
        M * x * (Real.log x) ^ (w_b - 2) := by
  set L : ℝ := Real.log x
  set h : ℝ := x / (4 * L)
  have hL2 : 2 < L := lt_of_lt_of_le two_lt_log_nine (Real.log_le_log (by norm_num) hx)
  have hL1 : 1 < L := by linarith
  have hL_pos : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hh_pos : 0 < h := by positivity
  have hh_le8 : h ≤ x / 8 := div_le_div_of_nonneg_left hx0.le (by positivity) (by linarith)
  have hw_lo : -B ≤ w.re := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have hw_hi : w.re ≤ B := (Complex.re_le_norm w).trans hw
  have hw1_norm : ‖w - 1‖ ≤ B + 3 :=
    (norm_sub_le w 1).trans (by simp only [norm_one]; linarith)
  have hw2_norm : ‖w - 2‖ ≤ B + 3 :=
    (norm_sub_le w 2).trans (by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith)
  have hL_w_le : L ^ (w.re - 2) ≤ L ^ (w_b - 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hL_w1_h : L ^ (w.re - 1) * h ≤ (1 / 4 : ℝ) * x * L ^ (w_b - 2) := by
    have hL_sub : L ^ (w.re - 1) / L = L ^ (w.re - 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL_pos]; congr 1; ring
    have h1 : L ^ (w.re - 1) * h = (1 / 4 : ℝ) * x * L ^ (w.re - 2) := by
      dsimp only [h]
      calc L ^ (w.re - 1) * (x / (4 * L)) = (1 / 4 : ℝ) * x * (L ^ (w.re - 1) / L) := by ring
        _ = (1 / 4 : ℝ) * x * L ^ (w.re - 2) := by rw [hL_sub]
    rw [h1]; gcongr
  have hsplit :
      (cesaroMainTwo G w (x + h) - cesaroMainTwo G w x) / (h : ℂ) -
          (x : ℂ) * selbergDelangeMu G w 0 * ((L : ℂ) ^ (w - 1)) =
        selbergDelangeCesaroMu G w 0 *
          (((cesaroTerm (w - 1) (x + h) - cesaroTerm (w - 1) x) / (h : ℂ) -
            cesaroTermDeriv (w - 1) x) +
          (w - 1) * (x : ℂ) * ((L : ℂ) ^ (w - 2))) +
        selbergDelangeCesaroMu G w 1 *
          ((cesaroTerm (w - 2) (x + h) - cesaroTerm (w - 2) x) / (h : ℂ)) := by
    have h0 := two_mul_cesaroMu_zero_eq_mu_zero G w
    dsimp only [cesaroMainTwo, cesaroTermDeriv]
    rw [show (Real.log x : ℂ) ^ (w - 1 - 1) = (L : ℂ) ^ (w - 2) by
      dsimp only [L]; rw [show w - 1 - 1 = w - 2 by ring]]
    rw [show (Real.log x : ℂ) ^ (w - 1) = (L : ℂ) ^ (w - 1) from rfl]
    linear_combination (x : ℂ) * ((L : ℂ) ^ (w - 1)) * h0
  have hftc0 := norm_cesaroTerm_diff_sub_deriv_le_of_bound hB hw1_norm
    (by simp; linarith) (by simp; linarith) hx (by linarith) (by linarith : x < x + h)
    (by linarith)
  rw [show ((x + h - x : ℝ) : ℂ) = (h : ℂ) by simp, show x + h - x = h by ring] at hftc0
  have hk0_ftc :
      ‖(cesaroTerm (w - 1) (x + h) - cesaroTerm (w - 1) x) / (h : ℂ) -
          cesaroTermDeriv (w - 1) x‖ ≤
        (cesaroFtcConst B / 4) * x * L ^ (w_b - 2) := by
    refine hftc0.trans ?_
    calc cesaroFtcConst B * L ^ (w - 1).re * h
        = cesaroFtcConst B * (L ^ (w.re - 1) * h) := by simp; ring
      _ ≤ cesaroFtcConst B * ((1 / 4 : ℝ) * x * L ^ (w_b - 2)) :=
          mul_le_mul_of_nonneg_left hL_w1_h (cesaroFtcConst_pos hB).le
      _ = (cesaroFtcConst B / 4) * x * L ^ (w_b - 2) := by ring
  have hk0_w1 : ‖(w - 1) * (x : ℂ) * ((L : ℂ) ^ (w - 2))‖ ≤ (B + 1) * x * L ^ (w_b - 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le,
      Complex.norm_cpow_eq_rpow_re_of_pos hL_pos (w - 2), show (w - 2).re = w.re - 2 by simp]
    have hw1 : ‖w - 1‖ ≤ B + 1 := (norm_sub_le w 1).trans (by simp only [norm_one]; linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hw1 hx0.le) hL_w_le
      (Real.rpow_nonneg hL_pos.le _) (by positivity)
  have hk1 := norm_cesaroTerm_diff_le_of_bound hB hw2_norm (by simp; linarith)
    (by simp; linarith) hx (by linarith) (by linarith : x < x + h) (by linarith)
    (by linarith)
  rw [show ((x + h - x : ℝ) : ℂ) = (h : ℂ) by simp] at hk1
  let C_k1 : ℝ := cesaroFtcConst B / 8 + 2 * (B + 5) * 2 ^ (B + 5)
  have hk1' : ‖(cesaroTerm (w - 2) (x + h) - cesaroTerm (w - 2) x) / (h : ℂ)‖ ≤
      C_k1 * x * L ^ (w_b - 2) := by
    have hC_k1 : 0 ≤ C_k1 := by
      dsimp only [C_k1]
      linarith [cesaroFtcConst_pos hB, show (0 : ℝ) ≤ 2 * (B + 5) * 2 ^ (B + 5) by positivity]
    have hpow_le : (Real.log x) ^ (w - 2).re ≤ L ^ (w_b - 2) := by simpa using hL_w_le
    refine hk1.trans ?_
    dsimp only [C_k1] at hC_k1 ⊢
    exact mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC_k1 hx0.le)
  rw [hsplit]
  calc _ ≤ ‖selbergDelangeCesaroMu G w 0‖ *
          (‖(cesaroTerm (w - 1) (x + h) - cesaroTerm (w - 1) x) / (h : ℂ) -
              cesaroTermDeriv (w - 1) x‖ +
            ‖(w - 1) * (x : ℂ) * ((L : ℂ) ^ (w - 2))‖) +
          ‖selbergDelangeCesaroMu G w 1‖ *
            ‖(cesaroTerm (w - 2) (x + h) - cesaroTerm (w - 2) x) / (h : ℂ)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        · rw [norm_mul]
    _ ≤ (C_mu0 * M) * ((cesaroFtcConst B / 4) * x * L ^ (w_b - 2) + (B + 1) * x * L ^ (w_b - 2)) +
          (C_mu1 * M) * (C_k1 * x * L ^ (w_b - 2)) := by
        gcongr
    _ = (C_mu0 * (cesaroFtcConst B / 4 + (B + 1)) + C_mu1 * C_k1) * M * x * L ^ (w_b - 2) := by
        ring

private lemma large_x_b_unsmooth_bound {B c₀ δ C_ces C_mu0 C_mu1 : ℝ} (hB : 0 ≤ B)
    (hC_ces : 0 < C_ces) (hC_mu0 : 0 ≤ C_mu0) (hC_mu1 : 0 ≤ C_mu1)
    {b : ℕ → ℝ} {G_b : ℂ → ℂ} {w_b M_b M_L x : ℝ}
    (hwb0 : 0 ≤ w_b) (hwbB : w_b ≤ B)
    (hPb : HasPropertyP (fun n ↦ (b n : ℂ)) G_b (w_b : ℂ) c₀ δ M_b) (hML : 0 ≤ M_L)
    (hb : ∀ n : ℕ, 0 ≤ b n) (hx : 9 ≤ x)
    (hces_b : ∀ y : ℝ, 3 ≤ y →
      ‖cesaroSumC (fun n ↦ (b n : ℂ)) y - (y : ℂ) ^ 2 * ∑ k ∈ Finset.range 2,
          selbergDelangeCesaroMu G_b (w_b : ℂ) k *
            ((Real.log y : ℂ) ^ ((w_b : ℂ) - 1 - (k : ℂ)))‖ ≤
        C_ces * (M_b + M_L) * y ^ 2 * (Real.log y) ^ ((w_b : ℂ).re - 1 - (2 : ℕ)))
    (hμb0 : ‖selbergDelangeCesaroMu G_b (w_b : ℂ) 0‖ ≤ C_mu0 * M_b)
    (hμb1 : ‖selbergDelangeCesaroMu G_b (w_b : ℂ) 1‖ ≤ C_mu1 * M_b) :
    (∑ n ∈ Finset.Icc 1 ⌊x + x / (4 * Real.log x)⌋₊, b n) - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n) ≤
      (4 * (16 * 2 ^ (B + 5) * C_ces) + C_mu0 * cesaroFtcConst B +
        C_mu1 * (2 * (cesaroFtcConst B / 8 + 2 * (B + 5) * 2 ^ (B + 5)))) *
        (M_b + M_L) * x * (Real.log x) ^ (w_b - 2) := by
  set L : ℝ := Real.log x
  set h : ℝ := x / (4 * L)
  have hL2 : 2 < L := lt_of_lt_of_le two_lt_log_nine (Real.log_le_log (by norm_num) hx)
  have hL_pos : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hh_pos : 0 < h := by positivity
  have hh_le8 : h ≤ x / 8 := div_le_div_of_nonneg_left hx0.le (by positivity) (by linarith)
  have hMb : 0 ≤ M_b := hPb.hM
  have hwb_norm : ‖(w_b : ℂ)‖ ≤ B := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hwb0] using hwbB
  have hwb1_norm : ‖(w_b : ℂ) - 1‖ ≤ B + 3 :=
    (norm_sub_le _ 1).trans (by simp only [norm_one]; linarith)
  have hwb2_norm : ‖(w_b : ℂ) - 2‖ ≤ B + 3 :=
    (norm_sub_le _ 2).trans (by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith)
  have hL_wb1_h : L ^ (w_b - 1) * h = (1 / 4 : ℝ) * x * L ^ (w_b - 2) := by
    have hL_sub : L ^ (w_b - 1) / L = L ^ (w_b - 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL_pos]; congr 1; ring
    dsimp only [h]
    calc L ^ (w_b - 1) * (x / (4 * L)) = (1 / 4 : ℝ) * x * (L ^ (w_b - 1) / L) := by ring
      _ = (1 / 4 : ℝ) * x * L ^ (w_b - 2) := by rw [hL_sub]
  let bC : ℕ → ℂ := fun n ↦ (b n : ℂ)
  have h2diff := sum_diff_le_cesaroSecondDiff hb hh_pos (by linarith : h ≤ x)
  let D_b : ℂ := (cesaroSumC bC (x + 2 * h) - cesaroSumC bC (x + h)) / (h : ℂ) -
    (cesaroSumC bC x - cesaroSumC bC (x - h)) / (h : ℂ)
  have hD_b_eq : D_b = (((cesaroSumR b (x + 2 * h) - cesaroSumR b (x + h)) / h -
      (cesaroSumR b x - cesaroSumR b (x - h)) / h : ℝ) : ℂ) := by
    dsimp only [D_b, bC]; simp_rw [cesaroSumC_ofReal]; push_cast; rfl
  have hreal_le_norm :
      (cesaroSumR b (x + 2 * h) - cesaroSumR b (x + h)) / h -
        (cesaroSumR b x - cesaroSumR b (x - h)) / h ≤ ‖D_b‖ := by
    rw [hD_b_eq, Complex.norm_real]; exact le_abs_self _
  let E_b := fun y : ℝ ↦ cesaroSumC bC y - cesaroMainTwo G_b (w_b : ℂ) y
  have hDb_split : D_b =
      ((E_b (x + 2 * h) / (h : ℂ) - E_b (x + h) / (h : ℂ)) -
        (E_b x / (h : ℂ) - E_b (x - h) / (h : ℂ))) +
      selbergDelangeCesaroMu G_b (w_b : ℂ) 0 *
        (((cesaroTerm ((w_b : ℂ) - 1) (x + 2 * h) -
            cesaroTerm ((w_b : ℂ) - 1) (x + h)) / (h : ℂ) -
          cesaroTermDeriv ((w_b : ℂ) - 1) (x + h)) -
        ((cesaroTerm ((w_b : ℂ) - 1) x - cesaroTerm ((w_b : ℂ) - 1) (x - h)) / (h : ℂ) -
          cesaroTermDeriv ((w_b : ℂ) - 1) (x - h)) +
        (cesaroTermDeriv ((w_b : ℂ) - 1) (x + h) -
          cesaroTermDeriv ((w_b : ℂ) - 1) (x - h))) +
      selbergDelangeCesaroMu G_b (w_b : ℂ) 1 *
        ((cesaroTerm ((w_b : ℂ) - 2) (x + 2 * h) -
            cesaroTerm ((w_b : ℂ) - 2) (x + h)) / (h : ℂ) -
          (cesaroTerm ((w_b : ℂ) - 2) x - cesaroTerm ((w_b : ℂ) - 2) (x - h)) / (h : ℂ)) := by
    dsimp only [D_b, E_b, cesaroMainTwo]; ring
  let C_E : ℝ := 16 * 2 ^ (B + 5) * C_ces
  have hEb : ∀ y : ℝ, x / 2 ≤ y → y ≤ 2 * x →
      ‖E_b y / (h : ℂ)‖ ≤ C_E * (M_b + M_L) * x * L ^ (w_b - 2) := fun y hy_lo hy_hi ↦
    large_x_E_div_bound hB hC_ces hML hx hy_lo hy_hi hPb (by simp; linarith)
      (by simp; linarith) (by simp) (hces_b y (by linarith))
  have hEb_tot : ‖(E_b (x + 2 * h) / (h : ℂ) - E_b (x + h) / (h : ℂ)) -
      (E_b x / (h : ℂ) - E_b (x - h) / (h : ℂ))‖ ≤
      4 * C_E * (M_b + M_L) * x * L ^ (w_b - 2) := by
    have h1 := hEb (x + 2 * h) (by linarith) (by linarith)
    have h2 := hEb (x + h) (by linarith) (by linarith)
    have h3 := hEb x (by linarith) (by linarith)
    have h4 := hEb (x - h) (by linarith) (by linarith)
    have h12 : ‖E_b (x + 2 * h) / (h : ℂ) - E_b (x + h) / (h : ℂ)‖ ≤
        2 * C_E * (M_b + M_L) * x * L ^ (w_b - 2) :=
      (norm_sub_le _ _).trans (by linarith)
    have h34 : ‖E_b x / (h : ℂ) - E_b (x - h) / (h : ℂ)‖ ≤
        2 * C_E * (M_b + M_L) * x * L ^ (w_b - 2) :=
      (norm_sub_le _ _).trans (by linarith)
    exact (norm_sub_le _ _).trans (by linarith)
  have hftc_hi := norm_cesaroTerm_diff_sub_deriv_le_of_bound hB hwb1_norm
    (by simp; linarith) (by simp; linarith) hx (by linarith)
    (by linarith : x + h < x + 2 * h) (by linarith)
  rw [show ((x + 2 * h - (x + h) : ℝ) : ℂ) = (h : ℂ) by push_cast; ring,
    show x + 2 * h - (x + h) = h by ring] at hftc_hi
  have hftc_lo := norm_cesaroTerm_diff_sub_deriv_le_of_bound hB hwb1_norm
    (by simp; linarith) (by simp; linarith) hx (by linarith)
    (by linarith : x - h < x) (by linarith)
  rw [show ((x - (x - h) : ℝ) : ℂ) = (h : ℂ) by push_cast; ring,
    show x - (x - h) = h by ring] at hftc_lo
  have hdrv_diff := norm_cesaroTermDeriv_sub_le_of_bound hB hwb1_norm
    (by simp; linarith) (by simp; linarith) hx (by linarith)
    (by linarith : x - h ≤ x + h) (by linarith)
  rw [show x + h - (x - h) = 2 * h by ring] at hdrv_diff
  have hbr_0 :
      ‖((cesaroTerm ((w_b : ℂ) - 1) (x + 2 * h) -
            cesaroTerm ((w_b : ℂ) - 1) (x + h)) / (h : ℂ) -
          cesaroTermDeriv ((w_b : ℂ) - 1) (x + h)) -
        ((cesaroTerm ((w_b : ℂ) - 1) x - cesaroTerm ((w_b : ℂ) - 1) (x - h)) / (h : ℂ) -
          cesaroTermDeriv ((w_b : ℂ) - 1) (x - h)) +
        (cesaroTermDeriv ((w_b : ℂ) - 1) (x + h) -
          cesaroTermDeriv ((w_b : ℂ) - 1) (x - h))‖ ≤
      cesaroFtcConst B * x * L ^ (w_b - 2) := by
    simp only [sub_re, ofReal_re, one_re] at hftc_hi hftc_lo hdrv_diff
    have h1 : cesaroFtcConst B * L ^ (w_b - 1) * h =
      (cesaroFtcConst B / 4) * x * L ^ (w_b - 2) := by
      rw [mul_assoc, hL_wb1_h]; ring
    have h2 : cesaroFtcConst B * L ^ (w_b - 1) * (2 * h) =
        (cesaroFtcConst B / 2) * x * L ^ (w_b - 2) := by
      calc cesaroFtcConst B * L ^ (w_b - 1) * (2 * h)
          = 2 * cesaroFtcConst B * (L ^ (w_b - 1) * h) := by ring
        _ = (cesaroFtcConst B / 2) * x * L ^ (w_b - 2) := by rw [hL_wb1_h]; ring
    refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    linarith
  have hk1_hi := norm_cesaroTerm_diff_le_of_bound hB hwb2_norm (by simp; linarith)
    (by simp; linarith) hx (by linarith) (by linarith : x + h < x + 2 * h) (by linarith)
    (by linarith)
  rw [show ((x + 2 * h - (x + h) : ℝ) : ℂ) = (h : ℂ) by push_cast; ring] at hk1_hi
  have hk1_lo := norm_cesaroTerm_diff_le_of_bound hB hwb2_norm (by simp; linarith)
    (by simp; linarith) hx (by linarith) (by linarith : x - h < x) (by linarith)
    (by linarith)
  rw [show ((x - (x - h) : ℝ) : ℂ) = (h : ℂ) by push_cast; ring] at hk1_lo
  let C_k1 : ℝ := cesaroFtcConst B / 8 + 2 * (B + 5) * 2 ^ (B + 5)
  have hbr_1 :
      ‖(cesaroTerm ((w_b : ℂ) - 2) (x + 2 * h) -
            cesaroTerm ((w_b : ℂ) - 2) (x + h)) / (h : ℂ) -
          (cesaroTerm ((w_b : ℂ) - 2) x - cesaroTerm ((w_b : ℂ) - 2) (x - h)) / (h : ℂ)‖ ≤
        2 * C_k1 * x * L ^ (w_b - 2) := by
    simp only [sub_re, ofReal_re, show ((2 : ℂ)).re = 2 by norm_num] at hk1_hi hk1_lo
    refine (norm_sub_le _ _).trans ?_
    dsimp only [C_k1]; linarith
  have hDb_le : ‖D_b‖ ≤
      (4 * C_E + C_mu0 * cesaroFtcConst B + C_mu1 * (2 * C_k1)) *
        (M_b + M_L) * x * L ^ (w_b - 2) := by
    rw [hDb_split]
    have hr_nn : 0 ≤ x * L ^ (w_b - 2) := by positivity
    calc ‖_‖ ≤ 4 * C_E * (M_b + M_L) * x * L ^ (w_b - 2) +
            (C_mu0 * M_b) * (cesaroFtcConst B * x * L ^ (w_b - 2)) +
            (C_mu1 * M_b) * (2 * C_k1 * x * L ^ (w_b - 2)) :=
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
            (add_le_add (add_le_add hEb_tot ((norm_mul _ _).trans_le
              (mul_le_mul hμb0 hbr_0 (norm_nonneg _) (by positivity))))
              ((norm_mul _ _).trans_le
                (mul_le_mul hμb1 hbr_1 (norm_nonneg _) (by positivity))))
      _ = (4 * C_E * (M_b + M_L) + C_mu0 * cesaroFtcConst B * M_b +
            C_mu1 * (2 * C_k1) * M_b) * (x * L ^ (w_b - 2)) := by ring
      _ ≤ ((4 * C_E + C_mu0 * cesaroFtcConst B + C_mu1 * (2 * C_k1)) * (M_b + M_L)) *
            (x * L ^ (w_b - 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ hr_nn
          have hc1 : 0 ≤ C_mu0 * cesaroFtcConst B := mul_nonneg hC_mu0 (cesaroFtcConst_pos hB).le
          have hc2 : 0 ≤ C_mu1 * (2 * C_k1) := by
            have : 0 ≤ C_k1 := by dsimp only [C_k1]; linarith [cesaroFtcConst_pos hB,
              show (0 : ℝ) ≤ 2 * (B + 5) * 2 ^ (B + 5) by positivity]
            positivity
          nlinarith
      _ = (4 * C_E + C_mu0 * cesaroFtcConst B + C_mu1 * (2 * C_k1)) *
            (M_b + M_L) * x * L ^ (w_b - 2) := by ring
  exact h2diff.trans (hreal_le_norm.trans hDb_le)

private lemma large_x_majorant_bound {B c₀ δ : ℝ} (hB : 0 ≤ B) (hc₀ : 0 < c₀)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (K_L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (b : ℕ → ℝ) (G G_b : ℂ → ℂ) (w : ℂ) (w_b : ℝ)
      (M M_b M_L : ℝ),
      ‖w‖ ≤ B → 0 ≤ w_b → w_b ≤ B → w.re ≤ w_b →
      HasPropertyP a G w c₀ δ M →
      HasPropertyP (fun n ↦ (b n : ℂ)) G_b (w_b : ℂ) c₀ δ M_b →
      0 ≤ M_L →
      (∀ n : ℕ, 0 ≤ b n) →
      (∀ n : ℕ, ‖a n‖ ≤ b n) →
      (∀ c : ℝ, 1 < c → LSeriesSummable a (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_L * (1 / (c - 1) + 2) ^ K_L) →
      (∀ c : ℝ, 1 < c → LSeriesSummable (fun n ↦ (b n : ℂ)) (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term (fun n ↦ (b n : ℂ)) (c : ℂ) n‖ ≤
          M_L * (1 / (c - 1) + 2) ^ K_L) →
      ∀ x : ℝ, 9 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (x : ℂ) * selbergDelangeMu G w 0 * ((Real.log x : ℂ) ^ (w - 1))‖ ≤
          C * (M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2) := by
  obtain ⟨C_ces, hC_ces, hcesaro⟩ :=
    selberg_delange_cesaro_of_majorant hB hc₀ hδ₀ hδ₁ K_L 2
  obtain ⟨C_mu0, hC_mu0, hmu0_bd⟩ :=
    exists_norm_selbergDelangeCesaroMu_le_of_bound hB hc₀ hδ₀ hδ₁ 0
  obtain ⟨C_mu1, hC_mu1, hmu1_bd⟩ :=
    exists_norm_selbergDelangeCesaroMu_le_of_bound hB hc₀ hδ₀ hδ₁ 1
  let C_E : ℝ := 16 * 2 ^ (B + 5) * C_ces
  let C_F : ℝ := cesaroFtcConst B
  let C_k1 : ℝ := C_F / 8 + 2 * (B + 5) * 2 ^ (B + 5)
  let C_a : ℝ := 2 * C_E + C_mu0 * (C_F / 4 + (B + 1)) + C_mu1 * C_k1
  let C_b : ℝ := 4 * C_E + C_mu0 * C_F + C_mu1 * (2 * C_k1)
  have hC_F_pos : 0 < C_F := cesaroFtcConst_pos hB
  have hC_k1_pos : 0 < C_k1 := by dsimp only [C_k1]; positivity
  have hC_E_pos : 0 < C_E := by dsimp only [C_E]; positivity
  have hC_tot_pos : 0 < C_a + C_b := by dsimp only [C_a, C_b]; positivity
  refine ⟨C_a + C_b, hC_tot_pos,
    fun a b G G_b w w_b M M_b M_L hw hwb0 hwbB hre_le hP hPb hML hb ha hLa hLb x hx ↦ ?_⟩
  have hM : 0 ≤ M := hP.hM
  have hMb : 0 ≤ M_b := hPb.hM
  set L : ℝ := Real.log x
  set h : ℝ := x / (4 * L)
  have hL2 : 2 < L := lt_of_lt_of_le two_lt_log_nine (Real.log_le_log (by norm_num) hx)
  have hL_pos : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hh_pos : 0 < h := by positivity
  have hh_le8 : h ≤ x / 8 := div_le_div_of_nonneg_left hx0.le (by positivity) (by linarith)
  have hw_lo : -B ≤ w.re := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have hw_hi : w.re ≤ B := (Complex.re_le_norm w).trans hw
  have hwb_norm : ‖(w_b : ℂ)‖ ≤ B := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hwb0] using hwbB
  have hunsmooth_b := large_x_b_unsmooth_bound hB hC_ces hC_mu0.le hC_mu1.le hwb0 hwbB hPb hML hb
    hx (fun y hy ↦ hcesaro (fun n ↦ (b n : ℂ)) G_b (w_b : ℂ) M_b M_L hwb_norm hPb hML hLb y hy)
    (hmu0_bd (fun n ↦ (b n : ℂ)) G_b (w_b : ℂ) M_b hwb_norm hPb)
    (hmu1_bd (fun n ↦ (b n : ℂ)) G_b (w_b : ℂ) M_b hwb_norm hPb)
  have hunsmooth :
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (cesaroSumC a (x + h) - cesaroSumC a x) / (h : ℂ)‖ ≤
        C_b * (M + M_b + M_L) * x * L ^ (w_b - 2) := by
    refine (norm_sum_sub_cesaroDiff_le_majorant ha hx0.le hh_pos).trans ?_
    refine hunsmooth_b.trans ?_
    have hC_b_nn : 0 ≤ C_b := by dsimp only [C_b]; positivity
    have hr_nn : 0 ≤ x * L ^ (w_b - 2) := by positivity
    calc (4 * C_E + C_mu0 * C_F + C_mu1 * (2 * C_k1)) * (M_b + M_L) * x * L ^ (w_b - 2)
        = (C_b * (M_b + M_L)) * (x * L ^ (w_b - 2)) := by dsimp only [C_b]; ring
      _ ≤ (C_b * (M + M_b + M_L)) * (x * L ^ (w_b - 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ hr_nn
          nlinarith
      _ = C_b * (M + M_b + M_L) * x * L ^ (w_b - 2) := by ring
  have hEa_hi := large_x_E_div_bound hB hC_ces hML hx (by linarith) (by linarith : x + h ≤ 2 * x)
    hP (by linarith) (by linarith) hre_le (hcesaro a G w M M_L hw hP hML hLa (x + h)
      (by linarith))
  have hEa_lo := large_x_E_div_bound hB hC_ces hML hx (by linarith) (by linarith : x ≤ 2 * x)
    hP (by linarith) (by linarith) hre_le (hcesaro a G w M M_L hw hP hML hLa x (by linarith))
  have hEa_diff :
      ‖((cesaroSumC a (x + h) - cesaroMainTwo G w (x + h)) -
          (cesaroSumC a x - cesaroMainTwo G w x)) / (h : ℂ)‖ ≤
        2 * C_E * (M + M_L) * x * L ^ (w_b - 2) := by
    rw [sub_div]
    exact (norm_sub_le _ _).trans (by dsimp only [C_E]; linarith)
  have hmain_a := large_x_a_main_bound hB hC_mu0.le hC_mu1.le hw hre_le hM hx
    (hmu0_bd a G w M hw hP) (hmu1_bd a G w M hw hP)
  have hdecomp :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (x : ℂ) * selbergDelangeMu G w 0 * ((L : ℂ) ^ (w - 1)) =
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (cesaroSumC a (x + h) - cesaroSumC a x) / (h : ℂ)) +
        (((cesaroSumC a (x + h) - cesaroMainTwo G w (x + h)) -
          (cesaroSumC a x - cesaroMainTwo G w x)) / (h : ℂ)) +
        ((cesaroMainTwo G w (x + h) - cesaroMainTwo G w x) / (h : ℂ) -
          (x : ℂ) * selbergDelangeMu G w 0 * ((L : ℂ) ^ (w - 1))) := by
    ring
  rw [hdecomp]
  have hr_nn : 0 ≤ x * L ^ (w_b - 2) := by positivity
  have hcoef : C_b * (M + M_b + M_L) + 2 * C_E * (M + M_L) +
      (C_mu0 * (C_F / 4 + (B + 1)) + C_mu1 * C_k1) * M ≤
      (C_a + C_b) * (M + M_b + M_L) := by
    have h1 : 2 * C_E * (M + M_L) ≤ 2 * C_E * (M + M_b + M_L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (C_mu0 * (C_F / 4 + (B + 1)) + C_mu1 * C_k1) * M ≤
        (C_mu0 * (C_F / 4 + (B + 1)) + C_mu1 * C_k1) * (M + M_b + M_L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp only [C_a]; linarith
  calc _ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
            (cesaroSumC a (x + h) - cesaroSumC a x) / (h : ℂ)‖ +
          ‖((cesaroSumC a (x + h) - cesaroMainTwo G w (x + h)) -
            (cesaroSumC a x - cesaroMainTwo G w x)) / (h : ℂ)‖ +
          ‖(cesaroMainTwo G w (x + h) - cesaroMainTwo G w x) / (h : ℂ) -
            (x : ℂ) * selbergDelangeMu G w 0 * ((L : ℂ) ^ (w - 1))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C_b * (M + M_b + M_L) * x * L ^ (w_b - 2) +
          2 * C_E * (M + M_L) * x * L ^ (w_b - 2) +
          (C_mu0 * (C_F / 4 + (B + 1)) + C_mu1 * C_k1) * M * x * L ^ (w_b - 2) :=
        add_le_add (add_le_add hunsmooth hEa_diff) hmain_a
    _ = (C_b * (M + M_b + M_L) + 2 * C_E * (M + M_L) +
          (C_mu0 * (C_F / 4 + (B + 1)) + C_mu1 * C_k1) * M) * (x * L ^ (w_b - 2)) := by ring
    _ ≤ ((C_a + C_b) * (M + M_b + M_L)) * (x * L ^ (w_b - 2)) :=
        mul_le_mul_of_nonneg_right hcoef hr_nn
    _ = (C_a + C_b) * (M + M_b + M_L) * x * L ^ (w_b - 2) := by ring

private lemma small_x_majorant_bound {B c₀ δ : ℝ} (hB : 0 ≤ B) (hc₀ : 0 < c₀)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (K_L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (b : ℕ → ℝ) (G : ℂ → ℂ) (w : ℂ) (w_b : ℝ)
      (M M_b M_L : ℝ),
      ‖w‖ ≤ B → 0 ≤ w_b →
      HasPropertyP a G w c₀ δ M → 0 ≤ M_b → 0 ≤ M_L →
      (∀ n : ℕ, ‖a n‖ ≤ b n) →
      (∀ c : ℝ, 1 < c → LSeriesSummable (fun n ↦ (b n : ℂ)) (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term (fun n ↦ (b n : ℂ)) (c : ℂ) n‖ ≤
          M_L * (1 / (c - 1) + 2) ^ K_L) →
      ∀ x : ℝ, 3 ≤ x → x < 9 →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (x : ℂ) * selbergDelangeMu G w 0 * ((Real.log x : ℂ) ^ (w - 1))‖ ≤
          C * (M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2) := by
  obtain ⟨C_μ, hC_μ, hμ_bd⟩ := exists_norm_selbergDelangeMu_le_of_bound hB hc₀ hδ₀ hδ₁ 0
  let C_sm : ℝ := max (27 * 3 ^ K_L) (C_μ * (Real.log 9) ^ (B + 1)) * (Real.log 9) ^ 2
  refine ⟨C_sm, by positivity, fun a b G w w_b M M_b M_L hw hwb0 hP hMb hML ha hLb x hx hx9 ↦ ?_⟩
  have hM : 0 ≤ M := hP.hM
  set L : ℝ := Real.log x
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx)
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hL_le9 : L ≤ Real.log 9 := Real.log_le_log (by linarith) hx9.le
  obtain ⟨hsum2, htsum2⟩ := hLb 2 (by norm_num : (1 : ℝ) < 2)
  have htsum3 : ∑' n : ℕ, ‖LSeries.term (fun n ↦ (b n : ℂ)) (2 : ℂ) n‖ ≤ M_L * 3 ^ K_L :=
    htsum2.trans_eq (by norm_num)
  have hsum_a : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤ (27 * 3 ^ K_L) * M_L * x := by
    have hsum_ab : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ha n)
    have hsum_b : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n ≤
        81 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖LSeries.term (fun n ↦ (b n : ℂ)) (2 : ℂ) n‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hnx : (n : ℝ) ≤ 9 := ((Nat.le_floor_iff (by linarith)).mp hn.2).trans hx9.le
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
      have hterm : ‖LSeries.term (fun n ↦ (b n : ℂ)) (2 : ℂ) n‖ = b n / (n : ℝ) ^ 2 := by
        rw [LSeries.term_of_ne_zero hn0, norm_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
          cpow_natCast, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg ((norm_nonneg (a n)).trans (ha n))]
      have hsq : (n : ℝ) ^ 2 ≤ 81 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [hterm]
      calc b n = (n : ℝ) ^ 2 * (b n / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
        _ ≤ 81 * (b n / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (div_nonneg ((norm_nonneg (a n)).trans (ha n))
              (sq_nonneg _))
    have htsum_b : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n ≤ 81 * (M_L * 3 ^ K_L) :=
      hsum_b.trans (mul_le_mul_of_nonneg_left ((hsum2.norm.sum_le_tsum (Finset.Icc 1 ⌊x⌋₊)
        fun _ _ ↦ norm_nonneg _).trans htsum3) (by norm_num))
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤ 81 * (M_L * 3 ^ K_L) := hsum_ab.trans htsum_b
      _ = (27 * 3 ^ K_L) * M_L * 3 := by ring
      _ ≤ (27 * 3 ^ K_L) * M_L * x := by gcongr
  have hmain_bd :
      ‖(x : ℂ) * selbergDelangeMu G w 0 * ((L : ℂ) ^ (w - 1))‖ ≤
        (C_μ * (Real.log 9) ^ (B + 1)) * M * x := by
    have hw_hi : w.re ≤ B := (Complex.re_le_norm w).trans hw
    have hL_pow : L ^ (w.re - 1) ≤ (Real.log 9) ^ (B + 1) :=
      (Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)).trans
        (Real.rpow_le_rpow hL_pos.le hL_le9 (by linarith))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Complex.norm_cpow_eq_rpow_re_of_pos hL_pos (w - 1), show (w - 1).re = w.re - 1 by simp]
    calc x * ‖selbergDelangeMu G w 0‖ * L ^ (w.re - 1)
        ≤ x * (C_μ * M) * (Real.log 9) ^ (B + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hμ_bd a G w M hw hP) (by linarith))
            hL_pow (Real.rpow_nonneg hL_pos.le _) (by positivity)
      _ = (C_μ * (Real.log 9) ^ (B + 1)) * M * x := by ring
  have hL_inv : 1 ≤ (Real.log 9) ^ 2 * L ^ (w_b - 2) := by
    have hlog9_pos : 0 < Real.log 9 := hL_pos.trans_le hL_le9
    have h1 : (Real.log 9) ^ (-2 : ℝ) ≤ L ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hL_pos hL_le9 (by norm_num)
    have h2 : L ^ (-2 : ℝ) ≤ L ^ (w_b - 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc (1 : ℝ) = (Real.log 9) ^ (2 : ℝ) * (Real.log 9) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hlog9_pos, show (2 : ℝ) + -2 = 0 by norm_num, Real.rpow_zero]
      _ = (Real.log 9) ^ 2 * (Real.log 9) ^ (-2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ (Real.log 9) ^ 2 * L ^ (w_b - 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
  let K_sm := max (27 * 3 ^ K_L) (C_μ * (Real.log 9) ^ (B + 1))
  have hK1 : 27 * 3 ^ K_L ≤ K_sm := le_max_left _ _
  have hK2 : C_μ * (Real.log 9) ^ (B + 1) ≤ K_sm := le_max_right _ _
  have hcoef : (27 * 3 ^ K_L) * M_L + (C_μ * (Real.log 9) ^ (B + 1)) * M ≤
      K_sm * (M + M_b + M_L) := by
    have h1 := mul_le_mul_of_nonneg_right hK1 hML
    have h2 := mul_le_mul_of_nonneg_right hK2 hM
    have h3 : 0 ≤ K_sm * M_b := mul_nonneg (le_trans (by positivity) hK1) hMb
    linarith
  have hadd :
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (x : ℂ) * selbergDelangeMu G w 0 * ((L : ℂ) ^ (w - 1))‖ ≤
        K_sm * (M + M_b + M_L) * x := by
    calc _ ≤ (27 * 3 ^ K_L) * M_L * x + (C_μ * (Real.log 9) ^ (B + 1)) * M * x :=
          (norm_sub_le _ _).trans (add_le_add hsum_a hmain_bd)
      _ = ((27 * 3 ^ K_L) * M_L + (C_μ * (Real.log 9) ^ (B + 1)) * M) * x := by ring
      _ ≤ (K_sm * (M + M_b + M_L)) * x := mul_le_mul_of_nonneg_right hcoef (by linarith)
      _ = K_sm * (M + M_b + M_L) * x := by ring
  calc _ ≤ K_sm * (M + M_b + M_L) * x * 1 := hadd.trans_eq (mul_one _).symm
    _ ≤ K_sm * (M + M_b + M_L) * x * ((Real.log 9) ^ 2 * L ^ (w_b - 2)) :=
        mul_le_mul_of_nonneg_left hL_inv (by positivity)
    _ = C_sm * (M + M_b + M_L) * x * L ^ (w_b - 2) := by dsimp only [C_sm, K_sm]; ring

/-! ### Part 4: Main Majorant-Transfer Theorem -/

/-- **Majorant-transfer Selberg–Delange theorem**: for `0 ≤ B`, `0 < c₀`, `0 < δ ≤ 1`, and
`K_L : ℕ`, there exists `C > 0` such that whenever `‖w‖ ≤ B`, `0 ≤ w_b ≤ B`, `w.re ≤ w_b`,
`a` and a nonnegative real majorant `b` (`‖a n‖ ≤ b n`) satisfy `HasPropertyP` with exponents
`w` and `w_b` and `L`-series polynomial majorant growth of order `K_L`, for all `3 ≤ x`,
`‖∑_{1 ≤ n ≤ x} a n - x μ_0(G, w) (log x)^{w - 1}‖ ≤ C (M + M_b + M_L) x (log x)^{w_b - 2}`. -/
theorem selberg_delange_of_majorant {B c₀ δ : ℝ} (hB : 0 ≤ B) (hc₀ : 0 < c₀)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (K_L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (b : ℕ → ℝ) (G G_b : ℂ → ℂ) (w : ℂ) (w_b : ℝ)
      (M M_b M_L : ℝ),
      ‖w‖ ≤ B → 0 ≤ w_b → w_b ≤ B → w.re ≤ w_b →
      HasPropertyP a G w c₀ δ M →
      HasPropertyP (fun n ↦ (b n : ℂ)) G_b (w_b : ℂ) c₀ δ M_b →
      0 ≤ M_L →
      (∀ n : ℕ, 0 ≤ b n) →
      (∀ n : ℕ, ‖a n‖ ≤ b n) →
      (∀ c : ℝ, 1 < c → LSeriesSummable a (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_L * (1 / (c - 1) + 2) ^ K_L) →
      (∀ c : ℝ, 1 < c → LSeriesSummable (fun n ↦ (b n : ℂ)) (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term (fun n ↦ (b n : ℂ)) (c : ℂ) n‖ ≤
          M_L * (1 / (c - 1) + 2) ^ K_L) →
      ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) -
          (x : ℂ) * selbergDelangeMu G w 0 * ((Real.log x : ℂ) ^ (w - 1))‖ ≤
          C * (M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2) := by
  obtain ⟨C_lg, hC_lg, hlg⟩ := large_x_majorant_bound hB hc₀ hδ₀ hδ₁ K_L
  obtain ⟨C_sm, hC_sm, hsm⟩ := small_x_majorant_bound hB hc₀ hδ₀ hδ₁ K_L
  refine ⟨max C_lg C_sm, lt_of_lt_of_le hC_lg (le_max_left _ _),
    fun a b G G_b w w_b M M_b M_L hw hwb0 hwbB hre_le hP hPb hML hb ha hLa hLb x hx ↦ ?_⟩
  have hM := hP.hM
  have hMb := hPb.hM
  have hr_nn : 0 ≤ x * (Real.log x) ^ (w_b - 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hcoeff_nn : 0 ≤ (M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2) := by
    have h1 : 0 ≤ M + M_b + M_L := by linarith
    nlinarith [mul_nonneg h1 hr_nn]
  by_cases hx9 : 9 ≤ x
  · calc _ ≤ C_lg * ((M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2)) :=
          (hlg a b G G_b w w_b M M_b M_L hw hwb0 hwbB hre_le hP hPb hML hb ha hLa hLb x
            hx9).trans_eq (by ring)
      _ ≤ max C_lg C_sm * ((M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left C_lg C_sm) hcoeff_nn
      _ = max C_lg C_sm * (M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2) := by ring
  · calc _ ≤ C_sm * ((M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2)) :=
          (hsm a b G w w_b M M_b M_L hw hwb0 hP hMb hML ha hLb x hx
            (lt_of_not_ge hx9)).trans_eq (by ring)
      _ ≤ max C_lg C_sm * ((M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right C_lg C_sm) hcoeff_nn
      _ = max C_lg C_sm * (M + M_b + M_L) * x * (Real.log x) ^ (w_b - 2) := by ring

end PaperLib.AnalyticNumberTheory

end
