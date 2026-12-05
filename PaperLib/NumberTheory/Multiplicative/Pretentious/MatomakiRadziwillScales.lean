/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillMoments

import PaperLib.NumberTheory.Multiplicative.Pretentious.IterationCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Matomäki–Radziwiłł Multi-Scale Parameters and Step Bounds

This module defines the closed-form multi-scale parameters (`mrE`, `mrU`, `mrV`, `mrAlpha`,
`mrW`, `mrI`, `mrA`, `mrS`, `mrP`, `mrQ`, `mrBad`), basic threshold bounds (`mr_logL1_ge160`),
and proves the Ramaré tail error bound, the level-0 (`𝒯₁`) small-values bound, and the
step-`j` (`𝒯₂,ⱼ`) iteration bound.
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace PaperLib.Pretentious

public section

noncomputable section

/-! ### Section 4: Multi-Scale Parameter Definitions and Elementary Bounds -/

/-- Geometric exponent `(6 / 5)^j` controlling scale `j` of the iteration. -/
noncomputable def mrE (j : ℕ) : ℝ := (6 / 5 : ℝ) ^ j

/-- Lower log-prime cutoff `L₁^((11/12) * mrE j)` at scale `j`. -/
noncomputable def mrU (L₁ : ℝ) (j : ℕ) : ℝ := L₁ ^ ((11 / 12 : ℝ) * mrE j)

/-- Upper log-prime cutoff `L₁^(mrE j)` at scale `j`. -/
noncomputable def mrV (L₁ : ℝ) (j : ℕ) : ℝ := L₁ ^ (mrE j)

/-- Large-value exponent `1/50 - 1/(100 * (j + 2))` at scale `j`. -/
noncomputable def mrAlpha (j : ℕ) : ℝ := (1 / 50 : ℝ) - 1 / (100 * ((j + 2 : ℕ) : ℝ))

/-- Log-grid resolution `⌈L₁^((1/20) * mrE j)⌉₊` at scale `j`. -/
noncomputable def mrW (L₁ : ℝ) (j : ℕ) : ℕ := ⌈L₁ ^ ((1 / 20 : ℝ) * mrE j)⌉₊

/-- Lower index `⌈mrW * mrU⌉₊` of the prime partition at scale `j`. -/
noncomputable def mrKlo (L₁ : ℝ) (j : ℕ) : ℕ := ⌈(mrW L₁ j : ℝ) * mrU L₁ j⌉₊

/-- Upper index `⌊mrW * mrV⌋₊` of the prime partition at scale `j`. -/
noncomputable def mrKhi (L₁ : ℝ) (j : ℕ) : ℕ := ⌊(mrW L₁ j : ℝ) * mrV L₁ j⌋₊

/-- Index set `[mrKlo, mrKhi)` of prime intervals at scale `j`. -/
noncomputable def mrI (L₁ : ℝ) (j : ℕ) : Finset ℕ := Finset.Ico (mrKlo L₁ j) (mrKhi L₁ j)

/-- Grid endpoint `⌊exp(k / mrW)⌋₊` at scale `j` and index `k`. -/
noncomputable def mrA (L₁ : ℝ) (j k : ℕ) : ℕ := ⌊Real.exp ((k : ℝ) / (mrW L₁ j : ℝ))⌋₊

/-- Primes in the `k`-th interval `(mrA k, mrA (k + 1)]` at scale `j`. -/
noncomputable def mrS (L₁ : ℝ) (j k : ℕ) : Finset ℕ :=
  (Finset.Ioc (mrA L₁ j k) (mrA L₁ j (k + 1))).filter Nat.Prime

/-- Lower prime endpoint `mrA (mrKlo)` at scale `j`. -/
noncomputable def mrP (L₁ : ℝ) (j : ℕ) : ℕ := mrA L₁ j (mrKlo L₁ j)

/-- Upper prime endpoint `mrA (mrKhi)` at scale `j`. -/
noncomputable def mrQ (L₁ : ℝ) (j : ℕ) : ℕ := mrA L₁ j (mrKhi L₁ j)

/-- Large-values set at scale `j`: points in `[-T, T]` where some prime polynomial exceeds
`mrA^(-mrAlpha j)`. -/
def mrBad (f : ℕ → ℂ) (T L₁ : ℝ) (j : ℕ) : Set ℝ :=
  {t ∈ Set.Icc (-T) T | ∃ k ∈ mrI L₁ j,
    ((mrA L₁ j k : ℝ) ^ (-mrAlpha j)) < ‖Pretentious.primeDirichletPoly (mrS L₁ j k) f t‖}

@[simp]
lemma mrE_zero : mrE 0 = 1 := by simp [mrE]

lemma mrE_succ (j : ℕ) : mrE (j + 1) = (6 / 5 : ℝ) * mrE j := by simp only [mrE, pow_succ]; ring

lemma mrU_eq (L₁ : ℝ) (j : ℕ) : mrU L₁ j = L₁ ^ ((11 / 12 : ℝ) * mrE j) := by rfl

lemma mrV_eq (L₁ : ℝ) (j : ℕ) : mrV L₁ j = L₁ ^ (mrE j) := by rfl

lemma mrAlpha_eq (j : ℕ) : mrAlpha j = (1 / 50 : ℝ) - 1 / (100 * ((j + 2 : ℕ) : ℝ)) := by rfl

lemma mrS_mem_iff (L₁ : ℝ) (j k p : ℕ) :
    p ∈ mrS L₁ j k ↔ (mrA L₁ j k < p ∧ p ≤ mrA L₁ j (k + 1)) ∧ p.Prime := by
  simp [mrS]

lemma mrBad_mem_iff (f : ℕ → ℂ) (T L₁ : ℝ) (j : ℕ) (t : ℝ) :
    t ∈ mrBad f T L₁ j ↔ t ∈ Set.Icc (-T) T ∧ ∃ k ∈ mrI L₁ j,
      ((mrA L₁ j k : ℝ) ^ (-mrAlpha j)) < ‖Pretentious.primeDirichletPoly (mrS L₁ j k) f t‖ := by
  rfl

lemma mrE_ge1 (j : ℕ) : 1 ≤ mrE j := one_le_pow₀ (by norm_num)

lemma mrE_lin (j : ℕ) : 1 + (j : ℝ) / 5 ≤ mrE j := by
  induction j with
  | zero => simp [mrE]
  | succ j ih =>
    simp only [mrE, pow_succ, Nat.cast_succ] at ih ⊢
    linarith [Nat.cast_nonneg (α := ℝ) j]

lemma exp_ge_two_pow (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  rw [show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul, mul_one]]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

lemma mr_L1_big {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) : (10 : ℝ) ^ 40 ≤ L₁ := by
  have h1 : (2 : ℝ) ^ 160 ≤ Real.exp 160 := by simpa using exp_ge_two_pow 160
  linarith [show (10 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 160 by norm_num]

lemma mr_logL1_ge160 {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) : 160 ≤ Real.log L₁ := by
  rw [← Real.log_exp 160]; exact Real.log_le_log (Real.exp_pos _) hL₁

lemma mrW_ge_log {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    mrE j * Real.log L₁ ≤ L₁ ^ ((1 / 20 : ℝ) * mrE j) := by
  have hlog := mr_logL1_ge160 hL₁
  set t : ℝ := (1 / 20 : ℝ) * mrE j * Real.log L₁
  have ht : 8 ≤ t := by dsimp only [t]; nlinarith [mrE_ge1 j]
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le (Real.exp_pos _) hL₁),
    show Real.log L₁ * ((1 / 20 : ℝ) * mrE j) = t by ring]
  have hexp := pow_div_factorial_le_exp (by linarith : 0 ≤ t) 4
  simp only [Nat.factorial] at hexp; norm_num at hexp
  have ht3 : 512 ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 8)]
  have ht4 : 20 * t ≤ t ^ 4 / 24 := by nlinarith
  linarith [show 20 * t = mrE j * Real.log L₁ by dsimp only [t]; ring]

lemma mrW_ge4 {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) : 4 ≤ mrW L₁ j := by
  have hlog := mr_logL1_ge160 hL₁; have hwl := mrW_ge_log hL₁ j
  have hceil : L₁ ^ ((1 / 20 : ℝ) * mrE j) ≤ (mrW L₁ j : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (4 : ℝ) ≤ (mrW L₁ j : ℝ) by nlinarith [mrE_ge1 j])

lemma mrW_le {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    (mrW L₁ j : ℝ) ≤ 2 * L₁ ^ ((1 / 20 : ℝ) * mrE j) := by
  have h1 : 1 ≤ L₁ ^ ((1 / 20 : ℝ) * mrE j) :=
    Real.one_le_rpow (by linarith [mr_L1_big hL₁]) (by linarith [mrE_ge1 j])
  have : (mrW L₁ j : ℝ) < L₁ ^ ((1 / 20 : ℝ) * mrE j) + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

lemma mrU_ge {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) : (10 : ℝ) ^ 30 ≤ mrU L₁ j := by
  have h1 : (10 : ℝ) ^ 30 ≤ ((10 : ℝ) ^ 40) ^ ((11 / 12 : ℝ) * 1) := by
    have hpow : ((10 : ℝ) ^ 30) ^ 12 ≤ (((10 : ℝ) ^ 40) ^ ((11 / 12 : ℝ) * 1)) ^ 12 := by
      rw [← Real.rpow_natCast (((10 : ℝ) ^ 40) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 12 ≠ 0)
    linarith
  exact le_trans h1 (le_trans (Real.rpow_le_rpow (by norm_num) (mr_L1_big hL₁) (by norm_num))
    (Real.rpow_le_rpow_of_exponent_le (by linarith [mr_L1_big hL₁]) (by linarith [mrE_ge1 j])))

lemma mrV_div_mrU {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    mrV L₁ j / mrU L₁ j = L₁ ^ ((1 / 12 : ℝ) * mrE j) := by
  dsimp only [mrU, mrV]
  rw [← Real.rpow_sub (lt_of_lt_of_le (Real.exp_pos _) hL₁)]; congr 1; ring

lemma mrV_ge_mrU {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) : mrU L₁ j ≤ mrV L₁ j :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [mr_L1_big hL₁]) (by linarith [mrE_ge1 j])

lemma mrA_mono (L₁ : ℝ) (j : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : mrA L₁ j k₁ ≤ mrA L₁ j k₂ :=
  Nat.floor_mono (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)))

lemma mrQ_le_exp {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    (mrQ L₁ j : ℝ) ≤ Real.exp (mrV L₁ j) := by
  have hWpos : (0 : ℝ) < (mrW L₁ j : ℝ) := Nat.cast_pos.mpr (by have := mrW_ge4 hL₁ j; omega)
  have hVpos : 0 ≤ mrV L₁ j := by linarith [mrV_ge_mrU hL₁ j, mrU_ge hL₁ j]
  have hk : (mrKhi L₁ j : ℝ) / (mrW L₁ j : ℝ) ≤ mrV L₁ j := by
    rw [div_le_iff₀ hWpos, mul_comm]
    exact Nat.floor_le (mul_nonneg hWpos.le hVpos)
  exact le_trans (Nat.floor_le (Real.exp_pos _).le) (Real.exp_le_exp.mpr hk)

lemma mrP_ge_exp {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    Real.exp (mrU L₁ j) / 2 ≤ (mrP L₁ j : ℝ) := by
  have hWpos : (0 : ℝ) < (mrW L₁ j : ℝ) := Nat.cast_pos.mpr (by have := mrW_ge4 hL₁ j; omega)
  have hk : mrU L₁ j ≤ (mrKlo L₁ j : ℝ) / (mrW L₁ j : ℝ) := by
    rw [le_div_iff₀ hWpos, mul_comm]; exact Nat.le_ceil _
  have hexp_ge : 2 ≤ Real.exp (mrU L₁ j) := by
    linarith [Real.add_one_le_exp (mrU L₁ j), mrU_ge hL₁ j]
  have hfl : Real.exp ((mrKlo L₁ j : ℝ) / (mrW L₁ j : ℝ)) < (mrP L₁ j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith [Real.exp_le_exp.mpr hk]

lemma mrKlo_le_mrKhi {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    mrKlo L₁ j ≤ mrKhi L₁ j := by
  have hW1 : (1 : ℝ) ≤ (mrW L₁ j : ℝ) := by
    exact_mod_cast le_trans (by norm_num) (mrW_ge4 hL₁ j)
  have hrat : 2 * mrU L₁ j ≤ mrV L₁ j := by
    have h2 : (2 : ℝ) ≤ mrV L₁ j / mrU L₁ j := by
      rw [mrV_div_mrU hL₁ j]
      have hlog := mr_logL1_ge160 hL₁
      have hwl := mrW_ge_log hL₁ j
      calc (2 : ℝ) ≤ L₁ ^ ((1 / 20 : ℝ) * mrE j) := by nlinarith [mrE_ge1 j]
        _ ≤ L₁ ^ ((1 / 12 : ℝ) * mrE j) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [mr_L1_big hL₁])
              (by linarith [mrE_ge1 j])
    rw [le_div_iff₀ (by linarith [mrU_ge hL₁ j])] at h2; linarith
  have hdiff : (mrW L₁ j : ℝ) * mrU L₁ j + 2 ≤ (mrW L₁ j : ℝ) * mrV L₁ j := by
    nlinarith [mrU_ge hL₁ j]
  have hceil : (mrKlo L₁ j : ℝ) < (mrW L₁ j : ℝ) * mrU L₁ j + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by linarith [mrU_ge hL₁ j]))
  have hfl : (mrW L₁ j : ℝ) * mrV L₁ j < (mrKhi L₁ j : ℝ) + 1 := Nat.lt_floor_add_one _
  exact_mod_cast (show (mrKlo L₁ j : ℝ) ≤ (mrKhi L₁ j : ℝ) by linarith)

lemma mrA_bounds {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) {k : ℕ} (hk : k ∈ mrI L₁ j) :
    (mrP L₁ j : ℝ) ≤ (mrA L₁ j k : ℝ) ∧ (mrA L₁ j k : ℝ) ≤ (mrQ L₁ j : ℝ) ∧
      mrU L₁ j - 1 ≤ Real.log (mrA L₁ j k : ℝ) ∧ Real.log (mrA L₁ j k : ℝ) ≤ mrV L₁ j ∧
      4 ≤ mrA L₁ j k ∧ (mrA L₁ j (k + 1) : ℝ) ≤ (1 + 4 / (mrW L₁ j : ℝ)) * (mrA L₁ j k : ℝ) ∧
      mrA L₁ j (k + 1) ≤ 2 * mrA L₁ j k := by
  have hmem := Finset.mem_Ico.mp hk
  have hPa_r : (mrP L₁ j : ℝ) ≤ (mrA L₁ j k : ℝ) := Nat.cast_le.mpr (mrA_mono L₁ j hmem.1)
  have haQ_r : (mrA L₁ j k : ℝ) ≤ (mrQ L₁ j : ℝ) := Nat.cast_le.mpr (mrA_mono L₁ j hmem.2.le)
  have hexp_ge : Real.exp (mrU L₁ j) / 2 ≤ (mrA L₁ j k : ℝ) := le_trans (mrP_ge_exp hL₁ j) hPa_r
  have ha_ge_W : (mrW L₁ j : ℝ) ≤ (mrA L₁ j k : ℝ) := by
    have h1 := mrW_le hL₁ j
    have h2 : L₁ ^ ((1 / 20 : ℝ) * mrE j) ≤ mrU L₁ j :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [mr_L1_big hL₁]) (by linarith [mrE_ge1 j])
    have h3 : 4 * mrU L₁ j ≤ Real.exp (mrU L₁ j) := by
      have := pow_div_factorial_le_exp (by linarith [mrU_ge hL₁ j] : 0 ≤ mrU L₁ j) 2
      simp only [Nat.factorial] at this; norm_num at this; nlinarith [mrU_ge hL₁ j]
    linarith
  have ha_ge4 : 4 ≤ mrA L₁ j k := by
    exact_mod_cast le_trans (by exact_mod_cast mrW_ge4 hL₁ j : (4 : ℝ) ≤ (mrW L₁ j : ℝ)) ha_ge_W
  have hlog_lo : mrU L₁ j - 1 ≤ Real.log (mrA L₁ j k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hexp_ge
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hlog_hi : Real.log (mrA L₁ j k : ℝ) ≤ mrV L₁ j := by
    rw [← Real.log_exp (mrV L₁ j)]
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (le_trans haQ_r (mrQ_le_exp hL₁ j))
  have hW_pos : (0 : ℝ) < (mrW L₁ j : ℝ) := Nat.cast_pos.mpr (by have := mrW_ge4 hL₁ j; omega)
  have hW_ge4_r : (4 : ℝ) ≤ (mrW L₁ j : ℝ) := by exact_mod_cast mrW_ge4 hL₁ j
  have hstep_w : (mrA L₁ j (k + 1) : ℝ) ≤ (1 + 4 / (mrW L₁ j : ℝ)) * (mrA L₁ j k : ℝ) := by
    have h1 : (mrA L₁ j (k + 1) : ℝ) ≤ Real.exp (((k + 1 : ℕ) : ℝ) / (mrW L₁ j : ℝ)) :=
      Nat.floor_le (Real.exp_pos _).le
    have h2 : Real.exp (((k + 1 : ℕ) : ℝ) / (mrW L₁ j : ℝ)) =
        Real.exp (1 / (mrW L₁ j : ℝ)) * Real.exp ((k : ℝ) / (mrW L₁ j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h3 : Real.exp (1 / (mrW L₁ j : ℝ)) ≤ 1 + 2 / (mrW L₁ j : ℝ) := by
      have := exp_le_one_add_two_mul (by positivity : (0 : ℝ) ≤ 1 / (mrW L₁ j : ℝ))
        (by rw [div_le_iff₀ hW_pos]; linarith)
      linarith [show 2 * (1 / (mrW L₁ j : ℝ)) = 2 / (mrW L₁ j : ℝ) by ring]
    have h4 : Real.exp ((k : ℝ) / (mrW L₁ j : ℝ)) ≤
        (1 + 1 / (mrW L₁ j : ℝ)) * (mrA L₁ j k : ℝ) := by
      have hfl : Real.exp ((k : ℝ) / (mrW L₁ j : ℝ)) < (mrA L₁ j k : ℝ) + 1 :=
        Nat.lt_floor_add_one (Real.exp ((k : ℝ) / (mrW L₁ j : ℝ)))
      have hinv : 1 ≤ (1 / (mrW L₁ j : ℝ)) * (mrA L₁ j k : ℝ) := by
        rw [one_div_mul_eq_div, one_le_div hW_pos]; exact ha_ge_W
      linarith [show (1 + 1 / (mrW L₁ j : ℝ)) * (mrA L₁ j k : ℝ) =
        (mrA L₁ j k : ℝ) + (1 / (mrW L₁ j : ℝ)) * (mrA L₁ j k : ℝ) by ring]
    have h5 : (1 + 2 / (mrW L₁ j : ℝ)) * (1 + 1 / (mrW L₁ j : ℝ)) ≤ 1 + 4 / (mrW L₁ j : ℝ) := by
      have hsq : 2 / (mrW L₁ j : ℝ) ^ 2 ≤ 1 / (mrW L₁ j : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hW_pos) hW_pos]; nlinarith
      have h14 : 3 / (mrW L₁ j : ℝ) + 1 / (mrW L₁ j : ℝ) = 4 / (mrW L₁ j : ℝ) := by ring
      linarith [show (1 + 2 / (mrW L₁ j : ℝ)) * (1 + 1 / (mrW L₁ j : ℝ)) =
        1 + 3 / (mrW L₁ j : ℝ) + 2 / (mrW L₁ j : ℝ) ^ 2 by ring]
    calc (mrA L₁ j (k + 1) : ℝ)
        ≤ Real.exp (1 / (mrW L₁ j : ℝ)) * Real.exp ((k : ℝ) / (mrW L₁ j : ℝ)) := h2 ▸ h1
      _ ≤ (1 + 2 / (mrW L₁ j : ℝ)) * ((1 + 1 / (mrW L₁ j : ℝ)) * (mrA L₁ j k : ℝ)) :=
          mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)
      _ ≤ (1 + 4 / (mrW L₁ j : ℝ)) * (mrA L₁ j k : ℝ) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)
  have h2a : mrA L₁ j (k + 1) ≤ 2 * mrA L₁ j k := by
    have : (mrA L₁ j (k + 1) : ℝ) ≤ (2 * mrA L₁ j k : ℝ) := by
      have hle1 : 4 / (mrW L₁ j : ℝ) ≤ 1 := (div_le_one hW_pos).mpr hW_ge4_r
      nlinarith [Nat.cast_nonneg (α := ℝ) (mrA L₁ j k)]
    exact_mod_cast this
  exact ⟨hPa_r, haQ_r, hlog_lo, hlog_hi, ha_ge4, hstep_w, h2a⟩

lemma mr_biu_eq {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    (mrI L₁ j).biUnion (mrS L₁ j) = Pretentious.primesInRange (mrP L₁ j : ℝ) (mrQ L₁ j : ℝ) := by
  have hk_le := mrKlo_le_mrKhi hL₁ j
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Ioc,
    Pretentious.mem_primesInRange, mrS, mrI, mrP, mrQ]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, ⟨hp1, hp2⟩, hpr⟩
    exact ⟨hpr, by exact_mod_cast lt_of_le_of_lt (mrA_mono L₁ j hk1) hp1,
      by exact_mod_cast le_trans hp2 (mrA_mono L₁ j hk2)⟩
  · rintro ⟨hpr, hp1, hp2⟩
    have hp1' : mrA L₁ j (mrKlo L₁ j) < p := by exact_mod_cast hp1
    have hp2' : p ≤ mrA L₁ j (mrKhi L₁ j) := by exact_mod_cast hp2
    set Tset := (Finset.Icc (mrKlo L₁ j) (mrKhi L₁ j)).filter (fun k ↦ p ≤ mrA L₁ j k)
    have hTne : Tset.Nonempty := ⟨mrKhi L₁ j, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk_le, le_rfl⟩, hp2'⟩⟩
    set m := Tset.min' hTne
    have hm_mem := Finset.mem_filter.mp (Finset.min'_mem Tset hTne)
    have hm_gt : mrKlo L₁ j < m := lt_of_le_of_ne (Finset.mem_Icc.mp hm_mem.1).1 fun heq ↦ by
      have : p ≤ mrA L₁ j (mrKlo L₁ j) := heq ▸ hm_mem.2; omega
    refine ⟨m - 1, ⟨by omega, by have := (Finset.mem_Icc.mp hm_mem.1).2; omega⟩, ?_, hpr⟩
    rw [Nat.sub_add_cancel (by omega)]
    refine ⟨?_, hm_mem.2⟩
    by_contra hle; push Not at hle
    have hmin := Finset.min'_le Tset (m - 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hm_mem.1).2; omega⟩, hle⟩)
    omega

lemma mr_disj_S (L₁ : ℝ) (j : ℕ) :
    ((mrI L₁ j : Finset ℕ) : Set ℕ).PairwiseDisjoint (mrS L₁ j) := fun k₁ _ k₂ _ hne ↦
  Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [mrS, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    rcases lt_or_gt_of_ne hne with h | h
    · have := mrA_mono L₁ j (show k₁ + 1 ≤ k₂ by omega); omega
    · have := mrA_mono L₁ j (show k₂ + 1 ≤ k₁ by omega); omega

lemma mr_A_lower {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    (1 / 20 : ℝ) * mrE j * Real.log L₁ ≤
      ∑ p ∈ Pretentious.primesInRange (mrP L₁ j : ℝ) (mrQ L₁ j : ℝ), (1 : ℝ) / (p : ℝ) := by
  have hu := mrU_ge hL₁ j; have hv := mrV_ge_mrU hL₁ j
  have hP_ge2 : (2 : ℝ) ≤ (mrP L₁ j : ℝ) := by
    linarith [mrP_ge_exp hL₁ j, Real.add_one_le_exp (mrU L₁ j)]
  have hmm := Pretentious.abs_sum_inv_primesInRange_sub_log_log_le hP_ge2
    (show (mrP L₁ j : ℝ) ≤ (mrQ L₁ j : ℝ) from
      Nat.cast_le.mpr (mrA_mono L₁ j (mrKlo_le_mrKhi hL₁ j)))
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hWpos : (0 : ℝ) < (mrW L₁ j : ℝ) := Nat.cast_pos.mpr (by have := mrW_ge4 hL₁ j; omega)
  have hW1 : (1 : ℝ) ≤ (mrW L₁ j : ℝ) := by exact_mod_cast le_trans (by norm_num) (mrW_ge4 hL₁ j)
  have hlogP_lo : mrU L₁ j / 2 ≤ Real.log (mrP L₁ j : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (mrP_ge_exp hL₁ j)
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h1; linarith
  have hlogP_hi : Real.log (mrP L₁ j : ℝ) ≤ 2 * mrU L₁ j := by
    have hk : (mrKlo L₁ j : ℝ) / (mrW L₁ j : ℝ) ≤ mrU L₁ j + 1 := by
      rw [div_le_iff₀ hWpos]
      have : (mrKlo L₁ j : ℝ) < (mrW L₁ j : ℝ) * mrU L₁ j + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      nlinarith
    have h1 : (mrP L₁ j : ℝ) ≤ Real.exp (mrU L₁ j + 1) :=
      le_trans (Nat.floor_le (Real.exp_pos _).le) (Real.exp_le_exp.mpr hk)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_exp] at this; linarith
  have hlogQ_lo : mrV L₁ j / 2 ≤ Real.log (mrQ L₁ j : ℝ) := by
    have hk : mrV L₁ j - 1 ≤ (mrKhi L₁ j : ℝ) / (mrW L₁ j : ℝ) := by
      rw [le_div_iff₀ hWpos]
      have : (mrW L₁ j : ℝ) * mrV L₁ j < (mrKhi L₁ j : ℝ) + 1 := Nat.lt_floor_add_one _
      nlinarith
    have h1 : Real.exp (mrV L₁ j - 1) / 2 ≤ (mrQ L₁ j : ℝ) := by
      have : Real.exp ((mrKhi L₁ j : ℝ) / (mrW L₁ j : ℝ)) < (mrQ L₁ j : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith [Real.exp_le_exp.mpr hk, Real.add_one_le_exp (mrV L₁ j - 1)]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h2; linarith
  have hlogP_pos : 0 < Real.log (mrP L₁ j : ℝ) := by linarith
  have hlogQ_pos : 0 < Real.log (mrQ L₁ j : ℝ) := by linarith
  have hlog_sub : (1 / 12 : ℝ) * mrE j * Real.log L₁ - 2 ≤
      Real.log (Real.log (mrQ L₁ j : ℝ)) - Real.log (Real.log (mrP L₁ j : ℝ)) := by
    rw [← Real.log_div hlogQ_pos.ne' hlogP_pos.ne']
    have hdiv : L₁ ^ ((1 / 12 : ℝ) * mrE j) / 4 ≤
        Real.log (mrQ L₁ j : ℝ) / Real.log (mrP L₁ j : ℝ) := by
      rw [← mrV_div_mrU hL₁ j, div_le_div_iff₀ (by positivity) hlogP_pos]
      have : mrV L₁ j / mrU L₁ j * Real.log (mrP L₁ j : ℝ) ≤ 2 * mrV L₁ j := by
        rw [show mrV L₁ j / mrU L₁ j * Real.log (mrP L₁ j : ℝ) =
            (2 * mrV L₁ j) * (Real.log (mrP L₁ j : ℝ) / (2 * mrU L₁ j)) by
          field_simp [(show mrU L₁ j ≠ 0 by linarith)]]
        exact mul_le_of_le_one_right (by linarith) ((div_le_one (by linarith)).mpr hlogP_hi)
      linarith
    have hL1_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos _) hL₁
    have h2 := Real.log_le_log (by positivity) hdiv
    rw [Real.log_div (Real.rpow_pos_of_pos hL1_pos _).ne' (by norm_num),
      Real.log_rpow hL1_pos] at h2
    have : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; linarith
    linarith
  have h30 : 30 / Real.log (mrP L₁ j : ℝ) ≤ 1 := by rw [div_le_one hlogP_pos]; linarith
  have : 160 ≤ mrE j * Real.log L₁ := by have := mr_logL1_ge160 hL₁; nlinarith [mrE_ge1 j]
  linarith [(abs_le.mp hmm).1]

lemma mrI_card_le {L₁ : ℝ} (hL₁ : Real.exp 160 ≤ L₁) (j : ℕ) :
    ((mrI L₁ j).card : ℝ) ≤ (mrW L₁ j : ℝ) * mrV L₁ j := by
  have h1 : (mrI L₁ j).card ≤ mrKhi L₁ j := by
    dsimp only [mrI]; rw [Nat.card_Ico]; exact Nat.sub_le _ _
  have h2 : (mrKhi L₁ j : ℝ) ≤ (mrW L₁ j : ℝ) * mrV L₁ j :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith [mrV_ge_mrU hL₁ j, mrU_ge hL₁ j]))
  exact le_trans (Nat.cast_le.mpr h1) h2

lemma mr_bad_meas (f : ℕ → ℂ) (T L₁ : ℝ) (j : ℕ) :
    MeasurableSet (mrBad f T L₁ j) := by
  have heq : mrBad f T L₁ j = Set.Icc (-T) T ∩
      ⋃ k ∈ mrI L₁ j,
        {t : ℝ | (mrA L₁ j k : ℝ) ^ (-mrAlpha j) <
          ‖Pretentious.primeDirichletPoly (mrS L₁ j k) f t‖} := by
    ext t; simp [mrBad]
  rw [heq]
  refine measurableSet_Icc.inter
    (MeasurableSet.biUnion (Finset.countable_toSet (mrI L₁ j)) fun k _ ↦ ?_)
  exact (isOpen_lt continuous_const
    (continuous_primeDirichletPoly (mrS L₁ j k) f
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.one_lt.le)).norm).measurableSet

/-- Ramaré decomposition + tail error bound at scale `j` on any measurable subset `E ⊆ [-T, T]`. -/
lemma mr_error_bound
    (f : ArithmeticFunction ℂ) (hf_cm : f.IsCompletelyMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) {X T L₁ : ℝ} (j : ℕ)
    (hX : Real.exp (10 ^ 6 : ℝ) ≤ X) (hL₁ : Real.exp 160 ≤ L₁)
    (hT0 : 1 ≤ T) (hTX : T ≤ X)
    (hvX : mrV L₁ j ≤ (1 / 100 : ℝ) * Real.log X)
    (E : Set ℝ) (hEm : MeasurableSet E) (hEsub : E ⊆ Set.Icc (-T) T) :
    (∫ t in E, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
      4 * (∫ t in E,
        ‖∑ k ∈ mrI L₁ j, Pretentious.primeDirichletPoly (mrS L₁ j k) f t *
          LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / mrA L₁ j k) (⌊4 * X⌋₊ / mrA L₁ j k))
            (fun m ↦ if 1 ≤ m then
              (f m / (((Pretentious.primesInRange (mrP L₁ j : ℝ) (mrQ L₁ j : ℝ)).filter
                (· ∣ m)).card + 1 : ℕ) : ℂ) / (m : ℂ) else 0) t‖ ^ 2) +
      60000 / (mrE j * Real.log L₁) := by
  have hL1_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos 160) hL₁
  have hL1_ge1 : 1 ≤ L₁ := by linarith [Real.add_one_le_exp 160]
  have hlogL₁_160 : 160 ≤ Real.log L₁ := mr_logL1_ge160 hL₁
  have hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX_ge1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (10 ^ 6 : ℝ)]) hX
  have hE_ge1 : 1 ≤ mrE j := mrE_ge1 j
  have hW4 : 4 ≤ mrW L₁ j := mrW_ge4 hL₁ j
  have hW_ge_log : mrE j * Real.log L₁ ≤ L₁ ^ ((1 / 20 : ℝ) * mrE j) := mrW_ge_log hL₁ j
  have hW_ge : (mrE j * Real.log L₁ : ℝ) ≤ (mrW L₁ j : ℝ) :=
    le_trans hW_ge_log (Nat.le_ceil _)
  have hP_ge_log : mrE j * Real.log L₁ ≤ (mrP L₁ j : ℝ) := by
    have h1 := mrP_ge_exp hL₁ j
    have h2 : Real.exp (mrU L₁ j) / 2 ≥ mrU L₁ j / 2 := by
      linarith [Real.add_one_le_exp (mrU L₁ j)]
    have h3 : mrE j * Real.log L₁ ≤ mrU L₁ j / 2 := by
      have h5 : 2 * L₁ ^ ((1 / 20 : ℝ) * mrE j) ≤ L₁ ^ ((11 / 12 : ℝ) * mrE j) := by
        have hL1_ge2 : (2 : ℝ) ≤ L₁ ^ ((13 / 15 : ℝ) * mrE j) := by
          have : (2 : ℝ) ≤ L₁ ^ ((1 / 20 : ℝ) * mrE j) := by nlinarith
          exact le_trans this (Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by linarith))
        have hmul := mul_le_mul_of_nonneg_right hL1_ge2
          (Real.rpow_nonneg hL1_pos.le ((1 / 20 : ℝ) * mrE j))
        rw [← Real.rpow_add hL1_pos] at hmul
        convert hmul using 2; ring
      dsimp only [mrU]; linarith
    linarith
  have hP1 : 1 ≤ mrP L₁ j := by
    have : (1 : ℝ) ≤ (mrP L₁ j : ℝ) := by nlinarith
    exact_mod_cast this
  have hQ_le_rpowX : (mrQ L₁ j : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
    calc (mrQ L₁ j : ℝ) ≤ Real.exp (mrV L₁ j) := mrQ_le_exp hL₁ j
      _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log X) := Real.exp_le_exp.mpr hvX
      _ = X ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring
  have hQsq_le : (mrQ L₁ j : ℝ) ^ 2 ≤ X ^ (1 / 50 : ℝ) := by
    calc (mrQ L₁ j : ℝ) ^ 2 ≤ (X ^ (1 / 100 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le_rpowX 2
      _ = X ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; norm_num
  have hX_ge_log : mrE j * Real.log L₁ ≤ X := by
    have : mrE j * Real.log L₁ ≤ Real.log X := by
      have h1 : mrE j * Real.log L₁ ≤ mrV L₁ j := by
        dsimp only [mrV]
        exact le_trans hW_ge_log (Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by linarith))
      linarith
    linarith [Real.add_one_le_exp (Real.log X), Real.exp_log hX_pos]
  set Pset := Pretentious.primesInRange (mrP L₁ j : ℝ) (mrQ L₁ j : ℝ)
  set A : ℝ := ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)
  have hA_lo : (1 / 20 : ℝ) * mrE j * Real.log L₁ ≤ A := mr_A_lower hL₁ j
  have hA_ge8 : 8 ≤ A := by nlinarith
  have hδ0 : (0 : ℝ) < 4 / (mrW L₁ j : ℝ) := by positivity
  have hδ1 : (4 : ℝ) / (mrW L₁ j : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hW4
  have hdecomp := integral_ramare_full_decomp_le f hf_cm hf (mrI L₁ j) (mrA L₁ j) (mrS L₁ j)
    (mrP L₁ j) (mrQ L₁ j) Pset (mr_biu_eq hL₁ j).symm rfl (mr_disj_S L₁ j)
    (fun k _ p hp ↦ (Finset.mem_filter.mp hp).2)
    (fun k _ p hp ↦ Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1)
    (fun k hk ↦ by have := (mrA_bounds hL₁ j hk).2.2.2.2.1; omega)
    hP1 hX_ge1 (by linarith) hTX hδ0 hδ1
    (fun k hk ↦ (mrA_bounds hL₁ j hk).2.2.2.2.2.1)
    (by linarith : 0 < A) hEm hEsub
  have hdenom_pos : 0 < mrE j * Real.log L₁ := by positivity
  have h4A : 4 / A ≤ 80 / (mrE j * Real.log L₁) := by
    rw [div_le_div_iff₀ (by linarith) hdenom_pos]; nlinarith
  have hQ2X : 2 * (mrQ L₁ j : ℝ) ^ 2 / (X * A ^ 2) ≤ 1 / (mrE j * Real.log L₁) := by
    have hX_split : (mrQ L₁ j : ℝ) ^ 2 / X ≤ 1 / Real.log X := by
      rw [div_le_div_iff₀ hX_pos (by linarith)]
      have h1 : Real.log X ≤ X ^ (49 / 50 : ℝ) := by
        have h3 : Real.exp ((49 / 50 : ℝ) * Real.log X) = X ^ (49 / 50 : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring
        have hexp2 := pow_div_factorial_le_exp
          (by linarith : (0 : ℝ) ≤ (49 / 50 : ℝ) * Real.log X) 2
        simp only [Nat.factorial] at hexp2; norm_num at hexp2
        rw [h3] at hexp2; nlinarith
      calc (mrQ L₁ j : ℝ) ^ 2 * Real.log X
          ≤ X ^ (1 / 50 : ℝ) * X ^ (49 / 50 : ℝ) :=
            mul_le_mul hQsq_le h1 (by linarith) (by positivity)
        _ = X := by rw [← Real.rpow_add hX_pos, show (1 / 50 : ℝ) + 49 / 50 = 1 by norm_num,
            Real.rpow_one]
        _ = 1 * X := (one_mul X).symm
    have hlog_ge : mrE j * Real.log L₁ ≤ Real.log X := by
      have : mrE j * Real.log L₁ ≤ mrV L₁ j := by
        dsimp only [mrV]
        exact le_trans hW_ge_log (Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by linarith))
      linarith
    have h1 : 2 * (mrQ L₁ j : ℝ) ^ 2 / (X * A ^ 2) =
        (2 / A ^ 2) * ((mrQ L₁ j : ℝ) ^ 2 / X) := by ring
    rw [h1]
    calc (2 / A ^ 2) * ((mrQ L₁ j : ℝ) ^ 2 / X)
        ≤ 1 * (1 / Real.log X) := mul_le_mul
          ((div_le_one (by positivity)).mpr (by nlinarith)) hX_split (by positivity) zero_le_one
      _ = 1 / Real.log X := one_mul _
      _ ≤ 1 / (mrE j * Real.log L₁) := one_div_le_one_div_of_le hdenom_pos hlog_ge
  have hPinv : 3072 / (mrP L₁ j : ℝ) ≤ 3072 / (mrE j * Real.log L₁) :=
    div_le_div_of_nonneg_left (by norm_num) hdenom_pos hP_ge_log
  have hWinv : 4 / (mrW L₁ j : ℝ) ≤ 4 / (mrE j * Real.log L₁) :=
    div_le_div_of_nonneg_left (by norm_num) hdenom_pos hW_ge
  have hXinv : 1 / X ≤ 1 / (mrE j * Real.log L₁) :=
    one_div_le_one_div_of_le hdenom_pos hX_ge_log
  have herr_sum :
      384 * (4 / A + 2 * (mrQ L₁ j : ℝ) ^ 2 / (X * A ^ 2)) + 3072 / (mrP L₁ j : ℝ) +
        1024 * (4 / (mrW L₁ j : ℝ) + 1 / X) ≤ 60000 / (mrE j * Real.log L₁) := by
    calc _ ≤ 384 * (80 / (mrE j * Real.log L₁) + 1 / (mrE j * Real.log L₁)) +
          3072 / (mrE j * Real.log L₁) +
          1024 * (4 / (mrE j * Real.log L₁) + 1 / (mrE j * Real.log L₁)) := by linarith
      _ = 39296 / (mrE j * Real.log L₁) := by ring
      _ ≤ 60000 / (mrE j * Real.log L₁) :=
          div_le_div_of_nonneg_right (by norm_num) hdenom_pos.le
  dsimp only at hdecomp
  linarith

/-- Level-0 (`𝒯₁`) mean-square bound on `[-T, T] \ mrBad f T L₁ 0`. -/
lemma mr_T1_bound
    (f : ArithmeticFunction ℂ) (hf_cm : f.IsCompletelyMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) {X T L₁ : ℝ}
    (hX : Real.exp (10 ^ 6 : ℝ) ≤ X) (hL₁ : Real.exp 160 ≤ L₁)
    (hT0 : 1 ≤ T) (hTX : T ≤ X) (hT_le : T ≤ X / (2 * Real.exp L₁))
    (hL₁_le : L₁ ≤ (1 / 100 : ℝ) * Real.log X) :
    (∫ t in Set.Icc (-T) T \ mrBad f T L₁ 0,
        ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
      70000 / Real.log L₁ := by
  classical
  have hL1_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos 160) hL₁
  have hlogL₁_160 : 160 ≤ Real.log L₁ := mr_logL1_ge160 hL₁
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hv0 : mrV L₁ 0 = L₁ := by simp [mrV, mrE]
  have hE0 : mrE 0 = 1 := by simp [mrE]
  have hdec := mr_error_bound f hf_cm hf 0 hX hL₁ hT0 hTX (by rw [hv0]; exact hL₁_le)
    (Set.Icc (-T) T \ mrBad f T L₁ 0)
    (measurableSet_Icc.diff (mr_bad_meas f T L₁ 0)) Set.sdiff_subset
  rw [hE0, one_mul] at hdec
  set Pset0 := Pretentious.primesInRange (mrP L₁ 0 : ℝ) (mrQ L₁ 0 : ℝ)
  set b0 : ℕ → ℂ := fun m ↦
    if 1 ≤ m then (f m / (((Pset0.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) / (m : ℂ) else 0
  set M0 : ℕ → ℕ := fun k ↦ ⌊4 * X⌋₊ / mrA L₁ 0 k
  set b0k : ℕ → ℕ → ℂ := fun k m ↦ if ⌊X⌋₊ / mrA L₁ 0 k < m then b0 m else 0
  have hbil_eq : ∀ t : ℝ,
      (∑ k ∈ mrI L₁ 0, Pretentious.primeDirichletPoly (mrS L₁ 0 k) f t *
        LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k)) b0 t) =
      ∑ k ∈ mrI L₁ 0, Pretentious.primeDirichletPoly (mrS L₁ 0 k) f t *
        LargeSieve.dirichletPoly (Finset.Icc 1 (M0 k)) (b0k k) t := fun t ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [LargeSieve.dirichletPoly_eq_sum_cpow (fun m hm ↦
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1)),
      LargeSieve.dirichletPoly_eq_sum_cpow (fun m hm ↦ (Finset.mem_Icc.mp hm).1)]
    have hsub : Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k) =
        (Finset.Icc 1 (M0 k)).filter (fun m ↦ ⌊X⌋₊ / mrA L₁ 0 k < m) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩, h1⟩,
        fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [hsub, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [b0k]; split_ifs <;> simp
  have hE_eq : Set.Icc (-T) T \ mrBad f T L₁ 0 =
      {t ∈ Set.Icc (-T) T | ∀ k ∈ mrI L₁ 0,
        ‖Pretentious.primeDirichletPoly (mrS L₁ 0 k) f t‖ ≤ (mrA L₁ 0 k : ℝ) ^ (-mrAlpha 0)} := by
    ext t; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mrBad, not_and, not_exists, not_lt]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, h ht⟩, fun ⟨ht, h⟩ ↦ ⟨ht, fun _ ↦ h⟩⟩
  have hsv := Pretentious.integral_bilinear_primePoly_smallValues_le (mrI L₁ 0)
    (fun k ↦ Pretentious.primeDirichletPoly (mrS L₁ 0 k) f) M0 b0k
    (fun k ↦ (mrA L₁ 0 k : ℝ) ^ (-mrAlpha 0)) (fun k ↦ (mrA L₁ 0 k : ℝ) ^ (mrAlpha 0))
    (by linarith : (0 : ℝ) ≤ T)
    (fun k _ ↦ (continuous_primeDirichletPoly (mrS L₁ 0 k) f (fun p hp ↦
      (Finset.mem_filter.mp hp).2.one_lt.le)).measurable)
    (fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (by have := (mrA_bounds hL₁ 0 hk).2.2.2.2.1; omega)) _)
  rw [← hE_eq] at hsv
  have hinner_80 : ∀ k ∈ mrI L₁ 0,
      (2 * T + (M0 k : ℝ)) * ∑ m ∈ Finset.Icc 1 (M0 k), ‖b0k k m‖ ^ 2 ≤ 80 := fun k hk ↦ by
    have ha_pos : (0 : ℝ) < (mrA L₁ 0 k : ℝ) :=
      Nat.cast_pos.mpr (by have := (mrA_bounds hL₁ 0 hk).2.2.2.2.1; omega)
    have ha_le_exp : (mrA L₁ 0 k : ℝ) ≤ Real.exp L₁ := by
      calc (mrA L₁ 0 k : ℝ) ≤ (mrQ L₁ 0 : ℝ) := (mrA_bounds hL₁ 0 hk).2.1
        _ ≤ Real.exp (mrV L₁ 0) := mrQ_le_exp hL₁ 0
        _ = Real.exp L₁ := by rw [hv0]
    have h2T : 2 * T ≤ X / (mrA L₁ 0 k : ℝ) := by
      calc 2 * T ≤ 2 * (X / (2 * Real.exp L₁)) := by linarith
        _ = X / Real.exp L₁ := by ring
        _ ≤ X / (mrA L₁ 0 k : ℝ) := div_le_div_of_nonneg_left hX_pos.le ha_pos ha_le_exp
    have hM0_le : (M0 k : ℝ) ≤ 4 * X / (mrA L₁ 0 k : ℝ) := by
      calc (M0 k : ℝ) ≤ (⌊4 * X⌋₊ : ℝ) / (mrA L₁ 0 k : ℝ) := Nat.cast_div_le
        _ ≤ 4 * X / (mrA L₁ 0 k : ℝ) :=
            div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) ha_pos.le
    have hsum_b : ∑ m ∈ Finset.Icc 1 (M0 k), ‖b0k k m‖ ^ 2 ≤ 16 * (mrA L₁ 0 k : ℝ) / X := by
      have hsub : Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k) =
          (Finset.Icc 1 (M0 k)).filter (fun m ↦ ⌊X⌋₊ / mrA L₁ 0 k < m) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩, h1⟩,
          fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
      rw [show ∑ m ∈ Finset.Icc 1 (M0 k), ‖b0k k m‖ ^ 2 =
          ∑ m ∈ Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k), ‖b0 m‖ ^ 2 by
        rw [hsub, Finset.sum_filter]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [b0k]; split_ifs <;> simp]
      calc ∑ m ∈ Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k), ‖b0 m‖ ^ 2
          ≤ ∑ _m ∈ Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k), (4 * (mrA L₁ 0 k : ℝ) ^ 2 / X ^ 2) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_gt : ⌊X⌋₊ / mrA L₁ 0 k < m := (Finset.mem_Ioc.mp hm).1
            have hm1 : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hm_gt)
            have hma : X / 2 < (mrA L₁ 0 k : ℝ) * (m : ℝ) := by
              have h1 : ⌊X⌋₊ < mrA L₁ 0 k * m := by
                have := (Nat.div_lt_iff_lt_mul
                  (by have := (mrA_bounds hL₁ 0 hk).2.2.2.2.1; omega)).mp hm_gt
                linarith
              have h2 : X < (mrA L₁ 0 k : ℝ) * (m : ℝ) := by
                have := (Nat.floor_lt hX_pos.le).mp h1; push_cast at this; exact this
              linarith
            have hm_ge : X / (2 * (mrA L₁ 0 k : ℝ)) ≤ (m : ℝ) := by
              rw [div_le_iff₀ (by positivity)]; linarith
            have hb0_le : ‖b0 m‖ ≤ 1 / (m : ℝ) := by
              simp only [b0, hm1, ↓reduceIte, norm_div, Complex.norm_natCast]
              have h1 : ‖f m‖ / (((Pset0.filter (· ∣ m)).card + 1 : ℕ) : ℝ) ≤ 1 :=
                div_le_one_of_le₀ (le_trans (hf m) (by push_cast; linarith)) (by positivity)
              exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg m)
            calc ‖b0 m‖ ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb0_le 2
              _ ≤ (1 / (X / (2 * (mrA L₁ 0 k : ℝ)))) ^ 2 :=
                  pow_le_pow_left₀ (by positivity)
                    (one_div_le_one_div_of_le (by positivity) hm_ge) 2
              _ = 4 * (mrA L₁ 0 k : ℝ) ^ 2 / X ^ 2 := by
                  field_simp [hX_pos.ne', ha_pos.ne']; ring
        _ = ((Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k)).card : ℝ) *
              (4 * (mrA L₁ 0 k : ℝ) ^ 2 / X ^ 2) := by simp
        _ ≤ (4 * X / (mrA L₁ 0 k : ℝ)) * (4 * (mrA L₁ 0 k : ℝ) ^ 2 / X ^ 2) := by
            gcongr
            calc ((Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k)).card : ℝ) ≤ (M0 k : ℝ) := by
                  rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
              _ ≤ 4 * X / (mrA L₁ 0 k : ℝ) := hM0_le
        _ = 16 * (mrA L₁ 0 k : ℝ) / X := by field_simp [hX_pos.ne', ha_pos.ne']; ring
    have h5X : 2 * T + (M0 k : ℝ) ≤ 5 * X / (mrA L₁ 0 k : ℝ) := by
      have : X / (mrA L₁ 0 k : ℝ) + 4 * X / (mrA L₁ 0 k : ℝ) = 5 * X / (mrA L₁ 0 k : ℝ) := by ring
      linarith
    calc (2 * T + (M0 k : ℝ)) * ∑ m ∈ Finset.Icc 1 (M0 k), ‖b0k k m‖ ^ 2
        ≤ (5 * X / (mrA L₁ 0 k : ℝ)) * (16 * (mrA L₁ 0 k : ℝ) / X) :=
          mul_le_mul h5X hsum_b (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = 80 := by field_simp [hX_pos.ne', ha_pos.ne']; ring
  have hsum_neg : ∑ k ∈ mrI L₁ 0, ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0))⁻¹ ≤ L₁ ^ (-(2 : ℝ)) := by
    have hα0 : mrAlpha 0 = 3 / 200 := by norm_num [mrAlpha]
    have hterm : ∀ k ∈ mrI L₁ 0, ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0))⁻¹ ≤ L₁ ^ (-(4 : ℝ)) :=
      fun k hk ↦ by
        rw [← Real.rpow_neg (Nat.cast_nonneg _), hα0]
        have hP0 : Real.exp (mrU L₁ 0 / 2) ≤ (mrA L₁ 0 k : ℝ) := by
          have h1 := le_trans (mrP_ge_exp hL₁ 0) (mrA_bounds hL₁ 0 hk).1
          have h2 : Real.exp (mrU L₁ 0 / 2) ≤ Real.exp (mrU L₁ 0) / 2 := by
            have h3 : 2 ≤ Real.exp (mrU L₁ 0 / 2) := by
              linarith [Real.add_one_le_exp (mrU L₁ 0 / 2), mrU_ge hL₁ 0]
            have h4 : Real.exp (mrU L₁ 0) =
                Real.exp (mrU L₁ 0 / 2) * Real.exp (mrU L₁ 0 / 2) := by
              rw [← Real.exp_add]; ring_nf
            nlinarith [Real.exp_pos (mrU L₁ 0 / 2)]
          linarith
        have h1 : (mrA L₁ 0 k : ℝ) ^ (-(3 / 200 : ℝ)) ≤
            Real.exp (mrU L₁ 0 / 2) ^ (-(3 / 200 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hP0 (by norm_num)
        rw [← Real.exp_mul] at h1
        have h2 : 4 * Real.log L₁ ≤ (3 / 400 : ℝ) * mrU L₁ 0 := by
          have hu0 : mrU L₁ 0 = L₁ ^ (11 / 12 : ℝ) := by simp [mrU, mrE]
          rw [hu0]
          have h3 : 600 * Real.log L₁ ≤ L₁ ^ (11 / 12 : ℝ) := by
            have h4 : Real.log L₁ ≤ L₁ ^ (1 / 20 : ℝ) := by
              have := mrW_ge_log hL₁ 0; simpa [mrE] using this
            have h5 : (600 : ℝ) ≤ L₁ ^ (13 / 15 : ℝ) := by
              rw [Real.rpow_def_of_pos hL1_pos]
              have h6 : (130 : ℝ) ≤ Real.log L₁ * (13 / 15 : ℝ) := by linarith
              have h7 : (600 : ℝ) ≤ Real.exp 130 := by
                have := pow_div_factorial_le_exp (show (0 : ℝ) ≤ 130 by norm_num) 2
                simp only [Nat.factorial] at this; norm_num at this; linarith
              exact le_trans h7 (Real.exp_le_exp.mpr h6)
            calc 600 * Real.log L₁ ≤ L₁ ^ (13 / 15 : ℝ) * L₁ ^ (1 / 20 : ℝ) :=
                  mul_le_mul h5 h4 (by linarith) (by positivity)
              _ = L₁ ^ (11 / 12 : ℝ) := by rw [← Real.rpow_add hL1_pos]; norm_num
          linarith
        calc (mrA L₁ 0 k : ℝ) ^ (-(3 / 200 : ℝ))
            ≤ Real.exp (mrU L₁ 0 / 2 * -(3 / 200 : ℝ)) := h1
          _ ≤ Real.exp (-4 * Real.log L₁) := Real.exp_le_exp.mpr (by linarith)
          _ = L₁ ^ (-(4 : ℝ)) := by rw [Real.rpow_def_of_pos hL1_pos]; congr 1; ring
    have hcard0 : ((mrI L₁ 0).card : ℝ) ≤ L₁ ^ (2 : ℝ) := by
      have hW0 : (mrW L₁ 0 : ℝ) ≤ 2 * L₁ ^ (1 / 20 : ℝ) := by
        have := mrW_le hL₁ 0; simpa [mrE] using this
      calc ((mrI L₁ 0).card : ℝ) ≤ (mrW L₁ 0 : ℝ) * mrV L₁ 0 := mrI_card_le hL₁ 0
        _ = (mrW L₁ 0 : ℝ) * L₁ := by rw [hv0]
        _ ≤ (2 * L₁ ^ (1 / 20 : ℝ)) * L₁ := mul_le_mul_of_nonneg_right hW0 hL1_pos.le
        _ ≤ L₁ * L₁ := by
            have h2 : 2 * L₁ ^ (1 / 20 : ℝ) ≤ L₁ := by
              have h3 : (2 : ℝ) ≤ L₁ ^ (19 / 20 : ℝ) := by
                have h4 : (2 : ℝ) ≤ L₁ ^ (1 / 20 : ℝ) := by
                  have := mrW_ge_log hL₁ 0; simp [mrE] at this; linarith
                exact le_trans h4 (Real.rpow_le_rpow_of_exponent_le
                  (by linarith [Real.add_one_le_exp 160]) (by norm_num))
              calc 2 * L₁ ^ (1 / 20 : ℝ) ≤ L₁ ^ (19 / 20 : ℝ) * L₁ ^ (1 / 20 : ℝ) := by gcongr
                _ = L₁ ^ (1 : ℝ) := by rw [← Real.rpow_add hL1_pos]; norm_num
                _ = L₁ := Real.rpow_one L₁
            exact mul_le_mul_of_nonneg_right h2 hL1_pos.le
        _ = L₁ ^ (2 : ℝ) := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
    calc ∑ k ∈ mrI L₁ 0, ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0))⁻¹
        ≤ ∑ _k ∈ mrI L₁ 0, L₁ ^ (-(4 : ℝ)) := Finset.sum_le_sum hterm
      _ = ((mrI L₁ 0).card : ℝ) * L₁ ^ (-(4 : ℝ)) := by simp
      _ ≤ L₁ ^ (2 : ℝ) * L₁ ^ (-(4 : ℝ)) := by gcongr
      _ = L₁ ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hL1_pos]; norm_num
  have hsum_inner : ∑ k ∈ mrI L₁ 0,
      ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0)) * ((mrA L₁ 0 k : ℝ) ^ (-mrAlpha 0)) ^ 2 *
        (2 * T + (M0 k : ℝ)) * ∑ m ∈ Finset.Icc 1 (M0 k), ‖b0k k m‖ ^ 2 ≤
      80 * L₁ ^ (-(2 : ℝ)) := by
    calc _ ≤ ∑ k ∈ mrI L₁ 0, ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0))⁻¹ * 80 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have ha_pos : (0 : ℝ) < (mrA L₁ 0 k : ℝ) :=
            Nat.cast_pos.mpr (by have := (mrA_bounds hL₁ 0 hk).2.2.2.2.1; omega)
          have hsimpl : ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0)) *
              ((mrA L₁ 0 k : ℝ) ^ (-mrAlpha 0)) ^ 2 = ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0))⁻¹ := by
            rw [sq, ← mul_assoc, ← Real.rpow_add ha_pos, add_neg_cancel, Real.rpow_zero, one_mul,
              Real.rpow_neg ha_pos.le]
          rw [mul_assoc _ (2 * T + (M0 k : ℝ)), hsimpl]
          exact mul_le_mul_of_nonneg_left (hinner_80 k hk) (by positivity)
      _ = (∑ k ∈ mrI L₁ 0, ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0))⁻¹) * 80 := (Finset.sum_mul _ _ _).symm
      _ ≤ L₁ ^ (-(2 : ℝ)) * 80 := by gcongr
      _ = 80 * L₁ ^ (-(2 : ℝ)) := by ring
  have hbil_bd : (∫ t in Set.Icc (-T) T \ mrBad f T L₁ 0,
      ‖∑ k ∈ mrI L₁ 0, Pretentious.primeDirichletPoly (mrS L₁ 0 k) f t *
        LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (⌊4 * X⌋₊ / mrA L₁ 0 k))
          b0 t‖ ^ 2) ≤
      2500 / Real.log L₁ := by
    change (∫ t in Set.Icc (-T) T \ mrBad f T L₁ 0,
      ‖∑ k ∈ mrI L₁ 0, Pretentious.primeDirichletPoly (mrS L₁ 0 k) f t *
        LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / mrA L₁ 0 k) (M0 k)) b0 t‖ ^ 2) ≤ _
    simp_rw [hbil_eq]
    have hL4 : 16 * (80 * L₁ ^ (-(2 : ℝ))) * L₁ ^ (-(2 : ℝ)) ≤ 2500 / Real.log L₁ := by
      have h1 : L₁ ^ (-(2 : ℝ)) * L₁ ^ (-(2 : ℝ)) = L₁ ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_add hL1_pos]; norm_num
      have h2 : L₁ ^ (-(4 : ℝ)) ≤ 1 / Real.log L₁ := by
        rw [Real.rpow_neg hL1_pos.le, one_div, inv_le_inv₀ (by positivity) (by linarith)]
        have h3 : Real.log L₁ ≤ L₁ := by
          linarith [Real.add_one_le_exp (Real.log L₁), Real.exp_log hL1_pos]
        have hL1_ge1 : 1 ≤ L₁ := by linarith [Real.add_one_le_exp 160]
        calc Real.log L₁ ≤ L₁ := h3
          _ = L₁ ^ (1 : ℝ) := (Real.rpow_one L₁).symm
          _ ≤ L₁ ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by norm_num)
      calc 16 * (80 * L₁ ^ (-(2 : ℝ))) * L₁ ^ (-(2 : ℝ))
          = 1280 * (L₁ ^ (-(2 : ℝ)) * L₁ ^ (-(2 : ℝ))) := by ring
        _ = 1280 * L₁ ^ (-(4 : ℝ)) := by rw [h1]
        _ ≤ 1280 * (1 / Real.log L₁) := by gcongr
        _ ≤ 2500 / Real.log L₁ := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    calc (∫ t in Set.Icc (-T) T \ mrBad f T L₁ 0,
            ‖∑ k ∈ mrI L₁ 0, Pretentious.primeDirichletPoly (mrS L₁ 0 k) f t *
              LargeSieve.dirichletPoly (Finset.Icc 1 (M0 k)) (b0k k) t‖ ^ 2)
        ≤ (16 * ∑ k ∈ mrI L₁ 0, ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0))⁻¹) *
            ∑ k ∈ mrI L₁ 0,
              ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0)) * ((mrA L₁ 0 k : ℝ) ^ (-mrAlpha 0)) ^ 2 *
                (2 * T + (M0 k : ℝ)) * ∑ m ∈ Finset.Icc 1 (M0 k), ‖b0k k m‖ ^ 2 := hsv
      _ ≤ (16 * L₁ ^ (-(2 : ℝ))) * (80 * L₁ ^ (-(2 : ℝ))) := by
            have hnn2 : 0 ≤ ∑ k ∈ mrI L₁ 0,
                ((mrA L₁ 0 k : ℝ) ^ (mrAlpha 0)) * ((mrA L₁ 0 k : ℝ) ^ (-mrAlpha 0)) ^ 2 *
                  (2 * T + (M0 k : ℝ)) * ∑ m ∈ Finset.Icc 1 (M0 k), ‖b0k k m‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦
                mul_nonneg (mul_nonneg (by positivity) (by linarith))
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_neg (by norm_num)) hsum_inner hnn2
              (by positivity)
      _ = 16 * (80 * L₁ ^ (-(2 : ℝ))) * L₁ ^ (-(2 : ℝ)) := by ring
      _ ≤ 2500 / Real.log L₁ := hL4
  have hsum_bd : 4 * (2500 / Real.log L₁) + 60000 / Real.log L₁ = 70000 / Real.log L₁ := by ring
  exact le_trans hdec (by linarith [hbil_bd])

/-- Pairwise moment bound used inside `mr_T2_bound`. -/
private lemma mr_T2_pair_bound
    (f : ArithmeticFunction ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X T L₁ : ℝ} (j : ℕ)
    (hX : Real.exp (10 ^ 6 : ℝ) ≤ X) (hL₁ : Real.exp 160 ≤ L₁)
    (hT0 : 1 ≤ T) (hTX : T ≤ X)
    (hvX1 : mrV L₁ (j + 1) ≤ (1 / 100 : ℝ) * Real.log X)
    {w v_i : ℕ} (hw : w ∈ mrI L₁ (j + 1)) (hv : v_i ∈ mrI L₁ j) :
    let Pset1 := Pretentious.primesInRange (mrP L₁ (j + 1) : ℝ) (mrQ L₁ (j + 1) : ℝ)
    let b1 : ℕ → ℂ := fun m ↦
      if 1 ≤ m then (f m / (((Pset1.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) / (m : ℂ) else 0
    let rv : ℕ := ⌈Real.log (mrA L₁ (j + 1) w : ℝ) / Real.log (mrA L₁ j v_i : ℝ)⌉₊
    ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) *
      ((mrA L₁ j v_i : ℝ) ^ (2 * mrAlpha j * (rv : ℝ))) *
      (∫ t in Set.Icc (-T) T,
        ‖Pretentious.primeDirichletPoly (mrS L₁ j v_i) f t ^ rv *
          LargeSieve.dirichletPoly
            (Finset.Ioc (⌊X⌋₊ / mrA L₁ (j + 1) w) (⌊4 * X⌋₊ / mrA L₁ (j + 1) w)) b1 t‖ ^ 2) ≤
      1024 * L₁ ^ (-50 * mrE j) := by
  classical
  intro Pset1 b1 rv
  have hL1_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos 160) hL₁
  have hlogL₁_160 : 160 ≤ Real.log L₁ := mr_logL1_ge160 hL₁
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX_ge100 : 100 ≤ X := le_trans (by linarith [Real.add_one_le_exp (10 ^ 6 : ℝ)]) hX
  have hEj1 : mrE (j + 1) = (6 / 5 : ℝ) * mrE j := mrE_succ j
  have hL_10_big : (2000 : ℝ) * (4 : ℝ) ^ j ≤ L₁ ^ ((1 / 10 : ℝ) * mrE j) := by
    have h1 : (11 : ℝ) + 2 * (j : ℝ) ≤ (1 / 10 : ℝ) * mrE j * Real.log L₁ := by
      have hE_l := mrE_lin j; nlinarith [hlogL₁_160]
    have h2 : (2000 : ℝ) * (4 : ℝ) ^ j ≤ Real.exp ((11 : ℝ) + 2 * (j : ℝ)) := by
      rw [Real.exp_add, show Real.exp (2 * (j : ℝ)) = (Real.exp 2) ^ j by
        rw [← Real.exp_nat_mul]; ring_nf]
      have he11 : (2000 : ℝ) ≤ Real.exp 11 := by
        have := exp_ge_two_pow 11; norm_num at this ⊢; linarith
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have := exp_ge_two_pow 2; norm_num at this ⊢; linarith
      exact mul_le_mul he11 (pow_le_pow_left₀ (by norm_num) he2 j) (by positivity) (by positivity)
    rw [Real.rpow_def_of_pos hL1_pos, show Real.log L₁ * ((1 / 10 : ℝ) * mrE j) =
      (1 / 10 : ℝ) * mrE j * Real.log L₁ by ring]
    exact le_trans h2 (Real.exp_le_exp.mpr h1)
  have h4j_quad : 4 * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ≤ (2000 : ℝ) * (4 : ℝ) ^ j := by
    have hgen : ∀ n : ℕ, 4 * ((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) ≤
        (2000 : ℝ) * (4 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ n ih => push_cast at ih ⊢; rw [pow_succ (4 : ℝ) n]; nlinarith
    exact hgen j
  have hQ_le_rpowX1 : (mrQ L₁ (j + 1) : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
    calc (mrQ L₁ (j + 1) : ℝ) ≤ Real.exp (mrV L₁ (j + 1)) := mrQ_le_exp hL₁ (j + 1)
      _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log X) := Real.exp_le_exp.mpr hvX1
      _ = X ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring
  set R := mrA L₁ j v_i
  set aw := mrA L₁ (j + 1) w
  have hRv := mrA_bounds hL₁ j hv
  have hRw := mrA_bounds hL₁ (j + 1) hw
  have hlogR_lo : mrU L₁ j / 2 ≤ Real.log (R : ℝ) := by linarith [hRv.2.2.1, mrU_ge hL₁ j]
  have hlogR_hi : Real.log (R : ℝ) ≤ mrV L₁ j := hRv.2.2.2.1
  have hlogw_lo : mrU L₁ (j + 1) / 2 ≤ Real.log (aw : ℝ) := by
    linarith [hRw.2.2.1, mrU_ge hL₁ (j + 1)]
  have hlogw_hi : Real.log (aw : ℝ) ≤ mrV L₁ (j + 1) := hRw.2.2.2.1
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith [mrU_ge hL₁ j]
  have hlogw_pos : 0 < Real.log (aw : ℝ) := by linarith [mrU_ge hL₁ (j + 1)]
  have hratio_lo : (1 / 2 : ℝ) * L₁ ^ ((1 / 10 : ℝ) * mrE j) ≤
      Real.log (aw : ℝ) / Real.log (R : ℝ) := by
    have h1 : mrU L₁ (j + 1) / mrV L₁ j = L₁ ^ ((1 / 10 : ℝ) * mrE j) := by
      dsimp only [mrU, mrV]; rw [hEj1, ← Real.rpow_sub hL1_pos]; congr 1; ring
    rw [← h1, show (1 / 2 : ℝ) * (mrU L₁ (j + 1) / mrV L₁ j) =
      (mrU L₁ (j + 1) / 2) / mrV L₁ j by ring]
    exact div_le_div₀ (by linarith [mrU_ge hL₁ (j + 1)]) hlogw_lo hlogR_pos hlogR_hi
  have hL10_2000 : (2000 : ℝ) ≤ L₁ ^ ((1 / 10 : ℝ) * mrE j) :=
    le_trans (by have : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith) hL_10_big
  have hrv_ge100 : (100 : ℝ) ≤ (rv : ℝ) := by
    have h1 : Real.log (aw : ℝ) / Real.log (R : ℝ) ≤ (rv : ℝ) := Nat.le_ceil _
    linarith
  have hrv_ge1 : 1 ≤ rv := by exact_mod_cast (show (1 : ℝ) ≤ (rv : ℝ) by linarith)
  have hrv_le : (rv : ℝ) ≤ 4 * mrV L₁ (j + 1) / mrU L₁ j := by
    have h1 : (rv : ℝ) ≤ Real.log (aw : ℝ) / Real.log (R : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlogw_pos.le hlogR_pos.le)).le
    have h2 : Real.log (aw : ℝ) / Real.log (R : ℝ) ≤ 2 * mrV L₁ (j + 1) / mrU L₁ j := by
      rw [show 2 * mrV L₁ (j + 1) / mrU L₁ j = mrV L₁ (j + 1) / (mrU L₁ j / 2) by ring]
      exact div_le_div₀ (by linarith [mrV_ge_mrU hL₁ (j + 1), mrU_ge hL₁ (j + 1)]) hlogw_hi
        (by linarith [mrU_ge hL₁ j]) hlogR_lo
    have h3 : 1 ≤ Real.log (aw : ℝ) / Real.log (R : ℝ) := by linarith
    have h4 : 2 * (2 * mrV L₁ (j + 1) / mrU L₁ j) = 4 * mrV L₁ (j + 1) / mrU L₁ j := by ring
    linarith
  have hRr : (aw : ℝ) ≤ (R : ℝ) ^ rv := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
    have h1 : Real.log (aw : ℝ) ≤ Real.log (R : ℝ) * (rv : ℝ) := by
      have := (div_le_iff₀ hlogR_pos).mp (Nat.le_ceil (Real.log (aw : ℝ) / Real.log (R : ℝ)))
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (Nat.cast_pos.mpr (by omega))] at h2
  have h4aw_le_X : 4 * (aw : ℝ) ≤ X := by
    have h1 : (aw : ℝ) ≤ X ^ (1 / 100 : ℝ) := le_trans hRw.2.1 hQ_le_rpowX1
    have h2 : X ^ (1 / 100 : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : 4 * X ^ (1 / 2 : ℝ) ≤ X := by
      have : (4 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        have := Real.rpow_le_rpow (by norm_num) hX_ge100 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        have h10 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
          rw [show (100 : ℝ) = 10 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hmul := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hX_pos.le (1 / 2 : ℝ))
      rw [← Real.rpow_add hX_pos] at hmul; norm_num at hmul; exact hmul
    linarith
  have hfactA : ((aw : ℝ) ^ (-2 * mrAlpha (j + 1))) *
      ((R : ℝ) ^ (2 * mrAlpha j * (rv : ℝ))) ≤ 1 := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega)),
      Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega)), ← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    have hrv_lt : (rv : ℝ) * Real.log (R : ℝ) ≤ Real.log (aw : ℝ) + Real.log (R : ℝ) := by
      have h1 : (rv : ℝ) ≤ Real.log (aw : ℝ) / Real.log (R : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg hlogw_pos.le hlogR_pos.le)).le
      have := mul_le_mul_of_nonneg_right h1 hlogR_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hlogR_pos.ne', one_mul] at this
    have hα_pos : 0 ≤ mrAlpha j := by
      dsimp only [mrAlpha]
      have : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
      have : 1 / (100 * ((j + 2 : ℕ) : ℝ)) ≤ 1 / 200 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hα_le : mrAlpha j ≤ 1 / 50 := by
      dsimp only [mrAlpha]
      linarith [show (0 : ℝ) ≤ 1 / (100 * ((j + 2 : ℕ) : ℝ)) by positivity]
    have hα_diff : mrAlpha (j + 1) - mrAlpha j =
        1 / (100 * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) := by
      dsimp only [mrAlpha]; push_cast; field_simp; ring
    have hbeat : mrAlpha j * Real.log (R : ℝ) ≤
        (mrAlpha (j + 1) - mrAlpha j) * Real.log (aw : ℝ) := by
      have hq : 2 * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ≤
          Real.log (aw : ℝ) / Real.log (R : ℝ) := by linarith
      have hq' := (le_div_iff₀ hlogR_pos).mp hq
      rw [hα_diff]
      have hden : (0 : ℝ) < 100 * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) := by positivity
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hden]
      calc mrAlpha j * Real.log (R : ℝ) * (100 * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ))
          ≤ (1 / 50 : ℝ) * Real.log (R : ℝ) * (100 * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le hlogR_pos.le) hden.le
        _ = 2 * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) * Real.log (R : ℝ) := by ring
        _ ≤ Real.log (aw : ℝ) := hq'
    have hmul_rv : 2 * mrAlpha j * ((rv : ℝ) * Real.log (R : ℝ)) ≤
        2 * mrAlpha j * (Real.log (aw : ℝ) + Real.log (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hrv_lt (by linarith)
    have hrew : Real.log (aw : ℝ) * (-2 * mrAlpha (j + 1)) +
        Real.log (R : ℝ) * (2 * mrAlpha j * (rv : ℝ)) =
        2 * mrAlpha j * ((rv : ℝ) * Real.log (R : ℝ)) -
          2 * mrAlpha (j + 1) * Real.log (aw : ℝ) := by ring
    rw [hrew]; linarith
  have hs_le : ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ) ≤ 62 / mrU L₁ j := by
    have hsub : mrS L₁ j v_i ⊆ Finset.Ioc R (2 * R) := fun p hp ↦ by
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨h.1, le_trans h.2 hRv.2.2.2.2.2.2⟩
    have h1 := sum_inv_primes_Ioc_two_mul_le (by omega)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) hsub
    calc ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ) ≤ 31 / Real.log (R : ℝ) := h1
      _ ≤ 31 / (mrU L₁ j / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith [mrU_ge hL₁ j]) hlogR_lo
      _ = 62 / mrU L₁ j := by ring
  have hint_pair := integral_pow_mul_Ioc_div_sq_le (mrS L₁ j v_i) f R rv aw b1
    (by omega) hrv_ge1 (by omega) hX_ge100 (by linarith) hTX h4aw_le_X hRr
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    (fun p hp ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1,
      le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 hRv.2.2.2.2.2.2⟩)
    (fun p _ ↦ hf p)
    (fun m hm ↦ by
      simp only [b1, hm, ↓reduceIte, norm_div, Complex.norm_natCast]
      have : ‖f m‖ / (((Pset1.filter (· ∣ m)).card + 1 : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (le_trans (hf m) (by push_cast; linarith)) (by positivity)
      exact div_le_div_of_nonneg_right this (Nat.cast_nonneg m))
  have hbase_le : 2 * ((rv : ℝ) + ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) *
      (∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) ≤ L₁ ^ (-(1 / 2 : ℝ) * mrE j) := by
    have hs_le1 : ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ) ≤ 1 :=
      le_trans hs_le ((div_le_one (by linarith [mrU_ge hL₁ j])).mpr (by linarith [mrU_ge hL₁ j]))
    have hsum_le : (rv : ℝ) + ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ) ≤ 2 * (rv : ℝ) := by linarith
    have hvu2 : mrV L₁ (j + 1) / (mrU L₁ j) ^ 2 = L₁ ^ (-(19 / 30 : ℝ) * mrE j) := by
      dsimp only [mrV, mrU]
      rw [hEj1, ← Real.rpow_natCast (L₁ ^ _), ← Real.rpow_mul hL1_pos.le,
        ← Real.rpow_sub hL1_pos]
      congr 1; ring
    have hL1_ge1 : 1 ≤ L₁ := by linarith [Real.add_one_le_exp 160]
    have hU_nn : 0 ≤ mrU L₁ j := by linarith [mrU_ge hL₁ j]
    calc 2 * ((rv : ℝ) + ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) *
          (∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ))
        ≤ 2 * (2 * (rv : ℝ)) * (62 / mrU L₁ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hs_le
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 248 * (rv : ℝ) / mrU L₁ j := by ring
      _ ≤ 248 * (4 * mrV L₁ (j + 1) / mrU L₁ j) / mrU L₁ j :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrv_le (by norm_num)) hU_nn
      _ = 992 * (mrV L₁ (j + 1) / (mrU L₁ j) ^ 2) := by ring
      _ = 992 * L₁ ^ (-(19 / 30 : ℝ) * mrE j) := by rw [hvu2]
      _ ≤ L₁ ^ ((1 / 10 : ℝ) * mrE j) * L₁ ^ (-(19 / 30 : ℝ) * mrE j) := by
          have : (992 : ℝ) ≤ L₁ ^ ((1 / 10 : ℝ) * mrE j) := by linarith
          gcongr
      _ = L₁ ^ (-(16 / 30 : ℝ) * mrE j) := by rw [← Real.rpow_add hL1_pos]; congr 1; ring
      _ ≤ L₁ ^ (-(1 / 2 : ℝ) * mrE j) :=
          Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by linarith [mrE_ge1 j])
  have hpow_le : (2 : ℝ) ^ rv * ((rv : ℝ) + ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) ^ rv *
      (∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) ^ rv ≤ L₁ ^ (-50 * mrE j) := by
    rw [← mul_pow, ← mul_pow]
    have hnn : 0 ≤ 2 * ((rv : ℝ) + ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) *
        (∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) := by
      have : 0 ≤ ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      positivity
    have h100_le : 100 ≤ rv := by exact_mod_cast hrv_ge100
    have hbase_le1 : L₁ ^ (-(1 / 2 : ℝ) * mrE j) ≤ 1 := by
      rw [Real.rpow_def_of_pos hL1_pos]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Real.log_nonneg (by linarith [Real.add_one_le_exp 160])) (by linarith [mrE_ge1 j]))
    calc (2 * ((rv : ℝ) + ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) *
          (∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ))) ^ rv
        ≤ (L₁ ^ (-(1 / 2 : ℝ) * mrE j)) ^ rv := pow_le_pow_left₀ hnn hbase_le rv
      _ ≤ (L₁ ^ (-(1 / 2 : ℝ) * mrE j)) ^ 100 :=
          pow_le_pow_of_le_one (by positivity) hbase_le1 h100_le
      _ = L₁ ^ (-50 * mrE j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL1_pos.le]; congr 1; norm_num; ring
  have h1024 : (∫ t in Set.Icc (-T) T,
        ‖Pretentious.primeDirichletPoly (mrS L₁ j v_i) f t ^ rv *
          LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / aw) (⌊4 * X⌋₊ / aw)) b1 t‖ ^ 2) ≤
      1024 * L₁ ^ (-50 * mrE j) := by
    calc _ ≤ 1024 * ((2 : ℝ) ^ rv * ((rv : ℝ) + ∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) ^ rv *
          (∑ p ∈ mrS L₁ j v_i, (1 : ℝ) / (p : ℝ)) ^ rv) := by convert hint_pair using 1; ring
      _ ≤ 1024 * L₁ ^ (-50 * mrE j) := by gcongr
  calc ((aw : ℝ) ^ (-2 * mrAlpha (j + 1))) * ((R : ℝ) ^ (2 * mrAlpha j * (rv : ℝ))) *
        (∫ t in Set.Icc (-T) T,
          ‖Pretentious.primeDirichletPoly (mrS L₁ j v_i) f t ^ rv *
            LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / aw) (⌊4 * X⌋₊ / aw)) b1 t‖ ^ 2)
      ≤ 1 * (1024 * L₁ ^ (-50 * mrE j)) :=
        mul_le_mul hfactA h1024
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) zero_le_one
    _ = 1024 * L₁ ^ (-50 * mrE j) := one_mul _

/-- Step-`j` (`𝒯₂,ⱼ`) mean-square bound on `mrBad f T L₁ j \ mrBad f T L₁ (j + 1)`. -/
lemma mr_T2_bound
    (f : ArithmeticFunction ℂ) (hf_cm : f.IsCompletelyMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) {X T L₁ : ℝ} (j : ℕ)
    (hX : Real.exp (10 ^ 6 : ℝ) ≤ X) (hL₁ : Real.exp 160 ≤ L₁)
    (hT0 : 1 ≤ T) (hTX : T ≤ X)
    (hvX1 : mrV L₁ (j + 1) ≤ (1 / 100 : ℝ) * Real.log X) :
    (∫ t in mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
        ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
      65000 / (mrE (j + 1) * Real.log L₁) := by
  classical
  have hL1_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos 160) hL₁
  have hL1_ge1 : 1 ≤ L₁ := by linarith [Real.add_one_le_exp 160]
  have hlogL₁_160 : 160 ≤ Real.log L₁ := mr_logL1_ge160 hL₁
  have hEj1 : mrE (j + 1) = (6 / 5 : ℝ) * mrE j := mrE_succ j
  have hdec := mr_error_bound f hf_cm hf (j + 1) hX hL₁ hT0 hTX hvX1
    (mrBad f T L₁ j \ mrBad f T L₁ (j + 1))
    ((mr_bad_meas f T L₁ j).diff (mr_bad_meas f T L₁ (j + 1)))
    (Set.sdiff_subset.trans fun _ ht ↦ ht.1)
  set Pset1 := Pretentious.primesInRange (mrP L₁ (j + 1) : ℝ) (mrQ L₁ (j + 1) : ℝ)
  set b1 : ℕ → ℂ := fun m ↦
    if 1 ≤ m then (f m / (((Pset1.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) / (m : ℂ) else 0
  set M_poly : ℕ → ℝ → ℂ := fun w t ↦
    LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / mrA L₁ (j + 1) w) (⌊4 * X⌋₊ / mrA L₁ (j + 1) w))
      b1 t
  set r_fn : ℕ → ℕ → ℕ := fun v_i w_i ↦
    ⌈Real.log (mrA L₁ (j + 1) w_i : ℝ) / Real.log (mrA L₁ j v_i : ℝ)⌉₊
  have hbil_T2 : (∫ t in mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
        ‖∑ w ∈ mrI L₁ (j + 1),
          Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖ ^ 2) ≤
      1024 / (mrE (j + 1) * Real.log L₁) := by
    set F_pw : ℝ → ℝ := fun t ↦
      ((mrI L₁ (j + 1)).card : ℝ) * ∑ w ∈ mrI L₁ (j + 1), ∑ v_i ∈ mrI L₁ j,
        ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) *
          ((mrA L₁ j v_i : ℝ) ^ (2 * mrAlpha j * (r_fn v_i w : ℝ))) *
          ‖Pretentious.primeDirichletPoly (mrS L₁ j v_i) f t ^ (r_fn v_i w) * M_poly w t‖ ^ 2
    have hpw : ∀ t ∈ mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
        ‖∑ w ∈ mrI L₁ (j + 1),
          Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖ ^ 2 ≤
          F_pw t := fun t ht ↦ by
      obtain ⟨ht_bad, ht_nbad⟩ := ht
      have hsmall : ∀ w ∈ mrI L₁ (j + 1),
          ‖Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t‖ ≤
            (mrA L₁ (j + 1) w : ℝ) ^ (-mrAlpha (j + 1)) :=
        fun w hw ↦ by
          by_contra hgt; push Not at hgt
          exact ht_nbad ⟨ht_bad.1, w, hw, hgt⟩
      obtain ⟨v₀, hv₀, hbig⟩ := ht_bad.2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (mrI L₁ (j + 1)) (fun _ ↦ (1 : ℝ))
        (fun w ↦ ‖Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have h1 : ‖∑ w ∈ mrI L₁ (j + 1),
            Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖ ^ 2 ≤
          ((mrI L₁ (j + 1)).card : ℝ) * ∑ w ∈ mrI L₁ (j + 1),
            ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) * ‖M_poly w t‖ ^ 2 := by
        calc _ ≤ (∑ w ∈ mrI L₁ (j + 1),
              ‖Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ ((mrI L₁ (j + 1)).card : ℝ) * ∑ w ∈ mrI L₁ (j + 1),
              ‖Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖ ^ 2 := hcs
          _ ≤ ((mrI L₁ (j + 1)).card : ℝ) * ∑ w ∈ mrI L₁ (j + 1),
              ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) * ‖M_poly w t‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw ↦ ?_)
                (Nat.cast_nonneg _)
              rw [norm_mul, mul_pow]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              calc ‖Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t‖ ^ 2
                  ≤ ((mrA L₁ (j + 1) w : ℝ) ^ (-mrAlpha (j + 1))) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) (hsmall w hw) 2
                _ = (mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1)) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
      refine le_trans h1 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_)
        (Nat.cast_nonneg _))
      have hmul_ge1 : 1 ≤ ((mrA L₁ j v₀ : ℝ) ^ (2 * mrAlpha j * (r_fn v₀ w : ℝ))) *
          ‖Pretentious.primeDirichletPoly (mrS L₁ j v₀) f t ^ (r_fn v₀ w)‖ ^ 2 := by
        have ha_pos : (0 : ℝ) < (mrA L₁ j v₀ : ℝ) :=
          Nat.cast_pos.mpr (by have := (mrA_bounds hL₁ j hv₀).2.2.2.2.1; omega)
        have hbase : 1 ≤ (mrA L₁ j v₀ : ℝ) ^ (mrAlpha j) *
            ‖Pretentious.primeDirichletPoly (mrS L₁ j v₀) f t‖ := by
          have := mul_le_mul_of_nonneg_left hbig.le (Real.rpow_pos_of_pos ha_pos (mrAlpha j)).le
          rwa [← Real.rpow_add ha_pos, add_neg_cancel, Real.rpow_zero] at this
        have hpow := pow_le_pow_left₀ zero_le_one hbase (2 * r_fn v₀ w)
        rw [one_pow, mul_pow, ← Real.rpow_natCast ((mrA L₁ j v₀ : ℝ) ^ _),
          ← Real.rpow_mul ha_pos.le] at hpow
        rw [norm_pow, ← pow_mul, mul_comm (r_fn v₀ w) 2]
        convert hpow using 3; push_cast; ring
      have hsingle : ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) * ‖M_poly w t‖ ^ 2 ≤
          ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) *
            ((mrA L₁ j v₀ : ℝ) ^ (2 * mrAlpha j * (r_fn v₀ w : ℝ))) *
            ‖Pretentious.primeDirichletPoly (mrS L₁ j v₀) f t ^ (r_fn v₀ w) * M_poly w t‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        have : ‖M_poly w t‖ ^ 2 ≤ ((mrA L₁ j v₀ : ℝ) ^ (2 * mrAlpha j * (r_fn v₀ w : ℝ))) *
            ‖Pretentious.primeDirichletPoly (mrS L₁ j v₀) f t ^ (r_fn v₀ w)‖ ^ 2 *
              ‖M_poly w t‖ ^ 2 := by nlinarith [sq_nonneg ‖M_poly w t‖]
        have hnn : 0 ≤ (mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1)) := by positivity
        calc _ ≤ ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) *
              (((mrA L₁ j v₀ : ℝ) ^ (2 * mrAlpha j * (r_fn v₀ w : ℝ))) *
                ‖Pretentious.primeDirichletPoly (mrS L₁ j v₀) f t ^ (r_fn v₀ w)‖ ^ 2 *
                ‖M_poly w t‖ ^ 2) := mul_le_mul_of_nonneg_left this hnn
          _ = _ := by ring
      exact le_trans hsingle (Finset.single_le_sum (f := fun v_i ↦
        ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) *
          ((mrA L₁ j v_i : ℝ) ^ (2 * mrAlpha j * (r_fn v_i w : ℝ))) *
          ‖Pretentious.primeDirichletPoly (mrS L₁ j v_i) f t ^ (r_fn v_i w) * M_poly w t‖ ^ 2)
        (fun _ _ ↦ by positivity) hv₀)
    have hcont_lhs : Continuous fun t ↦
        ‖∑ w ∈ mrI L₁ (j + 1),
          Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖ ^ 2 :=
      ((continuous_finsetSum (mrI L₁ (j + 1)) fun w _ ↦
        (continuous_primeDirichletPoly (mrS L₁ (j + 1) w) f
          (fun p hp ↦ (Finset.mem_filter.mp hp).2.one_lt.le)).mul
          (LargeSieve.continuous_dirichletPoly _ _)).norm).pow 2
    have hcont_term : ∀ w ∈ mrI L₁ (j + 1), ∀ v_i ∈ mrI L₁ j,
        Continuous fun t ↦
          ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) *
            ((mrA L₁ j v_i : ℝ) ^ (2 * mrAlpha j * (r_fn v_i w : ℝ))) *
            ‖Pretentious.primeDirichletPoly (mrS L₁ j v_i) f t ^ (r_fn v_i w) * M_poly w t‖ ^ 2 :=
      fun w _ v_i _ ↦ continuous_const.mul
        ((((continuous_primeDirichletPoly (mrS L₁ j v_i) f
          (fun p hp ↦ (Finset.mem_filter.mp hp).2.one_lt.le)).pow _).mul
          (LargeSieve.continuous_dirichletPoly _ _)).norm.pow 2)
    have hcont_F : Continuous F_pw := continuous_const.mul
      (continuous_finsetSum (mrI L₁ (j + 1)) fun w hw ↦
        continuous_finsetSum (mrI L₁ j) fun v_i hv ↦ hcont_term w hw v_i hv)
    have hsub_B : mrBad f T L₁ j \ mrBad f T L₁ (j + 1) ⊆ Set.Icc (-T) T :=
      Set.sdiff_subset.trans fun _ ht ↦ ht.1
    have hint_step : (∫ t in mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
          ‖∑ w ∈ mrI L₁ (j + 1),
            Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖ ^ 2) ≤
        ∫ t in Set.Icc (-T) T, F_pw t :=
      le_trans (setIntegral_mono_on
          ((hcont_lhs.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub_B)
          ((hcont_F.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub_B)
          ((mr_bad_meas f T L₁ j).diff (mr_bad_meas f T L₁ (j + 1))) hpw)
        (setIntegral_mono_set (hcont_F.continuousOn.integrableOn_compact isCompact_Icc)
          (Filter.Eventually.of_forall fun t ↦
            mul_nonneg (Nat.cast_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
          (Filter.Eventually.of_forall hsub_B))
    have hint_F_eq : (∫ t in Set.Icc (-T) T, F_pw t) =
        ((mrI L₁ (j + 1)).card : ℝ) * ∑ w ∈ mrI L₁ (j + 1), ∑ v_i ∈ mrI L₁ j,
          ((mrA L₁ (j + 1) w : ℝ) ^ (-2 * mrAlpha (j + 1))) *
            ((mrA L₁ j v_i : ℝ) ^ (2 * mrAlpha j * (r_fn v_i w : ℝ))) *
            (∫ t in Set.Icc (-T) T,
              ‖Pretentious.primeDirichletPoly (mrS L₁ j v_i) f t ^ (r_fn v_i w) *
                M_poly w t‖ ^ 2) := by
      dsimp only [F_pw]
      rw [integral_const_mul, integral_finsetSum (mrI L₁ (j + 1)) (fun w hw ↦
        (continuous_finsetSum (mrI L₁ j) fun v_i hv ↦
          hcont_term w hw v_i hv).continuousOn.integrableOn_compact isCompact_Icc)]
      congr 1
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [integral_finsetSum (mrI L₁ j) (fun v_i hv ↦
        (hcont_term w hw v_i hv).continuousOn.integrableOn_compact isCompact_Icc)]
      refine Finset.sum_congr rfl fun v_i _ ↦ integral_const_mul _ _
    have hcard_bd : ∀ m : ℕ, ((mrI L₁ m).card : ℝ) ≤ L₁ ^ (2 * mrE m) := fun m ↦ by
      have hV_nn : 0 ≤ mrV L₁ m := by dsimp only [mrV]; positivity
      calc ((mrI L₁ m).card : ℝ) ≤ (mrW L₁ m : ℝ) * mrV L₁ m := mrI_card_le hL₁ m
        _ ≤ (2 * L₁ ^ ((1 / 20 : ℝ) * mrE m)) * L₁ ^ (mrE m) :=
            mul_le_mul_of_nonneg_right (mrW_le hL₁ m) hV_nn
        _ ≤ L₁ ^ ((19 / 20 : ℝ) * mrE m) * L₁ ^ ((1 / 20 : ℝ) * mrE m) * L₁ ^ (mrE m) := by
            have h2 : (2 : ℝ) ≤ L₁ ^ ((19 / 20 : ℝ) * mrE m) := by
              calc (2 : ℝ) ≤ L₁ ^ ((1 / 20 : ℝ) * mrE m) := by
                    nlinarith [mrW_ge_log hL₁ m, mrE_ge1 m]
                _ ≤ L₁ ^ ((19 / 20 : ℝ) * mrE m) :=
                    Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by linarith [mrE_ge1 m])
            nlinarith [show (0 : ℝ) ≤ L₁ ^ ((1 / 20 : ℝ) * mrE m) * L₁ ^ (mrE m) by positivity]
        _ = L₁ ^ (2 * mrE m) := by
            rw [← Real.rpow_add hL1_pos, ← Real.rpow_add hL1_pos]; congr 1; ring
    have hmult : ((mrI L₁ (j + 1)).card : ℝ) * ((mrI L₁ (j + 1)).card : ℝ) *
        ((mrI L₁ j).card : ℝ) * (1024 * L₁ ^ (-50 * mrE j)) ≤
        1024 / (mrE (j + 1) * Real.log L₁) := by
      have h1 : ((mrI L₁ (j + 1)).card : ℝ) * ((mrI L₁ (j + 1)).card : ℝ) *
          ((mrI L₁ j).card : ℝ) ≤ L₁ ^ (8 * mrE j) := by
        calc _ ≤ L₁ ^ (2 * mrE (j + 1)) * L₁ ^ (2 * mrE (j + 1)) * L₁ ^ (2 * mrE j) :=
              mul_le_mul (mul_le_mul (hcard_bd (j + 1)) (hcard_bd (j + 1)) (Nat.cast_nonneg _)
                (by positivity)) (hcard_bd j) (Nat.cast_nonneg _) (by positivity)
          _ = L₁ ^ ((34 / 5 : ℝ) * mrE j) := by
              rw [← Real.rpow_add hL1_pos, ← Real.rpow_add hL1_pos, hEj1]; congr 1; ring
          _ ≤ L₁ ^ (8 * mrE j) :=
              Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by linarith [mrE_ge1 j])
      have hEm_pos : 0 < mrE (j + 1) * Real.log L₁ := by
        have := mrE_ge1 (j + 1); positivity
      have h2 : L₁ ^ (8 * mrE j) * L₁ ^ (-50 * mrE j) ≤ 1 / (mrE (j + 1) * Real.log L₁) := by
        rw [← Real.rpow_add hL1_pos, show 8 * mrE j + -50 * mrE j = -(42 * mrE j) by ring,
          Real.rpow_neg hL1_pos.le, one_div, inv_le_inv₀ (by positivity) hEm_pos]
        calc mrE (j + 1) * Real.log L₁ ≤ L₁ ^ ((1 / 20 : ℝ) * mrE (j + 1)) :=
              mrW_ge_log hL₁ (j + 1)
          _ ≤ L₁ ^ (42 * mrE j) :=
              Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by rw [hEj1]; linarith [mrE_ge1 j])
      calc ((mrI L₁ (j + 1)).card : ℝ) * ((mrI L₁ (j + 1)).card : ℝ) * ((mrI L₁ j).card : ℝ) *
            (1024 * L₁ ^ (-50 * mrE j))
          ≤ L₁ ^ (8 * mrE j) * (1024 * L₁ ^ (-50 * mrE j)) := by gcongr
        _ = 1024 * (L₁ ^ (8 * mrE j) * L₁ ^ (-50 * mrE j)) := by ring
        _ ≤ 1024 * (1 / (mrE (j + 1) * Real.log L₁)) := by gcongr
        _ = 1024 / (mrE (j + 1) * Real.log L₁) := by ring
    calc (∫ t in mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
            ‖∑ w ∈ mrI L₁ (j + 1),
              Pretentious.primeDirichletPoly (mrS L₁ (j + 1) w) f t * M_poly w t‖ ^ 2)
        ≤ ((mrI L₁ (j + 1)).card : ℝ) * ∑ w ∈ mrI L₁ (j + 1), ∑ v_i ∈ mrI L₁ j,
            (1024 * L₁ ^ (-50 * mrE j)) := by
          refine le_trans hint_step ?_
          rw [hint_F_eq]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun v_i hv ↦
              mr_T2_pair_bound f hf j hX hL₁ hT0 hTX hvX1 hw hv)
            (Nat.cast_nonneg _)
      _ = ((mrI L₁ (j + 1)).card : ℝ) * ((mrI L₁ (j + 1)).card : ℝ) * ((mrI L₁ j).card : ℝ) *
            (1024 * L₁ ^ (-50 * mrE j)) := by simp [mul_assoc]
      _ ≤ 1024 / (mrE (j + 1) * Real.log L₁) := hmult
  have hEm_pos : 0 < mrE (j + 1) * Real.log L₁ := by have := mrE_ge1 (j + 1); positivity
  have hsum_bd : 4 * (1024 / (mrE (j + 1) * Real.log L₁)) + 60000 / (mrE (j + 1) * Real.log L₁) ≤
      65000 / (mrE (j + 1) * Real.log L₁) := by
    rw [show 4 * (1024 / (mrE (j + 1) * Real.log L₁)) + 60000 / (mrE (j + 1) * Real.log L₁) =
        64096 / (mrE (j + 1) * Real.log L₁) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hEm_pos.le
  exact le_trans hdec (by linarith [hbil_T2])

end

end

end PaperLib.Pretentious
