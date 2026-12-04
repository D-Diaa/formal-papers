module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentMomentBounds
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentParamPoly

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Parameter Closure for the Laurent–Mignotte–Nesterenko Two-Logarithm Bound

This module proves `LaurentMoment.lmn_param_contradiction`, establishing the strict numerical
inequality that closes the product-formula contradiction across all three regimes of the
interpolation determinant parameters.
-/

public section

namespace LaurentMoment

private theorem log6_gt : (1791759 : ℝ) / 1000000 < Real.log 6 := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private theorem log6_lt : Real.log 6 < (1791760 : ℝ) / 1000000 := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

private theorem log_ub_via_pow23 {x : ℝ} (hx : 0 < x) (a b : ℤ) :
    Real.log x ≤ (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 +
      x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b) - 1 := by
  have hr : 0 < (2 : ℝ) ^ a * (3 : ℝ) ^ b := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hr)
  rw [Real.log_div hx.ne' hr.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow] at h
  linarith

private theorem keff_log6_lb {H A N_r sum_k : ℝ} (hN_pos : 0 < N_r) (hsk_nn : 0 ≤ sum_k) :
    ((1791759 / 1000000 : ℝ) / 4 * N_r ^ 2 +
        (24277 / 1000 : ℝ) / 2 * (H ^ 2 * A) * N_r -
        82234 / 1000 * (H ^ 2 * A) ^ 2) -
      (1791760 / 1000000 : ℝ) * (N_r / 2 + sum_k) ≤
    (((1 + 2 * (24277 / 1000 * H ^ 2 * A / (N_r * Real.log 6)) -
        (24277 / 1000 * H ^ 2 * A / (N_r * Real.log 6)) ^ 2) / 4 * N_r ^ 2 -
      N_r / 2) - sum_k) * Real.log 6 := by
  set c : ℝ := 24277 / 1000 * H ^ 2 * A / (N_r * Real.log 6)
  have hlog6_lo := log6_gt
  have hlog6_hi := log6_lt
  have hlog6_pos : 0 < Real.log 6 := by linarith
  have hmain : (1 + 2 * c - c ^ 2) / 4 * N_r ^ 2 * Real.log 6 =
      Real.log 6 / 4 * N_r ^ 2 + (24277 / 1000 : ℝ) / 2 * (H ^ 2 * A) * N_r -
        (24277 / 1000 * (H ^ 2 * A)) ^ 2 / (4 * Real.log 6) := by
    simp only [c]; field_simp; ring
  have hterm1 : (1791759 / 1000000 : ℝ) / 4 * N_r ^ 2 ≤ Real.log 6 / 4 * N_r ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg N_r)
  have hterm2 : (24277 / 1000 * (H ^ 2 * A)) ^ 2 / (4 * Real.log 6) ≤
      82234 / 1000 * (H ^ 2 * A) ^ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < 4 * Real.log 6)]
    have h1 : (24277 / 1000 : ℝ) ^ 2 ≤ 82234 / 1000 * (4 * Real.log 6) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (H ^ 2 * A))
    have h3 : (24277 / 1000 * (H ^ 2 * A)) ^ 2 = (24277 / 1000 : ℝ) ^ 2 * (H ^ 2 * A) ^ 2 := by
      ring
    have h4 : 82234 / 1000 * (H ^ 2 * A) ^ 2 * (4 * Real.log 6) =
        82234 / 1000 * (4 * Real.log 6) * (H ^ 2 * A) ^ 2 := by ring
    linarith only [h2, h3, h4]
  have hterm3 : (N_r / 2 + sum_k) * Real.log 6 ≤ (1791760 / 1000000 : ℝ) * (N_r / 2 + sum_k) := by
    have hnn : 0 ≤ N_r / 2 + sum_k := by linarith
    have := mul_le_mul_of_nonneg_right hlog6_hi.le hnn
    linarith only [this]
  have hKeff_exp : (((1 + 2 * c - c ^ 2) / 4 * N_r ^ 2 - N_r / 2) - sum_k) * Real.log 6 =
      (1 + 2 * c - c ^ 2) / 4 * N_r ^ 2 * Real.log 6 -
        (N_r / 2 + sum_k) * Real.log 6 := by ring
  linarith only [hKeff_exp, hmain, hterm1, hterm2, hterm3]

private theorem keff_log6_S4_lb {H A N_r sum_k Q m h e : ℝ}
    (hH_pos : 0 < H) (hA_ge : 1 ≤ A) (hN_pos : 0 < N_r) (hsk_nn : 0 ≤ sum_k)
    (hQ_nn : 0 ≤ Q) (hm_nn : 0 ≤ m) (hh_eq : h = 1 / H)
    (hQm_nn : 0 ≤ Q * m ^ 2 + e * m * h)
    (hN_lo : (Q * m ^ 2 + e * m * h) * (H ^ 2 * A) ≤ N_r)
    (hN_hi : N_r ≤ (Q * m ^ 2 + 2 * m * h + h ^ 2) * (H ^ 2 * A))
    (hsk_hi : sum_k ≤
      (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * (H ^ 3 * A ^ 2)) :
    (((1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + e * m * h) ^ 2 +
        (24277 / 1000 : ℝ) / 2 * (Q * m ^ 2 + e * m * h) - 82234 / 1000) -
      (1791760 / 1000000 : ℝ) * ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h)) *
        (H ^ 4 * A ^ 2) ≤
    (((1 + 2 * (24277 / 1000 * H ^ 2 * A / (N_r * Real.log 6)) -
        (24277 / 1000 * H ^ 2 * A / (N_r * Real.log 6)) ^ 2) / 4 * N_r ^ 2 -
      N_r / 2) - sum_k) * Real.log 6 := by
  have hA_pos : 0 < A := by linarith only [hA_ge]
  have hh_nn : 0 ≤ h := by rw [hh_eq]; positivity
  have hbase := keff_log6_lb (H := H) (A := A) hN_pos hsk_nn
  set S4 : ℝ := H ^ 4 * A ^ 2
  have h1 : ((Q * m ^ 2 + e * m * h) * (H ^ 2 * A)) ^ 2 ≤ N_r ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hQm_nn (by positivity)) hN_lo 2
  have h2 : N_r / 2 + sum_k ≤
      ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h) * S4 := by
    have ha_eq : (Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 * S4 =
        ((Q * m ^ 2 + 2 * m * h + h ^ 2) * (H ^ 2 * A) / 2) * A := by
      rw [hh_eq]; simp only [S4]; field_simp
    have ha : (Q * m ^ 2 + 2 * m * h + h ^ 2) * (H ^ 2 * A) / 2 ≤
        (Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 * S4 := by
      rw [ha_eq]
      have hnn : 0 ≤ (Q * m ^ 2 + 2 * m * h + h ^ 2) * (H ^ 2 * A) / 2 := by positivity
      have := mul_le_mul_of_nonneg_left hA_ge hnn
      linarith only [this]
    have hb : (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h * S4 =
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * (H ^ 3 * A ^ 2) := by
      rw [hh_eq]; simp only [S4]; field_simp
    linarith only [hN_hi, hsk_hi, ha, hb]
  have hmul1 : (1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + e * m * h) ^ 2 * S4 ≤
      (1791759 / 1000000 : ℝ) / 4 * N_r ^ 2 := by
    have heq : (Q * m ^ 2 + e * m * h) ^ 2 * S4 =
        ((Q * m ^ 2 + e * m * h) * (H ^ 2 * A)) ^ 2 := by simp only [S4]; ring
    rw [mul_assoc, heq]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hmul2 : (24277 / 1000 : ℝ) / 2 * (Q * m ^ 2 + e * m * h) * S4 ≤
      (24277 / 1000 : ℝ) / 2 * (H ^ 2 * A) * N_r := by
    have heq : (Q * m ^ 2 + e * m * h) * S4 =
        (H ^ 2 * A) * ((Q * m ^ 2 + e * m * h) * (H ^ 2 * A)) := by simp only [S4]; ring
    rw [mul_assoc, heq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hN_lo (by positivity)
  have hmul3 : (1791760 / 1000000 : ℝ) * (N_r / 2 + sum_k) ≤
      (1791760 / 1000000 : ℝ) * (((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h) * S4) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hS4_eq : (H ^ 2 * A) ^ 2 = S4 := by simp only [S4]; ring
  have hdist :
      (((1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + e * m * h) ^ 2 +
          (24277 / 1000 : ℝ) / 2 * (Q * m ^ 2 + e * m * h) - 82234 / 1000) -
        (1791760 / 1000000 : ℝ) * ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h)) * S4 =
      (1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + e * m * h) ^ 2 * S4 +
        (24277 / 1000 : ℝ) / 2 * (Q * m ^ 2 + e * m * h) * S4 - 82234 / 1000 * S4 -
      (1791760 / 1000000 : ℝ) * (((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h) * S4) := by ring
  rw [hS4_eq] at hbase
  linarith only [hbase, hmul1, hmul2, hmul3, hdist]

private theorem tau_R_K4_bounds_36 {M q : ℕ} (hM : 17 ≤ M) (hq : 36 ≤ q)
    {H A A₁ A₂ : ℝ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA : A = A₁ * A₂)
    (hH_pos : 0 < H) (hs_lo : 59581 / 10000 ≤ Real.sqrt ((q : ℝ) / A)) :
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let R : ℝ := τ * Real.sqrt A + (A₁ + A₂) / 2
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let K4 : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * A)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
    τ ≤ 10515 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) ∧
    K4 ≤ 23966 / 100000 * (Real.sqrt ((q : ℝ) / A)) ^ 3 * ((M : ℝ) / H) ^ 4 * (H ^ 4 * A ^ 2) := by
  intro τ R L43 K4
  have hA_ge : 1 ≤ A := by rw [hA]; nlinarith only [hA₁, hA₂]
  have hA_pos : 0 < A := by linarith only [hA_ge]
  have hM_r : (17 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq_r : (36 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_r]
  have hsq_ge6 : (6 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hq_pos.le]; linarith only [hq_r]
  have htau_le : τ ≤ 10515 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
    refine tau_div_le hM hq (by norm_num) hsq_ge6 ?_
    have : 1 / (2 * (q : ℝ) * 289) ≤ 1 / (2 * 36 * 289) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hq_r])
    linarith only [this]
  have hA_sum : (A₁ + A₂) / 2 ≤ A := by
    have : 0 ≤ (A₁ - 1) * (A₂ - 1) := mul_nonneg (by linarith only [hA₁]) (by linarith only [hA₂])
    nlinarith only [this, hA, hA₁, hA₂]
  have hR_base : R ≤ (τ + Real.sqrt A) * Real.sqrt A := by
    simp only [R]
    have : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_pos.le
    linarith only [hA_sum, this]
  have hR_le : R ≤ 10614 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A) := by
    set s : ℝ := Real.sqrt ((q : ℝ) / A)
    have hsqA_le : Real.sqrt A ≤ 99 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
      have h1 : Real.sqrt A = Real.sqrt (q : ℝ) / s := by
        simp only [s, Real.sqrt_div hq_pos.le]
        have hs_pos : 0 < s := by linarith only [hs_lo]
        have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
        field_simp
      rw [h1]
      have h2 : 1 / s ≤ 99 / 10000 * (M : ℝ) := by
        have : 1 / s ≤ 1 / (59581 / 10000) := one_div_le_one_div_of_le (by norm_num) hs_lo
        linarith only [this, hM_r]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (q : ℝ))
      have heq1 : Real.sqrt (q : ℝ) * (1 / s) = Real.sqrt (q : ℝ) / s := by ring
      have heq2 : Real.sqrt (q : ℝ) * (99 / 10000 * (M : ℝ)) =
          99 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) := by ring
      linarith only [h3, heq1, heq2]
    calc R ≤ (τ + Real.sqrt A) * Real.sqrt A := hR_base
      _ ≤ (10515 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) +
            99 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ))) * Real.sqrt A :=
          mul_le_mul_of_nonneg_right (by linarith only [htau_le, hsqA_le]) (Real.sqrt_nonneg A)
      _ = 10614 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A) := by ring
  have hK4_le : K4 ≤ 23966 / 100000 * (Real.sqrt ((q : ℝ) / A)) ^ 3 *
      ((M : ℝ) / H) ^ 4 * (H ^ 4 * A ^ 2) := by
    have hK := K4_le_const (C_exp := 23966 / 100000) hM hq hA₁ hA₂ hA
      (by positivity : 0 ≤ τ) (by norm_num) (by norm_num) hR_le (by
        have h1 : 10 / 3 * (10706 / 10000 : ℝ) / ((q : ℝ) * 17) ≤
            10 / 3 * (10706 / 10000) / (36 * 17) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hq_r])
        have h2 : ((9 / 35 : ℝ) * (1 + 10 / 3 * (10706 / 10000) / ((q : ℝ) * 17))) ^ 3 ≤
            ((9 / 35 : ℝ) * (1 + 10 / 3 * (10706 / 10000) / (36 * 17))) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 3
        have h3 : ((9 / 35 : ℝ) * (1 + 10 / 3 * (10706 / 10000) / (36 * 17))) ^ 3 *
            (2 / 15) * (10614 / 10000) ^ 6 ≤ (23966 / 100000) ^ 4 := by norm_num
        have h4 := mul_le_mul_of_nonneg_right h2
          (by norm_num : (0 : ℝ) ≤ (2 / 15) * (10614 / 10000) ^ 6)
        linarith only [h3, h4])
    have heq : 23966 / 100000 * (Real.sqrt ((q : ℝ) / A)) ^ 3 * ((M : ℝ) ^ 4) * A ^ 2 =
        23966 / 100000 * (Real.sqrt ((q : ℝ) / A)) ^ 3 * ((M : ℝ) / H) ^ 4 * (H ^ 4 * A ^ 2) := by
      field_simp
    linarith only [hK, heq]
  exact ⟨htau_le, hK4_le⟩

private theorem tau_R_K4_bounds_45 {M q : ℕ} (hM : 17 ≤ M) (hq : 45 ≤ q)
    {H A A₁ A₂ : ℝ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA : A = A₁ * A₂)
    (hH_pos : 0 < H) (hs_lo : 59665 / 10000 ≤ Real.sqrt ((q : ℝ) / A)) :
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let R : ℝ := τ * Real.sqrt A + (A₁ + A₂) / 2
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let K4 : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * A)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
    τ ≤ 10461 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) ∧
    K4 ≤ 23762 / 100000 * (Real.sqrt ((q : ℝ) / A)) ^ 3 * ((M : ℝ) / H) ^ 4 * (H ^ 4 * A ^ 2) := by
  intro τ R L43 K4
  have hA_ge : 1 ≤ A := by rw [hA]; nlinarith only [hA₁, hA₂]
  have hA_pos : 0 < A := by linarith only [hA_ge]
  have hM_r : (17 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq_r : (45 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq36 : 36 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_r]
  have hsq_ge : (67082 / 10000 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hq_pos.le]; norm_num; linarith only [hq_r]
  have htau_le : τ ≤ 10461 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
    refine tau_div_le hM hq36 (by norm_num) hsq_ge ?_
    have : 1 / (2 * (q : ℝ) * 289) ≤ 1 / (2 * 45 * 289) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hq_r])
    linarith only [this]
  have hA_sum : (A₁ + A₂) / 2 ≤ A := by
    have : 0 ≤ (A₁ - 1) * (A₂ - 1) := mul_nonneg (by linarith only [hA₁]) (by linarith only [hA₂])
    nlinarith only [this, hA, hA₁, hA₂]
  have hR_base : R ≤ (τ + Real.sqrt A) * Real.sqrt A := by
    simp only [R]
    have : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_pos.le
    linarith only [hA_sum, this]
  have hR_le : R ≤ 10560 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A) := by
    set s : ℝ := Real.sqrt ((q : ℝ) / A)
    have hsqA_le : Real.sqrt A ≤ 99 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) := by
      have h1 : Real.sqrt A = Real.sqrt (q : ℝ) / s := by
        simp only [s, Real.sqrt_div hq_pos.le]
        have hs_pos : 0 < s := by linarith only [hs_lo]
        have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
        field_simp
      rw [h1]
      have h2 : 1 / s ≤ 99 / 10000 * (M : ℝ) := by
        have : 1 / s ≤ 1 / (59665 / 10000) := one_div_le_one_div_of_le (by norm_num) hs_lo
        linarith only [this, hM_r]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (q : ℝ))
      have heq1 : Real.sqrt (q : ℝ) * (1 / s) = Real.sqrt (q : ℝ) / s := by ring
      have heq2 : Real.sqrt (q : ℝ) * (99 / 10000 * (M : ℝ)) =
          99 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) := by ring
      linarith only [h3, heq1, heq2]
    calc R ≤ (τ + Real.sqrt A) * Real.sqrt A := hR_base
      _ ≤ (10461 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ)) +
            99 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ))) * Real.sqrt A :=
          mul_le_mul_of_nonneg_right (by linarith only [htau_le, hsqA_le]) (Real.sqrt_nonneg A)
      _ = 10560 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ) * Real.sqrt A) := by ring
  have hK4_le : K4 ≤ 23762 / 100000 * (Real.sqrt ((q : ℝ) / A)) ^ 3 *
      ((M : ℝ) / H) ^ 4 * (H ^ 4 * A ^ 2) := by
    have hK := K4_le_const (C_exp := 23762 / 100000) hM hq36 hA₁ hA₂ hA
      (by positivity : 0 ≤ τ) (by norm_num) (by norm_num) hR_le (by
        have h1 : 10 / 3 * (10706 / 10000 : ℝ) / ((q : ℝ) * 17) ≤
            10 / 3 * (10706 / 10000) / (45 * 17) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hq_r])
        have h2 : ((9 / 35 : ℝ) * (1 + 10 / 3 * (10706 / 10000) / ((q : ℝ) * 17))) ^ 3 ≤
            ((9 / 35 : ℝ) * (1 + 10 / 3 * (10706 / 10000) / (45 * 17))) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 3
        have h3 : ((9 / 35 : ℝ) * (1 + 10 / 3 * (10706 / 10000) / (45 * 17))) ^ 3 *
            (2 / 15) * (10560 / 10000) ^ 6 ≤ (23762 / 100000) ^ 4 := by norm_num
        have h4 := mul_le_mul_of_nonneg_right h2
          (by norm_num : (0 : ℝ) ≤ (2 / 15) * (10560 / 10000) ^ 6)
        linarith only [h3, h4])
    have heq : 23762 / 100000 * (Real.sqrt ((q : ℝ) / A)) ^ 3 * ((M : ℝ) ^ 4) * A ^ 2 =
        23762 / 100000 * (Real.sqrt ((q : ℝ) / A)) ^ 3 * ((M : ℝ) / H) ^ 4 * (H ^ 4 * A ^ 2) := by
      field_simp
    linarith only [hK, heq]
  exact ⟨htau_le, hK4_le⟩

private theorem tau_arg_le_div {M q : ℕ} (hM : 17 ≤ M) (hq : 36 ≤ q)
    {A τ C s0 : ℝ} (hA_pos : 0 < A) (hs0 : 0 < s0) (hC : 0 ≤ C)
    (hs_lo : s0 ≤ Real.sqrt ((q : ℝ) / A))
    (htau_le : τ ≤ C * (Real.sqrt (q : ℝ) * (M : ℝ))) :
    τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ)) ≤ C / (2 * s0) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set s : ℝ := Real.sqrt ((q : ℝ) / A)
  have hs_pos : 0 < s := by linarith only [hs0, hs_lo]
  have h2 : τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ)) ≤ C / (2 * s) := by
    rw [div_le_iff₀ (by positivity)]
    have hsqA : Real.sqrt (q : ℝ) * Real.sqrt A * s = (q : ℝ) := by
      simp only [s, Real.sqrt_div hq_pos.le]
      have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
      field_simp
      exact Real.sq_sqrt hq_pos.le
    have hrhs : C / (2 * s) * (2 * (q : ℝ) * (M : ℝ)) =
        C * (Real.sqrt (q : ℝ) * (M : ℝ)) * Real.sqrt A := by
      calc C / (2 * s) * (2 * (q : ℝ) * (M : ℝ))
          = C / (2 * s) * (2 * (Real.sqrt (q : ℝ) * Real.sqrt A * s) * (M : ℝ)) := by rw [hsqA]
        _ = C * (Real.sqrt (q : ℝ) * (M : ℝ)) * Real.sqrt A := by field_simp
    have h1 := mul_le_mul_of_nonneg_right htau_le (Real.sqrt_nonneg A)
    linarith only [h1, hrhs]
  exact h2.trans (div_le_div_of_nonneg_left hC (by positivity) (by linarith only [hs_lo]))

private theorem high_ratio_G_and_theta {x₁ x₂ θ : ℝ}
    (hx₁0 : 0 < x₁) (hx₁1 : x₁ ≤ 1) (hx₂le : x₂ ≤ x₁)
    (hθ_pos : 0 < θ) (hx_sum : 1 / 1000 ≤ x₁ + x₂) (ht_gt : 4 / 5 < x₂ / x₁)
    (hθ_bound : 1 / 1000 ≤ x₁ + x₂ → θ ≤ x₁ / (x₁ + x₂) + (1 : ℝ) / 10 ^ 9) :
    let u : ℝ := 1 - x₂ / x₁
    let G : ℝ := 4 - x₁ - x₂ + 6 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4)
    0 ≤ u ∧ u ≤ 1 / 5 ∧
    G ≤ 98965 / 10000 - 254 / 100 * u ∧
    Real.log θ ≤ Real.log (500001 / 1000000) + 56 / 100 * u := by
  intro u G
  set t : ℝ := x₂ / x₁
  have ht_le1 : t ≤ 1 := (div_le_one hx₁0).mpr hx₂le
  have hu0 : 0 ≤ u := by simp only [u]; linarith only [ht_le1]
  have hu1 : u ≤ 1 / 5 := by simp only [u]; linarith only [ht_gt]
  have hx₂_eq : x₂ = x₁ * t := by simp only [t]; field_simp
  have hG_u : G ≤ 98965 / 10000 - 254 / 100 * u := by
    have hfac : (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) =
        x₁ * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) := by
      have h1 : x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4 = x₁ ^ 4 * (1 + t ^ 2 + t ^ 4) := by
        rw [hx₂_eq]; ring
      rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hx₁0.le]; norm_num
    have hroot := fourth_root_ub_on_high ht_gt.le ht_le1
    have hroot_ge1 : 1 ≤ (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by nlinarith only [sq_nonneg t, sq_nonneg (t ^ 2)]) (by norm_num)
    have hslope : 0 ≤ 6 * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) - 1 - t := by
      linarith only [hroot_ge1, ht_le1]
    have hrew : G = 4 + x₁ * (6 * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) - 1 - t) := by
      simp only [G]; rw [hfac, hx₂_eq]; ring
    rw [hrew]
    have h1 : x₁ * (6 * (1 + t ^ 2 + t ^ 4) ^ ((1 : ℝ) / 4) - 1 - t) ≤
        1 * (6 * (131608 / 100000 - 59 / 100 * u) - 1 - (1 - u)) := by
      apply mul_le_mul hx₁1 _ hslope zero_le_one
      have : t = 1 - u := by simp only [u]; ring
      linarith only [hroot, this]
    linarith only [h1]
  have hθ_u : Real.log θ ≤ Real.log (500001 / 1000000) + 56 / 100 * u := by
    have hθ_bd := hθ_bound hx_sum
    have hrat : x₁ / (x₁ + x₂) = 1 / (1 + t) := by
      rw [hx₂_eq, show x₁ + x₁ * t = x₁ * (1 + t) by ring]
      field_simp
    rw [hrat] at hθ_bd
    have h2t : 1 / (1 + t) + (1 : ℝ) / 10 ^ 9 ≤
        (500001 / 1000000 : ℝ) * (1 + 56 / 100 * u) := by
      have h1t : 1 + t = 2 - u := by simp only [u]; ring
      rw [h1t]
      have h2u_pos : 0 < 2 - u := by linarith only [hu1]
      have hdiv : 1 / (2 - u) ≤ 1 / 2 * (1 + 56 / 100 * u) := by
        rw [div_le_iff₀ h2u_pos]; nlinarith only [hu0, hu1]
      linarith only [hdiv, hu0]
    have hle : θ ≤ (500001 / 1000000 : ℝ) * (1 + 56 / 100 * u) := hθ_bd.trans h2t
    have hpos_u : 0 < 1 + 56 / 100 * u := by linarith only [hu0]
    calc Real.log θ ≤ Real.log ((500001 / 1000000 : ℝ) * (1 + 56 / 100 * u)) :=
          Real.log_le_log hθ_pos hle
      _ = Real.log (500001 / 1000000) + Real.log (1 + 56 / 100 * u) :=
          Real.log_mul (by norm_num) hpos_u.ne'
      _ ≤ Real.log (500001 / 1000000) + 56 / 100 * u := by
          linarith only [Real.log_le_sub_one_of_pos hpos_u]
  exact ⟨hu0, hu1, hG_u, hθ_u⟩

private theorem u_cancel_le {Q m s h S4 sum_k u : ℝ}
    (hS4_pos : 0 < S4) (hu0 : 0 ≤ u)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 21) (hm_lo : 77 / 100 ≤ m) (hm_hi : m ≤ 824 / 1000)
    (hQ_lo : 355 / 10 ≤ Q) (hQ_hi : Q ≤ 365 / 10) (hs_lo : 59581 / 10000 ≤ s)
    (hsk_S4 : sum_k ≤
      (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h * S4) :
    (56 / 100 : ℝ) * (sum_k * u) ≤
      (254 / 100 * (23762 / 100000) * s ^ 3 * m ^ 4 * S4) * u := by
  have hQ0 : 0 ≤ Q := by linarith only [hQ_lo]
  have hm0 : 0 ≤ m := by linarith only [hm_lo]
  have hQ2 : Q ^ 2 ≤ (365 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hQ0 hQ_hi 2
  have hm3 : m ^ 3 ≤ (824 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hm0 hm_hi 3
  have hm2 : m ^ 2 ≤ (824 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hm0 hm_hi 2
  have hh2 : h ^ 2 ≤ (1 / 21 : ℝ) ^ 2 := pow_le_pow_left₀ hh0.le hh1 2
  have ha : Q ^ 2 * m ^ 3 / 3 ≤ (365 / 10) ^ 2 * (824 / 1000) ^ 3 / 3 := by
    have := mul_le_mul hQ2 hm3 (by positivity) (by positivity)
    linarith only [this]
  have hb : Q ^ 2 * m * h ^ 2 / 6 ≤ (365 / 10) ^ 2 * (824 / 1000) * (1 / 21) ^ 2 / 6 := by
    have h1 := mul_le_mul hQ2 hm_hi hm0 (by positivity)
    have h2 := mul_le_mul h1 hh2 (by positivity) (by positivity)
    linarith only [h2]
  have hc : Q * m ^ 2 * h / 2 ≤ (365 / 10) * (824 / 1000) ^ 2 * (1 / 21) / 2 := by
    have h1 := mul_le_mul hQ_hi hm2 (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hh1 hh0.le (by positivity)
    linarith only [h2]
  have hsum_le : Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2 ≤ 250 := by
    linarith only [ha, hb, hc]
  have hlhs_le : 56 / 100 * ((Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 +
        Q * m ^ 2 * h / 2) * h) ≤ 7 := by
    have := mul_le_mul hsum_le hh1 hh0.le (by norm_num)
    linarith only [this]
  have hrhs_ge : 40 ≤ 254 / 100 * (23762 / 100000) * s ^ 3 * m ^ 4 := by
    have hs3 : (59581 / 10000 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs_lo 3
    have hm4 : (77 / 100 : ℝ) ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm_lo 4
    have hprod := mul_le_mul hs3 hm4 (by positivity) (by positivity)
    have hnum : (40 : ℝ) ≤ 254 / 100 * (23762 / 100000) *
        ((59581 / 10000) ^ 3 * (77 / 100) ^ 4) := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hprod
      (by norm_num : (0 : ℝ) ≤ 254 / 100 * (23762 / 100000))
    linarith only [hnum, hmul]
  have hcoeff : 56 / 100 * ((Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 +
        Q * m ^ 2 * h / 2) * h) ≤ 254 / 100 * (23762 / 100000) * s ^ 3 * m ^ 4 := by
    linarith only [hlhs_le, hrhs_ge]
  have hS := mul_le_mul_of_nonneg_right hcoeff hS4_pos.le
  have hsk1 := mul_le_mul_of_nonneg_left hsk_S4 (by norm_num : (0 : ℝ) ≤ 56 / 100)
  have hcomb : 56 / 100 * sum_k ≤ 254 / 100 * (23762 / 100000) * s ^ 3 * m ^ 4 * S4 := by
    linarith only [hS, hsk1]
  have hu := mul_le_mul_of_nonneg_right hcomb hu0
  linarith only [hu]

private theorem qm2_div4_le {M q q0 : ℕ} (hM : 17 ≤ M) (hq : q0 ≤ q) (hq0 : 1 ≤ q0) :
    (q : ℝ) * (M : ℝ) ^ 2 / 4 ≤ 1 / (4 * (q0 : ℝ) * 17) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) := by
  have hM_r : (17 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq_r : (q0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0
  have h1 : (q0 : ℝ) * 17 ≤ (q : ℝ) * (M : ℝ) :=
    mul_le_mul hq_r hM_r (by norm_num) (by linarith only [hq0_pos, hq_r])
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (q : ℝ) * (M : ℝ) ^ 2 by positivity)
  have h3 : 1 / (4 * (q0 : ℝ) * 17) * ((q0 : ℝ) * 17 * ((q : ℝ) * (M : ℝ) ^ 2)) =
      (q : ℝ) * (M : ℝ) ^ 2 / 4 := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (4 * (q0 : ℝ) * 17))
  have h5 : (q : ℝ) * (M : ℝ) * ((q : ℝ) * (M : ℝ) ^ 2) = (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by ring
  linarith only [h3, h4, h5]

private theorem combine_core_poly {K C_h e Q m s h S4 LHS RHS K4G_BD skH : ℝ}
    (hS4_pos : 0 < S4)
    (hLHS : LHS ≤ K4G_BD + skH)
    (hK4G_BD : K4G_BD ≤ K * s ^ 3 * m ^ 4 * S4 + C_h * (Q ^ 2 * m ^ 3 * h) * S4)
    (hskH : skH ≤ (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * S4)
    (hRHS : (((1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + e * m * h) ^ 2 +
          24277 / 1000 / 2 * (Q * m ^ 2 + e * m * h) - 82234 / 1000) -
        1791760 / 1000000 * ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h)) * S4 ≤ RHS)
    (hpoly : 0 < ((1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + e * m * h) ^ 2 +
          24277 / 1000 / 2 * (Q * m ^ 2 + e * m * h) - 82234 / 1000) -
        1791760 / 1000000 * ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h) -
        K * s ^ 3 * m ^ 4 -
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) -
        C_h * Q ^ 2 * m ^ 3 * h) :
    LHS < RHS := by
  have hstrict := mul_pos hpoly hS4_pos
  have hdist :
      (((1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + e * m * h) ^ 2 +
          24277 / 1000 / 2 * (Q * m ^ 2 + e * m * h) - 82234 / 1000) -
        1791760 / 1000000 * ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h) -
        K * s ^ 3 * m ^ 4 -
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) -
        C_h * Q ^ 2 * m ^ 3 * h) * S4 =
      (((1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + e * m * h) ^ 2 +
          24277 / 1000 / 2 * (Q * m ^ 2 + e * m * h) - 82234 / 1000) -
        1791760 / 1000000 * ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h)) * S4 -
        K * s ^ 3 * m ^ 4 * S4 -
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * S4 -
        C_h * (Q ^ 2 * m ^ 3 * h) * S4 := by ring
  linarith only [hstrict, hdist, hLHS, hK4G_BD, hskH, hRHS]

private theorem log_BD_case1 {M q : ℕ} (hM : 17 ≤ M) (hq : 36 ≤ q)
    {A τ θ : ℝ} (hA_pos : 0 < A) (htau_pos : 0 < τ) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hs_lo : 59581 / 10000 ≤ Real.sqrt ((q : ℝ) / A))
    (htau_le : τ ≤ 10515 / 10000 * (Real.sqrt (q : ℝ) * (M : ℝ))) :
    Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100 ≤ -10676 / 10000 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have harg1 := tau_arg_le_div hM hq hA_pos (by norm_num) (by norm_num) hs_lo htau_le
  have harg_le : θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ)) ≤
      10515 / 10000 / (2 * (59581 / 10000)) := by
    have hrew : θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ)) =
        θ * (τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) := by ring
    rw [hrew]
    have := mul_le_mul hθ_le harg1 (by positivity) zero_le_one
    linarith only [this]
  have hlog1 := Real.log_le_log (by positivity) harg_le
  have hlog2 := log_ub_via_pow23 (by norm_num : (0 : ℝ) < 10515 / 10000 / (2 * (59581 / 10000)))
    6 (-6)
  have hpow : (2 : ℝ) ^ (6 : ℤ) * (3 : ℝ) ^ (-6 : ℤ) = 64 / 729 := by norm_num
  rw [hpow] at hlog2
  simp only [Int.cast_ofNat, Int.cast_neg] at hlog2
  linarith only [hlog1, hlog2, Real.log_two_lt_d9, Real.log_three_gt_d9]

private theorem log_BD_case23 {M q : ℕ} (hM : 17 ≤ M) (hq : 36 ≤ q)
    {A τ θ u C s0 L0 : ℝ} (hA_pos : 0 < A) (htau_pos : 0 < τ) (hθ_pos : 0 < θ)
    (hC : 0 < C) (hs0 : 0 < s0)
    (hs_lo : s0 ≤ Real.sqrt ((q : ℝ) / A))
    (htau_le : τ ≤ C * (Real.sqrt (q : ℝ) * (M : ℝ)))
    (hθ_u : Real.log θ ≤ Real.log (500001 / 1000000) + 56 / 100 * u)
    (hnum : 5 * Real.log 2 - 6 * Real.log 3 +
      (500001 / 1000000 * (C / (2 * s0))) / (32 / 729) - 1 + 136 / 100 ≤ L0) :
    Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100 ≤
      L0 + 56 / 100 * u := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsplit_log : Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) =
      Real.log θ + Real.log (τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) := by
    have : θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ)) =
        θ * (τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) := by ring
    rw [this, Real.log_mul hθ_pos.ne' (by positivity)]
  have harg_le := tau_arg_le_div hM hq hA_pos hs0 hC.le hs_lo htau_le
  have hlog_arg : Real.log (500001 / 1000000) +
        Real.log (τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) ≤
      Real.log (500001 / 1000000 * (C / (2 * s0))) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by positivity) harg_le]
  have hlog2 := log_ub_via_pow23
    (by positivity : (0 : ℝ) < 500001 / 1000000 * (C / (2 * s0))) 5 (-6)
  have hpow : (2 : ℝ) ^ (5 : ℤ) * (3 : ℝ) ^ (-6 : ℤ) = 32 / 729 := by norm_num
  rw [hpow] at hlog2
  simp only [Int.cast_ofNat, Int.cast_neg] at hlog2
  linarith only [hsplit_log, hθ_u, hlog_arg, hlog2, hnum]

private theorem BD_bound_of_log {M q q0 : ℕ} (hM : 17 ≤ M) (hq : q0 ≤ q) (hq0 : 36 ≤ q0)
    {L_term ov L_hi u_term C_h : ℝ}
    (hov : ((LaurentZero.liftedTriSet M q 0).card : ℝ) *
        Real.log ((LaurentZero.liftedTriSet M q 0).card : ℝ) +
      ((LaurentZero.liftedTriSet M q 0).card : ℝ) * Real.log 2 + 2 ≤
      ov * (q : ℝ) ^ 2 * (M : ℝ) ^ 3)
    (hL : L_term ≤ L_hi + u_term) (hL_hi : L_hi ≤ 0)
    (hcoeff : L_hi / 3 + 1 / 9 + 1 / (4 * (q0 : ℝ) * 17) + ov ≤ C_h) :
    let sum_k : ℝ := ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ)
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    sum_k * L_term + (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 + (q : ℝ) * (M : ℝ) ^ 2 / 4 +
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2 + 2 ≤
    C_h * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) + sum_k * u_term := by
  intro sum_k N
  have hsk_eq : sum_k =
      (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3 + (q : ℝ) ^ 2 * (M : ℝ) / 6 +
        (q : ℝ) * (M : ℝ) ^ 2 / 2 := sum_fst_liftedTriSet_zero_real M q
  have hsk_ge : (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3 ≤ sum_k := by
    rw [hsk_eq]; have : 0 ≤ (q : ℝ) ^ 2 * (M : ℝ) / 6 + (q : ℝ) * (M : ℝ) ^ 2 / 2 := by positivity
    linarith only [this]
  have hsk_nn : 0 ≤ sum_k := by
    have : 0 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3 := by positivity
    linarith only [this, hsk_ge]
  have h1a := mul_le_mul_of_nonneg_left hL hsk_nn
  have h1b := mul_le_mul_of_nonpos_right hsk_ge hL_hi
  have h2 := qm2_div4_le hM hq (by omega : 1 ≤ q0)
  have hq2m3_nn : 0 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by positivity
  have hc := mul_le_mul_of_nonneg_right hcoeff hq2m3_nn
  have hr1 : sum_k * (L_hi + u_term) = sum_k * L_hi + sum_k * u_term := by ring
  have hr2 : (L_hi / 3 + 1 / 9 + 1 / (4 * (q0 : ℝ) * 17) + ov) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) =
      ((q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3) * L_hi + (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 +
        1 / (4 * (q0 : ℝ) * 17) * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) +
        ov * (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by ring
  linarith only [hov, h1a, h1b, h2, hc, hr1, hr2]

private theorem lmn_param_contradiction_ordered {D : ℕ} (hD : 1 ≤ D) {H A A₁ A₂ b' x₁ x₂ θ : ℝ}
    (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA : A = A₁ * A₂)
    (hH21 : 21 ≤ H) (hHb' : (D : ℝ) * (Real.log b' + 14 / 100) ≤ H) (hb'_pos : 0 < b')
    (hx₁0 : 0 < x₁) (hx₁1 : x₁ ≤ 1) (hx₂0 : 0 < x₂) (hx₂le : x₂ ≤ x₁)
    (hθ_pos : 0 < θ) (hθ_le_one : θ ≤ 1)
    (hθ_bound : (1 / 1000 : ℝ) ≤ x₁ + x₂ →
      θ ≤ x₁ / (x₁ + x₂) + (1 : ℝ) / 10 ^ 9) :
    let M : ℕ := ⌊(4 / 5 : ℝ) * H + 1 / 2⌋₊
    let q : ℕ := ⌊36 * A + 1 / 2⌋₊
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ)
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let R : ℝ := τ * Real.sqrt A + (A₁ + A₂) / 2
    let c : ℝ := 24277 / 1000 * H ^ 2 * A / ((N : ℝ) * Real.log 6)
    let K_eff : ℝ := ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let K4 : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * A)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
    let G : ℝ := 4 - x₁ - x₂ + 6 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4)
    K4 * G +
      (D : ℝ) * (sum_k * Real.log (θ * b' * τ * Real.sqrt A / 2) -
        (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
          (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2) +
      2 < K_eff * Real.log 6 := by
  intro M q N sum_k τ R c K_eff L43 K4 G
  have hA_ge : 1 ≤ A := by rw [hA]; nlinarith only [hA₁, hA₂]
  have hA_pos : 0 < A := by linarith only [hA_ge]
  have hH_pos : 0 < H := by linarith only [hH21]
  have hD_ge : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hM_ge : 17 ≤ M := by
    rw [Nat.le_floor_iff (by linarith only [hH21])]; linarith only [hH21]
  have hq_ge : 36 ≤ q := by
    rw [Nat.le_floor_iff (by linarith only [hA_ge])]; linarith only [hA_ge]
  have hM_r : (17 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hq_r : (36 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_r]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_r]
  have hM_lo : 4 / 5 * H - 1 / 2 ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one ((4 / 5 : ℝ) * H + 1 / 2); linarith only [this]
  have hM_hi : (M : ℝ) ≤ 4 / 5 * H + 1 / 2 := Nat.floor_le (by linarith only [hH21])
  have hq_lo : 36 * A - 1 / 2 ≤ (q : ℝ) := by
    have := Nat.lt_floor_add_one (36 * A + 1 / 2); linarith only [this]
  have hq_hi : (q : ℝ) ≤ 36 * A + 1 / 2 := Nat.floor_le (by linarith only [hA_ge])
  set m : ℝ := (M : ℝ) / H
  set Q : ℝ := (q : ℝ) / A
  set s : ℝ := Real.sqrt Q
  set h : ℝ := 1 / H
  have hh0 : 0 < h := one_div_pos.mpr hH_pos
  have hh1 : h ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) hH21
  have hm_eq : (M : ℝ) = m * H := by simp only [m]; field_simp
  have hq_eq : (q : ℝ) = Q * A := by simp only [Q]; field_simp
  have hs_sq : s ^ 2 = Q := Real.sq_sqrt (div_nonneg hq_pos.le hA_pos.le)
  have hdm : |m - 4 / 5| ≤ 1 / 42 := by
    rw [abs_le]
    have h1 : -(1 / (2 * H)) ≤ m - 4 / 5 := by
      simp only [m]; rw [le_sub_iff_add_le, le_div_iff₀ hH_pos]; field_simp; linarith only [hM_lo]
    have h2 : m - 4 / 5 ≤ 1 / (2 * H) := by
      simp only [m]; rw [sub_le_iff_le_add, div_le_iff₀ hH_pos]; field_simp; linarith only [hM_hi]
    have h3 : 1 / (2 * H) ≤ 1 / 42 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hH21])
    exact ⟨by linarith only [h1, h3], by linarith only [h2, h3]⟩
  have hm_lo_bd : 77 / 100 ≤ m := by linarith only [(abs_le.mp hdm).1]
  have hm_hi_bd : m ≤ 824 / 1000 := by linarith only [(abs_le.mp hdm).2]
  have hQ_lo : 355 / 10 ≤ Q := by
    simp only [Q]; rw [le_div_iff₀ hA_pos]; linarith only [hq_lo, hA_ge]
  have hQ_hi : Q ≤ 365 / 10 := by
    simp only [Q]; rw [div_le_iff₀ hA_pos]; linarith only [hq_hi, hA_ge]
  have hs_lo : 59581 / 10000 ≤ s := by
    simp only [s]; rw [Real.le_sqrt (by norm_num) (by linarith only [hQ_lo])]
    norm_num; linarith only [hQ_lo]
  have hs_hi : s ≤ 6042 / 1000 := by
    simp only [s]; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    norm_num; linarith only [hQ_hi]
  have hds_42 : |s - 6| ≤ 42 / 1000 := by
    rw [abs_le]; exact ⟨by linarith only [hs_lo], by linarith only [hs_hi]⟩
  have hN_eq : (N : ℝ) = (q : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) + 1 := by
    have hcard := LaurentZero.card_liftedTriSet M q 0
    simp only [zero_add, mul_one] at hcard
    exact_mod_cast hcard
  have hsk_eq : sum_k =
      (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3 + (q : ℝ) ^ 2 * (M : ℝ) / 6 +
        (q : ℝ) * (M : ℝ) ^ 2 / 2 := sum_fst_liftedTriSet_zero_real M q
  have hsk_nn : 0 ≤ sum_k := by rw [hsk_eq]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; positivity
  have htau_pos : 0 < τ := by positivity
  set B_D : ℝ := sum_k * (Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100) +
    (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 + (q : ℝ) * (M : ℝ) ^ 2 / 4 +
    (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2
  have hD_split :
      (D : ℝ) * (sum_k * Real.log (θ * b' * τ * Real.sqrt A / 2) -
        (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
          (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2) ≤
      sum_k * H + (D : ℝ) * B_D := by
    have hlog_eq : Real.log (θ * b' * τ * Real.sqrt A / 2) -
          (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) =
        (Real.log b' + 14 / 100) +
          (Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100) := by
      have h1 : θ * b' * τ * Real.sqrt A / 2 = b' * (θ * τ * Real.sqrt A / 2) := by ring
      have h2 : θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ)) =
          (θ * τ * Real.sqrt A / 2) / ((q : ℝ) * (M : ℝ)) := by ring
      have hp1 : 0 < θ * τ * Real.sqrt A / 2 := by positivity
      have hp2 : 0 < (q : ℝ) * (M : ℝ) := by positivity
      rw [h1, Real.log_mul hb'_pos.ne' hp1.ne', h2, Real.log_div hp1.ne' hp2.ne']
      ring
    have halg :
        (D : ℝ) * (sum_k * Real.log (θ * b' * τ * Real.sqrt A / 2) -
          (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
            (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
          (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2) =
        sum_k * ((D : ℝ) * (Real.log b' + 14 / 100)) + (D : ℝ) * B_D := by
      simp only [B_D]
      linear_combination (D : ℝ) * sum_k * hlog_eq
    rw [halg]
    have := mul_le_mul_of_nonneg_left hHb' hsk_nn
    linarith only [this]
  set S4 : ℝ := H ^ 4 * A ^ 2
  have hS4_pos : 0 < S4 := by positivity
  have hQ_nn : 0 ≤ Q := by linarith only [hQ_lo]
  have hm_nn : 0 ≤ m := by linarith only [hm_lo_bd]
  have hN_hi_scale : (N : ℝ) ≤ (Q * m ^ 2 + 2 * m * h + h ^ 2) * (H ^ 2 * A) := by
    rw [hN_eq, hq_eq, hm_eq]
    have h1 : 2 * (m * H) + 1 ≤ (2 * m * h + h ^ 2) * (H ^ 2 * A) := by
      have heq : (2 * m * h + h ^ 2) * (H ^ 2 * A) = (2 * (m * H) + 1) * A := by
        simp only [h]; field_simp
      rw [heq]
      have hnn : 0 ≤ 2 * (m * H) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hA_ge hnn
      linarith only [this]
    have h2 : Q * A * (m * H) ^ 2 = Q * m ^ 2 * (H ^ 2 * A) := by ring
    linarith only [h1, h2]
  have hsk_hi_scale : sum_k ≤
      (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * (H ^ 3 * A ^ 2) := by
    rw [hsk_eq, hq_eq, hm_eq]
    have h1 : Q * A * (m * H) ^ 2 / 2 ≤ (Q * m ^ 2 * h / 2) * (H ^ 3 * A ^ 2) := by
      have heq : (Q * m ^ 2 * h / 2) * (H ^ 3 * A ^ 2) = (Q * A * (m * H) ^ 2 / 2) * A := by
        simp only [h]; field_simp
      rw [heq]
      have hnn : 0 ≤ Q * A * (m * H) ^ 2 / 2 := by positivity
      have := mul_le_mul_of_nonneg_left hA_ge hnn
      linarith only [this]
    have h2 : (Q * A) ^ 2 * (m * H) ^ 3 / 3 + (Q * A) ^ 2 * (m * H) / 6 =
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6) * (H ^ 3 * A ^ 2) := by
      simp only [h]; field_simp
    linarith only [h1, h2]
  have hskH : sum_k * H ≤
      (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * S4 := by
    have := mul_le_mul_of_nonneg_right hsk_hi_scale hH_pos.le
    have heq : (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) *
          (H ^ 3 * A ^ 2) * H =
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * S4 := by
      simp only [S4]; ring
    linarith only [this, heq]
  have hq2m3_eq : (q : ℝ) ^ 2 * (M : ℝ) ^ 3 = Q ^ 2 * m ^ 3 * h * S4 := by
    simp only [hq_eq, hm_eq, h, S4]; field_simp
  have hN_lo_0 : (Q * m ^ 2 + 0 * m * h) * (H ^ 2 * A) ≤ (N : ℝ) := by
    rw [hN_eq, hq_eq, hm_eq]
    have hnn : 0 ≤ 2 * (m * H) + 1 := by positivity
    have heq : (Q * m ^ 2 + 0 * m * h) * (H ^ 2 * A) = Q * A * (m * H) ^ 2 := by ring
    linarith only [hnn, heq]
  have hKeff_S4_0 := keff_log6_S4_lb (e := 0) hH_pos hA_ge hN_pos hsk_nn hQ_nn hm_nn rfl
    (by simp only [zero_mul, add_zero]; positivity) hN_lo_0 hN_hi_scale hsk_hi_scale
  have hG_nn : 0 ≤ G := by
    have : 0 ≤ (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) := by positivity
    simp only [G]; linarith only [hx₁1, hx₂le, this]
  by_cases hcase1 : x₁ + x₂ < 1 / 1000 ∨ x₂ / x₁ ≤ 4 / 5
  · -- Case 1: G <= 9.381, theta <= 1
    have hG_le : G ≤ 9381 / 1000 := by
      rcases hcase1 with hsm | hrat
      · have hx1_sm : x₁ < 1 / 1000 := by linarith only [hsm, hx₂0]
        have hx2_sm : x₂ < 1 / 1000 := by linarith only [hsm, hx₁0]
        have hpow : x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4 ≤ (1 / 100 : ℝ) ^ (4 : ℕ) := by
          have h1 : x₁ ^ 4 ≤ (1 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hx₁0.le hx1_sm.le 4
          have h2 : x₂ ^ 4 ≤ (1 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hx₂0.le hx2_sm.le 4
          have h3 : x₁ ^ 2 * x₂ ^ 2 ≤ (1 / 1000 : ℝ) ^ 4 := by
            have ha : x₁ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hx₁0.le hx1_sm.le 2
            have hb : x₂ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hx₂0.le hx2_sm.le 2
            have hc := mul_le_mul ha hb (sq_nonneg x₂) (by norm_num)
            linarith only [hc]
          have hnum : 3 * (1 / 1000 : ℝ) ^ 4 ≤ (1 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
          linarith only [h1, h2, h3, hnum]
        have hr : (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) ≤ 1 / 100 := by
          calc (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4)
              ≤ ((1 / 100 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by positivity) hpow (by norm_num)
            _ = 1 / 100 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        simp only [G]; linarith only [hr, hx₁0, hx₂0]
      · exact G_le_on_low hx₁0 hx₁1 hx₂0 hx₂le hrat
    obtain ⟨htau_le, hK4_le⟩ := tau_R_K4_bounds_36 hM_ge hq_ge hA₁ hA₂ hA hH_pos hs_lo
    have hLneg := log_BD_case1 hM_ge hq_ge hA_pos htau_pos hθ_pos hθ_le_one hs_lo htau_le
    have hBD_le : B_D + 2 ≤ -2274 / 10000 * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) := by
      have hov := overhead_le hM_ge hq_ge (ov := 164 / 10000) (Or.inl ⟨Or.inr hq_ge, rfl⟩)
      have hb := BD_bound_of_log (q0 := 36)
        (L_term := Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100)
        (L_hi := -10676 / 10000) (u_term := 0) (C_h := -2274 / 10000)
        hM_ge hq_ge le_rfl hov (by linarith only [hLneg]) (by norm_num) (by norm_num)
      dsimp only at hb
      simp only [B_D, sum_k, N]
      linarith only [hb]
    have hD_BD : (D : ℝ) * B_D + 2 ≤ -2274 / 10000 * (Q ^ 2 * m ^ 3 * h) * S4 := by
      have hq2m3_nn : 0 ≤ (q : ℝ) ^ 2 * (M : ℝ) ^ 3 := by positivity
      have hBD_neg : B_D ≤ 0 := by linarith only [hBD_le, hq2m3_nn]
      have h1 := mul_le_mul_of_nonpos_right hD_ge hBD_neg
      linarith only [h1, hBD_le, hq2m3_eq]
    have hK4G_BD : K4 * G + ((D : ℝ) * B_D + 2) ≤
        (23966 / 100000 * (9381 / 1000)) * s ^ 3 * m ^ 4 * S4 +
          (-2274 / 10000) * (Q ^ 2 * m ^ 3 * h) * S4 := by
      have h1 := mul_le_mul hK4_le hG_le hG_nn (by positivity)
      have heq : 23966 / 100000 * s ^ 3 * m ^ 4 * S4 * (9381 / 1000) =
          (23966 / 100000 * (9381 / 1000)) * s ^ 3 * m ^ 4 * S4 := by ring
      linarith only [h1, heq, hD_BD]
    have hmono := core_poly_h_mono (K := 23966 / 100000 * (9381 / 1000))
      (C_h := -2274 / 10000) (e := 0) (m := m) (s := s) (h := h)
      hm_lo_bd (by linarith only [hs_lo]) hh0.le hh1 le_rfl (by norm_num) (by norm_num)
    have hpos := core_poly_pos_case1 hdm hds_42
    dsimp only at hmono hpos
    rw [hs_sq] at hmono hpos
    have hpoly : 0 < ((1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + 0 * m * h) ^ 2 +
          24277 / 1000 / 2 * (Q * m ^ 2 + 0 * m * h) - 82234 / 1000) -
        1791760 / 1000000 * ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h) -
        (23966 / 100000 * (9381 / 1000)) * s ^ 3 * m ^ 4 -
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) -
        (-2274 / 10000) * Q ^ 2 * m ^ 3 * h := by
      have h0 : Q * m ^ 2 + 0 * m * (1 / 21) = Q * m ^ 2 := by ring
      rw [h0] at hmono
      exact lt_of_lt_of_le hpos hmono
    exact combine_core_poly hS4_pos (by linarith only [hD_split]) hK4G_BD hskH hKeff_S4_0 hpoly
  · -- Case 2 & 3: 1/1000 <= x1 + x2 and 4/5 < x2 / x1 <= 1
    push Not at hcase1
    rcases hcase1 with ⟨hx_sum, ht_gt⟩
    obtain ⟨hu0, hu1, hG_u, hθ_u⟩ :=
      high_ratio_G_and_theta hx₁0 hx₁1 hx₂le hθ_pos hx_sum ht_gt hθ_bound
    set u : ℝ := 1 - x₂ / x₁
    have hsk_S4 : sum_k ≤
        (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h * S4 := by
      have heq : (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h * S4 =
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) *
            (H ^ 3 * A ^ 2) := by
        simp only [h, S4]; field_simp
      linarith only [hsk_hi_scale, heq]
    have hu_cancel := u_cancel_le hS4_pos hu0 hh0 hh1 hm_lo_bd hm_hi_bd hQ_lo hQ_hi hs_lo hsk_S4
    by_cases hA54 : A ≤ 5 / 4
    · -- Case 2: t > 4/5, A <= 5/4
      obtain ⟨htau_le, hK4_le⟩ := tau_R_K4_bounds_36 hM_ge hq_ge hA₁ hA₂ hA hH_pos hs_lo
      have hLneg_u := log_BD_case23 hM_ge hq_ge hA_pos htau_pos hθ_pos (by norm_num) (by norm_num)
        hs_lo htau_le hθ_u
        (by linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9] :
          5 * Real.log 2 - 6 * Real.log 3 +
            (500001 / 1000000 * (10515 / 10000 / (2 * (59581 / 10000)))) / (32 / 729) - 1 +
            136 / 100 ≤ -17608 / 10000)
      have hov := overhead_le hM_ge hq_ge (ov := 164 / 10000) (Or.inl ⟨Or.inr hq_ge, rfl⟩)
      have hBD_neg : B_D ≤ 0 := by
        have hb := BD_bound_of_log (q0 := 36)
          (L_term := Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100)
          (L_hi := -10676 / 10000) (u_term := 0) (C_h := 0)
          hM_ge hq_ge le_rfl hov (by linarith only [hLneg_u, hu1]) (by norm_num) (by norm_num)
        dsimp only at hb
        simp only [B_D, sum_k, N]
        linarith only [hb]
      have hBD_u : B_D + 2 ≤ -4585 / 10000 * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) +
          56 / 100 * (sum_k * u) := by
        have hb := BD_bound_of_log (q0 := 36)
          (L_term := Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100)
          (L_hi := -17608 / 10000) (u_term := 56 / 100 * u) (C_h := -4585 / 10000)
          hM_ge hq_ge le_rfl hov hLneg_u (by norm_num) (by norm_num)
        dsimp only at hb
        have hrew : sum_k * (56 / 100 * u) = 56 / 100 * (sum_k * u) := by ring
        simp only [B_D, sum_k, N] at hrew ⊢
        linarith only [hb, hrew]
      have hK4G_BD : K4 * G + ((D : ℝ) * B_D + 2) ≤
          (23966 / 100000 * (98965 / 10000)) * s ^ 3 * m ^ 4 * S4 +
            (-4585 / 10000) * (Q ^ 2 * m ^ 3 * h) * S4 := by
        have h1a := mul_le_mul_of_nonneg_right hK4_le hG_nn
        have h1b := mul_le_mul_of_nonneg_left hG_u
          (show (0 : ℝ) ≤ 23966 / 100000 * s ^ 3 * m ^ 4 * S4 by
            have : 0 ≤ s := by linarith only [hs_lo]
            positivity)
        have h2 := mul_le_mul_of_nonpos_right hD_ge hBD_neg
        have h4 : (254 / 100 * (23762 / 100000) * s ^ 3 * m ^ 4 * S4) * u ≤
            (254 / 100 * (23966 / 100000) * s ^ 3 * m ^ 4 * S4) * u := by
          have hnn : 0 ≤ s ^ 3 * m ^ 4 * S4 * u := by
            have : 0 ≤ s := by linarith only [hs_lo]
            positivity
          have := mul_le_mul_of_nonneg_right
            (by norm_num : (254 / 100 * (23762 / 100000) : ℝ) ≤ 254 / 100 * (23966 / 100000)) hnn
          linarith only [this]
        have heq1 : 23966 / 100000 * s ^ 3 * m ^ 4 * S4 * (98965 / 10000 - 254 / 100 * u) =
            (23966 / 100000 * (98965 / 10000)) * s ^ 3 * m ^ 4 * S4 -
              (254 / 100 * (23966 / 100000) * s ^ 3 * m ^ 4 * S4) * u := by ring
        linarith only [h1a, h1b, h2, h4, heq1, hBD_u, hu_cancel, hq2m3_eq]
      have hN_lo : (Q * m ^ 2 + 8 / 5 * m * h) * (H ^ 2 * A) ≤ (N : ℝ) := by
        rw [hN_eq, hq_eq, hm_eq]
        have h1 : 8 / 5 * m * h * (H ^ 2 * A) ≤ 2 * (m * H) := by
          have heq : 8 / 5 * m * h * (H ^ 2 * A) = 8 / 5 * A * (m * H) := by
            simp only [h]; field_simp
          rw [heq]
          have hmH : 0 ≤ m * H := by positivity
          have := mul_le_mul_of_nonneg_right (by linarith only [hA54] : 8 / 5 * A ≤ 2) hmH
          linarith only [this]
        have heq2 : (Q * m ^ 2 + 8 / 5 * m * h) * (H ^ 2 * A) =
            Q * A * (m * H) ^ 2 + 8 / 5 * m * h * (H ^ 2 * A) := by ring
        linarith only [h1, heq2]
      have hKeff_S4 := keff_log6_S4_lb (e := 8 / 5) hH_pos hA_ge hN_pos hsk_nn hQ_nn hm_nn rfl
        (by positivity) hN_lo hN_hi_scale hsk_hi_scale
      have hmono := core_poly_h_mono (K := 23966 / 100000 * (98965 / 10000))
        (C_h := -4585 / 10000) (e := 8 / 5) (m := m) (s := s) (h := h)
        hm_lo_bd (by linarith only [hs_lo]) hh0.le hh1 (by norm_num) le_rfl (by norm_num)
      have hpos := core_poly_pos_case2 hdm hds_42
      dsimp only at hmono hpos
      rw [hs_sq] at hmono hpos
      exact combine_core_poly hS4_pos (by linarith only [hD_split]) hK4G_BD hskH hKeff_S4
        (lt_of_lt_of_le hpos hmono)
    · -- Case 3: t > 4/5, A > 5/4 (so q >= 45)
      push Not at hA54
      have hq45 : 45 ≤ q := by
        rw [Nat.le_floor_iff (by linarith only [hA54])]; linarith only [hA54]
      have hQ_lo3 : 356 / 10 ≤ Q := by
        simp only [Q]; rw [le_div_iff₀ hA_pos]; linarith only [hq_lo, hA54]
      have hQ_hi3 : Q ≤ 364 / 10 := by
        simp only [Q]; rw [div_le_iff₀ hA_pos]; linarith only [hq_hi, hA54]
      have hs_lo3 : 59665 / 10000 ≤ s := by
        simp only [s]; rw [Real.le_sqrt (by norm_num) (by linarith only [hQ_lo3])]
        norm_num; linarith only [hQ_lo3]
      have hs_hi3 : s ≤ 6034 / 1000 := by
        simp only [s]; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
        norm_num; linarith only [hQ_hi3]
      have hds_34 : |s - 6| ≤ 34 / 1000 := by
        rw [abs_le]; exact ⟨by linarith only [hs_lo3], by linarith only [hs_hi3]⟩
      obtain ⟨htau_le, hK4_le⟩ := tau_R_K4_bounds_45 hM_ge hq45 hA₁ hA₂ hA hH_pos hs_lo3
      have hLneg_u := log_BD_case23 hM_ge hq_ge hA_pos htau_pos hθ_pos (by norm_num) (by norm_num)
        hs_lo3 htau_le hθ_u
        (by linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9] :
          5 * Real.log 2 - 6 * Real.log 3 +
            (500001 / 1000000 * (10461 / 10000 / (2 * (59665 / 10000)))) / (32 / 729) - 1 +
            136 / 100 ≤ -17673 / 10000)
      have hov := overhead_le hM_ge hq_ge (ov := 135 / 10000) (Or.inr ⟨hq45, rfl⟩)
      have hBD_neg : B_D ≤ 0 := by
        have hb := BD_bound_of_log (q0 := 45)
          (L_term := Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100)
          (L_hi := -10676 / 10000) (u_term := 0) (C_h := 0)
          hM_ge hq45 (by decide) hov (by linarith only [hLneg_u, hu1]) (by norm_num) (by norm_num)
        dsimp only at hb
        simp only [B_D, sum_k, N]
        linarith only [hb]
      have hBD_u : B_D + 2 ≤ -4637 / 10000 * ((q : ℝ) ^ 2 * (M : ℝ) ^ 3) +
          56 / 100 * (sum_k * u) := by
        have hb := BD_bound_of_log (q0 := 45)
          (L_term := Real.log (θ * τ * Real.sqrt A / (2 * (q : ℝ) * (M : ℝ))) + 136 / 100)
          (L_hi := -17673 / 10000) (u_term := 56 / 100 * u) (C_h := -4637 / 10000)
          hM_ge hq45 (by decide) hov hLneg_u (by norm_num) (by norm_num)
        dsimp only at hb
        have hrew : sum_k * (56 / 100 * u) = 56 / 100 * (sum_k * u) := by ring
        simp only [B_D, sum_k, N] at hrew ⊢
        linarith only [hb, hrew]
      have hK4G_BD : K4 * G + ((D : ℝ) * B_D + 2) ≤
          (23762 / 100000 * (98965 / 10000)) * s ^ 3 * m ^ 4 * S4 +
            (-4637 / 10000) * (Q ^ 2 * m ^ 3 * h) * S4 := by
        have h1a := mul_le_mul_of_nonneg_right hK4_le hG_nn
        have h1b := mul_le_mul_of_nonneg_left hG_u
          (show (0 : ℝ) ≤ 23762 / 100000 * s ^ 3 * m ^ 4 * S4 by
            have : 0 ≤ s := by linarith only [hs_lo3]
            positivity)
        have h2 := mul_le_mul_of_nonpos_right hD_ge hBD_neg
        have heq1 : 23762 / 100000 * s ^ 3 * m ^ 4 * S4 * (98965 / 10000 - 254 / 100 * u) =
            (23762 / 100000 * (98965 / 10000)) * s ^ 3 * m ^ 4 * S4 -
              (254 / 100 * (23762 / 100000) * s ^ 3 * m ^ 4 * S4) * u := by ring
        linarith only [h1a, h1b, h2, heq1, hBD_u, hu_cancel, hq2m3_eq]
      have hmono := core_poly_h_mono (K := 23762 / 100000 * (98965 / 10000))
        (C_h := -4637 / 10000) (e := 0) (m := m) (s := s) (h := h)
        hm_lo_bd (by linarith only [hs_lo3]) hh0.le hh1 le_rfl (by norm_num) (by norm_num)
      have hpos := core_poly_pos_case3 hdm hds_34
      dsimp only at hmono hpos
      rw [hs_sq] at hmono hpos
      have hpoly : 0 < ((1791759 / 1000000 : ℝ) / 4 * (Q * m ^ 2 + 0 * m * h) ^ 2 +
            24277 / 1000 / 2 * (Q * m ^ 2 + 0 * m * h) - 82234 / 1000) -
          1791760 / 1000000 * ((Q * m ^ 2 + 2 * m * h + h ^ 2) * h ^ 2 / 2 +
            (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) * h) -
          (23762 / 100000 * (98965 / 10000)) * s ^ 3 * m ^ 4 -
          (Q ^ 2 * m ^ 3 / 3 + Q ^ 2 * m * h ^ 2 / 6 + Q * m ^ 2 * h / 2) -
          (-4637 / 10000) * Q ^ 2 * m ^ 3 * h := by
        have h0 : Q * m ^ 2 + 0 * m * (1 / 21) = Q * m ^ 2 := by ring
        rw [h0] at hmono
        exact lt_of_lt_of_le hpos hmono
      exact combine_core_poly hS4_pos (by linarith only [hD_split]) hK4G_BD hskH hKeff_S4_0 hpoly

/-- Main numerical parameter contradiction for the Laurent–Mignotte–Nesterenko interpolation
determinant product formula. -/
theorem lmn_param_contradiction {D : ℕ} (hD : 1 ≤ D) {H A A₁ A₂ b' x₁ x₂ θ : ℝ}
    (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA : A = A₁ * A₂)
    (hH21 : 21 ≤ H) (hHb' : (D : ℝ) * (Real.log b' + 14 / 100) ≤ H) (hb'_pos : 0 < b')
    (hx₁0 : 0 < x₁) (hx₁1 : x₁ ≤ 1) (hx₂0 : 0 < x₂) (hx₂1 : x₂ ≤ 1)
    (hθ_pos : 0 < θ) (hθ_le_one : θ ≤ 1)
    (hθ_bound : (1 / 1000 : ℝ) ≤ x₁ + x₂ →
      θ ≤ max x₁ x₂ / (x₁ + x₂) + (1 : ℝ) / 10 ^ 9) :
    let M : ℕ := ⌊(4 / 5 : ℝ) * H + 1 / 2⌋₊
    let q : ℕ := ⌊36 * A + 1 / 2⌋₊
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ)
    let τ : ℝ := Real.sqrt ((M : ℝ) + 1) + Real.sqrt ((q : ℝ) * (M : ℝ) ^ 2 + 1) + 1
    let R : ℝ := τ * Real.sqrt A + (A₁ + A₂) / 2
    let c : ℝ := 24277 / 1000 * H ^ 2 * A / ((N : ℝ) * Real.log 6)
    let K_eff : ℝ := ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - sum_k
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let K4 : ℝ := L43 ^ ((3 : ℝ) / 4) * (2 / (15 * A)) ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 2)
    let G : ℝ := 4 - x₁ - x₂ + 6 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4)
    K4 * G +
      (D : ℝ) * (sum_k * Real.log (θ * b' * τ * Real.sqrt A / 2) -
        (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
          (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2) +
      2 < K_eff * Real.log 6 := by
  rcases le_total x₂ x₁ with hle | hle
  · refine lmn_param_contradiction_ordered hD hA₁ hA₂ hA hH21 hHb' hb'_pos
      hx₁0 hx₁1 hx₂0 hle hθ_pos hθ_le_one fun hs ↦ ?_
    have h := hθ_bound hs
    rwa [max_eq_left hle] at h
  · have h := lmn_param_contradiction_ordered hD hA₁ hA₂ hA hH21 hHb' hb'_pos
      hx₂0 hx₂1 hx₁0 hle hθ_pos hθ_le_one fun hs ↦ ?_
    · have hG : 4 - x₁ - x₂ + 6 * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) ^ ((1 : ℝ) / 4) =
          4 - x₂ - x₁ + 6 * (x₂ ^ 4 + x₂ ^ 2 * x₁ ^ 2 + x₁ ^ 4) ^ ((1 : ℝ) / 4) := by
        congr 1; · ring
        · congr 2; ring
      simpa only [hG] using h
    · have h1 := hθ_bound (by linarith only [hs])
      rwa [max_eq_right hle, add_comm x₁ x₂] at h1

end LaurentMoment
