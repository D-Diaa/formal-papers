/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockImBound
public import PaperLib.Probability.RandomMatrixUniversality.BlockResMoment

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth-Cap Truncation Bound for Conditional GOE Block Resolvents

Combines `PaperLib.Probability.RandomMatrixUniversality.locX_pow_integral_le` and
`BlockImMoment.imResBlk_le_locX` with
`BlockResMoment.abs_integral_blockResProd_sub_cap_of_moment_le` to obtain:
1. `goeCondBlockMeasure_imResBlk_pow_le`: uniform `(k + 1)`-th moment bound for `imResBlk`
   under `goeCondBlockMeasure ha hN y` for every `y ∈ extRigidEvent N a K τ`.
2. `abs_integral_blockResProd_sub_cap_le`: quantitative `C_cap / M₀` comparison between
   `blockResProd` expectations at smooth caps `M₁` and `M₀ ≤ M₁`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace ProbabilityTheory

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have h1 : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (add_nonneg ha hb) h1 n
  have h3 : (max a b) ^ n ≤ a ^ n + b ^ n := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (pow_nonneg ha n)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (pow_nonneg hb n)
  calc (a + b) ^ n ≤ (2 * max a b) ^ n := h2
    _ = 2 ^ n * (max a b) ^ n := by rw [mul_pow]
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma pow_le_one_add_pow_of_le {a : ℝ} (ha : 0 ≤ a) {p q : ℕ} (hpq : p ≤ q) :
    a ^ p ≤ 1 + a ^ q := by
  rcases le_total a 1 with ha1 | h1a
  · exact (pow_le_one₀ ha ha1).trans (le_add_of_nonneg_right (pow_nonneg ha q))
  · exact (pow_le_pow_right₀ h1a hpq).trans (le_add_of_nonneg_left zero_le_one)

private lemma locX_symbolic_bound_le {m N K : ℕ} (hm : 2 ≤ m) (hN16 : 16 ≤ N)
    (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ)
    {zim : ℝ} (hz_im : 0 < zim) (hNz_ge : 10 ≤ (N : ℝ) * zim)
    {C_sq C_wall : ℝ} (hCsq : 0 ≤ C_sq) (hCw : 0 ≤ C_wall)
    {S_ext p_bad : ℝ} (hS_nn : 0 ≤ S_ext) (hp_nn : 0 ≤ p_bad)
    (hS_ext : S_ext ≤ C_sq * (N : ℝ) ^ (7 / 4 : ℝ))
    (hp_bad : p_bad ≤ (N : ℝ) ^ (-((m : ℝ) + 5))) :
    let δ : ℝ := (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
    let Δ₀ : ℝ := 6 * bulkRigidityScale N κ' τ
    let M_X : ℝ := (K : ℝ) / ((N : ℝ) * zim)
    let C_d1 : ℝ := (4 * (m : ℝ) + 6) * ((K : ℝ) / ((N : ℝ) ^ 3 * δ ^ 3))
    let C_d2 : ℝ := 2 * ((m : ℝ) + 1) * ((N : ℝ) * zim) ^ (-2 : ℤ)
    let C_rem0 : ℝ := (K : ℝ) / (N : ℝ) +
      (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) +
      (6 * (K : ℝ) / (N : ℝ) ^ 2) * S_ext
    let C_m1 : ℝ := C_rem0 + C_d2
    let C_m : ℝ := ((N : ℝ) * zim)⁻¹
    let K_1 : ℝ := C_d1 * (max 1 (8 * C_d1)) ^ (m - 2)
    let K_2 : ℝ := C_m1 * (max 1 (8 * C_m1)) ^ (m - 1)
    let K_3 : ℝ := C_m * (max 1 (8 * C_m)) ^ m
    let E_wall : ℝ :=
      (4 * (K : ℝ) / ((N : ℝ) ^ 2 * Δ₀ * zim)) * M_X ^ (m - 1) * C_wall * p_bad
    let E_tail : ℝ := M_X ^ (m + 1) * p_bad
    let C_rem0_bd : ℝ := 1 + 1024 + 1536 + 6 * C_sq
    let C_d1_bd : ℝ := 16384 * (m : ℝ) + 24576
    let C_d2_bd : ℝ := ((m : ℝ) + 1) / 50
    let C_m1_bd : ℝ := C_rem0_bd + C_d2_bd
    let K_1_bd : ℝ := C_d1_bd * (max 1 (C_d1_bd / (1 / 8 : ℝ))) ^ (m - 2)
    let K_2_bd : ℝ := C_m1_bd * (max 1 (C_m1_bd / (1 / 8 : ℝ))) ^ (m - 1)
    let K_3_bd : ℝ := (1 / 10 : ℝ) * (max 1 ((1 / 10 : ℝ) / (1 / 8 : ℝ))) ^ m
    (8 / 5 : ℝ) * (K_1 + K_2 + K_3 + E_wall + E_tail) ≤
      2 * (K_1_bd + K_2_bd + K_3_bd + C_wall + 1) := by
  intro δ Δ₀ M_X C_d1 C_d2 C_rem0 C_m1 C_m K_1 K_2 K_3 E_wall E_tail
    C_rem0_bd C_d1_bd C_d2_bd C_m1_bd K_1_bd K_2_bd K_3_bd
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hΔ : 0 < Δ₀ := by
    have hκ'_pos : 0 < κ' := hκ'.1
    dsimp only [Δ₀]; rw [bulkRigidityScale_def]; positivity
  have hK_le_N : (K : ℝ) ≤ (N : ℝ) :=
    hK_hi.trans ((Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)).trans_eq
      (Real.rpow_one _))
  have hK_N3δ3 : (K : ℝ) / ((N : ℝ) ^ 3 * δ ^ 3) ≤ 4096 := by
    have hpow : (N : ℝ) ^ 3 * ((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 4 : ℝ))) 3,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; norm_num
    have hden_eq : (N : ℝ) ^ 3 * δ ^ 3 = (1 / 4096 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp only [δ]
      calc (N : ℝ) ^ 3 * ((1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3
          = (1 / 4096 : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 3) := by ring
        _ = (1 / 4096 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [hpow]
    have hK_le' : (K : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
      hK_hi.trans (Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num))
    have hpos : (0 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    rw [hden_eq]
    calc (K : ℝ) / ((1 / 4096 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ))
        ≤ (N : ℝ) ^ (3 / 4 : ℝ) / ((1 / 4096 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right hK_le' (by positivity)
      _ = 4096 := by field_simp [hpos.ne']
  have hCd1_le : C_d1 ≤ C_d1_bd := by
    dsimp only [C_d1, C_d1_bd]
    calc (4 * (m : ℝ) + 6) * ((K : ℝ) / ((N : ℝ) ^ 3 * δ ^ 3))
        ≤ (4 * (m : ℝ) + 6) * 4096 :=
          mul_le_mul_of_nonneg_left hK_N3δ3 (by positivity)
      _ = 16384 * (m : ℝ) + 24576 := by ring
  have hCd2_le : C_d2 ≤ C_d2_bd := by
    have hzpow : ((N : ℝ) * zim) ^ (-2 : ℤ) ≤ 1 / 100 := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    dsimp only [C_d2, C_d2_bd]
    calc 2 * ((m : ℝ) + 1) * ((N : ℝ) * zim) ^ (-2 : ℤ)
        ≤ 2 * ((m : ℝ) + 1) * (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hzpow (by positivity)
      _ = ((m : ℝ) + 1) / 50 := by ring
  have hKN_le : (K : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hK_le_N
  have hK_Nδ_sq : (K : ℝ) ^ 2 / ((N : ℝ) ^ 2 * δ ^ 2) ≤ 256 := by
    have hpow : (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 4 : ℝ))) 2,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; norm_num
    have hNδ_sq : (N : ℝ) ^ 2 * δ ^ 2 = (1 / 256 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [δ]
      calc (N : ℝ) ^ 2 * ((1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2
          = (1 / 256 : ℝ) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) := by ring
        _ = (1 / 256 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hpow]
    have hK_sq : (K : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc (K : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg K) hK_hi 2
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    rw [hNδ_sq]
    calc (K : ℝ) ^ 2 / ((1 / 256 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) / ((1 / 256 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hK_sq (by positivity)
      _ = 256 := by field_simp [hpos.ne']
  have hK_le_Ksq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
    by_cases hK0 : K = 0
    · simp [hK0]
    · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero hK0
      nlinarith
  have hrem_mid : (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) ≤ 1024 + 1536 := by
    calc (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2)
        ≤ (10 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith
      _ = 10 * ((K : ℝ) ^ 2 / ((N : ℝ) ^ 2 * δ ^ 2)) := by ring
      _ ≤ 10 * 256 := mul_le_mul_of_nonneg_left hK_Nδ_sq (by norm_num)
      _ = 1024 + 1536 := by norm_num
  have hrem_ext : (6 * (K : ℝ) / (N : ℝ) ^ 2) * S_ext ≤ 6 * C_sq := by
    have hK_N : (K : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) ≤ (N : ℝ) ^ 2 := by
      calc (K : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ)
          ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hK_hi (by positivity)
        _ = (N : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        _ = (N : ℝ) ^ 2 := Real.rpow_natCast _ 2
    calc (6 * (K : ℝ) / (N : ℝ) ^ 2) * S_ext
        ≤ (6 * (K : ℝ) / (N : ℝ) ^ 2) * (C_sq * (N : ℝ) ^ (7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_ext (by positivity)
      _ = 6 * C_sq * (((K : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ)) / (N : ℝ) ^ 2) := by ring
      _ ≤ 6 * C_sq * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hN_pos)).mpr hK_N) (by positivity)
      _ = 6 * C_sq := mul_one _
  have hCrem0_le : C_rem0 ≤ C_rem0_bd := by
    dsimp only [C_rem0, C_rem0_bd]
    linarith [hKN_le, hrem_mid, hrem_ext]
  have hK_mono : ∀ {a b : ℝ} (p : ℕ), 0 ≤ a → a ≤ b →
      a * (max 1 (8 * a)) ^ p ≤ b * (max 1 (b / (1 / 8 : ℝ))) ^ p := by
    intro a b p ha0 hab
    rw [show b / (1 / 8 : ℝ) = 8 * b by ring]
    have hm_le : max 1 (8 * a) ≤ max 1 (8 * b) := max_le_max_left 1 (by linarith)
    exact mul_le_mul hab (pow_le_pow_left₀ (by positivity) hm_le p) (by positivity)
      (ha0.trans hab)
  have hCd1_nn : 0 ≤ C_d1 := by dsimp only [C_d1]; positivity
  have hCm1_nn : 0 ≤ C_m1 := by dsimp only [C_m1, C_rem0, C_d2]; positivity
  have hCm_nn : 0 ≤ C_m := by dsimp only [C_m]; positivity
  have hK1_le : K_1 ≤ K_1_bd := hK_mono (m - 2) hCd1_nn hCd1_le
  have hCm1_le : C_m1 ≤ C_m1_bd := add_le_add hCrem0_le hCd2_le
  have hK2_le : K_2 ≤ K_2_bd := hK_mono (m - 1) hCm1_nn hCm1_le
  have hCm_le : C_m ≤ 1 / 10 := by
    dsimp only [C_m]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hNz_ge
  have hK3_le : K_3 ≤ K_3_bd := hK_mono m hCm_nn hCm_le
  have hMX_nn : 0 ≤ M_X := by dsimp only [M_X]; positivity
  have hMX_le : M_X ≤ (N : ℝ) := by
    dsimp only [M_X]
    calc (K : ℝ) / ((N : ℝ) * zim) ≤ (K : ℝ) / 10 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by norm_num) hNz_ge
      _ ≤ (N : ℝ) := by linarith
  have hΔ_ge : 240 / (N : ℝ) ≤ Δ₀ := by
    have hCB_ge : (40 : ℝ) ≤ 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) := by
      have h1 : κ' / 2 ≤ 1 := by linarith [hκ'.2]
      have h2 : (0 : ℝ) < κ' / 2 := by linarith [hκ'.1]
      have h3 : (1 : ℝ) ≤ (κ' / 2) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg h2.le, ← one_div, one_le_div (Real.rpow_pos_of_pos h2 _)]
        exact Real.rpow_le_one h2.le h1 (by norm_num)
      linarith
    have hNpow_ge : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)
    dsimp only [Δ₀]
    rw [bulkRigidityScale_def]
    calc 240 / (N : ℝ) = 6 * 40 * (N : ℝ)⁻¹ := by ring
      _ ≤ 6 * (40 * (κ' / 2) ^ (-(1 / 3 : ℝ))) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hCB_ge (by norm_num))
            hNpow_ge (by positivity) (by positivity)
      _ = 6 * (40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by ring
  have hΔ_inv : 1 / Δ₀ ≤ (N : ℝ) := by
    calc 1 / Δ₀ ≤ 1 / (240 / (N : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hΔ_ge
      _ = (N : ℝ) / 240 := by field_simp [hN_pos.ne']
      _ ≤ (N : ℝ) := by linarith
  have hzim_inv : 1 / zim ≤ (N : ℝ) := by
    calc 1 / zim ≤ (N : ℝ) / 10 := by
          rw [div_le_div_iff₀ hz_im (by norm_num)]; linarith
      _ ≤ (N : ℝ) := by linarith
  have hE_wall_le : E_wall ≤ C_wall := by
    have hpref : 4 * (K : ℝ) / ((N : ℝ) ^ 2 * Δ₀ * zim) ≤ 4 * (N : ℝ) := by
      have hnum : (K : ℝ) * (1 / Δ₀) * (1 / zim) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) :=
        mul_le_mul (mul_le_mul hK_le_N hΔ_inv (by positivity) hN_pos.le)
          hzim_inv (by positivity) (by positivity)
      calc 4 * (K : ℝ) / ((N : ℝ) ^ 2 * Δ₀ * zim)
          = 4 * ((K : ℝ) * (1 / Δ₀) * (1 / zim)) / (N : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((N : ℝ) * (N : ℝ) * (N : ℝ)) / (N : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity)
        _ = 4 * (N : ℝ) := by field_simp [hN_pos.ne']
    have hN_pow : (N : ℝ) * (N : ℝ) ^ (m - 1) * (N : ℝ) ^ (-((m : ℝ) + 5)) =
        (N : ℝ) ^ (-(5 : ℝ)) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [← Real.rpow_natCast (N : ℝ) (m - 1), hm1,
        show (N : ℝ) * (N : ℝ) ^ ((m : ℝ) - 1) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((m : ℝ) - 1) by
          rw [Real.rpow_one],
        ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; ring
    have hN_neg5 : 4 * (N : ℝ) ^ (-(5 : ℝ)) ≤ 1 := by
      have h1 : (N : ℝ) ^ (-(5 : ℝ)) ≤ 1 / 4 := by
        rw [Real.rpow_neg hN_pos.le, ← one_div,
          one_div_le_one_div (by positivity) (by norm_num)]
        have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
        have := Real.rpow_le_rpow (by norm_num) hN16R (by norm_num : (0 : ℝ) ≤ 5)
        linarith [show (16 : ℝ) ≤ (16 : ℝ) ^ (5 : ℝ) by norm_num]
      linarith
    have hMX_pow : M_X ^ (m - 1) ≤ (N : ℝ) ^ (m - 1) :=
      pow_le_pow_left₀ hMX_nn hMX_le _
    dsimp only [E_wall]
    have hstep : (4 * (K : ℝ) / ((N : ℝ) ^ 2 * Δ₀ * zim)) * M_X ^ (m - 1) * C_wall * p_bad ≤
        (4 * (N : ℝ)) * (N : ℝ) ^ (m - 1) * C_wall * (N : ℝ) ^ (-((m : ℝ) + 5)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hpref hMX_pow (pow_nonneg hMX_nn _) (by positivity)) hCw)
        hp_bad hp_nn (by positivity)
    calc (4 * (K : ℝ) / ((N : ℝ) ^ 2 * Δ₀ * zim)) * M_X ^ (m - 1) * C_wall * p_bad
        ≤ (4 * (N : ℝ)) * (N : ℝ) ^ (m - 1) * C_wall * (N : ℝ) ^ (-((m : ℝ) + 5)) := hstep
      _ = (4 * ((N : ℝ) * (N : ℝ) ^ (m - 1) * (N : ℝ) ^ (-((m : ℝ) + 5)))) * C_wall := by ring
      _ = (4 * (N : ℝ) ^ (-(5 : ℝ))) * C_wall := by rw [hN_pow]
      _ ≤ 1 * C_wall := mul_le_mul_of_nonneg_right hN_neg5 hCw
      _ = C_wall := one_mul _
  have hE_tail_le : E_tail ≤ 1 := by
    have hMX_pow : M_X ^ (m + 1) ≤ (N : ℝ) ^ (m + 1) :=
      pow_le_pow_left₀ hMX_nn hMX_le _
    dsimp only [E_tail]
    calc M_X ^ (m + 1) * p_bad
        ≤ (N : ℝ) ^ (m + 1) * (N : ℝ) ^ (-((m : ℝ) + 5)) :=
          mul_le_mul hMX_pow hp_bad hp_nn (by positivity)
      _ = (N : ℝ) ^ (-(4 : ℝ)) := by
          rw [← Real.rpow_natCast (N : ℝ) (m + 1), Nat.cast_add, Nat.cast_one,
            ← Real.rpow_add hN_pos]
          congr 1; ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1R (by norm_num)
  have hsum_nn : 0 ≤ K_1_bd + K_2_bd + K_3_bd + C_wall + 1 := by
    dsimp only [K_1_bd, K_2_bd, K_3_bd, C_m1_bd, C_rem0_bd, C_d1_bd, C_d2_bd]
    positivity
  linarith [hK1_le, hK2_le, hK3_le, hE_wall_le, hE_tail_le]

private lemma locX_pow_integral_le_of_extRigid {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (N₀ : ℕ) (C_X : ℝ), 16 ≤ N₀ ∧ 0 < C_X ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
        ∀ {E_z : ℝ},
          (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
            min (E_z - classicalIncLoc N (blockLeftIdx ha hN).1)
              (classicalIncLoc N (blockRightIdx hN).1 - E_z) →
        ∀ (z : ℂ), z.re = E_z → 0 < z.im → 10 ≤ (N : ℝ) * z.im →
          let δ : ℝ := (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
          Integrable (fun u ↦ (locX N K E_z δ z u) ^ (m + 1))
            (goeCondBlockMeasure ha hN y) ∧
          ∫ u, (locX N K E_z δ z u) ^ (m + 1) ∂(goeCondBlockMeasure ha hN y) ≤ C_X := by
  obtain ⟨N_ext, C_sq, _C_ext, _hNext_ge, hCsq_pos, _hCext_pos, hext⟩ :=
    norm_extStieltjes_le hκ' hτ_pos hτ_le
  obtain ⟨N_rig, hN_rig⟩ :=
    uniform_condBlock_rigidity_pow (D := (m : ℝ) + 10) hκ' hτ_pos hτ_le (by linarith)
  obtain ⟨C_wall, hCw_pos, hCw_bd⟩ := exists_bound_abs_wallExpDeriv
  set C_rem0 : ℝ := 1 + 1024 + 1536 + 6 * C_sq
  set C_d1 : ℝ := 16384 * (m : ℝ) + 24576
  set C_d2 : ℝ := ((m : ℝ) + 1) / 50
  set C_m1 : ℝ := C_rem0 + C_d2
  set K_1 : ℝ := C_d1 * (max 1 (C_d1 / (1 / 8 : ℝ))) ^ (m - 2)
  set K_2 : ℝ := C_m1 * (max 1 (C_m1 / (1 / 8 : ℝ))) ^ (m - 1)
  set K_3 : ℝ := (1 / 10 : ℝ) * (max 1 ((1 / 10 : ℝ) / (1 / 8 : ℝ))) ^ m
  set C_X : ℝ := 2 * (K_1 + K_2 + K_3 + C_wall + 1)
  have hCX_pos : 0 < C_X := by positivity
  refine ⟨max 16 (max N_ext N_rig), C_X, le_max_left _ _, hCX_pos, ?_⟩
  intro N a K ha hN hN_ge ha_lo haK_hi hK_hi y hy E_z hsep_ez z hz_re hz_im hNz_ge δ
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_ext : N_ext ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_rig' : N_rig ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge
  have haK_hi' : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast haK_hi
  have hδ_eq : δ = (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := rfl
  have hδ : 0 < δ := by rw [hδ_eq]; positivity
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy).1
  set Δ₀ : ℝ := 6 * bulkRigidityScale N κ' τ
  have hΔ : 0 < Δ₀ := by
    have hκ'_pos : 0 < κ' := hκ'.1
    dsimp only [Δ₀]
    rw [bulkRigidityScale_def]
    positivity
  obtain ⟨hsep_ext, hsq_ext, _⟩ :=
    hext N a K ha hN hN_ext ha_lo haK_hi hK_hi hy hsep_ez z hz_re hz_im
  have hsep : ∀ r : BlockExt N a K, 3 * δ ≤ |y r - E_z| := fun r ↦ by
    rw [hδ_eq]
    linarith [hsep_ext r]
  have hrig_prob := hN_rig N a K ha hN hN_rig' ha_lo haK_hi' hK_hi y hy
  have hp_bad_le :
      (goeCondBlockMeasure ha hN y).real
          {u : Fin K → ℝ | ∃ j : Fin K,
            Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
        (N : ℝ) ^ (-((m : ℝ) + 5)) := by
    have hΔ_half : Δ₀ / 2 = 3 * bulkRigidityScale N κ' τ := by
      dsimp only [Δ₀]; ring
    rw [hΔ_half, show -((m : ℝ) + 5) = -(((m : ℝ) + 10) - 5) by ring]
    exact hrig_prob
  obtain ⟨hX_int, hX_le⟩ :=
    PaperLib.Probability.RandomMatrixUniversality.locX_pow_integral_le
      (E_z := E_z) (δ := δ) (Δ₀ := Δ₀) hm ha hN hy_ch hδ hΔ hz_re hz_im hsep
      hCw_pos.le hCw_bd
  refine ⟨hX_int, hX_le.trans ?_⟩
  exact locX_symbolic_bound_le hm hN16 hK_hi hκ' hτ_pos hz_im hNz_ge hCsq_pos.le hCw_pos.le
    (Finset.sum_nonneg fun _ _ ↦ by positivity) measureReal_nonneg hsq_ext hp_bad_le

/-- Uniform `(k + 1)`-th moment bound for `imResBlk` under `goeCondBlockMeasure ha hN y`
for all exterior configurations `y ∈ extRigidEvent N a K τ`. -/
theorem goeCondBlockMeasure_imResBlk_pow_le {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100) (k : ℕ) {ρ₀ η R : ℝ}
    (hρ : 0 < ρ₀) (hη : 0 < η) (_hR : 0 ≤ R) :
    ∃ (N₀ : ℕ) (C_mom : ℝ), 16 ≤ N₀ ∧ 0 < C_mom ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
        ∀ {E' x_val : ℝ}, |x_val| ≤ R →
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) ≤
          min (E' - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E') →
        Integrable (fun u ↦ (imResBlk ρ₀ N K x_val η E' u) ^ (k + 1))
          (goeCondBlockMeasure ha hN y) ∧
        ∫ u, (imResBlk ρ₀ N K x_val η E' u) ^ (k + 1)
          ∂(goeCondBlockMeasure ha hN y) ≤ C_mom := by
  let m : ℕ := max 2 k
  have hm2 : 2 ≤ m := le_max_left 2 k
  have hkm : k ≤ m := le_max_right 2 k
  obtain ⟨N₀, C_X, hN0_16, hCX_pos, hlocX⟩ :=
    locX_pow_integral_le_of_extRigid hκ' hτ_pos hτ_le m hm2
  set η₁ : ℝ := max η (10 * ρ₀)
  have hη₁_ge : η ≤ η₁ := le_max_left _ _
  have hη₁_10 : 10 * ρ₀ ≤ η₁ := le_max_right _ _
  have hη₁_pos : 0 < η₁ := lt_of_lt_of_le hη hη₁_ge
  set C_scale : ℝ := (2 * (η₁ / η)) ^ (k + 1)
  set C_const : ℝ := 1 + (256 * η₁ / ρ₀) ^ (k + 1)
  set C_mom : ℝ := C_scale * (C_X + C_const)
  have hCs_pos : 0 < C_scale := by positivity
  have hCc_pos : 0 < C_const := by positivity
  have hCm_pos : 0 < C_mom := by positivity
  refine ⟨N₀, C_mom, hN0_16, hCm_pos, ?_⟩
  intro N a K ha hN hN_ge ha_lo haK_hi hK_hi y hy E' x_val hx hsep
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy).1
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy_ch
  have him_cont : Continuous (fun u : Fin K → ℝ ↦ imResBlk ρ₀ N K x_val η E' u) :=
    (continuous_imResBlk ρ₀ N K x_val hη.ne').comp (continuous_const.prodMk continuous_id)
  have him_bd : ∀ u : Fin K → ℝ,
      imResBlk ρ₀ N K x_val η E' u ≤ (K : ℝ) * (ρ₀ / η) := fun u ↦ by
    rw [imResBlk_def]
    calc ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N x_val η E' (u j)
        ≤ ∑ _j ∈ blkInSet K, (ρ₀ / η) :=
          Finset.sum_le_sum fun j _ ↦ lorentzTerm_le hρ.le hη N x_val E' (u j)
      _ = ((blkInSet K).card : ℝ) * (ρ₀ / η) := by simp
      _ ≤ (K : ℝ) * (ρ₀ / η) := by
          gcongr
          have hc : (blkInSet K).card ≤ (Finset.univ : Finset (Fin K)).card :=
            Finset.card_le_univ _
          simpa using hc
  have him_int : Integrable (fun u ↦ (imResBlk ρ₀ N K x_val η E' u) ^ (k + 1))
      (goeCondBlockMeasure ha hN y) :=
    Integrable.of_bound (him_cont.pow (k + 1)).aestronglyMeasurable
      (((K : ℝ) * (ρ₀ / η)) ^ (k + 1))
      (ae_of_all _ fun u ↦ by
        have hnn := imResBlk_nonneg hρ.le hη.le N K x_val E' u
        rw [Real.norm_of_nonneg (pow_nonneg hnn _)]
        exact pow_le_pow_left₀ hnn (him_bd u) _)
  refine ⟨him_int, ?_⟩
  set η₀ : ℝ := η₁ / ((N : ℝ) * ρ₀)
  set E_z : ℝ := E' + x_val / ((N : ℝ) * ρ₀)
  set z : ℂ := (E_z : ℂ) + Complex.I * (η₀ : ℂ)
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; positivity
  have hz_re : z.re = E_z := by simp [z]
  have hz_im : z.im = η₀ := by simp [z]
  have hNz_ge : 10 ≤ (N : ℝ) * z.im := by
    rw [hz_im]
    have heq : (N : ℝ) * (η₁ / ((N : ℝ) * ρ₀)) = η₁ / ρ₀ := by
      field_simp [hN_pos.ne', hρ.ne']
    rw [heq, le_div_iff₀ hρ]
    linarith [hη₁_10]
  have hsep_z : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      min (E_z - classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockRightIdx hN).1 - E_z) := by
    have hx_div : |x_val / ((N : ℝ) * ρ₀)| ≤ R / ((N : ℝ) * ρ₀) := by
      rw [abs_div, abs_of_pos (mul_pos hN_pos hρ)]
      exact div_le_div_of_nonneg_right hx (by positivity)
    have h1 := (abs_le.mp hx_div).1
    have h2 := (abs_le.mp hx_div).2
    have hL := le_trans hsep (min_le_left _ _)
    have hR' := le_trans hsep (min_le_right _ _)
    refine le_min ?_ ?_ <;> [dsimp only [E_z]; dsimp only [E_z]] <;> linarith
  have hX_res := hlocX N a K ha hN hN_ge ha_lo haK_hi hK_hi hy hsep_z z hz_re
    (hz_im.symm ▸ hη₀_pos) hNz_ge
  obtain ⟨hX_int, hX_le⟩ := hX_res
  set δ : ℝ := (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
  have hpt : ∀ u : Fin K → ℝ,
      (imResBlk ρ₀ N K x_val η E' u) ^ (k + 1) ≤
        C_scale * ((locX N K E_z δ z u) ^ (m + 1) + C_const) := fun u ↦ by
    have hloc := imResBlk_le_locX (ρ₀ := ρ₀) (η := η) (x_val := x_val) (E' := E')
      hN1 hρ hη hK_hi u
    dsimp only at hloc
    have him_nn := imResBlk_nonneg hρ.le hη.le N K x_val E' u
    have hX_nn := locX_nonneg (N := N) (E_z := E_z) (δ := δ) (z := z)
      (hz_im.symm ▸ hη₀_pos).le u
    have hB_nn : (0 : ℝ) ≤ 256 * η₁ / ρ₀ := by positivity
    have hp1 : (imResBlk ρ₀ N K x_val η E' u) ^ (k + 1) ≤
        ((η₁ / η) * (locX N K E_z δ z u + 256 * η₁ / ρ₀)) ^ (k + 1) :=
      pow_le_pow_left₀ him_nn hloc (k + 1)
    have hp2 : ((η₁ / η) * (locX N K E_z δ z u + 256 * η₁ / ρ₀)) ^ (k + 1) =
        (η₁ / η) ^ (k + 1) * (locX N K E_z δ z u + 256 * η₁ / ρ₀) ^ (k + 1) :=
      mul_pow _ _ _
    have hp3 := add_pow_le_two_pow_mul hX_nn hB_nn (k + 1)
    have hp4 : (locX N K E_z δ z u) ^ (k + 1) ≤ 1 + (locX N K E_z δ z u) ^ (m + 1) :=
      pow_le_one_add_pow_of_le hX_nn (Nat.succ_le_succ hkm)
    calc (imResBlk ρ₀ N K x_val η E' u) ^ (k + 1)
        ≤ (η₁ / η) ^ (k + 1) * (locX N K E_z δ z u + 256 * η₁ / ρ₀) ^ (k + 1) := by
          linarith [hp1, hp2]
      _ ≤ (η₁ / η) ^ (k + 1) * (2 ^ (k + 1) * ((locX N K E_z δ z u) ^ (k + 1) +
            (256 * η₁ / ρ₀) ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left hp3 (by positivity)
      _ = C_scale * ((locX N K E_z δ z u) ^ (k + 1) + (256 * η₁ / ρ₀) ^ (k + 1)) := by
          dsimp only [C_scale]; rw [mul_pow]; ring
      _ ≤ C_scale * ((locX N K E_z δ z u) ^ (m + 1) + C_const) := by
          dsimp only [C_const]
          refine mul_le_mul_of_nonneg_left ?_ hCs_pos.le
          linarith [hp4]
  have hrhs_int : Integrable
      (fun u ↦ C_scale * ((locX N K E_z δ z u) ^ (m + 1) + C_const))
      (goeCondBlockMeasure ha hN y) :=
    (hX_int.add (integrable_const C_const)).const_mul C_scale
  calc ∫ u, (imResBlk ρ₀ N K x_val η E' u) ^ (k + 1) ∂(goeCondBlockMeasure ha hN y)
      ≤ ∫ u, C_scale * ((locX N K E_z δ z u) ^ (m + 1) + C_const)
          ∂(goeCondBlockMeasure ha hN y) :=
        integral_mono him_int hrhs_int hpt
    _ = C_scale * (∫ u, (locX N K E_z δ z u) ^ (m + 1) ∂(goeCondBlockMeasure ha hN y) +
          C_const) := by
        rw [integral_const_mul, integral_add hX_int (integrable_const C_const),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ C_scale * (C_X + C_const) := by gcongr

/-- Quantitative `C_cap / M₀` smooth-cap truncation comparison for conditional GOE block
expectations of `blockResProd` on `extRigidEvent`. -/
theorem abs_integral_blockResProd_sub_cap_le {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100) {k : ℕ} (hk : 1 ≤ k) {ρ₀ η R : ℝ}
    (hρ : 0 < ρ₀) (hη : 0 < η) (hR : 0 ≤ R) :
    ∃ (N₀ : ℕ) (C_cap : ℝ), 16 ≤ N₀ ∧ 0 < C_cap ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {M₀ M₁ : ℝ}, 0 < M₀ → M₀ ≤ M₁ →
        ∀ {E' : ℝ},
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) ≤
          min (E' - classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1 - E') →
        |(∫ u, blockResProd ρ₀ N K k x η M₁ E' u ∂(goeCondBlockMeasure ha hN y)) -
         (∫ u, blockResProd ρ₀ N K k x η M₀ E' u ∂(goeCondBlockMeasure ha hN y))| ≤
          C_cap / M₀ := by
  obtain ⟨N₀, C_mom, hN0_16, hCm_pos, hmom⟩ :=
    goeCondBlockMeasure_imResBlk_pow_le hκ' hτ_pos hτ_le k hρ hη hR
  set C_cap : ℝ := 2 * (k : ℝ) ^ 2 * C_mom
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hCc_pos : 0 < C_cap := by positivity
  refine ⟨N₀, C_cap, hN0_16, hCc_pos, ?_⟩
  intro N a K ha hN hN_ge ha_lo haK_hi hK_hi y hy x hx M₀ M₁ hM₀ hM₀₁ E' hsep
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy).1
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy_ch
  exact abs_integral_blockResProd_sub_cap_of_moment_le hρ.le hη hM₀ hM₀₁ hk x E' fun r ↦
    hmom N a K ha hN hN_ge ha_lo haK_hi hK_hi hy (hx r) hsep

end ProbabilityTheory
