/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.Defs
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.ZeroFreeBase

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Classical Zero-Free Region and Logarithmic-Derivative Bound for `dedekindZetaC`

Using the Blaschke–Borel–Carathéodory–Landau lemmas, 3-4-1 inequality, and vertical-strip growth
bounds from `ZeroFreeBase`, this module proves the classical de la Vallée Poussin zero-free region
`σ > 1 - C / log (|t| + 3)` and the `O((log (|t| + 3)) ^ 2)` logarithmic-derivative bound on
`σ ≥ 1 - α * C / log (|t| + 3)` (`|t| ≥ 1`) for `dedekindZetaC K`.

## Main declarations

* `TauCeti.LFunctions.exists_zero_free_and_logDeriv_bound_dedekindZetaC`
-/

public noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField Set Topology
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped BigOperators ComplexConjugate NumberField Real nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

section DedekindZetaZfr

variable {K : Type*} [Field K] [NumberField K]

/-- Pure real-arithmetic contradiction engine for the 3-4-1 + Blaschke zero-free region. -/
theorem zfr_three_four_one_contradiction
    {B_fac C₀ C_341 S₀ L H η σ β M_bd a₀ a₁ a₂ : ℝ} {d : ℕ}
    (hB : 4 ≤ B_fac) (hC₀ : 1 ≤ C₀) (hC341 : 0 ≤ C_341)
    (hS₀_def : S₀ = 200 * (Real.log B_fac + (d : ℝ) + 2) + 3 * C₀ + C_341 + 100)
    (hL_def : L = (S₀ + 1000) ^ 2)
    (hlogH : 1 ≤ Real.log H)
    (hη_def : η = (1 / L) / Real.log H)
    (hσ_def : σ = 1 + η)
    (hβ_lt : β < 1)
    (hβ_lo : 1 - (1 / (8 * L)) / Real.log H < β)
    (hlogM : Real.log M_bd ≤ (Real.log B_fac + (d : ℝ) + 1 + Real.log L) * Real.log H)
    (hB0 : a₀ ≤ 1 / η + C₀)
    (hB1 : a₁ + (1 / (σ - β) - 16 * (σ - β)) ≤ 8 * Real.log M_bd / (1 / 4))
    (hB2 : a₂ ≤ 8 * Real.log M_bd / (1 / 4))
    (h341 : 0 ≤ 3 * a₀ + 4 * a₁ + a₂ + C_341) : False := by
  have hlogB : 0 ≤ Real.log B_fac := Real.log_nonneg (by linarith)
  have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hS₀_ge : 100 ≤ S₀ := by linarith
  have hL_ge : 1000000 ≤ L := by rw [hL_def]; nlinarith
  have hL_pos : 0 < L := by linarith
  have hlogH_pos : 0 < Real.log H := by linarith
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  have hη_le : η ≤ 1 / 16 := by
    rw [hη_def, div_le_iff₀ hlogH_pos]
    have : 1 / L ≤ 1 / 16 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
    linarith
  have hlogL_le : Real.log L ≤ 2 * (S₀ + 1000) := by
    have h1 : Real.log (S₀ + 1000) ≤ S₀ + 1000 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [hL_def, Real.log_pow]; push_cast; linarith
  have hη8 : (1 / (8 * L)) / Real.log H = (1 / 8 : ℝ) * η := by
    rw [hη_def]; field_simp [hL_pos.ne', hlogH_pos.ne']
  have hgap : σ - β < (9 / 8 : ℝ) * η := by linarith
  have hσβ_pos : 0 < σ - β := by linarith
  have hσβ_le : σ - β ≤ 1 := by linarith
  have h4div : 32 / (9 * η) < 4 / (σ - β) := by
    rw [div_lt_div_iff₀ (by positivity) hσβ_pos]; nlinarith
  have h4div' : 32 / (9 * η) < 4 * (1 / (σ - β)) := by
    have : 4 / (σ - β) = 4 * (1 / (σ - β)) := by ring
    linarith
  have h3eta : 3 * (1 / η) = 3 / η := by ring
  have hdiv4 : 8 * Real.log M_bd / (1 / 4 : ℝ) = 32 * Real.log M_bd := by ring
  rw [hdiv4] at hB1 hB2
  have hupper : 32 / (9 * η) - 3 / η ≤ 160 * Real.log M_bd + 3 * C₀ + C_341 + 64 := by linarith
  have h59 : 32 / (9 * η) - 3 / η = (5 / 9 : ℝ) * L * Real.log H := by
    rw [hη_def]; field_simp [hL_pos.ne', hlogH_pos.ne']; ring
  have hS : 160 * (Real.log B_fac + (d : ℝ) + 1) + 3 * C₀ + C_341 + 64 ≤ S₀ := by linarith
  have h160 : 160 * Real.log M_bd ≤
      (160 * (Real.log B_fac + (d : ℝ) + 1) + 160 * Real.log L) * Real.log H := by
    have := mul_le_mul_of_nonneg_left hlogM (by norm_num : (0 : ℝ) ≤ 160); linarith
  have hc : 3 * C₀ + C_341 + 64 ≤ (3 * C₀ + C_341 + 64) * Real.log H :=
    le_mul_of_one_le_right (by linarith) hlogH
  have hcomb : (160 * (Real.log B_fac + (d : ℝ) + 1) + 160 * Real.log L +
      (3 * C₀ + C_341 + 64)) * Real.log H ≤ (S₀ + 160 * Real.log L) * Real.log H :=
    mul_le_mul_of_nonneg_right (by linarith) hlogH_pos.le
  have h2 : S₀ + 160 * Real.log L < (5 / 9 : ℝ) * L := by
    have hquad : S₀ + 320 * (S₀ + 1000) < (5 / 9 : ℝ) * (S₀ + 1000) ^ 2 := by nlinarith
    linarith [hL_def, hlogL_le, hquad]
  have h3 : (S₀ + 160 * Real.log L) * Real.log H < (5 / 9 : ℝ) * L * Real.log H :=
    mul_lt_mul_of_pos_right h2 hlogH_pos
  linarith

/-- Horizontal Borel–Carathéodory chain logarithmic-derivative bound on
`1 - α * (C_zf / log H) ≤ s.re < 3 / 2`. -/
theorem norm_logDeriv_le_of_horizontal_chain
    {F : ℂ → ℂ} {s : ℂ} {α C_zf H C_u K_m0 : ℝ} {d N : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hCzf_pos : 0 < C_zf) (hCzf_le : C_zf / Real.log 3 ≤ 1 / 4)
    (hH3 : 3 ≤ H) (hlog3 : 1 ≤ Real.log 3) (hCu_pos : 0 < C_u) (hKm0 : 2 ≤ K_m0)
    (hN_ge : Nat.ceil (16 / (1 - α)) ≤ N)
    (hs_lo : 1 - α * (C_zf / Real.log H) ≤ s.re) (hs_hi : s.re < 3 / 2)
    (hball_ok : ∀ σ_c : ℝ, 1 - α * (C_zf / Real.log H) ≤ σ_c → σ_c ≤ 3 / 2 →
      DifferentiableOn ℂ F (ball ((σ_c : ℂ) + (s.im : ℂ) * I)
        (((1 - α) / 4) * (C_zf / Real.log H))) ∧
      ∀ z ∈ ball ((σ_c : ℂ) + (s.im : ℂ) * I) (((1 - α) / 4) * (C_zf / Real.log H)),
        F z ≠ 0 ∧ ‖F z‖ ≤ C_u * H ^ d)
    (hstart_bd : ∀ σ₀ : ℝ, 1 + (((1 - α) / 4) * (C_zf / Real.log H)) / 4 ≤ σ₀ → σ₀ ≤ 3 / 2 →
      C_u * H ^ d / ‖F ((σ₀ : ℂ) + (s.im : ℂ) * I)‖ ≤ K_m0 * H ^ d * Real.log H) :
    ‖logDeriv F s‖ ≤
      ((24 * (3 : ℝ) ^ N * (Real.log K_m0 + (d : ℝ) + 1)) * (4 / ((1 - α) * C_zf))) *
        (Real.log H) ^ 2 := by
  have hlogH_ge1 : (1 : ℝ) ≤ Real.log H := hlog3.trans (Real.log_le_log (by norm_num) hH3)
  set η : ℝ := C_zf / Real.log H
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 4 := by
    calc η = C_zf / Real.log H := rfl
      _ ≤ C_zf / Real.log 3 := div_le_div_of_nonneg_left hCzf_pos.le (by linarith)
          (Real.log_le_log (by norm_num) hH3)
      _ ≤ 1 / 4 := hCzf_le
  set r : ℝ := ((1 - α) / 4) * η
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 16 := by dsimp only [r]; nlinarith
  set M_base : ℝ := K_m0 * H ^ d * Real.log H
  have hMbase_ge2 : 2 ≤ M_base := by
    have h1 : K_m0 ≤ K_m0 * H ^ d :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    have h2 : K_m0 * H ^ d ≤ M_base := le_mul_of_one_le_right (by positivity) hlogH_ge1
    linarith
  have hlogMbase_le : Real.log M_base ≤ (Real.log K_m0 + (d : ℝ) + 1) * Real.log H := by
    have hlog_eq : Real.log M_base =
        Real.log K_m0 + (d : ℝ) * Real.log H + Real.log (Real.log H) := by
      dsimp only [M_base]
      rw [Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hloglog : Real.log (Real.log H) ≤ Real.log H :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlogK_nn : 0 ≤ Real.log K_m0 := Real.log_nonneg (by linarith)
    rw [hlog_eq]; nlinarith
  have hs_eq : ((s.re : ℂ) + (s.im : ℂ) * I) = s := by apply Complex.ext <;> simp
  rcases le_or_gt (1 + r / 4) s.re with hge_r4 | hlt_r4
  · obtain ⟨hdiff, hF⟩ := hball_ok s.re hs_lo hs_hi.le
    rw [hs_eq] at hdiff hF
    have hbound_s : ∀ z ∈ ball s r, ‖F z / F s‖ ≤ M_base := fun z hz ↦ by
      rw [norm_div]
      have hst := hstart_bd s.re hge_r4 hs_hi.le
      rw [hs_eq] at hst
      exact (div_le_div_of_nonneg_right (hF z hz).2 (norm_nonneg _)).trans hst
    have hld := norm_logDeriv_le_of_zero_free_ball hr_pos hMbase_ge2 hdiff
      (fun z hz ↦ (hF z hz).1) hbound_s (mem_closedBall_self (by positivity))
    have h3N : (1 : ℝ) ≤ (3 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hlogK_nn : 0 ≤ Real.log K_m0 := Real.log_nonneg (by linarith)
    calc ‖logDeriv F s‖ ≤ 24 * Real.log M_base / r := hld
      _ ≤ 24 * ((Real.log K_m0 + (d : ℝ) + 1) * Real.log H) / r := by gcongr
      _ = (24 * (Real.log K_m0 + (d : ℝ) + 1)) * (4 / ((1 - α) * C_zf)) * (Real.log H) ^ 2 := by
          dsimp only [r, η]
          field_simp [show 1 - α ≠ 0 by linarith, hCzf_pos.ne', show Real.log H ≠ 0 by linarith]
      _ ≤ ((24 * (3 : ℝ) ^ N * (Real.log K_m0 + (d : ℝ) + 1)) * (4 / ((1 - α) * C_zf))) *
            (Real.log H) ^ 2 := by
          have hpos_fac : 0 ≤ 24 * (Real.log K_m0 + (d : ℝ) + 1) * (4 / ((1 - α) * C_zf)) := by
            positivity
          have hmul : 24 * (Real.log K_m0 + (d : ℝ) + 1) * (4 / ((1 - α) * C_zf)) ≤
              (3 : ℝ) ^ N * (24 * (Real.log K_m0 + (d : ℝ) + 1) * (4 / ((1 - α) * C_zf))) :=
            le_mul_of_one_le_left hpos_fac h3N
          exact (mul_le_mul_of_nonneg_right hmul (sq_nonneg _)).trans_eq (by ring)
  · set k : ℕ := Nat.ceil ((1 + r / 4 - s.re) / (r / 2)) with hk_def
    have hk_le_N : k ≤ N := by
      have h1 : (1 + r / 4 - s.re) / (r / 2) ≤ 16 / (1 - α) := by
        have hnum : 1 + r / 4 - s.re ≤ α * η + r / 4 := by linarith
        calc (1 + r / 4 - s.re) / (r / 2)
            ≤ (α * η + r / 4) / (r / 2) := div_le_div_of_nonneg_right hnum (by positivity)
          _ = 2 * α * η / r + 1 / 2 := by field_simp [hr_pos.ne']; ring
          _ = 8 * α / (1 - α) + 1 / 2 := by
              dsimp only [r]; field_simp [show 1 - α ≠ 0 by linarith, hη_pos.ne']; ring
          _ ≤ 16 / (1 - α) := by
              have hdiff_eq : (16 : ℝ) / (1 - α) - (8 * α / (1 - α) + 1 / 2) =
                  (16 - 8 * α - (1 - α) / 2) / (1 - α) := by
                field_simp [show 1 - α ≠ 0 by linarith]; ring
              have hdiff_nn : 0 ≤ (16 - 8 * α - (1 - α) / 2) / (1 - α) :=
                div_nonneg (by linarith) (by linarith)
              linarith
      exact (Nat.ceil_mono h1).trans hN_ge
    have hpos_diff : 0 < 1 + r / 4 - s.re := by linarith
    have hceil_k : (1 + r / 4 - s.re) / (r / 2) ≤ (k : ℝ) := by rw [hk_def]; exact Nat.le_ceil _
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by
      have : (1 + r / 4 - s.re) / (r / 2) ≤ 0 := by rwa [hk0, Nat.cast_zero] at hceil_k
      linarith [div_pos hpos_diff (by positivity : 0 < r / 2)]
    set δ_step : ℝ := (1 + r / 4 - s.re) / (k : ℝ)
    have hδ_step_le : δ_step ≤ r / 2 := by
      dsimp only [δ_step]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk_pos)]
      rw [div_le_iff₀ (by positivity)] at hceil_k
      linarith
    have hδ_step_pos : 0 < δ_step := div_pos hpos_diff (Nat.cast_pos.mpr hk_pos)
    let σ_seq : ℕ → ℝ := fun j ↦ 1 + r / 4 - (j : ℝ) * δ_step
    let c : ℕ → ℂ := fun j ↦ (σ_seq j : ℂ) + (s.im : ℂ) * I
    have hσ_bounds (j : ℕ) (hj : j ≤ k) : 1 - α * η ≤ σ_seq j ∧ σ_seq j ≤ 3 / 2 := by
      have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
      have h1 : (j : ℝ) * δ_step ≤ 1 + r / 4 - s.re := by
        calc (j : ℝ) * δ_step ≤ (k : ℝ) * δ_step :=
              mul_le_mul_of_nonneg_right hj_le hδ_step_pos.le
          _ = 1 + r / 4 - s.re := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
      have hnn : 0 ≤ (j : ℝ) * δ_step := by positivity
      exact ⟨by dsimp only [σ_seq]; linarith, by dsimp only [σ_seq]; linarith⟩
    have hck_eq : c k = s := by
      have hσk : σ_seq k = s.re := by
        dsimp only [σ_seq, δ_step]
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]; ring
      apply Complex.ext
      · change ((σ_seq k : ℂ) + (s.im : ℂ) * I).re = s.re; simp [hσk]
      · change ((σ_seq k : ℂ) + (s.im : ℂ) * I).im = s.im; simp
    have hbase_bd : C_u * H ^ d / ‖F (c 0)‖ ≤ M_base := by
      have hc0 : c 0 = ((1 + r / 4 : ℝ) : ℂ) + (s.im : ℂ) * I := by
        dsimp only [c, σ_seq]; simp
      rw [hc0]
      exact hstart_bd (1 + r / 4) le_rfl (by linarith)
    have hchain_bd := borelCaratheodory_ratio_chain (F := F) (r := r)
      (U := C_u * H ^ d) hr_pos (by positivity) (k := k) (c := c) (M₀ := M_base) hMbase_ge2
      (fun j hj ↦ (hball_ok (σ_seq j) (hσ_bounds j hj).1 (hσ_bounds j hj).2).1)
      (fun j hj ↦ (hball_ok (σ_seq j) (hσ_bounds j hj).1 (hσ_bounds j hj).2).2)
      (fun j _ ↦ by
        rw [mem_closedBall, dist_eq_norm]
        have hσ_diff : σ_seq (j + 1) - σ_seq j = -δ_step := by
          dsimp only [σ_seq]; push_cast; ring
        have hdiff : c (j + 1) - c j = ((-δ_step : ℝ) : ℂ) := by
          apply Complex.ext
          · change (((σ_seq (j + 1) : ℂ) + (s.im : ℂ) * I) -
              ((σ_seq j : ℂ) + (s.im : ℂ) * I)).re = ((-δ_step : ℝ) : ℂ).re
            simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
              mul_one, sub_self, add_zero]
            exact hσ_diff
          · change (((σ_seq (j + 1) : ℂ) + (s.im : ℂ) * I) -
              ((σ_seq j : ℂ) + (s.im : ℂ) * I)).im = ((-δ_step : ℝ) : ℂ).im
            simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
              mul_one, zero_add, add_zero, sub_self]
        rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_step_pos]
        exact hδ_step_le)
      hbase_bd
    rw [hck_eq] at hchain_bd
    obtain ⟨hdiff_s, hF_s⟩ := hball_ok s.re hs_lo hs_hi.le
    rw [hs_eq] at hdiff_s hF_s
    set Mk : ℝ := M_base ^ (3 ^ k)
    have hMk_ge2 : 2 ≤ Mk :=
      hMbase_ge2.trans (le_self_pow₀ (by linarith) (pow_ne_zero k (by norm_num)))
    have hbound_s : ∀ z ∈ ball s r, ‖F z / F s‖ ≤ Mk := fun z hz ↦ by
      rw [norm_div]
      exact (div_le_div_of_nonneg_right (hF_s z hz).2 (norm_nonneg _)).trans hchain_bd
    have hld := norm_logDeriv_le_of_zero_free_ball hr_pos hMk_ge2 hdiff_s
      (fun z hz ↦ (hF_s z hz).1) hbound_s (mem_closedBall_self (by positivity))
    have h3k_le : ((3 ^ k : ℕ) : ℝ) ≤ (3 : ℝ) ^ N := by
      rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by norm_num) hk_le_N
    have hlogMk : Real.log Mk ≤ (3 : ℝ) ^ N * ((Real.log K_m0 + (d : ℝ) + 1) * Real.log H) := by
      dsimp only [Mk]
      rw [Real.log_pow]
      exact mul_le_mul h3k_le hlogMbase_le (Real.log_nonneg (by linarith)) (by positivity)
    calc ‖logDeriv F s‖ ≤ 24 * Real.log Mk / r := hld
      _ ≤ 24 * ((3 : ℝ) ^ N * ((Real.log K_m0 + (d : ℝ) + 1) * Real.log H)) / r := by gcongr
      _ = ((24 * (3 : ℝ) ^ N * (Real.log K_m0 + (d : ℝ) + 1)) * (4 / ((1 - α) * C_zf))) *
            (Real.log H) ^ 2 := by
          dsimp only [r, η]
          field_simp [show 1 - α ≠ 0 by linarith, hCzf_pos.ne', show Real.log H ≠ 0 by linarith]

/-! ### 4. Classical Zero-Free Region and Logarithmic-Derivative Bound for `dedekindZetaC K` -/

private theorem exists_zero_free_dedekindZetaC :
    ∃ C > (0 : ℝ), C / Real.log 3 ≤ 1 / 4 ∧
      (∀ s : ℂ, 1 - C / Real.log (|s.im| + 3) < s.re → s ≠ 1 → dedekindZetaC K s ≠ 0) := by
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_inv_norm_LSeries_unitary_le (K := K)
  obtain ⟨C₀, hC₀_ge1, hC₀⟩ := exists_neg_re_logDeriv_dedekindZetaC_real_le (K := K)
  obtain ⟨C_gr, hCgr_pos, hCgr⟩ := exists_norm_dedekindZetaC_le_away_from_one (K := K)
  obtain ⟨C_341, hC341_nn, h341⟩ :=
    three_four_one_unitaryHeckeL (K := K) (1 : HeckeCharacter K) HeckeCharacter.shift_one
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
  set d : ℕ := Module.finrank ℚ K + 2
  set B_fac : ℝ := max (C_gr * (2 : ℝ) ^ d * C_inv * 64) 4
  have hB_ge4 : 4 ≤ B_fac := le_max_right _ _
  set S₀ : ℝ := 200 * (Real.log B_fac + (d : ℝ) + 2) + 3 * C₀ + C_341 + 100
  have hS₀_ge : 100 ≤ S₀ := by
    have hlogB : 0 ≤ Real.log B_fac := Real.log_nonneg (by linarith)
    have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    dsimp only [S₀]; linarith
  set L : ℝ := (S₀ + 1000) ^ 2
  have hL_ge : 1000000 ≤ L := by dsimp only [L]; nlinarith
  obtain ⟨G, hG_an, hG1, hG_eq⟩ := exists_analyticOnNhd_sub_one_mul_dedekindZetaC (K := K)
  have hG_ne_line : ∀ t ∈ Set.Icc (-1 : ℝ) 1, G ((1 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t _
    by_cases ht0 : t = 0
    · rw [ht0, Complex.ofReal_zero, zero_mul, add_zero, hG1]
      exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
    · have hs1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦
        ht0 (by simpa using congrArg Complex.im h)
      rw [← hG_eq _ (by simp) hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (dedekindZetaC_ne_zero_of_one_le_re (by simp) hs1)
  have hε_ex : ∃ ε > (0 : ℝ), ε ≤ 1 / 4 ∧
      ∀ s : ℂ, 1 - ε ≤ s.re → s.re ≤ 1 → |s.im| ≤ 1 → s ≠ 1 → dedekindZetaC K s ≠ 0 := by
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ G z ≠ 0} := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hz0, hGz⟩
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz0,
        (hG_an z hz0).continuousAt.eventually_ne hGz] with w hw1 hw2
      exact ⟨hw1, hw2⟩
    have hcomp : IsCompact ((fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hsub : (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-1 : ℝ) 1 ⊆
        {z : ℂ | 0 < z.re ∧ G z ≠ 0} := by
      rintro z ⟨t, ht, rfl⟩
      exact ⟨by simp, hG_ne_line t ht⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hcomp.exists_thickening_subset_open hopen hsub
    refine ⟨min (δ / 2) (1 / 4), by positivity, min_le_right _ _, fun s hs_lo hs_hi him hs1 ↦ ?_⟩
    have hs_thick : s ∈ Metric.thickening δ
        ((fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-1 : ℝ) 1) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(1 : ℂ) + (s.im : ℂ) * I, ⟨s.im, abs_le.mp him, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : s - ((1 : ℂ) + (s.im : ℂ) * I) = ((s.re - 1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
      linarith
    have ⟨hs0, hGs⟩ := hδ_sub hs_thick
    intro h0
    rw [← hG_eq s hs0 hs1, h0, mul_zero] at hGs
    exact hGs rfl
  obtain ⟨ε, hε_pos, hε_le, hε_zf⟩ := hε_ex
  have hzf_large : ∀ s : ℂ, 1 - (1 / (8 * L)) / Real.log (|s.im| + 3) < s.re → 1 ≤ |s.im| →
      dedekindZetaC K s ≠ 0 := by
    intro ρ hρ_re hρ_im hρ0
    have hρ_lt1 : ρ.re < 1 := by
      by_contra h
      push Not at h
      have hne1 : ρ ≠ 1 := fun h1 ↦ by simp [h1] at hρ_im; linarith
      exact dedekindZetaC_ne_zero_of_one_le_re h hne1 hρ0
    set t : ℝ := ρ.im
    have ht1 : 1 ≤ |t| := hρ_im
    set H : ℝ := |t| + 3
    have hH4 : 4 ≤ H := by dsimp only [H]; linarith
    have hlogH_ge1 : (1 : ℝ) ≤ Real.log H :=
      hlog3_ge1.trans (Real.log_le_log (by norm_num) (by linarith))
    set η : ℝ := (1 / L) / Real.log H
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 16 := by
      dsimp only [η]
      rw [div_le_iff₀ (by linarith)]
      have : (1 : ℝ) / L ≤ 1 / 16 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    set σ : ℝ := 1 + η
    have hσ1 : 1 < σ := by linarith
    have hσ2 : σ ≤ 2 := by linarith
    have hball_bd (u : ℝ) (hu1 : 1 ≤ |u|) (hu2 : |u| ≤ 2 * |t|) :
        let s₀ : ℂ := (σ : ℂ) + (u : ℂ) * I
        AnalyticOnNhd ℂ (dedekindZetaC K) (closedBall s₀ (1 / 4)) ∧
        dedekindZetaC K s₀ ≠ 0 ∧
        (∀ z ∈ closedBall s₀ (1 / 4), ‖dedekindZetaC K z / dedekindZetaC K s₀‖ ≤
          B_fac * H ^ d / η) ∧
        (∀ r ∈ closedBall s₀ (1 / 8), dedekindZetaC K r = 0 → r.re < s₀.re) := by
      intro s₀
      have hs₀_re : s₀.re = σ := by simp [s₀]
      have hs₀_im : s₀.im = u := by simp [s₀]
      have hz_props : ∀ z ∈ closedBall s₀ (1 / 4),
          1 / 4 ≤ z.re ∧ 1 / 2 ≤ |z.im| ∧ |z.im| + 3 ≤ 2 * H := by
        intro z hz
        have hd : ‖z - s₀‖ ≤ 1 / 4 := by simpa only [mem_closedBall, dist_eq_norm] using hz
        have hre_d : |z.re - σ| ≤ 1 / 4 := by
          have := Complex.abs_re_le_norm (z - s₀)
          rw [sub_re, hs₀_re] at this; exact this.trans hd
        have him_d : |z.im - u| ≤ 1 / 4 := by
          have := Complex.abs_im_le_norm (z - s₀)
          rw [sub_im, hs₀_im] at this; exact this.trans hd
        have h1 : |u| - |z.im| ≤ |u - z.im| := abs_sub_abs_le_abs_sub u z.im
        rw [abs_sub_comm] at h1
        have h2 : |z.im| - |u| ≤ |z.im - u| := abs_sub_abs_le_abs_sub z.im u
        refine ⟨by linarith [(abs_le.mp hre_d).1], by linarith [(abs_le.mp him_d).2], ?_⟩
        dsimp only [H]; linarith [(abs_le.mp him_d).2]
      refine ⟨fun z hz ↦ analyticAt_dedekindZetaC_of_re_pos (by linarith [(hz_props z hz).1])
        (fun h ↦ by have := (hz_props z hz).2.1; simp [h] at this; linarith),
        dedekindZetaC_ne_zero_of_one_le_re (by rw [hs₀_re]; linarith)
          (fun h ↦ by have := congrArg Complex.re h; simp [s₀] at this; linarith),
        fun z hz ↦ ?_,
        fun r hr hr0 ↦ by
          by_contra hge; push Not at hge
          have hr_ne1 : r ≠ 1 := fun h ↦ by
            have := (hz_props r (closedBall_subset_closedBall (by norm_num) hr)).2.1
            simp [h] at this; linarith
          exact dedekindZetaC_ne_zero_of_one_le_re (by linarith [hs₀_re]) hr_ne1 hr0⟩
      obtain ⟨hz_re, hz_im, hz_H⟩ := hz_props z hz
      have hnum : ‖dedekindZetaC K z‖ ≤ C_gr * (2 * H) ^ d :=
        (hCgr z hz_re hz_im).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hz_H d) hCgr_pos.le)
      have hinv : ‖(dedekindZetaC K s₀)⁻¹‖ ≤ C_inv / η := by
        rw [← unitaryHeckeL_one, unitaryHeckeL_eq_LSeries _ _ (by rw [hs₀_re]; linarith)]
        have h := hCinv (unitaryHeckeWeight 1 HeckeCharacter.shift_one) (s := s₀)
          (by rw [hs₀_re]; linarith) (by rw [hs₀_re]; linarith)
        have hsub : s₀.re - 1 = η := by rw [hs₀_re]; dsimp only [σ]; ring
        rwa [hsub] at h
      rw [div_eq_mul_inv, norm_mul]
      calc ‖dedekindZetaC K z‖ * ‖(dedekindZetaC K s₀)⁻¹‖
          ≤ (C_gr * (2 * H) ^ d) * (C_inv / η) :=
            mul_le_mul hnum hinv (norm_nonneg _) (by positivity)
        _ = (C_gr * (2 : ℝ) ^ d * C_inv) * H ^ d / η := by rw [mul_pow]; ring
        _ ≤ B_fac * H ^ d / η := by
            gcongr
            have h1 : C_gr * (2 : ℝ) ^ d * C_inv ≤ C_gr * (2 : ℝ) ^ d * C_inv * 64 := by
              nlinarith [mul_pos (mul_pos hCgr_pos (pow_pos zero_lt_two d)) hCinv_pos]
            exact h1.trans (le_max_left _ _)
    set M_bd : ℝ := B_fac * H ^ d / η
    have hM_ge2 : 2 ≤ M_bd := by
      have hH_ge1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ (by linarith)
      have h1 : B_fac ≤ B_fac * H ^ d := le_mul_of_one_le_right (by linarith) hH_ge1
      have h2 : B_fac * H ^ d ≤ M_bd := by
        dsimp only [M_bd]; rw [le_div_iff₀ hη_pos]; nlinarith
      linarith
    have hlogM_le : Real.log M_bd ≤ (Real.log B_fac + (d : ℝ) + 1 + Real.log L) * Real.log H := by
      have hlog_eq : Real.log M_bd = Real.log B_fac + (d : ℝ) * Real.log H +
          Real.log L + Real.log (Real.log H) := by
        have hMeq : M_bd = B_fac * H ^ d * L * Real.log H := by
          dsimp only [M_bd, η]
          field_simp [show L ≠ 0 by linarith, show Real.log H ≠ 0 by linarith]
        rw [hMeq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hloglog : Real.log (Real.log H) ≤ Real.log H :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlogB_nn : 0 ≤ Real.log B_fac := Real.log_nonneg (by linarith)
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      rw [hlog_eq]
      nlinarith
    obtain ⟨h1_an, h1_ne, h1_bd, h1_zr⟩ := hball_bd t ht1 (by linarith [abs_nonneg t])
    obtain ⟨h2_an, h2_ne, h2_bd, h2_zr⟩ := hball_bd (2 * t)
      (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
      (by rw [abs_mul, abs_of_pos zero_lt_two])
    have hρ_in_ball : ρ ∈ closedBall ((σ : ℂ) + (t : ℂ) * I) (1 / 8) := by
      rw [mem_closedBall, dist_eq_norm]
      have hdiff : ρ - ((σ : ℂ) + (t : ℂ) * I) = ((ρ.re - σ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [t]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have h1 : (1 / (8 * L)) / Real.log H ≤ 1 / 16 := by
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (8 * L) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      linarith
    have h42 : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
    have hB1 := neg_re_logDeriv_le_of_analyticOnNhd_closedBall (R := 1 / 4) (by norm_num) hM_ge2
      h1_an h1_ne h1_bd (by rw [h42]; exact h1_zr) ρ (by rw [h42]; exact hρ_in_ball) hρ0
    have hB2 := neg_re_logDeriv_le_of_analyticOnNhd_closedBall_drop
      (R := 1 / 4) (by norm_num) hM_ge2 h2_an h2_ne h2_bd (by rw [h42]; exact h2_zr)
    have hs1_dist : ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ = σ - ρ.re := by
      have hdiff : ((σ : ℂ) + (t : ℂ) * I) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [t]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hre1 : (((σ : ℂ) + (t : ℂ) * I).re - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2 -
        (((σ : ℂ) + (t : ℂ) * I).re - ρ.re) / (1 / 4 : ℝ) ^ 2 =
        1 / (σ - ρ.re) - 16 * (σ - ρ.re) := by
      rw [hs1_dist]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      field_simp [show σ - ρ.re ≠ 0 by linarith]; ring
    rw [hre1] at hB1
    have hB0 := hC₀ σ hσ1 hσ2
    have h341_pt := h341 hσ1 t
    have h1_eq : unitaryHeckeL (1 : HeckeCharacter K) HeckeCharacter.shift_one = dedekindZetaC K :=
      unitaryHeckeL_one
    have h12_eq : unitaryHeckeL ((1 : HeckeCharacter K) ^ 2)
        (by rw [sq, HeckeCharacter.shift_mul, HeckeCharacter.shift_one, add_zero]) =
        dedekindZetaC K := by
      have h1 : ((1 : HeckeCharacter K) ^ 2) = 1 := one_pow 2
      rw [← h1_eq]
      congr 1
    rw [h1_eq, h12_eq] at h341_pt
    have hσ_sub : σ - 1 = η := by dsimp only [σ]; ring
    rw [hσ_sub] at hB0
    exact zfr_three_four_one_contradiction hB_ge4 hC₀_ge1 hC341_nn rfl rfl hlogH_ge1 rfl rfl
      hρ_lt1 hρ_re hlogM_le hB0 hB1 hB2 h341_pt
  set C_zf : ℝ := min (1 / (8 * L)) (ε * Real.log 3)
  have hCzf_pos : 0 < C_zf := lt_min (by positivity) (mul_pos hε_pos (by linarith))
  have hCzf_le : C_zf / Real.log 3 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    calc C_zf ≤ ε * Real.log 3 := min_le_right _ _
      _ ≤ (1 / 4) * Real.log 3 := mul_le_mul_of_nonneg_right hε_le (by linarith)
  refine ⟨C_zf, hCzf_pos, hCzf_le, fun s hs_re hs1 ↦ ?_⟩
  by_cases hre1 : 1 ≤ s.re
  · exact dedekindZetaC_ne_zero_of_one_le_re hre1 hs1
  · push Not at hre1
    by_cases him : 1 ≤ |s.im|
    · refine hzf_large s ?_ him
      have hle : C_zf / Real.log (|s.im| + 3) ≤ (1 / (8 * L)) / Real.log (|s.im| + 3) :=
        div_le_div_of_nonneg_right (min_le_left _ _)
          (Real.log_nonneg (by linarith [abs_nonneg s.im]))
      linarith
    · push Not at him
      refine hε_zf s ?_ hre1.le him.le hs1
      have hlog_ge : Real.log 3 ≤ Real.log (|s.im| + 3) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
      have hle : C_zf / Real.log (|s.im| + 3) ≤ ε := by
        calc C_zf / Real.log (|s.im| + 3)
            ≤ (ε * Real.log 3) / Real.log (|s.im| + 3) :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
          _ ≤ (ε * Real.log 3) / Real.log 3 :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_ge
          _ = ε := mul_div_cancel_right₀ ε (by linarith)
      linarith

/-- **Classical zero-free region and `O((log(|t| + 3)) ^ 2)` logarithmic-derivative bound for
`dedekindZetaC K`:** there exists `C > 0` (with `C / log 3 ≤ 1 / 4`) depending only on `K` such
that:
1. `dedekindZetaC K (σ + i t) ≠ 0` whenever `σ > 1 - C / log (|t| + 3)` and `σ + i t ≠ 1`;
2. for every `α ∈ (0, 1)`, there exists `M > 0` such that
   `‖logDeriv (dedekindZetaC K) (σ + i t)‖ ≤ M * (log (|t| + 3)) ^ 2` whenever
   `σ ≥ 1 - α * C / log (|t| + 3)` and `|t| ≥ 1`. -/
theorem exists_zero_free_and_logDeriv_bound_dedekindZetaC :
    ∃ C > (0 : ℝ), C / Real.log 3 ≤ 1 / 4 ∧
      (∀ s : ℂ, 1 - C / Real.log (|s.im| + 3) < s.re → s ≠ 1 → dedekindZetaC K s ≠ 0) ∧
      (∀ α : ℝ, 0 < α → α < 1 → ∃ M > (0 : ℝ), ∀ s : ℂ,
        1 - α * (C / Real.log (|s.im| + 3)) ≤ s.re → 1 ≤ |s.im| →
          ‖logDeriv (dedekindZetaC K) s‖ ≤ M * (Real.log (|s.im| + 3)) ^ 2) := by
  obtain ⟨C_zf, hCzf_pos, hCzf_le, hzf_all⟩ := exists_zero_free_dedekindZetaC (K := K)
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_inv_norm_LSeries_unitary_le (K := K)
  obtain ⟨C_gr, hCgr_pos, hCgr⟩ := exists_norm_dedekindZetaC_le_away_from_one (K := K)
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
  set d : ℕ := Module.finrank ℚ K + 2
  refine ⟨C_zf, hCzf_pos, hCzf_le, hzf_all, ?_⟩
  intro α hα0 hα1
  have hre32 : ∃ M₀ > (0 : ℝ), ∀ s : ℂ, 3 / 2 ≤ s.re → ‖logDeriv (dedekindZetaC K) s‖ ≤ M₀ := by
    have hL := (LSeriesSummable_normCoeff_twistedVonMangoldt (K := K) 1 HeckeCharacter.shift_one
      (s := (3 / 2 : ℂ)) (by norm_num)).norm
    set M₀ : ℝ := ∑' n : ℕ, ‖LSeries.term (normCoeff K (twistedVonMangoldt (K := K) 1
      HeckeCharacter.shift_one)) (3 / 2 : ℂ) n‖
    have hM₀_nn : 0 ≤ M₀ := tsum_nonneg fun _ ↦ norm_nonneg _
    refine ⟨M₀ + 1, by linarith, fun s hs ↦ ?_⟩
    have h1 : 1 < s.re := by linarith
    have heq := LSeries_normCoeff_twistedVonMangoldt_eq_neg_logDeriv_unitaryHeckeL
      (K := K) 1 HeckeCharacter.shift_one h1
    rw [unitaryHeckeL_one] at heq
    rw [← norm_neg, ← heq, LSeries]
    have hsum_s := (LSeriesSummable_normCoeff_twistedVonMangoldt (K := K) 1
      HeckeCharacter.shift_one h1).norm
    have hterm_le (n : ℕ) :
        ‖LSeries.term (normCoeff K (twistedVonMangoldt (K := K) 1
          HeckeCharacter.shift_one)) s n‖ ≤
        ‖LSeries.term (normCoeff K (twistedVonMangoldt (K := K) 1 HeckeCharacter.shift_one))
          (3 / 2 : ℂ) n‖ := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        exact div_le_div_of_nonneg_left (norm_nonneg _)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _)
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))
            (by simpa using hs))
    have hbd := (norm_tsum_le_tsum_norm hsum_s).trans (hsum_s.tsum_le_tsum hterm_le hL)
    linarith
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := hre32
  set N : ℕ := Nat.ceil (16 / (1 - α)) + 4
  set C_u : ℝ := C_gr * (2 : ℝ) ^ d
  have hCu_pos : 0 < C_u := by positivity
  set K_m0 : ℝ := max (C_u * C_inv * (16 / ((1 - α) * C_zf))) 2
  have hKm0_ge2 : 2 ≤ K_m0 := le_max_right _ _
  set M_chain : ℝ := (24 * (3 : ℝ) ^ N * (Real.log K_m0 + (d : ℝ) + 1)) * (4 / ((1 - α) * C_zf))
  set M_final : ℝ := max M₀ M_chain + 1
  refine ⟨M_final, by positivity, fun s hs_lo hs_im ↦ ?_⟩
  set t : ℝ := s.im
  have ht1 : 1 ≤ |t| := hs_im
  set H : ℝ := |t| + 3
  have hH4 : 4 ≤ H := by dsimp only [H]; linarith
  have hlogH_ge1 : (1 : ℝ) ≤ Real.log H :=
    hlog3_ge1.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogH_sq_ge1 : (1 : ℝ) ≤ (Real.log H) ^ 2 := by nlinarith
  rcases le_or_gt (3 / 2 : ℝ) s.re with hge32 | hlt32
  · calc ‖logDeriv (dedekindZetaC K) s‖ ≤ M₀ := hM₀ s hge32
      _ ≤ M_final := by dsimp only [M_final]; linarith [le_max_left M₀ M_chain]
      _ ≤ M_final * (Real.log H) ^ 2 := le_mul_of_one_le_right (by positivity) hlogH_sq_ge1
  · set η : ℝ := C_zf / Real.log H
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 4 := by
      calc η = C_zf / Real.log H := rfl
        _ ≤ C_zf / Real.log 3 := div_le_div_of_nonneg_left hCzf_pos.le (by linarith)
            (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
        _ ≤ 1 / 4 := hCzf_le
    set r : ℝ := ((1 - α) / 4) * η
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 16 := by dsimp only [r]; nlinarith
    have hball_ok : ∀ σ_c : ℝ, 1 - α * η ≤ σ_c → σ_c ≤ 3 / 2 →
        DifferentiableOn ℂ (dedekindZetaC K) (ball ((σ_c : ℂ) + (t : ℂ) * I) r) ∧
        ∀ z ∈ ball ((σ_c : ℂ) + (t : ℂ) * I) r,
          dedekindZetaC K z ≠ 0 ∧ ‖dedekindZetaC K z‖ ≤ C_u * H ^ d := by
      intro σ_c hσc_lo hσc_hi
      have hz_info : ∀ z ∈ ball ((σ_c : ℂ) + (t : ℂ) * I) r,
          1 / 4 ≤ z.re ∧ 1 / 2 ≤ |z.im| ∧ |z.im| + 3 ≤ 2 * H ∧
          1 - C_zf / Real.log (|z.im| + 3) < z.re ∧ z ≠ 1 := by
        intro z hz
        have hd : ‖z - ((σ_c : ℂ) + (t : ℂ) * I)‖ < r := by
          simpa only [mem_ball, dist_eq_norm] using hz
        have hre_d : |z.re - σ_c| < r := by
          have := Complex.abs_re_le_norm (z - ((σ_c : ℂ) + (t : ℂ) * I))
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at this
          exact lt_of_le_of_lt this hd
        have him_d : |z.im - t| < r := by
          have := Complex.abs_im_le_norm (z - ((σ_c : ℂ) + (t : ℂ) * I))
          simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
            zero_add, add_zero] at this
          exact lt_of_le_of_lt this hd
        have h1 : |t| - |z.im| ≤ |z.im - t| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub t z.im
        have h2 : |z.im| - |t| ≤ |z.im - t| := abs_sub_abs_le_abs_sub z.im t
        have hz_re_lo : 1 - ((1 + 3 * α) / 4) * η < z.re := by
          have := (abs_lt.mp hre_d).1; dsimp only [r] at this; linarith
        have hz_im_le : |z.im| + 3 ≤ H + r := by dsimp only [H]; linarith [(abs_lt.mp him_d).2]
        have hlog_z : Real.log (|z.im| + 3) ≤ Real.log H * (1 + (1 - α) / 64) := by
          have hdiv_le : (|z.im| + 3) / H ≤ 1 + r / 4 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          have hlog_diff : Real.log (|z.im| + 3) - Real.log H ≤ r / 4 := by
            rw [← Real.log_div (by positivity) (by linarith)]
            exact (Real.log_le_log (div_pos (by positivity) (by linarith)) hdiv_le).trans
              ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
          have hr4 : r / 4 ≤ ((1 - α) / 64) * Real.log H := by dsimp only [r]; nlinarith
          linarith
        have hzf_ineq : ((1 + 3 * α) / 4) * η < C_zf / Real.log (|z.im| + 3) := by
          have hprod_lt : ((1 + 3 * α) / 4) * (1 + (1 - α) / 64) < 1 := by nlinarith
          have hden_pos : 0 < Real.log (|z.im| + 3) :=
            Real.log_pos (by linarith [abs_nonneg z.im])
          rw [lt_div_iff₀ hden_pos]
          calc ((1 + 3 * α) / 4) * η * Real.log (|z.im| + 3)
              ≤ ((1 + 3 * α) / 4) * η * (Real.log H * (1 + (1 - α) / 64)) :=
                mul_le_mul_of_nonneg_left hlog_z (by positivity)
            _ = (((1 + 3 * α) / 4) * (1 + (1 - α) / 64)) * C_zf := by
                dsimp only [η]; field_simp [show Real.log H ≠ 0 by linarith]
            _ < 1 * C_zf := mul_lt_mul_of_pos_right hprod_lt hCzf_pos
            _ = C_zf := one_mul C_zf
        have hz_im_ge : 1 / 2 ≤ |z.im| := by linarith [(abs_lt.mp him_d).2]
        refine ⟨by nlinarith, hz_im_ge, by linarith, by linarith,
          fun h ↦ by simp [h] at hz_im_ge; linarith⟩
      refine ⟨fun z hz ↦ (analyticAt_dedekindZetaC_of_re_pos (by linarith [(hz_info z hz).1])
        (hz_info z hz).2.2.2.2).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
      obtain ⟨hz14, hzim, hz2H, hzzf, hz1⟩ := hz_info z hz
      refine ⟨hzf_all z hzzf hz1, ?_⟩
      calc ‖dedekindZetaC K z‖ ≤ C_gr * (|z.im| + 3) ^ d := hCgr z hz14 hzim
        _ ≤ C_gr * (2 * H) ^ d := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hz2H d) hCgr_pos.le
        _ = C_u * H ^ d := by rw [mul_pow]; dsimp only [C_u]; ring
    have hstart_bd : ∀ σ₀ : ℝ, 1 + r / 4 ≤ σ₀ → σ₀ ≤ 3 / 2 →
        C_u * H ^ d / ‖dedekindZetaC K ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ K_m0 * H ^ d * Real.log H := by
      intro σ₀ hσ₀_lo hσ₀_hi
      have hinv : ‖(dedekindZetaC K ((σ₀ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ C_inv / (r / 4) := by
        rw [← unitaryHeckeL_one, unitaryHeckeL_eq_LSeries _ _ (by simp; linarith)]
        have h := hCinv (unitaryHeckeWeight 1 HeckeCharacter.shift_one)
          (s := (σ₀ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] at h
        exact h.trans (div_le_div_of_nonneg_left hCinv_pos.le (by positivity) (by linarith))
      rw [div_eq_mul_inv, ← norm_inv]
      calc C_u * H ^ d * ‖(dedekindZetaC K ((σ₀ : ℂ) + (t : ℂ) * I))⁻¹‖
          ≤ C_u * H ^ d * (C_inv / (r / 4)) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (C_u * C_inv * (16 / ((1 - α) * C_zf))) * H ^ d * Real.log H := by
            dsimp only [r, η]
            field_simp [show 1 - α ≠ 0 by linarith, hCzf_pos.ne', show Real.log H ≠ 0 by linarith]
            ring
        _ ≤ K_m0 * H ^ d * Real.log H := by gcongr; exact le_max_left _ _
    have hbd := norm_logDeriv_le_of_horizontal_chain (F := dedekindZetaC K) (s := s)
      (α := α) (C_zf := C_zf) (H := H) (C_u := C_u) (K_m0 := K_m0) (d := d) (N := N)
      hα0 hα1 hCzf_pos hCzf_le (by linarith) hlog3_ge1 hCu_pos hKm0_ge2
      (Nat.le_add_right _ 4) hs_lo hlt32 hball_ok hstart_bd
    exact hbd.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [M_final, M_chain]; linarith [le_max_right M₀ M_chain]) (sq_nonneg _))

end DedekindZetaZfr

end TauCeti.LFunctions
