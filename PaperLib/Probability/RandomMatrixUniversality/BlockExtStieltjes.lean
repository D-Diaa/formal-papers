/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierTuning

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exterior Stieltjes Bounds on `extRigidEvent`

Provides `sum_inv_sq_ext_le` and `norm_extStieltjes_le`: deterministic uniform `O(N^{7/4})`
quadratic inverse-distance bound and `O(1)` normalized Stieltjes bound for exterior configurations
`y ∈ extRigidEvent N a K τ`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Uniform exterior Stieltjes bounds on `extRigidEvent` -/

private lemma sum_inv_sq_range_tail_le (M K : ℕ) (hM : 2 ≤ M) :
    ∑ m ∈ Finset.Ico M (M + K), (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
  have hterm : ∀ m ∈ Finset.Ico M (M + K),
      (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm
    have hm_ge : 2 ≤ m := le_trans hM (Finset.mem_Ico.mp hm).1
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    rw [one_div, one_div, one_div, inv_sub_inv hm1_pos.ne' hm_pos.ne']
    have heq : ((m : ℝ) - ((m : ℝ) - 1)) / (((m : ℝ) - 1) * (m : ℝ)) =
        1 / (((m : ℝ) - 1) * (m : ℝ)) := by ring
    rw [heq, one_div]
    exact inv_anti₀ (mul_pos hm1_pos hm_pos) (by nlinarith)
  calc ∑ m ∈ Finset.Ico M (M + K), (1 : ℝ) / ((m : ℝ) ^ 2)
      ≤ ∑ m ∈ Finset.Ico M (M + K), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ∑ m ∈ Finset.Ico M (M + K),
          (1 / ((m : ℝ) - 1) - 1 / (((m + 1 : ℕ) : ℝ) - 1)) :=
        Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
    _ = 1 / ((M : ℝ) - 1) - 1 / (((M + K : ℕ) : ℝ) - 1) := by
        have hsum := Finset.sum_Ico_sub (fun m : ℕ ↦ -((1 : ℝ) / ((m : ℝ) - 1)))
          (by omega : M ≤ M + K)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsum
    _ ≤ 1 / ((M : ℝ) - 1) := by
        have h2 : (2 : ℝ) ≤ ((M + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + K)
        have hpos : (0 : ℝ) ≤ 1 / (((M + K : ℕ) : ℝ) - 1) :=
          div_nonneg zero_le_one (by linarith)
        linarith
    _ ≤ 2 / (M : ℝ) := by
        have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

private lemma exists_nat_rpow_neg_le_bes {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  set C' := max 0 C
  have hC'_nn : 0 ≤ C' := le_max_left 0 C
  have hC_le : C ≤ C' := le_max_right 0 C
  have hma : 0 < -α := neg_pos.mpr hα
  set B := (C' / ε) ^ (-α)⁻¹
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 B)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 N₀).trans hN
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hBN : B ≤ (N : ℝ) :=
    (le_max_right 1 B).trans (hN₀.trans (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN)))
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_nonneg hC'_nn hε.le) _
  have hpow : C' / ε ≤ (N : ℝ) ^ (-α) := by
    have h1 := Real.rpow_le_rpow hB_nn hBN hma.le
    have hinv : B ^ (-α) = C' / ε := by
      dsimp only [B]
      rw [← Real.rpow_mul (div_nonneg hC'_nn hε.le), inv_mul_cancel₀ hma.ne', Real.rpow_one]
    linarith only [h1, hinv]
  have hNα_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  calc C * (N : ℝ) ^ α ≤ C' * (N : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hN_pos.le _)
    _ = C' / (N : ℝ) ^ (-α) := by rw [Real.rpow_neg hN_pos.le, div_inv_eq_mul]
    _ ≤ ε := by rw [div_le_iff₀ hNα_pos]; linarith only [(div_le_iff₀ hε).mp hpow]

private lemma semicircle_outer_pv_bound {δ_sc δ₀ E : ℝ} (hδ_sc : 0 < δ_sc)
    (hδ_sc_lt : δ_sc < 4) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < δ_sc / 2)
    (hE_lo : -2 + δ_sc ≤ E) (hE_hi : E ≤ 2 - δ_sc) :
    |(∫ t in (-2 : ℝ)..(E - δ₀), stdSemicircleDensity t / (E - t)) +
        (∫ t in (E + δ₀)..(2 : ℝ), stdSemicircleDensity t / (E - t))| ≤
      16 / (Real.pi * δ_sc) +
        2 * δ_sc / (Real.pi * Real.sqrt (4 - (2 - δ_sc / 2) ^ 2)) := by
  set ρ := stdSemicircleDensity
  set d := δ_sc / 2
  have hd_pos : 0 < d := by positivity
  have h2_d : d < 2 := by dsimp only [d]; linarith
  have hL1 : -2 ≤ E - d := by dsimp only [d]; linarith
  have hL2 : E - d ≤ E - δ₀ := by linarith
  have hR1 : E + δ₀ ≤ E + d := by linarith
  have hR2 : E + d ≤ 2 := by dsimp only [d]; linarith
  have hρ_le : ∀ t, |ρ t| ≤ Real.pi⁻¹ := fun t ↦
    (abs_of_nonneg (stdSemicircleDensity_nonneg t)).symm ▸ stdSemicircleDensity_le_inv_pi t
  have hint_left : ∀ a b : ℝ, a ≤ b → b < E →
      IntervalIntegrable (fun t ↦ ρ t / (E - t)) volume a b := fun a b hab hb ↦
    (continuous_stdSemicircleDensity.continuousOn.div (continuousOn_const.sub continuousOn_id)
      (fun t ht ↦ by dsimp; linarith [ht.2, hb])).intervalIntegrable_of_Icc hab
  have hint_right : ∀ a b : ℝ, E < a → a ≤ b →
      IntervalIntegrable (fun t ↦ ρ t / (E - t)) volume a b := fun a b ha hab ↦
    (continuous_stdSemicircleDensity.continuousOn.div (continuousOn_const.sub continuousOn_id)
      (fun t ht ↦ by dsimp; linarith [ht.1, ha])).intervalIntegrable_of_Icc hab
  have hsplit_L : ∫ t in (-2 : ℝ)..(E - δ₀), ρ t / (E - t) =
      (∫ t in (-2 : ℝ)..(E - d), ρ t / (E - t)) +
        ∫ t in (E - d)..(E - δ₀), ρ t / (E - t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_left _ _ hL1 (by linarith)) (hint_left _ _ hL2 (by linarith))).symm
  have hsplit_R : ∫ t in (E + δ₀)..(2 : ℝ), ρ t / (E - t) =
      (∫ t in (E + δ₀)..(E + d), ρ t / (E - t)) +
        ∫ t in (E + d)..(2 : ℝ), ρ t / (E - t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_right _ _ (by linarith) hR1) (hint_right _ _ (by linarith) hR2)).symm
  have hL_out : |∫ t in (-2 : ℝ)..(E - d), ρ t / (E - t)| ≤ 8 / (Real.pi * δ_sc) := by
    have hmono : ∫ t in (-2 : ℝ)..(E - d), |ρ t / (E - t)| ≤
        ∫ _t in (-2 : ℝ)..(E - d), Real.pi⁻¹ / d := by
      refine intervalIntegral.integral_mono_on hL1 (hint_left _ _ hL1 (by linarith)).abs
        intervalIntegrable_const fun t ht ↦ ?_
      rw [abs_div, abs_of_pos (by linarith [ht.2, hd_pos] : 0 < E - t)]
      exact div_le_div₀ (by positivity) (hρ_le t) hd_pos (by linarith [ht.2])
    refine (intervalIntegral.abs_integral_le_integral_abs hL1).trans (hmono.trans ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      show 8 / (Real.pi * δ_sc) = (Real.pi⁻¹ / d) * 4 by
        dsimp only [d]; field_simp [Real.pi_pos.ne', hδ_sc.ne']; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hR_out : |∫ t in (E + d)..(2 : ℝ), ρ t / (E - t)| ≤ 8 / (Real.pi * δ_sc) := by
    have hmono : ∫ t in (E + d)..(2 : ℝ), |ρ t / (E - t)| ≤
        ∫ _t in (E + d)..(2 : ℝ), Real.pi⁻¹ / d := by
      refine intervalIntegral.integral_mono_on hR2 (hint_right _ _ (by linarith) hR2).abs
        intervalIntegrable_const fun t ht ↦ ?_
      rw [abs_div, abs_of_neg (by linarith [ht.1, hd_pos] : E - t < 0), neg_sub]
      exact div_le_div₀ (by positivity) (hρ_le t) hd_pos (by linarith [ht.1])
    refine (intervalIntegral.abs_integral_le_integral_abs hR2).trans (hmono.trans ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      show 8 / (Real.pi * δ_sc) = (Real.pi⁻¹ / d) * 4 by
        dsimp only [d]; field_simp [Real.pi_pos.ne', hδ_sc.ne']; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hc_L : IntervalIntegrable (fun t ↦ ρ E / (E - t)) volume (E - d) (E - δ₀) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht ↦ by dsimp; linarith [ht.2, hδ₀])).intervalIntegrable_of_Icc hL2
  have hc_R : IntervalIntegrable (fun t ↦ ρ E / (E - t)) volume (E + δ₀) (E + d) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht ↦ by dsimp; linarith [ht.1, hδ₀])).intervalIntegrable_of_Icc hR1
  have hc_cancel : (∫ t in (E - d)..(E - δ₀), ρ E / (E - t)) +
      (∫ t in (E + δ₀)..(E + d), ρ E / (E - t)) = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ ↦ ρ E / (E - s)) (2 * E) (a := E + δ₀) (b := E + d)
    have hlin : (2 * E - (E + δ₀)) = E - δ₀ ∧ (2 * E - (E + d)) = E - d :=
      ⟨by ring, by ring⟩
    rw [hlin.1, hlin.2] at hcomp
    have hneg : ∫ t in (E + δ₀)..(E + d), ρ E / (E - (2 * E - t)) =
        -∫ t in (E + δ₀)..(E + d), ρ E / (E - t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show E - (2 * E - t) = -(E - t) by ring, div_neg]
    linarith only [hcomp, hneg]
  have hd_disc : 0 < 4 - (2 - d) ^ 2 := by nlinarith
  have hd_sq : 0 < Real.sqrt (4 - (2 - d) ^ 2) := Real.sqrt_pos.mpr hd_disc
  set M_lip : ℝ := 1 / (Real.pi * Real.sqrt (4 - (2 - d) ^ 2))
  have hM_lip_nn : 0 ≤ M_lip := by positivity
  have hlip : ∀ t ∈ Icc (E - d) (E + d), t ≠ E → |(ρ t - ρ E) / (E - t)| ≤ M_lip := by
    intro t ht hne
    have hIoo : Icc (E - d) (E + d) ⊆ Ioo (-2 : ℝ) 2 := fun s hs ↦
      ⟨by dsimp only [d] at hs ⊢; linarith [hs.1],
       by dsimp only [d] at hs ⊢; linarith [hs.2]⟩
    have hmvt : ∃ c ∈ Ioo (min t E) (max t E),
        stdSemicircleDensityDeriv c = (ρ (max t E) - ρ (min t E)) / (max t E - min t E) :=
      exists_hasDerivAt_eq_slope ρ stdSemicircleDensityDeriv (min_lt_max.mpr hne)
        (continuous_stdSemicircleDensity.continuousOn)
        (fun c hc ↦ hasDerivAt_stdSemicircleDensity (hIoo
          ⟨le_trans (le_min ht.1 (by linarith)) hc.1.le,
           le_trans hc.2.le (max_le ht.2 (by linarith))⟩))
    rcases hmvt with ⟨c, hc, hslope⟩
    have hslope' : |(ρ t - ρ E) / (E - t)| = |stdSemicircleDensityDeriv c| := by
      rw [hslope]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le, show ρ E - ρ t = -(ρ t - ρ E) by ring,
          neg_div, abs_neg]
      · rw [min_eq_right hgt.le, max_eq_left hgt.le, show E - t = -(t - E) by ring,
          div_neg, abs_neg]
    have hc_mem : c ∈ Icc (E - d) (E + d) :=
      ⟨le_trans (le_min ht.1 (by linarith)) hc.1.le,
       le_trans hc.2.le (max_le ht.2 (by linarith))⟩
    have hc_abs : |c| ≤ 2 - d := by
      dsimp only [d] at hc_mem ⊢
      exact abs_le.mpr ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
    have h4c : 4 - (2 - d) ^ 2 ≤ 4 - c ^ 2 := by
      have : c ^ 2 ≤ (2 - d) ^ 2 := sq_le_sq' (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
      linarith
    have hder_bd : |stdSemicircleDensityDeriv c| ≤ M_lip := by
      rw [stdSemicircleDensityDeriv_def, abs_div, abs_neg,
        abs_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr (by linarith)))]
      calc |c| / (2 * Real.pi * Real.sqrt (4 - c ^ 2))
          ≤ 2 / (2 * Real.pi * Real.sqrt (4 - (2 - d) ^ 2)) :=
            div_le_div₀ (by positivity) (by linarith [(abs_le.mp hc_abs).2]) (by positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4c) (by positivity))
        _ = M_lip := by dsimp only [M_lip]; ring
    rw [hslope']; exact hder_bd
  have hL_in : |∫ t in (E - d)..(E - δ₀), (ρ t - ρ E) / (E - t)| ≤ M_lip * d := by
    have hi := (hint_left _ _ hL2 (by linarith)).sub hc_L
    have hi_eq : IntervalIntegrable (fun t ↦ (ρ t - ρ E) / (E - t))
        volume (E - d) (E - δ₀) := hi.congr_ae (ae_of_all _ fun t ↦ by dsimp; ring)
    calc |∫ t in (E - d)..(E - δ₀), (ρ t - ρ E) / (E - t)|
        ≤ ∫ t in (E - d)..(E - δ₀), |(ρ t - ρ E) / (E - t)| :=
          intervalIntegral.abs_integral_le_integral_abs hL2
      _ ≤ ∫ _t in (E - d)..(E - δ₀), M_lip := by
          refine intervalIntegral.integral_mono_on hL2 hi_eq.abs intervalIntegrable_const
            fun t ht ↦ hlip t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])
      _ = M_lip * ((E - δ₀) - (E - d)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ M_lip * d := mul_le_mul_of_nonneg_left (by linarith) hM_lip_nn
  have hR_in : |∫ t in (E + δ₀)..(E + d), (ρ t - ρ E) / (E - t)| ≤ M_lip * d := by
    have hi := (hint_right _ _ (by linarith) hR1).sub hc_R
    have hi_eq : IntervalIntegrable (fun t ↦ (ρ t - ρ E) / (E - t))
        volume (E + δ₀) (E + d) := hi.congr_ae (ae_of_all _ fun t ↦ by dsimp; ring)
    calc |∫ t in (E + δ₀)..(E + d), (ρ t - ρ E) / (E - t)|
        ≤ ∫ t in (E + δ₀)..(E + d), |(ρ t - ρ E) / (E - t)| :=
          intervalIntegral.abs_integral_le_integral_abs hR1
      _ ≤ ∫ _t in (E + δ₀)..(E + d), M_lip := by
          refine intervalIntegral.integral_mono_on hR1 hi_eq.abs intervalIntegrable_const
            fun t ht ↦ hlip t ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])
      _ = M_lip * ((E + d) - (E + δ₀)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ M_lip * d := mul_le_mul_of_nonneg_left (by linarith) hM_lip_nn
  have hsub_L : (∫ t in (E - d)..(E - δ₀), ρ t / (E - t)) -
      (∫ t in (E - d)..(E - δ₀), ρ E / (E - t)) =
      ∫ t in (E - d)..(E - δ₀), (ρ t - ρ E) / (E - t) := by
    rw [← intervalIntegral.integral_sub (hint_left _ _ hL2 (by linarith)) hc_L]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hsub_R : (∫ t in (E + δ₀)..(E + d), ρ t / (E - t)) -
      (∫ t in (E + δ₀)..(E + d), ρ E / (E - t)) =
      ∫ t in (E + δ₀)..(E + d), (ρ t - ρ E) / (E - t) := by
    rw [← intervalIntegral.integral_sub (hint_right _ _ (by linarith) hR1) hc_R]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have htot : (∫ t in (-2 : ℝ)..(E - δ₀), ρ t / (E - t)) +
      (∫ t in (E + δ₀)..(2 : ℝ), ρ t / (E - t)) =
      (∫ t in (-2 : ℝ)..(E - d), ρ t / (E - t)) +
        (∫ t in (E + d)..(2 : ℝ), ρ t / (E - t)) +
        (∫ t in (E - d)..(E - δ₀), (ρ t - ρ E) / (E - t)) +
        (∫ t in (E + δ₀)..(E + d), (ρ t - ρ E) / (E - t)) := by
    rw [hsplit_L, hsplit_R, ← hsub_L, ← hsub_R]; linarith only [hc_cancel]
  rw [htot]
  have h2M : 2 * (M_lip * d) ≤ 2 * δ_sc / (Real.pi * Real.sqrt (4 - (2 - d) ^ 2)) := by
    rw [show 2 * (M_lip * d) = δ_sc / (Real.pi * Real.sqrt (4 - (2 - d) ^ 2)) by
      dsimp only [M_lip, d]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htri := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hL_out hR_out))
      hL_in)) hR_in)
  have hsum_out : 8 / (Real.pi * δ_sc) + 8 / (Real.pi * δ_sc) = 16 / (Real.pi * δ_sc) := by ring
  linarith only [htri, h2M, hsum_out]

private lemma sum_inv_sq_ext_left {N a K : ℕ} {κ' τ E_z : ℝ}
    (ha : 1 ≤ a) (hN : a + K < N) (hN1 : 1 ≤ N) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hκN16 : 16 ≤ κ' * (N : ℝ))
    (hN_edge' : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ Real.pi * κ' / 8)
    {y : BlockExt N a K → ℝ}
    (hy_tol : ∀ r : BlockExt N a K, |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1)
    (hΔb_le : bulkRigidityScale N κ' τ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (hEz_L : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      E_z - classicalIncLoc N (blockLeftIdx ha hN).1)
    (h1 : ∀ r : BlockExt N a K, (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |y r - E_z|) :
    ∑ r ∈ Finset.univ.filter (fun r : BlockExt N a K ↦ r.1.val < a), 1 / (y r - E_z) ^ 2 ≤
      (64 / (Real.pi * κ') ^ 2 + 120 + 2 / Real.pi ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let Δ_b : ℝ := bulkRigidityScale N κ' τ
  let M_tail : ℕ := Nat.ceil ((N : ℝ) ^ (1 / 4 : ℝ)) + 1
  have hN14_ge2 : 2 ≤ M_tail := by
    have h14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
    have hc : 1 ≤ Nat.ceil ((N : ℝ) ^ (1 / 4 : ℝ)) := Nat.ceil_pos.mpr (by linarith)
    dsimp only [M_tail]; omega
  have hM_ge : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (M_tail : ℝ) := by
    have := Nat.le_ceil ((N : ℝ) ^ (1 / 4 : ℝ)); dsimp only [M_tail]; push_cast; linarith
  have hM_le : (M_tail : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) + 2 := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le (1 / 4 : ℝ))
    dsimp only [M_tail]; push_cast; linarith
  have hN34_pos : 0 < (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have hN32 : ((N : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ ^ 2 = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_neg hN_pos.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1; norm_num
  have hN32_14 :
      (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hN1_74 : (N : ℝ) ≤ (N : ℝ) ^ (7 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
  have hN2_14 : (N : ℝ) ^ 2 / (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]; congr 1; norm_num
  have hcard_univ : (Finset.univ : Finset (BlockExt N a K)).card ≤ N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Fintype.card_subtype_le (fun m : Fin N ↦ m.val < a ∨ a + K ≤ m.val)
  have h30_const : (1 : ℝ) / ((3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 ≤
      30 * (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (1 : ℝ) / ((3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 =
      (256 / 9 : ℝ) * (((N : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ ^ 2) by ring, hN32]
    nlinarith [Real.rpow_pos_of_pos hN_pos (3 / 2 : ℝ)]
  let SL := Finset.univ.filter (fun r : BlockExt N a K ↦ r.1.val < a)
  let SL_edge := SL.filter (fun r ↦ (r.1.val + 1 : ℝ) < (κ' / 2) * (N : ℝ))
  let SL_mid := SL.filter (fun r ↦ (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧
    a - 1 - r.1.val < M_tail)
  let SL_tail := SL.filter (fun r ↦ (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧
    M_tail ≤ a - 1 - r.1.val)
  have hpart : SL = SL_edge ∪ (SL_mid ∪ SL_tail) := by
    ext r; simp only [SL_edge, SL_mid, SL_tail, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, ?_⟩
    · rcases lt_or_ge (r.1.val + 1 : ℝ) ((κ' / 2) * (N : ℝ)) with h | h
      · exact Or.inl ⟨hr, h⟩
      · rcases lt_or_ge (a - 1 - r.1.val) M_tail with hm | hm
        · exact Or.inr (Or.inl ⟨hr, h, hm⟩)
        · exact Or.inr (Or.inr ⟨hr, h, hm⟩)
    · rintro (h | h | h) <;> exact h.1
  have hdisj1 : Disjoint SL_edge (SL_mid ∪ SL_tail) := by
    rw [Finset.disjoint_left]; intro r h1r h2r
    simp only [SL_edge, SL_mid, SL_tail, Finset.mem_union, Finset.mem_filter] at h1r h2r
    rcases h2r with h | h <;> linarith only [h1r.2, h.2.1]
  have hdisj2 : Disjoint SL_mid SL_tail := by
    rw [Finset.disjoint_left]; intro r h1r h2r
    simp only [SL_mid, SL_tail, Finset.mem_filter] at h1r h2r; omega
  have hedge_le : ∑ r ∈ SL_edge, 1 / (y r - E_z) ^ 2 ≤
      (64 / (Real.pi * κ') ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
    have hterm : ∀ r ∈ SL_edge, 1 / (y r - E_z) ^ 2 ≤ 64 / (Real.pi * κ') ^ 2 := by
      intro r hr
      simp only [SL_edge, SL, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hle_L : r.1 ≤ (blockLeftIdx ha hN).1 := by
        rw [Fin.le_def, blockLeftIdx_def]; exact Nat.le_pred_of_lt hr.1
      have hsp := classicalIncLoc_sub_ge_real hle_L
      have hgap : Real.pi * κ' / 4 ≤
          classicalIncLoc N (blockLeftIdx ha hN).1 - classicalIncLoc N r.1 := by
        have hsub_ge : (κ' / 2) * (N : ℝ) - 1 ≤
            ((blockLeftIdx ha hN).1.val : ℝ) - (r.1.val : ℝ) := by
          rw [blockLeftIdx_def, Nat.cast_sub ha, Nat.cast_one]; linarith only [ha_lo, hr.2]
        have h2 : Real.pi * κ' / 4 ≤ Real.pi * (((κ' / 2) * (N : ℝ) - 1) / (N : ℝ)) := by
          rw [show Real.pi * κ' / 4 = Real.pi * (κ' / 4) by ring]
          refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
          rw [le_div_iff₀ hN_pos]; linarith only [hκN16]
        have h1 : Real.pi * (((κ' / 2) * (N : ℝ) - 1) / (N : ℝ)) ≤
            Real.pi * ((((blockLeftIdx ha hN).1.val : ℝ) - (r.1.val : ℝ)) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_ge hN_pos.le) Real.pi_pos.le
        exact h2.trans (h1.trans hsp)
      have herr : |y r - classicalIncLoc N r.1| ≤ Real.pi * κ' / 8 :=
        (hy_tol r).trans ((rigidityTol_le_global hN1 τ r.1).trans hN_edge')
      have hdist : Real.pi * κ' / 8 ≤ E_z - y r := by
        linarith only [hgap, (abs_le.mp herr).2, hEz_L, hN34_pos, Real.pi_pos, hκ'_pos]
      have hpiκ : 0 < Real.pi * κ' / 8 := by positivity
      rw [show 64 / (Real.pi * κ') ^ 2 = 1 / (Real.pi * κ' / 8) ^ 2 by ring,
        ← neg_sub E_z (y r), neg_sq]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hpiκ)
        (sq_le_sq' (by linarith only [hdist, hpiκ]) hdist)
    calc ∑ r ∈ SL_edge, 1 / (y r - E_z) ^ 2
        ≤ ∑ _r ∈ SL_edge, 64 / (Real.pi * κ') ^ 2 := Finset.sum_le_sum hterm
      _ = (SL_edge.card : ℝ) * (64 / (Real.pi * κ') ^ 2) := by simp [nsmul_eq_mul]
      _ ≤ (N : ℝ) * (64 / (Real.pi * κ') ^ 2) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ SL_edge).trans hcard_univ) (by positivity)
      _ ≤ (64 / (Real.pi * κ') ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN1_74 (by positivity)
  have hmid_le : ∑ r ∈ SL_mid, 1 / (y r - E_z) ^ 2 ≤ 120 * (N : ℝ) ^ (7 / 4 : ℝ) := by
    have hcard : (SL_mid.card : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hinj : SL_mid.card ≤ M_tail := by
        have hsub : SL_mid.image (fun r : BlockExt N a K ↦ a - 1 - r.1.val) ⊆
            Finset.range M_tail := fun m hm ↦ by
          rw [Finset.mem_image] at hm; rcases hm with ⟨r, hr, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2.2
        have heq := Finset.card_image_of_injOn (s := SL_mid)
          (f := fun r ↦ a - 1 - r.1.val) (fun r1 hr1 r2 hr2 h ↦ by
            have hr1' : r1.1.val < a := (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2
            have hr2' : r2.1.val < a := (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2
            exact Subtype.ext (Fin.ext (by dsimp only at h; omega)))
        rw [← heq]; exact (Finset.card_le_card hsub).trans (by simp)
      have h14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
      have : (SL_mid.card : ℝ) ≤ (M_tail : ℝ) := by exact_mod_cast hinj
      linarith only [this, hM_le, h14]
    have hterm : ∀ r ∈ SL_mid, 1 / (y r - E_z) ^ 2 ≤ 30 * (N : ℝ) ^ (3 / 2 : ℝ) :=
      fun r _ ↦ by
        have hsq : ((3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 ≤ (y r - E_z) ^ 2 := by
          have := h1 r; nlinarith [sq_abs (y r - E_z), hN34_pos]
        exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hsq).trans h30_const
    calc ∑ r ∈ SL_mid, 1 / (y r - E_z) ^ 2
        ≤ ∑ _r ∈ SL_mid, 30 * (N : ℝ) ^ (3 / 2 : ℝ) := Finset.sum_le_sum hterm
      _ = (SL_mid.card : ℝ) * (30 * (N : ℝ) ^ (3 / 2 : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) * (30 * (N : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 120 * (N : ℝ) ^ (7 / 4 : ℝ) := by rw [← hN32_14]; ring
  have htail_le : ∑ r ∈ SL_tail, 1 / (y r - E_z) ^ 2 ≤
      (2 / Real.pi ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
    have hterm : ∀ r ∈ SL_tail, 1 / (y r - E_z) ^ 2 ≤
        ((N : ℝ) ^ 2 / Real.pi ^ 2) * (1 / ((a - 1 - r.1.val : ℕ) : ℝ) ^ 2) := by
      intro r hr
      simp only [SL_tail, SL, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hle_L : r.1 ≤ (blockLeftIdx ha hN).1 := by
        rw [Fin.le_def, blockLeftIdx_def]; exact Nat.le_pred_of_lt hr.1
      have hsp := classicalIncLoc_sub_ge_real hle_L
      have herr : |y r - classicalIncLoc N r.1| ≤ Δ_b :=
        (hy_tol r).trans (rigidityTol_le_bulkRigidityScale_of_le hN1 hκ'_pos hr.2.1 (by
          have : (r.1.val : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
            exact_mod_cast (by omega : r.1.val ≤ a + K)
          linarith only [this, haK_hi, hκ'_pos, hN_pos, mul_pos hκ'_pos hN_pos]))
      have hval : ((blockLeftIdx ha hN).1.val : ℝ) - (r.1.val : ℝ) =
          ((a - 1 - r.1.val : ℕ) : ℝ) := by
        rw [blockLeftIdx_def]; push_cast [show r.1.val ≤ a - 1 by omega]; ring
      rw [hval, ← mul_div_assoc] at hsp
      have hm_pos : (0 : ℝ) < ((a - 1 - r.1.val : ℕ) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M_tail) hr.2.2)
      have hgap : Real.pi * ((a - 1 - r.1.val : ℕ) : ℝ) / (N : ℝ) ≤ E_z - y r := by
        linarith only [hEz_L, hsp, (abs_le.mp herr).2, hΔb_le, hN34_pos]
      have hpi_m : 0 < Real.pi * ((a - 1 - r.1.val : ℕ) : ℝ) / (N : ℝ) := by positivity
      calc 1 / (y r - E_z) ^ 2
          ≤ 1 / (Real.pi * ((a - 1 - r.1.val : ℕ) : ℝ) / (N : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hpi_m)
              (by nlinarith only [hgap, hpi_m])
        _ = ((N : ℝ) ^ 2 / Real.pi ^ 2) * (1 / ((a - 1 - r.1.val : ℕ) : ℝ) ^ 2) := by
            field_simp [hN_pos.ne', Real.pi_pos.ne', hm_pos.ne']
    have hinj : Set.InjOn (fun r : BlockExt N a K ↦ a - 1 - r.1.val) SL_tail := by
      intro r1 hr1 r2 hr2 h
      have hr1' : r1.1.val < a := (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2
      have hr2' : r2.1.val < a := (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2
      exact Subtype.ext (Fin.ext (by dsimp only at h; omega))
    have hsub : SL_tail.image (fun r : BlockExt N a K ↦ a - 1 - r.1.val) ⊆
        Finset.Ico M_tail (M_tail + N) := fun m hm ↦ by
      rw [Finset.mem_image] at hm; rcases hm with ⟨r, hr, rfl⟩
      simp only [SL_tail, SL, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr ⟨hr.2.2, by omega⟩
    have hsum_inj : ∑ r ∈ SL_tail, (1 : ℝ) / ((a - 1 - r.1.val : ℕ) : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Ico M_tail (M_tail + N), (1 : ℝ) / ((m : ℝ) ^ 2) := by
      rw [← Finset.sum_image (f := fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) ^ 2)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have htail := hsum_inj.trans (sum_inv_sq_range_tail_le M_tail N hN14_ge2)
    calc ∑ r ∈ SL_tail, 1 / (y r - E_z) ^ 2
        ≤ ∑ r ∈ SL_tail, ((N : ℝ) ^ 2 / Real.pi ^ 2) *
            (1 / ((a - 1 - r.1.val : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = ((N : ℝ) ^ 2 / Real.pi ^ 2) *
            ∑ r ∈ SL_tail, (1 : ℝ) / ((a - 1 - r.1.val : ℕ) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((N : ℝ) ^ 2 / Real.pi ^ 2) * (2 / (M_tail : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ ((N : ℝ) ^ 2 / Real.pi ^ 2) * (2 / (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left zero_le_two (Real.rpow_pos_of_pos hN_pos _) hM_ge)
            (by positivity)
      _ = (2 / Real.pi ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by rw [← hN2_14]; ring
  change ∑ r ∈ SL, 1 / (y r - E_z) ^ 2 ≤ _
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  linarith only [hedge_le, hmid_le, htail_le]

private lemma sum_inv_sq_ext_right {N a K : ℕ} {κ' τ E_z : ℝ}
    (hN : a + K < N) (hN1 : 1 ≤ N) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hN_edge' : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ Real.pi * κ' / 8)
    {y : BlockExt N a K → ℝ}
    (hy_tol : ∀ r : BlockExt N a K, |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1)
    (hΔb_le : bulkRigidityScale N κ' τ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (hEz_R : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hN).1 - E_z)
    (h1 : ∀ r : BlockExt N a K, (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |y r - E_z|) :
    ∑ r ∈ Finset.univ.filter (fun r : BlockExt N a K ↦ a + K ≤ r.1.val),
        1 / (y r - E_z) ^ 2 ≤
      (64 / (Real.pi * κ') ^ 2 + 120 + 2 / Real.pi ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let Δ_b : ℝ := bulkRigidityScale N κ' τ
  let M_tail : ℕ := Nat.ceil ((N : ℝ) ^ (1 / 4 : ℝ)) + 1
  have hN14_ge2 : 2 ≤ M_tail := by
    have h14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
    have hc : 1 ≤ Nat.ceil ((N : ℝ) ^ (1 / 4 : ℝ)) := Nat.ceil_pos.mpr (by linarith)
    dsimp only [M_tail]; omega
  have hM_ge : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (M_tail : ℝ) := by
    have := Nat.le_ceil ((N : ℝ) ^ (1 / 4 : ℝ)); dsimp only [M_tail]; push_cast; linarith
  have hM_le : (M_tail : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) + 2 := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le (1 / 4 : ℝ))
    dsimp only [M_tail]; push_cast; linarith
  have hN34_pos : 0 < (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have hN32 : ((N : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ ^ 2 = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_neg hN_pos.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1; norm_num
  have hN32_14 :
      (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hN1_74 : (N : ℝ) ≤ (N : ℝ) ^ (7 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
  have hN2_14 : (N : ℝ) ^ 2 / (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]; congr 1; norm_num
  have hcard_univ : (Finset.univ : Finset (BlockExt N a K)).card ≤ N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Fintype.card_subtype_le (fun m : Fin N ↦ m.val < a ∨ a + K ≤ m.val)
  have h30_const : (1 : ℝ) / ((3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 ≤
      30 * (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (1 : ℝ) / ((3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 =
      (256 / 9 : ℝ) * (((N : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ ^ 2) by ring, hN32]
    nlinarith [Real.rpow_pos_of_pos hN_pos (3 / 2 : ℝ)]
  let SR := Finset.univ.filter (fun r : BlockExt N a K ↦ a + K ≤ r.1.val)
  let SR_edge := SR.filter (fun r ↦ (1 - κ' / 2) * (N : ℝ) < (r.1.val : ℝ))
  let SR_mid := SR.filter (fun r ↦ (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) ∧
    r.1.val - (a + K) < M_tail)
  let SR_tail := SR.filter (fun r ↦ (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) ∧
    M_tail ≤ r.1.val - (a + K))
  have hpart : SR = SR_edge ∪ (SR_mid ∪ SR_tail) := by
    ext r; simp only [SR_edge, SR_mid, SR_tail, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, ?_⟩
    · rcases lt_or_ge ((1 - κ' / 2) * (N : ℝ)) (r.1.val : ℝ) with h | h
      · exact Or.inl ⟨hr, h⟩
      · rcases lt_or_ge (r.1.val - (a + K)) M_tail with hm | hm
        · exact Or.inr (Or.inl ⟨hr, h, hm⟩)
        · exact Or.inr (Or.inr ⟨hr, h, hm⟩)
    · rintro (h | h | h) <;> exact h.1
  have hdisj1 : Disjoint SR_edge (SR_mid ∪ SR_tail) := by
    rw [Finset.disjoint_left]; intro r h1r h2r
    simp only [SR_edge, SR_mid, SR_tail, Finset.mem_union, Finset.mem_filter] at h1r h2r
    rcases h2r with h | h <;> linarith only [h1r.2, h.2.1]
  have hdisj2 : Disjoint SR_mid SR_tail := by
    rw [Finset.disjoint_left]; intro r h1r h2r
    simp only [SR_mid, SR_tail, Finset.mem_filter] at h1r h2r; omega
  have hedge_le : ∑ r ∈ SR_edge, 1 / (y r - E_z) ^ 2 ≤
      (64 / (Real.pi * κ') ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
    have hterm : ∀ r ∈ SR_edge, 1 / (y r - E_z) ^ 2 ≤ 64 / (Real.pi * κ') ^ 2 := by
      intro r hr
      simp only [SR_edge, SR, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hle_R : (blockRightIdx hN).1 ≤ r.1 := by
        rw [Fin.le_def, blockRightIdx_def]; exact hr.1
      have hsp := classicalIncLoc_sub_ge_real hle_R
      have hgap : Real.pi * κ' / 4 ≤
          classicalIncLoc N r.1 - classicalIncLoc N (blockRightIdx hN).1 := by
        have hsub_ge : (κ' / 2) * (N : ℝ) ≤
            (r.1.val : ℝ) - ((blockRightIdx hN).1.val : ℝ) := by
          rw [blockRightIdx_def]; linarith only [haK_hi, hr.2]
        have h2 : Real.pi * κ' / 4 ≤ Real.pi * (((κ' / 2) * (N : ℝ)) / (N : ℝ)) := by
          rw [mul_div_cancel_right₀ _ hN_pos.ne']; nlinarith only [Real.pi_pos, hκ'_pos]
        have h1 : Real.pi * (((κ' / 2) * (N : ℝ)) / (N : ℝ)) ≤
            Real.pi * (((r.1.val : ℝ) - ((blockRightIdx hN).1.val : ℝ)) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_ge hN_pos.le) Real.pi_pos.le
        exact h2.trans (h1.trans hsp)
      have herr : |y r - classicalIncLoc N r.1| ≤ Real.pi * κ' / 8 :=
        (hy_tol r).trans ((rigidityTol_le_global hN1 τ r.1).trans hN_edge')
      have hdist : Real.pi * κ' / 8 ≤ y r - E_z := by
        linarith only [hgap, (abs_le.mp herr).1, hEz_R, hN34_pos, Real.pi_pos, hκ'_pos]
      have hpiκ : 0 < Real.pi * κ' / 8 := by positivity
      rw [show 64 / (Real.pi * κ') ^ 2 = 1 / (Real.pi * κ' / 8) ^ 2 by ring]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hpiκ)
        (sq_le_sq' (by linarith only [hdist, hpiκ]) hdist)
    calc ∑ r ∈ SR_edge, 1 / (y r - E_z) ^ 2
        ≤ ∑ _r ∈ SR_edge, 64 / (Real.pi * κ') ^ 2 := Finset.sum_le_sum hterm
      _ = (SR_edge.card : ℝ) * (64 / (Real.pi * κ') ^ 2) := by simp [nsmul_eq_mul]
      _ ≤ (N : ℝ) * (64 / (Real.pi * κ') ^ 2) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ SR_edge).trans hcard_univ) (by positivity)
      _ ≤ (64 / (Real.pi * κ') ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN1_74 (by positivity)
  have hmid_le : ∑ r ∈ SR_mid, 1 / (y r - E_z) ^ 2 ≤ 120 * (N : ℝ) ^ (7 / 4 : ℝ) := by
    have hcard : (SR_mid.card : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hinj : SR_mid.card ≤ M_tail := by
        have hsub : SR_mid.image (fun r : BlockExt N a K ↦ r.1.val - (a + K)) ⊆
            Finset.range M_tail := fun m hm ↦ by
          rw [Finset.mem_image] at hm; rcases hm with ⟨r, hr, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2.2
        have heq := Finset.card_image_of_injOn (s := SR_mid)
          (f := fun r ↦ r.1.val - (a + K)) (fun r1 hr1 r2 hr2 h ↦ by
            have hr1' : a + K ≤ r1.1.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2
            have hr2' : a + K ≤ r2.1.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2
            exact Subtype.ext (Fin.ext (by dsimp only at h; omega)))
        rw [← heq]; exact (Finset.card_le_card hsub).trans (by simp)
      have h14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
      have : (SR_mid.card : ℝ) ≤ (M_tail : ℝ) := by exact_mod_cast hinj
      linarith only [this, hM_le, h14]
    have hterm : ∀ r ∈ SR_mid, 1 / (y r - E_z) ^ 2 ≤ 30 * (N : ℝ) ^ (3 / 2 : ℝ) :=
      fun r _ ↦ by
        have hsq : ((3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 ≤ (y r - E_z) ^ 2 := by
          have := h1 r; nlinarith [sq_abs (y r - E_z), hN34_pos]
        exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hsq).trans h30_const
    calc ∑ r ∈ SR_mid, 1 / (y r - E_z) ^ 2
        ≤ ∑ _r ∈ SR_mid, 30 * (N : ℝ) ^ (3 / 2 : ℝ) := Finset.sum_le_sum hterm
      _ = (SR_mid.card : ℝ) * (30 * (N : ℝ) ^ (3 / 2 : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) * (30 * (N : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 120 * (N : ℝ) ^ (7 / 4 : ℝ) := by rw [← hN32_14]; ring
  have htail_le : ∑ r ∈ SR_tail, 1 / (y r - E_z) ^ 2 ≤
      (2 / Real.pi ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
    have hterm : ∀ r ∈ SR_tail, 1 / (y r - E_z) ^ 2 ≤
        ((N : ℝ) ^ 2 / Real.pi ^ 2) * (1 / ((r.1.val - (a + K) : ℕ) : ℝ) ^ 2) := by
      intro r hr
      simp only [SR_tail, SR, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hle_R : (blockRightIdx hN).1 ≤ r.1 := by
        rw [Fin.le_def, blockRightIdx_def]; exact hr.1
      have hsp := classicalIncLoc_sub_ge_real hle_R
      have herr : |y r - classicalIncLoc N r.1| ≤ Δ_b :=
        (hy_tol r).trans (rigidityTol_le_bulkRigidityScale_of_le hN1 hκ'_pos (by
          have : (a : ℝ) ≤ (r.1.val : ℝ) := by exact_mod_cast (by omega : a ≤ r.1.val)
          linarith only [this, ha_lo]) hr.2.1)
      have hval : (r.1.val : ℝ) - ((blockRightIdx hN).1.val : ℝ) =
          ((r.1.val - (a + K) : ℕ) : ℝ) := by
        rw [blockRightIdx_def]; push_cast [hr.1]; ring
      rw [hval, ← mul_div_assoc] at hsp
      have hm_pos : (0 : ℝ) < ((r.1.val - (a + K) : ℕ) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M_tail) hr.2.2)
      have hgap : Real.pi * ((r.1.val - (a + K) : ℕ) : ℝ) / (N : ℝ) ≤ y r - E_z := by
        linarith only [hEz_R, hsp, (abs_le.mp herr).1, hΔb_le, hN34_pos]
      have hpi_m : 0 < Real.pi * ((r.1.val - (a + K) : ℕ) : ℝ) / (N : ℝ) := by positivity
      calc 1 / (y r - E_z) ^ 2
          ≤ 1 / (Real.pi * ((r.1.val - (a + K) : ℕ) : ℝ) / (N : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hpi_m)
              (by nlinarith only [hgap, hpi_m])
        _ = ((N : ℝ) ^ 2 / Real.pi ^ 2) * (1 / ((r.1.val - (a + K) : ℕ) : ℝ) ^ 2) := by
            field_simp [hN_pos.ne', Real.pi_pos.ne', hm_pos.ne']
    have hinj : Set.InjOn (fun r : BlockExt N a K ↦ r.1.val - (a + K)) SR_tail := by
      intro r1 hr1 r2 hr2 h
      have hr1' : a + K ≤ r1.1.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2
      have hr2' : a + K ≤ r2.1.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2
      exact Subtype.ext (Fin.ext (by dsimp only at h; omega))
    have hsub : SR_tail.image (fun r : BlockExt N a K ↦ r.1.val - (a + K)) ⊆
        Finset.Ico M_tail (M_tail + N) := fun m hm ↦ by
      rw [Finset.mem_image] at hm; rcases hm with ⟨r, hr, rfl⟩
      simp only [SR_tail, SR, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr ⟨hr.2.2, by omega⟩
    have hsum_inj : ∑ r ∈ SR_tail, (1 : ℝ) / ((r.1.val - (a + K) : ℕ) : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Ico M_tail (M_tail + N), (1 : ℝ) / ((m : ℝ) ^ 2) := by
      rw [← Finset.sum_image (f := fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) ^ 2)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have htail := hsum_inj.trans (sum_inv_sq_range_tail_le M_tail N hN14_ge2)
    calc ∑ r ∈ SR_tail, 1 / (y r - E_z) ^ 2
        ≤ ∑ r ∈ SR_tail, ((N : ℝ) ^ 2 / Real.pi ^ 2) *
            (1 / ((r.1.val - (a + K) : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = ((N : ℝ) ^ 2 / Real.pi ^ 2) *
            ∑ r ∈ SR_tail, (1 : ℝ) / ((r.1.val - (a + K) : ℕ) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((N : ℝ) ^ 2 / Real.pi ^ 2) * (2 / (M_tail : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ ((N : ℝ) ^ 2 / Real.pi ^ 2) * (2 / (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left zero_le_two (Real.rpow_pos_of_pos hN_pos _) hM_ge)
            (by positivity)
      _ = (2 / Real.pi ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by rw [← hN2_14]; ring
  change ∑ r ∈ SR, 1 / (y r - E_z) ^ 2 ≤ _
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  linarith only [hedge_le, hmid_le, htail_le]

private lemma sum_inv_sq_ext_le_aux {N a K : ℕ} {κ' τ E_z : ℝ}
    (ha : 1 ≤ a) (hN : a + K < N) (hN1 : 1 ≤ N) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hκN16 : 16 ≤ κ' * (N : ℝ))
    (hN_edge' : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ Real.pi * κ' / 8)
    {y : BlockExt N a K → ℝ}
    (hy_tol : ∀ r : BlockExt N a K, |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1)
    (hΔb_le : bulkRigidityScale N κ' τ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (hEz_L : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      E_z - classicalIncLoc N (blockLeftIdx ha hN).1)
    (hEz_R : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hN).1 - E_z)
    (h1 : ∀ r : BlockExt N a K, (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |y r - E_z|) :
    ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 ≤
      2 * (64 / (Real.pi * κ') ^ 2 + 120 + 2 / Real.pi ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
  have huniv : (Finset.univ : Finset (BlockExt N a K)) =
      Finset.univ.filter (fun r ↦ r.1.val < a) ∪
        Finset.univ.filter (fun r ↦ a + K ≤ r.1.val) := by
    ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact r.2
  have hdisj : Disjoint (Finset.univ.filter (fun r : BlockExt N a K ↦ r.1.val < a))
      (Finset.univ.filter (fun r : BlockExt N a K ↦ a + K ≤ r.1.val)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  rw [huniv, Finset.sum_union hdisj]
  have hL := sum_inv_sq_ext_left ha hN hN1 hκ' ha_lo haK_hi hκN16 hN_edge' hy_tol hΔb_le hEz_L h1
  have hR := sum_inv_sq_ext_right hN hN1 hκ' ha_lo haK_hi hN_edge' hy_tol hΔb_le hEz_R h1
  linarith only [hL, hR]

/-- Uniform exterior separation, `O(N^{7/4})` quadratic inverse-distance sum bound, and
`O(1)` normalized Stieltjes transform bound on `extRigidEvent`. -/
theorem norm_extStieltjes_le {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100) :
    ∃ (N₀ : ℕ) (C_sq C_ext : ℝ), 16 ≤ N₀ ∧ 0 < C_sq ∧ 0 < C_ext ∧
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
        ∀ (z : ℂ), z.re = E_z → 0 < z.im →
          (∀ r : BlockExt N a K,
            (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |y r - E_z|) ∧
          (∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 ≤ C_sq * (N : ℝ) ^ (7 / 4 : ℝ)) ∧
          (‖(N : ℂ)⁻¹ * ∑ r : BlockExt N a K, 1 / ((y r : ℂ) - z)‖ ≤
            C_ext + C_sq * ((N : ℝ) ^ (3 / 4 : ℝ) * z.im)) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  set C_Δ : ℝ := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  have hCΔ_pos : 0 < C_Δ := by positivity
  set δ_sc : ℝ := Real.pi * κ' / 2
  have hδ_sc_pos : 0 < δ_sc := by positivity
  have hδ_sc_lt : δ_sc < 4 := by
    have h1 : Real.pi < 4 := Real.pi_lt_four
    have h2 : κ' < 1 / 2 := hκ'.2
    dsimp only [δ_sc]; nlinarith
  have hd_disc : 0 < 4 - (2 - δ_sc / 2) ^ 2 := by nlinarith
  set C_pv : ℝ := 16 / (Real.pi * δ_sc) +
    2 * δ_sc / (Real.pi * Real.sqrt (4 - (2 - δ_sc / 2) ^ 2))
  have hCpv_pos : 0 < C_pv := by positivity
  set C_sq : ℝ := 2 * (64 / (Real.pi * κ') ^ 2 + 120 + 2 / Real.pi ^ 2)
  have hCsq_pos : 0 < C_sq := by positivity
  set C_ext : ℝ := C_pv + 18 + 1 / (Real.pi * (1 / 8 : ℝ))
  have hCext_pos : 0 < C_ext := by positivity
  obtain ⟨N_Δ, _, hN_Δ⟩ := exists_nat_rpow_neg_le_bes
    (C := C_Δ) (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨N_edge, _, hN_edge⟩ := exists_nat_rpow_neg_le_bes
    (C := 40) (α := -(2 / 3 : ℝ) + 4 * τ) (by linarith) (by positivity : 0 < Real.pi * κ' / 8)
  obtain ⟨N_kap, _, hN_kap⟩ := exists_nat_rpow_neg_le_bes
    (C := 16) (α := -(1 : ℝ)) (by norm_num) hκ'_pos
  obtain ⟨N_pv, _, hN_pv⟩ := exists_nat_rpow_neg_le_bes
    (C := 1 / 8) (α := -(3 / 4 : ℝ)) (by norm_num) (by positivity : 0 < δ_sc / 4)
  set w_coef : ℝ := 2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)
  have hw_coef_pos : 0 < w_coef := by
    have : 0 < Real.sqrt (κ' * Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  obtain ⟨N_sep1, _, hN_sep1⟩ := exists_nat_rpow_neg_le_bes
    (C := 2 * C_Δ) (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨N_sep2, _, hN_sep2⟩ := exists_nat_rpow_neg_le_bes
    (C := 2 * w_coef) (α := -(1 / 4 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨N_hedge, _, hN_hedge⟩ := exists_nat_rpow_neg_le_bes
    (C := C_Δ + 40) (α := -(2 / 3 : ℝ) + 4 * τ) (by linarith)
    (by positivity : 0 < κ' * Real.pi / 32)
  set C_r1 : ℝ := (120 + C_Δ + 4) / (κ' * Real.pi / 16) ^ 2 +
    (4 / Real.pi) * (C_Δ + w_coef) * 8 + (3 + 3 * (C_Δ + w_coef) / Real.pi) * 8
  obtain ⟨N_r1, _, hN_r1⟩ := exists_nat_rpow_neg_le_bes
    (C := C_r1) (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  let N_a := max 16 (max N_Δ (max N_edge (max N_kap N_pv)))
  let N_b := max N_sep1 (max N_sep2 (max N_hedge N_r1))
  refine ⟨max N_a N_b, C_sq, C_ext, le_trans (le_max_left _ _) (le_max_left _ _),
    hCsq_pos, hCext_pos, ?_⟩
  intro N a K ha hN hN_ge ha_lo haK_hi hK_hi y hy E_z hEz_sep z hz_re hz_im
  have hNa : N_a ≤ N := (le_max_left _ _).trans hN_ge
  have hNb : N_b ≤ N := (le_max_right _ _).trans hN_ge
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hNa
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_Δ' := hN_Δ N ((le_max_left _ _).trans ((le_max_right _ _).trans hNa))
  have hN_edge' := hN_edge N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hNa)))
  have hN_kap' := hN_kap N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hNa))))
  have hN_pv' := hN_pv N ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hNa))))
  have hN_sep1' := hN_sep1 N ((le_max_left _ _).trans hNb)
  have hN_sep2' := hN_sep2 N ((le_max_left _ _).trans ((le_max_right _ _).trans hNb))
  have hN_hedge' := hN_hedge N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hNb)))
  have hN_r1' := hN_r1 N ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hNb)))
  have hκN16 : 16 ≤ κ' * (N : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hN_pos] at hN_kap'
    linarith
  set Δ_b : ℝ := bulkRigidityScale N κ' τ
  have hΔb_pos : 0 < Δ_b := by dsimp only [Δ_b]; rw [bulkRigidityScale_def]; positivity
  have hΔb_le : Δ_b ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    dsimp only [Δ_b]; rw [bulkRigidityScale_def]
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
        (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hpow, show C_Δ * ((N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) =
      (C_Δ * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right hN_Δ' (Real.rpow_nonneg hN_pos.le _)
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy).1
  have hy_tol : ∀ r : BlockExt N a K,
      |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1 :=
    (extRigidEvent_def N a K τ ▸ hy).2
  have hext_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y r - classicalIncLoc N r.1| ≤ Δ_b :=
    fun r hr1 hr2 ↦ (hy_tol r).trans (rigidityTol_le_bulkRigidityScale_of_le hN1 hκ'_pos hr1 hr2)
  have hL_tol : |y (blockLeftIdx ha hN) - classicalIncLoc N (blockLeftIdx ha hN).1| ≤ Δ_b := by
    refine hext_bulk (blockLeftIdx ha hN) ?_ ?_
    · rw [blockLeftIdx_def, Nat.cast_sub ha, Nat.cast_one]; linarith only [ha_lo, hκN16]
    · rw [blockLeftIdx_def]
      have : ((a - 1 : ℕ) : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a - 1 ≤ a + K)
      linarith only [this, haK_hi, hκ'_pos, hN_pos, mul_pos hκ'_pos hN_pos]
  have hR_tol : |y (blockRightIdx hN) - classicalIncLoc N (blockRightIdx hN).1| ≤ Δ_b := by
    refine hext_bulk (blockRightIdx hN) ?_ ?_
    · rw [blockRightIdx_def]
      have : (a : ℝ) + 1 ≤ ((a + K : ℕ) : ℝ) + 1 := by
        push_cast; linarith only [Nat.cast_nonneg (α := ℝ) K]
      linarith only [this, ha_lo]
    · rw [blockRightIdx_def]; linarith only [haK_hi, hκ'_pos, hN_pos, mul_pos hκ'_pos hN_pos]
  have hEz_L : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      E_z - classicalIncLoc N (blockLeftIdx ha hN).1 := le_trans hEz_sep (min_le_left _ _)
  have hEz_R : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hN).1 - E_z := le_trans hEz_sep (min_le_right _ _)
  have hsep_pt : ∀ r : BlockExt N a K,
      (r.1.val < a → (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ E_z - y r) ∧
      (a + K ≤ r.1.val → (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ y r - E_z) := by
    intro r; constructor
    · intro hr
      have hyr_le : y r ≤ y (blockLeftIdx ha hN) := by
        rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with h | h
        · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact h
          rw [this]
        · exact ((extWeylChamber_def N a K ▸ hy_ch) r (blockLeftIdx ha hN)
            (by rw [Fin.lt_def, blockLeftIdx_def]; exact h)).le
      linarith only [hyr_le, (abs_le.mp hL_tol).2, hΔb_le, hEz_L]
    · intro hr
      have hyr_ge : y (blockRightIdx hN) ≤ y r := by
        rcases eq_or_lt_of_le hr with h | h
        · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact h
          rw [this]
        · exact ((extWeylChamber_def N a K ▸ hy_ch) (blockRightIdx hN) r
            (by rw [Fin.lt_def, blockRightIdx_def]; exact h)).le
      linarith only [hyr_ge, (abs_le.mp hR_tol).1, hΔb_le, hEz_R]
  have h1 : ∀ r : BlockExt N a K,
      (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |y r - E_z| := by
    intro r; rcases r.2 with hr | hr
    · exact ((hsep_pt r).1 hr).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · exact ((hsep_pt r).2 hr).trans (le_abs_self _)
  have h2 : ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 ≤ C_sq * (N : ℝ) ^ (7 / 4 : ℝ) := by
    dsimp only [C_sq]
    exact sum_inv_sq_ext_le_aux ha hN hN1 hκ' ha_lo haK_hi hκN16 hN_edge'
      hy_tol hΔb_le hEz_L hEz_R h1
  have hdiff_z : ‖(N : ℂ)⁻¹ * ∑ r : BlockExt N a K,
      (1 / ((y r : ℂ) - z) - 1 / ((y r : ℂ) - (E_z : ℂ)))‖ ≤
      C_sq * ((N : ℝ) ^ (3 / 4 : ℝ) * z.im) := by
    have hpt : ∀ r : BlockExt N a K,
        ‖1 / ((y r : ℂ) - z) - 1 / ((y r : ℂ) - (E_z : ℂ))‖ ≤
          z.im / (y r - E_z) ^ 2 := fun r ↦ by
      have hne_z : (y r : ℂ) - z ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at him
        linarith only [him, hz_im]
      have hne_E : y r - E_z ≠ 0 := by
        have := h1 r
        have hpos : 0 < (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
        intro h0; rw [h0, abs_zero] at this; linarith
      have hne_EC : (y r : ℂ) - (E_z : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hne_E
      have hid : 1 / ((y r : ℂ) - z) - 1 / ((y r : ℂ) - (E_z : ℂ)) =
          (z - (E_z : ℂ)) / (((y r : ℂ) - z) * ((y r : ℂ) - (E_z : ℂ))) := by
        field_simp [hne_z, hne_EC]; ring
      have hz_sub : z - (E_z : ℂ) = Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp [hz_re]
      have hnorm_E : ‖(y r : ℂ) - (E_z : ℂ)‖ = |y r - E_z| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hnorm_z : |y r - E_z| ≤ ‖(y r : ℂ) - z‖ := by
        have hre : ((y r : ℂ) - z).re = y r - E_z := by simp [hz_re]
        rw [← hre]; exact Complex.abs_re_le_norm _
      rw [hid, hz_sub, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hz_im.le, hnorm_E, ← sq_abs (y r - E_z), sq]
      exact div_le_div_of_nonneg_left hz_im.le
        (mul_pos (abs_pos.mpr hne_E) (abs_pos.mpr hne_E))
        (mul_le_mul_of_nonneg_right hnorm_z (abs_nonneg _))
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ r : BlockExt N a K,
            (1 / ((y r : ℂ) - z) - 1 / ((y r : ℂ) - (E_z : ℂ)))‖
        ≤ (N : ℝ)⁻¹ * ∑ r : BlockExt N a K,
            ‖1 / ((y r : ℂ) - z) - 1 / ((y r : ℂ) - (E_z : ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ r : BlockExt N a K, z.im / (y r - E_z) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hpt r) (by positivity)
      _ = (N : ℝ)⁻¹ * z.im * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 := by
          rw [mul_assoc]; refine congrArg ((N : ℝ)⁻¹ * ·) ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ (N : ℝ)⁻¹ * z.im * (C_sq * (N : ℝ) ^ (7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_sq * ((N : ℝ) ^ (3 / 4 : ℝ) * z.im) := by
          have hN_pow : (N : ℝ)⁻¹ * (N : ℝ) ^ (7 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; norm_num
          rw [← hN_pow]; ring
  let z₀ : Fin N → ℝ := fun i ↦
    if hi : i.val < a ∨ a + K ≤ i.val then y ⟨i, hi⟩ else classicalIncLoc N i
  have hz₀_all : ∀ m : Fin N, |z₀ m - classicalIncLoc N m| ≤ Δ_b + rigidityTol N τ m :=
    fun m ↦ by
      dsimp only [z₀]; split_ifs with hm
      · exact (hy_tol ⟨m, hm⟩).trans (le_add_of_nonneg_left hΔb_pos.le)
      · rw [sub_self, abs_zero]; linarith only [hΔb_pos, rigidityTol_nonneg N τ m]
  have hz₀_bulk : ∀ m : Fin N, (κ' / 2) * (N : ℝ) ≤ (m.val + 1 : ℝ) →
      (m.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |z₀ m - classicalIncLoc N m| ≤ Δ_b :=
    fun m hm1 hm2 ↦ by
      dsimp only [z₀]; split_ifs with hm
      · exact hext_bulk ⟨m, hm⟩ hm1 hm2
      · rw [sub_self, abs_zero]; exact hΔb_pos.le
  have hN34_pos : 0 < (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  set δ₀ : ℝ := (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
  have hδ₀_pos : 0 < δ₀ := by positivity
  set s_L : ℝ := E_z - δ₀
  set s_R : ℝ := E_z + δ₀
  have hL_lt_sL : classicalIncLoc N (blockLeftIdx ha hN).1 < s_L := by
    dsimp only [s_L, δ₀]; linarith only [hEz_L, hN34_pos]
  have hsR_lt_R : s_R < classicalIncLoc N (blockRightIdx hN).1 := by
    dsimp only [s_R, δ₀]; linarith only [hEz_R, hN34_pos]
  have hL_mem := classicalIncLoc_mem_Ioo N (blockLeftIdx ha hN).1
  have hR_mem := classicalIncLoc_mem_Ioo N (blockRightIdx hN).1
  have hsL_mem : s_L ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hL_mem.1, hL_lt_sL],
    by dsimp only [s_L, s_R] at *; linarith [hR_mem.2, hsR_lt_R, hδ₀_pos]⟩
  have hsR_mem : s_R ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by dsimp only [s_L, s_R] at *; linarith [hsL_mem.1, hδ₀_pos],
     by linarith [hR_mem.2, hsR_lt_R]⟩
  have hsL_cdf_lo : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) s_L := by
    have hc := strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
      ⟨hL_mem.1.le, hL_mem.2.le⟩ ⟨hsL_mem.1.le, hsL_mem.2.le⟩ hL_lt_sL.le
    rw [cdf_classicalIncLoc_eq, blockLeftIdx_def, Nat.cast_sub ha, Nat.cast_one] at hc
    have h1 : 5 * κ' / 8 ≤ (((a : ℝ) - 1) + 1 / 2) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; nlinarith only [ha_lo, hκN16]
    exact h1.trans hc
  have hsR_cdf_hi : cdf (semicircleReal 0 1) s_R ≤ 1 - 5 * κ' / 8 := by
    have hc := strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
      ⟨hsR_mem.1.le, hsR_mem.2.le⟩ ⟨hR_mem.1.le, hR_mem.2.le⟩ hsR_lt_R.le
    rw [cdf_classicalIncLoc_eq, blockRightIdx_def] at hc
    have h1 : (((a + K : ℕ) : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 - 5 * κ' / 8 := by
      rw [div_le_iff₀ hN_pos]; nlinarith only [haK_hi, hκN16]
    exact hc.trans h1
  have hsL_cdf_hi : cdf (semicircleReal 0 1) s_L ≤ 1 - 5 * κ' / 8 :=
    (strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
      ⟨hsL_mem.1.le, hsL_mem.2.le⟩ ⟨hsR_mem.1.le, hsR_mem.2.le⟩
      (by dsimp only [s_L, s_R]; linarith only [hδ₀_pos])).trans hsR_cdf_hi
  have hsR_cdf_lo : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) s_R :=
    hsL_cdf_lo.trans (strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
      ⟨hsL_mem.1.le, hsL_mem.2.le⟩ ⟨hsR_mem.1.le, hsR_mem.2.le⟩
      (by dsimp only [s_L, s_R]; linarith only [hδ₀_pos]))
  have hedge_sep : Δ_b + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32 := by
    have h1 : Δ_b ≤ C_Δ * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) := by
      dsimp only [Δ_b]; rw [bulkRigidityScale_def]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)) hCΔ_pos.le
    linarith only [h1, hN_hedge']
  have hsep_Ez : 2 * (Δ_b + w_coef / (N : ℝ)) ≤ δ₀ := by
    have hw : 2 * (w_coef / (N : ℝ)) ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hpow : (N : ℝ) ^ (-(1 : ℝ)) =
          (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [show 2 * (w_coef / (N : ℝ)) = 2 * w_coef * (N : ℝ) ^ (-(1 : ℝ)) by
          rw [Real.rpow_neg_one]; ring, hpow,
        show 2 * w_coef * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ))) =
          (2 * w_coef * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right hN_sep2' (Real.rpow_nonneg hN_pos.le _)
    have hΔ2 : 2 * Δ_b ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      dsimp only [Δ_b]; rw [bulkRigidityScale_def]
      have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
          (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [hpow, show 2 * (C_Δ * ((N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) *
        (N : ℝ) ^ (-(3 / 4 : ℝ)))) = (2 * C_Δ * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ)) *
        (N : ℝ) ^ (-(3 / 4 : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right hN_sep1' (Real.rpow_nonneg hN_pos.le _)
    dsimp only [δ₀]; linarith only [hw, hΔ2]
  have hextL := (riemann_ext_left_err hN1 hκ' hΔb_pos hκN16 hsL_cdf_lo hsL_cdf_hi hsL_mem
    (by dsimp only [s_L]; linarith only [hδ₀_pos]) z₀ hz₀_bulk hz₀_all hedge_sep
    (by dsimp only [s_L]; linarith only [hsep_Ez])).1
  have hextR := (riemann_ext_right_err hN1 hκ' hΔb_pos hκN16 hsR_cdf_lo hsR_cdf_hi hsR_mem
    (x := E_z) (by dsimp only [s_R]; linarith only [hδ₀_pos]) z₀ hz₀_bulk hz₀_all hedge_sep
    (by dsimp only [s_R]; linarith only [hsep_Ez])).1
  set S_L := Finset.univ.filter fun m : Fin N ↦ z₀ m ≤ s_L
  set S_R := Finset.univ.filter fun m : Fin N ↦ s_R ≤ z₀ m
  have herr_divN : ∀ {num : ℝ},
      num ≤ ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 2 +
        (4 / Real.pi) * (N : ℝ) * (Δ_b + w_coef / (N : ℝ)) / δ₀ +
        (3 + 3 * (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) / Real.pi) / δ₀) →
      num / (N : ℝ) ≤ 1 / 2 := by
    intro num hnum
    have hNΔ : (N : ℝ) * Δ_b = C_Δ * (N : ℝ) ^ (4 * τ) := by
      dsimp only [Δ_b]; rw [bulkRigidityScale_def]
      have hpow : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) = (N : ℝ) ^ (4 * τ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [← mul_assoc, mul_comm (N : ℝ) C_Δ, mul_assoc, hpow]
    have h4t1 : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) := Real.one_le_rpow hN1R (by positivity)
    have hNR_eq :
        (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) = C_Δ * (N : ℝ) ^ (4 * τ) + w_coef := by
      rw [add_mul, mul_comm Δ_b (N : ℝ), hNΔ, div_mul_cancel₀ _ hN_pos.ne']
    have hNR_le :
        (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) ≤ (C_Δ + w_coef) * (N : ℝ) ^ (4 * τ) := by
      rw [hNR_eq]; nlinarith only [h4t1, hw_coef_pos]
    have hN_m14_le :
        (N : ℝ) ^ (4 * τ) / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)
    have hN_d0 :
        (N : ℝ) ^ (4 * τ) / (δ₀ * (N : ℝ)) = 8 * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
      have hpow : (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hpow2 : (N : ℝ) ^ (4 * τ) * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ =
          (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
        rw [← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]; congr 1; ring
      dsimp only [δ₀]; rw [mul_assoc, hpow, ← hpow2]; ring
    have ht1 : (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 2 /
        (N : ℝ) ≤ ((120 + C_Δ + 4) / (κ' * Real.pi / 16) ^ 2) *
          (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
      have hA : 120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4 ≤
          (120 + C_Δ + 4) * (N : ℝ) ^ (4 * τ) := by rw [hNΔ]; nlinarith only [h4t1]
      calc (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) /
            (κ' * Real.pi / 16) ^ 2 / (N : ℝ)
          = ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (N : ℝ)) /
              (κ' * Real.pi / 16) ^ 2 := by ring
        _ ≤ (((120 + C_Δ + 4) * (N : ℝ) ^ (4 * τ)) / (N : ℝ)) /
              (κ' * Real.pi / 16) ^ 2 :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hA hN_pos.le) (by positivity)
        _ = ((120 + C_Δ + 4) / (κ' * Real.pi / 16) ^ 2) *
              ((N : ℝ) ^ (4 * τ) / (N : ℝ)) := by ring
        _ ≤ ((120 + C_Δ + 4) / (κ' * Real.pi / 16) ^ 2) *
              (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) :=
            mul_le_mul_of_nonneg_left hN_m14_le (by positivity)
    have ht2 : (4 / Real.pi) * (N : ℝ) * (Δ_b + w_coef / (N : ℝ)) / δ₀ / (N : ℝ) ≤
        ((4 / Real.pi) * (C_Δ + w_coef) * 8) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
      calc (4 / Real.pi) * (N : ℝ) * (Δ_b + w_coef / (N : ℝ)) / δ₀ / (N : ℝ)
          = (4 / Real.pi) * ((Δ_b + w_coef / (N : ℝ)) * (N : ℝ)) /
              (δ₀ * (N : ℝ)) := by ring
        _ ≤ (4 / Real.pi) * ((C_Δ + w_coef) * (N : ℝ) ^ (4 * τ)) / (δ₀ * (N : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNR_le (by positivity))
              (by positivity)
        _ = (4 / Real.pi) * (C_Δ + w_coef) *
              ((N : ℝ) ^ (4 * τ) / (δ₀ * (N : ℝ))) := by ring
        _ = ((4 / Real.pi) * (C_Δ + w_coef) * 8) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
            rw [hN_d0]; ring
    have ht3 : (3 + 3 * (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) / Real.pi) / δ₀ / (N : ℝ) ≤
        ((3 + 3 * (C_Δ + w_coef) / Real.pi) * 8) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
      have hA : 3 + 3 * (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) / Real.pi ≤
          (3 + 3 * (C_Δ + w_coef) / Real.pi) * (N : ℝ) ^ (4 * τ) := by
        rw [show 3 * (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) =
          3 * ((Δ_b + w_coef / (N : ℝ)) * (N : ℝ)) by ring, hNR_eq,
          show 3 + 3 * (C_Δ * (N : ℝ) ^ (4 * τ) + w_coef) / Real.pi =
            (3 + 3 * w_coef / Real.pi) + (3 * C_Δ / Real.pi) * (N : ℝ) ^ (4 * τ) by ring,
          show (3 + 3 * (C_Δ + w_coef) / Real.pi) * (N : ℝ) ^ (4 * τ) =
            (3 + 3 * w_coef / Real.pi) * (N : ℝ) ^ (4 * τ) +
              (3 * C_Δ / Real.pi) * (N : ℝ) ^ (4 * τ) by ring]
        nlinarith only [h4t1, show 0 ≤ 3 + 3 * w_coef / Real.pi by positivity]
      calc (3 + 3 * (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) / Real.pi) / δ₀ / (N : ℝ)
          = (3 + 3 * (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) / Real.pi) /
              (δ₀ * (N : ℝ)) := by ring
        _ ≤ ((3 + 3 * (C_Δ + w_coef) / Real.pi) * (N : ℝ) ^ (4 * τ)) / (δ₀ * (N : ℝ)) :=
            div_le_div_of_nonneg_right hA (by positivity)
        _ = (3 + 3 * (C_Δ + w_coef) / Real.pi) *
              ((N : ℝ) ^ (4 * τ) / (δ₀ * (N : ℝ))) := by ring
        _ = ((3 + 3 * (C_Δ + w_coef) / Real.pi) * 8) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
            rw [hN_d0]; ring
    calc num / (N : ℝ)
        ≤ ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ_b + 4) / (κ' * Real.pi / 16) ^ 2 +
            (4 / Real.pi) * (N : ℝ) * (Δ_b + w_coef / (N : ℝ)) / δ₀ +
            (3 + 3 * (Δ_b + w_coef / (N : ℝ)) * (N : ℝ) / Real.pi) / δ₀) / (N : ℝ) :=
          div_le_div_of_nonneg_right hnum hN_pos.le
      _ ≤ C_r1 * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
          rw [add_div, add_div]; dsimp only [C_r1]; linarith only [ht1, ht2, ht3]
      _ ≤ 1 / 2 := hN_r1'
  have hL_err_divN : |(N : ℝ)⁻¹ * ∑ m ∈ S_L, 1 / (E_z - z₀ m) -
      ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (E_z - t)| ≤ 1 / 2 := by
    rw [show (N : ℝ)⁻¹ * ∑ m ∈ S_L, 1 / (E_z - z₀ m) -
        ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (E_z - t) =
        (∑ m ∈ S_L, 1 / (E_z - z₀ m) -
          (N : ℝ) * ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (E_z - t)) / (N : ℝ) by
      field_simp [hN_pos.ne'], abs_div, abs_of_pos hN_pos]
    rw [show E_z - s_L = δ₀ by dsimp only [s_L]; ring] at hextL
    exact herr_divN hextL
  have hR_err_divN : |(N : ℝ)⁻¹ * ∑ m ∈ S_R, 1 / (E_z - z₀ m) -
      ∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (E_z - t)| ≤ 1 / 2 := by
    rw [show (N : ℝ)⁻¹ * ∑ m ∈ S_R, 1 / (E_z - z₀ m) -
        ∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (E_z - t) =
        (∑ m ∈ S_R, 1 / (E_z - z₀ m) -
          (N : ℝ) * ∫ t in s_R..(2 : ℝ), stdSemicircleDensity t / (E_z - t)) / (N : ℝ) by
      field_simp [hN_pos.ne'], abs_div, abs_of_pos hN_pos]
    rw [show s_R - E_z = δ₀ by dsimp only [s_R]; ring] at hextR
    exact herr_divN hextR
  have hδ₀_lt : δ₀ < δ_sc / 2 := by
    have h1 : (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ δ_sc / 4 := hN_pv'
    dsimp only [δ₀]; linarith only [h1, hδ_sc_pos]
  have hEz_lo : -2 + δ_sc ≤ E_z := by
    have h1 := cdf_semicircle_sub_le hsL_mem.1.le
    rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero, sub_neg_eq_add] at h1
    have h2 : 5 * κ' / 8 ≤ Real.pi⁻¹ * (s_L + 2) := hsL_cdf_lo.trans h1
    have h3 : 5 * (Real.pi * κ') / 8 ≤ s_L + 2 := by
      have := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this; linarith only [this]
    dsimp only [δ_sc, s_L] at h3 ⊢; nlinarith only [h3, hδ₀_pos, Real.pi_pos, hκ'_pos]
  have hEz_hi : E_z ≤ 2 - δ_sc := by
    have h1 := cdf_semicircle_sub_le hsR_mem.2.le
    rw [cdf_semicircleReal_zero_one_of_two_le le_rfl] at h1
    have h2 : 5 * κ' / 8 ≤ Real.pi⁻¹ * (2 - s_R) := by linarith only [hsR_cdf_hi, h1]
    have h3 : 5 * (Real.pi * κ') / 8 ≤ 2 - s_R := by
      have := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this; linarith only [this]
    dsimp only [δ_sc, s_R] at h3 ⊢; nlinarith only [h3, hδ₀_pos, Real.pi_pos, hκ'_pos]
  have hpv := semicircle_outer_pv_bound hδ_sc_pos hδ_sc_lt hδ₀_pos hδ₀_lt hEz_lo hEz_hi
  have hS_L_split : ∑ m ∈ S_L, 1 / (E_z - z₀ m) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < a), 1 / (E_z - z₀ m)) +
      (∑ m ∈ S_L.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K),
        1 / (E_z - z₀ m)) := by
    have heq : S_L = Finset.univ.filter (fun m : Fin N ↦ m.val < a) ∪
        S_L.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K) := by
      ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_L]
      refine ⟨fun hm ↦ ?_, ?_⟩
      · rcases lt_or_ge m.val a with hlt | hge
        · exact Or.inl hlt
        · rcases lt_or_ge m.val (a + K) with hlt2 | hge2
          · exact Or.inr ⟨hm, hge, hlt2⟩
          · have hz0 : z₀ m = y ⟨m, Or.inr hge2⟩ := by
              dsimp [z₀]; simp only [Or.inr hge2, ↓reduceDIte]
            have hpt := (hsep_pt ⟨m, Or.inr hge2⟩).2 hge2
            exfalso; dsimp only [s_L, δ₀] at hm; rw [hz0] at hm
            linarith only [hm, hpt, hN34_pos]
      · rintro (hlt | ⟨hm, _⟩)
        · have hz0 : z₀ m = y ⟨m, Or.inl hlt⟩ := by
            dsimp [z₀]; simp only [Or.inl hlt, ↓reduceDIte]
          have hpt := (hsep_pt ⟨m, Or.inl hlt⟩).1 hlt
          dsimp only [s_L, δ₀]; rw [hz0]; linarith only [hpt, hN34_pos]
        · exact hm
    conv_lhs =>
      rw [heq, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; omega)]
  have hS_R_split : ∑ m ∈ S_R, 1 / (E_z - z₀ m) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ a + K ≤ m.val), 1 / (E_z - z₀ m)) +
      (∑ m ∈ S_R.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K),
        1 / (E_z - z₀ m)) := by
    have heq : S_R = Finset.univ.filter (fun m : Fin N ↦ a + K ≤ m.val) ∪
        S_R.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K) := by
      ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_R]
      refine ⟨fun hm ↦ ?_, ?_⟩
      · rcases le_or_gt (a + K) m.val with hge2 | hlt2
        · exact Or.inl hge2
        · rcases le_or_gt a m.val with hge | hlt
          · exact Or.inr ⟨hm, hge, hlt2⟩
          · have hz0 : z₀ m = y ⟨m, Or.inl hlt⟩ := by
              dsimp [z₀]; simp only [Or.inl hlt, ↓reduceDIte]
            have hpt := (hsep_pt ⟨m, Or.inl hlt⟩).1 hlt
            exfalso; dsimp only [s_R, δ₀] at hm; rw [hz0] at hm
            linarith only [hm, hpt, hN34_pos]
      · rintro (hge2 | ⟨hm, _⟩)
        · have hz0 : z₀ m = y ⟨m, Or.inr hge2⟩ := by
            dsimp [z₀]; simp only [Or.inr hge2, ↓reduceDIte]
          have hpt := (hsep_pt ⟨m, Or.inr hge2⟩).2 hge2
          dsimp only [s_R, δ₀]; rw [hz0]; linarith only [hpt, hN34_pos]
        · exact hm
    conv_lhs =>
      rw [heq, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; omega)]
  have hN14_d0 : (N : ℝ) ^ (1 / 4 : ℝ) * (1 / δ₀) = 8 * (N : ℝ) := by
    have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ = (N : ℝ) := by
      rw [← Real.rpow_neg hN_pos.le, neg_neg, ← Real.rpow_add hN_pos]; norm_num
    dsimp only [δ₀]; rw [show (N : ℝ) ^ (1 / 4 : ℝ) *
      (1 / ((1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))) =
      8 * ((N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹) by ring, hpow]
  have hblk_le : ∀ (S : Finset (Fin N)),
      (∀ m ∈ S, δ₀ ≤ |E_z - z₀ m|) → |(N : ℝ)⁻¹ *
      ∑ m ∈ S.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K),
        1 / (E_z - z₀ m)| ≤ 8 := by
    intro S hgap
    set Sb := S.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K)
    have hcard : (Sb.card : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hsub : Sb.image (fun m : Fin N ↦ m.val - a) ⊆ Finset.range K := by
        intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨m, hm, rfl⟩
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hm).2; omega)
      have hinj := Finset.card_image_of_injOn (s := Sb) (f := fun m : Fin N ↦ m.val - a)
        (fun m1 hm1 m2 hm2 h ↦ Fin.ext (by
          have h1' := (Finset.mem_filter.mp hm1).2
          have h2' := (Finset.mem_filter.mp hm2).2; dsimp only at h; omega))
      exact (Nat.cast_le.mpr
        (by rw [← hinj]; exact (Finset.card_le_card hsub).trans (by simp))).trans hK_hi
    have hsum : |∑ m ∈ Sb, 1 / (E_z - z₀ m)| ≤ (Sb.card : ℝ) * (1 / δ₀) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (f := fun m ↦ |1 / (E_z - z₀ m)|) (g := fun _ ↦ 1 / δ₀)
          fun m hm ↦ by
            rw [abs_div, abs_one, one_div, one_div]
            exact inv_anti₀ hδ₀_pos (hgap m (Finset.mem_filter.mp hm).1)).trans
          (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ)⁻¹ * |∑ m ∈ Sb, 1 / (E_z - z₀ m)|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) ^ (1 / 4 : ℝ) * (1 / δ₀)) := mul_le_mul_of_nonneg_left
          (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) (by positivity)
      _ = 8 := by rw [hN14_d0]; field_simp [hN_pos.ne']
  have hL_blk_le := hblk_le S_L fun m hm ↦ by
    have hm' : z₀ m ≤ s_L := (Finset.mem_filter.mp hm).2
    have hle : δ₀ ≤ E_z - z₀ m := by dsimp only [s_L] at hm'; linarith only [hm']
    exact hle.trans (le_abs_self _)
  have hR_blk_le := hblk_le S_R fun m hm ↦ by
    have hm' : s_R ≤ z₀ m := (Finset.mem_filter.mp hm).2
    have hle : δ₀ ≤ z₀ m - E_z := by dsimp only [s_R] at hm'; linarith only [hm']
    rw [abs_sub_comm]; exact hle.trans (le_abs_self _)
  have hsum_ext_eq : ∑ r : BlockExt N a K, 1 / (y r - E_z) =
      -((∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < a), 1 / (E_z - z₀ m)) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ a + K ≤ m.val),
          1 / (E_z - z₀ m))) := by
    have hsplit_ext : ∑ r : BlockExt N a K, 1 / (y r - E_z) =
        (∑ r ∈ Finset.univ.filter (fun r : BlockExt N a K ↦ r.1.val < a), 1 / (y r - E_z)) +
        (∑ r ∈ Finset.univ.filter (fun r : BlockExt N a K ↦ a + K ≤ r.1.val),
          1 / (y r - E_z)) := by
      have huniv : (Finset.univ : Finset (BlockExt N a K)) =
          Finset.univ.filter (fun r ↦ r.1.val < a) ∪
            Finset.univ.filter (fun r ↦ a + K ≤ r.1.val) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact r.2
      conv_lhs =>
        rw [huniv, Finset.sum_union (Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ by omega)]
    have hL_bij : ∑ r ∈ Finset.univ.filter (fun r : BlockExt N a K ↦ r.1.val < a),
        1 / (y r - E_z) =
        -(∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.val < a), 1 / (E_z - z₀ m)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun r ↦ r.1) (fun m ↦ if hm : m.val < a then ⟨m, Or.inl hm⟩
        else blockLeftIdx ha hN)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2])
        (fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2])
        (fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2]) fun r hr ↦ by
        have hr' := (Finset.mem_filter.mp hr).2
        have hz0 : z₀ r.1 = y r := by dsimp only [z₀]; simp only [Or.inl hr', ↓reduceDIte]
        rw [hz0, one_div, one_div, show E_z - y r = -(y r - E_z) by ring, neg_inv, neg_neg]
    have hR_bij : ∑ r ∈ Finset.univ.filter (fun r : BlockExt N a K ↦ a + K ≤ r.1.val),
        1 / (y r - E_z) =
        -(∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ a + K ≤ m.val),
          1 / (E_z - z₀ m)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun r ↦ r.1)
        (fun m ↦ if hm : a + K ≤ m.val then ⟨m, Or.inr hm⟩ else blockRightIdx hN)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2])
        (fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2])
        (fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2]) fun r hr ↦ by
        have hr' := (Finset.mem_filter.mp hr).2
        have hz0 : z₀ r.1 = y r := by dsimp only [z₀]; simp only [Or.inr hr', ↓reduceDIte]
        rw [hz0, one_div, one_div, show E_z - y r = -(y r - E_z) by ring, neg_inv, neg_neg]
    rw [hsplit_ext, hL_bij, hR_bij]; ring
  have hreal_bound : |(N : ℝ)⁻¹ * ∑ r : BlockExt N a K, 1 / (y r - E_z)| ≤ C_ext := by
    have heq_neg : (N : ℝ)⁻¹ * ∑ r : BlockExt N a K, 1 / (y r - E_z) =
        -(((N : ℝ)⁻¹ * ∑ m ∈ S_L, 1 / (E_z - z₀ m)) +
          ((N : ℝ)⁻¹ * ∑ m ∈ S_R, 1 / (E_z - z₀ m)) -
          (N : ℝ)⁻¹ * ∑ m ∈ S_L.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K),
            1 / (E_z - z₀ m) -
          (N : ℝ)⁻¹ * ∑ m ∈ S_R.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K),
            1 / (E_z - z₀ m)) := by
      rw [hsum_ext_eq, hS_L_split, hS_R_split]; ring
    rw [heq_neg, abs_neg]
    have htri1 := abs_sub
      (((N : ℝ)⁻¹ * ∑ m ∈ S_L, 1 / (E_z - z₀ m)) +
        ((N : ℝ)⁻¹ * ∑ m ∈ S_R, 1 / (E_z - z₀ m)) -
        (N : ℝ)⁻¹ * ∑ m ∈ S_L.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K),
          1 / (E_z - z₀ m))
      ((N : ℝ)⁻¹ * ∑ m ∈ S_R.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K),
        1 / (E_z - z₀ m))
    have htri2 := abs_sub
      (((N : ℝ)⁻¹ * ∑ m ∈ S_L, 1 / (E_z - z₀ m)) +
        ((N : ℝ)⁻¹ * ∑ m ∈ S_R, 1 / (E_z - z₀ m)))
      ((N : ℝ)⁻¹ * ∑ m ∈ S_L.filter (fun m : Fin N ↦ a ≤ m.val ∧ m.val < a + K),
        1 / (E_z - z₀ m))
    have hmain : |((N : ℝ)⁻¹ * ∑ m ∈ S_L, 1 / (E_z - z₀ m)) +
        ((N : ℝ)⁻¹ * ∑ m ∈ S_R, 1 / (E_z - z₀ m))| ≤ C_pv + 1 := by
      have hsub1 := abs_le.mp hL_err_divN
      have hsub2 := abs_le.mp hR_err_divN
      have hpv' := abs_le.mp hpv
      dsimp only [C_pv]; rw [abs_le]
      constructor <;> linarith only [hsub1.1, hsub1.2, hsub2.1, hsub2.2, hpv'.1, hpv'.2]
    have hextra : (0 : ℝ) < 1 / (Real.pi * (1 / 8 : ℝ)) := by positivity
    dsimp only [C_ext]; linarith only [htri1, htri2, hmain, hL_blk_le, hR_blk_le, hextra]
  have hcomplex_Ez :
      ‖(N : ℂ)⁻¹ * ∑ r : BlockExt N a K, 1 / ((y r : ℂ) - (E_z : ℂ))‖ ≤ C_ext := by
    have hcast : (N : ℂ)⁻¹ * ∑ r : BlockExt N a K, 1 / ((y r : ℂ) - (E_z : ℂ)) =
        (((N : ℝ)⁻¹ * ∑ r : BlockExt N a K, 1 / (y r - E_z) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]; exact hreal_bound
  have hcomplex_z : ‖(N : ℂ)⁻¹ * ∑ r : BlockExt N a K, 1 / ((y r : ℂ) - z)‖ ≤
      C_ext + C_sq * ((N : ℝ) ^ (3 / 4 : ℝ) * z.im) := by
    have heq : (N : ℂ)⁻¹ * ∑ r : BlockExt N a K, 1 / ((y r : ℂ) - z) =
        ((N : ℂ)⁻¹ * ∑ r : BlockExt N a K, 1 / ((y r : ℂ) - (E_z : ℂ))) +
          ((N : ℂ)⁻¹ * ∑ r : BlockExt N a K,
            (1 / ((y r : ℂ) - z) - 1 / ((y r : ℂ) - (E_z : ℂ)))) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg ((N : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ by ring)
    rw [heq]; exact (norm_add_le _ _).trans (add_le_add hcomplex_Ez hdiff_z)
  exact ⟨h1, h2, hcomplex_z⟩

end ProbabilityTheory
