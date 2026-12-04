/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Survival.LTRC.IPCWUStat

import PaperLib.Statistics.Survival.LTRC.IPCWAsymptoticNormality
import TauCeti.Probability.Moments.Pi

/-!
# Plug-In Variance Estimator Consistency and Studentized IPCW CLTs

This module proves consistency in probability of the plug-in empirical variance estimator
(`ltrcMarkedIPCWVarEst` and `ltrcIPCWVarEst`) and Studentized Gaussian central limit theorems for
marked and unmarked inverse probability of censoring and truncation weighted (IPCW) $U$-statistics
under left truncation and right censoring, established unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Statistics.Survival.ltrc_marked_ipcw_varEst_consistency`: consistency in probability
  $\widehat\sigma_c^2 \xrightarrow{\mathbb{P}} \sigma_c^2$ for marked IPCW LTRC $U$-statistics.
* `PaperLib.Statistics.Survival.ltrc_ipcw_varEst_consistency`: consistency in probability
  $\widehat\sigma_c^2 \xrightarrow{\mathbb{P}} \sigma_c^2$ for unmarked IPCW LTRC $U$-statistics.
* `PaperLib.Statistics.Survival.ltrc_marked_ipcw_ustat_studentized_clt`: Studentized Gaussian CLT
  $\sqrt{n}(\widehat U_n - \theta) / ((r + 1)\sqrt{\widehat\sigma_c^2}) \xrightarrow{d}
  \mathcal{N}(0, 1)$ for marked IPCW LTRC $U$-statistics when $\sigma_c^2 > 0$.
* `PaperLib.Statistics.Survival.ltrc_ipcw_ustat_studentized_clt`: Studentized Gaussian CLT for
  unmarked IPCW LTRC $U$-statistics when $\sigma_c^2 > 0$.

## References

* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), John Wiley &
  Sons, Inc., New York, doi:10.1002/9780470316962, ISBN 0-471-19745-9, MR1700749.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

survival analysis, left truncation, right censoring, IPCW, U-statistics, variance estimation,
Studentized CLT
-/

public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory Set
open _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.Statistics.Survival

/-! ### 1. Measurability and Algebraic Perturbation Helpers -/

section Helpers

private lemma measurable_ltrcUncensored {Ω : Type*} [MeasurableSpace Ω] {X C : Ω → ℝ}
    (hX : Measurable X) (hC : Measurable C) :
    Measurable fun ω ↦ decide (X ω < C ω) :=
  measurable_to_bool
    (by
      rw [show (fun ω ↦ decide (X ω < C ω)) ⁻¹' {true} = {ω | X ω < C ω} from by
        ext ω; simp]
      exact measurableSet_lt hX hC)

private lemma indepFun_prod_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {CL : Ω → ℝ × ℝ} (hIndep : IndepFun X CL P) :
    IndepFun (fun ω ↦ (X ω, ())) CL P :=
  hIndep.comp (measurable_id.prodMk measurable_const) measurable_id

private lemma measurable_comp_fst_pi {r : ℕ} {h : (Fin (r + 1) → ℝ) → ℝ}
    (hh : Measurable h) :
    Measurable fun u : Fin (r + 1) → ℝ × Unit ↦ h fun i ↦ (u i).1 :=
  hh.comp (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))

private lemma abs_empAvg_finFun_sub_le {n d : ℕ} (hn_pos : (0 : ℝ) < n)
    {f g : (Fin d → Fin n) → ℝ} {δ : ℝ} (hfg : ∀ e, |f e - g e| ≤ δ) :
    |(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, f e -
      (n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g e| ≤ δ := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc (n : ℝ)⁻¹ ^ d * |∑ e : Fin d → Fin n, (f e - g e)|
      ≤ (n : ℝ)⁻¹ ^ d * ∑ _ : Fin d → Fin n, δ :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ hfg e))
          (by positivity)
    _ = (n : ℝ)⁻¹ ^ d * ((n : ℝ) ^ d * δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
    _ = δ := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn_pos.ne', one_pow, one_mul]

private lemma ltrcMarkedIPCWKernel_perturbation_bound {Ω β : Type*}
    {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β} {W What_z : ℝ → ℝ}
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ} {a τ cW Mh ε_W : ℝ}
    (hcW : 0 < cW) (hε_W : 0 ≤ ε_W) (hεW_half : ε_W ≤ cW / 2)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ W x) (hMh_nn : 0 ≤ Mh)
    (hh_supp : ∀ u, (∃ i, (u i).1 ∉ Set.Icc a τ) → h u = 0) (hh_bd : ∀ u, |h u| ≤ Mh)
    (hW_ok : ∀ x ∈ Set.Icc a τ, |What_z x - W x| ≤ ε_W) (y : Fin (r + 1) → Ω) :
    |ltrcMarkedIPCWKernel L T δ M What_z h y - ltrcMarkedIPCWKernel L T δ M W h y| ≤
      (r + 1 : ℝ) * (Mh + 1) * (cW⁻¹ + cW⁻¹) ^ r * (2 * cW⁻¹ ^ 2) * ε_W := by
  let δ' : Ω → Bool := fun ω ↦ δ ω && decide (T ω ∈ Set.Icc a τ)
  have hWhat_res :
      ltrcMarkedIPCWKernel L T δ M What_z h y = ltrcMarkedIPCWKernel L T δ' M What_z h y :=
    ltrcMarkedIPCWKernel_eq_restrict_support L T δ M What_z (Set.Icc a τ) hh_supp y
  have hW_res :
      ltrcMarkedIPCWKernel L T δ M W h y = ltrcMarkedIPCWKernel L T δ' M W h y :=
    ltrcMarkedIPCWKernel_eq_restrict_support L T δ M W (Set.Icc a τ) hh_supp y
  rw [hWhat_res, hW_res]
  have hKer_diff := abs_ltrcMarkedIPCWKernel_sub_le (L := L) (M := M) hcW hε_W hεW_half
    (fun ω hδ' _ ↦ by
      change (δ ω && decide (T ω ∈ Set.Icc a τ)) = true at hδ'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hδ'
      exact hδ'.2)
    hw_lb hW_ok h y
  have hOne_le : ltrcMarkedIPCWKernel L T δ' M (fun _ ↦ 1) (fun u ↦ |h u|) y ≤ Mh := by
    rw [ltrcMarkedIPCWKernel_def, inv_one]
    have hProd_le : (∏ i : Fin (r + 1),
        if δ' (y i) = true ∧ L (y i) < T (y i) then (1 : ℝ) else 0) ≤ 1 := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> norm_num)
        (fun _ _ ↦ ?_)).trans_eq Finset.prod_const_one
      split_ifs <;> norm_num
    calc |h (fun i ↦ (T (y i), M (y i)))| *
          (∏ i : Fin (r + 1), if δ' (y i) = true ∧ L (y i) < T (y i) then (1 : ℝ) else 0)
        ≤ Mh * 1 := mul_le_mul (hh_bd _) hProd_le
            (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hMh_nn
      _ = Mh := mul_one Mh
  have hBase_le : cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W ≤ cW⁻¹ + cW⁻¹ := by
    have hStep : 2 * cW⁻¹ ^ 2 * ε_W ≤ 2 * cW⁻¹ ^ 2 * (cW / 2) :=
      mul_le_mul_of_nonneg_left hεW_half (by positivity)
    have hHalf : 2 * cW⁻¹ ^ 2 * (cW / 2) = cW⁻¹ := by field_simp [hcW.ne']
    linarith
  have hPow_le := pow_le_pow_left₀ (by positivity) hBase_le r
  calc |ltrcMarkedIPCWKernel L T δ' M What_z h y - ltrcMarkedIPCWKernel L T δ' M W h y|
      ≤ Mh * ((r + 1 : ℝ) * (cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W) ^ r * (2 * cW⁻¹ ^ 2 * ε_W)) :=
        hKer_diff.trans (mul_le_mul_of_nonneg_right hOne_le (by positivity))
    _ ≤ (Mh + 1) * ((r + 1 : ℝ) * (cW⁻¹ + cW⁻¹) ^ r * (2 * cW⁻¹ ^ 2 * ε_W)) := by
        gcongr; linarith
    _ = (r + 1 : ℝ) * (Mh + 1) * (cW⁻¹ + cW⁻¹) ^ r * (2 * cW⁻¹ ^ 2) * ε_W := by ring

private lemma ltrcMarkedIPCWVarEst_ratio_sub_bound {η_x etahat_x W_x What_x : ℝ}
    {cW Mη ε_W ε_eta : ℝ} (hcW : 0 < cW) (hε_W : 0 ≤ ε_W) (hε_eta : 0 ≤ ε_eta)
    (hW_lb : cW ≤ W_x) (hWhat_lb : cW / 2 ≤ What_x)
    (hW_err : |What_x - W_x| ≤ ε_W) (hη_bd : |η_x| ≤ Mη)
    (heta_err : |etahat_x - η_x| ≤ ε_eta) :
    |etahat_x / What_x - η_x / W_x| ≤
      2 * cW⁻¹ * ε_eta + 2 * cW⁻¹ ^ 2 * max Mη 0 * ε_W := by
  have hW_pos : 0 < W_x := hcW.trans_le hW_lb
  have hWhat_pos : 0 < What_x := (half_pos hcW).trans_le hWhat_lb
  have hRatio_id :
      etahat_x / What_x - η_x / W_x =
        (etahat_x - η_x) / What_x - η_x * ((What_x - W_x) / (What_x * W_x)) := by
    field_simp [hWhat_pos.ne', hW_pos.ne']
    ring
  rw [hRatio_id]
  have hRatio_eta : |(etahat_x - η_x) / What_x| ≤ 2 * cW⁻¹ * ε_eta := by
    rw [abs_div, abs_of_pos hWhat_pos]
    calc |etahat_x - η_x| / What_x
        ≤ ε_eta / (cW / 2) := div_le_div₀ hε_eta heta_err (half_pos hcW) hWhat_lb
      _ = 2 * cW⁻¹ * ε_eta := by field_simp [hcW.ne']
  have hRatio_W :
      |η_x * ((What_x - W_x) / (What_x * W_x))| ≤ 2 * cW⁻¹ ^ 2 * max Mη 0 * ε_W := by
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hWhat_pos hW_pos)]
    have hDen_lb : cW ^ 2 / 2 ≤ What_x * W_x := by
      calc cW ^ 2 / 2 = (cW / 2) * cW := by ring
        _ ≤ What_x * W_x := mul_le_mul hWhat_lb hW_lb hcW.le hWhat_pos.le
    calc |η_x| * (|What_x - W_x| / (What_x * W_x))
        ≤ max Mη 0 * (ε_W / (cW ^ 2 / 2)) :=
          mul_le_mul (hη_bd.trans (le_max_left _ _))
            (div_le_div₀ hε_W hW_err (by positivity) hDen_lb)
            (by positivity) (le_max_right _ _)
      _ = 2 * cW⁻¹ ^ 2 * max Mη 0 * ε_W := by field_simp [hcW.ne']
  exact (abs_sub _ _).trans (add_le_add hRatio_eta hRatio_W)

private lemma ltrcMarkedIPCWVarEst_psi_coord_bound {Ω β : Type*}
    {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β}
    {W What_z : ℝ → ℝ} {η etahat_z : Ω → ℝ → ℝ}
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ}
    {a τ cW Mη CK CK1 δ_res ε_W ε_eta : ℝ} {ψ : Ω → ℝ}
    (hcW : 0 < cW) (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ W x)
    (hh_supp : ∀ u, (∃ i, (u i).1 ∉ Set.Icc a τ) → h u = 0)
    (hη_bd : ∀ ω, ∀ x ∈ Set.Icc a τ, |η ω x| ≤ Mη)
    (hK_bd : ∀ y, |ltrcMarkedIPCWKernel L T δ M W h y| ≤ CK)
    (hδ_res : 0 < δ_res) (hδ1 : δ_res ≤ 1)
    (hε_W : 0 ≤ ε_W) (hεW_half : ε_W ≤ cW / 2) (hε_eta : 0 ≤ ε_eta)
    (hCK1_W : CK1 * ε_W ≤ δ_res / 6)
    (hProd_eta : (CK + 1) * (2 * cW⁻¹ * ε_eta) ≤ δ_res / 16)
    (hProd_W1 : (CK + 1) * (2 * cW⁻¹ ^ 2 * max Mη 0 * ε_W) ≤ δ_res / 16)
    (hProd_W2 : CK1 * (max Mη 0 * cW⁻¹ + 1) * ε_W ≤ δ_res / 8)
    (hK_pert : ∀ y : Fin (r + 1) → Ω,
      |ltrcMarkedIPCWKernel L T δ M What_z h y - ltrcMarkedIPCWKernel L T δ M W h y| ≤ CK1 * ε_W)
    (hW_ok : ∀ x ∈ Set.Icc a τ, |What_z x - W x| ≤ ε_W)
    {n : ℕ} (hn_pos : (0 : ℝ) < n) {z : Fin n → Ω} (k : Fin n)
    (heta_ok : ∀ x ∈ Set.Icc a τ, |etahat_z (z k) x - η (z k) x| ≤ ε_eta)
    (hV2_ok :
      |-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
          ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) *
            (η (z k) (T (z (e 0))) / W (T (z (e 0))))) - ψ (z k)| < δ_res / 4) :
    |-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
        ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
          (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0))))) - ψ (z k)| ≤
      δ_res / 2 := by
  let K : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ M W h
  have hTerm : ∀ e : Fin (r + 1) → Fin n,
      |ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
          (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0)))) -
        K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))| ≤ δ_res / 4 := fun e ↦ by
    by_cases hmem : T (z (e 0)) ∈ Set.Icc a τ
    · have hW_pos : 0 < W (T (z (e 0))) := hcW.trans_le (hw_lb _ hmem)
      have hWhat_lb : cW / 2 ≤ What_z (T (z (e 0))) := by
        linarith [hw_lb _ hmem, (abs_le.mp (hW_ok _ hmem)).1]
      have hKWhat_bd : |ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e)| ≤ CK + 1 := by
        have hSplit : ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) =
            (ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) - K (z ∘ e)) + K (z ∘ e) := by ring
        rw [hSplit]
        exact (abs_add_le _ _).trans
          (by linarith [(hK_pert (z ∘ e)).trans hCK1_W, hK_bd (z ∘ e), hδ1])
      have hRatio_err := ltrcMarkedIPCWVarEst_ratio_sub_bound hcW hε_W hε_eta
        (hw_lb _ hmem) hWhat_lb (hW_ok _ hmem) (hη_bd (z k) _ hmem) (heta_ok _ hmem)
      have hη_ratio_bd : |η (z k) (T (z (e 0))) / W (T (z (e 0)))| ≤ max Mη 0 * cW⁻¹ := by
        rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hW_pos.le)]
        exact mul_le_mul ((hη_bd _ _ hmem).trans (le_max_left _ _))
          (inv_anti₀ hcW (hw_lb _ hmem)) (inv_nonneg.mpr hW_pos.le) (le_max_right _ _)
      have hSplit_prod :
          ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
              (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0)))) -
            K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0)))) =
          ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
              (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0))) -
                η (z k) (T (z (e 0))) / W (T (z (e 0)))) +
            (ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) - K (z ∘ e)) *
              (η (z k) (T (z (e 0))) / W (T (z (e 0)))) := by ring
      rw [hSplit_prod]
      have hProd_left : |ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
          (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0))) -
            η (z k) (T (z (e 0))) / W (T (z (e 0))))| ≤ δ_res / 8 := by
        rw [abs_mul]
        have hCK_nn : 0 ≤ CK := (abs_nonneg (K (z ∘ e))).trans (hK_bd (z ∘ e))
        calc |ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e)| *
                |etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0))) -
                  η (z k) (T (z (e 0))) / W (T (z (e 0)))|
            ≤ (CK + 1) * (2 * cW⁻¹ * ε_eta + 2 * cW⁻¹ ^ 2 * max Mη 0 * ε_W) :=
              mul_le_mul hKWhat_bd hRatio_err (abs_nonneg _) (by positivity)
          _ = (CK + 1) * (2 * cW⁻¹ * ε_eta) + (CK + 1) * (2 * cW⁻¹ ^ 2 * max Mη 0 * ε_W) := by
              ring
          _ ≤ δ_res / 16 + δ_res / 16 := add_le_add hProd_eta hProd_W1
          _ = δ_res / 8 := by ring
      have hProd_right : |(ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) - K (z ∘ e)) *
          (η (z k) (T (z (e 0))) / W (T (z (e 0))))| ≤ δ_res / 8 := by
        rw [abs_mul]
        calc |ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) - K (z ∘ e)| *
                |η (z k) (T (z (e 0))) / W (T (z (e 0)))|
            ≤ (CK1 * ε_W) * (max Mη 0 * cW⁻¹) :=
              mul_le_mul (hK_pert (z ∘ e)) hη_ratio_bd (abs_nonneg _)
                ((abs_nonneg _).trans (hK_pert (z ∘ e)))
          _ ≤ (CK1 * ε_W) * (max Mη 0 * cW⁻¹ + 1) := by
              gcongr
              · exact (abs_nonneg _).trans (hK_pert (z ∘ e))
              · linarith
          _ = CK1 * (max Mη 0 * cW⁻¹ + 1) * ε_W := by ring
          _ ≤ δ_res / 8 := hProd_W2
      exact (abs_add_le _ _).trans (by linarith)
    · have hz_h : h (fun i ↦ (T (z (e i)), M (z (e i)))) = 0 := hh_supp _ ⟨0, hmem⟩
      have hz1 : ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) = 0 := by simp [hz_h]
      have hz2 : K (z ∘ e) = 0 := by simp [K, hz_h]
      rw [hz1, hz2, zero_mul, zero_mul, sub_self, abs_zero]
      positivity
  have hAvg_err := abs_empAvg_finFun_sub_le (d := r + 1) hn_pos hTerm
  have hSplit_psi :
      -((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
          ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
            (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0))))) - ψ (z k) =
        -((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
            ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
              (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0)))) -
          (n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
            K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))) +
        (-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
            K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))) - ψ (z k)) := by ring
  rw [hSplit_psi]
  have hTri := abs_add_le
    (-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
        ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
          (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0)))) -
      (n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
        K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))))
    (-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
        K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))) - ψ (z k))
  rw [abs_neg] at hTri
  linarith

private lemma ltrcMarkedIPCWVarEst_perturbation_bound {Ω β : Type*}
    {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β}
    {W What_z : ℝ → ℝ} {η etahat_z : Ω → ℝ → ℝ}
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ}
    {a τ cW Mη Mh CK CΨ B δ_res CK1 ε_W ε_eta θ σ_sq ε : ℝ} {g1 ψ : Ω → ℝ}
    (hcW : 0 < cW) (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ W x)
    (hMh_nn : 0 ≤ Mh) (hh_supp : ∀ u, (∃ i, (u i).1 ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh) (hη_bd : ∀ ω, ∀ x ∈ Set.Icc a τ, |η ω x| ≤ Mη)
    (hK_bd : ∀ y, |ltrcMarkedIPCWKernel L T δ M W h y| ≤ CK)
    (hg1_bd : ∀ ω, |g1 ω| ≤ 2 * CK) (hψ_bd : ∀ ω, |ψ ω| ≤ CΨ)
    (hB_def : B = 2 * CK + CΨ + 1)
    (hCK1_def : CK1 = (r + 1 : ℝ) * (Mh + 1) * (cW⁻¹ + cW⁻¹) ^ r * (2 * cW⁻¹ ^ 2))
    (hδ_res : 0 < δ_res) (hδ1 : δ_res ≤ 1) (hδε : δ_res * (2 * B + 1) ≤ ε / 2)
    (hε_W : 0 ≤ ε_W) (hεW_half : ε_W ≤ cW / 2) (hε_eta : 0 ≤ ε_eta)
    (hCK1_W : CK1 * ε_W ≤ δ_res / 6)
    (hProd_eta : (CK + 1) * (2 * cW⁻¹ * ε_eta) ≤ δ_res / 16)
    (hProd_W1 : (CK + 1) * (2 * cW⁻¹ ^ 2 * max Mη 0 * ε_W) ≤ δ_res / 16)
    (hProd_W2 : CK1 * (max Mη 0 * cW⁻¹ + 1) * ε_W ≤ δ_res / 8)
    (hε : 0 < ε) {n : ℕ} {z : Fin n → Ω}
    (hW_ok : ∀ x ∈ Set.Icc a τ, |What_z x - W x| ≤ ε_W)
    (hU_ok : |ltrcMarkedIPCWUStatistic L T δ M (fun _ ↦ What_z) h z - θ| < δ_res / 6)
    (heta_ok : ∀ k : Fin n, ∀ x ∈ Set.Icc a τ, |etahat_z (z k) x - η (z k) x| ≤ ε_eta)
    (hV1_ok : ∀ k : Fin n,
      |(n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
        ltrcMarkedIPCWKernel L T δ M W h (Fin.cons (z k) (z ∘ j)) - θ - g1 (z k)| < δ_res / 6)
    (hV2_ok : ∀ k : Fin n,
      |-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
        ltrcMarkedIPCWKernel L T δ M W h (z ∘ e) *
          (η (z k) (T (z (e 0))) / W (T (z (e 0))))) - ψ (z k)| < δ_res / 4)
    (hLLN_ok : |(n : ℝ)⁻¹ * ∑ k : Fin n, (g1 (z k) + ψ (z k)) ^ 2 - σ_sq| < ε / 2) :
    |ltrcMarkedIPCWVarEst L T δ M (fun _ ↦ What_z) (fun _ ↦ etahat_z) h z - σ_sq| < ε := by
  -- Step 1: Empty sample n = 0
  by_cases hn0 : n = 0
  · subst hn0
    have hVar0 :
        ltrcMarkedIPCWVarEst L T δ M (fun _ ↦ What_z) (fun _ ↦ etahat_z) h z = 0 := by simp
    rw [hVar0, zero_sub, abs_neg]
    have hLln0 : |σ_sq| < ε / 2 := by simpa using hLLN_ok
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  -- Step 2: Uniform kernel perturbation bound
  let K : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ M W h
  have hK_pert : ∀ y : Fin (r + 1) → Ω,
      |ltrcMarkedIPCWKernel L T δ M What_z h y - K y| ≤ CK1 * ε_W := fun y ↦ by
    rw [hCK1_def]
    exact ltrcMarkedIPCWKernel_perturbation_bound hcW hε_W hεW_half hw_lb hMh_nn hh_supp hh_bd
      hW_ok y
  -- Step 3: Coordinatewise Hajek and weight-influence perturbations
  let Shat : Fin n → ℝ := fun k ↦
    ((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
        ltrcMarkedIPCWKernel L T δ M What_z h (Fin.cons (z k) (z ∘ j)) -
      ltrcMarkedIPCWUStatistic L T δ M (fun _ ↦ What_z) h z) -
     ((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
        ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
          (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0)))))
  let S : Fin n → ℝ := fun k ↦ g1 (z k) + ψ (z k)
  have hCoord : ∀ k : Fin n, |Shat k - S k| ≤ δ_res := fun k ↦ by
    have hg1_err :
        |((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
            ltrcMarkedIPCWKernel L T δ M What_z h (Fin.cons (z k) (z ∘ j)) -
          ltrcMarkedIPCWUStatistic L T δ M (fun _ ↦ What_z) h z) - g1 (z k)| ≤ δ_res / 2 := by
      have hKernel_err :
          |(n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
              ltrcMarkedIPCWKernel L T δ M What_z h (Fin.cons (z k) (z ∘ j)) -
            (n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j))| ≤ δ_res / 6 :=
        abs_empAvg_finFun_sub_le (d := r) hn_pos fun j ↦ (hK_pert _).trans hCK1_W
      have hSplit_g1 :
          ((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
              ltrcMarkedIPCWKernel L T δ M What_z h (Fin.cons (z k) (z ∘ j)) -
            ltrcMarkedIPCWUStatistic L T δ M (fun _ ↦ What_z) h z) - g1 (z k) =
          (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
              ltrcMarkedIPCWKernel L T δ M What_z h (Fin.cons (z k) (z ∘ j)) -
            (n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j))) +
          ((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j)) - θ - g1 (z k))) -
          (ltrcMarkedIPCWUStatistic L T δ M (fun _ ↦ What_z) h z - θ) := by ring
      rw [hSplit_g1]
      have hTri1 := abs_add_le
        ((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
            ltrcMarkedIPCWKernel L T δ M What_z h (Fin.cons (z k) (z ∘ j)) -
          (n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j)))
        ((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j)) - θ - g1 (z k))
      have hTri2 := abs_sub
        (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
            ltrcMarkedIPCWKernel L T δ M What_z h (Fin.cons (z k) (z ∘ j)) -
          (n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j))) +
        ((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j)) - θ - g1 (z k)))
        (ltrcMarkedIPCWUStatistic L T δ M (fun _ ↦ What_z) h z - θ)
      linarith [hTri1, hTri2, hKernel_err, hV1_ok k, hU_ok]
    have hpsi_err := ltrcMarkedIPCWVarEst_psi_coord_bound hcW hw_lb hh_supp hη_bd hK_bd
      hδ_res hδ1 hε_W hεW_half hε_eta hCK1_W hProd_eta hProd_W1 hProd_W2 hK_pert hW_ok hn_pos
      k (heta_ok k) (hV2_ok k)
    have hSplit_c :
        Shat k - S k =
          (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
              ltrcMarkedIPCWKernel L T δ M What_z h (Fin.cons (z k) (z ∘ j)) -
            ltrcMarkedIPCWUStatistic L T δ M (fun _ ↦ What_z) h z) - g1 (z k)) +
          (-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
              ltrcMarkedIPCWKernel L T δ M What_z h (z ∘ e) *
                (etahat_z (z k) (T (z (e 0))) / What_z (T (z (e 0))))) - ψ (z k)) := by
      dsimp only [Shat, S]; ring
    rw [hSplit_c]
    exact (abs_add_le _ _).trans (by linarith)
  -- Step 4: Squaring and sample averaging
  have hSq_diff : ∀ k : Fin n, |(Shat k) ^ 2 - (S k) ^ 2| ≤ ε / 2 := fun k ↦ by
    have hS_bd : |S k| ≤ B := by
      rw [hB_def]
      exact (abs_add_le _ _).trans (by linarith [hg1_bd (z k), hψ_bd (z k)])
    have hShat_bd : |Shat k| ≤ B + 1 := by
      have hSplit : Shat k = (Shat k - S k) + S k := by ring
      rw [hSplit]
      exact (abs_add_le _ _).trans (by linarith [hCoord k])
    have hSum_bd : |Shat k + S k| ≤ 2 * B + 1 :=
      (abs_add_le _ _).trans (by linarith)
    have hSq_id : (Shat k) ^ 2 - (S k) ^ 2 = (Shat k - S k) * (Shat k + S k) := by ring
    rw [hSq_id, abs_mul]
    calc |Shat k - S k| * |Shat k + S k|
        ≤ δ_res * (2 * B + 1) := mul_le_mul (hCoord k) hSum_bd (abs_nonneg _) hδ_res.le
      _ ≤ ε / 2 := hδε
  have hAvg_sq :
      |(n : ℝ)⁻¹ * ∑ k : Fin n, (Shat k) ^ 2 -
        (n : ℝ)⁻¹ * ∑ k : Fin n, (S k) ^ 2| ≤ ε / 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ k : Fin n, ((Shat k) ^ 2 - (S k) ^ 2)|
        ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (ε / 2) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hSq_diff k))
            (inv_nonneg.mpr hn_pos.le)
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn_pos.ne']
  rw [ltrcMarkedIPCWVarEst_def]
  change |(n : ℝ)⁻¹ * ∑ k : Fin n, (Shat k) ^ 2 - σ_sq| < ε
  have hTri := abs_add_le
    ((n : ℝ)⁻¹ * ∑ k : Fin n, (Shat k) ^ 2 - (n : ℝ)⁻¹ * ∑ k : Fin n, (S k) ^ 2)
    ((n : ℝ)⁻¹ * ∑ k : Fin n, (S k) ^ 2 - σ_sq)
  have hSum_eq :
      ((n : ℝ)⁻¹ * ∑ k : Fin n, (Shat k) ^ 2 - (n : ℝ)⁻¹ * ∑ k : Fin n, (S k) ^ 2) +
        ((n : ℝ)⁻¹ * ∑ k : Fin n, (S k) ^ 2 - σ_sq) =
      (n : ℝ)⁻¹ * ∑ k : Fin n, (Shat k) ^ 2 - σ_sq := by ring
  rw [hSum_eq] at hTri
  linarith [hTri, hAvg_sq, hLLN_ok]

end Helpers

/-! ### 2. Plug-In Variance Estimator Consistency -/

section VarianceConsistency

/-- Consistency in probability `σ_hat_c^2 →_p σ_c^2` of the plug-in empirical variance estimator
`ltrcMarkedIPCWVarEst` for marked IPCW LTRC $U$-statistics. -/
theorem ltrc_marked_ipcw_varEst_consistency {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X C L : Ω → ℝ} {M : Ω → β}
    (hX : Measurable X) (hM : Measurable M) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW Mη : ℝ} (hcW : 0 < cW)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ)
    (etahat : ∀ n : ℕ, (Fin n → Ω) → Ω → ℝ → ℝ)
    (η : Ω → ℝ → ℝ)
    (hη_meas : Measurable (Function.uncurry η))
    (hη_bd : ∀ ω, ∀ x ∈ Set.Icc a τ, |η ω x| ≤ Mη)
    (hWhat_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ What n z x - ltrcWeightFun L C P x)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hetahat_unif : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
          |etahat n z (z k) x - η (z k) x| ≤ ε})
      atTop (𝓝 0))
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {Mh : ℝ} (hh_supp : ∀ u : Fin (r + 1) → ℝ × β, (∃ i, (u i).1 ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let W : ℝ → ℝ := ltrcWeightFun L C P
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |ltrcMarkedIPCWVarEst L T δ M (What n) (etahat n) h z -
          ltrcMarkedIPCWAsympVar L T δ M P W η h|})
      atTop (𝓝 0) := by
  intro T δ W ε hε
  -- Step 1: Measurability and uniform bounds on K, g1, and ψ
  have hneΩ : Nonempty Ω := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have huniv : P Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
    exact one_ne_zero (measure_univ (μ := P) ▸ huniv)
  obtain ⟨ω₀⟩ := hneΩ
  have hMh_nn : 0 ≤ Mh :=
    (abs_nonneg (h (fun _ ↦ (T ω₀, M ω₀)))).trans (hh_bd (fun _ ↦ (T ω₀, M ω₀)))
  have hC_meas : Measurable C := measurable_fst.comp hCL
  have hL_meas : Measurable L := measurable_snd.comp hCL
  have hT_meas : Measurable T := hX.min hC_meas
  have hδ_meas : Measurable δ := measurable_ltrcUncensored hX hC_meas
  have hW_meas : Measurable W := ltrcWeightFun_measurable hL_meas hC_meas
  let πP : Measure (Fin (r + 1) → Ω) := Measure.pi fun _ : Fin (r + 1) ↦ P
  let πXM : Measure (Fin (r + 1) → ℝ × β) :=
    Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))
  let K : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ M W h
  let θ : ℝ := uStatMean P K
  let g1 : Ω → ℝ := uStatProj1 P K
  let ψ : Ω → ℝ := ltrcMarkedIPCWInfluence L T δ M P W η h
  let σ_sq : ℝ := ltrcMarkedIPCWAsympVar L T δ M P W η h
  have hh_mem2 : MemLp h 2 πXM :=
    MemLp.of_bound hh_meas.aestronglyMeasurable Mh (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]; exact hh_bd u)
  obtain ⟨hK_int, hK_mean⟩ := integrable_and_integral_ltrcMarkedIPCWKernel_pi
    hX hM hCL hIndep hw_pos hh_meas (hh_mem2.integrable one_le_two)
  have hK_meas : Measurable K := by
    refine (hh_meas.comp (measurable_pi_iff.mpr fun i ↦
      (hT_meas.comp (measurable_pi_apply i)).prodMk (hM.comp (measurable_pi_apply i)))).mul ?_
    refine Finset.measurable_prod Finset.univ fun i _ ↦ Measurable.ite
      (((hδ_meas.comp (measurable_pi_apply i)) (measurableSet_singleton true)).inter
        (measurableSet_lt (hL_meas.comp (measurable_pi_apply i))
          (hT_meas.comp (measurable_pi_apply i))))
      (hW_meas.inv.comp (hT_meas.comp (measurable_pi_apply i))) measurable_const
  let CK : ℝ := Mh * (cW⁻¹) ^ (r + 1)
  have hCK_nn : 0 ≤ CK := by positivity
  have hK_bd : ∀ y : Fin (r + 1) → Ω, |K y| ≤ CK := fun y ↦ by
    by_cases hmem : ∀ i : Fin (r + 1), T (y i) ∈ Set.Icc a τ
    · dsimp only [K, CK]
      rw [ltrcMarkedIPCWKernel_def, abs_mul, Finset.abs_prod]
      refine mul_le_mul (hh_bd _) ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMh_nn
      have hProd_le : (∏ i : Fin (r + 1),
          |if δ (y i) = true ∧ L (y i) < T (y i) then (W (T (y i)))⁻¹ else 0|) ≤
          ∏ _ : Fin (r + 1), cW⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        split_ifs
        · rw [abs_of_nonneg (inv_nonneg.mpr (hcW.trans_le (hw_lb _ (hmem i))).le)]
          exact inv_anti₀ hcW (hw_lb _ (hmem i))
        · rw [abs_zero]; exact inv_nonneg.mpr hcW.le
      simpa using hProd_le
    · push Not at hmem
      have hz : h (fun i ↦ (T (y i), M (y i))) = 0 := hh_supp _ hmem
      have hKy : K y = 0 := by simp [K, hz]
      rw [hKy, abs_zero]; exact hCK_nn
  have hθ_bd : |θ| ≤ CK := by
    dsimp only [θ]; rw [uStatMean_def]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono hK_int.norm (integrable_const CK) fun y ↦ by
        rw [Real.norm_eq_abs]; exact hK_bd y).trans_eq (by simp)
  have hg1_bd : ∀ ω : Ω, |g1 ω| ≤ 2 * CK := fun ω ↦ by
    dsimp only [g1]; rw [uStatProj1_def]
    have hint : Integrable (fun y : Fin (r + 1) → Ω ↦ K (Function.update y 0 ω)) πP :=
      Integrable.of_bound
        (hK_meas.comp (measurable_pi_iff.mpr fun i ↦ by
          refine Fin.cases measurable_const (fun j ↦ ?_) i
          simpa using measurable_pi_apply (Fin.succ j))).aestronglyMeasurable
        CK (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hK_bd _)
    have hProj_bd : |∫ y, K (Function.update y 0 ω) ∂πP| ≤ CK :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono hint.norm (integrable_const CK) fun y ↦ by
          rw [Real.norm_eq_abs]; exact hK_bd _).trans_eq (by simp)
    exact (abs_sub (∫ y, K (Function.update y 0 ω) ∂πP) (uStatMean P K)).trans
      (by linarith [hθ_bd])
  let CΨ : ℝ := Mh * max Mη 0 * (cW⁻¹) ^ (r + 2)
  have hCΨ_nn : 0 ≤ CΨ := by positivity
  let Ψ : Ω → (Fin (r + 1) → Ω) → ℝ := fun ω y ↦ -K y * (η ω (T (y 0)) / W (T (y 0)))
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    (hK_meas.neg.comp measurable_snd).mul
      ((hη_meas.comp (measurable_fst.prodMk
        (hT_meas.comp ((measurable_pi_apply 0).comp measurable_snd)))).div
        (hW_meas.comp (hT_meas.comp ((measurable_pi_apply 0).comp measurable_snd))))
  have hΨ_bd : ∀ ω y, |Ψ ω y| ≤ CΨ := fun ω y ↦ by
    by_cases hmem : T (y 0) ∈ Set.Icc a τ
    · have hW_pos : 0 < W (T (y 0)) := hcW.trans_le (hw_lb _ hmem)
      dsimp only [Ψ]
      rw [div_eq_mul_inv, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hW_pos.le)]
      calc |K y| * (|η ω (T (y 0))| * (W (T (y 0)))⁻¹)
          ≤ CK * (max Mη 0 * cW⁻¹) :=
            mul_le_mul (hK_bd y)
              (mul_le_mul ((hη_bd ω _ hmem).trans (le_max_left _ _))
                (inv_anti₀ hcW (hw_lb _ hmem)) (inv_nonneg.mpr hW_pos.le) (le_max_right _ _))
              (by positivity) hCK_nn
        _ = CΨ := by dsimp only [CK, CΨ]; ring
    · have hz : h (fun i ↦ (T (y i), M (y i))) = 0 := hh_supp _ ⟨0, hmem⟩
      have hKy : K y = 0 := by simp [K, hz]
      simp [Ψ, hKy, hCΨ_nn]
  have hψ_eq_int : ∀ ω : Ω, ψ ω = ∫ y, Ψ ω y ∂πP := fun ω ↦ by
    dsimp only [ψ, Ψ]; rw [ltrcMarkedIPCWInfluence_def, ← integral_neg]; simp_rw [neg_mul]; rfl
  have hψ_bd : ∀ ω : Ω, |ψ ω| ≤ CΨ := fun ω ↦ by
    have hint : Integrable (Ψ ω) πP :=
      Integrable.of_bound
        (hΨ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        CΨ (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd ω y)
    rw [hψ_eq_int ω]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono hint.norm (integrable_const CΨ) fun y ↦ by
        rw [Real.norm_eq_abs]; exact hΨ_bd ω y).trans_eq
        ((integral_const CΨ).trans (by rw [probReal_univ, one_smul]))
  have hψ_meas : Measurable ψ := by
    rw [funext hψ_eq_int]
    exact (hΨ_meas.stronglyMeasurable.integral_prod_right' (ν := πP)).measurable
  -- Step 2: Perturbation tolerances δ_res, ε_W, and ε_eta
  let B : ℝ := 2 * CK + CΨ + 1
  have hB_pos : 0 < B := by positivity
  let δ_res : ℝ := min 1 (ε / (2 * (2 * B + 1)))
  have hδ_res : 0 < δ_res := by positivity
  have hδ1 : δ_res ≤ 1 := min_le_left _ _
  have hδε : δ_res * (2 * B + 1) ≤ ε / 2 := by
    have hLe := min_le_right 1 (ε / (2 * (2 * B + 1)))
    rw [← show δ_res = min 1 (ε / (2 * (2 * B + 1))) from rfl, le_div_iff₀ (by positivity)] at hLe
    linarith
  let CK1 : ℝ := (r + 1 : ℝ) * (Mh + 1) * (cW⁻¹ + cW⁻¹) ^ r * (2 * cW⁻¹ ^ 2)
  have hCK1_pos : 0 < CK1 := by positivity
  let ε_W : ℝ := min (cW / 2)
    (min (δ_res / (6 * CK1 + 1))
      (min (δ_res / (16 * (2 * cW⁻¹ ^ 2 * max Mη 0 * (CK + 1)) + 1))
        (δ_res / (8 * CK1 * (max Mη 0 * cW⁻¹ + 1) + 1))))
  have hε_W : 0 < ε_W := by positivity
  let ε_eta : ℝ := δ_res / (16 * (2 * cW⁻¹ * (CK + 1)) + 1)
  have hε_eta : 0 < ε_eta := by positivity
  have hεW_half : ε_W ≤ cW / 2 := min_le_left _ _
  have hCK1_W : CK1 * ε_W ≤ δ_res / 6 := by
    have hLe : ε_W ≤ δ_res / (6 * CK1 + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hLe
    nlinarith
  have hProd_eta : (CK + 1) * (2 * cW⁻¹ * ε_eta) ≤ δ_res / 16 := by
    have hLe : ε_eta ≤ δ_res / (16 * (2 * cW⁻¹ * (CK + 1)) + 1) := le_rfl
    rw [le_div_iff₀ (by positivity)] at hLe
    have hNonneg : 0 ≤ 2 * cW⁻¹ * (CK + 1) := by positivity
    nlinarith
  have hProd_W1 : (CK + 1) * (2 * cW⁻¹ ^ 2 * max Mη 0 * ε_W) ≤ δ_res / 16 := by
    have hLe : ε_W ≤ δ_res / (16 * (2 * cW⁻¹ ^ 2 * max Mη 0 * (CK + 1)) + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at hLe
    have hNonneg : 0 ≤ 2 * cW⁻¹ ^ 2 * max Mη 0 * (CK + 1) := by positivity
    nlinarith
  have hProd_W2 : CK1 * (max Mη 0 * cW⁻¹ + 1) * ε_W ≤ δ_res / 8 := by
    have hLe : ε_W ≤ δ_res / (8 * CK1 * (max Mη 0 * cW⁻¹ + 1) + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at hLe
    nlinarith
  -- Step 3: Convergence in probability of the six error events
  have hlim_W := hWhat_rate.tendsto_uniform_in_prob (by norm_num : (0 : ℝ) < 7 / 24) hε_W
  have hlim_U := ltrc_marked_ipcw_ustat_consistency hX hM hCL hIndep hw_pos hcW hw_lb
    What (fun ε' hε' ↦ hWhat_rate.tendsto_uniform_in_prob (by norm_num : (0 : ℝ) < 7 / 24) hε')
    hh_meas hh_supp (hh_mem2.integrable one_le_two) (ε := δ_res / 6) (by positivity)
  have hlim_eta := hetahat_unif ε_eta hε_eta
  have hlim_V1 : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → Ω | ∃ k : Fin n,
        δ_res / 6 ≤ |(n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j)) -
          θ - g1 (z k)|})
      atTop (𝓝 0) := by
    rcases Nat.eq_zero_or_pos r with rfl | _
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have hemp : {z : Fin n → Ω | ∃ k : Fin n,
          δ_res / 6 ≤ |(n : ℝ)⁻¹ ^ 0 * ∑ j : Fin 0 → Fin n, K (Fin.cons (z k) (z ∘ j)) -
            θ - g1 (z k)|} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
        intro k
        have hZero : (n : ℝ)⁻¹ ^ 0 * ∑ j : Fin 0 → Fin n, K (Fin.cons (z k) (z ∘ j)) -
            θ - g1 (z k) = 0 := by
          have hcons : (Fin.cons (z k) (z ∘ (default : Fin 0 → Fin n))) = fun _ : Fin 1 ↦ z k :=
            funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; simp
          have hg1_0 : g1 (z k) = K (fun _ : Fin 1 ↦ z k) - θ := by
            rw [show g1 (z k) = uStatProj1 P K (z k) from rfl, uStatProj1_def]
            have hupd : ∀ y : Fin 1 → Ω, Function.update y 0 (z k) = fun _ : Fin 1 ↦ z k :=
              fun y ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; simp
            simp_rw [hupd]
            rw [integral_const, probReal_univ, one_smul]
          simp [hcons, hg1_0]
        rw [hZero, abs_zero]; positivity
      simp only [hemp, measureReal_empty]
    · let gV1 : Ω → (Fin r → Ω) → ℝ := fun ω y ↦ K (Fin.cons ω y)
      have hgV1_meas : Measurable (Function.uncurry gV1) :=
        hK_meas.comp (measurable_pi_iff.mpr fun i ↦
          Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
      have hlim := tendsto_measureReal_exists_abs_empVStat_sub_ge P r hgV1_meas
        (fun ω y ↦ hK_bd (Fin.cons ω y)) (by positivity : 0 < δ_res / 6)
      refine hlim.congr fun n ↦ ?_
      congr 1; ext z; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun k ↦ ?_
      have hμ : (∫ y : Fin r → Ω, gV1 (z k) y ∂(Measure.pi fun _ : Fin r ↦ P)) =
          θ + g1 (z k) := by
        have hp1 := uStatProj1_eq_integral_finCons P K (z k)
        change g1 (z k) =
          (∫ y : Fin r → Ω, gV1 (z k) y ∂(Measure.pi fun _ : Fin r ↦ P)) - θ at hp1
        linarith
      have heq : (n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, gV1 (z k) (z ∘ j) - (θ + g1 (z k)) =
          (n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j)) - θ - g1 (z k) := by
        dsimp only [gV1]; ring
      rw [hμ, heq]
  have hlim_V2 : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → Ω | ∃ k : Fin n,
        δ_res / 4 ≤ |-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
          K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))) - ψ (z k)|})
      atTop (𝓝 0) := by
    have hlim := tendsto_measureReal_exists_abs_empVStat_sub_ge P (r + 1)
      hΨ_meas hΨ_bd (by positivity : 0 < δ_res / 4)
    refine hlim.congr fun n ↦ ?_
    congr 1; ext z; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ ?_
    have hsum : (n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n, Ψ (z k) (z ∘ e) =
        -((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
          K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))) := by
      dsimp only [Ψ]; simp_rw [neg_mul, Finset.sum_neg_distrib, mul_neg]; rfl
    rw [← hψ_eq_int (z k), hsum]
  have hlim_LLN : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → Ω | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (g1 (z k) + ψ (z k)) ^ 2 - σ_sq|})
      atTop (𝓝 0) := by
    let sq_fn : Ω → ℝ := fun ω ↦ (g1 ω + ψ ω) ^ 2
    have hm_int : Measurable (fun ω ↦ ∫ y, K (Function.update y 0 ω) ∂πP) := by
      have hupd_meas : Measurable (fun p : Ω × (Fin (r + 1) → Ω) ↦
          K (Function.update p.2 0 p.1)) :=
        hK_meas.comp (measurable_pi_iff.mpr fun i ↦
          Fin.cases
            (motive := fun i : Fin (r + 1) ↦
              Measurable fun p : Ω × (Fin (r + 1) → Ω) ↦ Function.update p.2 0 p.1 i)
            measurable_fst
            (fun j ↦ (measurable_pi_apply j.succ).comp measurable_snd) i)
      exact (hupd_meas.stronglyMeasurable.integral_prod_right' (ν := πP)).measurable
    have hsq_meas : Measurable sq_fn :=
      ((hm_int.sub measurable_const).add hψ_meas).pow_const 2
    have hsq_mem2 : MemLp sq_fn 2 P :=
      MemLp.of_bound hsq_meas.aestronglyMeasurable (B ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb : |g1 ω + ψ ω| ≤ B := (abs_add_le _ _).trans (by linarith [hg1_bd ω, hψ_bd ω])
        exact sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2)
    have hsq_mean : ∫ ω, sq_fn ω ∂P = σ_sq := rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun n : ℕ ↦ Var[sq_fn; P] / ((n : ℝ) * (ε / 2) ^ 2)) ?_
      (.of_forall fun _ ↦ measureReal_nonneg)
      ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    · have hLim_inv : Tendsto (fun n : ℕ ↦ Var[sq_fn; P] * ((n : ℝ) * (ε / 2) ^ 2)⁻¹)
          atTop (𝓝 0) := by
        simpa using ((tendsto_natCast_atTop_atTop.atTop_mul_const
          (sq_pos_of_pos (half_pos hε))).inv_tendsto_atTop).const_mul Var[sq_fn; P]
      exact hLim_inv.congr fun n ↦ (div_eq_mul_inv (Var[sq_fn; P]) ((n : ℝ) * (ε / 2) ^ 2)).symm
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin n) hsq_mem2
        (half_pos hε)
      refine ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg _ _) (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))) ?_
      simpa only [Fintype.card_fin, div_eq_inv_mul, mul_comm ((n : ℝ)⁻¹), hsq_mean] using hcheb
  -- Step 4: Inclusion of the variance-estimation error event in the union
  rw [Metric.tendsto_atTop] at hlim_W hlim_U hlim_eta hlim_V1 hlim_V2 hlim_LLN ⊢
  intro δ₀ hδ₀
  obtain ⟨N₁, hN₁⟩ := hlim_W (δ₀ / 6) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hlim_U (δ₀ / 6) (by positivity)
  obtain ⟨N₃, hN₃⟩ := hlim_eta (δ₀ / 6) (by positivity)
  obtain ⟨N₄, hN₄⟩ := hlim_V1 (δ₀ / 6) (by positivity)
  obtain ⟨N₅, hN₅⟩ := hlim_V2 (δ₀ / 6) (by positivity)
  obtain ⟨N₆, hN₆⟩ := hlim_LLN (δ₀ / 6) (by positivity)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun n hn ↦ ?_⟩
  let B₁ : Set (Fin n → Ω) := {z | ¬ ∀ x ∈ Set.Icc a τ, |What n z x - W x| ≤ ε_W}
  let B₂ : Set (Fin n → Ω) := {z | δ_res / 6 ≤ |ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ|}
  let B₃ : Set (Fin n → Ω) :=
    {z | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ, |etahat n z (z k) x - η (z k) x| ≤ ε_eta}
  let B₄ : Set (Fin n → Ω) := {z | ∃ k : Fin n,
    δ_res / 6 ≤ |(n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j)) - θ - g1 (z k)|}
  let B₅ : Set (Fin n → Ω) := {z | ∃ k : Fin n,
    δ_res / 4 ≤ |-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
      K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))) - ψ (z k)|}
  let B₆ : Set (Fin n → Ω) :=
    {z | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (g1 (z k) + ψ (z k)) ^ 2 - σ_sq|}
  have hsub :
      {z : Fin n → Ω | ε ≤ |ltrcMarkedIPCWVarEst L T δ M (What n) (etahat n) h z - σ_sq|} ⊆
      ((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)) ∪ (B₅ ∪ B₆) := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union, Set.mem_union,
      not_or, not_or, not_or, not_or, not_or] at hnot
    have hW_ok : ∀ x ∈ Set.Icc a τ, |What n z x - W x| ≤ ε_W := by by_contra hb; exact hnot.1.1.1 hb
    have hU_ok : |ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ| < δ_res / 6 :=
      not_le.mp hnot.1.1.2
    have heta_ok : ∀ k : Fin n, ∀ x ∈ Set.Icc a τ, |etahat n z (z k) x - η (z k) x| ≤ ε_eta := by
      by_contra hb; exact hnot.1.2.1 hb
    have hV1_ok : ∀ k : Fin n,
        |(n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, K (Fin.cons (z k) (z ∘ j)) - θ - g1 (z k)| <
          δ_res / 6 := fun k ↦ not_le.mp fun hle ↦ hnot.1.2.2 ⟨k, hle⟩
    have hV2_ok : ∀ k : Fin n,
        |-((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
          K (z ∘ e) * (η (z k) (T (z (e 0))) / W (T (z (e 0))))) - ψ (z k)| < δ_res / 4 :=
      fun k ↦ not_le.mp fun hle ↦ hnot.2.1 ⟨k, hle⟩
    have hLLN_ok : |(n : ℝ)⁻¹ * ∑ k : Fin n, (g1 (z k) + ψ (z k)) ^ 2 - σ_sq| < ε / 2 :=
      not_le.mp hnot.2.2
    rw [Set.mem_ofPred_eq] at hz
    have hlt := ltrcMarkedIPCWVarEst_perturbation_bound hcW hw_lb hMh_nn hh_supp hh_bd hη_bd
      hK_bd hg1_bd hψ_bd rfl rfl hδ_res hδ1 hδε hε_W.le hεW_half hε_eta.le hCK1_W
      hProd_eta hProd_W1 hProd_W2 hε hW_ok hU_ok heta_ok hV1_ok hV2_ok hLLN_ok
    exact not_lt.mpr hz hlt
  -- Step 5: Union bound and conclusion
  have hBound₁ := hN₁ n (by omega)
  have hBound₂ := hN₂ n (by omega)
  have hBound₃ := hN₃ n (by omega)
  have hBound₄ := hN₄ n (by omega)
  have hBound₅ := hN₅ n (by omega)
  have hBound₆ := hN₆ n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hBound₁ hBound₂ hBound₃ hBound₄
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hBound₅ hBound₆ ⊢
  let Pn := Measure.pi fun _ : Fin n ↦ P
  calc Pn.real _
      ≤ Pn.real (((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)) ∪ (B₅ ∪ B₆)) := measureReal_mono hsub (measure_ne_top Pn _)
    _ ≤ Pn.real ((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)) + Pn.real (B₅ ∪ B₆) := measureReal_union_le _ _
    _ ≤ (Pn.real (B₁ ∪ B₂) + Pn.real (B₃ ∪ B₄)) + (Pn.real B₅ + Pn.real B₆) :=
        add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ ≤ ((Pn.real B₁ + Pn.real B₂) + (Pn.real B₃ + Pn.real B₄)) +
          (Pn.real B₅ + Pn.real B₆) :=
        add_le_add (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)) le_rfl
    _ < δ₀ := by
        dsimp only [Pn, B₁, B₂, B₃, B₄, B₅, B₆, W, θ]
        dsimp only [θ] at hBound₄
        rw [uStatMean_def, hK_mean]
        rw [uStatMean_def, hK_mean] at hBound₄
        linarith

/-- Consistency in probability `σ_hat_c^2 →_p σ_c^2` of the plug-in empirical variance estimator
`ltrcIPCWVarEst` for unmarked IPCW LTRC $U$-statistics. -/
theorem ltrc_ipcw_varEst_consistency {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW Mη : ℝ} (hcW : 0 < cW)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ)
    (etahat : ∀ n : ℕ, (Fin n → Ω) → Ω → ℝ → ℝ)
    (η : Ω → ℝ → ℝ)
    (hη_meas : Measurable (Function.uncurry η))
    (hη_bd : ∀ ω, ∀ x ∈ Set.Icc a τ, |η ω x| ≤ Mη)
    (hWhat_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ What n z x - ltrcWeightFun L C P x)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hetahat_unif : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
          |etahat n z (z k) x - η (z k) x| ≤ ε})
      atTop (𝓝 0))
    {r : ℕ} {h : (Fin (r + 1) → ℝ) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {Mh : ℝ} (hh_supp : ∀ u : Fin (r + 1) → ℝ, (∃ i, u i ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let W : ℝ → ℝ := ltrcWeightFun L C P
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |ltrcIPCWVarEst L T δ (What n) (etahat n) h z -
          ltrcIPCWAsympVar L T δ P W η h|})
      atTop (𝓝 0) := by
  intro T δ W ε hε
  let M : Ω → Unit := fun _ ↦ ()
  let h' : (Fin (r + 1) → ℝ × Unit) → ℝ := fun u ↦ h (fun i ↦ (u i).1)
  have hvar_eq : ∀ n z, ltrcMarkedIPCWVarEst L T δ M (What n) (etahat n) h' z =
      ltrcIPCWVarEst L T δ (What n) (etahat n) h z := fun _ _ ↦ rfl
  have hψ_eq : ltrcMarkedIPCWInfluence L T δ M P W η h' = ltrcIPCWInfluence L T δ P W η h := by
    ext ω; rw [ltrcIPCWInfluence_def, ltrcMarkedIPCWInfluence_def]; rfl
  have hσ_eq : ltrcMarkedIPCWAsympVar L T δ M P W η h' = ltrcIPCWAsympVar L T δ P W η h := by
    rw [ltrcIPCWAsympVar_def, ltrcMarkedIPCWAsympVar_def, hψ_eq]
    rfl
  have hres := ltrc_marked_ipcw_varEst_consistency hX (measurable_const : Measurable M) hCL
    (indepFun_prod_unit hIndep) hw_pos hcW hw_lb What etahat η hη_meas hη_bd hWhat_rate
    hetahat_unif (measurable_comp_fst_pi hh_meas : Measurable h')
    (fun e u ↦ hh_sym e (fun i ↦ (u i).1)) (fun u hu ↦ hh_supp (fun i ↦ (u i).1) hu)
    (fun u ↦ hh_bd (fun i ↦ (u i).1)) ε hε
  dsimp only [T, δ, W, M, h'] at hvar_eq hσ_eq ⊢
  simpa only [hvar_eq, hσ_eq] using hres

end VarianceConsistency

/-! ### 3. Studentized Central Limit Theorems -/

section StudentizedCLT

private lemma measurable_ltrcMarkedIPCWVarEst {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {r n : ℕ} {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β}
    {What : (Fin n → Ω) → ℝ → ℝ} {etahat : (Fin n → Ω) → Ω → ℝ → ℝ}
    {h : (Fin (r + 1) → ℝ × β) → ℝ}
    (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ) (hM : Measurable M)
    (hh : Measurable h) (hWhat : Measurable (Function.uncurry What))
    (hetahat : Measurable fun p : (Fin n → Ω) × Ω × ℝ ↦ etahat p.1 p.2.1 p.2.2) :
    Measurable (ltrcMarkedIPCWVarEst L T δ M What etahat h) := by
  have hK_app : ∀ f : Fin (r + 1) → Fin n,
      Measurable fun z : Fin n → Ω ↦ ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ f) := fun f ↦ by
    simp_rw [ltrcMarkedIPCWKernel_def]
    refine (hh.comp (measurable_pi_iff.mpr fun i ↦
      (hT.comp (measurable_pi_apply (f i))).prodMk
        (hM.comp (measurable_pi_apply (f i))))).mul ?_
    refine Finset.measurable_prod Finset.univ fun i _ ↦ Measurable.ite
      (((hδ.comp (measurable_pi_apply (f i))) (measurableSet_singleton true)).inter
        (measurableSet_lt (hL.comp (measurable_pi_apply (f i)))
          (hT.comp (measurable_pi_apply (f i)))))
      ((hWhat.comp (measurable_id.prodMk (hT.comp (measurable_pi_apply (f i))))).inv)
      measurable_const
  have hU_meas : Measurable (ltrcMarkedIPCWUStatistic L T δ M What h) := by
    rw [show ltrcMarkedIPCWUStatistic L T δ M What h = fun z : Fin n → Ω ↦
        ((Fintype.card (Fin (r + 1) ↪ Fin n) : ℝ)⁻¹) *
          ∑ e : Fin (r + 1) ↪ Fin n, ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ e) from
      funext fun z ↦ by rw [ltrcMarkedIPCWUStatistic_def, orderedUStatistic_def, smul_eq_mul]]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦ hK_app e)
  have hK_cons : ∀ (k : Fin n) (j : Fin r → Fin n),
      Measurable fun z : Fin n → Ω ↦
        ltrcMarkedIPCWKernel L T δ M (What z) h (Fin.cons (z k) (z ∘ j)) := fun k j ↦ by
    have heq : (fun z : Fin n → Ω ↦
        ltrcMarkedIPCWKernel L T δ M (What z) h (Fin.cons (z k) (z ∘ j))) =
        fun z ↦ ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ Fin.cons k j) :=
      funext fun z ↦ by
        congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [heq]; exact hK_app (Fin.cons k j)
  rw [show ltrcMarkedIPCWVarEst L T δ M What etahat h = fun z : Fin n → Ω ↦
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n,
            ltrcMarkedIPCWKernel L T δ M (What z) h (Fin.cons (z k) (z ∘ j)) -
          ltrcMarkedIPCWUStatistic L T δ M What h z) -
         ((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
           ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ e) *
             (etahat z (z k) (T (z (e 0))) / What z (T (z (e 0)))))) ^ 2 from
    funext fun z ↦ ltrcMarkedIPCWVarEst_def L T δ M What etahat h z]
  refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun k _ ↦ ?_)
  refine (((measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ ↦
    hK_cons k j)).sub hU_meas).sub (measurable_const.mul
    (Finset.measurable_fun_sum Finset.univ fun e _ ↦ ?_))).pow_const 2
  refine (hK_app e).mul ((hetahat.comp (measurable_id.prodMk
    ((measurable_pi_apply k).prodMk (hT.comp (measurable_pi_apply (e 0)))))).div
    (hWhat.comp (measurable_id.prodMk (hT.comp (measurable_pi_apply (e 0))))))

/-- Studentized Gaussian central limit theorem for marked IPCW LTRC $U$-statistics:
when `σ_c^2 > 0`, `√n (U_hat_n - θ) / ((r + 1) σ_hat_c) →_d N(0, 1)`. -/
theorem ltrc_marked_ipcw_ustat_studentized_clt {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X C L : Ω → ℝ} {M : Ω → β}
    (hX : Measurable X) (hM : Measurable M) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW Mη : ℝ} (hcW : 0 < cW)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ)
    (hWhat_meas : ∀ n : ℕ, Measurable (Function.uncurry (What n)))
    (etahat : ∀ n : ℕ, (Fin n → Ω) → Ω → ℝ → ℝ)
    (hetahat_meas : ∀ n : ℕ, Measurable fun p : (Fin n → Ω) × Ω × ℝ ↦ etahat n p.1 p.2.1 p.2.2)
    (η : Ω → ℝ → ℝ)
    (hη_meas : Measurable (Function.uncurry η))
    (hη_mean : ∀ x ∈ Set.Icc a τ, ∫ ω, η ω x ∂P = 0)
    (hη_bd : ∀ ω, ∀ x ∈ Set.Icc a τ, |η ω x| ≤ Mη)
    (hWhat_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ What n z x - ltrcWeightFun L C P x)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hWhat_rem : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (What n z x - ltrcWeightFun L C P x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x)
      (Set.Icc a τ) (7 / 12 : ℝ))
    (hetahat_unif : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
          |etahat n z (z k) x - η (z k) x| ≤ ε})
      atTop (𝓝 0))
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {Mh : ℝ} (hh_supp : ∀ u : Fin (r + 1) → ℝ × β, (∃ i, (u i).1 ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh)
    (hσ_pos : 0 < ltrcMarkedIPCWAsympVar L (fun ω ↦ min (X ω) (C ω))
      (fun ω ↦ decide (X ω < C ω)) M P (ltrcWeightFun L C P) η h) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let θ : ℝ := ∫ u : Fin (r + 1) → ℝ × β, h u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → Ω) ↦
        √(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) /
          ((r + 1 : ℝ) * √(ltrcMarkedIPCWVarEst L T δ M (What n) (etahat n) h z)))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (gaussianReal 0 1) := by
  intro T δ θ
  -- Step 1: Unstudentized CLT and plug-in variance consistency
  let W : ℝ → ℝ := ltrcWeightFun L C P
  have hC_meas : Measurable C := measurable_fst.comp hCL
  have hL_meas : Measurable L := measurable_snd.comp hCL
  have hT_meas : Measurable T := hX.min hC_meas
  have hδ_meas : Measurable δ := measurable_ltrcUncensored hX hC_meas
  let σ_sq : ℝ := ltrcMarkedIPCWAsympVar L T δ M P W η h
  have hσ_pos' : 0 < σ_sq := hσ_pos
  let c : ℝ := (r + 1 : ℝ) * √σ_sq
  have hc : 0 < c := by positivity
  have hclt := (ltrc_marked_ipcw_ustat_asymptotic_normal hX hM hCL hIndep hw_pos hcW hw_lb
    What hWhat_meas η hη_meas hη_mean hη_bd hWhat_rate hWhat_rem hh_meas hh_sym hh_supp hh_bd).2
  have hvar_cons := ltrc_marked_ipcw_varEst_consistency hX hM hCL hIndep hw_pos hcW hw_lb
    What etahat η hη_meas hη_bd hWhat_rate hetahat_unif hh_meas hh_sym hh_supp hh_bd
  -- Step 2: Convergence in probability of the studentizing denominator
  let s : (n : ℕ) → (Fin n → Ω) → ℝ := fun n z ↦
    (r + 1 : ℝ) * √(ltrcMarkedIPCWVarEst L T δ M (What n) (etahat n) h z)
  have hs_aem : ∀ n : ℕ, AEMeasurable (s n) (Measure.pi fun _ : Fin n ↦ P) := fun n ↦
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (measurable_ltrcMarkedIPCWVarEst hL_meas hT_meas hδ_meas hM hh_meas
        (hWhat_meas n) (hetahat_meas n)))).aemeasurable
  have hsc : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → Ω | ε ≤ |s n z - c|}) atTop (𝓝 0) := by
    intro ε hε
    let ε' : ℝ := ε * √σ_sq / (r + 1 : ℝ)
    have hε' : 0 < ε' := by positivity
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hvar_cons ε' hε')
    refine measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq, s, c] at hz ⊢
    set vhat := ltrcMarkedIPCWVarEst L T δ M (What n) (etahat n) h z
    have hvhat_nn : 0 ≤ vhat := by
      dsimp only [vhat]; rw [ltrcMarkedIPCWVarEst_def]
      positivity
    have hdiff_sq : vhat - σ_sq = (√vhat - √σ_sq) * (√vhat + √σ_sq) := by
      calc vhat - σ_sq = (√vhat) ^ 2 - (√σ_sq) ^ 2 := by
            rw [Real.sq_sqrt hvhat_nn, Real.sq_sqrt hσ_pos'.le]
        _ = (√vhat - √σ_sq) * (√vhat + √σ_sq) := by ring
    have hsum_pos : 0 < √vhat + √σ_sq := by
      linarith [Real.sqrt_nonneg vhat, Real.sqrt_pos.mpr hσ_pos']
    have hden_ge : √σ_sq ≤ √vhat + √σ_sq := by linarith [Real.sqrt_nonneg vhat]
    have habs_diff : |√vhat - √σ_sq| * √σ_sq ≤ |vhat - σ_sq| := by
      rw [hdiff_sq, abs_mul, abs_of_pos hsum_pos]
      exact mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
    have hsc_abs : |(r + 1 : ℝ) * √vhat - (r + 1 : ℝ) * √σ_sq| =
        (r + 1 : ℝ) * |√vhat - √σ_sq| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    rw [hsc_abs] at hz
    have hmul : ε * √σ_sq ≤ (r + 1 : ℝ) * |vhat - σ_sq| := by
      calc ε * √σ_sq ≤ ((r + 1 : ℝ) * |√vhat - √σ_sq|) * √σ_sq :=
            mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)
        _ = (r + 1 : ℝ) * (|√vhat - √σ_sq| * √σ_sq) := by ring
        _ ≤ (r + 1 : ℝ) * |vhat - σ_sq| :=
            mul_le_mul_of_nonneg_left habs_diff (by positivity)
    dsimp only [ε']
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step 3: Gaussian scale-ratio Slutsky transfer
  have hc_sq : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) =
      NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) := by
    refine Subtype.ext ?_
    change ((r + 1 : ℝ) * √σ_sq) ^ 2 = (r + 1 : ℝ) ^ 2 * σ_sq
    rw [mul_pow, Real.sq_sqrt hσ_pos'.le]
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩)
      (gaussianReal 0 (NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
    rw [hc_sq]; exact HasLaw.id
  exact tendstoInDistribution_div_gaussianReal_std hc hclt hZ HasLaw.id hs_aem hsc

/-- Studentized Gaussian central limit theorem for unmarked IPCW LTRC $U$-statistics:
when `σ_c^2 > 0`, `√n (U_hat_n - θ) / ((r + 1) σ_hat_c) →_d N(0, 1)`. -/
theorem ltrc_ipcw_ustat_studentized_clt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW Mη : ℝ} (hcW : 0 < cW)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ)
    (hWhat_meas : ∀ n : ℕ, Measurable (Function.uncurry (What n)))
    (etahat : ∀ n : ℕ, (Fin n → Ω) → Ω → ℝ → ℝ)
    (hetahat_meas : ∀ n : ℕ, Measurable fun p : (Fin n → Ω) × Ω × ℝ ↦ etahat n p.1 p.2.1 p.2.2)
    (η : Ω → ℝ → ℝ)
    (hη_meas : Measurable (Function.uncurry η))
    (hη_mean : ∀ x ∈ Set.Icc a τ, ∫ ω, η ω x ∂P = 0)
    (hη_bd : ∀ ω, ∀ x ∈ Set.Icc a τ, |η ω x| ≤ Mη)
    (hWhat_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ What n z x - ltrcWeightFun L C P x)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hWhat_rem : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (What n z x - ltrcWeightFun L C P x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x)
      (Set.Icc a τ) (7 / 12 : ℝ))
    (hetahat_unif : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ¬ ∀ k : Fin n, ∀ x ∈ Set.Icc a τ,
          |etahat n z (z k) x - η (z k) x| ≤ ε})
      atTop (𝓝 0))
    {r : ℕ} {h : (Fin (r + 1) → ℝ) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {Mh : ℝ} (hh_supp : ∀ u : Fin (r + 1) → ℝ, (∃ i, u i ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh)
    (hσ_pos : 0 < ltrcIPCWAsympVar L (fun ω ↦ min (X ω) (C ω))
      (fun ω ↦ decide (X ω < C ω)) P (ltrcWeightFun L C P) η h) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let θ : ℝ := ∫ u : Fin (r + 1) → ℝ, h u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map X)
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → Ω) ↦
        √(n : ℝ) * (ltrcIPCWUStatistic L T δ (What n) h z - θ) /
          ((r + 1 : ℝ) * √(ltrcIPCWVarEst L T δ (What n) (etahat n) h z)))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (gaussianReal 0 1) := by
  intro T δ θ
  let W : ℝ → ℝ := ltrcWeightFun L C P
  let M : Ω → Unit := fun _ ↦ ()
  let h' : (Fin (r + 1) → ℝ × Unit) → ℝ := fun u ↦ h (fun i ↦ (u i).1)
  have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, M ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk measurable_const).aemeasurable).mpr
      inferInstance
  have hmap_eq : (Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))).map
      (fun (u : Fin (r + 1) → ℝ × Unit) (i : Fin (r + 1)) ↦ (u i).1) =
      Measure.pi fun _ : Fin (r + 1) ↦ P.map X :=
    (Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)).trans
      (congrArg Measure.pi (funext fun _ ↦
        (Measure.map_map measurable_fst (hX.prodMk measurable_const)).trans rfl))
  have hθ_eq : (∫ u : Fin (r + 1) → ℝ × Unit, h' u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))) = θ := by
    have hmeas : Measurable (fun (u : Fin (r + 1) → ℝ × Unit) (i : Fin (r + 1)) ↦ (u i).1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    exact (integral_map hmeas.aemeasurable hh_meas.aestronglyMeasurable).symm.trans (hmap_eq ▸ rfl)
  have hψ_eq : ltrcMarkedIPCWInfluence L T δ M P W η h' = ltrcIPCWInfluence L T δ P W η h := by
    ext ω; rw [ltrcIPCWInfluence_def, ltrcMarkedIPCWInfluence_def]; rfl
  have hσ_eq : ltrcMarkedIPCWAsympVar L T δ M P W η h' = ltrcIPCWAsympVar L T δ P W η h := by
    rw [ltrcIPCWAsympVar_def, ltrcMarkedIPCWAsympVar_def, hψ_eq]
    rfl
  have hσ_pos' : 0 < ltrcMarkedIPCWAsympVar L (fun ω ↦ min (X ω) (C ω))
      (fun ω ↦ decide (X ω < C ω)) M P (ltrcWeightFun L C P) η h' := by
    change 0 < ltrcMarkedIPCWAsympVar L T δ M P W η h'
    rw [hσ_eq]; exact hσ_pos
  have hres := ltrc_marked_ipcw_ustat_studentized_clt hX (measurable_const : Measurable M) hCL
    (indepFun_prod_unit hIndep) hw_pos hcW hw_lb What hWhat_meas etahat hetahat_meas
    η hη_meas hη_mean hη_bd hWhat_rate hWhat_rem hetahat_unif
    (measurable_comp_fst_pi hh_meas : Measurable h')
    (fun e u ↦ hh_sym e (fun i ↦ (u i).1)) (fun u hu ↦ hh_supp (fun i ↦ (u i).1) hu)
    (fun u ↦ hh_bd (fun i ↦ (u i).1)) hσ_pos'
  have hU_eq : ∀ n z, ltrcMarkedIPCWUStatistic L T δ M (What n) h' z =
      ltrcIPCWUStatistic L T δ (What n) h z := fun _ _ ↦ rfl
  have hvar_eq : ∀ n z, ltrcMarkedIPCWVarEst L T δ M (What n) (etahat n) h' z =
      ltrcIPCWVarEst L T δ (What n) (etahat n) h z := fun _ _ ↦ rfl
  dsimp only [T, δ, θ, M, h'] at hU_eq hvar_eq hθ_eq ⊢
  simpa only [hU_eq, hvar_eq, hθ_eq] using hres

end StudentizedCLT

end PaperLib.Statistics.Survival
