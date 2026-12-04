/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockLocalStep

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Energy Shift Invariance (`Step C1`)

Proves `exists_N0_goeCondBlock_localShift_sub_le`: `O(1 / √(log N))` local energy shift invariance
(`Step C1`) for conditional GOE block Gibbs expectations of `blockResProd`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology BigOperators

namespace ProbabilityTheory

private lemma exists_nat_rpow_neg_le_step {α : ℝ} (hα : α < 0) (C ε : ℝ)
    (_hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := -α) (by linarith) (C / ε)
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h1 := hN₀ N ((le_max_right _ _).trans hN)
  have hpow_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  have hpow_inv : (N : ℝ) ^ α = ((N : ℝ) ^ (-α))⁻¹ := by
    rw [← Real.rpow_neg hN_pos.le, neg_neg]
  rw [hpow_inv, ← div_eq_mul_inv, div_le_iff₀ hpow_pos]
  rw [div_le_iff₀ hε] at h1
  linarith

private lemma log_nat_le_rpow_step {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ (1 / σ) * (N : ℝ) ^ σ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow_pos : 0 < (N : ℝ) ^ σ := Real.rpow_pos_of_pos hN_pos σ
  have hlog : Real.log ((N : ℝ) ^ σ) ≤ (N : ℝ) ^ σ - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hN_pos] at hlog
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hσ, mul_comm]
  linarith

private lemma sqrt_log_le_rpow_sixth {N : ℕ} (hN : 46656 ≤ N) :
    Real.sqrt (Real.log (N : ℝ)) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h6 : (6 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    have h46 : (6 : ℝ) ^ (6 : ℕ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 6 ^ 6 ≤ N)
    calc (6 : ℝ) = ((6 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          simpa [Real.rpow_natCast] using h46
  have hlog := log_nat_le_rpow_step (σ := (1 / 6 : ℝ)) (by norm_num) (by omega : 1 ≤ N)
  have hle : Real.log (N : ℝ) ≤ ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
    calc Real.log (N : ℝ) ≤ 6 * (N : ℝ) ^ (1 / 6 : ℝ) := by linarith
      _ ≤ (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := (sq _).symm
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩

private lemma localShift_core_res_diff {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (_hτ_pos : 0 < τ)
    {k : ℕ} {E₀ η M C₀ C₁ ρ₀ c_m C_res B_res : ℝ}
    (hρ₀ : 0 < ρ₀) (hη : 0 < η) (hM : 0 < M) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hcm_pos : 0 < c_m) (hcm : c_m = 3 * Real.sqrt κ' / (8 * Real.pi))
    (hCres : C_res = (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * (C₁ / c_m))
    (hBres : B_res = ((4 / 3 : ℝ) * M) ^ k)
    {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hN46 : 46656 ≤ N) (hN1 : 1 ≤ N) (hN_pos : (0 : ℝ) < (N : ℝ))
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hlog_pos : 0 < Real.log (N : ℝ))
    (hN_m1' : (2 / c_m) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1)
    {j₀ : Fin K}
    (hj₀ : |classicalIncLoc N (blockIdx (le_of_lt hN) j₀) - E₀| ≤ C₀ / (N : ℝ))
    {x : Fin k → ℝ} {E_sh : ℝ} (hE_sh : |E_sh - E₀| ≤ C₁ / (N : ℝ))
    {y : BlockExt N a K → ℝ} (hy_ch : y ∈ extWeylChamber N a K)
    {d₁ d₂ Δ₀ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) (hΔ : 0 < Δ₀)
    (hd1N : d₁ * (N : ℝ) = (N : ℝ) ^ (1 / 6 : ℝ))
    (hscale_res : ∀ r : Fin k,
      4 * (|E_sh - E₀| + |x r| / ((N : ℝ) * ρ₀) + Δ₀ + C₀ / (N : ℝ)) ≤ d₁)
    (hp_ge : (goeCondBlockMeasure ha hN y).real
      {u : Fin K → ℝ | ∃ j : Fin K,
        Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      (N : ℝ) ^ (-(95 : ℝ))) :
    let Φ := localShiftMap E₀ d₁ d₂ (E_sh - E₀)
    let f : (Fin K → ℝ) → ℝ := blockResProd ρ₀ N K k x η M E_sh
    let g : (Fin K → ℝ) → ℝ := blockResProd ρ₀ N K k x η M E₀
    |∫ u, f (blockDiagMap Φ u) ∂(goeCondBlockMeasure ha hN y) -
      ∫ u, g u ∂(goeCondBlockMeasure ha hN y)| ≤
      (C_res + 2 * B_res) / Real.sqrt (Real.log (N : ℝ)) := by
  intro Φ f g
  have haK := le_of_lt hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set δ₁ : ℝ := E_sh - E₀
  have hδN : |δ₁| * (N : ℝ) ≤ C₁ := by
    calc |δ₁| * (N : ℝ) ≤ (C₁ / (N : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hE_sh hN_pos.le
      _ = C₁ := by field_simp [hN_pos.ne']
  let μ := goeCondBlockMeasure ha hN y
  have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy_ch
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_localShiftMap hd₁ hd δ₁ t).continuousAt
  have hf_cont : Continuous f := (continuous_blockResProd ρ₀ N K k x hη.ne' hM.ne').comp
    (continuous_const.prodMk continuous_id)
  have hg_cont : Continuous g := (continuous_blockResProd ρ₀ N K k x hη.ne' hM.ne').comp
    (continuous_const.prodMk continuous_id)
  have hf_bd : ∀ v, |f v| ≤ B_res := fun v ↦ by
    rw [hBres]; exact abs_blockResProd_le hρ₀.le hη.le hM N K k x E_sh v
  have hg_bd : ∀ v, |g v| ≤ B_res := fun v ↦ by
    rw [hBres]; exact abs_blockResProd_le hρ₀.le hη.le hM N K k x E₀ v
  let M₁ : ℕ := Nat.floor (c_m * (N : ℝ) * d₁)
  have hcNd : 2 ≤ c_m * (N : ℝ) * d₁ := by
    have hp : (N : ℝ) ^ (-(1 / 6 : ℝ)) = ((N : ℝ) ^ (1 / 6 : ℝ))⁻¹ :=
      Real.rpow_neg hN_pos.le (1 / 6 : ℝ)
    rw [hp, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)] at hN_m1'
    have h1 : 2 ≤ c_m * (N : ℝ) ^ (1 / 6 : ℝ) := by
      calc (2 : ℝ) = (2 / c_m) * c_m := by field_simp [hcm_pos.ne']
        _ ≤ (1 * (N : ℝ) ^ (1 / 6 : ℝ)) * c_m := mul_le_mul_of_nonneg_right hN_m1' hcm_pos.le
        _ = c_m * (N : ℝ) ^ (1 / 6 : ℝ) := by ring
    rwa [← hd1N, mul_comm d₁ (N : ℝ), ← mul_assoc] at h1
  have hM₁_pos : 1 ≤ M₁ := Nat.le_floor (by norm_num; linarith only [hcNd])
  have hM₁_le : (M₁ : ℝ) ≤ c_m * (N : ℝ) * d₁ := Nat.floor_le (by positivity)
  have hM₁_ge : (c_m * (N : ℝ) * d₁) / 2 ≤ (M₁ : ℝ) := by
    have hlt : c_m * (N : ℝ) * d₁ - 1 < (M₁ : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hcNd, hlt]
  let S : Set (Fin K → ℝ) := rigidBlockBox N a K haK Δ₀
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ j : Fin K,
        {u : Fin K → ℝ | |u j - classicalIncLoc N (blockIdx haK j)| < Δ₀} := by
      ext u; simp [S, rigidBlockBox_def]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt (continuous_abs.measurable.comp
        ((measurable_pi_apply j).sub measurable_const)) measurable_const
  have hfΦ_cont : Continuous (fun u ↦ f (blockDiagMap Φ u)) :=
    hf_cont.comp (continuous_pi fun j ↦ hΦ_cont.comp (continuous_apply j))
  have hfΦ_int : Integrable (fun u ↦ f (blockDiagMap Φ u)) μ :=
    Integrable.of_bound hfΦ_cont.aestronglyMeasurable B_res (ae_of_all _ fun u ↦ hf_bd _)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable B_res (ae_of_all _ hg_bd)
  have hSc_meas : μ.real Sᶜ ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hsub : Sᶜ ⊆ {u : Fin K → ℝ | ∃ j : Fin K,
        Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx haK j)|} := by
      intro u hu
      simp only [S, rigidBlockBox_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
        not_lt] at hu
      obtain ⟨j, hj⟩ := hu
      exact ⟨j, by linarith only [hΔ, hj]⟩
    calc μ.real Sᶜ ≤ μ.real {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx haK j)|} := measureReal_mono hsub
      _ ≤ (N : ℝ) ^ (-(95 : ℝ)) := hp_ge
      _ ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
  have hCres_nn : 0 ≤ C_res := by rw [hCres]; positivity
  set fac : ℝ := (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1)
  have hfac_nn : 0 ≤ fac := by dsimp only [fac]; positivity
  have hres_pt : ∀ u, |f (blockDiagMap Φ u) - g u| ≤
      C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
        (2 * B_res) * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) u := fun u ↦ by
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), mul_zero, add_zero]
      have h1 := abs_blockResProd_localShiftMap_sub_le hN1 haK hρ₀ hη hM hΔ hd₁ hd hκ' hC₀
        ha_lo haK_hi x E₀ E_sh j₀ hj₀ hscale_res M₁ hM₁_pos
        (by rw [← hcm]; exact hM₁_le) hu
      have h2 : |δ₁| * (N : ℝ) / (2 * (M₁ : ℝ)) ≤
          (C₁ / c_m) * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
        calc |δ₁| * (N : ℝ) / (2 * (M₁ : ℝ))
            ≤ C₁ / (2 * ((c_m * (N : ℝ) * d₁) / 2)) :=
              div_le_div₀ hC₁ hδN (by positivity) (by linarith only [hM₁_ge])
          _ = (C₁ / c_m) * ((N : ℝ) * d₁)⁻¹ := by ring
          _ = (C₁ / c_m) * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
              rw [mul_comm (N : ℝ) d₁, hd1N, Real.rpow_neg hN_pos.le (1 / 6 : ℝ)]
      calc |f (blockDiagMap Φ u) - g u| ≤ fac * (|δ₁| * (N : ℝ) / (2 * (M₁ : ℝ))) := h1
        _ ≤ fac * ((C₁ / c_m) * (N : ℝ) ^ (-(1 / 6 : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 hfac_nn
        _ = C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by dsimp only [fac]; rw [hCres]; ring
    · rw [Set.indicator_of_mem (Set.mem_compl hu), mul_one]
      have htri : |f (blockDiagMap Φ u) - g u| ≤ 2 * B_res := by
        have hsum : |f (blockDiagMap Φ u) - g u| ≤
            |f (blockDiagMap Φ u)| + |g u| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f (blockDiagMap Φ u)) (-g u)
        linarith only [hsum, hf_bd (blockDiagMap Φ u), hg_bd u]
      have hpos : 0 ≤ C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by positivity
      linarith only [htri, hpos]
  have hrhs_int : Integrable (fun u ↦ C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
      (2 * B_res) * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) u) μ :=
    (integrable_const _).add (((integrable_indicator_iff hS_meas.compl).mpr
      (integrable_const _).integrableOn).const_mul _)
  have h_int_mono : ∫ u, |f (blockDiagMap Φ u) - g u| ∂μ ≤
      C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) + (2 * B_res) * μ.real Sᶜ := by
    calc ∫ u, |f (blockDiagMap Φ u) - g u| ∂μ
        ≤ ∫ u, (C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
            (2 * B_res) * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) u) ∂μ :=
          integral_mono (hfΦ_int.sub hg_int).abs hrhs_int hres_pt
      _ = C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) + (2 * B_res) * μ.real Sᶜ := by
          rw [integral_add (integrable_const _) (((integrable_indicator_iff hS_meas.compl).mpr
            (integrable_const _).integrableOn).const_mul _),
            integral_const, integral_const_mul, integral_indicator hS_meas.compl,
            setIntegral_const, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, mul_one,
            measureReal_def]
  have hrpow_inv : (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (Real.sqrt (Real.log (N : ℝ)))⁻¹ := by
    have hsq := sqrt_log_le_rpow_sixth hN46
    rw [Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr hlog_pos) hsq
  have hBres_nn : 0 ≤ B_res := by rw [hBres]; positivity
  calc |∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, g u ∂μ|
      = |∫ u, (f (blockDiagMap Φ u) - g u) ∂μ| := by rw [integral_sub hfΦ_int hg_int]
    _ ≤ ∫ u, |f (blockDiagMap Φ u) - g u| ∂μ := abs_integral_le_integral_abs
    _ ≤ C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) + (2 * B_res) * μ.real Sᶜ := h_int_mono
    _ ≤ C_res * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
          (2 * B_res) * (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hSc_meas (mul_nonneg zero_le_two hBres_nn))
    _ = (C_res + 2 * B_res) * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by ring
    _ ≤ (C_res + 2 * B_res) / Real.sqrt (Real.log (N : ℝ)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hrpow_inv
          (add_nonneg hCres_nn (mul_nonneg zero_le_two hBres_nn))

private lemma goeCondBlock_localShift_core {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100)
    {k : ℕ} {E₀ η M C₀ C₁ ρ₀ C_B C_wall c_m K_pair C_t1 C_t2 C_t3 C_t4 C_tail C_KL
      C_res B_res C_loc : ℝ}
    (hρ₀ : 0 < ρ₀) (hη : 0 < η) (hM : 0 < M) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hCB_pos : 0 < C_B) (hCw_pos : 0 < C_wall)
    (hCw_bd : ∀ t, |wallExpDeriv t| ≤ C_wall)
    (hcm_pos : 0 < c_m) (hcm : c_m = 3 * Real.sqrt κ' / (8 * Real.pi))
    (hCKL_pos : 0 < C_KL)
    (hKpair : K_pair = 2 + 192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ' + 1)))
    (hCt1 : C_t1 = 2 * C₁ ^ 2) (hCt2 : C_t2 = 4050 * C₁ ^ 2)
    (hCt3 : C_t3 = 113400 * C₁ ^ 2 * K_pair)
    (hCt4 : C_t4 = 80 * C₁ ^ 2 * (3 + C₀) * (32 + 4 / κ' ^ 2))
    (hCtail : C_tail = 4 * (3 / 2 * C₁ + 3 * Real.log 2) + C₁ * C_wall / (3 * C_B))
    (hCKL : C_KL = C_t1 + C_t2 + C_t3 + C_t4 + C_tail + 1)
    (hCres : C_res = (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * (C₁ / c_m))
    (hBres : B_res = ((4 / 3 : ℝ) * M) ^ k)
    (hCloc : C_loc = (C_res + 2 * B_res) + Real.sqrt 2 * B_res * Real.sqrt C_KL + 1)
    {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hN46 : 46656 ≤ N) (hN3 : 3 ≤ N) (hN1 : 1 ≤ N)
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hN1R : (1 : ℝ) ≤ (N : ℝ))
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hK_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ))
    (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hK16 : 16 ≤ K) (hκN : 12 ≤ κ' * (N : ℝ))
    (hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ)) (hlog_pos : 0 < Real.log (N : ℝ))
    (hN_m1' : (2 / c_m) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1)
    (hN_4t' : 240 * C_B * (N : ℝ) ^ (-(4 / 25 : ℝ)) ≤ 1)
    (hN_br1' : C_B * (N : ℝ) ^ (-(24 / 25 : ℝ)) ≤ 1)
    {j₀ : Fin K}
    (hj₀ : |classicalIncLoc N (blockIdx (le_of_lt hN) j₀) - E₀| ≤ C₀ / (N : ℝ))
    {x : Fin k → ℝ} {E_sh : ℝ} (hE_sh : |E_sh - E₀| ≤ C₁ / (N : ℝ))
    {y : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ)
    (hN_rig' : ∀ u ∈ extRigidEvent N a K τ,
      (goeCondBlockMeasure ha hN u).real
        {v : Fin K → ℝ | ∃ j : Fin K,
          3 * bulkRigidityScale N κ' τ <
            |v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤ (N : ℝ) ^ (-(95 : ℝ)))
    {d₁ d₂ Δ₀ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) (hΔ : 0 < Δ₀)
    (hlog_ratio : Real.log (d₂ / d₁) = (1 / 30 : ℝ) * Real.log (N : ℝ))
    (hd1N : d₁ * (N : ℝ) = (N : ℝ) ^ (1 / 6 : ℝ))
    (hd2N : d₂ * (N : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ))
    (hΔ_def : Δ₀ = 6 * bulkRigidityScale N κ' τ)
    (hbr_eq : bulkRigidityScale N κ' τ = C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
    (hΔN : Δ₀ * (N : ℝ) = 6 * C_B * (N : ℝ) ^ (4 * τ))
    (hsmall : 3 * |E_sh - E₀| ≤ Real.log (d₂ / d₁) * d₁)
    (hscale_rig : 4 * ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 2) ≤ d₁ * (N : ℝ))
    (hscale_res : ∀ r : Fin k,
      4 * (|E_sh - E₀| + |x r| / ((N : ℝ) * ρ₀) + Δ₀ + C₀ / (N : ℝ)) ≤ d₁)
    (hΔ_small :
      Δ₀ + bulkRigidityScale N κ' τ ≤ min (((K / 8 : ℕ) : ℝ) / (N : ℝ)) (κ' / 2))
    (_hsep_small : d₂ + Δ₀ + C₀ / (N : ℝ) ≤ (3 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (hj_int : ∀ {u : Fin K → ℝ}, u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀ →
      ∀ j : Fin K, |u j - E₀| < d₂ → K / 8 ≤ j.val ∧ j.val + K / 8 < K)
    (hy_ch : y ∈ extWeylChamber N a K)
    (hyL_bd : |y (blockLeftIdx ha hN) - classicalIncLoc N (blockLeftIdx ha hN).1| ≤
      bulkRigidityScale N κ' τ)
    (hyR_bd : |y (blockRightIdx hN) - classicalIncLoc N (blockRightIdx hN).1| ≤
      bulkRigidityScale N κ' τ)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN)) :
    |(∫ u, blockResProd ρ₀ N K k x η M E_sh u ∂(goeCondBlockMeasure ha hN y)) -
     (∫ u, blockResProd ρ₀ N K k x η M E₀ u ∂(goeCondBlockMeasure ha hN y))| ≤
      C_loc / Real.sqrt (Real.log (N : ℝ)) := by
  have haK := le_of_lt hN
  set δ₁ : ℝ := E_sh - E₀
  set E_pt : ℝ := (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 +
    2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (4 * (Real.log (d₂ / d₁)) ^ 2)) +
    2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
      (2 * (Real.log (d₂ / d₁) + 6) +
        192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ' + 1)) *
          (Real.log (d₂ / d₁) + 6))) +
    2 * δ₁ ^ 2 * (2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) *
      (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ' ^ 2))
  have hd₂ : 0 < d₂ := hd₁.trans hd
  have hκ'_pos : 0 < κ' := hκ'.1
  have hEpt_nn : 0 ≤ E_pt := by
    dsimp only [E_pt]; rw [hlog_ratio]
    have h1 : 0 ≤ (1 / 30 : ℝ) * Real.log (N : ℝ) := mul_nonneg (by norm_num) hlog_pos.le
    positivity
  have hpt : ∀ u : Fin K → ℝ,
      u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) →
      u ∈ rigidBlockBox N a K haK Δ₀ →
      |Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd
            (blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u)) -
          (-blockDiv0 y (fun t ↦ δ₁ * logCutoff E₀ d₁ d₂ t)
            (fun t ↦ δ₁ * logCutoffDeriv E₀ d₁ d₂ t) u)| ≤
          E_pt := fun u hu_ch hu_box ↦
    abs_log_localShiftDensity_add_blockDiv0_le_rigid hN1 ha hN hK16 hτ_pos hΔ.le hd₁ hd
      hκ' hκN hC₀ ha_lo haK_hi E₀ j₀ hj₀ hscale_rig hΔ_small hsmall hy hL hR
      hu_ch hu_box (hj_int hu_box)
  have hp_ge : (goeCondBlockMeasure ha hN y).real
      {u : Fin K → ℝ | ∃ j : Fin K,
        Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx haK j)|} ≤ (N : ℝ) ^ (-(95 : ℝ)) := by
    have hΔ2 : Δ₀ / 2 = 3 * bulkRigidityScale N κ' τ := by rw [hΔ_def]; ring
    rw [hΔ2]
    exact hN_rig' y hy
  have hp_half : (N : ℝ) ^ (-(95 : ℝ)) ≤ 1 / 2 := by
    calc (N : ℝ) ^ (-(95 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
      _ = ((N : ℝ))⁻¹ := Real.rpow_neg_one (N : ℝ)
      _ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hN3)
      _ ≤ 1 / 2 := by norm_num
  have hkl := kl_localShiftDensity_le ha hN hΔ hd₁ hd hsmall hCw_pos.le hCw_bd hy_ch hL hR
    hp_ge hp_half hEpt_nn hpt
  have hδN : |δ₁| * (N : ℝ) ≤ C₁ := by
    calc |δ₁| * (N : ℝ) ≤ (C₁ / (N : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hE_sh hN_pos.le
      _ = C₁ := by field_simp [hN_pos.ne']
  have hδN_sq : δ₁ ^ 2 * (N : ℝ) ^ 2 ≤ C₁ ^ 2 := by
    rw [← mul_pow, ← sq_abs (δ₁ * (N : ℝ)), abs_mul, abs_of_pos hN_pos]
    exact pow_le_pow_left₀ (by positivity) hδN 2
  have ht1 : (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 ≤ C_t1 / Real.log (N : ℝ) := by
    have hlog4 := log_nat_le_rpow_step (σ := (1 / 4 : ℝ)) (by norm_num) hN1
    have hpow2 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      calc (N : ℝ) ^ (1 / 4 + 1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have hKlog : (K : ℝ) * Real.log (N : ℝ) ≤ 4 * (N : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc (K : ℝ) * Real.log (N : ℝ)
          ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul hK_hi h1 hlog_pos.le (by positivity)
        _ = 4 * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 4 * (N : ℝ) := by gcongr
    rw [le_div_iff₀ hlog_pos]
    calc ((N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2) * Real.log (N : ℝ)
        = (δ₁ ^ 2 * (N : ℝ) ^ 2) * ((K : ℝ) * Real.log (N : ℝ)) / (2 * (N : ℝ)) := by
          field_simp [hN_pos.ne']
      _ ≤ C₁ ^ 2 * (4 * (N : ℝ)) / (2 * (N : ℝ)) := by gcongr
      _ = C_t1 := by rw [hCt1]; field_simp [hN_pos.ne']; ring
  have ht2 : 2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (4 * (Real.log (d₂ / d₁)) ^ 2)) ≤
      C_t2 / Real.log (N : ℝ) := by
    rw [hlog_ratio, le_div_iff₀ hlog_pos]
    calc 2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (4 * ((1 / 30 : ℝ) * Real.log (N : ℝ)) ^ 2)) *
          Real.log (N : ℝ)
        = 4050 * (δ₁ ^ 2 * (N : ℝ) ^ 2) / Real.log (N : ℝ) := by
          field_simp [hlog_pos.ne']; ring
      _ ≤ 4050 * C₁ ^ 2 / 1 := by gcongr
      _ = C_t2 := by rw [hCt2]; ring
  have ht3 : 2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
      (2 * (Real.log (d₂ / d₁) + 6) +
        192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ' + 1)) *
          (Real.log (d₂ / d₁) + 6))) ≤ C_t3 / Real.log (N : ℝ) := by
    have hL' : (1 / 30 : ℝ) * Real.log (N : ℝ) + 6 ≤
        (181 / 30 : ℝ) * Real.log (N : ℝ) := by
      linarith
    have hfac : 2 * (Real.log (d₂ / d₁) + 6) +
        192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ' + 1)) *
          (Real.log (d₂ / d₁) + 6) = K_pair * (Real.log (d₂ / d₁) + 6) := by
      rw [hKpair]; ring
    have hKp_nn : 0 ≤ K_pair := by rw [hKpair]; positivity
    have hL_nn : 0 ≤ (1 / 30 : ℝ) * Real.log (N : ℝ) + 6 := by positivity
    rw [hfac, hlog_ratio, le_div_iff₀ hlog_pos]
    calc 2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / ((1 / 30 : ℝ) * Real.log (N : ℝ)) ^ 2 *
          (K_pair * ((1 / 30 : ℝ) * Real.log (N : ℝ) + 6))) * Real.log (N : ℝ)
        = 16200 * (δ₁ ^ 2 * (N : ℝ) ^ 2) * K_pair *
            ((1 / 30 : ℝ) * Real.log (N : ℝ) + 6) / Real.log (N : ℝ) := by
          field_simp [hlog_pos.ne']; ring
      _ ≤ 16200 * C₁ ^ 2 * K_pair * ((181 / 30 : ℝ) * Real.log (N : ℝ)) /
            Real.log (N : ℝ) := by
          gcongr
      _ = 97740 * C₁ ^ 2 * K_pair := by field_simp [hlog_pos.ne']; ring
      _ ≤ C_t3 := by
          rw [hCt3]
          have : 0 ≤ C₁ ^ 2 * K_pair := by positivity
          linarith
  have ht4 : 2 * δ₁ ^ 2 * (2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) *
        (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ' ^ 2)) ≤
      C_t4 / Real.log (N : ℝ) := by
    have hΔN15 : Δ₀ * (N : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
      have hexp : 4 * τ ≤ (1 / 5 : ℝ) - (4 / 25 : ℝ) := by linarith [hτ_le]
      have hpow : (N : ℝ) ^ (4 * τ) ≤
          (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ)) := by
        calc (N : ℝ) ^ (4 * τ) ≤ (N : ℝ) ^ ((1 / 5 : ℝ) + -(4 / 25 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hN1R hexp
          _ = _ := Real.rpow_add hN_pos _ _
      have h6 : Δ₀ * (N : ℝ) ≤ 240 * C_B * (N : ℝ) ^ (4 * τ) := by
        have : 0 ≤ C_B * (N : ℝ) ^ (4 * τ) := by positivity
        linarith [hΔN]
      calc Δ₀ * (N : ℝ)
          ≤ 240 * C_B * ((N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ))) :=
            h6.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = (240 * C_B * (N : ℝ) ^ (-(4 / 25 : ℝ))) * (N : ℝ) ^ (1 / 5 : ℝ) := by ring
        _ ≤ 1 * (N : ℝ) ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_right hN_4t' (by positivity)
        _ = (N : ℝ) ^ (1 / 5 : ℝ) := one_mul _
    have hN15_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
    have hf1 :
        (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1 ≤
          (3 + C₀) * (N : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 : (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1 =
          d₂ * (N : ℝ) + Δ₀ * (N : ℝ) + C₀ + 1 := by
        field_simp [hN_pos.ne']
      rw [h1, hd2N]
      have h2 : C₀ ≤ C₀ * (N : ℝ) ^ (1 / 5 : ℝ) := le_mul_of_one_le_right hC₀ hN15_ge1
      linarith
    have hK_half_pos : (0 : ℝ) < (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hf2 : 16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ' ^ 2 ≤
        (32 + 4 / κ' ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ) := by
      have h1 : 16 * (N : ℝ) ^ 2 / (K : ℝ) ≤ 32 * (N : ℝ) ^ (7 / 4 : ℝ) := by
        calc 16 * (N : ℝ) ^ 2 / (K : ℝ)
            ≤ 16 * (N : ℝ) ^ 2 / ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hK_half_pos hK_lo
          _ = 32 * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
              rw [Real.rpow_neg hN_pos.le, Real.rpow_two]; ring
          _ = 32 * (N : ℝ) ^ (7 / 4 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h2 : (N : ℝ) ≤ (N : ℝ) ^ (7 / 4 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
      have h3 : 4 * (N : ℝ) / κ' ^ 2 ≤ 4 / κ' ^ 2 * (N : ℝ) ^ (7 / 4 : ℝ) := by
        rw [show 4 * (N : ℝ) / κ' ^ 2 = (4 / κ' ^ 2) * (N : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hlog20 : Real.log (N : ℝ) ≤ 20 * (N : ℝ) ^ (1 / 20 : ℝ) := by
      have := log_nat_le_rpow_step (σ := (1 / 20 : ℝ)) (by norm_num) hN1; linarith
    have hpow_net : (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) * Real.log (N : ℝ) ≤
        20 * (N : ℝ) ^ 2 := by
      calc (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) * Real.log (N : ℝ)
          ≤ (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) *
              (20 * (N : ℝ) ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog20 (by positivity)
        _ = 20 *
              ((N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) *
                (N : ℝ) ^ (1 / 20 : ℝ)) := by
            ring
        _ = 20 * (N : ℝ) ^ (2 : ℝ) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; norm_num
        _ = 20 * (N : ℝ) ^ 2 := by rw [Real.rpow_two]
    rw [le_div_iff₀ hlog_pos]
    calc 2 * δ₁ ^ 2 * (2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) *
          (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ' ^ 2)) * Real.log (N : ℝ)
        ≤ 2 * δ₁ ^ 2 * (2 * ((3 + C₀) * (N : ℝ) ^ (1 / 5 : ℝ)) *
            ((32 + 4 / κ' ^ 2) * (N : ℝ) ^ (7 / 4 : ℝ))) * Real.log (N : ℝ) := by gcongr
      _ = 4 * δ₁ ^ 2 * (3 + C₀) * (32 + 4 / κ' ^ 2) *
            ((N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ 4 * δ₁ ^ 2 * (3 + C₀) * (32 + 4 / κ' ^ 2) * (20 * (N : ℝ) ^ 2) := by gcongr
      _ = 80 * (δ₁ ^ 2 * (N : ℝ) ^ 2) * (3 + C₀) * (32 + 4 / κ' ^ 2) := by ring
      _ ≤ C_t4 := by rw [hCt4]; gcongr
  have htail :
      4 * ((N : ℝ) / 2 * (K : ℝ) * |δ₁| *
          max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
          ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2) *
          (N : ℝ) ^ (-(95 : ℝ)) +
        2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ)) ≤
      C_tail / Real.log (N : ℝ) := by
    have hbr1 : bulkRigidityScale N κ' τ ≤ 1 := by
      have hexp : -(1 : ℝ) + 4 * τ ≤ -(24 / 25 : ℝ) := by linarith [hτ_le]
      rw [hbr_eq]
      calc C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ C_B * (N : ℝ) ^ (-(24 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1R hexp) hCB_pos.le
        _ ≤ 1 := hN_br1'
    have hmax3 : max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| ≤ 3 := by
      have hgL := classicalIncLoc_mem_Ioo N (blockLeftIdx ha hN).1
      have hgR := classicalIncLoc_mem_Ioo N (blockRightIdx hN).1
      have hL1 := (abs_le.mp hyL_bd).1
      have hL2 := (abs_le.mp hyL_bd).2
      have hR1 := (abs_le.mp hyR_bd).1
      have hR2 := (abs_le.mp hyR_bd).2
      have h1 : |y (blockLeftIdx ha hN)| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith only [hL1, hL2, hgL.1, hgL.2, hbr1]
      have h2 : |y (blockRightIdx hN)| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith only [hR1, hR2, hgR.1, hgR.2, hbr1]
      exact max_le h1 h2
    have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show K ≤ N by omega)
    have hΔ_lo : 6 * C_B * (N : ℝ) ^ (-(1 : ℝ)) ≤ Δ₀ := by
      rw [hΔ_def, hbr_eq, ← mul_assoc]
      have hexp : -(1 : ℝ) ≤ -(1 : ℝ) + 4 * τ := by linarith [hτ_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1R hexp) (by positivity)
    have hinvΔ : 1 / Δ₀ ≤ (N : ℝ) / (6 * C_B) := by
      rw [one_div, inv_le_comm₀ hΔ (by positivity)]
      calc (N / (6 * C_B))⁻¹ = 6 * C_B * (N : ℝ) ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one, inv_div]; ring
        _ ≤ Δ₀ := hΔ_lo
    have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
      have := log_nat_le_rpow_step (σ := (1 : ℝ)) (by norm_num) hN1; simpa using this
    have hN93_inv : (N : ℝ) ^ (-(93 : ℝ)) * Real.log (N : ℝ) ≤ 1 := by
      have h1 : (N : ℝ) ^ (-(93 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
      calc (N : ℝ) ^ (-(93 : ℝ)) * Real.log (N : ℝ)
          ≤ (N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) :=
            mul_le_mul h1 hlogN_le hlog_pos.le (by positivity)
        _ = 1 := by rw [Real.rpow_neg_one]; field_simp [hN_pos.ne']
    have hN2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(95 : ℝ)) = (N : ℝ) ^ (-(93 : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_add hN_pos]; congr 1; norm_num
    have hN1_95 : (N : ℝ) * (N : ℝ) ^ (-(95 : ℝ)) ≤ (N : ℝ) ^ (-(93 : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hterm1 : 4 * ((N : ℝ) / 2 * (K : ℝ) * |δ₁| *
          max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
          ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2) *
          (N : ℝ) ^ (-(95 : ℝ)) ≤
        4 * (3 / 2 * C₁ + 3 * Real.log 2) * (N : ℝ) ^ (-(93 : ℝ)) := by
      have hb1 : (N : ℝ) / 2 * (K : ℝ) * |δ₁| *
          max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| ≤ 3 / 2 * C₁ * (N : ℝ) := by
        calc (N : ℝ) / 2 * (K : ℝ) * |δ₁| *
              max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)|
            ≤ (N : ℝ) / 2 * (N : ℝ) * |δ₁| * 3 := by gcongr
          _ = 3 / 2 * (|δ₁| * (N : ℝ)) * (N : ℝ) := by ring
          _ ≤ 3 / 2 * C₁ * (N : ℝ) := by gcongr
      have hKN2 : (K : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKN 2
      have hKN_mul : (K : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hKN hN_pos.le
      have hKN1 : (K : ℝ) ≤ (N : ℝ) ^ 2 := hKN.trans (by
        rw [sq]; exact le_mul_of_one_le_right hN_pos.le hN1R)
      have hb2 : ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2 ≤
          3 * Real.log 2 * (N : ℝ) ^ 2 := by
        have hsum3 : (K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ) ≤ 3 * (N : ℝ) ^ 2 := by
          linarith only [hKN2, hKN_mul, hKN1]
        calc ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2
            ≤ 3 * (N : ℝ) ^ 2 * Real.log 2 := mul_le_mul_of_nonneg_right hsum3 hlog2
          _ = 3 * Real.log 2 * (N : ℝ) ^ 2 := by ring
      calc 4 * ((N : ℝ) / 2 * (K : ℝ) * |δ₁| *
            max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
            ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2) *
            (N : ℝ) ^ (-(95 : ℝ))
          ≤ 4 * (3 / 2 * C₁ * (N : ℝ) + 3 * Real.log 2 * (N : ℝ) ^ 2) *
              (N : ℝ) ^ (-(95 : ℝ)) := by gcongr
        _ = 4 * (3 / 2 * C₁) * ((N : ℝ) * (N : ℝ) ^ (-(95 : ℝ))) +
              4 * (3 * Real.log 2) * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(95 : ℝ))) := by ring
        _ ≤ 4 * (3 / 2 * C₁) * (N : ℝ) ^ (-(93 : ℝ)) +
              4 * (3 * Real.log 2) * (N : ℝ) ^ (-(93 : ℝ)) := by
            rw [hN2]; exact add_le_add (mul_le_mul_of_nonneg_left hN1_95 (by positivity)) le_rfl
        _ = _ := by ring
    have hterm2 : 2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ)) ≤
        C₁ * C_wall / (3 * C_B) * (N : ℝ) ^ (-(93 : ℝ)) := by
      have hdiv : |δ₁| / Δ₀ ≤ (|δ₁| * (N : ℝ)) / (6 * C_B) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← one_div Δ₀]
        calc |δ₁| * (1 / Δ₀) ≤ |δ₁| * ((N : ℝ) / (6 * C_B)) :=
              mul_le_mul_of_nonneg_left hinvΔ (abs_nonneg _)
          _ = (|δ₁| * (N : ℝ)) * (6 * C_B)⁻¹ := by ring
      have hδΔ : |δ₁| / Δ₀ ≤ C₁ / (6 * C_B) :=
        hdiv.trans (div_le_div_of_nonneg_right hδN (by positivity))
      calc 2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))
          ≤ 2 * (N : ℝ) * (C₁ / (6 * C_B)) * C_wall * (N : ℝ) ^ (-(95 : ℝ)) := by gcongr
        _ = (C₁ * C_wall / (3 * C_B)) * ((N : ℝ) * (N : ℝ) ^ (-(95 : ℝ))) := by ring
        _ ≤ (C₁ * C_wall / (3 * C_B)) * (N : ℝ) ^ (-(93 : ℝ)) := by gcongr
    have hCtail_nn : 0 ≤ C_tail := by
      rw [hCtail]
      exact add_nonneg
        (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hC₁)
          (mul_nonneg (by norm_num) hlog2)))
        (div_nonneg (mul_nonneg hC₁ hCw_pos.le) (mul_nonneg (by norm_num) hCB_pos.le))
    rw [le_div_iff₀ hlog_pos]
    calc (4 * ((N : ℝ) / 2 * (K : ℝ) * |δ₁| *
            max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
            ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2) *
            (N : ℝ) ^ (-(95 : ℝ)) +
          2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))) *
          Real.log (N : ℝ)
        ≤ (4 * (3 / 2 * C₁ + 3 * Real.log 2) * (N : ℝ) ^ (-(93 : ℝ)) +
            C₁ * C_wall / (3 * C_B) * (N : ℝ) ^ (-(93 : ℝ))) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) hlog_pos.le
      _ = C_tail * ((N : ℝ) ^ (-(93 : ℝ)) * Real.log (N : ℝ)) := by rw [hCtail]; ring
      _ ≤ C_tail * 1 := mul_le_mul_of_nonneg_left hN93_inv hCtail_nn
      _ = C_tail := mul_one _
  have hkl_le : ∫ v, localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v *
        Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v)
        ∂(goeCondBlockMeasure ha hN y) ≤ C_KL / Real.log (N : ℝ) := by
    have h1 : E_pt +
        4 * ((N : ℝ) / 2 * (K : ℝ) * |δ₁| *
            max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
            ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2) *
            (N : ℝ) ^ (-(95 : ℝ)) +
        2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ)) ≤
        C_KL / Real.log (N : ℝ) := by
      dsimp only [E_pt]
      have hone : (0 : ℝ) ≤ 1 / Real.log (N : ℝ) := div_nonneg zero_le_one hlog_pos.le
      calc (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 +
            2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (4 * (Real.log (d₂ / d₁)) ^ 2)) +
            2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
              (2 * (Real.log (d₂ / d₁) + 6) +
                192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ' + 1)) *
                  (Real.log (d₂ / d₁) + 6))) +
            2 * δ₁ ^ 2 * (2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) *
              (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ' ^ 2)) +
            4 * ((N : ℝ) / 2 * (K : ℝ) * |δ₁| *
                max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
                ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2) *
                (N : ℝ) ^ (-(95 : ℝ)) +
            2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (N : ℝ) ^ (-(95 : ℝ))
          ≤ C_t1 / Real.log (N : ℝ) + C_t2 / Real.log (N : ℝ) + C_t3 / Real.log (N : ℝ) +
              C_t4 / Real.log (N : ℝ) + C_tail / Real.log (N : ℝ) + 1 / Real.log (N : ℝ) := by
            linarith only [ht1, ht2, ht3, ht4, htail, hone]
        _ = C_KL / Real.log (N : ℝ) := by rw [hCKL]; ring
    exact hkl.trans h1
  let μ := goeCondBlockMeasure ha hN y
  have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy_ch
  let Φ := localShiftMap E₀ d₁ d₂ δ₁
  let q := localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd
  let f : (Fin K → ℝ) → ℝ := blockResProd ρ₀ N K k x η M E_sh
  let g : (Fin K → ℝ) → ℝ := blockResProd ρ₀ N K k x η M E₀
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_localShiftMap hd₁ hd δ₁ t).continuousAt
  have hf_cont : Continuous f :=
    (continuous_blockResProd ρ₀ N K k x hη.ne' hM.ne').comp
      (continuous_const.prodMk continuous_id)
  have hg_cont : Continuous g :=
    (continuous_blockResProd ρ₀ N K k x hη.ne' hM.ne').comp
      (continuous_const.prodMk continuous_id)
  have hf_bd : ∀ v, |f v| ≤ B_res := fun v ↦ by
    rw [hBres]; exact abs_blockResProd_le hρ₀.le hη.le hM N K k x E_sh v
  have hg_bd : ∀ v, |g v| ≤ B_res := fun v ↦ by
    rw [hBres]; exact abs_blockResProd_le hρ₀.le hη.le hM N K k x E₀ v
  have hBres_nn : 0 ≤ B_res := by rw [hBres]; positivity
  have hq_pos : ∀ v, 0 < q v := localShiftDensity_pos ha hN hy_ch hd₁ hd hsmall hL hR
  have hq_meas : Measurable q :=
    measurable_localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd hsmall
  have hq_one : ∫ v, q v ∂μ = 1 :=
    integral_localShiftDensity_eq_one ha hN hy_ch hd₁ hd hsmall hL hR
  have hq_bd : ∀ v, |q v| ≤ Real.exp
      ((N : ℝ) / 2 * (K : ℝ) * |δ₁| * max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
        ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2) :=
    fun v ↦ by
      have hlog := (abs_le.mp (abs_log_localShiftDensity_le ha hN hy_ch hd₁ hd hsmall hL hR v)).2
      rw [abs_of_pos (hq_pos v), ← Real.exp_log (hq_pos v)]
      exact Real.exp_le_exp.mpr hlog
  have hq_int : Integrable q μ :=
    Integrable.of_bound hq_meas.aestronglyMeasurable _ (ae_of_all _ hq_bd)
  have hkl_int : Integrable (fun v ↦ q v * Real.log (q v)) μ := by
    let C_d := (N : ℝ) / 2 * (K : ℝ) * |δ₁| *
      max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
      ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2
    refine Integrable.of_bound
      ((hq_meas.mul hq_meas.log).aestronglyMeasurable) (Real.exp C_d * C_d)
      (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hq_bd v) (abs_log_localShiftDensity_le ha hN hy_ch hd₁ hd hsmall hL hR v)
      (abs_nonneg _) (Real.exp_pos _).le
  have hf_int : Integrable f μ := Integrable.of_bound hf_cont.aestronglyMeasurable B_res
    (ae_of_all _ hf_bd)
  have hf_sq_int : Integrable (fun v ↦ f v ^ 2) μ :=
    Integrable.of_bound (hf_cont.pow 2).aestronglyMeasurable (B_res ^ 2)
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        exact sq_le_sq' (abs_le.mp (hf_bd v)).1 (abs_le.mp (hf_bd v)).2)
  have hfq_int : Integrable (fun v ↦ f v * q v) μ :=
    Integrable.of_bound (hf_cont.measurable.mul hq_meas).aestronglyMeasurable _
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bd v) (hq_bd v) (abs_nonneg _) hBres_nn)
  have hfq_sq_int : Integrable (fun v ↦ f v ^ 2 * q v) μ :=
    Integrable.of_bound ((hf_cont.measurable.pow_const 2).mul hq_meas).aestronglyMeasurable _
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_sq]
        exact mul_le_mul (sq_le_sq' (abs_le.mp (hf_bd v)).1 (abs_le.mp (hf_bd v)).2) (hq_bd v)
          (abs_nonneg _) (sq_nonneg _))
  have hpinsker := abs_integral_mul_sub_integral_le_l2_pinsker hq_pos hq_int hq_one hkl_int
    hf_sq_int hfq_sq_int hf_int hfq_int
  have hfq_eq : ∫ v, f v * q v ∂μ = ∫ u, f (blockDiagMap Φ u) ∂μ :=
    integral_mul_localShiftDensity_eq ha hN hy_ch hd₁ hd hsmall hL hR hf_cont.measurable
      hBres_nn hf_bd
  have h23 : (2 / 3 : ℝ) * ∫ v, f v ^ 2 * q v ∂μ + (4 / 3 : ℝ) * ∫ v, f v ^ 2 ∂μ ≤
      2 * B_res ^ 2 := by
    have hi1 : ∫ v, f v ^ 2 * q v ∂μ ≤ B_res ^ 2 := by
      have h1 : ∫ v, f v ^ 2 * q v ∂μ ≤ ∫ v, B_res ^ 2 * q v ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun v ↦ mul_nonneg (sq_nonneg _) (hq_pos v).le)
          (hq_int.const_mul _) (ae_of_all _ fun v ↦ mul_le_mul_of_nonneg_right
            (sq_le_sq' (abs_le.mp (hf_bd v)).1 (abs_le.mp (hf_bd v)).2)
            (hq_pos v).le)
      rwa [integral_const_mul, hq_one, mul_one] at h1
    have hi2 : ∫ v, f v ^ 2 ∂μ ≤ B_res ^ 2 := by
      have h1 : ∫ v, f v ^ 2 ∂μ ≤ ∫ _v, B_res ^ 2 ∂μ :=
        integral_mono hf_sq_int (integrable_const _) fun v ↦
          sq_le_sq' (abs_le.mp (hf_bd v)).1 (abs_le.mp (hf_bd v)).2
      simpa using h1
    linarith
  have hsqrt_f : Real.sqrt ((2 / 3 : ℝ) * ∫ v, f v ^ 2 * q v ∂μ +
      (4 / 3 : ℝ) * ∫ v, f v ^ 2 ∂μ) ≤ Real.sqrt 2 * B_res := by
    calc Real.sqrt _ ≤ Real.sqrt (2 * B_res ^ 2) := Real.sqrt_le_sqrt h23
      _ = Real.sqrt 2 * Real.sqrt (B_res ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * B_res := by rw [Real.sqrt_sq hBres_nn]
  have hsqrt_kl : Real.sqrt (∫ v, q v * Real.log (q v) ∂μ) ≤
      Real.sqrt C_KL / Real.sqrt (Real.log (N : ℝ)) := by
    calc Real.sqrt _ ≤ Real.sqrt (C_KL / Real.log (N : ℝ)) := Real.sqrt_le_sqrt hkl_le
      _ = Real.sqrt C_KL / Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_div hCKL_pos.le _
  have hkl_diff : |∫ u, f (blockDiagMap Φ u) ∂μ - ∫ v, f v ∂μ| ≤
      Real.sqrt 2 * B_res * Real.sqrt C_KL / Real.sqrt (Real.log (N : ℝ)) := by
    rw [← hfq_eq]
    calc |∫ v, f v * q v ∂μ - ∫ v, f v ∂μ|
        ≤ Real.sqrt
              ((2 / 3 : ℝ) * ∫ v, f v ^ 2 * q v ∂μ + (4 / 3 : ℝ) * ∫ v, f v ^ 2 ∂μ) *
            Real.sqrt (∫ v, q v * Real.log (q v) ∂μ) := hpinsker
      _ ≤ (Real.sqrt 2 * B_res) * (Real.sqrt C_KL / Real.sqrt (Real.log (N : ℝ))) :=
            mul_le_mul hsqrt_f hsqrt_kl (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hres_diff : |∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, g u ∂μ| ≤
      (C_res + 2 * B_res) / Real.sqrt (Real.log (N : ℝ)) :=
    localShift_core_res_diff hκ' hτ_pos hρ₀ hη hM hC₀ hC₁ hcm_pos hcm hCres hBres
      ha hN hN46 hN1 hN_pos ha_lo haK_hi hlog_pos hN_m1' hj₀ hE_sh hy_ch
      hd₁ hd hΔ hd1N hscale_res hp_ge
  have htri_main : |∫ u, f u ∂μ - ∫ u, g u ∂μ| ≤
      |∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, f u ∂μ| +
        |∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, g u ∂μ| := by
    have heq : (∫ u, f u ∂μ - ∫ u, g u ∂μ) =
        -(∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, f u ∂μ) +
          (∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, g u ∂μ) := by ring
    rw [heq]
    calc |-(∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, f u ∂μ) +
          (∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, g u ∂μ)|
        ≤ |-(∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, f u ∂μ)| +
            |∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, g u ∂μ| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  calc |∫ u, f u ∂μ - ∫ u, g u ∂μ|
      ≤ |∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, f u ∂μ| +
          |∫ u, f (blockDiagMap Φ u) ∂μ - ∫ u, g u ∂μ| := htri_main
    _ ≤ Real.sqrt 2 * B_res * Real.sqrt C_KL / Real.sqrt (Real.log (N : ℝ)) +
          (C_res + 2 * B_res) / Real.sqrt (Real.log (N : ℝ)) := add_le_add hkl_diff hres_diff
    _ ≤ C_loc / Real.sqrt (Real.log (N : ℝ)) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [hCloc]; linarith

/-- **Uniform local energy shift invariance (`Step C1`)**:
for any energy `E₀` with `c_ρ ≤ stdSemicircleDensity E₀`, any `y ∈ extRigidEvent N a K τ`
on a centered bulk block `[a, a + K)`, and any shifted energy `E_sh` with
`|E_sh - E₀| ≤ C₁ / N`, the conditional GOE block expectations at `E_sh` and `E₀` differ by
`O(1 / √(log N))`, with `(N₀, C_loc)` depending only on
`(κ', τ, k, c_ρ, R, η, M, C₀, C₁)`. -/
theorem exists_N0_goeCondBlock_localShift_uniform_sub_le {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100)
    {k : ℕ} (hk : 1 ≤ k)
    {c_ρ R η M C₀ C₁ : ℝ} (hc_ρ : 0 < c_ρ) (hR : 0 < R) (hη : 0 < η)
    (hM : 0 < M) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ (N₀ : ℕ) (C_loc : ℝ), 3 ≤ N₀ ∧ 0 < C_loc ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ {E₀ : ℝ}, c_ρ ≤ stdSemicircleDensity E₀ →
        ∀ (j₀ : Fin K), K / 4 ≤ j₀.val → j₀.val + K / 4 < K →
        |classicalIncLoc N (blockIdx (le_of_lt hN) j₀) - E₀| ≤ C₀ / (N : ℝ) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {E_sh : ℝ}, |E_sh - E₀| ≤ C₁ / (N : ℝ) →
        ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
        |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η M E_sh u
            ∂(goeCondBlockMeasure ha hN y)) -
         (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η M E₀ u
            ∂(goeCondBlockMeasure ha hN y))| ≤
          C_loc / Real.sqrt (Real.log (N : ℝ)) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  set C_B : ℝ := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  have hCB_pos : 0 < C_B := by positivity
  obtain ⟨C_wall, hCw_pos, hCw_bd⟩ := exists_bound_abs_wallExpDeriv
  set c_m : ℝ := 3 * Real.sqrt κ' / (8 * Real.pi)
  have hcm_pos : 0 < c_m := by positivity
  obtain ⟨N_small, _, hN_small⟩ := exists_nat_rpow_neg_le_step
    (α := -(1 / 6 : ℝ)) (by norm_num) (90 * C₁) 1 (mul_nonneg (by norm_num) hC₁) zero_lt_one
  obtain ⟨N_sc, _, hN_sc⟩ := exists_nat_rpow_neg_le_step
    (α := -(19 / 150 : ℝ)) (by norm_num) (960 * C_B) 1 (by positivity) zero_lt_one
  obtain ⟨N_lin, _, hN_lin⟩ := exists_nat_rpow_neg_le_step
    (α := -(1 / 6 : ℝ)) (by norm_num) (8 * (C₁ + R / c_ρ + C₀ + 2)) 1
    (by positivity) zero_lt_one
  obtain ⟨N_m1, _, hN_m1⟩ := exists_nat_rpow_neg_le_step
    (α := -(1 / 6 : ℝ)) (by norm_num) (2 / c_m) 1 (by positivity) zero_lt_one
  obtain ⟨N_k16, _, hN_k16⟩ := exists_nat_rpow_neg_le_step
    (α := -(1 / 4 : ℝ)) (by norm_num) 32 1 (by norm_num) zero_lt_one
  obtain ⟨N_kap, _, hN_kap⟩ := exists_nat_rpow_neg_le_step
    (α := -(1 : ℝ)) (by norm_num) 12 κ' (by norm_num) hκ'_pos
  obtain ⟨N_del, _, hN_del⟩ := exists_nat_rpow_neg_le_step
    (α := -(21 / 100 : ℝ)) (by norm_num) (280 * C_B) (1 / 32) (by positivity) (by norm_num)
  obtain ⟨N_delk, _, hN_delk⟩ := exists_nat_rpow_neg_le_step
    (α := -(24 / 25 : ℝ)) (by norm_num) (280 * C_B) (κ' / 2) (by positivity) (by positivity)
  obtain ⟨N_int1, _, hN_int1⟩ := exists_nat_rpow_neg_le_step
    (α := -(1 / 20 : ℝ)) (by norm_num) 1 (1 / 64) (by norm_num) (by norm_num)
  obtain ⟨N_int2, _, hN_int2⟩ := exists_nat_rpow_neg_le_step
    (α := -(21 / 100 : ℝ)) (by norm_num) (240 * C_B) (1 / 64) (by positivity) (by norm_num)
  obtain ⟨N_int3, _, hN_int3⟩ := exists_nat_rpow_neg_le_step
    (α := -(1 / 4 : ℝ)) (by norm_num) C₀ (1 / 64) hC₀ (by norm_num)
  obtain ⟨N_rig, hN_rig⟩ := uniform_condBlock_rigidity hκ' hτ_pos hτ_le
  obtain ⟨N_4t, _, hN_4t⟩ := exists_nat_rpow_neg_le_step
    (α := -(4 / 25 : ℝ)) (by norm_num) (240 * C_B) 1 (by positivity) zero_lt_one
  obtain ⟨N_br1, _, hN_br1⟩ := exists_nat_rpow_neg_le_step
    (α := -(24 / 25 : ℝ)) (by norm_num) C_B 1 (by positivity) zero_lt_one
  set K_pair : ℝ := 2 + 192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ' + 1))
  set C_t1 : ℝ := 2 * C₁ ^ 2
  set C_t2 : ℝ := 4050 * C₁ ^ 2
  set C_t3 : ℝ := 113400 * C₁ ^ 2 * K_pair
  set C_t4 : ℝ := 80 * C₁ ^ 2 * (3 + C₀) * (32 + 4 / κ' ^ 2)
  set C_tail : ℝ := 4 * (3 / 2 * C₁ + 3 * Real.log 2) + C₁ * C_wall / (3 * C_B)
  set C_KL : ℝ := C_t1 + C_t2 + C_t3 + C_t4 + C_tail + 1
  have hCKL_pos : 0 < C_KL := by positivity
  set C_res : ℝ := (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * (C₁ / c_m)
  set B_res : ℝ := ((4 / 3 : ℝ) * M) ^ k
  set C_loc : ℝ := (C_res + 2 * B_res) + Real.sqrt 2 * B_res * Real.sqrt C_KL + 1
  have hCloc_pos : 0 < C_loc := by positivity
  let N_1 : ℕ := max 46656 (max N_small (max N_sc (max N_lin (max N_m1 N_k16))))
  let N_2 : ℕ := max N_kap (max N_del (max N_delk (max N_int1 (max N_int2 N_int3))))
  let N_3 : ℕ := max N_rig (max N_4t N_br1)
  refine ⟨max N_1 (max N_2 N_3), C_loc, ?_, hCloc_pos, ?_⟩
  · have : 46656 ≤ max N_1 (max N_2 N_3) := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  intro N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi E₀ hcρ_le j₀ hj₀_lo hj₀_hi hj₀
    x hx E_sh hE_sh y hy
  set ρ₀ : ℝ := stdSemicircleDensity E₀
  have hρ₀ : 0 < ρ₀ := lt_of_lt_of_le hc_ρ hcρ_le
  have hN_1 : N_1 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_2 : N_2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_3 : N_3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge
  have hN46 : 46656 ≤ N := (le_max_left _ _).trans hN_1
  have hN3 : 3 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_small' := hN_small N ((le_max_left _ _).trans ((le_max_right _ _).trans hN_1))
  have hN_sc' := hN_sc N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN_1)))
  have hN_lin' := hN_lin N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN_1))))
  have hN_m1' := hN_m1 N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_1)))))
  have hN_k16' := hN_k16 N ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_1)))))
  have hN_kap' := hN_kap N ((le_max_left _ _).trans hN_2)
  have hN_del' := hN_del N ((le_max_left _ _).trans ((le_max_right _ _).trans hN_2))
  have hN_delk' := hN_delk N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN_2)))
  have hN_int1' := hN_int1 N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN_2))))
  have hN_int2' := hN_int2 N ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_2)))))
  have hN_int3' := hN_int3 N ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_2)))))
  have hN_rig' := (le_max_left _ _).trans hN_3
  have hN_4t' := hN_4t N ((le_max_left _ _).trans ((le_max_right _ _).trans hN_3))
  have hN_br1' := hN_br1 N ((le_max_right _ _).trans ((le_max_right _ _).trans hN_3))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hK16 : 16 ≤ K := by
    have h1 : (32 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : (N : ℝ) ^ (-(1 / 4 : ℝ)) = ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
        Real.rpow_neg hN_pos.le (1 / 4 : ℝ)
      rw [hpow, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)] at hN_k16'
      linarith
    have h2 : (16 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast h2
  have hK8_ge : (K : ℝ) / 16 ≤ ((K / 8 : ℕ) : ℝ) := by
    have : K ≤ 16 * (K / 8) := by omega
    have : (K : ℝ) ≤ 16 * ((K / 8 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hK8_lo : (1 / 32 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ ((K / 8 : ℕ) : ℝ) := by linarith
  have hκN : 12 ≤ κ' * (N : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hN_pos] at hN_kap'
    linarith
  set d₁ : ℝ := (N : ℝ) ^ (-(5 / 6 : ℝ))
  set d₂ : ℝ := (N : ℝ) ^ (-(4 / 5 : ℝ))
  set Δ₀ : ℝ := 6 * bulkRigidityScale N κ' τ
  set δ₁ : ℝ := E_sh - E₀
  have hd₁ : 0 < d₁ := Real.rpow_pos_of_pos hN_pos _
  have hd₂ : 0 < d₂ := Real.rpow_pos_of_pos hN_pos _
  have hN1lt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hd : d₁ < d₂ := Real.rpow_lt_rpow_of_exponent_lt hN1lt (by norm_num)
  have hΔ : 0 < Δ₀ := by dsimp only [Δ₀]; rw [bulkRigidityScale_def]; positivity
  have hd2_d1_eq : d₂ / d₁ = (N : ℝ) ^ (1 / 30 : ℝ) := by
    dsimp only [d₁, d₂]
    rw [← Real.rpow_sub hN_pos]
    congr 1; norm_num
  have hlog_ratio : Real.log (d₂ / d₁) = (1 / 30 : ℝ) * Real.log (N : ℝ) := by
    rw [hd2_d1_eq, Real.log_rpow hN_pos]
  have hlog_ratio_ge : (1 / 30 : ℝ) ≤ Real.log (d₂ / d₁) := by rw [hlog_ratio]; linarith
  have hd1N : d₁ * (N : ℝ) = (N : ℝ) ^ (1 / 6 : ℝ) := by
    dsimp only [d₁]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hd1N_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
  have hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁ := by
    have h1 : 90 * C₁ ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      have hp : (N : ℝ) ^ (-(1 / 6 : ℝ)) = ((N : ℝ) ^ (1 / 6 : ℝ))⁻¹ :=
        Real.rpow_neg hN_pos.le (1 / 6 : ℝ)
      rw [hp, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)] at hN_small'
      linarith only [hN_small']
    have h2 : 3 * |δ₁| ≤ 3 * (C₁ / (N : ℝ)) := by linarith only [hE_sh]
    calc 3 * |δ₁| ≤ 3 * (C₁ / (N : ℝ)) := h2
      _ = (90 * C₁) / (30 * (N : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (1 / 6 : ℝ) / (30 * (N : ℝ)) := by gcongr
      _ = (1 / 30 : ℝ) * d₁ := by rw [← hd1N]; field_simp [hN_pos.ne']
      _ ≤ Real.log (d₂ / d₁) * d₁ := mul_le_mul_of_nonneg_right hlog_ratio_ge hd₁.le
  have hbr_eq : bulkRigidityScale N κ' τ = C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    rw [bulkRigidityScale_def]
  have hΔN : Δ₀ * (N : ℝ) = 6 * C_B * (N : ℝ) ^ (4 * τ) := by
    dsimp only [Δ₀]
    rw [hbr_eq]
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) = (N : ℝ) ^ (4 * τ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc 6 * (C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) * (N : ℝ)
        = 6 * C_B * ((N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ)) := by ring
      _ = 6 * C_B * (N : ℝ) ^ (4 * τ) := by rw [hpow]
  have hΔN_le : Δ₀ * (N : ℝ) ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
    have hexp : 4 * τ ≤ (1 / 6 : ℝ) - (19 / 150 : ℝ) := by linarith [hτ_le]
    have hpow : (N : ℝ) ^ (4 * τ) ≤
        (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (-(19 / 150 : ℝ)) := by
      calc (N : ℝ) ^ (4 * τ) ≤ (N : ℝ) ^ ((1 / 6 : ℝ) + -(19 / 150 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hN1R hexp
        _ = _ := Real.rpow_add hN_pos _ _
    calc Δ₀ * (N : ℝ) = 6 * C_B * (N : ℝ) ^ (4 * τ) := hΔN
      _ ≤ 6 * C_B * ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (-(19 / 150 : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (960 * C_B * (N : ℝ) ^ (-(19 / 150 : ℝ))) *
            ((1 / 160 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ ≤ 1 * ((1 / 160 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_sc' (by positivity)
      _ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by nlinarith only [hd1N_ge1]
  have hlin_le : (C₁ + R / ρ₀ + C₀ + 2) ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
    have hp : (N : ℝ) ^ (-(1 / 6 : ℝ)) = ((N : ℝ) ^ (1 / 6 : ℝ))⁻¹ :=
      Real.rpow_neg hN_pos.le (1 / 6 : ℝ)
    rw [hp, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)] at hN_lin'
    have hR_le : R / ρ₀ ≤ R / c_ρ := div_le_div_of_nonneg_left hR.le hc_ρ hcρ_le
    linarith only [hN_lin', hR_le]
  have hscale_rig : 4 * ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 2) ≤ d₁ * (N : ℝ) := by
    have h1 : (Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 2 = Δ₀ * (N : ℝ) + C₀ + 2 := by
      field_simp [hN_pos.ne']
    rw [h1, hd1N]
    have hRρ : 0 ≤ R / ρ₀ := div_nonneg hR.le hρ₀.le
    linarith only [hΔN_le, hlin_le, hC₁, hRρ]
  have hscale_res : ∀ r : Fin k,
      4 * (|E_sh - E₀| + |x r| / ((N : ℝ) * ρ₀) + Δ₀ + C₀ / (N : ℝ)) ≤ d₁ :=
    fun r ↦ by
    have hxr : |x r| / ((N : ℝ) * ρ₀) * (N : ℝ) ≤ R / ρ₀ := by
      calc |x r| / ((N : ℝ) * ρ₀) * (N : ℝ) = |x r| / ρ₀ := by
            field_simp [hN_pos.ne', hρ₀.ne']
        _ ≤ R / ρ₀ := div_le_div_of_nonneg_right (hx r) hρ₀.le
    have hE : |E_sh - E₀| * (N : ℝ) ≤ C₁ := by
      calc |E_sh - E₀| * (N : ℝ) ≤ (C₁ / (N : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hE_sh hN_pos.le
        _ = C₁ := by field_simp [hN_pos.ne']
    have hC0 : C₀ / (N : ℝ) * (N : ℝ) = C₀ := by field_simp [hN_pos.ne']
    have hmul :
        4 * (|E_sh - E₀| + |x r| / ((N : ℝ) * ρ₀) + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) =
        4 * (|E_sh - E₀| * (N : ℝ) + |x r| / ((N : ℝ) * ρ₀) * (N : ℝ) +
          Δ₀ * (N : ℝ) + C₀ / (N : ℝ) * (N : ℝ)) := by ring
    have hbdN :
        4 * (|E_sh - E₀| + |x r| / ((N : ℝ) * ρ₀) + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) ≤
        d₁ * (N : ℝ) := by
      rw [hd1N, hmul, hC0]
      linarith only [hE, hxr, hΔN_le, hlin_le]
    exact le_of_mul_le_mul_right hbdN hN_pos
  have hΔ_small :
      Δ₀ + bulkRigidityScale N κ' τ ≤ min (((K / 8 : ℕ) : ℝ) / (N : ℝ)) (κ' / 2) := by
    have hsum7 :
        Δ₀ + bulkRigidityScale N κ' τ ≤ 280 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      dsimp only [Δ₀]; rw [hbr_eq]
      have : 0 ≤ C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by positivity
      linarith
    refine le_min ?_ ?_
    · have hexp : -(1 : ℝ) + 4 * τ ≤ -(3 / 4 : ℝ) - (21 / 100 : ℝ) := by linarith [hτ_le]
      have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
          (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(21 / 100 : ℝ)) := by
        calc (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
            ≤ (N : ℝ) ^ (-(3 / 4 : ℝ) + -(21 / 100 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hN1R hexp
          _ = _ := Real.rpow_add hN_pos _ _
      have hrp : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos]; congr 1; norm_num
      calc Δ₀ + bulkRigidityScale N κ' τ
          ≤ 280 * C_B * ((N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(21 / 100 : ℝ))) :=
            hsum7.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = (280 * C_B * (N : ℝ) ^ (-(21 / 100 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
        _ ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_del' (by positivity)
        _ = (1 / 32 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) := by rw [← hrp]; ring
        _ ≤ ((K / 8 : ℕ) : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hK8_lo hN_pos.le
    · have hexp : -(1 : ℝ) + 4 * τ ≤ -(24 / 25 : ℝ) := by linarith [hτ_le]
      calc Δ₀ + bulkRigidityScale N κ' τ
          ≤ 280 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := hsum7
        _ ≤ 280 * C_B * (N : ℝ) ^ (-(24 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1R hexp) (by positivity)
        _ ≤ κ' / 2 := hN_delk'
  have hsep_small :
      d₂ + Δ₀ + C₀ / (N : ℝ) ≤ (3 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hd2_le : d₂ ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      dsimp only [d₂]
      have hpow : (N : ℝ) ^ (-(4 / 5 : ℝ)) =
          (N : ℝ) ^ (-(1 / 20 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [hpow]
      calc (N : ℝ) ^ (-(1 / 20 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ))
          = (1 * (N : ℝ) ^ (-(1 / 20 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [one_mul]
        _ ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_int1' (by positivity)
    have hΔ_le : Δ₀ ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hexp : -(1 : ℝ) + 4 * τ ≤ -(3 / 4 : ℝ) - (21 / 100 : ℝ) := by linarith [hτ_le]
      have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
          (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(21 / 100 : ℝ)) := by
        calc (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
            ≤ (N : ℝ) ^ (-(3 / 4 : ℝ) + -(21 / 100 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hN1R hexp
          _ = _ := Real.rpow_add hN_pos _ _
      have h6 : Δ₀ ≤ 240 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
        dsimp only [Δ₀]; rw [hbr_eq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hCB_pos.le) (by positivity)
      calc Δ₀ ≤ 240 * C_B * ((N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(21 / 100 : ℝ))) :=
            h6.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = (240 * C_B * (N : ℝ) ^ (-(21 / 100 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
        _ ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_int2' (by positivity)
    have hC0_le : C₀ / (N : ℝ) ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hpow : (N : ℝ) ^ (-(1 : ℝ)) =
          (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      calc C₀ / (N : ℝ) = C₀ * (N : ℝ) ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]
        _ = (C₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [hpow]; ring
        _ ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_int3' (by positivity)
    calc d₂ + Δ₀ + C₀ / (N : ℝ)
        ≤ (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
            (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
            (1 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          add_le_add (add_le_add hd2_le hΔ_le) hC0_le
      _ = (3 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
  have haK := le_of_lt hN
  have hj_int : ∀ {u : Fin K → ℝ}, u ∈ rigidBlockBox N a K haK Δ₀ →
      ∀ j : Fin K, |u j - E₀| < d₂ → K / 8 ≤ j.val ∧ j.val + K / 8 < K := by
    intro u hu j hj
    have hu_j : |u j - classicalIncLoc N (blockIdx haK j)| < Δ₀ :=
      (rigidBlockBox_def N a K haK Δ₀ ▸ hu) j
    have htri : |classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)| ≤
        |u j - E₀| + |u j - classicalIncLoc N (blockIdx haK j)| +
          |classicalIncLoc N (blockIdx haK j₀) - E₀| := by
      have heq : classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀) =
          (u j - E₀) - (u j - classicalIncLoc N (blockIdx haK j)) -
            (classicalIncLoc N (blockIdx haK j₀) - E₀) := by ring
      rw [heq]
      have h1 := abs_sub ((u j - E₀) - (u j - classicalIncLoc N (blockIdx haK j)))
        (classicalIncLoc N (blockIdx haK j₀) - E₀)
      have h2 := abs_sub (u j - E₀) (u j - classicalIncLoc N (blockIdx haK j))
      linarith only [h1, h2]
    have hlt_sep : |classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀)| <
        (3 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
      (add_lt_add_of_lt_of_le (add_lt_add hj hu_j) hj₀).trans_le' htri |>.trans_le hsep_small
    have hdist_ge : (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        Real.pi * ((K / 8 : ℕ) : ℝ) / (N : ℝ) := by
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have hrp : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos]; congr 1; norm_num
      calc (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
          = 3 * ((1 / 32 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by rw [← hrp]; ring
        _ ≤ Real.pi * ((K / 8 : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hpi hK8_lo (by positivity) (by positivity))
              hN_pos.le
    have hpos34 : (0 : ℝ) < (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
    constructor
    · by_contra hnot
      push Not at hnot
      have hj_le : j ≤ j₀ := by rw [Fin.le_def]; omega
      have hle' : blockIdx haK j ≤ blockIdx haK j₀ := by
        rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hj_le a
      have hsub := classicalIncLoc_sub_ge hN1 hle'
      have hK8 : K / 8 ≤ (blockIdx haK j₀).val - (blockIdx haK j).val := by
        simp only [blockIdx_def]; omega
      have h1 : Real.pi * ((K / 8 : ℕ) : ℝ) / (N : ℝ) ≤
          classicalIncLoc N (blockIdx haK j₀) - classicalIncLoc N (blockIdx haK j) := by
        have hc : ((K / 8 : ℕ) : ℝ) ≤
            (((blockIdx haK j₀).val - (blockIdx haK j).val : ℕ) : ℝ) := by
          exact_mod_cast hK8
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc Real.pi_pos.le)
          hN_pos.le).trans hsub
      rw [abs_sub_comm] at hlt_sep
      have h2 := h1.trans (le_abs_self _)
      have h3 : (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) <
          (3 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := (hdist_ge.trans h2).trans_lt hlt_sep
      linarith only [h3, hpos34]
    · by_contra hnot
      push Not at hnot
      have hj_le : j₀ ≤ j := by rw [Fin.le_def]; omega
      have hle' : blockIdx haK j₀ ≤ blockIdx haK j := by
        rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hj_le a
      have hsub := classicalIncLoc_sub_ge hN1 hle'
      have hK8 : K / 8 ≤ (blockIdx haK j).val - (blockIdx haK j₀).val := by
        simp only [blockIdx_def]; omega
      have h1 : Real.pi * ((K / 8 : ℕ) : ℝ) / (N : ℝ) ≤
          classicalIncLoc N (blockIdx haK j) - classicalIncLoc N (blockIdx haK j₀) := by
        have hc : ((K / 8 : ℕ) : ℝ) ≤
            (((blockIdx haK j).val - (blockIdx haK j₀).val : ℕ) : ℝ) := by
          exact_mod_cast hK8
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc Real.pi_pos.le)
          hN_pos.le).trans hsub
      have h2 := h1.trans (le_abs_self _)
      have h3 : (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) <
          (3 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := (hdist_ge.trans h2).trans_lt hlt_sep
      linarith only [h3, hpos34]
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy).1
  have hy_bd : ∀ r : BlockExt N a K,
      |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1 :=
    (extRigidEvent_def N a K τ ▸ hy).2
  have hyL_bd : |y (blockLeftIdx ha hN) - classicalIncLoc N (blockLeftIdx ha hN).1| ≤
      bulkRigidityScale N κ' τ := by
    refine (hy_bd _).trans (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos ?_ ?_)
    · rw [blockLeftIdx_def]
      have h1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by rw [Nat.cast_sub ha, Nat.cast_one]; ring
      change (κ' / 2) * (N : ℝ) ≤ ((a - 1 : ℕ) : ℝ) + 1
      rw [h1]
      linarith only [ha_lo, hκN]
    · rw [blockLeftIdx_def]
      have h1 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by rw [Nat.cast_sub ha, Nat.cast_one]; ring
      change ((a - 1 : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
      rw [h1]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hkap : (1 - κ') * (N : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ'.1]) hN_pos.le
      have ha_add : (a : ℝ) + (K : ℝ) = ((a + K : ℕ) : ℝ) := (Nat.cast_add a K).symm
      linarith only [haK_hi, hK_nn, hkap, ha_add]
  have hyR_bd : |y (blockRightIdx hN) - classicalIncLoc N (blockRightIdx hN).1| ≤
      bulkRigidityScale N κ' τ := by
    refine (hy_bd _).trans (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos ?_ ?_)
    · rw [blockRightIdx_def]
      change (κ' / 2) * (N : ℝ) ≤ ((a + K : ℕ) : ℝ) + 1
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have ha_add : (a : ℝ) + (K : ℝ) = ((a + K : ℕ) : ℝ) := (Nat.cast_add a K).symm
      have hkap : (κ' / 2) * (N : ℝ) ≤ κ' * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ'.1]) hN_pos.le
      linarith only [ha_lo, hK_nn, ha_add, hkap]
    · rw [blockRightIdx_def]
      change ((a + K : ℕ) : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
      have h2 : (1 : ℝ) ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN]
      have hmul : (1 - κ' / 2) * (N : ℝ) =
          (1 - κ') * (N : ℝ) + (κ' / 2) * (N : ℝ) := by ring
      linarith only [haK_hi, h2, hmul]
  have hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂ := by
    have hle : (blockLeftIdx ha hN).1 ≤ blockIdx haK j₀ := by
      rw [Fin.le_def, blockLeftIdx_def, blockIdx_def]; dsimp; omega
    have hsub := classicalIncLoc_sub_ge hN1 hle
    have hK8 : K / 8 ≤ (blockIdx haK j₀).val - (blockLeftIdx ha hN).1.val := by
      rw [blockLeftIdx_def, blockIdx_def]; dsimp; omega
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hrp : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hN_pos]; congr 1; norm_num
    have hgap : (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        classicalIncLoc N (blockIdx haK j₀) - classicalIncLoc N (blockLeftIdx ha hN).1 := by
      calc (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
          = 3 * ((1 / 32 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by rw [← hrp]; ring
        _ ≤ Real.pi * ((K / 8 : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hpi hK8_lo (by positivity) (by positivity))
              hN_pos.le
        _ ≤ Real.pi *
              (((blockIdx haK j₀).val - (blockLeftIdx ha hN).1.val : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hK8) Real.pi_pos.le) hN_pos.le
        _ ≤ _ := hsub
    have hbr_le_Δ : bulkRigidityScale N κ' τ ≤ Δ₀ := by
      dsimp only [Δ₀]; have : 0 ≤ bulkRigidityScale N κ' τ := by rw [hbr_eq]; positivity
      linarith only [this]
    have hlow : (3 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have : 0 ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
      linarith only [this]
    linarith only [abs_le.mp hyL_bd, abs_le.mp hj₀, hsep_small, hgap, hbr_le_Δ, hlow]
  have hR : E₀ + d₂ ≤ y (blockRightIdx hN) := by
    have hle : blockIdx haK j₀ ≤ (blockRightIdx hN).1 := by
      rw [Fin.le_def, blockRightIdx_def, blockIdx_def]; dsimp; omega
    have hsub := classicalIncLoc_sub_ge hN1 hle
    have hK8 : K / 8 ≤ (blockRightIdx hN).1.val - (blockIdx haK j₀).val := by
      rw [blockRightIdx_def, blockIdx_def]; dsimp; omega
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hrp : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hN_pos]; congr 1; norm_num
    have hgap : (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N (blockIdx haK j₀) := by
      calc (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
          = 3 * ((1 / 32 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by rw [← hrp]; ring
        _ ≤ Real.pi * ((K / 8 : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul hpi hK8_lo (by positivity) (by positivity))
              hN_pos.le
        _ ≤ Real.pi *
              (((blockRightIdx hN).1.val - (blockIdx haK j₀).val : ℕ) : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hK8) Real.pi_pos.le) hN_pos.le
        _ ≤ _ := hsub
    have hbr_le_Δ : bulkRigidityScale N κ' τ ≤ Δ₀ := by
      dsimp only [Δ₀]; have : 0 ≤ bulkRigidityScale N κ' τ := by rw [hbr_eq]; positivity
      linarith only [this]
    have hlow : (3 / 64 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        (3 / 32 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have : 0 ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
      linarith only [this]
    linarith only [abs_le.mp hyR_bd, abs_le.mp hj₀, hsep_small, hgap, hbr_le_Δ, hlow]
  have hd2N : d₂ * (N : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ) := by
    dsimp only [d₂]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  exact goeCondBlock_localShift_core hκ' hτ_pos hτ_le hρ₀ hη hM hC₀ hC₁
    hCB_pos hCw_pos hCw_bd hcm_pos rfl hCKL_pos rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ha hN hN46 hN3 hN1 hN_pos hN1R ha_lo haK_hi hK_lo hK_hi hK16 hκN hlog_ge1 hlog_pos
    hN_m1' hN_4t' hN_br1' hj₀ hE_sh hy
    (fun u hu ↦ hN_rig N a K ha hN hN_rig' ha_lo (by exact_mod_cast haK_hi) hK_hi u hu)
    hd₁ hd hΔ hlog_ratio hd1N hd2N rfl hbr_eq hΔN hsmall hscale_rig hscale_res
    hΔ_small hsep_small hj_int hy_ch hyL_bd hyR_bd hL hR

/-- **Local energy shift invariance (`Step C1`)**:
for any `y ∈ extRigidEvent N a K τ` on a centered bulk block `[a, a + K)` and any shifted energy
`E_sh` with `|E_sh - E₀| ≤ C₁ / N`, the conditional GOE block expectations at `E_sh` and
`E₀` differ by `O(1 / √(log N))`. -/
theorem exists_N0_goeCondBlock_localShift_sub_le {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100)
    {k : ℕ} (hk : 1 ≤ k)
    {E₀ R η M C₀ C₁ : ℝ} (hE₀ : E₀ ∈ Ioo (-2 : ℝ) 2) (hR : 0 < R) (hη : 0 < η)
    (hM : 0 < M) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ (N₀ : ℕ) (C_loc : ℝ), 3 ≤ N₀ ∧ 0 < C_loc ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ (j₀ : Fin K), K / 4 ≤ j₀.val → j₀.val + K / 4 < K →
        |classicalIncLoc N (blockIdx (le_of_lt hN) j₀) - E₀| ≤ C₀ / (N : ℝ) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        ∀ {E_sh : ℝ}, |E_sh - E₀| ≤ C₁ / (N : ℝ) →
        ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
        |(∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η M E_sh u
            ∂(goeCondBlockMeasure ha hN y)) -
         (∫ u, blockResProd (stdSemicircleDensity E₀) N K k x η M E₀ u
            ∂(goeCondBlockMeasure ha hN y))| ≤
          C_loc / Real.sqrt (Real.log (N : ℝ)) := by
  obtain ⟨N₀, C_loc, hN₀, hC_loc, h⟩ :=
    exists_N0_goeCondBlock_localShift_uniform_sub_le hκ' hτ_pos hτ_le hk
      (stdSemicircleDensity_pos_iff.mpr hE₀) hR hη hM hC₀ hC₁
  exact ⟨N₀, C_loc, hN₀, hC_loc,
    fun N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi j₀ hj₀_lo hj₀_hi hj₀ x hx
        E_sh hE_sh y hy ↦
      h N a K ha hN hN_ge ha_lo haK_hi hK_lo hK_hi le_rfl
        j₀ hj₀_lo hj₀_hi hj₀ x hx hE_sh hy⟩

end ProbabilityTheory
