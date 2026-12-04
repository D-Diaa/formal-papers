module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalDiffSlaving
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Difference-System Weighted Hardy Contraction

This module establishes the exponentially weighted Hardy contraction for two crest-aligned
small-amplitude supercritical Dubreil--Jacotin height solutions $u_1, u_2$ at the same
near-critical speed $s$ with $P_1(0) = P_2(0) = 0$.

## Main declarations

- `WaterWave.critical_diff_contraction`: weighted Hardy contraction controlling all weighted $L^2$
  norms of $(A_d, P_d, E_{v,d}, E_{A,d}, E_{P,d}, A_{q,d})$ and the localized product energy by
  $A_d(0)^2$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

section DifferenceContraction

/-- Pure scalar closure of the coupled difference-system weighted integral inequalities. -/
private lemma contraction_linear_alg
    {ν m0Min μ ε Ad0 I_A I_P I_v I_EA I_EP I_Aq I_P' J C_diff K_lin K_sl K_V
      C_P' K_1 K_EA K_Aq K_tot K_J C_d : ℝ}
    (hν : 0 < ν) (hm0Min : 0 < m0Min) (hμ_pos : 0 < μ) (hμ_le1 : μ ≤ 1)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hCdiff : 0 < C_diff) (hKlin : 0 < K_lin) (hKsl : 0 < K_sl) (hKV : 0 < K_V)
    (hCP'_def : C_P' = 2 * K_lin ^ 2 + 24 * C_diff ^ 2)
    (hK1_def : K_1 = C_P' * (1 + 8 * K_sl))
    (hKEA_def : K_EA = 6 * C_diff ^ 2 * (1 + 4 * K_sl))
    (hKAq_def : K_Aq = (2 / m0Min ^ 2) * (2 * ν⁻¹ ^ 2 * K_1 + 2 * K_EA))
    (hKtot_def : K_tot = K_Aq + 4 * ν⁻¹ ^ 2 * K_1 + 2 * K_1)
    (hKJ_def : K_J = 2 * K_V * (2 + K_tot))
    (hCd_def : C_d = (4 / ν) * (K_J + 2 * ν⁻¹ ^ 2 * K_1 * (1 + K_J) +
      8 * K_sl * (1 + K_J) + 2 * K_EA * (1 + K_J) +
      24 * C_diff ^ 2 * (1 + 8 * K_sl) * (1 + K_J) + K_Aq * (1 + K_J)))
    (hIA_nn : 0 ≤ I_A) (hIP_nn : 0 ≤ I_P) (hIv_nn : 0 ≤ I_v)
    (hIP'_nn : 0 ≤ I_P') (hJ_nn : 0 ≤ J)
    (hε_sl : K_sl * ε ^ 2 ≤ 1 / 2)
    (hE_v : I_v ≤ 2 * K_sl * (μ ^ 2 * (I_A + I_P) + J) + K_sl * ε ^ 2 * I_v)
    (hE_EA : I_EA ≤ 6 * C_diff ^ 2 * (μ ^ 2 * (I_A + I_P) + J + ε ^ 2 * I_v))
    (hE_EP : I_EP ≤ 12 * C_diff ^ 2 * (μ ^ 2 * (I_A + I_P) + J + (μ ^ 2 + ε ^ 2) * I_v))
    (hE_P' : I_P' ≤ 2 * K_lin ^ 2 * μ ^ 2 * I_A + 2 * I_EP)
    (hE_P : I_P ≤ ν⁻¹ ^ 2 * I_P')
    (hE_Aq : I_Aq ≤ (2 / m0Min ^ 2) * (I_P + I_EA))
    (hE_J : J ≤ K_V * μ ^ 4 * (2 * I_A + I_Aq + 2 * I_P + I_P'))
    (hE_A : I_A ≤ (2 / ν) * Ad0 ^ 2 + 2 * ν⁻¹ ^ 2 * I_Aq)
    (hμ1 : K_1 * ν⁻¹ ^ 2 * μ ≤ 1 / 2)
    (hμ2 : K_V * K_tot * μ ≤ 1 / 2)
    (hμ3 : 2 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J) * μ ≤ 1 / 2) :
    I_A ≤ (4 / ν) * Ad0 ^ 2 ∧
    I_P ≤ C_d * μ ^ 2 * Ad0 ^ 2 ∧
    I_v ≤ C_d * μ ^ 2 * Ad0 ^ 2 ∧
    I_EA ≤ C_d * μ ^ 2 * Ad0 ^ 2 ∧
    I_EP ≤ C_d * μ ^ 2 * Ad0 ^ 2 ∧
    I_Aq ≤ C_d * μ ^ 2 * Ad0 ^ 2 ∧
    J ≤ C_d * μ ^ 4 * Ad0 ^ 2 := by
  have hν_inv_sq : 0 < ν⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hν)
  have h4ν_pos : 0 < 4 / ν := div_pos (by norm_num) hν
  have h2m0_pos : 0 < 2 / m0Min ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hm0Min)
  have h1_8Ksl : 0 < 1 + 8 * K_sl := by linarith only [hKsl]
  have h1_4Ksl : 0 < 1 + 4 * K_sl := by linarith only [hKsl]
  have hCP'_pos : 0 < C_P' := by
    rw [hCP'_def]
    exact add_pos (mul_pos (by norm_num) (sq_pos_of_pos hKlin))
      (mul_pos (by norm_num) (sq_pos_of_pos hCdiff))
  have hK1_pos : 0 < K_1 := by rw [hK1_def]; exact mul_pos hCP'_pos h1_8Ksl
  have hKEA_pos : 0 < K_EA := by
    rw [hKEA_def]; exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hCdiff)) h1_4Ksl
  have hKAq_pos : 0 < K_Aq := by
    rw [hKAq_def]
    exact mul_pos h2m0_pos
      (add_pos (mul_pos (mul_pos (by norm_num) hν_inv_sq) hK1_pos)
        (mul_pos (by norm_num) hKEA_pos))
  have hKtot_pos : 0 < K_tot := by
    rw [hKtot_def]
    exact add_pos (add_pos hKAq_pos (mul_pos (mul_pos (by norm_num) hν_inv_sq) hK1_pos))
      (mul_pos (by norm_num) hK1_pos)
  have hKJ_pos : 0 < K_J := by
    rw [hKJ_def]; exact mul_pos (mul_pos (by norm_num) hKV) (by linarith only [hKtot_pos])
  have h1_KJ : 0 < 1 + K_J := by linarith only [hKJ_pos]
  have hμ2_le : μ ^ 2 ≤ μ := by nlinarith only [hμ_pos, hμ_le1]
  have hμ2_le1 : μ ^ 2 ≤ 1 := hμ2_le.trans hμ_le1
  have hμ42 : μ ^ 4 ≤ μ ^ 2 := by nlinarith only [hμ2_le1, sq_nonneg μ]
  have hμ4_le : μ ^ 4 ≤ μ := hμ42.trans hμ2_le
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_le1]
  have hμ2_nn : 0 ≤ μ ^ 2 := sq_nonneg μ
  have hμ4_nn : 0 ≤ μ ^ 4 := pow_nonneg hμ_pos.le 4
  have hIv_1 : I_v ≤ 4 * K_sl * (μ ^ 2 * (I_A + I_P) + J) := by
    have h1 : K_sl * ε ^ 2 * I_v ≤ (1 / 2 : ℝ) * I_v :=
      mul_le_mul_of_nonneg_right hε_sl hIv_nn
    linarith only [hE_v, h1]
  have hIEP_1 : I_EP ≤ 12 * C_diff ^ 2 * (1 + 8 * K_sl) * (μ ^ 2 * (I_A + I_P) + J) := by
    have h1 : (μ ^ 2 + ε ^ 2) * I_v ≤ 2 * I_v :=
      mul_le_mul_of_nonneg_right (by linarith only [hμ2_le1, hε2_le1]) hIv_nn
    have h2 : μ ^ 2 * (I_A + I_P) + J + (μ ^ 2 + ε ^ 2) * I_v ≤
        (1 + 8 * K_sl) * (μ ^ 2 * (I_A + I_P) + J) := by linarith only [h1, hIv_1]
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (sq_nonneg C_diff))
    linarith only [hE_EP, h3]
  have hIP'_1 : I_P' ≤ K_1 * (μ ^ 2 * I_A + μ ^ 2 * I_P + J) := by
    have h1 : 2 * K_lin ^ 2 * μ ^ 2 * I_A ≤
        2 * K_lin ^ 2 * (1 + 8 * K_sl) * (μ ^ 2 * I_A + μ ^ 2 * I_P + J) := by
      have ha : μ ^ 2 * I_A ≤ μ ^ 2 * I_A + μ ^ 2 * I_P + J := by
        linarith only [mul_nonneg hμ2_nn hIP_nn, hJ_nn]
      have hb : 2 * K_lin ^ 2 ≤ 2 * K_lin ^ 2 * (1 + 8 * K_sl) := by
        have : 0 ≤ 16 * K_lin ^ 2 * K_sl :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg K_lin)) hKsl.le
        linarith only [this]
      have hc := mul_le_mul hb ha (mul_nonneg hμ2_nn hIA_nn)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg K_lin)) h1_8Ksl.le)
      linarith only [hc]
    have hK1_eq : K_1 * (μ ^ 2 * I_A + μ ^ 2 * I_P + J) =
        2 * K_lin ^ 2 * (1 + 8 * K_sl) * (μ ^ 2 * I_A + μ ^ 2 * I_P + J) +
        24 * C_diff ^ 2 * (1 + 8 * K_sl) * (μ ^ 2 * I_A + μ ^ 2 * I_P + J) := by
      rw [hK1_def, hCP'_def]; ring
    have hr : 2 * (12 * C_diff ^ 2 * (1 + 8 * K_sl) * (μ ^ 2 * (I_A + I_P) + J)) =
        24 * C_diff ^ 2 * (1 + 8 * K_sl) * (μ ^ 2 * I_A + μ ^ 2 * I_P + J) := by ring
    linarith only [hE_P', hIEP_1, h1, hK1_eq, hr]
  have hK1_mu2 : K_1 * ν⁻¹ ^ 2 * μ ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hμ2_le (mul_nonneg hK1_pos.le hν_inv_sq.le)
    linarith only [this, hμ1]
  have hIP'_2 : I_P' ≤ 2 * K_1 * (μ ^ 2 * I_A + J) := by
    have h1 : K_1 * (μ ^ 2 * I_P) ≤ (K_1 * ν⁻¹ ^ 2 * μ ^ 2) * I_P' := by
      have := mul_le_mul_of_nonneg_left hE_P (mul_nonneg hK1_pos.le hμ2_nn)
      linarith only [this]
    have h2 : (K_1 * ν⁻¹ ^ 2 * μ ^ 2) * I_P' ≤ (1 / 2 : ℝ) * I_P' :=
      mul_le_mul_of_nonneg_right hK1_mu2 hIP'_nn
    linarith only [hIP'_1, h1, h2]
  have hIP_2 : I_P ≤ 2 * ν⁻¹ ^ 2 * K_1 * (μ ^ 2 * I_A + J) := by
    have := mul_le_mul_of_nonneg_left hIP'_2 hν_inv_sq.le
    linarith only [hE_P, this]
  have hsum_2 : μ ^ 2 * (I_A + I_P) + J ≤ 2 * (μ ^ 2 * I_A + J) := by
    have h1 := mul_le_mul_of_nonneg_left hIP_2 hμ2_nn
    have h2 : 2 * ν⁻¹ ^ 2 * K_1 * μ ^ 2 * (μ ^ 2 * I_A + J) ≤ 1 * (μ ^ 2 * I_A + J) :=
      mul_le_mul_of_nonneg_right (by linarith only [hK1_mu2])
        (add_nonneg (mul_nonneg hμ2_nn hIA_nn) hJ_nn)
    linarith only [h1, h2]
  have hIEA_2 : I_EA ≤ 2 * K_EA * (μ ^ 2 * I_A + J) := by
    have h1 : ε ^ 2 * I_v ≤ I_v := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hε2_le1 hIv_nn
    have h2 : μ ^ 2 * (I_A + I_P) + J + ε ^ 2 * I_v ≤
        (1 + 4 * K_sl) * (μ ^ 2 * (I_A + I_P) + J) := by linarith only [h1, hIv_1]
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg C_diff))
    have h4 := mul_le_mul_of_nonneg_left hsum_2 hKEA_pos.le
    have hKEA_eq : 6 * C_diff ^ 2 * ((1 + 4 * K_sl) * (μ ^ 2 * (I_A + I_P) + J)) =
        K_EA * (μ ^ 2 * (I_A + I_P) + J) := by rw [hKEA_def]; ring
    linarith only [hE_EA, h3, h4, hKEA_eq]
  have hIAq_2 : I_Aq ≤ K_Aq * (μ ^ 2 * I_A + J) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hIP_2 hIEA_2) h2m0_pos.le
    have hKAq_eq : (2 / m0Min ^ 2) *
        (2 * ν⁻¹ ^ 2 * K_1 * (μ ^ 2 * I_A + J) + 2 * K_EA * (μ ^ 2 * I_A + J)) =
        K_Aq * (μ ^ 2 * I_A + J) := by rw [hKAq_def]; ring
    linarith only [hE_Aq, h1, hKAq_eq]
  have hJ_2 : J ≤ K_J * μ ^ 4 * I_A := by
    have htot : 2 * I_A + I_Aq + 2 * I_P + I_P' ≤ (2 + K_tot) * I_A + K_tot * J := by
      have h1 : I_Aq + 2 * I_P + I_P' ≤ K_tot * (μ ^ 2 * I_A + J) := by
        have hKt : K_tot * (μ ^ 2 * I_A + J) = K_Aq * (μ ^ 2 * I_A + J) +
            2 * (2 * ν⁻¹ ^ 2 * K_1 * (μ ^ 2 * I_A + J)) +
            2 * K_1 * (μ ^ 2 * I_A + J) := by rw [hKtot_def]; ring
        linarith only [hIAq_2, hIP_2, hIP'_2, hKt]
      have h2 : K_tot * (μ ^ 2 * I_A) ≤ K_tot * I_A :=
        mul_le_mul_of_nonneg_left
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ2_le1 hIA_nn) hKtot_pos.le
      linarith only [h1, h2]
    have hm := mul_le_mul_of_nonneg_left htot (mul_nonneg hKV.le hμ4_nn)
    have hKmu4 : K_V * K_tot * μ ^ 4 ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hμ4_le (mul_nonneg hKV.le hKtot_pos.le)
      linarith only [this, hμ2]
    have habs : (K_V * K_tot * μ ^ 4) * J ≤ (1 / 2 : ℝ) * J :=
      mul_le_mul_of_nonneg_right hKmu4 hJ_nn
    have hKJ_eq : 2 * (K_V * μ ^ 4 * ((2 + K_tot) * I_A)) = K_J * μ ^ 4 * I_A := by
      rw [hKJ_def]; ring
    linarith only [hE_J, hm, habs, hKJ_eq]
  have hJ_mu2 : J ≤ K_J * μ ^ 2 * I_A := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ42 hKJ_pos.le) hIA_nn
    linarith only [hJ_2, this]
  have hcomb : μ ^ 2 * I_A + J ≤ (1 + K_J) * μ ^ 2 * I_A := by linarith only [hJ_mu2]
  have hIA_fin : I_A ≤ (4 / ν) * Ad0 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcomb hKAq_pos.le
    have h2 : 2 * ν⁻¹ ^ 2 * I_Aq ≤ (2 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J) * μ ^ 2) * I_A := by
      have := mul_le_mul_of_nonneg_left (hIAq_2.trans h1)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν_inv_sq.le)
      linarith only [this]
    have h3 : 2 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J) * μ ^ 2 ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hμ2_le
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν_inv_sq.le)
          hKAq_pos.le) h1_KJ.le)
      linarith only [this, hμ3]
    have h4 : (2 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J) * μ ^ 2) * I_A ≤ (1 / 2 : ℝ) * I_A :=
      mul_le_mul_of_nonneg_right h3 hIA_nn
    have h24 : 2 * ((2 / ν) * Ad0 ^ 2) = (4 / ν) * Ad0 ^ 2 := by ring
    linarith only [hE_A, h2, h4, h24]
  have hmu2_IA : μ ^ 2 * I_A ≤ (4 / ν) * μ ^ 2 * Ad0 ^ 2 := by
    have := mul_le_mul_of_nonneg_left hIA_fin hμ2_nn
    linarith only [this]
  have hcomb_fin : μ ^ 2 * I_A + J ≤ (1 + K_J) * (4 / ν) * μ ^ 2 * Ad0 ^ 2 := by
    have := mul_le_mul_of_nonneg_left hmu2_IA h1_KJ.le
    linarith only [hcomb, this]
  have hc_pos : 0 ≤ (4 / ν) * K_J := mul_nonneg h4ν_pos.le hKJ_pos.le
  have hc1 : 0 ≤ (4 / ν) * (2 * ν⁻¹ ^ 2 * K_1 * (1 + K_J)) :=
    mul_nonneg h4ν_pos.le
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hν_inv_sq.le) hK1_pos.le) h1_KJ.le)
  have hc2 : 0 ≤ (4 / ν) * (8 * K_sl * (1 + K_J)) :=
    mul_nonneg h4ν_pos.le (mul_nonneg (mul_nonneg (by norm_num) hKsl.le) h1_KJ.le)
  have hc3 : 0 ≤ (4 / ν) * (2 * K_EA * (1 + K_J)) :=
    mul_nonneg h4ν_pos.le (mul_nonneg (mul_nonneg (by norm_num) hKEA_pos.le) h1_KJ.le)
  have hc4 : 0 ≤ (4 / ν) * (24 * C_diff ^ 2 * (1 + 8 * K_sl) * (1 + K_J)) :=
    mul_nonneg h4ν_pos.le
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C_diff)) h1_8Ksl.le) h1_KJ.le)
  have hc5 : 0 ≤ (4 / ν) * (K_Aq * (1 + K_J)) :=
    mul_nonneg h4ν_pos.le (mul_nonneg hKAq_pos.le h1_KJ.le)
  have hCd_eq : C_d = (4 / ν) * K_J + (4 / ν) * (2 * ν⁻¹ ^ 2 * K_1 * (1 + K_J)) +
      (4 / ν) * (8 * K_sl * (1 + K_J)) + (4 / ν) * (2 * K_EA * (1 + K_J)) +
      (4 / ν) * (24 * C_diff ^ 2 * (1 + 8 * K_sl) * (1 + K_J)) +
      (4 / ν) * (K_Aq * (1 + K_J)) := by rw [hCd_def]; ring
  have hmu2A0 : 0 ≤ μ ^ 2 * Ad0 ^ 2 := mul_nonneg hμ2_nn (sq_nonneg Ad0)
  have hmu4A0 : 0 ≤ μ ^ 4 * Ad0 ^ 2 := mul_nonneg hμ4_nn (sq_nonneg Ad0)
  have hJ_fin : J ≤ C_d * μ ^ 4 * Ad0 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hIA_fin (mul_nonneg hKJ_pos.le hμ4_nn)
    have h2 : (4 / ν) * K_J ≤ C_d := by linarith only [hCd_eq, hc1, hc2, hc3, hc4, hc5]
    have h3 := mul_le_mul_of_nonneg_right h2 hmu4A0
    linarith only [hJ_2, h1, h3]
  have hIP_fin : I_P ≤ C_d * μ ^ 2 * Ad0 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcomb_fin
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν_inv_sq.le) hK1_pos.le)
    have h2 : (4 / ν) * (2 * ν⁻¹ ^ 2 * K_1 * (1 + K_J)) ≤ C_d := by
      linarith only [hCd_eq, hc_pos, hc2, hc3, hc4, hc5]
    have h3 := mul_le_mul_of_nonneg_right h2 hmu2A0
    linarith only [hIP_2, h1, h3]
  have hIv_fin : I_v ≤ C_d * μ ^ 2 * Ad0 ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hsum_2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hKsl.le)
    have h1 := mul_le_mul_of_nonneg_left hcomb_fin
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hKsl.le)
    have h2 : (4 / ν) * (8 * K_sl * (1 + K_J)) ≤ C_d := by
      linarith only [hCd_eq, hc_pos, hc1, hc3, hc4, hc5]
    have h3 := mul_le_mul_of_nonneg_right h2 hmu2A0
    linarith only [hIv_1, h0, h1, h3]
  have hIEA_fin : I_EA ≤ C_d * μ ^ 2 * Ad0 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcomb_fin
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hKEA_pos.le)
    have h2 : (4 / ν) * (2 * K_EA * (1 + K_J)) ≤ C_d := by
      linarith only [hCd_eq, hc_pos, hc1, hc2, hc4, hc5]
    have h3 := mul_le_mul_of_nonneg_right h2 hmu2A0
    linarith only [hIEA_2, h1, h3]
  have hIEP_fin : I_EP ≤ C_d * μ ^ 2 * Ad0 ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hsum_2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (sq_nonneg C_diff)) h1_8Ksl.le)
    have h1 := mul_le_mul_of_nonneg_left hcomb_fin
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (sq_nonneg C_diff)) h1_8Ksl.le)
    have h2 : (4 / ν) * (24 * C_diff ^ 2 * (1 + 8 * K_sl) * (1 + K_J)) ≤ C_d := by
      linarith only [hCd_eq, hc_pos, hc1, hc2, hc3, hc5]
    have h3 := mul_le_mul_of_nonneg_right h2 hmu2A0
    linarith only [hIEP_1, h0, h1, h3]
  have hIAq_fin : I_Aq ≤ C_d * μ ^ 2 * Ad0 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcomb_fin hKAq_pos.le
    have h2 : (4 / ν) * (K_Aq * (1 + K_J)) ≤ C_d := by
      linarith only [hCd_eq, hc_pos, hc1, hc2, hc3, hc4]
    have h3 := mul_le_mul_of_nonneg_right h2 hmu2A0
    linarith only [hIAq_2, h1, h3]
  exact ⟨hIA_fin, hIP_fin, hIv_fin, hIEA_fin, hIEP_fin, hIAq_fin, hJ_fin⟩

/-- Shifted weighted Hardy inequality without vanishing at zero:
$\int e^{-2\nu|q|} f(q)^2\,dq \le \frac{2}{\nu} f(0)^2 + 2\nu^{-2}
\int e^{-2\nu|q|} f'(q)^2\,dq$. -/
private lemma weighted_hardy_shift_sq {ν : ℝ} (hν : 0 < ν) {f f' : ℝ → ℝ}
    (hf_c : Continuous f) (hf'_c : Continuous f')
    (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) (hf'_bdd : ∃ M : ℝ, ∀ q : ℝ, |f' q| ≤ M)
    (hd : ∀ q : ℝ, HasDerivAt f (f' q) q) :
    (∫ q : ℝ, expWeight ν q * f q ^ 2) ≤
      (2 / ν) * f 0 ^ 2 + 2 * ν⁻¹ ^ 2 * ∫ q : ℝ, expWeight ν q * f' q ^ 2 := by
  let g : ℝ → ℝ := fun q ↦ f q - f 0
  have hg_c : Continuous g := hf_c.sub continuous_const
  obtain ⟨M, hM⟩ := hf_bdd
  have hg_bdd : ∃ M' : ℝ, ∀ q : ℝ, |g q| ≤ M' :=
    ⟨M + |f 0|, fun q ↦ (abs_sub (f q) (f 0)).trans (by linarith only [hM q])⟩
  have hhardy := weighted_hardy_real hν hg_c hf'_c hg_bdd hf'_bdd
    (fun q ↦ (hd q).sub_const (f 0)) (sub_self _)
  have hIf : Integrable (fun q ↦ expWeight ν q * f q ^ 2) := by
    simpa only [sub_zero, Pi.pow_apply] using integrable_expWeight_shift_mul hν 0 (hf_c.pow 2)
      ⟨max M 0 ^ 2, fun q ↦ by
        dsimp only [Pi.pow_apply]; rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hM q).trans (le_max_left M 0)) 2⟩
  have hIg : Integrable (fun q ↦ expWeight ν q * g q ^ 2) := by
    obtain ⟨Mg, hMg⟩ := hg_bdd
    simpa only [sub_zero, Pi.pow_apply] using integrable_expWeight_shift_mul hν 0 (hg_c.pow 2)
      ⟨max Mg 0 ^ 2, fun q ↦ by
        dsimp only [Pi.pow_apply]; rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hMg q).trans (le_max_left Mg 0)) 2⟩
  have hIc2 : Integrable (fun q ↦ 2 * (expWeight ν q * f 0 ^ 2)) :=
    ((integrable_expWeight hν).mul_const (f 0 ^ 2)).const_mul 2
  have hIg2 : Integrable (fun q ↦ 2 * (expWeight ν q * g q ^ 2)) := hIg.const_mul 2
  have hadd_int : Integrable
      (fun q ↦ 2 * (expWeight ν q * f 0 ^ 2) + 2 * (expWeight ν q * g q ^ 2)) := hIc2.add hIg2
  have hmono := integral_mono hIf hadd_int fun q ↦ by
    have hsq : f q ^ 2 ≤ 2 * f 0 ^ 2 + 2 * g q ^ 2 := by
      have h0 := sq_nonneg (f 0 - g q)
      have : f q = f 0 + g q := by dsimp only [g]; ring
      rw [this]; linarith only [h0]
    have hm := mul_le_mul_of_nonneg_left hsq (expWeight_nonneg ν q)
    linarith only [hm, show expWeight ν q * (2 * f 0 ^ 2 + 2 * g q ^ 2) =
      2 * (expWeight ν q * f 0 ^ 2) + 2 * (expWeight ν q * g q ^ 2) by ring]
  rw [integral_add hIc2 hIg2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_mul_const, integral_expWeight hν] at hmono
  have hr : 2 * (ν⁻¹ * f 0 ^ 2) = (2 / ν) * f 0 ^ 2 := by field_simp [hν.ne']
  linarith only [hmono, hhardy, hr]

/-- Pure integral square bounds for $E_{A,d}^2$ and $E_{P,d}^2$ from their pointwise estimates. -/
private lemma diff_EA_EP_integrals_le {ν μ ε C_diff : ℝ}
    {Ad Pd EAd EPd Ev₁ Ev₂ Evd : ℝ → ℝ}
    (hμ_pos : 0 < μ) (hμ_le1 : μ ≤ 1)
    (hEv₁_nn : ∀ q : ℝ, 0 ≤ Ev₁ q) (hEv₂_nn : ∀ q : ℝ, 0 ≤ Ev₂ q) (hEvd_nn : ∀ q : ℝ, 0 ≤ Evd q)
    (hI_A_int : Integrable (fun q ↦ expWeight ν q * Ad q ^ 2))
    (hI_P_int : Integrable (fun q ↦ expWeight ν q * Pd q ^ 2))
    (hI_v_int : Integrable (fun q ↦ expWeight ν q * Evd q))
    (hI_EA_int : Integrable (fun q ↦ expWeight ν q * EAd q ^ 2))
    (hI_EP_int : Integrable (fun q ↦ expWeight ν q * EPd q ^ 2))
    (hI_J_int : Integrable (fun q ↦ expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2)))
    (hEAd_pt : ∀ q : ℝ, |EAd q| ≤ C_diff * ((μ + Real.sqrt (Ev₂ q)) * |Pd q| +
      (μ * Real.sqrt μ + Real.sqrt (Ev₁ q)) * |Ad q| + ε * Real.sqrt (Evd q)))
    (hEPd_pt : ∀ q : ℝ, |EPd q| ≤ C_diff * ((μ * Real.sqrt μ + Real.sqrt (Ev₁ q) +
      Real.sqrt (Ev₂ q)) * (|Ad q| + |Pd q|) + (μ + ε) * Real.sqrt (Evd q))) :
    let I_A := ∫ q : ℝ, expWeight ν q * Ad q ^ 2
    let I_P := ∫ q : ℝ, expWeight ν q * Pd q ^ 2
    let I_v := ∫ q : ℝ, expWeight ν q * Evd q
    let J := ∫ q : ℝ, expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2)
    (∫ q : ℝ, expWeight ν q * EAd q ^ 2) ≤
      6 * C_diff ^ 2 * (μ ^ 2 * (I_A + I_P) + J + ε ^ 2 * I_v) ∧
    (∫ q : ℝ, expWeight ν q * EPd q ^ 2) ≤
      12 * C_diff ^ 2 * (μ ^ 2 * (I_A + I_P) + J + (μ ^ 2 + ε ^ 2) * I_v) := by
  dsimp only
  have hAP : Integrable (fun q ↦ expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) :=
    hI_A_int.add hI_P_int
  have hmuAP : Integrable (fun q ↦ μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2)) :=
    hAP.const_mul (μ ^ 2)
  have hmuAPJ : Integrable (fun q ↦
      μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) +
        expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2)) := hmuAP.add hI_J_int
  have hepsIv : Integrable (fun q ↦ ε ^ 2 * (expWeight ν q * Evd q)) := hI_v_int.const_mul (ε ^ 2)
  have hmuepsIv : Integrable (fun q ↦ (μ ^ 2 + ε ^ 2) * (expWeight ν q * Evd q)) :=
    hI_v_int.const_mul (μ ^ 2 + ε ^ 2)
  have hμ3 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [hμ_pos, hμ_le1]
  have hμsq : (μ * Real.sqrt μ) ^ 2 = μ ^ 3 := by rw [mul_pow, Real.sq_sqrt hμ_pos.le]; ring
  have hEA : (∫ q : ℝ, expWeight ν q * EAd q ^ 2) ≤
      6 * C_diff ^ 2 * (μ ^ 2 * ((∫ q : ℝ, expWeight ν q * Ad q ^ 2) +
        ∫ q : ℝ, expWeight ν q * Pd q ^ 2) +
        (∫ q : ℝ, expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2)) +
        ε ^ 2 * ∫ q : ℝ, expWeight ν q * Evd q) := by
    have hrhs_int : Integrable (fun q ↦
        6 * C_diff ^ 2 * (μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) +
          expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) +
          ε ^ 2 * (expWeight ν q * Evd q))) := (hmuAPJ.add hepsIv).const_mul (6 * C_diff ^ 2)
    have hmono := integral_mono hI_EA_int hrhs_int fun q ↦ by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hEAd_pt q) 2
      rw [sq_abs, mul_pow] at h
      set x := (μ + Real.sqrt (Ev₂ q)) * |Pd q|
      set y := (μ * Real.sqrt μ + Real.sqrt (Ev₁ q)) * |Ad q|
      set z := ε * Real.sqrt (Evd q)
      have h3 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
        have h0 : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
        linarith only [h0]
      have hx : x ^ 2 ≤ 2 * (μ ^ 2 + Ev₂ q) * Pd q ^ 2 := by
        dsimp only [x]; rw [mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith only [sq_nonneg (μ - Real.sqrt (Ev₂ q)), Real.sq_sqrt (hEv₂_nn q)])
          (sq_nonneg _)
      have hy : y ^ 2 ≤ 2 * (μ ^ 2 + Ev₁ q) * Ad q ^ 2 := by
        dsimp only [y]; rw [mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith only [sq_nonneg (μ * Real.sqrt μ - Real.sqrt (Ev₁ q)),
            Real.sq_sqrt (hEv₁_nn q), hμsq, hμ3]) (sq_nonneg _)
      have hz : z ^ 2 = ε ^ 2 * Evd q := by dsimp only [z]; rw [mul_pow, Real.sq_sqrt (hEvd_nn q)]
      have hv1 : Ev₁ q * Ad q ^ 2 ≤ (Ev₁ q + Ev₂ q) * Ad q ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hEv₂_nn q]) (sq_nonneg _)
      have hv2 : Ev₂ q * Pd q ^ 2 ≤ (Ev₁ q + Ev₂ q) * Pd q ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hEv₁_nn q]) (sq_nonneg _)
      have h6 : (x + y + z) ^ 2 ≤ 6 * (μ ^ 2 * (Ad q ^ 2 + Pd q ^ 2) +
          (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) + ε ^ 2 * Evd q) := by
        have : 0 ≤ ε ^ 2 * Evd q := mul_nonneg (sq_nonneg ε) (hEvd_nn q)
        linarith only [h3, hx, hy, hz, hv1, hv2, this]
      have hpt : EAd q ^ 2 ≤ 6 * C_diff ^ 2 * (μ ^ 2 * (Ad q ^ 2 + Pd q ^ 2) +
          (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) + ε ^ 2 * Evd q) := by
        have hm := mul_le_mul_of_nonneg_left h6 (sq_nonneg C_diff)
        linarith only [h, hm]
      have hm := mul_le_mul_of_nonneg_left hpt (expWeight_nonneg ν q)
      linarith only [hm, show expWeight ν q * (6 * C_diff ^ 2 * (μ ^ 2 * (Ad q ^ 2 + Pd q ^ 2) +
            (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) + ε ^ 2 * Evd q)) =
          6 * C_diff ^ 2 * (μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) +
            expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) +
            ε ^ 2 * (expWeight ν q * Evd q)) by ring]
    rw [MeasureTheory.integral_const_mul, integral_add hmuAPJ hepsIv, integral_add hmuAP hI_J_int,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_add hI_A_int hI_P_int] at hmono
    exact hmono
  have hEP : (∫ q : ℝ, expWeight ν q * EPd q ^ 2) ≤
      12 * C_diff ^ 2 * (μ ^ 2 * ((∫ q : ℝ, expWeight ν q * Ad q ^ 2) +
        ∫ q : ℝ, expWeight ν q * Pd q ^ 2) +
        (∫ q : ℝ, expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2)) +
        (μ ^ 2 + ε ^ 2) * ∫ q : ℝ, expWeight ν q * Evd q) := by
    have hrhs_int : Integrable (fun q ↦
        12 * C_diff ^ 2 * (μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) +
          expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) +
          (μ ^ 2 + ε ^ 2) * (expWeight ν q * Evd q))) :=
      (hmuAPJ.add hmuepsIv).const_mul (12 * C_diff ^ 2)
    have hmono := integral_mono hI_EP_int hrhs_int fun q ↦ by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hEPd_pt q) 2
      rw [sq_abs, mul_pow] at h
      set x := (μ * Real.sqrt μ + Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)) * (|Ad q| + |Pd q|)
      set y := (μ + ε) * Real.sqrt (Evd q)
      have h2 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by linarith only [sq_nonneg (x - y)]
      have hx : x ^ 2 ≤ 6 * (μ ^ 2 + (Ev₁ q + Ev₂ q)) * (Ad q ^ 2 + Pd q ^ 2) := by
        dsimp only [x]; rw [mul_pow]
        have hs1 : (μ * Real.sqrt μ + Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q)) ^ 2 ≤
            3 * (μ ^ 2 + (Ev₁ q + Ev₂ q)) := by
          have h0 : 0 ≤ (μ * Real.sqrt μ - Real.sqrt (Ev₁ q)) ^ 2 +
              (Real.sqrt (Ev₁ q) - Real.sqrt (Ev₂ q)) ^ 2 +
              (Real.sqrt (Ev₂ q) - μ * Real.sqrt μ) ^ 2 := by positivity
          nlinarith only [h0, Real.sq_sqrt (hEv₁_nn q), Real.sq_sqrt (hEv₂_nn q), hμsq, hμ3]
        have hs2 : (|Ad q| + |Pd q|) ^ 2 ≤ 2 * (Ad q ^ 2 + Pd q ^ 2) := by
          nlinarith only [sq_nonneg (|Ad q| - |Pd q|), sq_abs (Ad q), sq_abs (Pd q)]
        have hm := mul_le_mul hs1 hs2 (sq_nonneg _)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
            (add_nonneg (sq_nonneg μ) (add_nonneg (hEv₁_nn q) (hEv₂_nn q))))
        linarith only [hm]
      have hy : y ^ 2 ≤ 2 * (μ ^ 2 + ε ^ 2) * Evd q := by
        dsimp only [y]; rw [mul_pow, Real.sq_sqrt (hEvd_nn q)]
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (μ - ε)]) (hEvd_nn q)
      have h12 : (x + y) ^ 2 ≤ 12 * (μ ^ 2 * (Ad q ^ 2 + Pd q ^ 2) +
          (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) + (μ ^ 2 + ε ^ 2) * Evd q) := by
        have : 0 ≤ (μ ^ 2 + ε ^ 2) * Evd q :=
          mul_nonneg (add_nonneg (sq_nonneg μ) (sq_nonneg ε)) (hEvd_nn q)
        linarith only [h2, hx, hy, this]
      have hpt : EPd q ^ 2 ≤ 12 * C_diff ^ 2 * (μ ^ 2 * (Ad q ^ 2 + Pd q ^ 2) +
          (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) + (μ ^ 2 + ε ^ 2) * Evd q) := by
        have hm := mul_le_mul_of_nonneg_left h12 (sq_nonneg C_diff)
        linarith only [h, hm]
      have hm := mul_le_mul_of_nonneg_left hpt (expWeight_nonneg ν q)
      linarith only [hm, show expWeight ν q * (12 * C_diff ^ 2 * (μ ^ 2 * (Ad q ^ 2 + Pd q ^ 2) +
            (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) + (μ ^ 2 + ε ^ 2) * Evd q)) =
          12 * C_diff ^ 2 * (μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) +
            expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) +
            (μ ^ 2 + ε ^ 2) * (expWeight ν q * Evd q)) by ring]
    rw [MeasureTheory.integral_const_mul, integral_add hmuAPJ hmuepsIv, integral_add hmuAP hI_J_int,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_add hI_A_int hI_P_int] at hmono
    exact hmono
  exact ⟨hEA, hEP⟩

/-- Coupled weighted $L^2$ integral inequalities for the crest-aligned difference system. -/
private lemma diff_contraction_eight_bounds
    {mH MH m0Min cg B_A C_b C₀ C_diff K_lin K_sl K_V γ s ε : ℝ} {ω : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg)
    (hCdiff_pos : 0 < C_diff) (hKsl_pos : 0 < K_sl)
    (hKlin_def : K_lin = 1 + 24 * MH ^ 5 * B_A)
    (hKsl_def : K_sl = (8 / cg ^ 2 + 8 / cg) * max 1 ((MH + MH ^ 3) * C_diff))
    (hKV_def : K_V = Real.exp (4 * (cg / 4)) * (2 * C_b))
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hI_lo : (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s)
    (hI_hi : laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1)
    (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    (hm0_lo : m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s)
    (hcg1 : cg * (laminarDispersionIntegral (vorticityPrimitive ω) s *
      ∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) ≤ 1 / 2)
    (hcg2 : cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) /
      criticalModeNorm (vorticityPrimitive ω) s) ≤ 1 / 2)
    (hμ_pos : 0 < criticalExcess (vorticityPrimitive ω) s)
    (hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1)
    (hε₀ : 0 < ε) (hε_cap' : ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)))
    (hu₁ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂)
    (hsmall₁ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
        |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (hsmall₂ : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
      |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
        |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε)
    (hP₁0 : waveMomentum (vorticityPrimitive ω) s u₁ 0 = 0)
    (hP₂0 : waveMomentum (vorticityPrimitive ω) s u₂ 0 = 0)
    (hA₁_orb : ∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hA₂_orb : ∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
      B_A * criticalExcess (vorticityPrimitive ω) s)
    (hP₁_orb : ∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₁ q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hP₂_orb : ∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₂ q| ≤
      C_b * criticalExcess (vorticityPrimitive ω) s *
        Real.sqrt (criticalExcess (vorticityPrimitive ω) s))
    (hEv₁_loc : ∀ q₀ : ℝ, (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
      waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) ≤
        C_b * criticalExcess (vorticityPrimitive ω) s ^ 4)
    (hEv₂_loc : ∀ q₀ : ℝ, (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
      waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) ≤
        C_b * criticalExcess (vorticityPrimitive ω) s ^ 4)
    (hAq₁_bdd : ∀ q : ℝ, |centerAmp (vorticityPrimitive ω) s (stripDerivQ u₁) q| ≤ C₀ * ε)
    (hAq₂_bdd : ∀ q : ℝ, |centerAmp (vorticityPrimitive ω) s (stripDerivQ u₂) q| ≤ C₀ * ε)
    (hEv₁_bdd : ∀ q : ℝ, waveTransverseEnergy (vorticityPrimitive ω) s u₁ q ≤ C₀ * ε ^ 2)
    (hEv₂_bdd : ∀ q : ℝ, waveTransverseEnergy (vorticityPrimitive ω) s u₂ q ≤ C₀ * ε ^ 2)
    (hEAd_pt : ∀ q : ℝ, |waveAmpError (vorticityPrimitive ω) s u₂ q -
        waveAmpError (vorticityPrimitive ω) s u₁ q| ≤
      C_diff * ((criticalExcess (vorticityPrimitive ω) s +
          Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₂ q)) *
          |waveMomentum (vorticityPrimitive ω) s u₂ q -
            waveMomentum (vorticityPrimitive ω) s u₁ q| +
        (criticalExcess (vorticityPrimitive ω) s *
          Real.sqrt (criticalExcess (vorticityPrimitive ω) s) +
          Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q)) *
          |waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q| +
        ε * Real.sqrt (waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q)))
    (hEPd_pt : ∀ q : ℝ, |waveMomError (vorticityPrimitive ω) s u₂ q -
        waveMomError (vorticityPrimitive ω) s u₁ q| ≤
      C_diff * ((criticalExcess (vorticityPrimitive ω) s *
          Real.sqrt (criticalExcess (vorticityPrimitive ω) s) +
          Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) +
          Real.sqrt (waveTransverseEnergy (vorticityPrimitive ω) s u₂ q)) *
          (|waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q| +
            |waveMomentum (vorticityPrimitive ω) s u₂ q -
              waveMomentum (vorticityPrimitive ω) s u₁ q|) +
        (criticalExcess (vorticityPrimitive ω) s + ε) *
          Real.sqrt (waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q)))
    (hR_pt : ∀ q : ℝ, (∫ p in (0 : ℝ)..1,
        (waveDiffR1 (vorticityPrimitive ω) s u₁ u₂ q p ^ 2 +
          waveDiffR2 (vorticityPrimitive ω) s u₁ u₂ q p ^ 2)) ≤
      C_diff * ((criticalExcess (vorticityPrimitive ω) s ^ 2 +
          waveTransverseEnergy (vorticityPrimitive ω) s u₁ q +
          waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) *
          ((waveAmp (vorticityPrimitive ω) s u₂ q - waveAmp (vorticityPrimitive ω) s u₁ q) ^ 2 +
            (waveMomentum (vorticityPrimitive ω) s u₂ q -
              waveMomentum (vorticityPrimitive ω) s u₁ q) ^ 2) +
        ε ^ 2 * waveDiffTransverseEnergy (vorticityPrimitive ω) s u₁ u₂ q)) :
    let Ω := vorticityPrimitive ω
    let ν := cg / 4
    let μ := criticalExcess Ω s
    let β := criticalCubicCoeff Ω s
    let Ad : ℝ → ℝ := fun q ↦ waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
    let Pd : ℝ → ℝ := fun q ↦ waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
    let EAd : ℝ → ℝ := fun q ↦ waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q
    let EPd : ℝ → ℝ := fun q ↦ waveMomError Ω s u₂ q - waveMomError Ω s u₁ q
    let Aqd : ℝ → ℝ := fun q ↦ centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
    let Ev₁ : ℝ → ℝ := waveTransverseEnergy Ω s u₁
    let Ev₂ : ℝ → ℝ := waveTransverseEnergy Ω s u₂
    let Evd : ℝ → ℝ := waveDiffTransverseEnergy Ω s u₁ u₂
    let P'd : ℝ → ℝ := fun q ↦ μ * Ad q - (3 / 2 : ℝ) * β *
      (waveAmp Ω s u₂ q ^ 2 - waveAmp Ω s u₁ q ^ 2) + EPd q
    let I_A := ∫ q : ℝ, expWeight ν q * Ad q ^ 2
    let I_P := ∫ q : ℝ, expWeight ν q * Pd q ^ 2
    let I_v := ∫ q : ℝ, expWeight ν q * Evd q
    let I_EA := ∫ q : ℝ, expWeight ν q * EAd q ^ 2
    let I_EP := ∫ q : ℝ, expWeight ν q * EPd q ^ 2
    let I_Aq := ∫ q : ℝ, expWeight ν q * Aqd q ^ 2
    let I_P' := ∫ q : ℝ, expWeight ν q * P'd q ^ 2
    let J := ∫ q : ℝ, expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2)
    (0 ≤ I_A ∧ 0 ≤ I_P ∧ 0 ≤ I_v ∧ 0 ≤ I_P' ∧ 0 ≤ J) ∧
    (I_v ≤ 2 * K_sl * (μ ^ 2 * (I_A + I_P) + J) + K_sl * ε ^ 2 * I_v ∧
     I_EA ≤ 6 * C_diff ^ 2 * (μ ^ 2 * (I_A + I_P) + J + ε ^ 2 * I_v) ∧
     I_EP ≤ 12 * C_diff ^ 2 * (μ ^ 2 * (I_A + I_P) + J + (μ ^ 2 + ε ^ 2) * I_v) ∧
     I_P' ≤ 2 * K_lin ^ 2 * μ ^ 2 * I_A + 2 * I_EP ∧
     I_P ≤ ν⁻¹ ^ 2 * I_P' ∧
     I_Aq ≤ (2 / m0Min ^ 2) * (I_P + I_EA) ∧
     J ≤ K_V * μ ^ 4 * (2 * I_A + I_Aq + 2 * I_P + I_P') ∧
     I_A ≤ (2 / ν) * Ad 0 ^ 2 + 2 * ν⁻¹ ^ 2 * I_Aq) := by
  dsimp only
  let Ω := vorticityPrimitive ω
  let ν : ℝ := cg / 4
  let μ := criticalExcess Ω s
  let β := criticalCubicCoeff Ω s
  let m₀ := criticalModeNorm Ω s
  let Ad : ℝ → ℝ := fun q ↦ waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
  let Pd : ℝ → ℝ := fun q ↦ waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
  let EAd : ℝ → ℝ := fun q ↦ waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q
  let EPd : ℝ → ℝ := fun q ↦ waveMomError Ω s u₂ q - waveMomError Ω s u₁ q
  let Aqd : ℝ → ℝ := fun q ↦ centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
  let Ev₁ : ℝ → ℝ := waveTransverseEnergy Ω s u₁
  let Ev₂ : ℝ → ℝ := waveTransverseEnergy Ω s u₂
  let Evd : ℝ → ℝ := waveDiffTransverseEnergy Ω s u₁ u₂
  let V : ℝ → ℝ := fun q ↦ Ev₁ q + Ev₂ q
  let P'd : ℝ → ℝ := fun q ↦ μ * Ad q - (3 / 2 : ℝ) * β *
    (waveAmp Ω s u₂ q ^ 2 - waveAmp Ω s u₁ q ^ 2) + EPd q
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith only [hcg]
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hβ_b := criticalCubicCoeff_bounds hΩ hs hmH hI_lo hI_hi hHp_b
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_b.1
  have hKlin_nn : 0 ≤ K_lin := by
    rw [hKlin_def]
    have hBA_nn : 0 ≤ B_A :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (waveAmp Ω s u₁ 0)).trans (hA₁_orb 0)) hμ_pos
    positivity
  obtain ⟨hdA₁, hm0Aq₁, _, hdP₁, hA₁_c, hAq₁_c, hP₁_c, hEA₁_c, hEP₁_c, hEv₁_c⟩ :=
    single_wave_derivs_and_cont hω hs hu₁
  obtain ⟨hdA₂, hm0Aq₂, _, hdP₂, hA₂_c, hAq₂_c, hP₂_c, hEA₂_c, hEP₂_c, hEv₂_c⟩ :=
    single_wave_derivs_and_cont hω hs hu₂
  obtain ⟨_, _, _, _, _, _, hEvd_c⟩ := diff_strip_linear_identities hω hs hu₁ hu₂
  have hAd_c : Continuous Ad := hA₂_c.sub hA₁_c
  have hAqd_c : Continuous Aqd := hAq₂_c.sub hAq₁_c
  have hPd_c : Continuous Pd := hP₂_c.sub hP₁_c
  have hEAd_c : Continuous EAd := hEA₂_c.sub hEA₁_c
  have hEPd_c : Continuous EPd := hEP₂_c.sub hEP₁_c
  have hV_c : Continuous V := hEv₁_c.add hEv₂_c
  have hP'd_c : Continuous P'd :=
    ((continuous_const.mul hAd_c).sub
      (continuous_const.mul ((hA₂_c.pow 2).sub (hA₁_c.pow 2)))).add hEPd_c
  have hdAd : ∀ q : ℝ, HasDerivAt Ad (Aqd q) q := fun q ↦ (hdA₂ q).sub (hdA₁ q)
  have hdPd : ∀ q : ℝ, HasDerivAt Pd (P'd q) q := fun q ↦
    ((hdP₂ q).sub (hdP₁ q)).congr_deriv (by dsimp only [P'd, Ad, EPd, μ, β]; ring)
  have hEv₁_nn : ∀ q : ℝ, 0 ≤ Ev₁ q := fun q ↦ (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₁ q).1
  have hEv₂_nn : ∀ q : ℝ, 0 ≤ Ev₂ q := fun q ↦ (slice_v1_sq_le_Ev hω hs hmH hHp_b hu₂ q).1
  have hEvd_nn : ∀ q : ℝ, 0 ≤ Evd q := fun q ↦
    (diff_slice_Ev_bounds hω hs hmH hMH hHp_b hu₁ hu₂ q).1
  have hV_nn : ∀ q : ℝ, 0 ≤ V q := fun q ↦ add_nonneg (hEv₁_nn q) (hEv₂_nn q)
  have hlin_pt : ∀ q : ℝ, |μ * Ad q - (3 / 2 : ℝ) * β *
      (waveAmp Ω s u₂ q ^ 2 - waveAmp Ω s u₁ q ^ 2)| ≤ K_lin * μ * |Ad q| := fun q ↦ by
    have hfac : μ * Ad q - (3 / 2 : ℝ) * β * (waveAmp Ω s u₂ q ^ 2 - waveAmp Ω s u₁ q ^ 2) =
        (μ - (3 / 2 : ℝ) * β * (waveAmp Ω s u₂ q + waveAmp Ω s u₁ q)) * Ad q := by
      dsimp only [Ad]; ring
    rw [hfac, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have htri := abs_sub μ ((3 / 2 : ℝ) * β * (waveAmp Ω s u₂ q + waveAmp Ω s u₁ q))
    rw [abs_of_pos hμ_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_of_pos hβ_pos] at htri
    have hsum : |waveAmp Ω s u₂ q + waveAmp Ω s u₁ q| ≤ 2 * B_A * μ :=
      (abs_add_le _ _).trans (by linarith only [hA₁_orb q, hA₂_orb q])
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hβ_b.2 (by norm_num : (0 : ℝ) ≤ 3 / 2))
      hsum (abs_nonneg _) (by positivity)
    rw [hKlin_def]; linarith only [htri, hmul]
  have hAd_bdd : ∃ M : ℝ, ∀ q : ℝ, |Ad q| ≤ M := ⟨2 * B_A * μ, fun q ↦
    (abs_sub (waveAmp Ω s u₂ q) (waveAmp Ω s u₁ q)).trans (by linarith only [hA₁_orb q, hA₂_orb q])⟩
  have hPd_bdd : ∃ M : ℝ, ∀ q : ℝ, |Pd q| ≤ M := ⟨2 * C_b * μ * Real.sqrt μ, fun q ↦
    (abs_sub (waveMomentum Ω s u₂ q) (waveMomentum Ω s u₁ q)).trans
      (by linarith only [hP₁_orb q, hP₂_orb q])⟩
  have hAqd_bdd : ∃ M : ℝ, ∀ q : ℝ, |Aqd q| ≤ M := ⟨2 * C₀ * ε, fun q ↦
    (abs_sub _ _).trans (by linarith only [hAq₁_bdd q, hAq₂_bdd q])⟩
  have hV_bdd : ∃ M : ℝ, ∀ q : ℝ, |V q| ≤ M := ⟨2 * C₀ * ε ^ 2, fun q ↦ by
    rw [abs_of_nonneg (hV_nn q)]; dsimp only [V, Ev₁, Ev₂]
    linarith only [hEv₁_bdd q, hEv₂_bdd q]⟩
  have hEvd_bdd : ∃ M : ℝ, ∀ q : ℝ, |Evd q| ≤ M := ⟨4 * C₀ * ε ^ 2, fun q ↦ by
    rw [abs_of_nonneg (hEvd_nn q)]
    linarith only [diff_Ev_le_two_sum hω hs hu₁ hu₂ q, hEv₁_bdd q, hEv₂_bdd q]⟩
  have hEAd_bdd : ∃ M : ℝ, ∀ q : ℝ, |EAd q| ≤ M := by
    obtain ⟨MA, hMA⟩ := hAd_bdd; obtain ⟨MP, hMP⟩ := hPd_bdd
    obtain ⟨MV, hMV⟩ := hV_bdd; obtain ⟨ME, hME⟩ := hEvd_bdd
    refine ⟨C_diff * ((μ + Real.sqrt (max MV 0)) * max MP 0 +
      (μ * Real.sqrt μ + Real.sqrt (max MV 0)) * max MA 0 + ε * Real.sqrt (max ME 0)), fun q ↦ ?_⟩
    have hv : Ev₁ q ≤ max MV 0 ∧ Ev₂ q ≤ max MV 0 := by
      have := hMV q; rw [abs_of_nonneg (hV_nn q)] at this; dsimp only [V] at this
      exact ⟨by linarith only [this, hEv₂_nn q, le_max_left MV 0],
        by linarith only [this, hEv₁_nn q, le_max_left MV 0]⟩
    have hvd : Evd q ≤ max ME 0 := by
      have := hME q; rw [abs_of_nonneg (hEvd_nn q)] at this; linarith only [this, le_max_left ME 0]
    have h1 := mul_le_mul (add_le_add_left (Real.sqrt_le_sqrt hv.2) μ)
      ((hMP q).trans (le_max_left MP 0)) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (add_le_add_left (Real.sqrt_le_sqrt hv.1) (μ * Real.sqrt μ))
      ((hMA q).trans (le_max_left MA 0)) (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvd) hε₀.le
    exact (hEAd_pt q).trans
      (mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) hCdiff_pos.le)
  have hEPd_bdd : ∃ M : ℝ, ∀ q : ℝ, |EPd q| ≤ M := by
    obtain ⟨MA, hMA⟩ := hAd_bdd; obtain ⟨MP, hMP⟩ := hPd_bdd
    obtain ⟨MV, hMV⟩ := hV_bdd; obtain ⟨ME, hME⟩ := hEvd_bdd
    refine ⟨C_diff * ((μ * Real.sqrt μ + 2 * Real.sqrt (max MV 0)) * (max MA 0 + max MP 0) +
      (μ + ε) * Real.sqrt (max ME 0)), fun q ↦ ?_⟩
    have hv : Ev₁ q ≤ max MV 0 ∧ Ev₂ q ≤ max MV 0 := by
      have := hMV q; rw [abs_of_nonneg (hV_nn q)] at this; dsimp only [V] at this
      exact ⟨by linarith only [this, hEv₂_nn q, le_max_left MV 0],
        by linarith only [this, hEv₁_nn q, le_max_left MV 0]⟩
    have hvd : Evd q ≤ max ME 0 := by
      have := hME q; rw [abs_of_nonneg (hEvd_nn q)] at this; linarith only [this, le_max_left ME 0]
    have h1 := mul_le_mul (show μ * Real.sqrt μ + Real.sqrt (Ev₁ q) + Real.sqrt (Ev₂ q) ≤
        μ * Real.sqrt μ + 2 * Real.sqrt (max MV 0) by
        linarith only [Real.sqrt_le_sqrt hv.1, Real.sqrt_le_sqrt hv.2])
      (add_le_add ((hMA q).trans (le_max_left MA 0)) ((hMP q).trans (le_max_left MP 0)))
      (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvd) (by positivity : 0 ≤ μ + ε)
    exact (hEPd_pt q).trans (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hCdiff_pos.le)
  have hP'd_bdd : ∃ M : ℝ, ∀ q : ℝ, |P'd q| ≤ M := by
    obtain ⟨MA, hMA⟩ := hAd_bdd; obtain ⟨MEP, hMEP⟩ := hEPd_bdd
    refine ⟨K_lin * μ * max MA 0 + max MEP 0, fun q ↦ ?_⟩
    have htri := abs_add_le
      (μ * Ad q - (3 / 2 : ℝ) * β * (waveAmp Ω s u₂ q ^ 2 - waveAmp Ω s u₁ q ^ 2)) (EPd q)
    have hm := mul_le_mul_of_nonneg_left ((hMA q).trans (le_max_left MA 0))
      (mul_nonneg hKlin_nn hμ_pos.le)
    linarith only [htri, hlin_pt q, hm, (hMEP q).trans (le_max_left MEP 0)]
  have hInt : ∀ {f : ℝ → ℝ}, Continuous f → (∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) →
      Integrable (fun q ↦ expWeight ν q * f q) := fun hf hfb ↦ by
    simpa only [sub_zero] using integrable_expWeight_shift_mul hν_pos 0 hf hfb
  have hsq_bdd : ∀ {f : ℝ → ℝ}, (∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) →
      ∃ M : ℝ, ∀ q : ℝ, |f q ^ 2| ≤ M := fun ⟨M, hM⟩ ↦
    ⟨max M 0 ^ 2, fun q ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hM q).trans (le_max_left M 0)) 2⟩
  have hI_A_int : Integrable (fun q ↦ expWeight ν q * Ad q ^ 2) :=
    hInt (hAd_c.pow 2) (hsq_bdd hAd_bdd)
  have hI_P_int : Integrable (fun q ↦ expWeight ν q * Pd q ^ 2) :=
    hInt (hPd_c.pow 2) (hsq_bdd hPd_bdd)
  have hI_v_int : Integrable (fun q ↦ expWeight ν q * Evd q) := hInt hEvd_c hEvd_bdd
  have hI_EA_int : Integrable (fun q ↦ expWeight ν q * EAd q ^ 2) :=
    hInt (hEAd_c.pow 2) (hsq_bdd hEAd_bdd)
  have hI_EP_int : Integrable (fun q ↦ expWeight ν q * EPd q ^ 2) :=
    hInt (hEPd_c.pow 2) (hsq_bdd hEPd_bdd)
  have hI_Aq_int : Integrable (fun q ↦ expWeight ν q * Aqd q ^ 2) :=
    hInt (hAqd_c.pow 2) (hsq_bdd hAqd_bdd)
  have hI_P'_int : Integrable (fun q ↦ expWeight ν q * P'd q ^ 2) :=
    hInt (hP'd_c.pow 2) (hsq_bdd hP'd_bdd)
  have hI_VA_int : Integrable (fun q ↦ expWeight ν q * V q * Ad q ^ 2) := by
    obtain ⟨MV, hMV⟩ := hV_bdd; obtain ⟨MA, hMA⟩ := hsq_bdd hAd_bdd
    have h1 := hInt (hV_c.mul (hAd_c.pow 2)) ⟨max MV 0 * max MA 0, fun q ↦ by
      dsimp only [Pi.mul_apply, Pi.pow_apply]
      rw [abs_mul]; exact mul_le_mul ((hMV q).trans (le_max_left MV 0))
        ((hMA q).trans (le_max_left MA 0)) (abs_nonneg _) (le_max_right MV 0)⟩
    exact h1.congr (Eventually.of_forall fun q ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have hI_VP_int : Integrable (fun q ↦ expWeight ν q * V q * Pd q ^ 2) := by
    obtain ⟨MV, hMV⟩ := hV_bdd; obtain ⟨MP, hMP⟩ := hsq_bdd hPd_bdd
    have h1 := hInt (hV_c.mul (hPd_c.pow 2)) ⟨max MV 0 * max MP 0, fun q ↦ by
      dsimp only [Pi.mul_apply, Pi.pow_apply]
      rw [abs_mul]; exact mul_le_mul ((hMV q).trans (le_max_left MV 0))
        ((hMP q).trans (le_max_left MP 0)) (abs_nonneg _) (le_max_right MV 0)⟩
    exact h1.congr (Eventually.of_forall fun q ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring)
  have hI_J_int : Integrable (fun q ↦ expWeight ν q * V q * (Ad q ^ 2 + Pd q ^ 2)) :=
    (hI_VA_int.add hI_VP_int).congr (Eventually.of_forall fun q ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hmuAP_int :
      Integrable (fun q ↦ μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2)) :=
    (hI_A_int.add hI_P_int).const_mul (μ ^ 2)
  have hmuAPJ_int : Integrable (fun q ↦
      μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) +
        expWeight ν q * V q * (Ad q ^ 2 + Pd q ^ 2)) := hmuAP_int.add hI_J_int
  have hepsIv_int : Integrable (fun q ↦ ε ^ 2 * (expWeight ν q * Evd q)) :=
    hI_v_int.const_mul (ε ^ 2)
  set I_A := ∫ q : ℝ, expWeight ν q * Ad q ^ 2
  set I_P := ∫ q : ℝ, expWeight ν q * Pd q ^ 2
  set I_v := ∫ q : ℝ, expWeight ν q * Evd q
  set I_EA := ∫ q : ℝ, expWeight ν q * EAd q ^ 2
  set I_EP := ∫ q : ℝ, expWeight ν q * EPd q ^ 2
  set I_Aq := ∫ q : ℝ, expWeight ν q * Aqd q ^ 2
  set I_P' := ∫ q : ℝ, expWeight ν q * P'd q ^ 2
  set J := ∫ q : ℝ, expWeight ν q * V q * (Ad q ^ 2 + Pd q ^ 2)
  have hIA_nn : 0 ≤ I_A := integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _)
  have hIP_nn : 0 ≤ I_P := integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _)
  have hIv_nn : 0 ≤ I_v := integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (hEvd_nn q)
  have hIP'_nn : 0 ≤ I_P' := integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _)
  have hJ_nn : 0 ≤ J := integral_nonneg fun q ↦
    mul_nonneg (mul_nonneg (expWeight_nonneg _ _) (hV_nn q)) (by positivity)
  have hE_v : I_v ≤ 2 * K_sl * (μ ^ 2 * (I_A + I_P) + J) + K_sl * ε ^ 2 * I_v := by
    have hms := diff_master_slaving hω hs hmH hMH hm0Min hcg hI_hi hHp_b hm0_lo hcg1 hcg2
      hε₀ hε_cap' hu₁ hu₂ hsmall₁ hsmall₂
    dsimp only at hms
    have hR_int_le : (∫ q : ℝ, expWeight ν q * ∫ p in (0 : ℝ)..1,
          (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2)) ≤
        C_diff * (μ ^ 2 * (I_A + I_P) + J + ε ^ 2 * I_v) := by
      obtain ⟨hR1_c, hR2_c⟩ := diff_R_continuousOn hω hs hu₁ hu₂
      have hRsq_c : Continuous (fun q ↦ ∫ p in (0 : ℝ)..1,
          (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2)) :=
        continuous_strip_integral (((hR1_c.pow 2).add (hR2_c.pow 2)).congr fun ⟨_, _⟩ _ ↦ rfl)
      have hRsq_bdd : ∃ M : ℝ, ∀ q : ℝ, |∫ p in (0 : ℝ)..1,
          (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2)| ≤ M := by
        obtain ⟨MA, hMA⟩ := hsq_bdd hAd_bdd; obtain ⟨MP, hMP⟩ := hsq_bdd hPd_bdd
        obtain ⟨MV, hMV⟩ := hV_bdd; obtain ⟨ME, hME⟩ := hEvd_bdd
        refine ⟨C_diff * ((μ ^ 2 + max MV 0) * (max MA 0 + max MP 0) + ε ^ 2 * max ME 0),
          fun q ↦ ?_⟩
        rw [abs_of_nonneg (integral_nonneg zero_le_one fun _ _ ↦ by positivity)]
        have h1 : μ ^ 2 + Ev₁ q + Ev₂ q ≤ μ ^ 2 + max MV 0 := by
          have := hMV q; rw [abs_of_nonneg (hV_nn q)] at this
          dsimp only [V] at this; linarith only [this, le_max_left MV 0]
        have h2 : Ad q ^ 2 + Pd q ^ 2 ≤ max MA 0 + max MP 0 := by
          have ha := hMA q; rw [abs_of_nonneg (sq_nonneg _)] at ha
          have hp := hMP q; rw [abs_of_nonneg (sq_nonneg _)] at hp
          linarith only [ha, hp, le_max_left MA 0, le_max_left MP 0]
        have h3 : Evd q ≤ max ME 0 := by
          have := hME q; rw [abs_of_nonneg (hEvd_nn q)] at this
          linarith only [this, le_max_left ME 0]
        exact (hR_pt q).trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul h1 h2 (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left h3 (sq_nonneg ε))) hCdiff_pos.le)
      have hIR_int := hInt hRsq_c hRsq_bdd
      have hrhs_int : Integrable (fun q ↦
          C_diff * (μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) +
            expWeight ν q * V q * (Ad q ^ 2 + Pd q ^ 2) +
            ε ^ 2 * (expWeight ν q * Evd q))) :=
        (hmuAPJ_int.add hepsIv_int).const_mul C_diff
      have hmono := integral_mono hIR_int hrhs_int fun q ↦ by
        have h := mul_le_mul_of_nonneg_left (hR_pt q) (expWeight_nonneg ν q)
        have heq : expWeight ν q * (C_diff * ((μ ^ 2 + Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2) +
              ε ^ 2 * Evd q)) =
            C_diff * (μ ^ 2 * (expWeight ν q * Ad q ^ 2 + expWeight ν q * Pd q ^ 2) +
              expWeight ν q * V q * (Ad q ^ 2 + Pd q ^ 2) +
              ε ^ 2 * (expWeight ν q * Evd q)) := by dsimp only [V]; ring
        linarith only [h, heq]
      rw [MeasureTheory.integral_const_mul, integral_add hmuAPJ_int hepsIv_int,
        integral_add hmuAP_int hI_J_int, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, integral_add hI_A_int hI_P_int] at hmono
      exact hmono
    have h8cg_nn : 0 ≤ 8 / cg ^ 2 + 8 / cg :=
      add_nonneg (div_nonneg (by norm_num) (sq_nonneg cg)) (div_nonneg (by norm_num) hcg.le)
    have hK1 : (8 / cg ^ 2 + 8 / cg) ≤ K_sl := by
      rw [hKsl_def]; exact le_mul_of_one_le_right h8cg_nn (le_max_left _ _)
    have hK2 : (8 / cg ^ 2 + 8 / cg) * ((MH + MH ^ 3) * C_diff) ≤ K_sl := by
      rw [hKsl_def]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) h8cg_nn
    have h1 := mul_le_mul_of_nonneg_left hR_int_le
      (mul_nonneg h8cg_nn (add_nonneg hMH_pos.le (pow_nonneg hMH_pos.le 3)))
    have h2 := mul_le_mul_of_nonneg_right hK1 (mul_nonneg (sq_nonneg μ) hIA_nn)
    have h3 := mul_le_mul_of_nonneg_right hK2
      (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg μ) (add_nonneg hIA_nn hIP_nn)) hJ_nn)
        (mul_nonneg (sq_nonneg ε) hIv_nn))
    have h4 : K_sl * (μ ^ 2 * I_A) ≤ K_sl * (μ ^ 2 * (I_A + I_P) + J) :=
      mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg (sq_nonneg μ) hIP_nn, hJ_nn])
        hKsl_pos.le
    have hr1 : (8 / cg ^ 2 + 8 / cg) * (μ ^ 2 * I_A + (MH + MH ^ 3) *
        ∫ q : ℝ, expWeight ν q * ∫ p in (0 : ℝ)..1,
          (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2)) =
        (8 / cg ^ 2 + 8 / cg) * (μ ^ 2 * I_A) +
        (8 / cg ^ 2 + 8 / cg) * (MH + MH ^ 3) * ∫ q : ℝ, expWeight ν q *
          ∫ p in (0 : ℝ)..1, (waveDiffR1 Ω s u₁ u₂ q p ^ 2 + waveDiffR2 Ω s u₁ u₂ q p ^ 2) := by
      ring
    have hr2 : (8 / cg ^ 2 + 8 / cg) * (MH + MH ^ 3) *
        (C_diff * (μ ^ 2 * (I_A + I_P) + J + ε ^ 2 * I_v)) =
        (8 / cg ^ 2 + 8 / cg) * ((MH + MH ^ 3) * C_diff) *
          (μ ^ 2 * (I_A + I_P) + J + ε ^ 2 * I_v) := by ring
    linarith only [hms, h1, h2, h3, h4, hr1, hr2]
  obtain ⟨hE_EA, hE_EP⟩ := diff_EA_EP_integrals_le hμ_pos hμ_le1 hEv₁_nn hEv₂_nn hEvd_nn
    hI_A_int hI_P_int hI_v_int hI_EA_int hI_EP_int hI_J_int hEAd_pt hEPd_pt
  have hE_P' : I_P' ≤ 2 * K_lin ^ 2 * μ ^ 2 * I_A + 2 * I_EP := by
    have h1_int : Integrable (fun q ↦ (2 * K_lin ^ 2 * μ ^ 2) * (expWeight ν q * Ad q ^ 2)) :=
      hI_A_int.const_mul (2 * K_lin ^ 2 * μ ^ 2)
    have h2_int : Integrable (fun q ↦ 2 * (expWeight ν q * EPd q ^ 2)) := hI_EP_int.const_mul 2
    have hadd_int : Integrable (fun q ↦
        (2 * K_lin ^ 2 * μ ^ 2) * (expWeight ν q * Ad q ^ 2) +
          2 * (expWeight ν q * EPd q ^ 2)) := h1_int.add h2_int
    have hmono := integral_mono hI_P'_int hadd_int fun q ↦ by
      have hlin2 : (μ * Ad q - (3 / 2 : ℝ) * β *
          (waveAmp Ω s u₂ q ^ 2 - waveAmp Ω s u₁ q ^ 2)) ^ 2 ≤ K_lin ^ 2 * μ ^ 2 * Ad q ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hlin_pt q) 2
        rw [sq_abs, mul_pow, mul_pow, sq_abs] at h; exact h
      have hpt : P'd q ^ 2 ≤ 2 * K_lin ^ 2 * μ ^ 2 * Ad q ^ 2 + 2 * EPd q ^ 2 := by
        have h0 := sq_nonneg ((μ * Ad q - (3 / 2 : ℝ) * β *
          (waveAmp Ω s u₂ q ^ 2 - waveAmp Ω s u₁ q ^ 2)) - EPd q)
        dsimp only [P'd]; linarith only [h0, hlin2]
      have hm := mul_le_mul_of_nonneg_left hpt (expWeight_nonneg ν q)
      linarith only [hm, show expWeight ν q * (2 * K_lin ^ 2 * μ ^ 2 * Ad q ^ 2 + 2 * EPd q ^ 2) =
        (2 * K_lin ^ 2 * μ ^ 2) * (expWeight ν q * Ad q ^ 2) +
          2 * (expWeight ν q * EPd q ^ 2) by ring]
    rw [integral_add h1_int h2_int, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hE_P : I_P ≤ ν⁻¹ ^ 2 * I_P' :=
    weighted_hardy_real hν_pos hPd_c hP'd_c hPd_bdd hP'd_bdd hdPd (by dsimp only [Pd]; linarith)
  have hE_Aq : I_Aq ≤ (2 / m0Min ^ 2) * (I_P + I_EA) := by
    have hrhs_int : Integrable (fun q ↦
        (2 / m0Min ^ 2) * (expWeight ν q * Pd q ^ 2 + expWeight ν q * EAd q ^ 2)) :=
      (hI_P_int.add hI_EA_int).const_mul (2 / m0Min ^ 2)
    have hmono := integral_mono hI_Aq_int hrhs_int fun q ↦ by
      have hm0_eq : m₀ * Aqd q = Pd q + EAd q := by
        have h1 := hm0Aq₁ q; have h2 := hm0Aq₂ q
        dsimp only [m₀, Aqd, Pd, EAd]; linarith only [h1, h2]
      have hpt : Aqd q ^ 2 ≤ (2 / m0Min ^ 2) * (Pd q ^ 2 + EAd q ^ 2) := by
        have h1 : m₀ ^ 2 * Aqd q ^ 2 ≤ 2 * (Pd q ^ 2 + EAd q ^ 2) := by
          have hsq : m₀ ^ 2 * Aqd q ^ 2 = (Pd q + EAd q) ^ 2 := by
            calc m₀ ^ 2 * Aqd q ^ 2 = (m₀ * Aqd q) ^ 2 := by ring
              _ = (Pd q + EAd q) ^ 2 := by rw [hm0_eq]
          linarith only [sq_nonneg (Pd q - EAd q), hsq]
        have h2 : m0Min ^ 2 * Aqd q ^ 2 ≤ m₀ ^ 2 * Aqd q ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0Min.le hm0_lo 2) (sq_nonneg _)
        have hdiv := div_le_div_of_nonneg_right (h2.trans h1) (pow_pos hm0Min 2).le
        have hl : m0Min ^ 2 * Aqd q ^ 2 / m0Min ^ 2 = Aqd q ^ 2 := by field_simp [hm0Min.ne']
        have hr : 2 * (Pd q ^ 2 + EAd q ^ 2) / m0Min ^ 2 =
            (2 / m0Min ^ 2) * (Pd q ^ 2 + EAd q ^ 2) := by ring
        linarith only [hdiv, hl, hr]
      have hm := mul_le_mul_of_nonneg_left hpt (expWeight_nonneg ν q)
      linarith only [hm, show expWeight ν q * ((2 / m0Min ^ 2) * (Pd q ^ 2 + EAd q ^ 2)) =
        (2 / m0Min ^ 2) * (expWeight ν q * Pd q ^ 2 + expWeight ν q * EAd q ^ 2) by ring]
    rw [MeasureTheory.integral_const_mul, integral_add hI_P_int hI_EA_int] at hmono
    exact hmono
  have hE_J : J ≤ K_V * μ ^ 4 * (2 * I_A + I_Aq + 2 * I_P + I_P') := by
    have hV_loc : ∀ q₀ : ℝ, (∫ q : ℝ, expWeight ν (q - q₀) * V q) ≤ 2 * C_b * μ ^ 4 := fun q₀ ↦ by
      have i1 := integrable_expWeight_shift_mul hν_pos q₀ hEv₁_c
        ⟨C₀ * ε ^ 2, fun q ↦ by rw [abs_of_nonneg (hEv₁_nn q)]; exact hEv₁_bdd q⟩
      have i2 := integrable_expWeight_shift_mul hν_pos q₀ hEv₂_c
        ⟨C₀ * ε ^ 2, fun q ↦ by rw [abs_of_nonneg (hEv₂_nn q)]; exact hEv₂_bdd q⟩
      have heq : (∫ q : ℝ, expWeight ν (q - q₀) * V q) =
          (∫ q : ℝ, expWeight ν (q - q₀) * Ev₁ q) + (∫ q : ℝ, expWeight ν (q - q₀) * Ev₂ q) := by
        rw [← integral_add i1 i2]
        exact integral_congr_ae (Eventually.of_forall fun q ↦ by dsimp only [V]; ring)
      rw [heq]; linarith only [hEv₁_loc q₀, hEv₂_loc q₀]
    have hJA := weighted_local_product_bound hν_pos hV_c hV_nn hV_bdd hV_loc
      hAd_c hAqd_c hAd_bdd hAqd_bdd hdAd
    have hJP := weighted_local_product_bound hν_pos hV_c hV_nn hV_bdd hV_loc
      hPd_c hP'd_c hPd_bdd hP'd_bdd hdPd
    have hJ_split : J = (∫ q : ℝ, expWeight ν q * V q * Ad q ^ 2) +
        (∫ q : ℝ, expWeight ν q * V q * Pd q ^ 2) := by
      rw [← integral_add hI_VA_int hI_VP_int]
      exact integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
    have hA_split : (∫ q : ℝ, expWeight ν q * (2 * Ad q ^ 2 + Aqd q ^ 2)) = 2 * I_A + I_Aq := by
      rw [← MeasureTheory.integral_const_mul, ← integral_add (hI_A_int.const_mul 2) hI_Aq_int]
      exact integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
    have hP_split : (∫ q : ℝ, expWeight ν q * (2 * Pd q ^ 2 + P'd q ^ 2)) = 2 * I_P + I_P' := by
      rw [← MeasureTheory.integral_const_mul, ← integral_add (hI_P_int.const_mul 2) hI_P'_int]
      exact integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
    rw [hA_split] at hJA; rw [hP_split] at hJP
    rw [hKV_def]; linarith only [hJ_split, hJA, hJP]
  have hE_A : I_A ≤ (2 / ν) * Ad 0 ^ 2 + 2 * ν⁻¹ ^ 2 * I_Aq :=
    weighted_hardy_shift_sq hν_pos hAd_c hAqd_c hAd_bdd hAqd_bdd hdAd
  exact ⟨⟨hIA_nn, hIP_nn, hIv_nn, hIP'_nn, hJ_nn⟩,
    ⟨hE_v, hE_EA, hE_EP, hE_P', hE_P, hE_Aq, hE_J, hE_A⟩⟩

/-- **Weighted Hardy contraction for crest-aligned difference systems**: for two small-amplitude
supercritical height solutions $u_1, u_2$ at the same near-critical speed $s$ with
$P_1(0) = P_2(0) = 0$ obeying the uniform orbit bounds $|A_i| \le B_A \mu$,
$|P_i| \le C_b \mu^{3/2}$, and $\int e^{-2\nu|q - q_0|} E_{v,i}(q)\,dq \le C_b \mu^4$, all
exponentially weighted $L^2$ difference norms are controlled by $A_d(0)^2$. -/
theorem critical_diff_contraction {mH MH m0Min cg B_A C_b : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) (hcg : 0 < cg)
    (hBA : 0 < B_A) (hCb : 0 < C_b) :
    ∃ μ_con ε_con C_d : ℝ, 0 < μ_con ∧ μ_con ≤ 1 ∧ 0 < ε_con ∧
      ε_con ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) ∧ 0 < C_d ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ}, ContinuousOn ω (Icc (0 : ℝ) 1) → ∀ {s : ℝ},
        IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s →
        (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s →
        laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1 →
        (∀ p ∈ Icc (0 : ℝ) 1,
          mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
            laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH) →
        m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s →
        cg * (laminarDispersionIntegral (vorticityPrimitive ω) s *
          ∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) ≤ 1 / 2 →
        cg * (1 + (∫ p in (0 : ℝ)..1, (laminarDerivProfile (vorticityPrimitive ω) s p)⁻¹) /
          criticalModeNorm (vorticityPrimitive ω) s) ≤ 1 / 2 →
        0 < criticalExcess (vorticityPrimitive ω) s →
        criticalExcess (vorticityPrimitive ω) s ≤ μ_con →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_con →
        ∀ {u₁ u₂ : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₁ →
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) u₂ →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |u₁ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₁ q p| +
            |stripDerivP u₁ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |u₂ q p - laminarHeightProfile (vorticityPrimitive ω) s p| + |stripDerivQ u₂ q p| +
            |stripDerivP u₂ q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        waveMomentum (vorticityPrimitive ω) s u₁ 0 = 0 →
        waveMomentum (vorticityPrimitive ω) s u₂ 0 = 0 →
        (∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₁ q| ≤
          B_A * criticalExcess (vorticityPrimitive ω) s) →
        (∀ q : ℝ, |waveAmp (vorticityPrimitive ω) s u₂ q| ≤
          B_A * criticalExcess (vorticityPrimitive ω) s) →
        (∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₁ q| ≤
          C_b * criticalExcess (vorticityPrimitive ω) s *
            Real.sqrt (criticalExcess (vorticityPrimitive ω) s)) →
        (∀ q : ℝ, |waveMomentum (vorticityPrimitive ω) s u₂ q| ≤
          C_b * criticalExcess (vorticityPrimitive ω) s *
            Real.sqrt (criticalExcess (vorticityPrimitive ω) s)) →
        (∀ q₀ : ℝ, (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          waveTransverseEnergy (vorticityPrimitive ω) s u₁ q) ≤
            C_b * criticalExcess (vorticityPrimitive ω) s ^ 4) →
        (∀ q₀ : ℝ, (∫ q : ℝ, expWeight (cg / 4) (q - q₀) *
          waveTransverseEnergy (vorticityPrimitive ω) s u₂ q) ≤
            C_b * criticalExcess (vorticityPrimitive ω) s ^ 4) →
        let Ω := vorticityPrimitive ω
        let ν := cg / 4
        let μ := criticalExcess Ω s
        let Ad := fun q ↦ waveAmp Ω s u₂ q - waveAmp Ω s u₁ q
        let Pd := fun q ↦ waveMomentum Ω s u₂ q - waveMomentum Ω s u₁ q
        let EAd := fun q ↦ waveAmpError Ω s u₂ q - waveAmpError Ω s u₁ q
        let EPd := fun q ↦ waveMomError Ω s u₂ q - waveMomError Ω s u₁ q
        let Aqd := fun q ↦ centerAmp Ω s (stripDerivQ u₂) q - centerAmp Ω s (stripDerivQ u₁) q
        let Ev₁ := waveTransverseEnergy Ω s u₁
        let Ev₂ := waveTransverseEnergy Ω s u₂
        let Evd := waveDiffTransverseEnergy Ω s u₁ u₂
        (∫ q : ℝ, expWeight ν q * Ad q ^ 2) ≤ (4 / ν) * Ad 0 ^ 2 ∧
        (∫ q : ℝ, expWeight ν q * Pd q ^ 2) ≤ C_d * μ ^ 2 * Ad 0 ^ 2 ∧
        (∫ q : ℝ, expWeight ν q * Evd q) ≤ C_d * μ ^ 2 * Ad 0 ^ 2 ∧
        (∫ q : ℝ, expWeight ν q * EAd q ^ 2) ≤ C_d * μ ^ 2 * Ad 0 ^ 2 ∧
        (∫ q : ℝ, expWeight ν q * EPd q ^ 2) ≤ C_d * μ ^ 2 * Ad 0 ^ 2 ∧
        (∫ q : ℝ, expWeight ν q * Aqd q ^ 2) ≤ C_d * μ ^ 2 * Ad 0 ^ 2 ∧
        (∫ q : ℝ, expWeight ν q * (Ev₁ q + Ev₂ q) * (Ad q ^ 2 + Pd q ^ 2)) ≤
          C_d * μ ^ 4 * Ad 0 ^ 2 := by
  obtain ⟨C₀, _, hbasic⟩ := single_wave_basic_bounds hmH hMH hm0Min
  obtain ⟨C_diff, hCdiff_pos, hdiff⟩ :=
    PaperLib.WaterWave.diff_slice_R_EA_EP_bounds (C_b := C_b) hmH hMH hm0Min one_pos hBA
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let ν : ℝ := cg / 4
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith only [hcg]
  have hν_inv_sq : 0 < ν⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hν_pos)
  let K_lin : ℝ := 1 + 24 * MH ^ 5 * B_A
  let K_sl : ℝ := (8 / cg ^ 2 + 8 / cg) * max 1 ((MH + MH ^ 3) * C_diff)
  let K_V : ℝ := Real.exp (4 * ν) * (2 * C_b)
  have hKlin_pos : 0 < K_lin :=
    add_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (pow_pos hMH_pos 5)) hBA)
  have hKsl_pos : 0 < K_sl :=
    mul_pos (add_pos (div_pos (by norm_num) (sq_pos_of_pos hcg)) (div_pos (by norm_num) hcg))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hKV_pos : 0 < K_V := mul_pos (Real.exp_pos _) (mul_pos (by norm_num) hCb)
  let C_P' : ℝ := 2 * K_lin ^ 2 + 24 * C_diff ^ 2
  let K_1 : ℝ := C_P' * (1 + 8 * K_sl)
  let K_EA : ℝ := 6 * C_diff ^ 2 * (1 + 4 * K_sl)
  let K_Aq : ℝ := (2 / m0Min ^ 2) * (2 * ν⁻¹ ^ 2 * K_1 + 2 * K_EA)
  let K_tot : ℝ := K_Aq + 4 * ν⁻¹ ^ 2 * K_1 + 2 * K_1
  let K_J : ℝ := 2 * K_V * (2 + K_tot)
  let C_d : ℝ := (4 / ν) * (K_J + 2 * ν⁻¹ ^ 2 * K_1 * (1 + K_J) +
    8 * K_sl * (1 + K_J) + 2 * K_EA * (1 + K_J) +
    24 * C_diff ^ 2 * (1 + 8 * K_sl) * (1 + K_J) + K_Aq * (1 + K_J))
  have h1_8Ksl : 0 < 1 + 8 * K_sl := by linarith only [hKsl_pos]
  have h1_4Ksl : 0 < 1 + 4 * K_sl := by linarith only [hKsl_pos]
  have hCP'_pos : 0 < C_P' :=
    add_pos (mul_pos (by norm_num) (sq_pos_of_pos hKlin_pos))
      (mul_pos (by norm_num) (sq_pos_of_pos hCdiff_pos))
  have hK1_pos : 0 < K_1 := mul_pos hCP'_pos h1_8Ksl
  have hKEA_pos : 0 < K_EA :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hCdiff_pos)) h1_4Ksl
  have hKAq_pos : 0 < K_Aq :=
    mul_pos (div_pos (by norm_num) (sq_pos_of_pos hm0Min))
      (add_pos (mul_pos (mul_pos (by norm_num) hν_inv_sq) hK1_pos)
        (mul_pos (by norm_num) hKEA_pos))
  have hKtot_pos : 0 < K_tot :=
    add_pos (add_pos hKAq_pos (mul_pos (mul_pos (by norm_num) hν_inv_sq) hK1_pos))
      (mul_pos (by norm_num) hK1_pos)
  have hKJ_pos : 0 < K_J :=
    mul_pos (mul_pos (by norm_num) hKV_pos) (by linarith only [hKtot_pos])
  have h1_KJ : 0 < 1 + K_J := by linarith only [hKJ_pos]
  have hCd_pos : 0 < C_d :=
    mul_pos (div_pos (by norm_num) hν_pos)
      (add_pos (add_pos (add_pos (add_pos (add_pos hKJ_pos
        (mul_pos (mul_pos (mul_pos (by norm_num) hν_inv_sq) hK1_pos) h1_KJ))
        (mul_pos (mul_pos (by norm_num) hKsl_pos) h1_KJ))
        (mul_pos (mul_pos (by norm_num) hKEA_pos) h1_KJ))
        (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hCdiff_pos)) h1_8Ksl) h1_KJ))
        (mul_pos hKAq_pos h1_KJ))
  let ε_cap : ℝ := min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4))
  have hε_cap_pos : 0 < ε_cap := lt_min (half_pos hmH) (lt_min zero_lt_one (by positivity))
  let ε_con : ℝ := min ε_cap (Real.sqrt (1 / (2 * K_sl)))
  have hε_con_pos : 0 < ε_con :=
    lt_min hε_cap_pos (Real.sqrt_pos.mpr (div_pos zero_lt_one (mul_pos (by norm_num) hKsl_pos)))
  have hε_con_le : ε_con ≤ ε_cap := min_le_left _ _
  let μ_con : ℝ := min 1 (min (1 / (2 * K_1 * ν⁻¹ ^ 2))
    (min (1 / (2 * K_V * K_tot)) (1 / (4 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J)))))
  have hμ_con_pos : 0 < μ_con :=
    lt_min zero_lt_one
      (lt_min (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hK1_pos) hν_inv_sq))
        (lt_min (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hKV_pos) hKtot_pos))
          (div_pos zero_lt_one
            (mul_pos (mul_pos (mul_pos (by norm_num) hν_inv_sq) hKAq_pos) h1_KJ))))
  have hμ_con_le1 : μ_con ≤ 1 := min_le_left _ _
  refine ⟨μ_con, ε_con, C_d, hμ_con_pos, hμ_con_le1, hε_con_pos, hε_con_le, hCd_pos, ?_⟩
  intro γ ω hω s hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_hi ε hε₀ hε_hi
    u₁ u₂ hu₁ hu₂ hsmall₁ hsmall₂ hP₁0 hP₂0 hA₁_orb hA₂_orb hP₁_orb hP₂_orb hEv₁_loc hEv₂_loc
  dsimp only
  have hε_cap' : ε ≤ ε_cap := hε_hi.trans hε_con_le
  have hε_le1 : ε ≤ 1 := hε_cap'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_le1 : criticalExcess (vorticityPrimitive ω) s ≤ 1 := hμ_hi.trans hμ_con_le1
  have hdiff_q := fun q ↦ hdiff ⟨hω, hs, hmH, hMH, one_pos, hHp_b, hI_lo, hμ_pos, hμ_le1⟩
    hI_hi hm0_lo hε₀ hε_cap' hu₁ hu₂ hsmall₁ hsmall₂ hA₁_orb hA₂_orb hP₁_orb hP₂_orb q
  obtain ⟨⟨hIA_nn, hIP_nn, hIv_nn, hIP'_nn, hJ_nn⟩,
      ⟨hE_v, hE_EA, hE_EP, hE_P', hE_P, hE_Aq, hE_J, hE_A⟩⟩ :=
    diff_contraction_eight_bounds hmH hMH hm0Min hcg hCdiff_pos hKsl_pos rfl rfl rfl
      hω hs hI_lo hI_hi hHp_b hm0_lo hcg1 hcg2 hμ_pos hμ_le1 hε₀ hε_cap'
      hu₁ hu₂ hsmall₁ hsmall₂ hP₁0 hP₂0 hA₁_orb hA₂_orb hP₁_orb hP₂_orb hEv₁_loc hEv₂_loc
      (fun q ↦ (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hu₁ hsmall₁ q).2.2.1)
      (fun q ↦ (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hu₂ hsmall₂ q).2.2.1)
      (fun q ↦ (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hu₁ hsmall₁ q).2.2.2.2.1)
      (fun q ↦ (hbasic hω hs hI_lo hI_hi hHp_b hm0_lo hε₀ hε_cap' hu₂ hsmall₂ q).2.2.2.2.1)
      (fun q ↦ (hdiff_q q).2.1) (fun q ↦ (hdiff_q q).2.2.1) (fun q ↦ (hdiff_q q).2.2.2)
  have hε_sl : K_sl * ε ^ 2 ≤ 1 / 2 := by
    have h1 : ε ≤ Real.sqrt (1 / (2 * K_sl)) := hε_hi.trans (min_le_right _ _)
    have h2 := pow_le_pow_left₀ hε₀.le h1 2
    rw [Real.sq_sqrt (div_nonneg zero_le_one (mul_nonneg (by norm_num) hKsl_pos.le))] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hKsl_pos.le
    have hr : K_sl * (1 / (2 * K_sl)) = 1 / 2 := by field_simp [hKsl_pos.ne']
    linarith only [h3, hr]
  have hμ1 : K_1 * ν⁻¹ ^ 2 * criticalExcess (vorticityPrimitive ω) s ≤ 1 / 2 := by
    have h1 : criticalExcess (vorticityPrimitive ω) s ≤ 1 / (2 * K_1 * ν⁻¹ ^ 2) :=
      hμ_hi.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK1_pos.le hν_inv_sq.le)
    have hr : K_1 * ν⁻¹ ^ 2 * (1 / (2 * K_1 * ν⁻¹ ^ 2)) = 1 / 2 := by
      field_simp [hK1_pos.ne', hν_pos.ne']
    linarith only [h2, hr]
  have hμ2 : K_V * K_tot * criticalExcess (vorticityPrimitive ω) s ≤ 1 / 2 := by
    have h1 : criticalExcess (vorticityPrimitive ω) s ≤ 1 / (2 * K_V * K_tot) :=
      hμ_hi.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hKV_pos.le hKtot_pos.le)
    have hr : K_V * K_tot * (1 / (2 * K_V * K_tot)) = 1 / 2 := by
      field_simp [hKV_pos.ne', hKtot_pos.ne']
    linarith only [h2, hr]
  have hμ3 : 2 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J) * criticalExcess (vorticityPrimitive ω) s ≤ 1 / 2 := by
    have h1 : criticalExcess (vorticityPrimitive ω) s ≤ 1 / (4 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J)) :=
      hμ_hi.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν_inv_sq.le)
        hKAq_pos.le) h1_KJ.le)
    have hr : 2 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J) * (1 / (4 * ν⁻¹ ^ 2 * K_Aq * (1 + K_J))) = 1 / 2 := by
      have hne : 1 + K_J ≠ 0 := h1_KJ.ne'
      field_simp [hν_pos.ne', hKAq_pos.ne', hne]; ring
    linarith only [h2, hr]
  exact contraction_linear_alg hν_pos hm0Min hμ_pos hμ_le1 hε₀ hε_le1
    hCdiff_pos hKlin_pos hKsl_pos hKV_pos rfl rfl rfl rfl rfl rfl rfl
    hIA_nn hIP_nn hIv_nn hIP'_nn hJ_nn
    hε_sl hE_v hE_EA hE_EP hE_P' hE_P hE_Aq hE_J hE_A hμ1 hμ2 hμ3

end DifferenceContraction

end WaterWave
