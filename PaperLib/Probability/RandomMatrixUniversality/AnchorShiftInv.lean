/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BulkResReduction
public import PaperLib.Probability.RandomMatrixUniversality.BlockShiftTV
public import PaperLib.Probability.RandomMatrixUniversality.SubblockCmp

/-!
# Anchor Shift Invariance for Centered Bulk Blocks

Combines `BlockShiftInv`, `BlockResCap`, `BlockShiftTV`, and `SubblockCmp` to prove
`exists_N0_centeredBlock_anchor_shift_invariance`, discharging the `hShift` hypothesis of
`bulk_goe_correlation_universality_of_anchor_shift_invariance`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open TauCeti.Probability Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

private lemma exists_nat_rpow_neg_le_asi {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  by_cases hC : C ≤ 0
  · refine ⟨1, le_rfl, fun N _ ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg N) α)).trans hε.le
  · push Not at hC
    have hten : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ α) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -α)).comp
        tendsto_natCast_atTop_atTop |>.const_mul C
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hten.eventually (Iic_mem_nhds hε))
    exact ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ hN₀ N ((le_max_right _ _).trans hN)⟩

private lemma centeredBlock_wall_sep {E E' C_err α : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (_hCE : 0 ≤ C_err) (hα_lo : -(1 : ℝ) ≤ α) (_hα : α < -(3 / 4 : ℝ)) {N a K : ℕ}
    (hN1 : 1 ≤ N) (ha : 1 ≤ a) (hN : a + K < N)
    (hK_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ))
    (hK4 : 4 ≤ K) {R : ℝ} (_hR : 0 ≤ R)
    (hmid : |classicalIncLoc N ⟨a + K / 2, by omega⟩ - E| ≤
      4 / (stdSemicircleDensity E * (N : ℝ)))
    (hE' : |E' - E| ≤ C_err * (N : ℝ) ^ α)
    (hsmall : (C_err + 4 / stdSemicircleDensity E) * (N : ℝ) ^ (α + 3 / 4 : ℝ) +
      (1 / 4 : ℝ) + R / stdSemicircleDensity E * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2) :
    (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * stdSemicircleDensity E) ≤
      min (E' - classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockRightIdx hN).1 - E') := by
  let ρ₀ := stdSemicircleDensity E
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hK3_L : (K : ℝ) / 3 ≤
      ((a + K / 2 : ℕ) : ℝ) - ((blockLeftIdx ha hN).1.val : ℝ) := by
    rw [blockLeftIdx_def]; dsimp
    rw [Nat.cast_add, Nat.cast_sub ha, Nat.cast_one]
    have h1 : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
    have hK4' : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
    linarith
  have hK3_R : (K : ℝ) / 3 ≤ ((blockRightIdx hN).1.val : ℝ) - ((a + K / 2 : ℕ) : ℝ) := by
    rw [blockRightIdx_def]; dsimp
    rw [Nat.cast_add, Nat.cast_add]
    have h1 : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.mul_div_le K 2
    have hK4' : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
    linarith
  have hspL := classicalIncLoc_sub_ge_real
    (show (blockLeftIdx ha hN).1 ≤ ⟨a + K / 2, by omega⟩ by
      rw [Fin.le_def, blockLeftIdx_def]; dsimp; omega)
  have hspR := classicalIncLoc_sub_ge_real
    (show ⟨a + K / 2, by omega⟩ ≤ (blockRightIdx hN).1 by
      rw [Fin.le_def, blockRightIdx_def]; dsimp; omega)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrel : (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) := by
    symm; rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; norm_num
  have hgapL : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N ⟨a + K / 2, by omega⟩ - classicalIncLoc N (blockLeftIdx ha hN).1 := by
    have h1 : Real.pi * ((K : ℝ) / 3 / (N : ℝ)) ≤
        classicalIncLoc N ⟨a + K / 2, by omega⟩ - classicalIncLoc N (blockLeftIdx ha hN).1 :=
      le_trans (by gcongr) hspL
    calc (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
        = 3 * (((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 3 / (N : ℝ)) := by rw [hrel]; ring
      _ ≤ Real.pi * ((K : ℝ) / 3 / (N : ℝ)) := by gcongr
      _ ≤ _ := h1
  have hgapR : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N ⟨a + K / 2, by omega⟩ := by
    have h1 : Real.pi * ((K : ℝ) / 3 / (N : ℝ)) ≤
        classicalIncLoc N (blockRightIdx hN).1 - classicalIncLoc N ⟨a + K / 2, by omega⟩ :=
      le_trans (by gcongr) hspR
    calc (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
        = 3 * (((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 3 / (N : ℝ)) := by rw [hrel]; ring
      _ ≤ Real.pi * ((K : ℝ) / 3 / (N : ℝ)) := by gcongr
      _ ≤ _ := h1
  have hN34_pos : 0 < (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have hpow_α : (N : ℝ) ^ α =
      (N : ℝ) ^ (α + 3 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hpow_1 : (N : ℝ) ^ (-(1 : ℝ)) =
      (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hpow_mid : (4 / ρ₀) / (N : ℝ) ≤ (4 / ρ₀) * (N : ℝ) ^ (α + 3 / 4 : ℝ) *
      (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hN_le : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le h1_le_N hα_lo
    calc (4 / ρ₀) / (N : ℝ) = (4 / ρ₀) * (N : ℝ) ^ (-(1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ ≤ (4 / ρ₀) * (N : ℝ) ^ α := by gcongr
      _ = (4 / ρ₀) * (N : ℝ) ^ (α + 3 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [hpow_α, mul_assoc]
  have hR_eq : R / ((N : ℝ) * ρ₀) =
      (R / ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    calc R / ((N : ℝ) * ρ₀) = (R / ρ₀) * (N : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = _ := by rw [hpow_1]; ring
  have hmid' : |classicalIncLoc N ⟨a + K / 2, by omega⟩ - E| ≤ (4 / ρ₀) / (N : ℝ) := by
    simpa only [ρ₀, div_div] using hmid
  have hdiff : |E' - classicalIncLoc N ⟨a + K / 2, by omega⟩| +
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have htri := abs_sub_le E' E (classicalIncLoc N ⟨a + K / 2, by omega⟩)
    rw [abs_sub_comm E (classicalIncLoc N ⟨a + K / 2, by omega⟩)] at htri
    have hsum : |E' - classicalIncLoc N ⟨a + K / 2, by omega⟩| +
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) ≤
        ((C_err + 4 / ρ₀) * (N : ℝ) ^ (α + 3 / 4 : ℝ) + (1 / 4 : ℝ) +
          R / ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      calc |E' - classicalIncLoc N ⟨a + K / 2, by omega⟩| +
            (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀)
          ≤ (C_err * (N : ℝ) ^ α + (4 / ρ₀) / (N : ℝ)) +
              (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) := by
            linarith
        _ ≤ C_err * (N : ℝ) ^ (α + 3 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
              (4 / ρ₀) * (N : ℝ) ^ (α + 3 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
              (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
              (R / ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [hpow_α, ← mul_assoc, hR_eq]
            exact add_le_add (add_le_add (add_le_add le_rfl hpow_mid) le_rfl) le_rfl
        _ = _ := by ring
    exact hsum.trans (mul_le_mul_of_nonneg_right hsmall hN34_pos.le)
  have h1 : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) ≤
      E' - classicalIncLoc N (blockLeftIdx ha hN).1 := by
    have := (abs_le.mp (show |E' - classicalIncLoc N ⟨a + K / 2, by omega⟩| ≤
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) - R / ((N : ℝ) * ρ₀) by linarith)).1
    linarith
  have h2 : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) ≤
      classicalIncLoc N (blockRightIdx hN).1 - E' := by
    have := (abs_le.mp (show |E' - classicalIncLoc N ⟨a + K / 2, by omega⟩| ≤
      (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) - R / ((N : ℝ) * ρ₀) by linarith)).2
    linarith
  exact le_min h1 h2

private lemma centeredBlock_eig_E_bound {N a K : ℕ} (hN1 : 1 ≤ N) (hN : a + K < N)
    (hK1 : 1 ≤ K) {κ' κ₀ E C_sp C_mid : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hκ₀_le : κ₀ ≤ κ' / 2)
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hK_ub : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hCsp_eq : C_sp = 2 * Real.pi / Real.sqrt κ₀) (hCsp_nn : 0 ≤ C_sp)
    (hCmid_nn : 0 ≤ C_mid)
    (hmid : |classicalIncLoc N ⟨a + K / 2, by omega⟩ - E| ≤ C_mid / (N : ℝ)) (j : Fin K) :
    |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤
      (C_mid + C_sp) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let jmid : Fin N := ⟨a + K / 2, by omega⟩
  have hκ_mul_L : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (hκ₀_le.trans (by linarith [hκ'.1])) hN_pos.le
  have hκ_mul_R : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [hκ'.1]) hN_pos.le
  have hj_L : κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) := by
    rw [blockIdx_def]; dsimp
    have h1 : (a : ℝ) + 1 ≤ ((a + j.val : ℕ) : ℝ) + 1 := by push_cast; linarith
    linarith
  have hj_R : ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
    rw [blockIdx_def]; dsimp
    have hj_lt : ((a + j.val : ℕ) : ℝ) + 1 ≤ ((a + K : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a + j.val + 1 ≤ a + K)
    linarith
  have hmid_L : κ₀ * (N : ℝ) ≤ (jmid.val + 1 : ℝ) := by
    dsimp only [jmid]
    have h1 : (a : ℝ) + 1 ≤ ((a + K / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : a + 1 ≤ a + K / 2 + 1)
    linarith
  have hmid_R : (jmid.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
    dsimp only [jmid]
    have hle : ((a + K / 2 : ℕ) : ℝ) + 1 ≤ ((a + K : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a + K / 2 + 1 ≤ a + K)
    linarith
  have hsp_j : |classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N jmid| ≤
      C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hrel : (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) := by
      symm; rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
      congr 1; norm_num
    rcases le_total (blockIdx (le_of_lt hN) j) jmid with hle | hle
    · have hdiff : (jmid.val - (blockIdx (le_of_lt hN) j).val : ℕ) ≤ K := by
        rw [blockIdx_def]; dsimp only [jmid]; omega
      have h1 := classicalIncLoc_sub_le_bulk hN1 hκ₀ hle hj_L hmid_R
      rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
      have hdiff_r : ((jmid.val - (blockIdx (le_of_lt hN) j).val : ℕ) : ℝ) ≤
          (N : ℝ) ^ (1 / 4 : ℝ) := le_trans (by exact_mod_cast hdiff) hK_ub
      calc classicalIncLoc N jmid - classicalIncLoc N (blockIdx (le_of_lt hN) j)
          ≤ (2 * Real.pi / Real.sqrt κ₀) *
              ((jmid.val - (blockIdx (le_of_lt hN) j).val : ℕ) : ℝ) / (N : ℝ) := h1
        _ = C_sp * (((jmid.val - (blockIdx (le_of_lt hN) j).val : ℕ) : ℝ) / (N : ℝ)) := by
            rw [← hCsp_eq, mul_div_assoc]
        _ ≤ C_sp * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by gcongr
        _ = C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hrel]
    · have hdiff : ((blockIdx (le_of_lt hN) j).val - jmid.val : ℕ) ≤ K := by
        rw [blockIdx_def]; dsimp only [jmid]; omega
      have h1 := classicalIncLoc_sub_le_bulk hN1 hκ₀ hle hmid_L hj_R
      rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
      have hdiff_r : (((blockIdx (le_of_lt hN) j).val - jmid.val : ℕ) : ℝ) ≤
          (N : ℝ) ^ (1 / 4 : ℝ) := le_trans (by exact_mod_cast hdiff) hK_ub
      calc classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N jmid
          ≤ (2 * Real.pi / Real.sqrt κ₀) *
              (((blockIdx (le_of_lt hN) j).val - jmid.val : ℕ) : ℝ) / (N : ℝ) := h1
        _ = C_sp * ((((blockIdx (le_of_lt hN) j).val - jmid.val : ℕ) : ℝ) / (N : ℝ)) := by
            rw [← hCsp_eq, mul_div_assoc]
        _ ≤ C_sp * ((N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by gcongr
        _ = C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hrel]
  have hmid_rpow : |classicalIncLoc N jmid - E| ≤ C_mid * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have h1N : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_N (by norm_num)
    calc |classicalIncLoc N jmid - E| ≤ C_mid / (N : ℝ) := hmid
      _ = C_mid * (N : ℝ) ^ (-(1 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ ≤ C_mid * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by gcongr
  have htri := abs_sub_le (classicalIncLoc N (blockIdx (le_of_lt hN) j))
    (classicalIncLoc N jmid) E
  calc |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E|
      ≤ C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_mid * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith
    _ = (C_mid + C_sp) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring

private lemma centeredBlock_a'_bounds {E κ' τ C_m : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hκ'_eq : κ' = centeredBulkMargin E (1 / 3))
    (hτ_pos : 0 < τ) (hCm_nn : 0 ≤ C_m) {N : ℕ} (hN1 : 1 ≤ N) (m : ℤ)
    (hm_bd : |((m : ℤ) : ℝ)| ≤ C_m * (N : ℝ) ^ (4 * τ))
    (ha'_sm : (C_m + 3) * (N : ℝ) ^ ((-(1 : ℝ) + 4 * τ)) ≤ κ' / 2)
    (hK14 : (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ κ' / 2)
    (hK_ub : (centeredBlockK (3 / 4) (1 / 4) N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E
    let K := centeredBlockK (3 / 4) (1 / 4) N
    let a' : ℕ := ((a : ℤ) + m).toNat
    (a' : ℤ) = (a : ℤ) + m ∧ 1 ≤ a' ∧ κ' * (N : ℝ) ≤ (a' : ℝ) + 1 ∧
      ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) ∧ a' + K < N := by
  intro a K a'
  let p₀ := cdf (semicircleReal 0 1) E
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN4τ_pow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) = (N : ℝ) ^ (4 * τ) := by
    rw [← Real.rpow_add_one hN_pos.ne']; congr 1; ring
  have hN14_pow : (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add_one hN_pos.ne']; congr 1; norm_num
  have ha_cdf_lo : 3 * κ' * (N : ℝ) ≤ p₀ * (N : ℝ) := by
    have : 3 * κ' ≤ p₀ := by
      rw [hκ'_eq, centeredBulkMargin_def]
      linarith [min_le_left ((1 / 3 : ℝ) * p₀) ((1 / 3 : ℝ) * (1 - p₀))]
    exact mul_le_mul_of_nonneg_right this hN_pos.le
  have ha_cdf_hi : p₀ * (N : ℝ) ≤ (1 - 3 * κ') * (N : ℝ) := by
    have : 3 * κ' ≤ 1 - p₀ := by
      rw [hκ'_eq, centeredBulkMargin_def]
      linarith [min_le_right ((1 / 3 : ℝ) * p₀) ((1 / 3 : ℝ) * (1 - p₀))]
    exact mul_le_mul_of_nonneg_right (by linarith) hN_pos.le
  have h1_pow : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) := Real.one_le_rpow h1_le_N (by positivity)
  have hm_half_κ' : |((m : ℤ) : ℝ)| + 2 ≤ (κ' / 2) * (N : ℝ) := by
    calc |((m : ℤ) : ℝ)| + 2 ≤ (C_m + 3) * (N : ℝ) ^ (4 * τ) := by linarith [hm_bd]
      _ ≤ (κ' / 2) * (N : ℝ) := by
          rw [← hN4τ_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ha'_sm hN_pos.le
  have hKN : (K : ℝ) ≤ (κ' / 2) * (N : ℝ) := by
    calc (K : ℝ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) := by rw [hN14_pow]; exact hK_ub
      _ ≤ (κ' / 2) * (N : ℝ) := mul_le_mul_of_nonneg_right hK14 hN_pos.le
  have h1_sm : (1 : ℝ) ≤ (κ' / 2) * (N : ℝ) := by
    have hCm1 : (1 : ℝ) ≤ C_m + 3 := by linarith
    have hCm3 : (1 : ℝ) ≤ (C_m + 3) * (N : ℝ) ^ (4 * τ) :=
      one_le_mul_of_one_le_of_one_le hCm1 h1_pow
    calc (1 : ℝ) ≤ (C_m + 3) * (N : ℝ) ^ (4 * τ) := hCm3
      _ ≤ (κ' / 2) * (N : ℝ) := by
          rw [← hN4τ_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ha'_sm hN_pos.le
  have hfl_lo : p₀ * (N : ℝ) - 1 < (Nat.floor (p₀ * (N : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (p₀ * (N : ℝ))]
  have hfl_hi : (Nat.floor (p₀ * (N : ℝ)) : ℝ) ≤ p₀ * (N : ℝ) :=
    Nat.floor_le (mul_nonneg (cdf_semicircleReal_zero_one_mem_Ioo hE).1.le hN_pos.le)
  have hK2_le : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) / 2 := by
    have : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.mul_div_le K 2
    linarith
  have hK2_ge : (K : ℝ) - 1 ≤ 2 * ((K / 2 : ℕ) : ℝ) := by
    have h : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
    linarith
  have hK_ge2 : K / 2 ≤ Nat.floor (p₀ * (N : ℝ)) := by
    exact_mod_cast (by linarith : ((K / 2 : ℕ) : ℝ) ≤ (Nat.floor (p₀ * (N : ℝ)) : ℝ))
  have ha_eq : (a : ℝ) = (Nat.floor (p₀ * (N : ℝ)) : ℝ) - (K / 2 : ℕ) := by
    change (centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E : ℝ) = _
    rw [centeredBlockA_def, Nat.cast_sub hK_ge2]
  have ha_center_lo : (2 * κ') * (N : ℝ) ≤ (a : ℝ) := by linarith
  have ha_center_hi : ((a + K : ℕ) : ℝ) ≤ (1 - 2 * κ') * (N : ℝ) := by
    rw [Nat.cast_add]; linarith
  have hm_abs := abs_le.mp (show |(m : ℝ)| ≤ (κ' / 2) * (N : ℝ) - 2 by linarith)
  have hκN : 0 ≤ κ' * (N : ℝ) := mul_nonneg hκ'.1.le hN_pos.le
  have ha'_int : (a' : ℤ) = (a : ℤ) + m := by
    have hpos_int : (1 : ℤ) ≤ (a : ℤ) + m := by
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (a : ℝ) + (m : ℝ))
    dsimp only [a']; omega
  have ha'eq : (a' : ℝ) = (a : ℝ) + (m : ℝ) := by exact_mod_cast ha'_int
  have ha' : 1 ≤ a' := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (a' : ℝ))
  have ha'_lo : κ' * (N : ℝ) ≤ (a' : ℝ) + 1 := by linarith
  have ha'K_hi : ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) := by
    rw [Nat.cast_add]; rw [Nat.cast_add] at ha_center_hi; linarith
  have hN' : a' + K < N := by
    have : 0 < κ' * (N : ℝ) := mul_pos hκ'.1 hN_pos
    exact_mod_cast (by linarith : ((a' + K : ℕ) : ℝ) < (N : ℝ))
  exact ⟨ha'_int, ha', ha'_lo, ha'K_hi, hN'⟩

private lemma abs_sub_le_five_eps {x0 x1 x2 x3 x4 x5 ε5 ε : ℝ}
    (h1 : |x4 - x5| ≤ ε5) (h2 : |x4 - x3| ≤ ε5) (h3 : |x2 - x3| ≤ ε5)
    (h4 : |x2 - x1| ≤ ε5) (h5 : |x0 - x1| ≤ ε5) (hsum : 5 * ε5 = ε) :
    |x0 - x5| ≤ ε := by
  rw [abs_sub_comm x2 x1] at h4
  rw [abs_sub_comm x4 x3] at h2
  have t1 := abs_sub_le x0 x1 x2
  have t2 := abs_sub_le x2 x3 x4
  have t3 := abs_sub_le x0 x2 x4
  have t4 := abs_sub_le x0 x4 x5
  linarith only [h1, h2, h3, h4, h5, t1, t2, t3, t4, hsum]

/-- Anchor shift invariance on centered bulk blocks at classical exterior configurations,
matching the `hShift` hypothesis of `bulk_goe_correlation_universality_of_anchor_shift_invariance`.
-/
theorem exists_N0_centeredBlock_anchor_shift_invariance {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2)
    (k' : ℕ) (hk' : 1 ≤ k') {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    {C_E : ℝ} (hCE : 0 < C_E) {ε : ℝ} (hε : 0 < ε) :
    let τ : ℝ := 1 / (1000 * ((k' : ℝ) + 10))
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E
      let K := centeredBlockK (3 / 4) (1 / 4) N
      let M_res : ℝ := (N : ℝ) ^ (5 * τ)
      let ρ₀ := stdSemicircleDensity E
      ∃ (ha : 1 ≤ a) (hN : a + K < N) (y₀ : BlockExt N a K → ℝ),
        y₀ ∈ extRigidEvent N a K τ ∧
        ∀ (x : Fin k' → ℝ), (∀ r, |x r| ≤ R) →
        ∀ E₁ : ℝ, |E₁ - E| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
          |(∫ u, blockResProd ρ₀ N K k' x η M_res E₁ u
                ∂(goeCondBlockMeasure ha hN y₀)) -
           (∫ u, blockResProd ρ₀ N K k' x η M_res E u
                ∂(goeCondBlockMeasure ha hN y₀))| ≤
            ε := by
  intro τ
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_le : τ ≤ 1 / 1000 := by
    dsimp only [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ (k' : ℝ) by positivity]
  have hkτ : (k' : ℝ) * τ ≤ 1 / 1000 := by
    dsimp only [τ]
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ (k' : ℝ) by positivity]
  let κ' := centeredBulkMargin E (1 / 3)
  let ρ₀ := stdSemicircleDensity E
  have hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2) := centeredBulkMargin_mem_Ioo hE (by norm_num)
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE
  let κ₀ : ℝ := min (κ' / 2) (min (2 + E) (2 - E))
  have hκ₀_pos : 0 < κ₀ :=
    lt_min (by linarith [hκ'.1]) (lt_min (by linarith [hE.1]) (by linarith [hE.2]))
  have hκ₀_le : κ₀ ≤ κ' / 2 := min_le_left _ _
  have hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨hκ₀_pos, lt_of_le_of_lt hκ₀_le (by linarith [hκ'.2])⟩
  let C_sp : ℝ := 2 * Real.pi / Real.sqrt κ₀
  let C_mid : ℝ := 4 / ρ₀
  let C_E1 : ℝ := 1 / ρ₀
  let C_m : ℝ := C_E * ρ₀ + 1
  let C_E_blk : ℝ := C_mid + C_sp
  have hCsp_nn : 0 ≤ C_sp := by dsimp only [C_sp]; positivity
  have hCmid_nn : 0 ≤ C_mid := by dsimp only [C_mid]; positivity
  have hCE1_nn : 0 ≤ C_E1 := by dsimp only [C_E1]; positivity
  have hCm_nn : 0 ≤ C_m := by dsimp only [C_m]; positivity
  have hCEblk_nn : 0 ≤ C_E_blk := by dsimp only [C_E_blk]; positivity
  let ε5 : ℝ := ε / 5
  have hε5 : 0 < ε5 := by dsimp only [ε5]; positivity
  obtain ⟨N_cap, C_cap, _, _, hcap⟩ :=
    abs_integral_blockResProd_sub_cap_le hκ' hτ_pos
      (hτ_le.trans (by norm_num)) hk' hρ₀ hη hR.le
  let M₀ : ℝ := max 1 (5 * C_cap / ε)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge1
  have hcap_bd : C_cap / M₀ ≤ ε5 := by
    have hge : 5 * C_cap / ε ≤ M₀ := le_max_right _ _
    rw [div_le_iff₀ hM₀]
    have h1 := mul_le_mul_of_nonneg_left hge hε5.le
    have h2 : ε5 * (5 * C_cap / ε) = C_cap := by dsimp only [ε5]; field_simp [hε.ne']
    linarith
  let M_bd : ℝ := ((4 / 3 : ℝ) * M₀) ^ k'
  have hM_bd_nn : 0 ≤ M_bd := by dsimp only [M_bd]; positivity
  obtain ⟨N_cb, _, hcb⟩ :=
    exists_centeredBlock_bounds (c := 3 / 4) (α := 1 / 4) (θ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) hE
  obtain ⟨N_ls, _, hls⟩ := exists_N0_goeCondBlock_localShift_Mres_le hκ' hτ_pos
    (hτ_le.trans (by norm_num)) hk' hR hη hCmid_nn hCE1_nn le_rfl hε5 hE
  obtain ⟨N_tv, _, htv⟩ := exists_N0_goeCondBlock_shiftTV_le hE hκ' hτ_pos hτ_le
    hCm_nn hCEblk_nn hM_bd_nn hε5
  obtain ⟨N_fc, _, hfc⟩ := exists_N0_goeCondBlock_localizedFixedCmp_le hE hκ' hτ_pos hτ_le
    hCm_nn hCE.le hCmid_nn hk' hkτ hR hη hM₀ hε5
  obtain ⟨N_M_raw, hNM_raw⟩ := exists_nat_gt (M₀ ^ (5 * τ)⁻¹)
  let N_M := max 1 N_M_raw
  obtain ⟨N_a', _, ha'_sm⟩ := exists_nat_rpow_neg_le_asi (C := C_m + 3)
    (α := -(1 : ℝ) + 4 * τ) (ε := κ' / 2) (by linarith) (by linarith [hκ'.1])
  obtain ⟨N_K14, _, hK14⟩ := exists_nat_rpow_neg_le_asi (C := (1 : ℝ))
    (α := -(3 / 4 : ℝ)) (ε := κ' / 2) (by norm_num) (by linarith [hκ'.1])
  obtain ⟨N_sep, _, hsep_sm⟩ := exists_nat_rpow_neg_le_asi
    (C := (max C_E C_E1 + 4 / ρ₀) + R / ρ₀) (α := -(1 / 4 : ℝ) + 4 * τ)
    (ε := 1 / 4) (by linarith) (by norm_num)
  let N₀ := max 2 (max N_cap (max N_cb (max N_ls (max N_tv (max N_fc
    (max N_M (max N_a' (max N_K14 N_sep))))))))
  refine ⟨N₀, le_max_left _ _, fun N hN_ge ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_cap : N_cap ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN_cb : N_cb ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_ls : N_ls ≤ N :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_tv : N_tv ≤ N :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_fc : N_fc ≤ N :=
    ((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_M : N_M ≤ N :=
    (((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_a' : N_a' ≤ N :=
    ((((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_K14 : N_K14 ≤ N :=
    (((((((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  have hN_sep : N_sep ≤ N :=
    (((((((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
  obtain ⟨ha, hN, ha_lo, haK_hi, hK_lo_raw, hK_34, hK4, hmid, _⟩ := hcb N hN_cb
  let a := centeredBlockA N (centeredBlockK (3 / 4) (1 / 4) N) E
  let K := centeredBlockK (3 / 4) (1 / 4) N
  let M_res : ℝ := (N : ℝ) ^ (5 * τ)
  have hK_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) := by linarith
  have hK_ub : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have := Real.rpow_nonneg hN_pos.le (1 / 4 : ℝ)
    linarith
  have hK1 : 1 ≤ K := by omega
  have hM₀_le_res : M₀ ≤ M_res := by
    have h1 : M₀ ^ (5 * τ)⁻¹ < (N : ℝ) :=
      hNM_raw.trans_le (by exact_mod_cast (le_max_right 1 N_M_raw).trans hN_M)
    have h2 : (M₀ ^ (5 * τ)⁻¹) ^ (5 * τ) ≤ (N : ℝ) ^ (5 * τ) :=
      Real.rpow_le_rpow (by positivity) h1.le (by positivity)
    rwa [← Real.rpow_mul hM₀.le, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h2
  let y₀ : BlockExt N a K → ℝ := fun r ↦ classicalIncLoc N r.1
  have hy₀_rig : y₀ ∈ extRigidEvent N a K τ := classicalIncLoc_mem_extRigidEvent_lfc hN1 τ
  refine ⟨ha, hN, y₀, hy₀_rig, fun x hx E₁ hE₁ ↦ ?_⟩
  let m : ℤ := Int.floor ((E₁ - E) * (N : ℝ) * ρ₀)
  let Δ : ℝ := (m : ℝ) / ((N : ℝ) * ρ₀)
  let E_loc : ℝ := E₁ - Δ
  have hN4τ_pow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) = (N : ℝ) ^ (4 * τ) := by
    rw [← Real.rpow_add_one hN_pos.ne']; congr 1; ring
  have hm_bd : |((m : ℤ) : ℝ)| ≤ C_m * (N : ℝ) ^ (4 * τ) := by
    have h1 : ((E₁ - E) * (N : ℝ) * ρ₀) - 1 < (m : ℝ) := Int.sub_one_lt_floor _
    have h2 : (m : ℝ) ≤ (E₁ - E) * (N : ℝ) * ρ₀ := Int.floor_le _
    have h3 : |(E₁ - E) * (N : ℝ) * ρ₀| ≤ C_E * ρ₀ * (N : ℝ) ^ (4 * τ) := by
      calc |(E₁ - E) * (N : ℝ) * ρ₀|
          = |E₁ - E| * (N : ℝ) * ρ₀ := by
            rw [abs_mul, abs_mul, abs_of_pos hN_pos, abs_of_pos hρ₀]
        _ ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) * ρ₀ := by gcongr
        _ = C_E * ρ₀ * (N : ℝ) ^ (4 * τ) := by rw [mul_assoc C_E _ (N : ℝ), hN4τ_pow]; ring
    have h4 : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) := Real.one_le_rpow h1_le_N (by positivity)
    rw [abs_le] at h3 ⊢
    dsimp only [C_m]
    exact ⟨by linarith, by linarith⟩
  have hEloc_bd : |E_loc - E| ≤ C_E1 / (N : ℝ) := by
    have h1 : (E₁ - E) * (N : ℝ) * ρ₀ - 1 < (m : ℝ) := Int.sub_one_lt_floor _
    have h2 : (m : ℝ) ≤ (E₁ - E) * (N : ℝ) * ρ₀ := Int.floor_le _
    have heq : E_loc - E = ((E₁ - E) * (N : ℝ) * ρ₀ - (m : ℝ)) / ((N : ℝ) * ρ₀) := by
      dsimp only [E_loc, Δ]; field_simp [hN_pos.ne', hρ₀.ne']; ring
    rw [heq, abs_div, abs_of_pos (mul_pos hN_pos hρ₀)]
    calc |(E₁ - E) * (N : ℝ) * ρ₀ - (m : ℝ)| / ((N : ℝ) * ρ₀)
        ≤ 1 / ((N : ℝ) * ρ₀) := by
          refine div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
            (mul_pos hN_pos hρ₀).le
      _ = C_E1 / (N : ℝ) := by dsimp only [C_E1]; ring
  let a' : ℕ := ((a : ℤ) + m).toNat
  have hK14' : (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ κ' / 2 := by
    have h := hK14 N hN_K14
    rwa [one_mul] at h
  obtain ⟨ha'_int, ha', ha'_lo, ha'K_hi, hN'⟩ :=
    centeredBlock_a'_bounds hE hκ' rfl hτ_pos hCm_nn hN1 m hm_bd (ha'_sm N hN_a') hK14' hK_ub
  have hsep_small : ∀ {C_err : ℝ}, 0 ≤ C_err → C_err ≤ max C_E C_E1 →
      (C_err + 4 / ρ₀) * (N : ℝ) ^ ((-(1 : ℝ) + 4 * τ) + 3 / 4 : ℝ) +
        (1 / 4 : ℝ) + R / ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 :=
      fun {C_err} hCerr hle ↦ by
    have h1 := hsep_sm N hN_sep
    have hN14_le : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)
    have h_exp : (-(1 : ℝ) + 4 * τ) + 3 / 4 = -(1 / 4 : ℝ) + 4 * τ := by ring
    rw [h_exp]
    have hbd : (C_err + 4 / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) +
        R / ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 := by
      calc (C_err + 4 / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) +
            R / ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))
          ≤ (max C_E C_E1 + 4 / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) +
              R / ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by gcongr
        _ = ((max C_E C_E1 + 4 / ρ₀) + R / ρ₀) *
              (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by ring
        _ ≤ 1 / 4 := h1
    linarith
  have hsep_Eloc : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) ≤
      min (E_loc - classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockRightIdx hN).1 - E_loc) := by
    have hEloc_rpow : |E_loc - E| ≤ C_E1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      have h1 : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)
      calc |E_loc - E| ≤ C_E1 / (N : ℝ) := hEloc_bd
        _ = C_E1 * (N : ℝ) ^ (-(1 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
        _ ≤ C_E1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by gcongr
    exact centeredBlock_wall_sep hE hCE1_nn (by linarith) (by linarith) hN1 ha hN hK_lo
      hK4 hR.le hmid hEloc_rpow (hsep_small hCE1_nn (le_max_right _ _))
  have hsep_E1 : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) + R / ((N : ℝ) * ρ₀) ≤
      min (E₁ - classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockRightIdx hN).1 - E₁) :=
    centeredBlock_wall_sep hE hCE.le (by linarith) (by linarith) hN1 ha hN hK_lo hK4 hR.le
      hmid hE₁ (hsep_small hCE.le (le_max_left _ _))
  have hj_E : ∀ j : Fin K, |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤
      C_E_blk * (N : ℝ) ^ (-(3 / 4 : ℝ)) := fun j ↦
    centeredBlock_eig_E_bound hN1 hN hK1 hκ' hκ₀ hκ₀_le ha_lo haK_hi hK_ub
      rfl hCsp_nn hCmid_nn (by simpa only [C_mid, ρ₀, div_div] using hmid) j
  let σ₀ := goeCondBlockMeasure ha hN y₀
  have hstep1 : |(∫ u, blockResProd ρ₀ N K k' x η M_res E_loc u ∂σ₀) -
      (∫ u, blockResProd ρ₀ N K k' x η M_res E u ∂σ₀)| ≤ ε5 := by
    have hj0_eq : blockIdx (le_of_lt hN) ⟨K / 2, by omega⟩ = ⟨a + K / 2, by omega⟩ := by
      ext; rw [blockIdx_def]
    have hj0_mid : |classicalIncLoc N (blockIdx (le_of_lt hN) ⟨K / 2, by omega⟩) - E| ≤
        C_mid / (N : ℝ) := by
      rw [hj0_eq]; simpa only [C_mid, ρ₀, div_div] using hmid
    exact hls N a K ha hN hN_ls ha_lo haK_hi hK_lo hK_ub M_res le_rfl
      (E₀' := E) (by simp) ⟨K / 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) hj0_mid
      x hx (E_sh := E_loc) hEloc_bd hy₀_rig
  have hstep2 : |(∫ u, blockResProd ρ₀ N K k' x η M_res E_loc u ∂σ₀) -
      (∫ u, blockResProd ρ₀ N K k' x η M₀ E_loc u ∂σ₀)| ≤ ε5 :=
    (hcap N a K ha hN hN_cap ha_lo haK_hi hK_ub hy₀_rig x hx hM₀ hM₀_le_res hsep_Eloc).trans
      hcap_bd
  let y₁ : BlockExt N a' K → ℝ := fun r' ↦ classicalIncLoc N r'.1
  let σ₁ := goeCondBlockMeasure ha' hN' y₁
  have hstep3 : |(∫ u, blockResProd ρ₀ N K k' x η M₀ E₁ u ∂σ₁) -
      (∫ u, blockResProd ρ₀ N K k' x η M₀ E_loc u ∂σ₀)| ≤ ε5 := by
    let f : (Fin K → ℝ) → ℝ := fun u ↦ blockResProd ρ₀ N K k' x η M₀ E₁ u
    have hf_meas : Measurable f :=
      ((continuous_blockResProd ρ₀ N K k' x hη.ne' hM₀.ne').comp
        (continuous_const.prodMk continuous_id)).measurable
    have hf_bd : ∀ u, |f u| ≤ M_bd := fun u ↦
      abs_blockResProd_le hρ₀.le hη.le hM₀ N K k' x E₁ u
    have hshift_eq : (fun u ↦ f (fun j ↦ u j + Δ)) =
        fun u ↦ blockResProd ρ₀ N K k' x η M₀ E_loc u := by
      funext u
      dsimp only [f]
      have h1 := blockResProd_translate ρ₀ N K k' x η M₀ E_loc Δ u
      rwa [show E_loc + Δ = E₁ by dsimp only [E_loc]; ring] at h1
    have hΔ_eq : (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (by omega : (a' : ℤ) - (a : ℤ) = m)
    have htv_raw := htv N a a' K ha hN ha' hN' hK1 hN_tv ha_lo haK_hi ha'_lo ha'K_hi
      hK_lo hK_ub (by rw [hΔ_eq]; exact hm_bd) hj_E f hf_meas hf_bd
    rw [hΔ_eq] at htv_raw
    rwa [hshift_eq] at htv_raw
  have hstep4 : |(∫ u, blockResProd ρ₀ N K k' x η M₀ E₁ u ∂σ₁) -
      (∫ u, blockResProd ρ₀ N K k' x η M₀ E₁ u ∂σ₀)| ≤ ε5 := by
    have hΔ_eq : (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (by omega : (a' : ℤ) - (a : ℤ) = m)
    exact hfc N a a' K ha hN ha' hN' hK1 hN_fc ha_lo haK_hi ha'_lo ha'K_hi
      hK_lo hK_34 (by rw [hΔ_eq]; exact hm_bd) hE₁
      (by simpa only [C_mid, ρ₀, div_div] using hmid) x hx
  have hstep5 : |(∫ u, blockResProd ρ₀ N K k' x η M_res E₁ u ∂σ₀) -
      (∫ u, blockResProd ρ₀ N K k' x η M₀ E₁ u ∂σ₀)| ≤ ε5 :=
    (hcap N a K ha hN hN_cap ha_lo haK_hi hK_ub hy₀_rig x hx hM₀ hM₀_le_res hsep_E1).trans
      hcap_bd
  exact abs_sub_le_five_eps hstep1 hstep2 hstep3 hstep4 hstep5 (by dsimp only [ε5]; ring)

end ProbabilityTheory
