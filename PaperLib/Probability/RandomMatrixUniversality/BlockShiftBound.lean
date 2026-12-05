/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockShiftMatch

import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleCells

/-!
# Shifted Potential Constant Bound for Conditional GOE Gibbs Measures

Combines the far-match, near-wall, and quadratic potential-shift estimates from
`BlockShiftMatch` to establish the uniform potential-shift constant bound for
nearby bulk blocks in conditional GOE Gibbs measures.

## Main results

* `ProbabilityTheory.exists_nat_rpow_neg_le_tv`: threshold `N₀ ≥ 4` making
  `C * N ^ α ≤ ε` for negative exponents `α < 0`.
* `ProbabilityTheory.exists_shifted_potential_const_bound`: uniform bound on
  the difference between conditional GOE block potentials at nearby bulk
  starting indices `a` and `a'`, up to an additive constant.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 4b. Far-match, near-wall, and total potential shift bounds -/

lemma exists_nat_rpow_neg_le_tv {C α ε : ℝ} (hC : 0 < C) (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  have hα_pos : 0 < -α := neg_pos.mpr hα
  let B : ℝ := (C / ε) ^ ((-α)⁻¹)
  obtain ⟨N₀_nat, hN₀_nat⟩ := exists_nat_gt B
  refine ⟨max 4 N₀_nat, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by
    have : 4 ≤ N := (le_max_left 4 N₀_nat).trans hN
    exact_mod_cast (by omega : 0 < N)
  have hB_lt : B < N := lt_of_lt_of_le hN₀_nat (by exact_mod_cast (le_max_right 4 N₀_nat).trans hN)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_nonneg hC.le hε.le) _
  have hpow : C / ε ≤ (N : ℝ) ^ (-α) := by
    have h1 := Real.rpow_le_rpow hB_nn hB_lt.le hα_pos.le
    have hinv : B ^ (-α) = C / ε := by
      dsimp only [B]
      rw [← Real.rpow_mul (div_nonneg hC.le hε.le), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    linarith only [h1, hinv]
  have hNα_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  calc C * (N : ℝ) ^ α = C / (N : ℝ) ^ (-α) := by rw [Real.rpow_neg hN_pos.le, div_inv_eq_mul]
    _ ≤ ε := by rw [div_le_iff₀ hNα_pos]; have := (div_le_iff₀ hε).mp hpow; linarith only [this]

private lemma shifted_wall_sh_aux
    {E κ' τ C_sp C_m1 C_sp1 C_blk κ₀ : ℝ}
    {N a a' K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
    (hK1 : 1 ≤ K) (hN1 : 1 ≤ N) (hN_pos : (0 : ℝ) < N) (h1_le_N : (1 : ℝ) ≤ N)
    (hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2)) (hκ₀_le : κ₀ ≤ κ' / 2) (hNκ₀ : 2 ≤ κ₀ * (N : ℝ))
    (hCsp_eq : C_sp = 2 * Real.pi / Real.sqrt κ₀) (hCsp_pos : 0 < C_sp) (hCm1_pos : 0 < C_m1)
    {C_E : ℝ} (hCsp1_eq : C_sp1 = C_sp * C_m1 + C_E + 2 * C_sp)
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1) (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (ha'_lo : κ' * (N : ℝ) ≤ (a' : ℝ) + 1) (ha'K_hi : ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hblk_E : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤ C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (hbulk_a : ∀ j : Fin K,
      κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ∧
      ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ))
    (h6 : C_blk * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) ≤ 1 / 2)
    (m : ℤ) (hm : m = (a' : ℤ) - (a : ℤ)) (Δ : ℝ)
    (hnear_sh_gen : ∀ {i₀ i₁ : Fin N},
      κ₀ * (N : ℝ) ≤ (i₀.val + 1 : ℝ) → (i₀.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) →
      κ₀ * (N : ℝ) ≤ (i₁.val + 1 : ℝ) → (i₁.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) →
      (i₁.val : ℤ) = (i₀.val : ℤ) + m →
      |classicalIncLoc N i₀ - E| ≤ C_sp1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) →
      |classicalIncLoc N i₁ - classicalIncLoc N i₀ - Δ| ≤
        C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) :
    |classicalIncLoc N (blockLeftIdx ha' hN').1 -
        classicalIncLoc N (blockLeftIdx ha hN).1 - Δ| ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    |classicalIncLoc N (blockRightIdx hN').1 -
        classicalIncLoc N (blockRightIdx hN).1 - Δ| ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hCsp_m1_nn : 0 ≤ C_sp * C_m1 := mul_nonneg hCsp_pos.le hCm1_pos.le
  have hCsp1_ge : C_sp + C_E ≤ C_sp1 := by
    rw [hCsp1_eq]; linarith only [hCsp_pos, hCsp_m1_nn]
  have hsp_L : |classicalIncLoc N (blockLeftIdx ha hN).1 - E| ≤
      C_sp1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have h1 : (blockLeftIdx ha hN).1 ≤ blockIdx (le_of_lt hN) ⟨0, hK1⟩ := by
      rw [Fin.le_def, blockLeftIdx_def, blockIdx_def]; dsimp; omega
    have h2 := classicalIncLoc_sub_le_bulk hN1 hκ₀ h1 ?_ (hbulk_a ⟨0, hK1⟩).2
    · have hdiff_nat : (blockIdx (le_of_lt hN) ⟨0, hK1⟩).val - (blockLeftIdx ha hN).1.val =
          1 := by
        rw [blockLeftIdx_def, blockIdx_def]; dsimp; omega
      have hdiff : (((blockIdx (le_of_lt hN) ⟨0, hK1⟩).val - (blockLeftIdx ha hN).1.val : ℕ) :
          ℝ) = 1 := by rw [hdiff_nat, Nat.cast_one]
      rw [hdiff, mul_one, ← hCsp_eq] at h2
      have h1N : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_N (by norm_num)
      have hsp_bd : C_sp / (N : ℝ) ≤ C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]; gcongr
      have h0 := hblk_E ⟨0, hK1⟩
      have htri := abs_sub_le (classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockIdx (le_of_lt hN) ⟨0, hK1⟩)) E
      rw [abs_sub_comm (classicalIncLoc N (blockLeftIdx ha hN).1)
        (classicalIncLoc N (blockIdx (le_of_lt hN) ⟨0, hK1⟩))] at htri
      have htri2 : |classicalIncLoc N (blockIdx (le_of_lt hN) ⟨0, hK1⟩) -
          classicalIncLoc N (blockLeftIdx ha hN).1| ≤ C_sp / (N : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone h1))]
        exact h2
      have hsum : |classicalIncLoc N (blockLeftIdx ha hN).1 - E| ≤
          (C_sp + C_E) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc |classicalIncLoc N (blockLeftIdx ha hN).1 - E|
            ≤ |classicalIncLoc N (blockIdx (le_of_lt hN) ⟨0, hK1⟩) -
                  classicalIncLoc N (blockLeftIdx ha hN).1| +
                |classicalIncLoc N (blockIdx (le_of_lt hN) ⟨0, hK1⟩) - E| := htri
          _ ≤ C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
              add_le_add (htri2.trans hsp_bd) h0
          _ = (C_sp + C_E) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
      exact hsum.trans (mul_le_mul_of_nonneg_right hCsp1_ge (Real.rpow_nonneg hN_pos.le _))
    · rw [blockLeftIdx_def]; dsimp
      have hκ₀N : κ₀ * (N : ℝ) ≤ (κ' / 2) * (N : ℝ) := by gcongr
      have h1κ' : 1 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hNκ₀, hκ₀N]
      have hκ'2 : (κ' / 2) * (N : ℝ) + 1 ≤ κ' * (N : ℝ) := by linarith only [h1κ']
      rw [Nat.cast_sub ha, Nat.cast_one]; linarith only [ha_lo, hκ'2, hκ₀N]
  have hsp_R : |classicalIncLoc N (blockRightIdx hN).1 - E| ≤
      C_sp1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    let jR : Fin K := ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩
    have h1 : blockIdx (le_of_lt hN) jR ≤ (blockRightIdx hN).1 := by
      rw [Fin.le_def, blockRightIdx_def, blockIdx_def]; dsimp; omega
    have h2 := classicalIncLoc_sub_le_bulk hN1 hκ₀ h1 (hbulk_a jR).1 ?_
    · have hdiff_nat : (blockRightIdx hN).1.val - (blockIdx (le_of_lt hN) jR).val = 1 := by
        rw [blockRightIdx_def, blockIdx_def]; dsimp [jR]; omega
      have hdiff : (((blockRightIdx hN).1.val - (blockIdx (le_of_lt hN) jR).val : ℕ) : ℝ) =
          1 := by rw [hdiff_nat, Nat.cast_one]
      rw [hdiff, mul_one, ← hCsp_eq] at h2
      have h1N : (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_N (by norm_num)
      have hsp_bd : C_sp / (N : ℝ) ≤ C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]; gcongr
      have h0 := hblk_E jR
      have htri := abs_sub_le (classicalIncLoc N (blockRightIdx hN).1)
        (classicalIncLoc N (blockIdx (le_of_lt hN) jR)) E
      have htri2 : |classicalIncLoc N (blockRightIdx hN).1 -
          classicalIncLoc N (blockIdx (le_of_lt hN) jR)| ≤ C_sp / (N : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone h1))]
        exact h2
      have hsum : |classicalIncLoc N (blockRightIdx hN).1 - E| ≤
          (C_sp + C_E) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc |classicalIncLoc N (blockRightIdx hN).1 - E|
            ≤ |classicalIncLoc N (blockRightIdx hN).1 -
                  classicalIncLoc N (blockIdx (le_of_lt hN) jR)| +
                |classicalIncLoc N (blockIdx (le_of_lt hN) jR) - E| := htri
          _ ≤ C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
              add_le_add (htri2.trans hsp_bd) h0
          _ = (C_sp + C_E) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
      exact hsum.trans (mul_le_mul_of_nonneg_right hCsp1_ge (Real.rpow_nonneg hN_pos.le _))
    · rw [blockRightIdx_def]; dsimp; rw [Nat.cast_add]
      have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast haK_hi
      have hκ₀N : κ₀ * (N : ℝ) ≤ (κ' / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hκ₀_le hN_pos.le
      have h1κ' : 1 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hNκ₀, hκ₀N]
      have h1κ₀ : (1 - κ') * (N : ℝ) + 1 ≤ (1 - κ₀) * (N : ℝ) := by linarith only [hκ₀N, h1κ']
      linarith only [haK_le, h1κ₀]
  have hbd_12 : C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hpow : (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) =
        (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hN_pos.le _)
  have hκ₀N : κ₀ * (N : ℝ) ≤ (κ' / 2) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hκ₀_le hN_pos.le
  have h1κ' : 1 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hNκ₀, hκ₀N]
  have hκ'2 : (κ' / 2) * (N : ℝ) + 1 ≤ κ' * (N : ℝ) := by linarith only [h1κ']
  have h1κ₀_le : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by linarith only [hκ₀N, h1κ']
  have h1κ₀_add : (1 - κ') * (N : ℝ) + 1 ≤ (1 - κ₀) * (N : ℝ) := by linarith only [hκ₀N, h1κ']
  have hκ₀N' : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by linarith only [hκ₀N, h1κ']
  have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast haK_hi
  have ha'K_le : (a' : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast ha'K_hi
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hL_a1 : κ₀ * (N : ℝ) ≤ ((blockLeftIdx ha hN).1.val + 1 : ℝ) := by
    rw [blockLeftIdx_def]; dsimp; rw [Nat.cast_sub ha, Nat.cast_one]
    linarith only [ha_lo, hκ'2, hκ₀N]
  have hL_a2 : ((blockLeftIdx ha hN).1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
    rw [blockLeftIdx_def]; dsimp; rw [Nat.cast_sub ha, Nat.cast_one]
    linarith only [haK_le, h1κ₀_le, hK_nn]
  have hL_a'1 : κ₀ * (N : ℝ) ≤ ((blockLeftIdx ha' hN').1.val + 1 : ℝ) := by
    rw [blockLeftIdx_def]; dsimp; rw [Nat.cast_sub ha', Nat.cast_one]
    linarith only [ha'_lo, hκ'2, hκ₀N]
  have hL_a'2 : ((blockLeftIdx ha' hN').1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
    rw [blockLeftIdx_def]; dsimp; rw [Nat.cast_sub ha', Nat.cast_one]
    linarith only [ha'K_le, h1κ₀_le, hK_nn]
  have hR_a1 : κ₀ * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) := by
    rw [blockRightIdx_def]; dsimp; rw [Nat.cast_add]; linarith only [ha_lo, hκ₀N', hK_nn]
  have hR_a2 : ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
    rw [blockRightIdx_def]; dsimp; rw [Nat.cast_add]; linarith only [haK_le, h1κ₀_add]
  have hR_a'1 : κ₀ * (N : ℝ) ≤ ((blockRightIdx hN').1.val + 1 : ℝ) := by
    rw [blockRightIdx_def]; dsimp; rw [Nat.cast_add]; linarith only [ha'_lo, hκ₀N', hK_nn]
  have hR_a'2 : ((blockRightIdx hN').1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
    rw [blockRightIdx_def]; dsimp; rw [Nat.cast_add]; linarith only [ha'K_le, h1κ₀_add]
  have hmL : ((blockLeftIdx ha' hN').1.val : ℤ) = ((blockLeftIdx ha hN).1.val : ℤ) + m := by
    rw [blockLeftIdx_def, blockLeftIdx_def]; dsimp; omega
  have hmR : ((blockRightIdx hN').1.val : ℤ) = ((blockRightIdx hN).1.val : ℤ) + m := by
    rw [blockRightIdx_def, blockRightIdx_def]; dsimp; omega
  exact ⟨(hnear_sh_gen hL_a1 hL_a2 hL_a'1 hL_a'2 hmL hsp_L).trans hbd_12,
    (hnear_sh_gen hR_a1 hR_a2 hR_a'1 hR_a'2 hmR hsp_R).trans hbd_12⟩

private lemma shifted_near_and_tot_aux
    {E κ' τ C_sp C_m1 C_sp1 C_blk κ₀ C_E : ℝ}
    {N a a' K : ℕ} (_ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
    (hK1 : 1 ≤ K) (hN1 : 1 ≤ N) (hN_pos : (0 : ℝ) < N)
    (hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2)) (hκ₀_le : κ₀ ≤ κ' / 2)
    (hCsp_eq : C_sp = 2 * Real.pi / Real.sqrt κ₀) (hCsp_pos : 0 < C_sp) (hCm1_pos : 0 < C_m1)
    (hCsp1_eq : C_sp1 = C_sp * C_m1 + C_E + 2 * C_sp)
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1) (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (m : ℤ) (hm : m = (a' : ℤ) - (a : ℤ)) (Δ : ℝ)
    (hm_lo : K + m.natAbs < a) (hm_hi : a + 2 * K + m.natAbs < N)
    (hm_small : (K : ℝ) + (m.natAbs : ℝ) + 2 ≤ (κ' / 4) * (N : ℝ))
    (hm_div_le : |(m : ℝ)| / (N : ℝ) ≤ C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
    (hblk_E : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤ C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (hbulk_a : ∀ j : Fin K,
      κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ∧
      ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ))
    (hbulk_a' : ∀ j : Fin K,
      κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN') j).val + 1 : ℝ) ∧
      ((blockIdx (le_of_lt hN') j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ))
    (hnear_sh_gen : ∀ {i₀ i₁ : Fin N},
      κ₀ * (N : ℝ) ≤ (i₀.val + 1 : ℝ) → (i₀.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) →
      κ₀ * (N : ℝ) ≤ (i₁.val + 1 : ℝ) → (i₁.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) →
      (i₁.val : ℤ) = (i₀.val : ℤ) + m →
      |classicalIncLoc N i₀ - E| ≤ C_sp1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) →
      |classicalIncLoc N i₁ - classicalIncLoc N i₀ - Δ| ≤
        C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) :
    (∀ r ∈ (extShiftFinset0 (N := N) (a := a) (K := K) m).1,
      |classicalIncLoc N (shiftBlockExt (N := N) (a := a) (K := K) ha' hN' m r).1 -
          classicalIncLoc N r.1 - Δ| ≤ C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) ∧
    (∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
        classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤
        C_sp * C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by
  let sh := shiftBlockExt (N := N) (a := a) (K := K) ha' hN' m
  have hnear_sh : ∀ r ∈ (extShiftFinset0 (N := N) (a := a) (K := K) m).1,
      |classicalIncLoc N (sh r).1 - classicalIncLoc N r.1 - Δ| ≤
        C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := fun r hr ↦ by
    rw [extShiftFinset0_def] at hr
    rw [Finset.mem_filter] at hr
    have hnot := hr.2
    have hr2 := r.2
    have h1 : 0 ≤ (r.1.val : ℤ) + ((a' : ℤ) - (a : ℤ)) := by omega
    have h2 : (r.1.val : ℤ) + ((a' : ℤ) - (a : ℤ)) < (N : ℤ) := by omega
    have hv := shiftBlockExt_val ha' hN' h1 h2
    have hm_eq : ((sh r).1.val : ℤ) = (r.1.val : ℤ) + m := by
      dsimp only [sh]; rw [hm, hv]; omega
    have hr_bd1 : κ₀ * (N : ℝ) ≤ (r.1.val + 1 : ℝ) := by
      have hκ₀N : κ₀ * (N : ℝ) ≤ (κ' / 2) * (N : ℝ) := by gcongr
      have hrK : (a : ℝ) < (r.1.val : ℝ) + (K : ℝ) := by exact_mod_cast (by omega : a < r.1.val + K)
      linarith [hK_hi]
    have hr_bd2 : (r.1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      have hκ₀N : κ₀ * (N : ℝ) ≤ (κ' / 2) * (N : ℝ) := by gcongr
      have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast haK_hi
      have hrK : (r.1.val : ℝ) < (a : ℝ) + 2 * (K : ℝ) := by
        exact_mod_cast (by omega : r.1.val < a + 2 * K)
      linarith
    have hshr_bd1 : κ₀ * (N : ℝ) ≤ ((sh r).1.val + 1 : ℝ) := by
      have hκ₀N : κ₀ * (N : ℝ) ≤ (κ' / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hκ₀_le hN_pos.le
      have hrK : (a : ℝ) < (r.1.val : ℝ) + (K : ℝ) := by exact_mod_cast (by omega : a < r.1.val + K)
      have hsh_r : ((sh r).1.val : ℝ) = (r.1.val : ℝ) + (m : ℝ) := by exact_mod_cast hm_eq
      have hm_nat := abs_le.mp (show |(m : ℝ)| ≤ (m.natAbs : ℝ) by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast])
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith only [ha_lo, hκ₀N, hrK, hsh_r, hm_nat.1, hm_small, hK_nn]
    have hshr_bd2 : ((sh r).1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      have hκ₀N : κ₀ * (N : ℝ) ≤ (κ' / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hκ₀_le hN_pos.le
      have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast haK_hi
      have hrK : (r.1.val : ℝ) < (a : ℝ) + 2 * (K : ℝ) := by
        exact_mod_cast (by omega : r.1.val < a + 2 * K)
      have hsh_r : ((sh r).1.val : ℝ) = (r.1.val : ℝ) + (m : ℝ) := by exact_mod_cast hm_eq
      have hm_nat := abs_le.mp (show |(m : ℝ)| ≤ (m.natAbs : ℝ) by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast])
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith only [hκ₀N, haK_le, hrK, hsh_r, hm_nat.2, hm_small, hK_nn]
    have hrE : |classicalIncLoc N r.1 - E| ≤ C_sp1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      let ha_idx := blockIdx (le_of_lt hN) ⟨0, hK1⟩
      have hsp_r : |classicalIncLoc N r.1 - classicalIncLoc N ha_idx| ≤
          2 * C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rcases le_total r.1 ha_idx with hle | hle
        · have hsub := classicalIncLoc_sub_le_bulk hN1 hκ₀ hle hr_bd1 (hbulk_a ⟨0, hK1⟩).2
          rw [abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
          have hdiff : ((ha_idx.val - r.1.val : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
            dsimp only [ha_idx]; rw [blockIdx_def]; dsimp
            exact_mod_cast (by omega : a + 0 - r.1.val ≤ 2 * K)
          have h1 : (ha_idx.val - r.1.val : ℕ) / (N : ℝ) ≤ 2 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [div_le_iff₀ hN_pos]
            calc ((ha_idx.val - r.1.val : ℕ) : ℝ) ≤ 2 * (K : ℝ) := hdiff
              _ ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by gcongr
              _ = 2 * (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) := by
                  rw [mul_assoc, ← Real.rpow_add_one hN_pos.ne']; ring_nf
          rw [← hCsp_eq, mul_div_assoc] at hsub
          exact hsub.trans ((mul_le_mul_of_nonneg_left h1 hCsp_pos.le).trans_eq (by ring))
        · have hsub := classicalIncLoc_sub_le_bulk hN1 hκ₀ hle (hbulk_a ⟨0, hK1⟩).1 hr_bd2
          rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
          have hdiff : ((r.1.val - ha_idx.val : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
            dsimp only [ha_idx]; rw [blockIdx_def]; dsimp
            exact_mod_cast (by omega : r.1.val - (a + 0) ≤ 2 * K)
          have h1 : (r.1.val - ha_idx.val : ℕ) / (N : ℝ) ≤ 2 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [div_le_iff₀ hN_pos]
            calc ((r.1.val - ha_idx.val : ℕ) : ℝ) ≤ 2 * (K : ℝ) := hdiff
              _ ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by gcongr
              _ = 2 * (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) := by
                  rw [mul_assoc, ← Real.rpow_add_one hN_pos.ne']; ring_nf
          rw [← hCsp_eq, mul_div_assoc] at hsub
          exact hsub.trans ((mul_le_mul_of_nonneg_left h1 hCsp_pos.le).trans_eq (by ring))
      have h0 := hblk_E ⟨0, hK1⟩
      have hCsp_m1_nn : 0 ≤ C_sp * C_m1 := mul_nonneg hCsp_pos.le hCm1_pos.le
      have hCsp1_ge : 2 * C_sp + C_E ≤ C_sp1 := by rw [hCsp1_eq]; linarith only [hCsp_m1_nn]
      have htri := abs_sub_le (classicalIncLoc N r.1) (classicalIncLoc N ha_idx) E
      have hsum : |classicalIncLoc N r.1 - E| ≤ (2 * C_sp + C_E) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc |classicalIncLoc N r.1 - E|
            ≤ |classicalIncLoc N r.1 - classicalIncLoc N ha_idx| +
                |classicalIncLoc N ha_idx - E| := htri
          _ ≤ 2 * C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
              add_le_add hsp_r h0
          _ = (2 * C_sp + C_E) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
      exact hsum.trans (mul_le_mul_of_nonneg_right hCsp1_ge (Real.rpow_nonneg hN_pos.le _))
    exact hnear_sh_gen hr_bd1 hr_bd2 hshr_bd1 hshr_bd2 hm_eq hrE
  have hblk_tot : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
        classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤
        C_sp * C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := fun j ↦ by
    rcases le_total (blockIdx (le_of_lt hN) j) (blockIdx (le_of_lt hN') j) with hle | hle
    · have hsub := classicalIncLoc_sub_le_bulk hN1 hκ₀ hle (hbulk_a j).1 (hbulk_a' j).2
      rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
      have hdiff : (((blockIdx (le_of_lt hN') j).val -
          (blockIdx (le_of_lt hN) j).val : ℕ) : ℝ) = |(m : ℝ)| := by
        rw [blockIdx_def, blockIdx_def]; dsimp
        have h1 : a + j.val ≤ a' + j.val := by
          have : (blockIdx (le_of_lt hN) j).val ≤ (blockIdx (le_of_lt hN') j).val := hle
          rw [blockIdx_def, blockIdx_def] at this; dsimp at this; exact this
        rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_add]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by
          have : (a : ℝ) ≤ (a' : ℝ) := by exact_mod_cast (by omega : a ≤ a')
          rw [hm]; push_cast; linarith
        rw [abs_of_nonneg hm_nn, hm]; push_cast; ring
      rw [hdiff, ← hCsp_eq, mul_div_assoc] at hsub
      exact hsub.trans ((mul_le_mul_of_nonneg_left hm_div_le hCsp_pos.le).trans_eq (by ring))
    · have hsub := classicalIncLoc_sub_le_bulk hN1 hκ₀ hle (hbulk_a' j).1 (hbulk_a j).2
      rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
      have hdiff : (((blockIdx (le_of_lt hN) j).val -
          (blockIdx (le_of_lt hN') j).val : ℕ) : ℝ) = |(m : ℝ)| := by
        rw [blockIdx_def, blockIdx_def]; dsimp
        have h1 : a' + j.val ≤ a + j.val := by
          have : (blockIdx (le_of_lt hN') j).val ≤ (blockIdx (le_of_lt hN) j).val := hle
          rw [blockIdx_def, blockIdx_def] at this; dsimp at this; exact this
        rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_add]
        have hm_np : (m : ℝ) ≤ 0 := by
          have : (a' : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : a' ≤ a)
          rw [hm]; push_cast; linarith
        rw [abs_of_nonpos hm_np, hm]; push_cast; ring
      rw [hdiff, ← hCsp_eq, mul_div_assoc] at hsub
      exact hsub.trans ((mul_le_mul_of_nonneg_left hm_div_le hCsp_pos.le).trans_eq (by ring))
  exact ⟨hnear_sh, hblk_tot⟩

private lemma shifted_fm_bd_aux
    {κ' τ C_sp C_lin C_rig C_m1 C_blk C_log C_b0 C_fm C_E B₀ : ℝ}
    {N K : ℕ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (_hτ_le : τ ≤ 1 / 1000)
    (hN_pos : (0 : ℝ) < N) (hK1 : 1 ≤ K) (hCE : 0 ≤ C_E)
    (hCsp_pos : 0 < C_sp) (hClin_pos : 0 < C_lin) (hCrig_pos : 0 < C_rig)
    (hCm1_pos : 0 < C_m1) (hCblk_pos : 0 < C_blk) (hClog_pos : 0 < C_log)
    (hCb0_eq : C_b0 = C_blk + C_lin * C_m1 * (C_E + C_sp * C_m1))
    (hCfm_eq : C_fm = 2 * (C_blk * C_log / Real.pi +
      (4 * C_rig * C_b0 / Real.pi ^ 2) * C_log +
      (2 * C_rig * C_lin * C_m1 / Real.pi) * C_log +
      2 * C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1)))
    (hB₀_eq : B₀ = C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) (_hB₀_nn : 0 ≤ B₀)
    (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hpow_14_1 : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (hL_log_le : 2 * (Real.log (max 1 N : ℝ) + 1) ≤ C_log * (N : ℝ) ^ τ)
    (hN_α : ∀ α : ℝ, α ≤ -(1 / 4 : ℝ) + 14 * τ →
      (N : ℝ) ^ α ≤ (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ))
    (m : ℤ) (hm_abs_le : |(m : ℝ)| ≤ C_m1 * (N : ℝ) ^ (4 * τ))
    (hm_div_le : |(m : ℝ)| / (N : ℝ) ≤ C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) :
    2 * (K : ℝ) * (((N : ℝ) / Real.pi) * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) *
          (2 * (Real.log (max 1 N : ℝ) + 1)) +
        B₀ * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) +
            C_lin * (|(m : ℝ)| / (N : ℝ)) *
              (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * (|(m : ℝ)| / (N : ℝ)))) *
          ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * (2 * (Real.log (max 1 N : ℝ) + 1)) +
        B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) *
          (2 * (Real.log (max 1 N : ℝ) + 1)) +
        B₀ * (16 / (Real.pi * κ') ^ 2) *
          ((N : ℝ) * (C_sp * C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) + 4 * |(m : ℝ)|)) ≤
      C_fm * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hL_log_nn : 0 ≤ 2 * (Real.log (max 1 N : ℝ) + 1) := by
    have : 0 ≤ Real.log (max 1 N : ℝ) := Real.log_nonneg (by norm_cast; exact le_max_left _ _)
    linarith only [this]
  have hCb_bd : C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) +
      C_lin * (|(m : ℝ)| / (N : ℝ)) *
        (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * (|(m : ℝ)| / (N : ℝ))) ≤
      C_b0 * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := by
    have hm1 : C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * (|(m : ℝ)| / (N : ℝ)) ≤
        (C_E + C_sp * C_m1) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      calc _ ≤ C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
            C_sp * (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by gcongr
        _ ≤ C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
            C_sp * (C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by gcongr
        _ = _ := by ring
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) =
        (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc _ ≤ C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) +
          C_lin * (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            ((C_E + C_sp * C_m1) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = C_b0 * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := by rw [hCb0_eq, ← hpow]; ring
  have ht1 : (K : ℝ) * (((N : ℝ) / Real.pi) * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) *
        (2 * (Real.log (max 1 N : ℝ) + 1))) ≤
      (C_blk * C_log / Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) *
        (N : ℝ) ^ τ = (N : ℝ) ^ (-(1 / 2 : ℝ) + 5 * τ) := by
      rw [show (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 : ℝ)
        from by rw [Real.rpow_one], ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
        ← Real.rpow_add hN_pos]; congr 1; ring
    have h1_mul : ((N : ℝ) / Real.pi) * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) *
          (2 * (Real.log (max 1 N : ℝ) + 1)) ≤
        ((N : ℝ) / Real.pi) * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) *
          (C_log * (N : ℝ) ^ τ) :=
      mul_le_mul_of_nonneg_left hL_log_le (by positivity)
    calc _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (((N : ℝ) / Real.pi) *
            (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) * (C_log * (N : ℝ) ^ τ)) :=
          mul_le_mul hK_hi h1_mul (mul_nonneg (by positivity) hL_log_nn) (by positivity)
      _ = (C_blk * C_log / Real.pi) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) *
            (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ τ) := by ring
      _ = (C_blk * C_log / Real.pi) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 5 * τ) := by rw [hpow]
      _ ≤ (C_blk * C_log / Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
          exact mul_le_mul_of_nonneg_left (hN_α _ (by linarith only [hτ_pos])) (by positivity)
  have ht2 : (K : ℝ) * (B₀ * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) +
          C_lin * (|(m : ℝ)| / (N : ℝ)) *
            (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * (|(m : ℝ)| / (N : ℝ)))) *
        ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * (2 * (Real.log (max 1 N : ℝ) + 1))) ≤
      ((4 * C_rig * C_b0 / Real.pi ^ 2) * C_log) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    have heqK : (K : ℝ) * (B₀ * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) +
          C_lin * (|(m : ℝ)| / (N : ℝ)) *
            (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * (|(m : ℝ)| / (N : ℝ)))) *
        ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * (2 * (Real.log (max 1 N : ℝ) + 1))) =
        B₀ * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) +
          C_lin * (|(m : ℝ)| / (N : ℝ)) *
            (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * (|(m : ℝ)| / (N : ℝ)))) *
        ((N : ℝ) / Real.pi) ^ 2 * (2 * (Real.log (max 1 N : ℝ) + 1)) := by
      field_simp [hK_pos.ne']
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) *
        (N : ℝ) ^ 2 * (N : ℝ) ^ τ = (N : ℝ) ^ (-(3 / 4 : ℝ) + 9 * τ) := by
      have hN2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [← hN2, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; ring
    have hCb0_nn : 0 ≤ C_b0 := by rw [hCb0_eq]; positivity
    have hpref : B₀ * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) +
          C_lin * (|(m : ℝ)| / (N : ℝ)) *
            (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * (|(m : ℝ)| / (N : ℝ)))) *
          ((N : ℝ) / Real.pi) ^ 2 ≤
        (C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) * (C_b0 * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) *
          ((N : ℝ) / Real.pi) ^ 2 := by rw [hB₀_eq]; gcongr
    have h4_le : C_rig * C_b0 * C_log / Real.pi ^ 2 ≤
        (4 * C_rig * C_b0 / Real.pi ^ 2) * C_log := by
      have hnn : 0 ≤ C_rig * C_b0 * C_log / Real.pi ^ 2 := by positivity
      linarith only [hnn, show (4 * C_rig * C_b0 / Real.pi ^ 2) * C_log =
        4 * (C_rig * C_b0 * C_log / Real.pi ^ 2) by ring]
    calc _ = B₀ * _ * ((N : ℝ) / Real.pi) ^ 2 * (2 * (Real.log (max 1 N : ℝ) + 1)) := heqK
      _ ≤ (C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) * (C_b0 * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) *
            ((N : ℝ) / Real.pi) ^ 2 * (C_log * (N : ℝ) ^ τ) :=
          mul_le_mul hpref hL_log_le hL_log_nn (by positivity)
      _ = (C_rig * C_b0 * C_log / Real.pi ^ 2) *
            ((N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) *
              (N : ℝ) ^ 2 * (N : ℝ) ^ τ) := by ring
      _ = (C_rig * C_b0 * C_log / Real.pi ^ 2) * (N : ℝ) ^ (-(3 / 4 : ℝ) + 9 * τ) := by rw [hpow]
      _ ≤ ((4 * C_rig * C_b0 / Real.pi ^ 2) * C_log) * (N : ℝ) ^ (-(3 / 4 : ℝ) + 9 * τ) :=
          mul_le_mul_of_nonneg_right h4_le (by positivity)
      _ ≤ ((4 * C_rig * C_b0 / Real.pi ^ 2) * C_log) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
          exact mul_le_mul_of_nonneg_left (hN_α _ (by linarith only [hτ_pos])) (by positivity)
  have ht3 : (K : ℝ) * (B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) *
        (2 * (Real.log (max 1 N : ℝ) + 1))) ≤
      ((2 * C_rig * C_lin * C_m1 / Real.pi) * C_log) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) *
        (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) * (N : ℝ) ^ τ =
        (N : ℝ) ^ (-(3 / 4 : ℝ) + 9 * τ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add_one hN_pos.ne',
        ← Real.rpow_add hN_pos]; congr 1; ring
    have hpref : (K : ℝ) * (B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi)) ≤
        (N : ℝ) ^ (1 / 4 : ℝ) * ((C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) * C_lin *
          (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) * ((N : ℝ) / Real.pi)) := by
      rw [hB₀_eq]; gcongr
    have h2_le : C_rig * C_lin * C_m1 * C_log / Real.pi ≤
        (2 * C_rig * C_lin * C_m1 / Real.pi) * C_log := by
      have hnn : 0 ≤ C_rig * C_lin * C_m1 * C_log / Real.pi := by positivity
      linarith only [hnn, show (2 * C_rig * C_lin * C_m1 / Real.pi) * C_log =
        2 * (C_rig * C_lin * C_m1 * C_log / Real.pi) by ring]
    calc _ = ((K : ℝ) * (B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi))) *
            (2 * (Real.log (max 1 N : ℝ) + 1)) := by ring
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) * C_lin *
            (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) * ((N : ℝ) / Real.pi)) *
            (C_log * (N : ℝ) ^ τ) := mul_le_mul hpref hL_log_le hL_log_nn (by positivity)
      _ = (C_rig * C_lin * C_m1 * C_log / Real.pi) *
            ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) *
              (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) * (N : ℝ) ^ τ) := by ring
      _ = (C_rig * C_lin * C_m1 * C_log / Real.pi) * (N : ℝ) ^ (-(3 / 4 : ℝ) + 9 * τ) := by
          rw [hpow]
      _ ≤ ((2 * C_rig * C_lin * C_m1 / Real.pi) * C_log) *
            (N : ℝ) ^ (-(3 / 4 : ℝ) + 9 * τ) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ ≤ ((2 * C_rig * C_lin * C_m1 / Real.pi) * C_log) *
            (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
          exact mul_le_mul_of_nonneg_left (hN_α _ (by linarith only [hτ_pos])) (by positivity)
  have ht4 : (K : ℝ) * (B₀ * (16 / (Real.pi * κ') ^ 2) *
        ((N : ℝ) * (C_sp * C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) + 4 * |(m : ℝ)|)) ≤
      (2 * C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1)) *
        (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    have hN_del : (N : ℝ) * (C_sp * C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) + 4 * |(m : ℝ)| ≤
        (C_sp * C_m1 + 4 * C_m1) * (N : ℝ) ^ (4 * τ) := by
      have heq1 : (N : ℝ) * (C_sp * C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) =
          C_sp * C_m1 * (N : ℝ) ^ (4 * τ) := by
        rw [mul_comm (N : ℝ), mul_assoc, ← Real.rpow_add_one hN_pos.ne']; ring_nf
      have h4m := mul_le_mul_of_nonneg_left hm_abs_le (by norm_num : (0 : ℝ) ≤ 4)
      rw [heq1]; linarith only [h4m]
    have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (4 * τ) =
        (N : ℝ) ^ (-(3 / 4 : ℝ) + 8 * τ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    have hκ'_pos : 0 < κ' := hκ'.1
    have h2_le : C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1) ≤
        2 * C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1) := by
      have hnn : 0 ≤ C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1) := by positivity
      linarith only [hnn]
    calc _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            (16 / (Real.pi * κ') ^ 2) * ((C_sp * C_m1 + 4 * C_m1) * (N : ℝ) ^ (4 * τ))) := by
          rw [hB₀_eq]; gcongr
      _ = (C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1)) *
            ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (4 * τ)) := by ring
      _ = (C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1)) *
            (N : ℝ) ^ (-(3 / 4 : ℝ) + 8 * τ) := by rw [hpow]
      _ ≤ (2 * C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1)) *
            (N : ℝ) ^ (-(3 / 4 : ℝ) + 8 * τ) := mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (hN_α _ (by linarith only [hτ_pos])) (by positivity)
  calc _ = 2 * ((K : ℝ) * (((N : ℝ) / Real.pi) * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)) *
          (2 * (Real.log (max 1 N : ℝ) + 1))) +
        (K : ℝ) * (B₀ * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) +
            C_lin * (|(m : ℝ)| / (N : ℝ)) *
              (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * (|(m : ℝ)| / (N : ℝ)))) *
          ((N : ℝ) / Real.pi) ^ 2 / (K : ℝ) * (2 * (Real.log (max 1 N : ℝ) + 1))) +
        (K : ℝ) * (B₀ * C_lin * (|(m : ℝ)| / (N : ℝ)) * ((N : ℝ) / Real.pi) *
          (2 * (Real.log (max 1 N : ℝ) + 1))) +
        (K : ℝ) * (B₀ * (16 / (Real.pi * κ') ^ 2) *
          ((N : ℝ) * (C_sp * C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) + 4 * |(m : ℝ)|))) := by ring
    _ ≤ 2 * ((C_blk * C_log / Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) +
          ((4 * C_rig * C_b0 / Real.pi ^ 2) * C_log) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) +
          ((2 * C_rig * C_lin * C_m1 / Real.pi) * C_log) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) +
          (2 * C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1)) *
            (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ)) := by gcongr
    _ = C_fm * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by rw [hCfm_eq]; ring

private lemma shifted_near_bd_aux
    {τ C_blk : ℝ} {N K j_cut : ℕ} (hτ_pos : 0 < τ) (hN_pos : (0 : ℝ) < N)
    (hCblk_pos : 0 < C_blk) (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hjcut_lo : (N : ℝ) ^ (5 * τ) ≤ (j_cut : ℝ))
    (hjcut_hi : (j_cut : ℝ) ≤ 2 * (N : ℝ) ^ (5 * τ))
    (hN_α : ∀ α : ℝ, α ≤ -(1 / 4 : ℝ) + 14 * τ →
      (N : ℝ) ^ α ≤ (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ)) :
    2 * (j_cut : ℝ) ^ 2 *
        (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) / ((1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)))) +
      2 * (K : ℝ) ^ 2 * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) /
        ((Real.pi / 2) * (j_cut : ℝ) / (N : ℝ))) ≤
      (16 * C_blk + 32 * C_blk / Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
  have hpow1 : ((N : ℝ) ^ (5 * τ)) ^ 2 * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) /
      (N : ℝ) ^ (-(3 / 2 : ℝ)) = (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (5 * τ)) 2, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_add hN_pos, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1; ring
  have h1 : 2 * (j_cut : ℝ) ^ 2 * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) /
        ((1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)))) ≤
      16 * C_blk * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    calc _ ≤ 2 * (2 * (N : ℝ) ^ (5 * τ)) ^ 2 *
          (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) /
            ((1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)))) := by gcongr
      _ = 16 * C_blk * (((N : ℝ) ^ (5 * τ)) ^ 2 * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) /
            (N : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ = 16 * C_blk * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by rw [hpow1]
  have hpow2 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) /
      ((N : ℝ) ^ (5 * τ) / (N : ℝ)) = (N : ℝ) ^ (-(1 / 4 : ℝ) - τ) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_add hN_pos, div_div_eq_mul_div, ← Real.rpow_add_one hN_pos.ne',
      div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]; congr 1; ring
  have h2 : 2 * (K : ℝ) ^ 2 * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) /
        ((Real.pi / 2) * (j_cut : ℝ) / (N : ℝ))) ≤
      (32 * C_blk / Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    have hj_pos : (0 : ℝ) < (Real.pi / 2) * ((N : ℝ) ^ (5 * τ)) / (N : ℝ) := by positivity
    calc _ ≤ 2 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) /
            ((Real.pi / 2) * (N : ℝ) ^ (5 * τ) / (N : ℝ))) := by gcongr
      _ = (4 * C_blk / Real.pi) * (((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 *
            (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) / ((N : ℝ) ^ (5 * τ) / (N : ℝ))) := by ring
      _ = (4 * C_blk / Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ) - τ) := by rw [hpow2]
      _ ≤ (32 * C_blk / Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
          refine mul_le_mul ?_ (hN_α _ (by linarith only [hτ_pos])) (by positivity) (by positivity)
          gcongr; norm_num
  linarith only [h1, h2]

private lemma shifted_split_eq_aux
    {N a a' K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
    {E : ℝ} (v : Fin K → ℝ)
    (hm_lo : K + ((a' : ℤ) - (a : ℤ)).natAbs < a)
    (hm_hi : a + 2 * K + ((a' : ℤ) - (a : ℤ)).natAbs < N) :
    let y₀ : BlockExt N a K → ℝ := fun r ↦ classicalIncLoc N r.1
    let y₁ : BlockExt N a' K → ℝ := fun r' ↦ classicalIncLoc N r'.1
    let m : ℤ := (a' : ℤ) - (a : ℤ)
    let Δ : ℝ := (m : ℝ) / ((N : ℝ) * stdSemicircleDensity E)
    condBlockPotential (le_of_lt hN') y₁ (fun j ↦ v j + Δ) -
      condBlockPotential (le_of_lt hN) y₀ v - shiftPotConst ha hN ha' hN' E =
      ((N : ℝ) / 4 * (∑ j : Fin K, (v j + Δ) ^ 2) - (N : ℝ) / 4 * (∑ j : Fin K, (v j) ^ 2) -
        (N : ℝ) / 4 * ∑ j : Fin K, (2 * Δ * classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ ^ 2)) -
      ((∑ j : Fin K, ∑ r ∈ (extShiftFinset0 (N := N) (a := a) (K := K) m).1,
          (Real.log (if (shiftBlockExt ha' hN' m r).1.val < a' then
              (v j + Δ) - classicalIncLoc N (shiftBlockExt ha' hN' m r).1
            else classicalIncLoc N (shiftBlockExt ha' hN' m r).1 - (v j + Δ)) -
           Real.log (if r.1.val < a then v j - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - v j))) +
       (∑ j : Fin K, ∑ r ∈ (extShiftFinset0 (N := N) (a := a) (K := K) m).2.1,
          ((Real.log (if (shiftBlockExt ha' hN' m r).1.val < a' then
              (v j + Δ) - classicalIncLoc N (shiftBlockExt ha' hN' m r).1
            else classicalIncLoc N (shiftBlockExt ha' hN' m r).1 - (v j + Δ)) -
            Real.log (if (shiftBlockExt ha' hN' m r).1.val < a' then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) -
                classicalIncLoc N (shiftBlockExt ha' hN' m r).1
            else classicalIncLoc N (shiftBlockExt ha' hN' m r).1 -
              classicalIncLoc N (blockIdx (le_of_lt hN') j))) -
           (Real.log (if r.1.val < a then v j - classicalIncLoc N r.1
              else classicalIncLoc N r.1 - v j) -
            Real.log (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j))))) -
       (∑ j : Fin K, ∑ r ∈ (extShiftFinset0 (N := N) (a := a) (K := K) m).2.2,
          (Real.log (if r.1.val < a then v j - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - v j) -
           Real.log (if r.1.val < a then
              classicalIncLoc N (blockIdx (le_of_lt hN) j) - classicalIncLoc N r.1
            else classicalIncLoc N r.1 - classicalIncLoc N (blockIdx (le_of_lt hN) j)))) +
       (∑ j : Fin K, ∑ r' ∈ (extShiftFinset0 (N := N) (a := a') (K := K) (-m)).2.2,
          (Real.log (if r'.1.val < a' then (v j + Δ) - classicalIncLoc N r'.1
            else classicalIncLoc N r'.1 - (v j + Δ)) -
           Real.log (if r'.1.val < a' then
              classicalIncLoc N (blockIdx (le_of_lt hN') j) - classicalIncLoc N r'.1
            else classicalIncLoc N r'.1 - classicalIncLoc N (blockIdx (le_of_lt hN') j))))) := by
  dsimp only
  let m : ℤ := (a' : ℤ) - (a : ℤ)
  let Δ : ℝ := (m : ℝ) / ((N : ℝ) * stdSemicircleDensity E)
  have hvan := vandermonde_shift_eq v Δ
  have hext_split := extSum_split_shift ha hN ha' hN' Δ v hm_lo hm_hi
  rw [condBlockPotential_def, condBlockPotential_def, shiftPotConst_def]
  rw [hvan, ← hext_split]
  have hU0 : (extShiftFinset0 (N := N) (a := a) (K := K) m).2.1 ∪
      (extShiftFinset0 (N := N) (a := a) (K := K) m).2.2 =
      Finset.univ.filter fun r : BlockExt N a K ↦ r.1.val + K ≤ a ∨ a + 2 * K ≤ r.1.val := by
    ext r; simp only [extShiftFinset0_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; tauto
  have hU1 : (extShiftFinset0 (N := N) (a := a') (K := K) (-m)).2.1 ∪
      (extShiftFinset0 (N := N) (a := a') (K := K) (-m)).2.2 =
      Finset.univ.filter fun r' : BlockExt N a' K ↦
        r'.1.val + K ≤ a' ∨ a' + 2 * K ≤ r'.1.val := by
    ext r'; simp only [extShiftFinset0_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; tauto
  dsimp only; rw [hU0, hU1]; ring

private lemma shifted_quad_fe_bd_aux
    {E κ' τ ρ₀ C_rig C_m1 B₀ B₁ : ℝ} {N K : ℕ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (_hτ_le : τ ≤ 1 / 1000)
    (hN_pos : (0 : ℝ) < N) (hρ₀_eq : ρ₀ = stdSemicircleDensity E) (hρ₀ : 0 < ρ₀)
    (hCrig_pos : 0 < C_rig) (hCm1_pos : 0 < C_m1)
    (hB₀_eq : B₀ = C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) (hB₁_eq : B₁ = 2 * B₀)
    (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hN_α : ∀ α : ℝ, α ≤ -(1 / 4 : ℝ) + 14 * τ →
      (N : ℝ) ^ α ≤ (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ))
    (m : ℤ) (hm_nat_le : (m.natAbs : ℝ) ≤ C_m1 * (N : ℝ) ^ (4 * τ))
    (hm_div_le : |(m : ℝ)| / (N : ℝ) ≤ C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) :
    let Δ : ℝ := (m : ℝ) / ((N : ℝ) * stdSemicircleDensity E)
    (N : ℝ) / 2 * |Δ| * (K : ℝ) * B₀ ≤
      (C_m1 * C_rig / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) ∧
    (K : ℝ) * (2 * (m.natAbs : ℝ)) * (2 / κ') * B₀ ≤
      (8 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) ∧
    (K : ℝ) * (2 * (((-m).natAbs : ℝ))) * (2 / κ') * B₁ ≤
      (16 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
  intro Δ
  have hκ'_pos : 0 < κ' := hκ'.1
  have hquad_bd : (N : ℝ) / 2 * |Δ| * (K : ℝ) * B₀ ≤
      (C_m1 * C_rig / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    have hΔ_bd : |Δ| ≤ (C_m1 / ρ₀) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      dsimp only [Δ]; rw [← hρ₀_eq]
      calc |(m : ℝ) / ((N : ℝ) * ρ₀)| = ρ₀⁻¹ * (|(m : ℝ)| / (N : ℝ)) := by
            rw [abs_div, abs_of_pos (mul_pos hN_pos hρ₀)]; ring
        _ ≤ ρ₀⁻¹ * (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by gcongr
        _ = (C_m1 / ρ₀) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by ring
    have hpow : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (1 / 4 : ℝ) *
        (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) = (N : ℝ) ^ (-(3 / 4 : ℝ) + 8 * τ) := by
      rw [mul_comm (N : ℝ), ← Real.rpow_add_one hN_pos.ne', ← Real.rpow_add hN_pos,
        ← Real.rpow_add hN_pos]; congr 1; ring
    have hN2 : (N : ℝ) / 2 ≤ (N : ℝ) := by linarith only [hN_pos]
    calc (N : ℝ) / 2 * |Δ| * (K : ℝ) * B₀
        ≤ (N : ℝ) * ((C_m1 / ρ₀) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            ((N : ℝ) ^ (1 / 4 : ℝ)) * (C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by
          rw [hB₀_eq]; gcongr
      _ = (C_m1 * C_rig / ρ₀) * ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) *
            (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by ring
      _ = (C_m1 * C_rig / ρ₀) * (N : ℝ) ^ (-(3 / 4 : ℝ) + 8 * τ) := by rw [hpow]
      _ ≤ (C_m1 * C_rig / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
          exact mul_le_mul_of_nonneg_left (hN_α _ (by linarith only [hτ_pos])) (by positivity)
  have hfe0_bd : (K : ℝ) * (2 * (m.natAbs : ℝ)) * (2 / κ') * B₀ ≤
      (8 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
        (N : ℝ) ^ (-(3 / 4 : ℝ) + 8 * τ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    have h48 : 4 * C_m1 * C_rig / κ' ≤ 8 * C_m1 * C_rig / κ' := by
      have hnn : 0 ≤ 4 * C_m1 * C_rig / κ' := by positivity
      linarith only [hnn, show 8 * C_m1 * C_rig / κ' = 2 * (4 * C_m1 * C_rig / κ') by ring]
    calc (K : ℝ) * (2 * (m.natAbs : ℝ)) * (2 / κ') * B₀
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (2 * (C_m1 * (N : ℝ) ^ (4 * τ))) * (2 / κ') *
            (C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by rw [hB₀_eq]; gcongr
      _ = (4 * C_m1 * C_rig / κ') *
            ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by ring
      _ = (4 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(3 / 4 : ℝ) + 8 * τ) := by rw [hpow]
      _ ≤ (8 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(3 / 4 : ℝ) + 8 * τ) :=
          mul_le_mul_of_nonneg_right h48 (by positivity)
      _ ≤ (8 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
          exact mul_le_mul_of_nonneg_left (hN_α _ (by linarith only [hτ_pos])) (by positivity)
  have hfe1_bd : (K : ℝ) * (2 * (((-m).natAbs : ℝ))) * (2 / κ') * B₁ ≤
      (16 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
    rw [Int.natAbs_neg, hB₁_eq]
    calc (K : ℝ) * (2 * (m.natAbs : ℝ)) * (2 / κ') * (2 * B₀)
        = 2 * ((K : ℝ) * (2 * (m.natAbs : ℝ)) * (2 / κ') * B₀) := by ring
      _ ≤ 2 * ((8 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ)) := by gcongr
      _ = (16 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by ring
  exact ⟨hquad_bd, hfe0_bd, hfe1_bd⟩

private lemma exists_shifted_potential_const_bound_body
    {E κ' τ C_m C_E ρ₀ κ₀ L_ρ C_sp C_lin C_rig C_m1 C_sp1 C_blk C_log C_b0 C_fm C_tot : ℝ}
    (_hE : E ∈ Ioo (-2 : ℝ) 2) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (_hCm : 0 ≤ C_m) (hCE : 0 ≤ C_E)
    (hρ₀_eq : ρ₀ = stdSemicircleDensity E) (hρ₀ : 0 < ρ₀)
    (hκ₀_pos : 0 < κ₀) (hκ₀_le : κ₀ ≤ κ' / 2) (hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hE_mem : E ∈ Icc (-2 + κ₀ / 2) (2 - κ₀ / 2))
    (hLρ_eq : L_ρ = 1 / (Real.pi * Real.sqrt ((κ₀ / 2) * (4 - κ₀ / 2))))
    (hCsp_eq : C_sp = 2 * Real.pi / Real.sqrt κ₀)
    (hClin_eq : C_lin = L_ρ * C_sp / ρ₀)
    (hCrig_eq : C_rig = 120 * (κ' / 2) ^ (-(1 / 3 : ℝ)))
    (hCm1_eq : C_m1 = C_m + 1)
    (hCsp1_eq : C_sp1 = C_sp * C_m1 + C_E + 2 * C_sp)
    (hCblk_eq : C_blk = C_lin * C_m1 * (C_sp1 + C_sp * C_m1))
    (hClog_eq : C_log = 2 * (1 / τ + 1))
    (hCb0_eq : C_b0 = C_blk + C_lin * C_m1 * (C_E + C_sp * C_m1))
    (hCfm_eq : C_fm = 2 * (C_blk * C_log / Real.pi +
      (4 * C_rig * C_b0 / Real.pi ^ 2) * C_log +
      (2 * C_rig * C_lin * C_m1 / Real.pi) * C_log +
      2 * C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1)))
    (hCtot_eq : C_tot = (C_m1 * C_rig / ρ₀) + (24 * C_m1 * C_rig / κ') + C_fm +
      (16 * C_blk + 32 * C_blk / Real.pi))
    (_hLρ_pos : 0 < L_ρ) (hCsp_pos : 0 < C_sp) (hClin_pos : 0 < C_lin)
    (hCrig_pos : 0 < C_rig) (hCm1_pos : 0 < C_m1) (_hCsp1_pos : 0 < C_sp1)
    (hCblk_pos : 0 < C_blk) (hClog_pos : 0 < C_log)
    {N₁ N₂ N₃ N₄ N₅ N₆ N₇ N₈ : ℕ}
    (hN₁_4 : 4 ≤ N₁) (hN₁ : ∀ N : ℕ, N₁ ≤ N → (4 / κ₀) * (N : ℝ) ^ (-1 : ℝ) ≤ 1)
    (_hN₂_4 : 4 ≤ N₂) (hN₂ : ∀ N : ℕ, N₂ ≤ N → (C_m1 + 5) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ κ' / 4)
    (_hN₃_4 : 4 ≤ N₃) (hN₃ : ∀ N : ℕ, N₃ ≤ N → C_blk * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1)
    (_hN₄_4 : 4 ≤ N₄) (hN₄ : ∀ N : ℕ, N₄ ≤ N → 2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) * τ) ≤ Real.pi / 4)
    (_hN₅_4 : 4 ≤ N₅)
    (hN₅ : ∀ N : ℕ, N₅ ≤ N → 2 * C_rig * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) ≤ Real.pi / 4)
    (_hN₆_4 : 4 ≤ N₆)
    (hN₆ : ∀ N : ℕ, N₆ ≤ N → C_blk * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) ≤ 1 / 2)
    (_hN₇_4 : 4 ≤ N₇)
    (hN₇ : ∀ N : ℕ, N₇ ≤ N → C_tot * (N : ℝ) ^ (-(1 / 20 : ℝ) + 14 * τ) ≤ 1)
    (_hN₈_4 : 4 ≤ N₈) (_hN₈ : ∀ N : ℕ, N₈ ≤ N → 1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ 1 / 2)
    {N a a' K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
    (hK1 : 1 ≤ K)
    (hN_ge1 : N₁ ≤ N) (hN_ge2 : N₂ ≤ N) (hN_ge3 : N₃ ≤ N) (hN_ge4 : N₄ ≤ N)
    (hN_ge5 : N₅ ≤ N) (hN_ge6 : N₆ ≤ N) (hN_ge7 : N₇ ≤ N) (_hN_ge8 : N₈ ≤ N)
    (ha_lo : κ' * (N : ℝ) ≤ (a : ℝ) + 1) (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (ha'_lo : κ' * (N : ℝ) ≤ (a' : ℝ) + 1) (ha'K_hi : ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hK_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ))
    (hK_hi : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hm_bd : (|(((a' : ℤ) - (a : ℤ) : ℤ) : ℝ)|) ≤ C_m * (N : ℝ) ^ (4 * τ))
    (hblk_E : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤ C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    (v : Fin K → ℝ)
    (hv_ch : v ∈ blockChamber K (classicalIncLoc N (blockLeftIdx ha hN).1)
      (classicalIncLoc N (blockRightIdx hN).1))
    (hv_rig : ∀ j : Fin K, |v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤
      3 * bulkRigidityScale N κ' τ)
    (hv_wallL : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ v ⟨0, hK1⟩ - classicalIncLoc N (blockLeftIdx ha hN).1)
    (hv_wallR : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hN).1 - v ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩) :
    let y₀ : BlockExt N a K → ℝ := fun r ↦ classicalIncLoc N r.1
    let y₁ : BlockExt N a' K → ℝ := fun r' ↦ classicalIncLoc N r'.1
    let m : ℤ := (a' : ℤ) - (a : ℤ)
    let Δ : ℝ := (m : ℝ) / ((N : ℝ) * stdSemicircleDensity E)
    (fun j ↦ v j + Δ) ∈
        blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN')) ∧
      |condBlockPotential (le_of_lt hN') y₁ (fun j ↦ v j + Δ) -
          condBlockPotential (le_of_lt hN) y₀ v -
          shiftPotConst ha hN ha' hN' E| ≤
        (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  dsimp only
  let y₀ : BlockExt N a K → ℝ := fun r ↦ classicalIncLoc N r.1
  let y₁ : BlockExt N a' K → ℝ := fun r' ↦ classicalIncLoc N r'.1
  let m : ℤ := (a' : ℤ) - (a : ℤ)
  let Δ : ℝ := (m : ℝ) / ((N : ℝ) * stdSemicircleDensity E)
  have hN1 : 1 ≤ N := le_trans (by omega : 1 ≤ N₁) hN_ge1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNκ₀4 : 4 ≤ κ₀ * (N : ℝ) := by
    have h1 := hN₁ N hN_ge1
    rw [Real.rpow_neg_one] at h1
    have h2 : (4 / κ₀) / (N : ℝ) ≤ 1 := by simpa [div_eq_mul_inv] using h1
    rw [div_le_one hN_pos] at h2
    calc 4 = κ₀ * (4 / κ₀) := by field_simp [hκ₀_pos.ne']
      _ ≤ κ₀ * (N : ℝ) := mul_le_mul_of_nonneg_left h2 hκ₀_pos.le
  have hNκ₀ : 2 ≤ κ₀ * (N : ℝ) := by linarith
  have hm_abs_le : |(m : ℝ)| ≤ C_m1 * (N : ℝ) ^ (4 * τ) := by
    refine hm_bd.trans (mul_le_mul_of_nonneg_right (by rw [hCm1_eq]; linarith)
      (Real.rpow_nonneg hN_pos.le _))
  have hm_nat_le : (m.natAbs : ℝ) ≤ C_m1 * (N : ℝ) ^ (4 * τ) := by
    have heq : (m.natAbs : ℝ) = |(m : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  have h4τ_le_14 : (N : ℝ) ^ (4 * τ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)
  have hm_div_le : |(m : ℝ)| / (N : ℝ) ≤ C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    rw [div_le_iff₀ hN_pos]
    calc |(m : ℝ)| ≤ C_m1 * (N : ℝ) ^ (4 * τ) := hm_abs_le
      _ = C_m1 * ((N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ)) := by
          congr 1; rw [← Real.rpow_add_one hN_pos.ne']; ring_nf
      _ = C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) := by ring
  have h3Km_small : 3 * (K : ℝ) + (m.natAbs : ℝ) + 2 ≤ (κ' / 4) * (N : ℝ) := by
    have h1 := hN₂ N hN_ge2
    have hN34 : (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) := by
      rw [← Real.rpow_add_one hN_pos.ne']; ring_nf
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow h1_le_N (by norm_num)
    calc 3 * (K : ℝ) + (m.natAbs : ℝ) + 2
        ≤ 3 * (N : ℝ) ^ (1 / 4 : ℝ) + C_m1 * (N : ℝ) ^ (4 * τ) + 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
          linarith
      _ ≤ 3 * (N : ℝ) ^ (1 / 4 : ℝ) + C_m1 * (N : ℝ) ^ (1 / 4 : ℝ) +
            2 * (N : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = (C_m1 + 5) * (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) := by rw [hN34]; ring
      _ ≤ (κ' / 4) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hN_pos.le
  have hm_small : (K : ℝ) + (m.natAbs : ℝ) + 2 ≤ (κ' / 4) * (N : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have hm_lo : K + m.natAbs < a := by
    have h1 : (K : ℝ) + (m.natAbs : ℝ) + 2 ≤ κ' * (N : ℝ) := by linarith [hκ'.1]
    have h2 : (K : ℝ) + (m.natAbs : ℝ) < (a : ℝ) := by linarith
    exact_mod_cast h2
  have hm_hi : a + 2 * K + m.natAbs < N := by
    have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast haK_hi
    have h1 : (a : ℝ) + 2 * (K : ℝ) + (m.natAbs : ℝ) + 2 ≤ (N : ℝ) - (3 / 4) * κ' * (N : ℝ) := by
      linarith
    have h2 : (a : ℝ) + 2 * (K : ℝ) + (m.natAbs : ℝ) < (N : ℝ) := by
      linarith [mul_pos hκ'.1 hN_pos]
    exact_mod_cast h2
  have hbulk_idx : ∀ (idx : ℕ) (hidx : idx < N),
      κ₀ * (N : ℝ) ≤ (idx + 1 : ℝ) → (idx + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) →
      (κ₀ * (N : ℝ) ≤ (idx + 1 : ℝ) ∧ (idx + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ)) :=
    fun _ _ h1 h2 ↦ ⟨h1, h2⟩
  have hbulk_a : ∀ j : Fin K,
      κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ∧
      ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := fun j ↦ by
    rw [blockIdx_def]; dsimp; rw [Nat.cast_add]
    have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast haK_hi
    have hj1 : (j.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
    have hκ₀N : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by gcongr; linarith only [hκ₀_le, hκ'.1]
    have h1κ₀N : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      gcongr; linarith only [hκ₀_le, hκ'.1]
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    exact ⟨by linarith only [ha_lo, hκ₀N, hj_nn], by linarith only [haK_le, hj1, h1κ₀N]⟩
  have hbulk_a' : ∀ j : Fin K,
      κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN') j).val + 1 : ℝ) ∧
      ((blockIdx (le_of_lt hN') j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := fun j ↦ by
    rw [blockIdx_def]; dsimp; rw [Nat.cast_add]
    have ha'K_le : (a' : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast ha'K_hi
    have hj1 : (j.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
    have hκ₀N : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by gcongr; linarith only [hκ₀_le, hκ'.1]
    have h1κ₀N : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      gcongr; linarith only [hκ₀_le, hκ'.1]
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    exact ⟨by linarith only [ha'_lo, hκ₀N, hj_nn], by linarith only [ha'K_le, hj1, h1κ₀N]⟩
  have hpow_14_1 : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith only [hτ_le])
  have hblk_sh : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
        classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ| ≤
        C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := fun j ↦ by
    have hm_eq : ((blockIdx (le_of_lt hN') j).val : ℤ) =
        ((blockIdx (le_of_lt hN) j).val : ℤ) + m := by
      rw [blockIdx_def, blockIdx_def]; dsimp; omega
    have hsh := abs_classicalIncLoc_shift_sub_le hN1 hκ₀ hNκ₀ hE_mem hm_eq
      (hbulk_a j).1 (hbulk_a j).2 (hbulk_a' j).1 (hbulk_a' j).2
    dsimp only at hsh
    have hΔ_eq : (m : ℝ) / ((N : ℝ) * ρ₀) = Δ := by dsimp only [Δ]; rw [hρ₀_eq]
    rw [← hρ₀_eq, hΔ_eq, ← hCsp_eq, ← hLρ_eq, ← hClin_eq] at hsh
    have hsum_bd : |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| +
        C_sp * (|(m : ℝ)| / (N : ℝ)) ≤ (C_sp1 + C_sp * C_m1) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hEj := hblk_E j
      have hm1 : C_sp * (|(m : ℝ)| / (N : ℝ)) ≤ C_sp * C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc C_sp * (|(m : ℝ)| / (N : ℝ))
            ≤ C_sp * (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by gcongr
          _ ≤ C_sp * (C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by gcongr
          _ = C_sp * C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
      have hCsp_m1_nn : 0 ≤ C_sp * C_m1 := mul_nonneg hCsp_pos.le hCm1_pos.le
      have hCE_le : C_E ≤ C_sp1 := by rw [hCsp1_eq]; linarith only [hCsp_m1_nn, hCsp_pos]
      have hN34_nn : 0 ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hN_pos.le _
      have hCE_rpow : C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ C_sp1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCE_le hN34_nn
      calc |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| + C_sp * (|(m : ℝ)| / (N : ℝ))
          ≤ C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
              add_le_add hEj hm1
        _ ≤ C_sp1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) + C_sp * C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
              add_le_add hCE_rpow le_rfl
        _ = (C_sp1 + C_sp * C_m1) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
    calc |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ|
        ≤ C_lin * (|(m : ℝ)| / (N : ℝ)) *
            (|classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| +
              C_sp * (|(m : ℝ)| / (N : ℝ))) := hsh
      _ ≤ C_lin * (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            ((C_sp1 + C_sp * C_m1) * (N : ℝ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_div_le hClin_pos.le)
            hsum_bd (by positivity) (by positivity)
      _ = C_blk * ((N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
            rw [hCblk_eq]; ring
      _ = C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
  let B₀ : ℝ := 3 * bulkRigidityScale N κ' τ
  have hB₀_eq : B₀ = C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    dsimp only [B₀]; rw [hCrig_eq, bulkRigidityScale_def]; ring
  have hB₀_nn : 0 ≤ B₀ := by rw [hB₀_eq]; positivity
  have hCrig_ge1 : (1 : ℝ) ≤ C_rig := by
    have hκ_pos : 0 < κ' / 2 := by linarith only [hκ'.1]
    have hκ_le1 : κ' / 2 ≤ 1 := by linarith only [hκ'.2]
    have hrpow_le1 : (κ' / 2) ^ (1 / 3 : ℝ) ≤ (1 : ℝ) := by
      simpa using Real.rpow_le_rpow hκ_pos.le hκ_le1 (by norm_num)
    have hrpow_pos : 0 < (κ' / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
    have hinv : (1 : ℝ) ≤ (κ' / 2) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hκ_pos.le]
      exact (one_le_inv₀ hrpow_pos).mpr hrpow_le1
    rw [hCrig_eq]; linarith only [hinv]
  have hδblk_le_B₀ : C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) ≤ B₀ := by
    have h1 := (hN₃ N hN_ge3).trans hCrig_ge1
    have h2 : (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) =
        (N : ℝ) ^ (-(3 / 4 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hpow_nn : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := Real.rpow_nonneg hN_pos.le _
    calc C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ)
        = (C_blk * (N : ℝ) ^ (-(3 / 4 : ℝ))) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by rw [h2]; ring
      _ ≤ C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := mul_le_mul_of_nonneg_right h1 hpow_nn
      _ = B₀ := hB₀_eq.symm
  let B₁ : ℝ := 2 * B₀
  have hB₁_eq : B₁ = 2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    dsimp only [B₁]; rw [hB₀_eq]; ring
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hv1 : ∀ j : Fin K, |(v j + Δ) - classicalIncLoc N (blockIdx (le_of_lt hN') j)| ≤ B₁ :=
    fun j ↦ by
      have heq : (v j + Δ) - classicalIncLoc N (blockIdx (le_of_lt hN') j) =
          (v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) -
          (classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ) := by ring
      rw [heq]
      calc |_ - _| ≤ |v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| +
              |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
                classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ| := abs_sub _ _
        _ ≤ B₀ + C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := add_le_add (hv_rig j) (hblk_sh j)
        _ ≤ B₀ + B₀ := add_le_add le_rfl hδblk_le_B₀
        _ = B₁ := by ring
  let j_cut : ℕ := Nat.ceil ((N : ℝ) ^ (5 * τ))
  have hjcut1 : 1 ≤ j_cut := by
    have h1 : (0 : ℝ) < (N : ℝ) ^ (5 * τ) := Real.rpow_pos_of_pos hN_pos _
    exact Nat.ceil_pos.mpr h1
  have hjcut_lo : (N : ℝ) ^ (5 * τ) ≤ (j_cut : ℝ) := Nat.le_ceil _
  have hjcut_hi : (j_cut : ℝ) ≤ 2 * (N : ℝ) ^ (5 * τ) := by
    have h1 : (j_cut : ℝ) < (N : ℝ) ^ (5 * τ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (5 * τ) := Real.one_le_rpow h1_le_N (by positivity)
    linarith
  have hB₁_cut : B₁ ≤ (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ) := by
    have h1 := hN₄ N hN_ge4
    have heq : 2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
        (2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) * τ)) * ((N : ℝ) ^ (5 * τ) / (N : ℝ)) := by
      calc 2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
          = 2 * C_rig * ((N : ℝ) ^ (-(1 : ℝ) * τ) * (N : ℝ) ^ (5 * τ) *
              (N : ℝ) ^ (-(1 : ℝ))) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
        _ = (2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) * τ)) * ((N : ℝ) ^ (5 * τ) / (N : ℝ)) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    rw [hB₁_eq, heq]
    calc (2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) * τ)) * ((N : ℝ) ^ (5 * τ) / (N : ℝ))
        ≤ (Real.pi / 4) * ((j_cut : ℝ) / (N : ℝ)) := by gcongr
      _ ≤ (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ) := by rw [mul_div_assoc]; gcongr; norm_num
  have hB₀_cut : B₀ ≤ (Real.pi / 2) * (j_cut : ℝ) / (N : ℝ) := by linarith
  have hB₁_K : B₁ ≤ (Real.pi / 2) * (K : ℝ) / (N : ℝ) := by
    have h1 := hN₅ N hN_ge5
    have heq : 2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
        (2 * C_rig * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ)) *
          ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) * 2 := by
      calc 2 * C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
          = 2 * C_rig * ((N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (1 / 4 : ℝ) *
              (N : ℝ) ^ (-(1 : ℝ))) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; ring
        _ = (2 * C_rig * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ)) *
              ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) * 2 := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    rw [hB₁_eq, heq]
    calc _ ≤ (Real.pi / 4) * ((K : ℝ) / (N : ℝ)) * 2 := by gcongr
      _ = (Real.pi / 2) * (K : ℝ) / (N : ℝ) := by ring
  have hB₀_K : B₀ ≤ (Real.pi / 2) * (K : ℝ) / (N : ℝ) := by linarith
  have hnear_sh_gen : ∀ {i₀ i₁ : Fin N},
      κ₀ * (N : ℝ) ≤ (i₀.val + 1 : ℝ) → (i₀.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) →
      κ₀ * (N : ℝ) ≤ (i₁.val + 1 : ℝ) → (i₁.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) →
      (i₁.val : ℤ) = (i₀.val : ℤ) + m →
      |classicalIncLoc N i₀ - E| ≤ C_sp1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) →
      |classicalIncLoc N i₁ - classicalIncLoc N i₀ - Δ| ≤
        C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := by
    intro i₀ i₁ h1 h2 h3 h4 hm_eq hE0
    have hsh := abs_classicalIncLoc_shift_sub_le hN1 hκ₀ hNκ₀ hE_mem hm_eq h1 h2 h3 h4
    dsimp only at hsh
    have hΔ_eq : (m : ℝ) / ((N : ℝ) * ρ₀) = Δ := by dsimp only [Δ]; rw [hρ₀_eq]
    rw [← hρ₀_eq, hΔ_eq, ← hCsp_eq, ← hLρ_eq, ← hClin_eq] at hsh
    have hsum_bd : |classicalIncLoc N i₀ - E| + C_sp * (|(m : ℝ)| / (N : ℝ)) ≤
        (C_sp1 + C_sp * C_m1) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hm1 : C_sp * (|(m : ℝ)| / (N : ℝ)) ≤ C_sp * C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc C_sp * (|(m : ℝ)| / (N : ℝ))
            ≤ C_sp * (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by gcongr
          _ ≤ C_sp * (C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by gcongr
          _ = C_sp * C_m1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
      exact add_le_add hE0 hm1 |>.trans_eq (by ring)
    calc |classicalIncLoc N i₁ - classicalIncLoc N i₀ - Δ|
        ≤ C_lin * (|(m : ℝ)| / (N : ℝ)) *
            (|classicalIncLoc N i₀ - E| + C_sp * (|(m : ℝ)| / (N : ℝ))) := hsh
      _ ≤ C_lin * (C_m1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            ((C_sp1 + C_sp * C_m1) * (N : ℝ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_div_le hClin_pos.le)
            hsum_bd (by positivity) (by positivity)
      _ = C_blk * ((N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
            rw [hCblk_eq]; ring
      _ = C_blk * (N : ℝ) ^ (-(7 / 4 : ℝ) + 4 * τ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hblk_wall_sh := shifted_wall_sh_aux ha hN ha' hN' hK1 hN1 hN_pos h1_le_N hκ₀ hκ₀_le hNκ₀
    hCsp_eq hCsp_pos hCm1_pos hCsp1_eq ha_lo haK_hi ha'_lo ha'K_hi hblk_E hbulk_a
    (hN₆ N hN_ge6) m rfl Δ hnear_sh_gen
  have hw_gap_L : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (v ⟨0, hK1⟩ + Δ) - y₁ (blockLeftIdx ha' hN') := by
    dsimp only [y₀, y₁] at hv_wallL ⊢
    linarith only [hv_wallL, (abs_le.mp hblk_wall_sh.1).2]
  have hw_gap_R : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      y₁ (blockRightIdx hN') - (v ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ + Δ) := by
    dsimp only [y₀, y₁] at hv_wallR ⊢
    linarith only [hv_wallR, (abs_le.mp hblk_wall_sh.2).1]
  have hv1_ch : (fun j ↦ v j + Δ) ∈
      blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN')) := by
    have hw_pos : (0 : ℝ) < (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
    rw [blockChamber_def] at hv_ch ⊢
    refine ⟨fun i j hij ↦ by linarith only [hv_ch.1 hij], fun j ↦ ?_⟩
    have h0j : v ⟨0, hK1⟩ ≤ v j := hv_ch.1.monotone (Nat.zero_le _)
    have hjK : v j ≤ v ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ :=
      hv_ch.1.monotone (by rw [Fin.le_def]; dsimp; have := j.isLt; omega)
    exact ⟨by linarith only [hw_pos, hw_gap_L, h0j], by linarith only [hw_pos, hw_gap_R, hjK]⟩
  refine ⟨hv1_ch, ?_⟩
  obtain ⟨hnear_sh, hblk_tot⟩ := shifted_near_and_tot_aux ha hN ha' hN' hK1 hN1 hN_pos hκ₀ hκ₀_le
    hCsp_eq hCsp_pos hCm1_pos hCsp1_eq ha_lo haK_hi hK_hi m rfl Δ hm_lo hm_hi hm_small
    hm_div_le hblk_E hbulk_a hbulk_a' hnear_sh_gen
  have hquad := abs_quad_shift_sub_le hN Δ v (B := B₀) hv_rig
  have hfm := abs_farMatch_shift_sub_le hκ' hκ₀ hκ₀_le hE_mem ha hN ha' hN' hN1 hK1 hNκ₀
    ha_lo haK_hi ha'_lo ha'K_hi hm_small v hB₀_nn hB₁_nn (by positivity) (by positivity)
    (by positivity) hB₀_K hB₁_K hv_rig hv1 hblk_sh hblk_E hblk_tot
  have hpow32_nn : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  have hnear := abs_near_shift_sub_le ha hN ha' hN' hN1 hK1 hm_lo hm_hi j_cut hjcut1
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 2 : ℝ))) (by positivity)
    hB₀_cut hB₁_cut v hv_ch hv1_ch hv_rig hv1 (by linarith only [hv_wallL, hpow32_nn])
    (by linarith only [hv_wallR, hpow32_nn]) hw_gap_L hw_gap_R hnear_sh
  have hB₁_κ2 : B₁ ≤ κ' / 2 := by
    have hK_N : (K : ℝ) / (N : ℝ) ≤ κ' / 4 := by
      rw [div_le_iff₀ hN_pos]; linarith only [hm_small, Nat.cast_nonneg (α := ℝ) m.natAbs]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    calc B₁ ≤ (Real.pi / 2) * (K : ℝ) / (N : ℝ) := hB₁_K
      _ = (Real.pi / 2) * ((K : ℝ) / (N : ℝ)) := by ring
      _ ≤ (4 / 2) * (κ' / 4) := by gcongr
      _ = κ' / 2 := by ring
  have hB₀_κ2 : B₀ ≤ κ' / 2 := by linarith only [hB₁_κ2, hB₀_nn]
  have hfe0 := abs_farEdge_shift_le hκ' ha hN hN1 ha_lo haK_hi m
    (by linarith only [hm_small, Nat.cast_nonneg (α := ℝ) K]) v hB₀_nn hB₀_κ2 hv_rig
  have hfe1 := abs_farEdge_shift_le hκ' ha' hN' hN1 ha'_lo ha'K_hi (-m)
    (by rw [Int.natAbs_neg]; linarith only [hm_small, Nat.cast_nonneg (α := ℝ) K])
    (fun j ↦ v j + Δ) hB₁_nn hB₁_κ2 hv1
  have hL_log_le : 2 * (Real.log (max 1 N : ℝ) + 1) ≤ C_log * (N : ℝ) ^ τ := by
    have hmax : (max 1 N : ℝ) = (N : ℝ) := by norm_cast; exact max_eq_right hN1
    rw [hmax]
    have hlog := log_nat_le_mul_rpow hN1 hτ_pos
    have h1_Nτ : (1 : ℝ) ≤ (N : ℝ) ^ τ := Real.one_le_rpow h1_le_N hτ_pos.le
    rw [hClog_eq]; linarith only [hlog, h1_Nτ]
  have hm_pow_le : ∀ {α β : ℝ}, α ≤ β → (N : ℝ) ^ α ≤ (N : ℝ) ^ β := fun h ↦
    Real.rpow_le_rpow_of_exponent_le h1_le_N h
  have hN_α : ∀ α : ℝ, α ≤ -(1 / 4 : ℝ) + 14 * τ →
      (N : ℝ) ^ α ≤ (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := fun _ h ↦ hm_pow_le h
  obtain ⟨hquad_bd, hfe0_bd, hfe1_bd⟩ := shifted_quad_fe_bd_aux hκ' hτ_pos hτ_le hN_pos
    hρ₀_eq hρ₀ hCrig_pos hCm1_pos hB₀_eq rfl hK_hi hN_α m hm_nat_le hm_div_le
  have hfm_bd := shifted_fm_bd_aux hκ' hτ_pos hτ_le hN_pos hK1 hCE hCsp_pos hClin_pos
    hCrig_pos hCm1_pos hCblk_pos hClog_pos hCb0_eq hCfm_eq hB₀_eq hB₀_nn hK_hi hpow_14_1
    hL_log_le hN_α m hm_abs_le hm_div_le
  have hnear_bd := shifted_near_bd_aux hτ_pos hN_pos hCblk_pos hK_hi hjcut_lo hjcut_hi hN_α
  have hsplit_eq := shifted_split_eq_aux ha hN ha' hN' (E := E) v hm_lo hm_hi
  have htot_rpow : C_tot * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have h7 := hN₇ N hN_ge7
    have hpow : (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) =
        (N : ℝ) ^ (-(1 / 20 : ℝ) + 14 * τ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc C_tot * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ)
        = (C_tot * (N : ℝ) ^ (-(1 / 20 : ℝ) + 14 * τ)) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [hpow]; ring
      _ ≤ 1 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by gcongr
      _ = (N : ℝ) ^ (-(1 / 5 : ℝ)) := one_mul _
  rw [hsplit_eq]
  have htri : ∀ x a1 a2 a3 a4 : ℝ, |x - (a1 + a2 - a3 + a4)| ≤ |x| + |a1| + |a2| + |a3| + |a4| :=
    fun x a1 a2 a3 a4 ↦ by
      calc |x - (a1 + a2 - a3 + a4)| ≤ |x| + |a1 + a2 - a3 + a4| := abs_sub _ _
        _ ≤ |x| + (|a1 + a2 - a3| + |a4|) := by gcongr; exact abs_add_le _ _
        _ ≤ |x| + ((|a1 + a2| + |a3|) + |a4|) := by gcongr; exact abs_sub _ _
        _ ≤ |x| + (((|a1| + |a2|) + |a3|) + |a4|) := by gcongr; exact abs_add_le _ _
        _ = |x| + |a1| + |a2| + |a3| + |a4| := by ring
  dsimp only at hfm
  rw [← hρ₀_eq, ← hLρ_eq, ← hCsp_eq, ← hClin_eq, hρ₀_eq] at hfm
  refine (htri _ _ _ _ _).trans ?_
  calc _ ≤ (C_m1 * C_rig / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) +
          (16 * C_blk + 32 * C_blk / Real.pi) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) +
          C_fm * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) +
          (8 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) +
          (16 * C_m1 * C_rig / κ') * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by
        gcongr
        · exact hquad.trans hquad_bd
        · exact hnear.trans hnear_bd
        · exact hfm.trans hfm_bd
        · exact hfe0.trans hfe0_bd
        · exact hfe1.trans hfe1_bd
    _ = C_tot * (N : ℝ) ^ (-(1 / 4 : ℝ) + 14 * τ) := by rw [hCtot_eq]; ring
    _ ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := htot_rpow

theorem exists_shifted_potential_const_bound
    {E κ' τ C_m C_E : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hCm : 0 ≤ C_m) (hCE : 0 ≤ C_E) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N a a' K : ℕ,
      ∀ (ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N),
        (hK1 : 1 ≤ K) → N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        κ' * (N : ℝ) ≤ (a' : ℝ) + 1 → ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) → (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (|(((a' : ℤ) - (a : ℤ) : ℤ) : ℝ)|) ≤ C_m * (N : ℝ) ^ (4 * τ) →
        (∀ j : Fin K,
          |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤ C_E * (N : ℝ) ^ (-(3 / 4 : ℝ))) →
        ∀ v : Fin K → ℝ,
          v ∈ blockChamber K (classicalIncLoc N (blockLeftIdx ha hN).1)
            (classicalIncLoc N (blockRightIdx hN).1) →
          (∀ j : Fin K, |v j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤
            3 * bulkRigidityScale N κ' τ) →
          (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ v ⟨0, hK1⟩ - classicalIncLoc N (blockLeftIdx ha hN).1 →
          (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤
            classicalIncLoc N (blockRightIdx hN).1 - v ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ →
          let y₀ : BlockExt N a K → ℝ := fun r ↦ classicalIncLoc N r.1
          let y₁ : BlockExt N a' K → ℝ := fun r' ↦ classicalIncLoc N r'.1
          let m : ℤ := (a' : ℤ) - (a : ℤ)
          let Δ : ℝ := (m : ℝ) / ((N : ℝ) * stdSemicircleDensity E)
          (fun j ↦ v j + Δ) ∈
              blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN')) ∧
            |condBlockPotential (le_of_lt hN') y₁ (fun j ↦ v j + Δ) -
                condBlockPotential (le_of_lt hN) y₀ v -
                shiftPotConst ha hN ha' hN' E| ≤
              (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  let ρ₀ : ℝ := stdSemicircleDensity E
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE
  let κ₀ : ℝ := min (κ' / 2) (min (E + 2) (2 - E))
  have hκ₀_pos : 0 < κ₀ := by
    dsimp only [κ₀]; exact lt_min (by linarith [hκ'.1]) (lt_min (by linarith [hE.1])
      (by linarith [hE.2]))
  have hκ₀_le : κ₀ ≤ κ' / 2 := min_le_left _ _
  have hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hκ₀_pos, lt_of_le_of_lt hκ₀_le (by linarith [hκ'.2])⟩
  have hE_mem : E ∈ Icc (-2 + κ₀ / 2) (2 - κ₀ / 2) := by
    have h1 : κ₀ ≤ E + 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : κ₀ ≤ 2 - E := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  let L_ρ : ℝ := 1 / (Real.pi * Real.sqrt ((κ₀ / 2) * (4 - κ₀ / 2)))
  let C_sp : ℝ := 2 * Real.pi / Real.sqrt κ₀
  let C_lin : ℝ := L_ρ * C_sp / ρ₀
  let C_rig : ℝ := 120 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  let C_m1 : ℝ := C_m + 1
  let C_sp1 : ℝ := C_sp * C_m1 + C_E + 2 * C_sp
  let C_blk : ℝ := C_lin * C_m1 * (C_sp1 + C_sp * C_m1)
  let C_log : ℝ := 2 * (1 / τ + 1)
  let C_b0 : ℝ := C_blk + C_lin * C_m1 * (C_E + C_sp * C_m1)
  let C_fm : ℝ := 2 * (C_blk * C_log / Real.pi +
    (4 * C_rig * C_b0 / Real.pi ^ 2) * C_log +
    (2 * C_rig * C_lin * C_m1 / Real.pi) * C_log +
    2 * C_rig * (16 / (Real.pi * κ') ^ 2) * (C_sp * C_m1 + 4 * C_m1))
  let C_tot : ℝ := (C_m1 * C_rig / ρ₀) + (24 * C_m1 * C_rig / κ') + C_fm +
    (16 * C_blk + 32 * C_blk / Real.pi)
  have hκ'_pos : 0 < κ' := hκ'.1
  have hLρ_pos : 0 < L_ρ := by
    dsimp only [L_ρ]
    have h4 : 0 < 4 - κ₀ / 2 := by linarith [hκ₀.2]
    exact one_div_pos.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos (half_pos hκ₀_pos) h4)))
  have hCsp_pos : 0 < C_sp := by
    dsimp only [C_sp]; exact div_pos (by positivity) (Real.sqrt_pos.mpr hκ₀_pos)
  have hClin_pos : 0 < C_lin := div_pos (mul_pos hLρ_pos hCsp_pos) hρ₀
  have hCrig_pos : 0 < C_rig := by
    dsimp only [C_rig]; positivity
  have hCm1_pos : 0 < C_m1 := by dsimp only [C_m1]; linarith
  have hCsp1_pos : 0 < C_sp1 := by dsimp only [C_sp1]; positivity
  have hCblk_pos : 0 < C_blk := by dsimp only [C_blk]; positivity
  have hClog_pos : 0 < C_log := by dsimp only [C_log]; positivity
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot, C_fm, C_b0]; positivity
  obtain ⟨N₁, hN₁_4, hN₁⟩ := exists_nat_rpow_neg_le_tv (show (0 : ℝ) < 4 / κ₀ by positivity)
    (α := -1) (by norm_num) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₂, hN₂_4, hN₂⟩ := exists_nat_rpow_neg_le_tv (show (0 : ℝ) < C_m1 + 5 by positivity)
    (α := -(3 / 4 : ℝ)) (by norm_num) (show (0 : ℝ) < κ' / 4 by linarith [hκ'.1])
  obtain ⟨N₃, hN₃_4, hN₃⟩ := exists_nat_rpow_neg_le_tv hCblk_pos
    (α := -(3 / 4 : ℝ)) (by norm_num) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₄, hN₄_4, hN₄⟩ := exists_nat_rpow_neg_le_tv (show (0 : ℝ) < 2 * C_rig by positivity)
    (α := -(1 : ℝ) * τ) (by linarith) (show (0 : ℝ) < Real.pi / 4 by positivity)
  obtain ⟨N₅, hN₅_4, hN₅⟩ := exists_nat_rpow_neg_le_tv (show (0 : ℝ) < 2 * C_rig by positivity)
    (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (show (0 : ℝ) < Real.pi / 4 by positivity)
  obtain ⟨N₆, hN₆_4, hN₆⟩ := exists_nat_rpow_neg_le_tv hCblk_pos
    (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N₇, hN₇_4, hN₇⟩ := exists_nat_rpow_neg_le_tv hCtot_pos
    (α := -(1 / 20 : ℝ) + 14 * τ) (by linarith) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₈, hN₈_4, hN₈⟩ := exists_nat_rpow_neg_le_tv (show (0 : ℝ) < 1 by norm_num)
    (α := -(1 : ℝ) + 4 * τ) (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
  let N₀ : ℕ := max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ (max N₇ N₈))))))
  refine ⟨N₀, by omega, fun N a a' K ha hN ha' hN' hK1 hN_ge ha_lo haK_hi ha'_lo ha'K_hi
      hK_lb hK_ub hm_bd hblk_E v hv_ch hv_rig hv_wallL hv_wallR ↦ ?_⟩
  exact exists_shifted_potential_const_bound_body hE hκ' hτ_pos hτ_le hCm hCE rfl hρ₀
    hκ₀_pos hκ₀_le hκ₀ hE_mem rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hLρ_pos hCsp_pos hClin_pos hCrig_pos hCm1_pos hCsp1_pos hCblk_pos hClog_pos
    hN₁_4 hN₁ hN₂_4 hN₂ hN₃_4 hN₃ hN₄_4 hN₄ hN₅_4 hN₅ hN₆_4 hN₆ hN₇_4 hN₇ hN₈_4 hN₈
    ha hN ha' hN' hK1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ha_lo haK_hi ha'_lo ha'K_hi hK_lb hK_ub hm_bd hblk_E v hv_ch hv_rig hv_wallL hv_wallR

end ProbabilityTheory
