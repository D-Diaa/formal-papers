/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockLocalKL
public import PaperLib.Probability.RandomMatrixUniversality.BlockLocalSums
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockIBP

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exterior Sum, KL Bound, and Local Shift Invariance (`Step C1`)

Proves:
1. `sum_ext_logCutoff_sq_div_sq_le`: `Sum 4` over exterior eigenvalues `r : BlockExt N a K`.
2. `abs_log_localShiftDensity_add_blockDiv0_le_rigid`: combined pointwise bound on `rigidBlockBox`.
3. `kl_localShiftDensity_le`: `O(1 / log N)` KL bound via `BlockIBP` and `LocalizedBlock`.
4. `exists_N0_goeCondBlock_localShift_sub_le`: `O(1 / √(log N))` local shift invariance
   (`Step C1`) for conditional GOE block Gibbs expectations.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### 1. Exterior sum `Sum 4` over `r : BlockExt N a K` -/

private lemma sum_inv_sq_Icc_tail_le (M K : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc (M + 1) K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  by_cases hMK : M + 1 ≤ K
  · have hterm : ∀ m ∈ Finset.Icc (M + 1) K,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := fun m hm ↦ by
      have hm_ge : M + 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm1 : 1 ≤ m - 1 := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hcast] at hm1_pos ⊢
      have hle : ((m : ℝ) - 1) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      calc (1 : ℝ) / (m : ℝ) ^ 2
          ≤ 1 / (((m : ℝ) - 1) * (m : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (mul_pos hm1_pos hm_pos) hle
        _ = 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
            field_simp [hm1_pos.ne', hm_pos.ne']; ring
    have htele : ∑ m ∈ Finset.Icc (M + 1) K,
        (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) = 1 / (M : ℝ) - 1 / (K : ℝ) := by
      have hIcc : Finset.Icc (M + 1) K = Finset.Ico (M + 1) (K + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      have heq : ∑ x ∈ Finset.range (K + 1 - (M + 1)),
          (1 / ((M + 1 + x - 1 : ℕ) : ℝ) - 1 / ((M + 1 + x : ℕ) : ℝ)) =
          ∑ x ∈ Finset.range (K + 1 - (M + 1)),
            (1 / ((M + x : ℕ) : ℝ) - 1 / ((M + (x + 1) : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h1 : M + 1 + x - 1 = M + x := by omega
        have h2 : M + 1 + x = M + (x + 1) := by omega
        rw [h1, h2]
      rw [heq, Finset.sum_range_sub' (fun x ↦ 1 / ((M + x : ℕ) : ℝ)) (K + 1 - (M + 1))]
      simp only [add_zero]
      have hMK_eq : M + (K + 1 - (M + 1)) = K := by omega
      rw [hMK_eq]
    have hK_pos : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    calc ∑ m ∈ Finset.Icc (M + 1) K, (1 : ℝ) / (m : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Icc (M + 1) K, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / (M : ℝ) - 1 / (K : ℝ) := htele
      _ ≤ 1 / (M : ℝ) := by linarith
  · have hemp : Finset.Icc (M + 1) K = ∅ := Finset.Icc_eq_empty hMK
    rw [hemp, Finset.sum_empty]
    positivity

theorem sum_ext_logCutoff_sq_div_sq_le {N a K : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a)
    (hN_lt : a + K < N) (hK : 16 ≤ K) {τ Δ₀ d₁ d₂ κ C₀ : ℝ} (_hτ_pos : 0 < τ)
    (hΔ : 0 ≤ Δ₀) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hκN : 12 ≤ κ * (N : ℝ)) (hC₀ : 0 ≤ C₀)
    (ha_lo : κ * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ) * (N : ℝ))
    (E₀ : ℝ) (j₀ : Fin K)
    (hj₀ : |classicalIncLoc N (blockIdx (le_of_lt hN_lt) j₀) - E₀| ≤ C₀ / (N : ℝ))
    (hΔ_small :
      Δ₀ + bulkRigidityScale N κ τ ≤ min (((K / 8 : ℕ) : ℝ) / (N : ℝ)) (κ / 2))
    {y : BlockExt N a K → ℝ} (hy_rig : y ∈ extRigidEvent N a K τ)
    {u : Fin K → ℝ} (hu_box : u ∈ rigidBlockBox N a K (le_of_lt hN_lt) Δ₀)
    (hj_int : ∀ j : Fin K, |u j - E₀| < d₂ → K / 8 ≤ j.val ∧ j.val + K / 8 < K) :
    ∑ j : Fin K, ∑ r : BlockExt N a K,
        (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 ≤
      2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) *
        (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ ^ 2) := by
  have haK := le_of_lt hN_lt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd₂ : 0 < d₂ := hd₁.trans hd
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy_rig).1
  have hy_bd : ∀ r : BlockExt N a K,
      |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1 :=
    (extRigidEvent_def N a K τ ▸ hy_rig).2
  let γu := fun j : Fin K ↦ classicalIncLoc N (blockIdx haK j)
  let Sact := (Finset.univ : Finset (Fin K)).filter fun j ↦ |u j - E₀| < d₂
  have hsum_act : ∑ j : Fin K, ∑ r : BlockExt N a K,
        (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 =
      ∑ j ∈ Sact, ∑ r : BlockExt N a K,
        (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin K ↦ |u j - E₀| < d₂)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ ¬ |u j - E₀| < d₂),
        ∑ r : BlockExt N a K, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      have hge : d₂ ≤ |u j - E₀| := not_lt.mp (Finset.mem_filter.mp hj).2
      rw [logCutoff_eq_zero hd₁ hd hge, zero_pow two_ne_zero, zero_div]
    rw [hzero, add_zero]
  have hκ2_pos : 0 < κ / 2 := by linarith [hκ.1]
  have hκ2_mem : κ / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hκ2_pos, by linarith [hκ.2]⟩
  have hbulk_N : (2 : ℝ) ≤ (1 - κ / 2) * (N : ℝ) := by
    have : (3 / 4 : ℝ) * (N : ℝ) ≤ (1 - κ / 2) * (N : ℝ) := by nlinarith [hκ.2]
    have hN24 : (24 : ℝ) ≤ (N : ℝ) := by nlinarith [hκ.2]
    linarith
  let bL_val : ℕ := Nat.floor ((κ / 2) * (N : ℝ))
  let bR_val : ℕ := Nat.floor ((1 - κ / 2) * (N : ℝ)) - 1
  have hbL_lo : (κ / 2) * (N : ℝ) - 1 < (bL_val : ℝ) := by
    linarith [Nat.lt_floor_add_one ((κ / 2) * (N : ℝ))]
  have hbL_hi : (bL_val : ℝ) ≤ (κ / 2) * (N : ℝ) :=
    Nat.floor_le (mul_nonneg hκ2_pos.le hN_pos.le)
  have hbL_lt_a : bL_val < a := by
    have h1 : (bL_val : ℝ) + 1 < (a : ℝ) + 1 := by linarith [ha_lo, hbL_hi, hκN]
    exact_mod_cast (by linarith : (bL_val : ℝ) < (a : ℝ))
  have hbL_lt_N : bL_val < N := lt_trans hbL_lt_a (by omega)
  let bL : BlockExt N a K := ⟨⟨bL_val, hbL_lt_N⟩, Or.inl hbL_lt_a⟩
  have hflR_ge2 : 2 ≤ Nat.floor ((1 - κ / 2) * (N : ℝ)) := Nat.le_floor hbulk_N
  have hflR_gt : (1 - κ / 2) * (N : ℝ) - 1 < (Nat.floor ((1 - κ / 2) * (N : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((1 - κ / 2) * (N : ℝ))]
  have hflR_le : (Nat.floor ((1 - κ / 2) * (N : ℝ)) : ℝ) ≤ (1 - κ / 2) * (N : ℝ) :=
    Nat.floor_le (by linarith)
  have hbR_cast : (bR_val : ℝ) + 1 = (Nat.floor ((1 - κ / 2) * (N : ℝ)) : ℝ) := by
    dsimp only [bR_val]; rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor _), Nat.cast_one]; ring
  have hbR_ge_aK : a + K ≤ bR_val := by
    have h1 : ((a + K : ℕ) : ℝ) ≤ (bR_val : ℝ) := by
      linarith [haK_hi, hflR_gt, hbR_cast, hκN]
    exact_mod_cast h1
  have hbR_lt_N : bR_val < N := by
    have h1 : (bR_val : ℝ) + 1 ≤ (1 - κ / 2) * (N : ℝ) := by linarith
    have h2 : (bR_val : ℝ) < (N : ℝ) := by nlinarith [hκ2_pos]
    exact_mod_cast h2
  let bR : BlockExt N a K := ⟨⟨bR_val, hbR_lt_N⟩, Or.inr hbR_ge_aK⟩
  have hbL_bulk : (κ / 2) * (N : ℝ) ≤ (bL.1.val + 1 : ℝ) ∧
      (bL.1.val + 1 : ℝ) ≤ (1 - κ / 2) * (N : ℝ) := by
    refine ⟨by change (κ / 2) * (N : ℝ) ≤ (bL_val : ℝ) + 1; linarith, ?_⟩
    change (bL_val : ℝ) + 1 ≤ (1 - κ / 2) * (N : ℝ)
    nlinarith [hκ.2, hbL_hi, hκN]
  have hbR_bulk : (κ / 2) * (N : ℝ) ≤ (bR.1.val + 1 : ℝ) ∧
      (bR.1.val + 1 : ℝ) ≤ (1 - κ / 2) * (N : ℝ) := by
    refine ⟨?_, by change (bR_val : ℝ) + 1 ≤ (1 - κ / 2) * (N : ℝ); linarith⟩
    change (κ / 2) * (N : ℝ) ≤ (bR_val : ℝ) + 1
    nlinarith [hκ.2, hflR_gt, hbR_cast, hκN]
  have hy_bL : |y bL - classicalIncLoc N bL.1| ≤ bulkRigidityScale N κ τ :=
    (hy_bd bL).trans (rigidityTol_le_bulkRigidityScale hN hκ.1 hbL_bulk.1 hbL_bulk.2)
  have hy_bR : |y bR - classicalIncLoc N bR.1| ≤ bulkRigidityScale N κ τ :=
    (hy_bd bR).trans (rigidityTol_le_bulkRigidityScale hN hκ.1 hbR_bulk.1 hbR_bulk.2)
  have hj_bound : ∀ j ∈ Sact,
      ∑ r : BlockExt N a K, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 ≤
        16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ ^ 2 := fun j hj ↦ by
    have hlt_d₂ : |u j - E₀| < d₂ := (Finset.mem_filter.mp hj).2
    obtain ⟨hj_lo, hj_hi⟩ := hj_int j hlt_d₂
    have hu_j : |u j - γu j| < Δ₀ := (rigidBlockBox_def N a K haK Δ₀ ▸ hu_box) j
    have hcut_sq : (logCutoff E₀ d₁ d₂ (u j)) ^ 2 ≤ 1 := by
      have h0 := logCutoff_nonneg E₀ d₁ d₂ (u j)
      have h1 := logCutoff_le_one E₀ d₁ d₂ (u j)
      calc (logCutoff E₀ d₁ d₂ (u j)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 1 := one_pow 2
    let Sbulk : Finset (BlockExt N a K) := Finset.univ.filter fun r ↦
      (κ / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧
      (r.1.val + 1 : ℝ) ≤ (1 - κ / 2) * (N : ℝ)
    let Sedge : Finset (BlockExt N a K) := Finset.univ.filter fun r ↦
      ¬ ((κ / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) ∧
        (r.1.val + 1 : ℝ) ≤ (1 - κ / 2) * (N : ℝ))
    have hS_split : ∑ r : BlockExt N a K, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 =
        (∑ r ∈ Sbulk, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2) +
        ∑ r ∈ Sedge, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hbulk_sum :
        ∑ r ∈ Sbulk, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 ≤
          16 * (N : ℝ) ^ 2 / (K : ℝ) := by
      let m_r : BlockExt N a K → ℕ := fun r ↦ Int.natAbs ((a + j.val : ℤ) - (r.1.val : ℤ))
      have hm_rng : ∀ r ∈ Sbulk, m_r r ∈ Finset.Icc (K / 8) N := fun r _ ↦ by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · dsimp only [m_r]
          rcases r.2 with hrL | hrR <;> omega
        · dsimp only [m_r]
          have : a + j.val < N := by have := j.isLt; omega
          have := r.1.isLt
          omega
      have hm_fib : ∀ m ∈ Finset.Icc (K / 8) N,
          (Sbulk.filter (fun r ↦ m_r r = m)).card ≤ 2 := fun m _ ↦ by
        have hinj : (Sbulk.filter (fun r ↦ m_r r = m)).card ≤
            ({a + j.val - m, a + j.val + m} : Finset ℕ).card := by
          refine Finset.card_le_card_of_injOn (fun r ↦ r.1.val) ?_ ?_
          · intro r hr
            have hm_eq : m_r r = m := (Finset.mem_filter.mp hr).2
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
            dsimp only [m_r] at hm_eq
            omega
          · intro r₁ _ r₂ _ hval; ext; exact hval
        exact hinj.trans (Finset.card_le_two)
      have hterm_bulk : ∀ r ∈ Sbulk,
          (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 ≤
            (N : ℝ) ^ 2 / (4 * (m_r r : ℝ) ^ 2) := fun r hr ↦ by
        have hr_bulk := (Finset.mem_filter.mp hr).2
        have hy_r : |y r - classicalIncLoc N r.1| ≤ bulkRigidityScale N κ τ :=
          (hy_bd r).trans (rigidityTol_le_bulkRigidityScale hN hκ.1 hr_bulk.1 hr_bulk.2)
        have hm_ge : K / 8 ≤ m_r r := (Finset.mem_Icc.mp (hm_rng r hr)).1
        have hm_pos : 1 ≤ m_r r := by omega
        have hm_rpos : (0 : ℝ) < (m_r r : ℝ) := by positivity
        have hγ_gap : Real.pi * (m_r r : ℝ) / (N : ℝ) ≤
            |γu j - classicalIncLoc N r.1| := by
          dsimp only [γu]
          rcases lt_or_gt_of_ne (show r.1.val ≠ a + j.val by rcases r.2 with h | h <;> omega)
            with hlt | hgt
          · have hle : r.1 ≤ blockIdx haK j := by
              rw [Fin.le_def, blockIdx_def]; exact hlt.le
            have hb := classicalIncLoc_sub_ge hN hle
            have hsub : (blockIdx haK j).val - r.1.val = m_r r := by
              simp only [blockIdx_def, m_r]; omega
            rw [hsub] at hb
            exact hb.trans (le_abs_self _)
          · have hle : blockIdx haK j ≤ r.1 := by
              rw [Fin.le_def, blockIdx_def]; exact hgt.le
            have hb := classicalIncLoc_sub_ge hN hle
            have hsub : r.1.val - (blockIdx haK j).val = m_r r := by
              simp only [blockIdx_def, m_r]; omega
            rw [hsub] at hb
            rw [abs_sub_comm]
            exact hb.trans (le_abs_self _)
        have htri : |γu j - classicalIncLoc N r.1| ≤
            |u j - y r| + |u j - γu j| + |y r - classicalIncLoc N r.1| := by
          have heq : γu j - classicalIncLoc N r.1 =
              (u j - y r) - (u j - γu j) + (y r - classicalIncLoc N r.1) := by ring
          rw [heq]
          linarith [abs_add_le ((u j - y r) - (u j - γu j)) (y r - classicalIncLoc N r.1),
            abs_sub (u j - y r) (u j - γu j)]
        have hΔm : Δ₀ + bulkRigidityScale N κ τ ≤ (m_r r : ℝ) / (N : ℝ) := by
          have h1 : ((K / 8 : ℕ) : ℝ) ≤ (m_r r : ℝ) := by exact_mod_cast hm_ge
          have h2 : ((K / 8 : ℕ) : ℝ) / (N : ℝ) ≤ (m_r r : ℝ) / (N : ℝ) := by gcongr
          exact (hΔ_small.trans (min_le_left _ _)).trans h2
        have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
        have hgap_u : 2 * (m_r r : ℝ) / (N : ℝ) ≤ |u j - y r| := by
          have h1 : 3 * ((m_r r : ℝ) / (N : ℝ)) ≤
              Real.pi * (m_r r : ℝ) / (N : ℝ) := by
            calc 3 * ((m_r r : ℝ) / (N : ℝ)) = 3 * (m_r r : ℝ) / (N : ℝ) := by ring
              _ ≤ Real.pi * (m_r r : ℝ) / (N : ℝ) := by gcongr
          linarith [show 2 * (m_r r : ℝ) / (N : ℝ) = 2 * ((m_r r : ℝ) / (N : ℝ)) by ring]
        have hsq_u : 4 * (m_r r : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ (u j - y r) ^ 2 := by
          rw [← sq_abs (u j - y r)]
          calc 4 * (m_r r : ℝ) ^ 2 / (N : ℝ) ^ 2
              = (2 * (m_r r : ℝ) / (N : ℝ)) ^ 2 := by ring
            _ ≤ |u j - y r| ^ 2 := pow_le_pow_left₀ (by positivity) hgap_u 2
        calc (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2
            ≤ 1 / (4 * (m_r r : ℝ) ^ 2 / (N : ℝ) ^ 2) :=
              div_le_div₀ zero_le_one hcut_sq (by positivity) hsq_u
          _ = (N : ℝ) ^ 2 / (4 * (m_r r : ℝ) ^ 2) := by field_simp [hN_pos.ne', hm_rpos.ne']
      let M_tail : ℕ := K / 8 - 1
      have hM_tail_pos : 1 ≤ M_tail := by omega
      have hM_tail_succ : M_tail + 1 = K / 8 := by omega
      have hM_tail_bd : (K : ℝ) ≤ 32 * (M_tail : ℝ) := by
        exact_mod_cast (by omega : K ≤ 32 * (K / 8 - 1))
      have htail := sum_inv_sq_Icc_tail_le M_tail N hM_tail_pos
      rw [hM_tail_succ] at htail
      calc ∑ r ∈ Sbulk, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2
          = ∑ m ∈ Finset.Icc (K / 8) N,
              ∑ r ∈ Sbulk.filter (fun r ↦ m_r r = m),
                (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 :=
            (Finset.sum_fiberwise_of_maps_to hm_rng _).symm
        _ ≤ ∑ m ∈ Finset.Icc (K / 8) N,
              2 * ((N : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have h1 : ∑ r ∈ Sbulk.filter (fun r ↦ m_r r = m),
                (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 ≤
                ∑ _r ∈ Sbulk.filter (fun r ↦ m_r r = m),
                  (N : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hm_eq : m_r r = m := (Finset.mem_filter.mp hr).2
              simpa only [hm_eq] using hterm_bulk r (Finset.mem_filter.mp hr).1
            calc _ ≤ (Sbulk.filter (fun r ↦ m_r r = m)).card •
                  ((N : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2)) := h1.trans_eq (Finset.sum_const _)
              _ ≤ 2 * ((N : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2)) := by
                  rw [nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_fib m hm) (by positivity)
        _ = ((N : ℝ) ^ 2 / 2) * ∑ m ∈ Finset.Icc (K / 8) N, (1 : ℝ) / (m : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ ((N : ℝ) ^ 2 / 2) * (1 / (M_tail : ℝ)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ ((N : ℝ) ^ 2 / 2) * (32 / (K : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by exact_mod_cast hM_tail_pos : (0 : ℝ) < (M_tail : ℝ))
              (by positivity : (0 : ℝ) < (K : ℝ)), one_mul]
            exact hM_tail_bd
        _ = 16 * (N : ℝ) ^ 2 / (K : ℝ) := by ring
    have hedge_sum :
        ∑ r ∈ Sedge, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 ≤
          4 * (N : ℝ) / κ ^ 2 := by
      have hu_bL : κ / 2 ≤ u j - y bL := by
        have hmb : a + j.val - bL_val ≥ 1 := by omega
        have hle : bL.1 ≤ blockIdx haK j := by
          rw [Fin.le_def, blockIdx_def]; exact hbL_lt_a.le.trans (Nat.le_add_right _ _)
        have hγ := classicalIncLoc_sub_ge hN hle
        have hsub : (blockIdx haK j).val - bL.1.val = a + j.val - bL_val := by
          simp only [blockIdx_def]; rfl
        rw [hsub] at hγ
        have hdist : (5 / 12 : ℝ) * κ * (N : ℝ) ≤ ((a + j.val - bL_val : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : bL_val ≤ a + j.val), Nat.cast_add]
          have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          linarith [ha_lo, hbL_hi, hκN]
        have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
        have hγ_ge : (5 / 4 : ℝ) * κ ≤ γu j - classicalIncLoc N bL.1 := by
          dsimp only [γu]
          calc (5 / 4 : ℝ) * κ = 3 * ((5 / 12 : ℝ) * κ * (N : ℝ)) / (N : ℝ) := by
                field_simp [hN_pos.ne']; ring
            _ ≤ Real.pi * ((a + j.val - bL_val : ℕ) : ℝ) / (N : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hpi hdist
                    (mul_nonneg (mul_nonneg (by norm_num) hκ.1.le) hN_pos.le)
                    Real.pi_pos.le) hN_pos.le
            _ ≤ classicalIncLoc N (blockIdx haK j) - classicalIncLoc N bL.1 := hγ
        have hΔκ : Δ₀ + bulkRigidityScale N κ τ ≤ κ / 2 :=
          hΔ_small.trans (min_le_right _ _)
        have htri : γu j - classicalIncLoc N bL.1 =
            (u j - y bL) - (u j - γu j) + (y bL - classicalIncLoc N bL.1) := by ring
        linarith [abs_le.mp hu_j.le, abs_le.mp hy_bL]
      have hu_bR : κ / 2 ≤ y bR - u j := by
        have hle : blockIdx haK j ≤ bR.1 := by
          rw [Fin.le_def, blockIdx_def]
          have : a + j.val < a + K := Nat.add_lt_add_left j.isLt a
          exact le_trans this.le hbR_ge_aK
        have hγ := classicalIncLoc_sub_ge hN hle
        have hsub : bR.1.val - (blockIdx haK j).val = bR_val - (a + j.val) := by
          simp only [blockIdx_def]; rfl
        rw [hsub] at hγ
        have hdist : (5 / 12 : ℝ) * κ * (N : ℝ) ≤ ((bR_val - (a + j.val) : ℕ) : ℝ) := by
          have ha_lt_bR : a + j.val ≤ bR_val := by
            have := j.isLt; omega
          rw [Nat.cast_sub ha_lt_bR, Nat.cast_add]
          have hj_le : (a : ℝ) + (j.val : ℝ) + 1 ≤ ((a + K : ℕ) : ℝ) := by
            exact_mod_cast (by have := j.isLt; omega : a + j.val + 1 ≤ a + K)
          linarith [haK_hi, hflR_gt, hbR_cast, hκN]
        have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
        have hγ_ge : (5 / 4 : ℝ) * κ ≤ classicalIncLoc N bR.1 - γu j := by
          dsimp only [γu]
          calc (5 / 4 : ℝ) * κ = 3 * ((5 / 12 : ℝ) * κ * (N : ℝ)) / (N : ℝ) := by
                field_simp [hN_pos.ne']; ring
            _ ≤ Real.pi * ((bR_val - (a + j.val) : ℕ) : ℝ) / (N : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hpi hdist
                    (mul_nonneg (mul_nonneg (by norm_num) hκ.1.le) hN_pos.le)
                    Real.pi_pos.le) hN_pos.le
            _ ≤ classicalIncLoc N bR.1 - classicalIncLoc N (blockIdx haK j) := hγ
        have hΔκ : Δ₀ + bulkRigidityScale N κ τ ≤ κ / 2 :=
          hΔ_small.trans (min_le_right _ _)
        have htri : classicalIncLoc N bR.1 - γu j =
            (y bR - u j) + (u j - γu j) - (y bR - classicalIncLoc N bR.1) := by ring
        linarith [abs_le.mp hu_j.le, abs_le.mp hy_bR]
      have hterm_edge : ∀ r ∈ Sedge,
          (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 ≤ 4 / κ ^ 2 := fun r hr ↦ by
        have hnot := (Finset.mem_filter.mp hr).2
        have hgap : κ / 2 ≤ |u j - y r| := by
          rcases lt_or_ge (r.1.val + 1 : ℝ) ((κ / 2) * (N : ℝ)) with hrL | hrR
          · have hr_le : r.1.val + 1 ≤ bL_val :=
              Nat.le_of_lt_succ (by
                have : ((r.1.val + 1 : ℕ) : ℝ) < (bL_val : ℝ) + 1 := by
                  push_cast; linarith
                exact_mod_cast this)
            have hy_le : y r ≤ y bL := by
              rcases eq_or_lt_of_le (show r.1.val ≤ bL_val by omega) with heq | hlt
              · have : r = bL := by ext; exact heq
                rw [this]
              · exact ((extWeylChamber_def N a K ▸ hy_ch) r bL
                  (by rw [Fin.lt_def]; exact hlt)).le
            exact (by linarith : κ / 2 ≤ u j - y r).trans (le_abs_self _)
          · have hr_gt : (1 - κ / 2) * (N : ℝ) < (r.1.val + 1 : ℝ) := by
              by_contra hle; push Not at hle; exact hnot ⟨hrR, hle⟩
            have hfl_lt : Nat.floor ((1 - κ / 2) * (N : ℝ)) < r.1.val + 1 :=
              (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hr_gt)
            have hlt_bR : bR.1 < r.1 := by rw [Fin.lt_def]; dsimp only [bR, bR_val]; omega
            have hy_le : y bR ≤ y r := ((extWeylChamber_def N a K ▸ hy_ch) bR r hlt_bR).le
            rw [abs_sub_comm]
            exact (by linarith : κ / 2 ≤ y r - u j).trans (le_abs_self _)
        have hsq : κ ^ 2 / 4 ≤ (u j - y r) ^ 2 := by
          rw [← sq_abs (u j - y r)]
          calc κ ^ 2 / 4 = (κ / 2) ^ 2 := by ring
            _ ≤ |u j - y r| ^ 2 := pow_le_pow_left₀ hκ2_pos.le hgap 2
        calc (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2
            ≤ 1 / (κ ^ 2 / 4) :=
              div_le_div₀ zero_le_one hcut_sq (div_pos (sq_pos_of_pos hκ.1) (by norm_num)) hsq
          _ = 4 / κ ^ 2 := by field_simp [hκ.1.ne']
      have hcard_edge : (Sedge.card : ℝ) ≤ (N : ℝ) := by
        have hc : Sedge.card ≤ Fintype.card (BlockExt N a K) := Finset.card_le_univ _
        have hc2 : Fintype.card (BlockExt N a K) ≤ N := by
          simpa using Fintype.card_subtype_le (fun k : Fin N ↦ k.val < a ∨ a + K ≤ k.val)
        exact_mod_cast (hc.trans hc2)
      calc ∑ r ∈ Sedge, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2
          ≤ ∑ _r ∈ Sedge, (4 / κ ^ 2) := Finset.sum_le_sum hterm_edge
        _ = (Sedge.card : ℝ) * (4 / κ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (4 / κ ^ 2) := mul_le_mul_of_nonneg_right hcard_edge (by positivity)
        _ = 4 * (N : ℝ) / κ ^ 2 := by ring
    calc ∑ r : BlockExt N a K, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2
        = (∑ r ∈ Sbulk, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2) +
          ∑ r ∈ Sedge, (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 := hS_split
      _ ≤ 16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ ^ 2 :=
          add_le_add hbulk_sum hedge_sum
  let M_act : ℕ := Nat.floor ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3)
  have hSact_mem : ∀ j ∈ Sact,
      Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) ≤ M_act := fun j hj ↦ by
    have hlt_d₂ : |u j - E₀| < d₂ := (Finset.mem_filter.mp hj).2
    have hu_j : |u j - γu j| < Δ₀ := (rigidBlockBox_def N a K haK Δ₀ ▸ hu_box) j
    let qj := Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))
    have hγ_lower : Real.pi * (qj : ℝ) / (N : ℝ) ≤ |γu j - γu j₀| := by
      dsimp only [γu]
      rcases le_total j₀ j with hle | hle
      · have hle' : blockIdx haK j₀ ≤ blockIdx haK j := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hb := classicalIncLoc_sub_ge hN hle'
        have hsub : (blockIdx haK j).val - (blockIdx haK j₀).val = qj := by
          simp only [blockIdx_def, qj]; omega
        rw [hsub] at hb
        exact hb.trans (le_abs_self _)
      · have hle' : blockIdx haK j ≤ blockIdx haK j₀ := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hb := classicalIncLoc_sub_ge hN hle'
        have hsub : (blockIdx haK j₀).val - (blockIdx haK j).val = qj := by
          simp only [blockIdx_def, qj]; omega
        rw [hsub] at hb
        rw [abs_sub_comm]
        exact hb.trans (le_abs_self _)
    have htri : |γu j - γu j₀| ≤ |u j - E₀| + |u j - γu j| + |γu j₀ - E₀| := by
      have heq : γu j - γu j₀ = (u j - E₀) - (u j - γu j) - (γu j₀ - E₀) := by ring
      rw [heq]
      linarith [abs_sub ((u j - E₀) - (u j - γu j)) (γu j₀ - E₀),
        abs_sub (u j - E₀) (u j - γu j)]
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have h3 : (qj : ℝ) ≤ (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) / 3 := by
      have h3N : 3 * (qj : ℝ) / (N : ℝ) ≤ d₂ + Δ₀ + C₀ / (N : ℝ) := by
        calc 3 * (qj : ℝ) / (N : ℝ) ≤ Real.pi * (qj : ℝ) / (N : ℝ) := by gcongr
          _ ≤ |γu j - γu j₀| := hγ_lower
          _ ≤ d₂ + Δ₀ + C₀ / (N : ℝ) := by linarith
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      rw [div_le_iff₀ hN_pos] at h3N
      linarith
    exact Nat.le_floor h3
  have hSact_card :
      (Sact.card : ℝ) ≤ 2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) := by
    let S₁ := Sact.filter fun j : Fin K ↦ j₀.val ≤ j.val
    let S₂ := Sact.filter fun j : Fin K ↦ j.val < j₀.val
    have hS_split : Sact = S₁ ∪ S₂ := by
      ext j
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ by
        cases le_or_gt j₀.val j.val with
        | inl hle => exact Or.inl ⟨h, hle⟩
        | inr hgt => exact Or.inr ⟨h, hgt⟩, fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    have hc1 : S₁.card ≤ M_act + 1 := by
      calc S₁.card = (S₁.image fun j : Fin K ↦ j.val - j₀.val).card := by
            rw [Finset.card_image_of_injOn]
            intro j₁ h₁ j₂ h₂ heq
            have h1' := (Finset.mem_filter.mp h₁).2
            have h2' := (Finset.mem_filter.mp h₂).2
            dsimp only at heq
            exact Fin.ext (by omega)
        _ ≤ (Finset.range (M_act + 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr
            fun j hj ↦ Finset.mem_range.mpr (by
              have h1 := hSact_mem j (Finset.mem_filter.mp hj).1
              have h2 := (Finset.mem_filter.mp hj).2
              omega))
        _ = M_act + 1 := Finset.card_range _
    have hc2 : S₂.card ≤ M_act + 1 := by
      calc S₂.card = (S₂.image fun j : Fin K ↦ j₀.val - j.val).card := by
            rw [Finset.card_image_of_injOn]
            intro j₁ h₁ j₂ h₂ heq
            have h1' := (Finset.mem_filter.mp h₁).2
            have h2' := (Finset.mem_filter.mp h₂).2
            dsimp only at heq
            exact Fin.ext (by omega)
        _ ≤ (Finset.range (M_act + 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr
            fun j hj ↦ Finset.mem_range.mpr (by
              have h1 := hSact_mem j (Finset.mem_filter.mp hj).1
              have h2 := (Finset.mem_filter.mp hj).2
              omega))
        _ = M_act + 1 := Finset.card_range _
    have hM_nonneg : 0 ≤ (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) := by positivity
    have hM_le : (M_act : ℝ) ≤ (d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) :=
      (Nat.floor_le (div_nonneg hM_nonneg (by norm_num : (0 : ℝ) ≤ 3))).trans
        (div_le_self hM_nonneg (by norm_num : (1 : ℝ) ≤ 3))
    have hc_tot : Sact.card ≤ 2 * (M_act + 1) := by
      rw [hS_split, Finset.card_union_of_disjoint hdisj]; omega
    have hc_r : (Sact.card : ℝ) ≤ 2 * ((M_act : ℝ) + 1) := by exact_mod_cast hc_tot
    calc (Sact.card : ℝ) ≤ 2 * ((M_act : ℝ) + 1) := hc_r
      _ ≤ 2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hM_le 1) (by norm_num)
  rw [hsum_act]
  calc ∑ j ∈ Sact, ∑ r : BlockExt N a K,
          (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2
      ≤ ∑ _j ∈ Sact, (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ ^ 2) :=
        Finset.sum_le_sum hj_bound
    _ = (Sact.card : ℝ) * (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) *
          (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ ^ 2) :=
        mul_le_mul_of_nonneg_right hSact_card (by positivity)

/-! ### 2. Combined pointwise bound on `rigidBlockBox` -/

theorem abs_log_localShiftDensity_add_blockDiv0_le_rigid {N a K : ℕ}
    (hN : 1 ≤ N) (ha : 1 ≤ a) (hN_lt : a + K < N) (hK : 16 ≤ K)
    {τ Δ₀ d₁ d₂ δ₁ κ C₀ : ℝ}
    (hτ_pos : 0 < τ) (hΔ : 0 ≤ Δ₀) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hκN : 12 ≤ κ * (N : ℝ)) (hC₀ : 0 ≤ C₀)
    (ha_lo : κ * (N : ℝ) ≤ (a : ℝ) + 1)
    (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ) * (N : ℝ))
    (E₀ : ℝ) (j₀ : Fin K)
    (hj₀ : |classicalIncLoc N (blockIdx (le_of_lt hN_lt) j₀) - E₀| ≤ C₀ / (N : ℝ))
    (hscale : 4 * ((Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 2) ≤ d₁ * (N : ℝ))
    (hΔ_small :
      Δ₀ + bulkRigidityScale N κ τ ≤ min (((K / 8 : ℕ) : ℝ) / (N : ℝ)) (κ / 2))
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    {y : BlockExt N a K → ℝ} (hy_rig : y ∈ extRigidEvent N a K τ)
    (hL : y (blockLeftIdx ha hN_lt) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN_lt))
    {u : Fin K → ℝ}
    (hu_ch : u ∈ blockChamber K (y (blockLeftIdx ha hN_lt)) (y (blockRightIdx hN_lt)))
    (hu_box : u ∈ rigidBlockBox N a K (le_of_lt hN_lt) Δ₀)
    (hj_int : ∀ j : Fin K, |u j - E₀| < d₂ → K / 8 ≤ j.val ∧ j.val + K / 8 < K) :
    |Real.log (localShiftDensity ha hN_lt y E₀ d₁ d₂ δ₁ hd₁ hd
          (blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u)) -
        (-blockDiv0 y (fun t ↦ δ₁ * logCutoff E₀ d₁ d₂ t)
          (fun t ↦ δ₁ * logCutoffDeriv E₀ d₁ d₂ t) u)| ≤
      (N : ℝ) / 2 * (K : ℝ) * δ₁ ^ 2 +
        2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (4 * (Real.log (d₂ / d₁)) ^ 2)) +
        2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
          (2 * (Real.log (d₂ / d₁) + 6) +
            192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ + 1)) *
              (Real.log (d₂ / d₁) + 6))) +
        2 * δ₁ ^ 2 * (2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) *
          (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ ^ 2)) := by
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy_rig).1
  have haK := le_of_lt hN_lt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hscale₁ : 4 * (Δ₀ + C₀ / (N : ℝ)) ≤ d₁ := by
    rw [← mul_le_mul_iff_left₀ hN_pos]
    linarith [hscale, show hN_pos.le = hN_pos.le from rfl]
  have h0 := abs_log_localShiftDensity_add_blockDiv0_le ha hN_lt hy_ch hd₁ hd hsmall hL hR hu_ch
  have h1 := sum_logCutoffDeriv_sq_le hN haK hΔ hd₁ hd hC₀ E₀ j₀ hj₀ hscale₁ hu_box
  have h2 := sum_pair_logCutoff_sq_div_sq_le hN haK hΔ hd₁ hd hκ hC₀ ha_lo haK_hi
    E₀ j₀ hj₀ hscale hu_ch hu_box
  have h3 := sum_ext_logCutoff_sq_div_sq_le hN ha hN_lt hK hτ_pos hΔ hd₁ hd hκ hκN hC₀
    ha_lo haK_hi E₀ j₀ hj₀ hΔ_small hy_rig hu_box hj_int
  have hrew1 : ∑ j : Fin K, (δ₁ * logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 =
      δ₁ ^ 2 * ∑ j : Fin K, (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrew2 : ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (δ₁ * logCutoff E₀ d₁ d₂ (u p.1.2) -
          δ₁ * logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2 / (u p.1.2 - u p.1.1) ^ 2 =
      δ₁ ^ 2 * ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2 /
          (u p.1.2 - u p.1.1) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hrew3 : ∑ j : Fin K, ∑ r : BlockExt N a K,
        (δ₁ * logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 =
      δ₁ ^ 2 * ∑ j : Fin K, ∑ r : BlockExt N a K,
        (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hrew1, hrew2, hrew3] at h0
  have hb1 : 2 * (δ₁ ^ 2 * ∑ j : Fin K, (logCutoffDeriv E₀ d₁ d₂ (u j)) ^ 2) ≤
      2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (4 * (Real.log (d₂ / d₁)) ^ 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg δ₁)) zero_le_two
  have hb2 : 2 * (δ₁ ^ 2 * ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (logCutoff E₀ d₁ d₂ (u p.1.2) - logCutoff E₀ d₁ d₂ (u p.1.1)) ^ 2 /
          (u p.1.2 - u p.1.1) ^ 2) ≤
      2 * δ₁ ^ 2 * (9 * (N : ℝ) ^ 2 / (Real.log (d₂ / d₁)) ^ 2 *
        (2 * (Real.log (d₂ / d₁) + 6) +
          192 * Real.sqrt (3 * (2 * Real.pi / Real.sqrt κ + 1)) *
            (Real.log (d₂ / d₁) + 6))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg δ₁)) zero_le_two
  have hb3 : 2 * (δ₁ ^ 2 * ∑ j : Fin K, ∑ r : BlockExt N a K,
        (logCutoff E₀ d₁ d₂ (u j)) ^ 2 / (u j - y r) ^ 2) ≤
      2 * δ₁ ^ 2 * (2 * ((d₂ + Δ₀ + C₀ / (N : ℝ)) * (N : ℝ) + 1) *
        (16 * (N : ℝ) ^ 2 / (K : ℝ) + 4 * (N : ℝ) / κ ^ 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg δ₁)) zero_le_two
  linarith [h0, hb1, hb2, hb3]

/-! ### 3. Explicit `KL` bound via `BlockIBP` and `LocalizedBlock`

Establishes `kl_localShiftDensity_le`, a `KL` bound parameterized by a pointwise error `E_pt` on
the rigid box and a bad-event probability `p_bad`. -/

theorem kl_localShiftDensity_le {N a K : ℕ} (ha : 1 ≤ a) (hN_lt : a + K < N)
    {Δ₀ d₁ d₂ δ₁ E₀ C_wall E_pt p_bad : ℝ}
    (hΔ : 0 < Δ₀) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hCw : 0 ≤ C_wall) (hCw_bd : ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    (hL : y (blockLeftIdx ha hN_lt) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN_lt))
    (hp_ge : (goeCondBlockMeasure ha hN_lt y).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN_lt) j)|} ≤ p_bad)
    (hp_half : p_bad ≤ 1 / 2)
    (_hE_pt_nn : 0 ≤ E_pt)
    (hpt : ∀ u : Fin K → ℝ,
      u ∈ blockChamber K (y (blockLeftIdx ha hN_lt)) (y (blockRightIdx hN_lt)) →
      u ∈ rigidBlockBox N a K (le_of_lt hN_lt) Δ₀ →
      |Real.log (localShiftDensity ha hN_lt y E₀ d₁ d₂ δ₁ hd₁ hd
            (blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u)) -
          (-blockDiv0 y (fun t ↦ δ₁ * logCutoff E₀ d₁ d₂ t)
            (fun t ↦ δ₁ * logCutoffDeriv E₀ d₁ d₂ t) u)| ≤ E_pt) :
    ∫ v, localShiftDensity ha hN_lt y E₀ d₁ d₂ δ₁ hd₁ hd v *
        Real.log (localShiftDensity ha hN_lt y E₀ d₁ d₂ δ₁ hd₁ hd v)
        ∂(goeCondBlockMeasure ha hN_lt y) ≤
      E_pt +
        4 * ((N : ℝ) / 2 * (K : ℝ) * |δ₁| *
            max |y (blockLeftIdx ha hN_lt)| |y (blockRightIdx hN_lt)| +
            ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2) * p_bad +
        2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * p_bad := by
  have haK := le_of_lt hN_lt
  set yL := y (blockLeftIdx ha hN_lt)
  set yR := y (blockRightIdx hN_lt)
  set Φ := localShiftMap E₀ d₁ d₂ δ₁
  set q := localShiftDensity ha hN_lt y E₀ d₁ d₂ δ₁ hd₁ hd
  set φ : ℝ → ℝ := fun t ↦ δ₁ * logCutoff E₀ d₁ d₂ t
  set φ' : ℝ → ℝ := fun t ↦ δ₁ * logCutoffDeriv E₀ d₁ d₂ t
  set G : (Fin K → ℝ) → ℝ := fun u ↦ Real.log (q (blockDiagMap Φ u))
  let C_dens : ℝ := (N : ℝ) / 2 * (K : ℝ) * |δ₁| * max |yL| |yR| +
    ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2
  have hC_dens_nn : 0 ≤ C_dens := by
    have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_localShiftMap hd₁ hd δ₁ t).continuousAt
  have hq_meas : Measurable q :=
    measurable_localShiftDensity ha hN_lt y E₀ d₁ d₂ δ₁ hd₁ hd hsmall
  have hG_meas : Measurable G :=
    (hq_meas.comp (continuous_pi fun j ↦ hΦ_cont.comp (continuous_apply j)).measurable).log
  have hG_bd : ∀ u, |G u| ≤ C_dens := fun u ↦
    abs_log_localShiftDensity_le ha hN_lt hy hd₁ hd hsmall hL hR (blockDiagMap Φ u)
  have hprox := abs_wallBlockExpect_sub_goeCondBlockMeasure_le ha hN_lt hΔ hy
    hp_ge hp_half hG_meas hC_dens_nn hG_bd
  have hkl_eq := kl_localShiftDensity_eq ha hN_lt hy hd₁ hd hsmall hL hR
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (hasDerivAt_logCutoff hd₁ hd t).const_mul δ₁
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul (continuous_logCutoffDeriv hd₁ hd)
  have hφ_m : Measurable φ := hφ_cont.measurable
  have hφ'_m : Measurable φ' := hφ'_cont.measurable
  have hL_log : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  let M_φ' : ℝ := |δ₁| * 3 / (2 * Real.log (d₂ / d₁) * d₁)
  have hMφ'_nn : 0 ≤ M_φ' := by positivity
  have hφ_bd_all : ∀ t : ℝ, |φ t| ≤ |δ₁| := fun t ↦ by
    dsimp only [φ]
    rw [abs_mul]
    have h0 := logCutoff_nonneg E₀ d₁ d₂ t
    have h1 := logCutoff_le_one E₀ d₁ d₂ t
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hφ'_bd_all : ∀ t : ℝ, |φ' t| ≤ M_φ' := fun t ↦ by
    dsimp only [φ', M_φ']
    rw [abs_mul]
    by_cases ht : |t - E₀| ≤ d₁
    · rw [logCutoffDeriv_def, ite_eq_left_of_eq_true _ _ (eq_true ht), abs_zero, mul_zero]
      have hlog_nn : 0 ≤ Real.log (d₂ / d₁) := (Real.log_pos ((one_lt_div hd₁).mpr hd)).le
      exact div_nonneg (mul_nonneg (abs_nonneg δ₁) (by norm_num))
        (mul_nonneg (mul_nonneg (by norm_num) hlog_nn) hd₁.le)
    · have hgt : d₁ < |t - E₀| := lt_of_not_ge ht
      calc |δ₁| * |logCutoffDeriv E₀ d₁ d₂ t|
          ≤ |δ₁| * (3 / (2 * Real.log (d₂ / d₁) * |t - E₀|)) :=
            mul_le_mul_of_nonneg_left
              (abs_logCutoffDeriv_le E₀ d₁ d₂ t hd₁ hd) (abs_nonneg _)
        _ ≤ |δ₁| * (3 / (2 * Real.log (d₂ / d₁) * d₁)) := by gcongr
        _ = |δ₁| * 3 / (2 * Real.log (d₂ / d₁) * d₁) := by ring
  have hdiv_int := integrableOn_blockDivRig_mul_wallBlockWeight ha hN_lt hΔ hy
    hφ_m hφ'_m (abs_nonneg δ₁) hMφ'_nn
    (fun _ t _ ↦ hφ_bd_all t) (fun _ t _ ↦ hφ'_bd_all t)
  have hwall_int := integrableOn_blockDivWall_mul_wallBlockWeight ha hN_lt hΔ hy
    hφ_m (abs_nonneg δ₁) (fun _ t _ ↦ hφ_bd_all t)
  have hwc_int : IntegrableOn (wallBlockWeight ha hN_lt Δ₀ y) (closedBox K yL yR) :=
    (continuous_wallBlockWeight ha hN_lt Δ₀ y).continuousOn.integrableOn_compact
      (isCompact_closedBox K yL yR)
  have hG_int : IntegrableOn (fun u ↦ G u * wallBlockWeight ha hN_lt Δ₀ y u)
      (closedBox K yL yR) := by
    refine Integrable.mono' (hwc_int.const_mul C_dens) ?_ (ae_of_all _ fun u ↦ ?_)
    · exact (hG_meas.mul
        (continuous_wallBlockWeight ha hN_lt Δ₀ y).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN_lt Δ₀ hy u)]
      exact mul_le_mul_of_nonneg_right (hG_bd u) (wallBlockWeight_nonneg ha hN_lt Δ₀ hy u)
  have hrhs_int : IntegrableOn (fun u ↦
      ((-blockDivRig haK Δ₀ y φ φ' u) + |blockDivWall haK Δ₀ φ u| + E_pt) *
        wallBlockWeight ha hN_lt Δ₀ y u) (closedBox K yL yR) := by
    have heq : (fun u ↦
        ((-blockDivRig haK Δ₀ y φ φ' u) + |blockDivWall haK Δ₀ φ u| + E_pt) *
          wallBlockWeight ha hN_lt Δ₀ y u) =
        fun u ↦ -(blockDivRig haK Δ₀ y φ φ' u * wallBlockWeight ha hN_lt Δ₀ y u) +
          |blockDivWall haK Δ₀ φ u * wallBlockWeight ha hN_lt Δ₀ y u| +
          E_pt * wallBlockWeight ha hN_lt Δ₀ y u := by
      funext u
      rw [abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN_lt Δ₀ hy u)]
      ring
    rw [heq]
    exact ((hdiv_int.neg).add hwall_int.abs).add (hwc_int.const_mul E_pt)
  have hpt_w : ∀ u : Fin K → ℝ,
      G u * wallBlockWeight ha hN_lt Δ₀ y u ≤
        ((-blockDivRig haK Δ₀ y φ φ' u) + |blockDivWall haK Δ₀ φ u| + E_pt) *
          wallBlockWeight ha hN_lt Δ₀ y u := fun u ↦ by
    by_cases hu_ch : u ∈ blockChamber K yL yR
    · by_cases hu_box : u ∈ rigidBlockBox N a K haK Δ₀
      · have hle :
            G u ≤ -blockDivRig haK Δ₀ y φ φ' u + |blockDivWall haK Δ₀ φ u| + E_pt := by
          have h1 := (abs_le.mp (hpt u hu_ch hu_box)).2
          rw [blockDivRig_def]
          linarith [le_abs_self (blockDivWall haK Δ₀ φ u)]
        exact mul_le_mul_of_nonneg_right hle (wallBlockWeight_nonneg ha hN_lt Δ₀ hy u)
      · rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hu_box, mul_zero, mul_zero,
          mul_zero]
    · rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN_lt hu_ch, zero_mul,
        mul_zero, mul_zero]
  have hint_mono : ∫ u in closedBox K yL yR, G u * wallBlockWeight ha hN_lt Δ₀ y u ≤
      (∫ u in closedBox K yL yR,
        (-blockDivRig haK Δ₀ y φ φ' u) * wallBlockWeight ha hN_lt Δ₀ y u) +
      (∫ u in closedBox K yL yR,
        |blockDivWall haK Δ₀ φ u| * wallBlockWeight ha hN_lt Δ₀ y u) +
      E_pt * wallBlockZ ha hN_lt Δ₀ y := by
    have h1 := setIntegral_mono_on hG_int hrhs_int (measurableSet_closedBox K yL yR)
      fun u _ ↦ hpt_w u
    have hsplit1 :
        (fun u ↦ ((-blockDivRig haK Δ₀ y φ φ' u) + |blockDivWall haK Δ₀ φ u| + E_pt) *
          wallBlockWeight ha hN_lt Δ₀ y u) =
        fun u ↦ ((-blockDivRig haK Δ₀ y φ φ' u) * wallBlockWeight ha hN_lt Δ₀ y u +
          |blockDivWall haK Δ₀ φ u| * wallBlockWeight ha hN_lt Δ₀ y u) +
          E_pt * wallBlockWeight ha hN_lt Δ₀ y u := by
      funext u; ring
    have hwall_abs_int : IntegrableOn
        (fun u ↦ |blockDivWall haK Δ₀ φ u| * wallBlockWeight ha hN_lt Δ₀ y u)
        (closedBox K yL yR) := by
      have heq : (fun u ↦ |blockDivWall haK Δ₀ φ u| * wallBlockWeight ha hN_lt Δ₀ y u) =
          fun u ↦ |blockDivWall haK Δ₀ φ u * wallBlockWeight ha hN_lt Δ₀ y u| := by
        funext u; rw [abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN_lt Δ₀ hy u)]
      rw [heq]; exact hwall_int.abs
    have hneg_div_int : IntegrableOn
        (fun u ↦ (-blockDivRig haK Δ₀ y φ φ' u) * wallBlockWeight ha hN_lt Δ₀ y u)
        (closedBox K yL yR) := by
      have heq :
          (fun u ↦ (-blockDivRig haK Δ₀ y φ φ' u) * wallBlockWeight ha hN_lt Δ₀ y u) =
          fun u ↦ -(blockDivRig haK Δ₀ y φ φ' u * wallBlockWeight ha hN_lt Δ₀ y u) := by
        funext u; ring
      rw [heq]; exact hdiv_int.neg
    have hZeq : ∫ u in closedBox K yL yR, wallBlockWeight ha hN_lt Δ₀ y u =
        wallBlockZ ha hN_lt Δ₀ y := by
      dsimp only [yL, yR]
      rw [wallBlockZ_def]
    have hsum12_int : IntegrableOn
        (fun u ↦ (-blockDivRig haK Δ₀ y φ φ' u) * wallBlockWeight ha hN_lt Δ₀ y u +
          |blockDivWall haK Δ₀ φ u| * wallBlockWeight ha hN_lt Δ₀ y u)
        (closedBox K yL yR) := hneg_div_int.add hwall_abs_int
    have hadd1 := integral_add hsum12_int (hwc_int.const_mul E_pt)
    have hadd2 := integral_add hneg_div_int hwall_abs_int
    rw [hsplit1] at h1
    rw [hadd1, hadd2, integral_const_mul, hZeq] at h1
    exact h1
  have hibp : ∫ u in closedBox K yL yR,
      (-blockDivRig haK Δ₀ y φ φ' u) * wallBlockWeight ha hN_lt Δ₀ y u = 0 :=
    setIntegral_neg_blockDivRig_eq_zero ha hN_lt hΔ hy hφ_m hφ'_m
      (fun _ ↦ hφ_cont.continuousOn) (fun _ t _ ↦ hφ_deriv t)
      (fun _ ↦ hφ'_cont.continuousOn)
  have hwall_bd : ∫ u in closedBox K yL yR,
        |blockDivWall haK Δ₀ φ u| * wallBlockWeight ha hN_lt Δ₀ y u ≤
      (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (condBlockZ ha hN_lt y).toReal *
        (goeCondBlockMeasure ha hN_lt y).real
          {u : Fin K → ℝ | ∃ j : Fin K,
            Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx haK j)|} := by
    have heq : (fun u ↦ |blockDivWall haK Δ₀ φ u| * wallBlockWeight ha hN_lt Δ₀ y u) =
        fun u ↦ |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
            wallPhiDeriv ((u j - classicalIncLoc N (blockIdx haK j)) / Δ₀)| *
          wallBlockWeight ha hN_lt Δ₀ y u := by
      funext u
      congr 1
      rw [blockDivWall_def]
      have hneg : ∑ j : Fin K, φ (u j) * blockScoreWall haK Δ₀ u j =
          -(∑ j : Fin K, φ (u j) * (1 / Δ₀) *
            wallPhiDeriv ((u j - classicalIncLoc N (blockIdx haK j)) / Δ₀)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockScoreWall_def]; ring
      rw [hneg, abs_neg]
    rw [heq]
    exact setIntegral_abs_wallDiv_le ha hN_lt hΔ hy hCw hCw_bd hφ_m (abs_nonneg δ₁)
      (fun _ t _ ↦ hφ_bd_all t)
  obtain ⟨hZ_pos, hZ_ne⟩ := condBlockZ_pos_and_ne_top ha hN_lt hy
  have hZ_rpos : 0 < (condBlockZ ha hN_lt y).toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_ne
  obtain ⟨hZrig_lo, _⟩ := wallBlockZ_bounds_of_tail ha hN_lt hΔ hy
  have hp_tail_bd :
      (1 - p_bad) * (condBlockZ ha hN_lt y).toReal ≤ wallBlockZ ha hN_lt Δ₀ y := by
    have : 1 - p_bad ≤ 1 - (goeCondBlockMeasure ha hN_lt y).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx haK j)|} := by linarith [hp_ge]
    exact (mul_le_mul_of_nonneg_right this hZ_rpos.le).trans hZrig_lo
  have hZrig_pos : 0 < wallBlockZ ha hN_lt Δ₀ y := by
    have : 0 < (1 - p_bad) * (condBlockZ ha hN_lt y).toReal := by nlinarith [hp_half, hZ_rpos]
    linarith
  have hwall_tail : ∫ u in closedBox K yL yR,
        |blockDivWall haK Δ₀ φ u| * wallBlockWeight ha hN_lt Δ₀ y u ≤
      2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * p_bad * wallBlockZ ha hN_lt Δ₀ y := by
    have hp_nn : 0 ≤ p_bad := le_trans ENNReal.toReal_nonneg hp_ge
    have h1 : (goeCondBlockMeasure ha hN_lt y).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx haK j)|} ≤ p_bad := hp_ge
    have h2 : (condBlockZ ha hN_lt y).toReal ≤ 2 * wallBlockZ ha hN_lt Δ₀ y := by
      have : (1 / 2 : ℝ) * (condBlockZ ha hN_lt y).toReal ≤ wallBlockZ ha hN_lt Δ₀ y := by
        nlinarith [hp_half, hZ_rpos, hp_tail_bd]
      linarith
    calc _ ≤ (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (condBlockZ ha hN_lt y).toReal *
          (goeCondBlockMeasure ha hN_lt y).real
            {u : Fin K → ℝ | ∃ j : Fin K,
              Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx haK j)|} := hwall_bd
      _ ≤ (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (condBlockZ ha hN_lt y).toReal * p_bad :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (K : ℝ) * (|δ₁| / Δ₀) * C_wall * (2 * wallBlockZ ha hN_lt Δ₀ y) * p_bad :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by positivity)) hp_nn
      _ = 2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * p_bad *
          wallBlockZ ha hN_lt Δ₀ y := by ring
  have hexpect_le : wallBlockExpect ha hN_lt Δ₀ y G ≤
      E_pt + 2 * (K : ℝ) * (|δ₁| / Δ₀) * C_wall * p_bad := by
    rw [wallBlockExpect_def, div_le_iff₀ hZrig_pos]
    rw [hibp, zero_add] at hint_mono
    linarith [hint_mono, hwall_tail]
  rw [hkl_eq]
  dsimp only [G, q, Φ, C_dens, yL, yR] at hprox hexpect_le
  linarith [(abs_le.mp hprox).1, hexpect_le]

end ProbabilityTheory
