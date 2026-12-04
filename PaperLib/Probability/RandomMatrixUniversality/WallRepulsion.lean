/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockRepulsion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Wall-Repulsion Theorem for Conditional Block Gibbs Measures

Instantiates the affine boundary contractions of `BlockRepulsion` at layer thickness
`k_wall = ⌊N^{1/10}⌋`, contraction `α = 1 - N^{-2/5}`, and gap `δ_wall = N^{-3/2}` to prove
`goeCondBlockMeasure_wallGap_compl_le`:
`σ_y({u | u 0 - y_L < N^{-3/2} ∨ y_R - u_{K-1} < N^{-3/2}}) ≤ 9 * N^{-1/5}`
uniformly for all rigid exterior configurations `y ∈ extRigidEvent N a K τ`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory

private lemma ext_le_of_le {N a K : ℕ} {y : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) {p q : BlockExt N a K} (h : p.1.val ≤ q.1.val) :
    y p ≤ y q := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact ((extWeylChamber_def N a K ▸ hy) p q
      (Subtype.coe_lt_coe.mp (Fin.lt_def.mpr hlt))).le
  · rw [Subtype.ext (Fin.ext heq)]

private lemma block_ext_gap_pos_wall {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (j : Fin K) (r : BlockExt N a K) :
    0 < (if r.1.val < a then u j - y r else y r - u j) := by
  have hy_mono : ∀ {p q : BlockExt N a K}, p.1.val ≤ q.1.val → y p ≤ y q :=
    fun h ↦ ext_le_of_le hy h
  have hK0 : 0 < K := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 j)
  rw [blockChamber_def] at hu
  split_ifs with hlt
  · have h1 : r.1.val ≤ (blockLeftIdx ha hN).1.val := by
      rw [blockLeftIdx_def]; dsimp; omega
    have h0j : u ⟨0, hK0⟩ ≤ u j :=
      hu.1.monotone (by rw [Fin.le_def]; dsimp; exact Nat.zero_le _)
    exact sub_pos.mpr ((hy_mono h1).trans_lt ((hu.2 ⟨0, hK0⟩).1.trans_le h0j))
  · have hr : a + K ≤ r.1.val := by
      rcases r.2 with h | h <;> [omega; exact h]
    have h1 : (blockRightIdx hN).1.val ≤ r.1.val := by
      rw [blockRightIdx_def]; dsimp; exact hr
    have hj_le : u j ≤ u ⟨K - 1, Nat.sub_lt hK0 one_pos⟩ :=
      hu.1.monotone (by rw [Fin.le_def]; dsimp; omega)
    exact sub_pos.mpr (hj_le.trans_lt ((hu.2 ⟨K - 1, Nat.sub_lt hK0 one_pos⟩).2.trans_le
      (hy_mono h1)))

private lemma goeCondBlockMeasure_real_eq_inter_chamber {N a K : ℕ} (ha : 1 ≤ a)
    (hN : a + K < N) {y : BlockExt N a K → ℝ} {S : Set (Fin K → ℝ)} (hS : MeasurableSet S) :
    (goeCondBlockMeasure ha hN y).real S =
      (goeCondBlockMeasure ha hN y).real
        (S ∩ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  set Ω := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  have hΩ_m : MeasurableSet Ω := (isOpen_blockChamber _ _ _).measurableSet
  rw [Measure.real_def, Measure.real_def]
  congr 1
  rw [goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, withDensity_apply _ hS, withDensity_apply _ (hS.inter hΩ_m),
    Measure.restrict_restrict hS, Measure.restrict_restrict (hS.inter hΩ_m)]
  congr 2
  rw [Set.inter_assoc, Set.inter_self]

private lemma sum_right_ext_inv_le {N a K k_wall : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ : ℝ} (hκ'_pos : 0 < κ') (hN_pos : 0 < (N : ℝ)) (hN1R : (1 : ℝ) ≤ N)
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ))
    (haK_hi : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hκN : 2 ≤ (κ' / 2) * (N : ℝ)) (hK_ge : (K : ℝ) - (k_wall : ℝ) ≥ 2)
    (hK_half : (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) - (k_wall : ℝ))
    (hk_lt : k_wall < K) {y : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ)
    {u : Fin K → ℝ}
    (hu_bd : |u ⟨k_wall, hk_lt⟩ -
        classicalIncLoc N (blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩)| ≤
      3 * bulkRigidityScale N κ' τ)
    (hΔ_edge : 16 * bulkRigidityScale N κ' τ ≤
      Real.pi * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))))
    (hΔ_far : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 3 * bulkRigidityScale N κ' τ ≤
      κ' * Real.pi / 8) :
    ∑ r : BlockExt N a K,
      (if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk_lt⟩)⁻¹ else 0) ≤
        (2 / Real.pi + 8 / (κ' * Real.pi)) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  set Δ := bulkRigidityScale N κ' τ
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; rw [bulkRigidityScale_def]; positivity
  set S_all := Finset.univ.filter fun r : BlockExt N a K ↦ a + K ≤ r.1.val
  set S_bulk := S_all.filter fun r : BlockExt N a K ↦ (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * N
  set S_edge :=
    S_all.filter fun r : BlockExt N a K ↦ ¬((r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * N)
  have hsplit : (∑ r : BlockExt N a K,
      if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk_lt⟩)⁻¹ else 0) =
      (∑ r ∈ S_bulk, (y r - u ⟨k_wall, hk_lt⟩)⁻¹) +
        ∑ r ∈ S_edge, (y r - u ⟨k_wall, hk_lt⟩)⁻¹ := by
    rw [← Finset.sum_filter (p := fun r : BlockExt N a K ↦ a + K ≤ r.1.val)]
    exact (Finset.sum_filter_add_sum_filter_not S_all
      (fun r : BlockExt N a K ↦ (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * N)
      (fun r ↦ (y r - u ⟨k_wall, hk_lt⟩)⁻¹)).symm
  rw [hsplit]
  have hy_all := (extRigidEvent_def N a K τ ▸ hy).2
  have hu_hi := (abs_le.mp hu_bd).2
  have hbulk_bd : ∑ r ∈ S_bulk, (y r - u ⟨k_wall, hk_lt⟩)⁻¹ ≤
      (2 / Real.pi) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hterm : ∀ r ∈ S_bulk, (y r - u ⟨k_wall, hk_lt⟩)⁻¹ ≤
        (2 * (N : ℝ) / Real.pi) * ((r.1.val - (a + K) + 1 : ℕ) : ℝ)⁻¹ := fun r hr ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hr
      have hr_aK : a + K ≤ r.1.val := hr.1.2
      have hrL : (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) := by
        have h1 : (a : ℝ) ≤ (r.1.val : ℝ) := by exact_mod_cast (by omega : a ≤ r.1.val)
        have hkn : 0 < (κ' / 2) * (N : ℝ) := mul_pos (half_pos hκ'_pos) hN_pos
        linarith [ha_lo]
      have hyr_lo := (abs_le.mp ((hy_all r).trans
        (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos hrL hr.2))).1
      have hle_idx : blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩ ≤ r.1 := by
        rw [Fin.le_def, blockIdx_def]; dsimp; omega
      have hsp := classicalIncLoc_sub_ge_real hle_idx
      have hsub_val :
          ((r.1.val : ℝ) - ((blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩).val : ℝ)) =
          ((r.1.val - (a + K) : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ)) := by
        rw [blockIdx_def]; dsimp
        rw [Nat.cast_sub hr_aK, Nat.cast_add a K, Nat.cast_add a k_wall]; ring
      rw [hsub_val] at hsp
      have h4Δ_le : 4 * Δ ≤ (Real.pi / 2) * (((K : ℝ) - (k_wall : ℝ)) / (N : ℝ)) := by
        have h1 : Real.pi * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ≤
            Real.pi * (((K : ℝ) - (k_wall : ℝ)) / (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
          calc (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
              = (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
                congr 1; rw [← Real.rpow_add hN_pos]; norm_num
            _ = ((1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by
                rw [Real.rpow_neg_one, ← div_eq_mul_inv]; ring
            _ ≤ ((K : ℝ) - (k_wall : ℝ)) / (N : ℝ) :=
                div_le_div_of_nonneg_right hK_half hN_pos.le
        linarith [hΔ_edge, h1]
      have hgap_ge : (Real.pi / 2) * (((r.1.val - (a + K) + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
          y r - u ⟨k_wall, hk_lt⟩ := by
        have h1 : (((r.1.val - (a + K) + 1 : ℕ) : ℝ)) ≤
            2 * ((r.1.val - (a + K) : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ)) := by
          push_cast; linarith
        have h2 : (Real.pi / 2) * (((r.1.val - (a + K) + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
            Real.pi * (((r.1.val - (a + K) : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) /
              (N : ℝ) -
              (Real.pi / 2) * (((K : ℝ) - (k_wall : ℝ)) / (N : ℝ)) := by
          have hpi_nn : (0 : ℝ) ≤ Real.pi / (2 * (N : ℝ)) := by positivity
          have := mul_le_mul_of_nonneg_left h1 hpi_nn
          linarith [show Real.pi / (2 * (N : ℝ)) * (((r.1.val - (a + K) + 1 : ℕ) : ℝ)) =
            (Real.pi / 2) * (((r.1.val - (a + K) + 1 : ℕ) : ℝ) / (N : ℝ)) by ring,
            show Real.pi / (2 * (N : ℝ)) *
              (2 * ((r.1.val - (a + K) : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) =
            Real.pi * (((r.1.val - (a + K) : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) /
              (N : ℝ) -
              (Real.pi / 2) * (((K : ℝ) - (k_wall : ℝ)) / (N : ℝ)) by ring]
        linarith [h2, hsp, hyr_lo, hu_hi, h4Δ_le, show Real.pi *
            (((r.1.val - (a + K) : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) / (N : ℝ) =
          Real.pi * ((((r.1.val - (a + K) : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) /
            (N : ℝ)) by ring]
      have hpos : 0 < (Real.pi / 2) * (((r.1.val - (a + K) + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        positivity
      calc (y r - u ⟨k_wall, hk_lt⟩)⁻¹
          ≤ ((Real.pi / 2) * (((r.1.val - (a + K) + 1 : ℕ) : ℝ) / (N : ℝ)))⁻¹ :=
            inv_anti₀ hpos hgap_ge
        _ = (2 * (N : ℝ) / Real.pi) * ((r.1.val - (a + K) + 1 : ℕ) : ℝ)⁻¹ := by
            field_simp [Real.pi_pos.ne', hN_pos.ne']
    let f : BlockExt N a K → ℕ := fun r ↦ r.1.val - (a + K)
    have hf_inj : Set.InjOn f S_bulk := fun r₁ hr₁ r₂ hr₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hr₁ hr₂
      ext; dsimp only [f] at heq; omega
    have hf_sub : Finset.image f S_bulk ⊆ Finset.range N := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨r, _, rfl⟩
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) r.1.isLt)
    calc ∑ r ∈ S_bulk, (y r - u ⟨k_wall, hk_lt⟩)⁻¹
        ≤ ∑ r ∈ S_bulk, (2 * (N : ℝ) / Real.pi) * ((f r + 1 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (2 * (N : ℝ) / Real.pi) * ∑ r ∈ S_bulk, ((f r + 1 : ℕ) : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * (N : ℝ) / Real.pi) *
            ∑ m ∈ Finset.image f S_bulk, ((m + 1 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hf_inj hr₁ hr₂ h)]
      _ ≤ (2 * (N : ℝ) / Real.pi) * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hf_sub ?_)
            (by positivity)
          intro m _ _; positivity
      _ ≤ (2 * (N : ℝ) / Real.pi) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log N hN1) (by positivity)
      _ = (2 / Real.pi) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  have hedge_bd : ∑ r ∈ S_edge, (y r - u ⟨k_wall, hk_lt⟩)⁻¹ ≤
      (8 / (κ' * Real.pi)) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1R
    have hterm : ∀ r ∈ S_edge,
        (y r - u ⟨k_wall, hk_lt⟩)⁻¹ ≤ 8 / (κ' * Real.pi) := fun r hr ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hr
      have hr_aK : a + K ≤ r.1.val := hr.1.2
      have hr_big : (1 - κ' / 2) * (N : ℝ) < (r.1.val + 1 : ℝ) := not_le.mp hr.2
      have hyr_lo := (abs_le.mp ((hy_all r).trans (rigidityTol_le_global hN1 τ r.1))).1
      have hle_idx : blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩ ≤ r.1 := by
        rw [Fin.le_def, blockIdx_def]; dsimp; omega
      have hsp := classicalIncLoc_sub_ge_real hle_idx
      have hsub_ge : (κ' / 4) * (N : ℝ) ≤
          (r.1.val : ℝ) - ((blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩).val : ℝ) := by
        rw [blockIdx_def]; dsimp; rw [Nat.cast_add]
        have hk_le_K : (k_wall : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt.le
        linarith [hr_big, haK_hi, hκN, hk_le_K]
      have hsp' : κ' * Real.pi / 4 ≤
          classicalIncLoc N r.1 -
            classicalIncLoc N (blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩) := by
        calc κ' * Real.pi / 4 = Real.pi * (((κ' / 4) * (N : ℝ)) / (N : ℝ)) := by
              field_simp [hN_pos.ne']
          _ ≤ Real.pi *
                (((r.1.val : ℝ) -
                  ((blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩).val : ℝ)) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_ge hN_pos.le)
                Real.pi_pos.le
          _ ≤ _ := hsp
      have hgap : κ' * Real.pi / 8 ≤ y r - u ⟨k_wall, hk_lt⟩ := by
        linarith [hΔ_far, hsp', hyr_lo, hu_hi]
      have hpos : 0 < κ' * Real.pi / 8 := by positivity
      calc (y r - u ⟨k_wall, hk_lt⟩)⁻¹ ≤ (κ' * Real.pi / 8)⁻¹ := inv_anti₀ hpos hgap
        _ = 8 / (κ' * Real.pi) := by rw [inv_div]
    have hcard : (S_edge.card : ℝ) ≤ (N : ℝ) := by
      have hsub : S_edge.card ≤ Fintype.card (BlockExt N a K) := Finset.card_le_univ _
      have hle : Fintype.card (BlockExt N a K) ≤ N := by
        simpa [Fintype.card_fin] using
          Fintype.card_subtype_le (fun k : Fin N ↦ k.val < a ∨ a + K ≤ k.val)
      exact_mod_cast hsub.trans hle
    calc ∑ r ∈ S_edge, (y r - u ⟨k_wall, hk_lt⟩)⁻¹
        ≤ ∑ _r ∈ S_edge, 8 / (κ' * Real.pi) := Finset.sum_le_sum hterm
      _ = (S_edge.card : ℝ) * (8 / (κ' * Real.pi)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (8 / (κ' * Real.pi)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (N : ℝ) * (8 / (κ' * Real.pi)) * (1 + Real.log (N : ℝ)) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = (8 / (κ' * Real.pi)) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  linarith

private lemma sum_left_ext_inv_le {N a K k_wall : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ : ℝ} (hκ'_pos : 0 < κ') (hN_pos : 0 < (N : ℝ)) (hN1R : (1 : ℝ) ≤ N)
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ))
    (haK_hi : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hK_ge : (K : ℝ) - (k_wall : ℝ) ≥ 2)
    (hK_half : (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) - (k_wall : ℝ))
    (hk_lt : k_wall < K) {y : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ)
    {u : Fin K → ℝ}
    (hu_bd : |u ⟨K - 1 - k_wall, by omega⟩ -
      classicalIncLoc N (blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩)| ≤
      3 * bulkRigidityScale N κ' τ)
    (hΔ_edge : 16 * bulkRigidityScale N κ' τ ≤
      Real.pi * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))))
    (hΔ_far : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 3 * bulkRigidityScale N κ' τ ≤
      κ' * Real.pi / 8) :
    ∑ r : BlockExt N a K,
      (if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) ≤
        (2 / Real.pi + 8 / (κ' * Real.pi)) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  set Δ := bulkRigidityScale N κ' τ
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; rw [bulkRigidityScale_def]; positivity
  set S_all := Finset.univ.filter fun r : BlockExt N a K ↦ r.1.val < a
  set S_bulk :=
    S_all.filter fun r : BlockExt N a K ↦ (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ)
  set S_edge :=
    S_all.filter fun r : BlockExt N a K ↦ ¬((κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ))
  have hsplit : (∑ r : BlockExt N a K,
      if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) =
      (∑ r ∈ S_bulk, (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹) +
        ∑ r ∈ S_edge, (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ := by
    rw [← Finset.sum_filter (p := fun r : BlockExt N a K ↦ r.1.val < a)]
    exact (Finset.sum_filter_add_sum_filter_not S_all
      (fun r : BlockExt N a K ↦ (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ))
      (fun r ↦ (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹)).symm
  rw [hsplit]
  have hy_all := (extRigidEvent_def N a K τ ▸ hy).2
  have hu_lo := (abs_le.mp hu_bd).1
  have hbulk_bd : ∑ r ∈ S_bulk, (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ ≤
      (2 / Real.pi) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hterm : ∀ r ∈ S_bulk, (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ ≤
        (2 * (N : ℝ) / Real.pi) * ((a - 1 - r.1.val + 1 : ℕ) : ℝ)⁻¹ := fun r hr ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hr
      have hr_a : r.1.val ≤ a - 1 := by omega
      have hrR : (r.1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
        have h1 : (r.1.val + 1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hr.1.2
        have h2 : (a : ℝ) ≤ (a + K : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
        have hkn : 0 < (κ' / 2) * (N : ℝ) := mul_pos (half_pos hκ'_pos) hN_pos
        linarith [haK_hi]
      have hyr_hi := (abs_le.mp ((hy_all r).trans
        (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos hr.2 hrR))).2
      have hle_idx : r.1 ≤ blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩ := by
        rw [Fin.le_def, blockIdx_def]; dsimp; omega
      have hsp := classicalIncLoc_sub_ge_real hle_idx
      have hsub_val :
          (((blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩).val : ℝ) -
            (r.1.val : ℝ)) =
          ((a - 1 - r.1.val : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ)) := by
        rw [blockIdx_def]; dsimp
        have h_le : r.1.val ≤ a + (K - 1 - k_wall) := by omega
        have h_nat : a + (K - 1 - k_wall) - r.1.val = (a - 1 - r.1.val) + (K - k_wall) := by
          omega
        rw [← Nat.cast_sub h_le, h_nat, Nat.cast_add, Nat.cast_sub hk_lt.le]
      rw [hsub_val] at hsp
      have h4Δ_le : 4 * Δ ≤ (Real.pi / 2) * (((K : ℝ) - (k_wall : ℝ)) / (N : ℝ)) := by
        have h1 : Real.pi * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ≤
            Real.pi * (((K : ℝ) - (k_wall : ℝ)) / (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
          calc (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
              = (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
                congr 1; rw [← Real.rpow_add hN_pos]; norm_num
            _ = ((1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by
                rw [Real.rpow_neg_one, ← div_eq_mul_inv]; ring
            _ ≤ ((K : ℝ) - (k_wall : ℝ)) / (N : ℝ) :=
                div_le_div_of_nonneg_right hK_half hN_pos.le
        linarith [hΔ_edge, h1]
      have hgap_ge : (Real.pi / 2) * (((a - 1 - r.1.val + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
          u ⟨K - 1 - k_wall, by omega⟩ - y r := by
        have h1 : (((a - 1 - r.1.val + 1 : ℕ) : ℝ)) ≤
            2 * ((a - 1 - r.1.val : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ)) := by
          push_cast; linarith
        have h2 : (Real.pi / 2) * (((a - 1 - r.1.val + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
            Real.pi * (((a - 1 - r.1.val : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) /
              (N : ℝ) -
              (Real.pi / 2) * (((K : ℝ) - (k_wall : ℝ)) / (N : ℝ)) := by
          have hpi_nn : (0 : ℝ) ≤ Real.pi / (2 * (N : ℝ)) := by positivity
          have := mul_le_mul_of_nonneg_left h1 hpi_nn
          linarith [show Real.pi / (2 * (N : ℝ)) * (((a - 1 - r.1.val + 1 : ℕ) : ℝ)) =
            (Real.pi / 2) * (((a - 1 - r.1.val + 1 : ℕ) : ℝ) / (N : ℝ)) by ring,
            show Real.pi / (2 * (N : ℝ)) *
              (2 * ((a - 1 - r.1.val : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) =
            Real.pi * (((a - 1 - r.1.val : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) /
              (N : ℝ) -
              (Real.pi / 2) * (((K : ℝ) - (k_wall : ℝ)) / (N : ℝ)) by ring]
        linarith [h2, hsp, hyr_hi, hu_lo, h4Δ_le, show Real.pi *
            (((a - 1 - r.1.val : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) / (N : ℝ) =
          Real.pi * ((((a - 1 - r.1.val : ℕ) : ℝ) + ((K : ℝ) - (k_wall : ℝ))) /
            (N : ℝ)) by ring]
      have hpos :
          0 < (Real.pi / 2) * (((a - 1 - r.1.val + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        positivity
      calc (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹
          ≤ ((Real.pi / 2) * (((a - 1 - r.1.val + 1 : ℕ) : ℝ) / (N : ℝ)))⁻¹ :=
            inv_anti₀ hpos hgap_ge
        _ = (2 * (N : ℝ) / Real.pi) * ((a - 1 - r.1.val + 1 : ℕ) : ℝ)⁻¹ := by
            field_simp [Real.pi_pos.ne', hN_pos.ne']
    let f : BlockExt N a K → ℕ := fun r ↦ a - 1 - r.1.val
    have hf_inj : Set.InjOn f S_bulk := fun r₁ hr₁ r₂ hr₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hr₁ hr₂
      ext; dsimp only [f] at heq; omega
    have hf_sub : Finset.image f S_bulk ⊆ Finset.range N := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter] at hr
      exact Finset.mem_range.mpr (by dsimp only [f]; omega)
    calc ∑ r ∈ S_bulk, (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹
        ≤ ∑ r ∈ S_bulk, (2 * (N : ℝ) / Real.pi) * ((f r + 1 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (2 * (N : ℝ) / Real.pi) * ∑ r ∈ S_bulk, ((f r + 1 : ℕ) : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * (N : ℝ) / Real.pi) *
            ∑ m ∈ Finset.image f S_bulk, ((m + 1 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hf_inj hr₁ hr₂ h)]
      _ ≤ (2 * (N : ℝ) / Real.pi) * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hf_sub ?_)
            (by positivity)
          intro m _ _; positivity
      _ ≤ (2 * (N : ℝ) / Real.pi) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log N hN1) (by positivity)
      _ = (2 / Real.pi) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  have hedge_bd : ∑ r ∈ S_edge, (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ ≤
      (8 / (κ' * Real.pi)) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1R
    have hterm : ∀ r ∈ S_edge,
        (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ ≤ 8 / (κ' * Real.pi) := fun r hr ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hr
      have hr_a : r.1.val < a := hr.1.2
      have hr_sm : (r.1.val + 1 : ℝ) < (κ' / 2) * (N : ℝ) := not_le.mp hr.2
      have hyr_hi := (abs_le.mp ((hy_all r).trans (rigidityTol_le_global hN1 τ r.1))).2
      have hle_idx : r.1 ≤ blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩ := by
        rw [Fin.le_def, blockIdx_def]; dsimp; omega
      have hsp := classicalIncLoc_sub_ge_real hle_idx
      have hsub_ge : (κ' / 4) * (N : ℝ) ≤
          ((blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩).val : ℝ) -
            (r.1.val : ℝ) := by
        rw [blockIdx_def]; dsimp
        have hk_nn : (a : ℝ) ≤ ((a + (K - 1 - k_wall) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : a ≤ a + (K - 1 - k_wall))
        linarith [hr_sm, ha_lo, hκ'_pos, hN_pos, hk_nn]
      have hsp' : κ' * Real.pi / 4 ≤
          classicalIncLoc N (blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩) -
            classicalIncLoc N r.1 := by
        calc κ' * Real.pi / 4 = Real.pi * (((κ' / 4) * (N : ℝ)) / (N : ℝ)) := by
              field_simp [hN_pos.ne']
          _ ≤ Real.pi *
                ((((blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩).val : ℝ) -
                  (r.1.val : ℝ)) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_ge hN_pos.le)
                Real.pi_pos.le
          _ ≤ _ := hsp
      have hgap : κ' * Real.pi / 8 ≤ u ⟨K - 1 - k_wall, by omega⟩ - y r := by
        linarith [hΔ_far, hsp', hyr_hi, hu_lo]
      have hpos : 0 < κ' * Real.pi / 8 := by positivity
      calc (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ ≤ (κ' * Real.pi / 8)⁻¹ :=
            inv_anti₀ hpos hgap
        _ = 8 / (κ' * Real.pi) := by rw [inv_div]
    have hcard : (S_edge.card : ℝ) ≤ (N : ℝ) := by
      have hsub : S_edge.card ≤ Fintype.card (BlockExt N a K) := Finset.card_le_univ _
      have hle : Fintype.card (BlockExt N a K) ≤ N := by
        simpa [Fintype.card_fin] using
          Fintype.card_subtype_le (fun k : Fin N ↦ k.val < a ∨ a + K ≤ k.val)
      exact_mod_cast hsub.trans hle
    calc ∑ r ∈ S_edge, (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹
        ≤ ∑ _r ∈ S_edge, 8 / (κ' * Real.pi) := Finset.sum_le_sum hterm
      _ = (S_edge.card : ℝ) * (8 / (κ' * Real.pi)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (8 / (κ' * Real.pi)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (N : ℝ) * (8 / (κ' * Real.pi)) * (1 + Real.log (N : ℝ)) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = (8 / (κ' * Real.pi)) * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  linarith

private lemma wallGap_left_event_le {N a K k_wall : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ α : ℝ} (hκ'_pos : 0 < κ') (hκ2_mem : κ' / 2 ∈ Ioo (0 : ℝ) (1 / 2))
    (hN1 : 1 ≤ N) (hN_pos : 0 < (N : ℝ)) (hN1R : 1 ≤ (N : ℝ))
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ)) (haK_hi : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ))
    (hκN : 2 ≤ (κ' / 2) * (N : ℝ)) (hk_pos : 1 ≤ k_wall) (hk_lt : k_wall < K)
    (hk_le_rpow : (k_wall : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hk_lt_add : (N : ℝ) ^ (1 / 10 : ℝ) < (k_wall : ℝ) + 1)
    (hK_sub_ge : (K : ℝ) - (k_wall : ℝ) ≥ 2)
    (hK_half : (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) - (k_wall : ℝ))
    (h1mα : 1 - α = (N : ℝ) ^ (-(2 / 5 : ℝ)))
    (hα_half : 1 / 2 ≤ α) (hα0 : 0 < α) (hα1 : α < 1)
    (hkK_small : ((k_wall * K : ℕ) : ℝ) * (1 - α) ≤ 1 / 4)
    (hα_pow_ge : 1 / 2 ≤ α ^ k_wall)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ)
    (hy_ch : y ∈ extWeylChamber N a K)
    (hyL_bd : |y (blockLeftIdx ha hN) - classicalIncLoc N (blockLeftIdx ha hN).1| ≤
      bulkRigidityScale N κ' τ)
    (hL_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockLeftIdx ha hN).1.val + 1 : ℝ) ∧
      ((blockLeftIdx ha hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))
    (h4Δ_910 : 4 * bulkRigidityScale N κ' τ ≤ (N : ℝ) ^ (-(9 / 10 : ℝ)))
    (hΔ_edge : 16 * bulkRigidityScale N κ' τ ≤
      Real.pi * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))))
    (hΔ_far : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 3 * bulkRigidityScale N κ' τ ≤
      κ' * Real.pi / 8)
    (hlog_bd : 1 + Real.log (N : ℝ) ≤ 11 * (N : ℝ) ^ (1 / 10 : ℝ))
    (hb5 : (3 / 2 : ℝ) * (2 * (2 * Real.pi / Real.sqrt (κ' / 2)) + 1) *
      (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 4)
    (hb6 : 11 * (2 * (2 * Real.pi / Real.sqrt (κ' / 2)) + 1) *
      (2 / Real.pi + 8 / (κ' * Real.pi)) * (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 4) :
    (goeCondBlockMeasure ha hN y).real
      ({u : Fin K → ℝ |
          u ⟨0, by omega⟩ - y (blockLeftIdx ha hN) < (N : ℝ) ^ (-(3 / 2 : ℝ))} ∩
        {u | ∀ j : Fin K,
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤
            3 * bulkRigidityScale N κ' τ}) ≤
      4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  set C_sp : ℝ := 2 * Real.pi / Real.sqrt (κ' / 2)
  have hCsp_pos : 0 < C_sp := by positivity
  set C_sum : ℝ := 2 / Real.pi + 8 / (κ' * Real.pi)
  set Δ : ℝ := bulkRigidityScale N κ' τ
  set Ω := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  let G_rig : Set (Fin K → ℝ) := {u | ∀ j : Fin K,
    |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ 3 * Δ}
  let A_L : Set (Fin K → ℝ) := {u | u ⟨0, by omega⟩ - y (blockLeftIdx ha hN) <
    (N : ℝ) ^ (-(3 / 2 : ℝ))}
  have hG_meas : MeasurableSet G_rig := by
    have : G_rig = ⋂ j : Fin K,
        {u | |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ 3 * Δ} := by
      ext u; simp [G_rig]
    rw [this]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le ((continuous_apply j).sub continuous_const).abs continuous_const).measurableSet
  have hAL_meas : MeasurableSet A_L :=
    (isOpen_lt ((continuous_apply _).sub continuous_const) continuous_const).measurableSet
  have hΩ_meas : MeasurableSet Ω := (isOpen_blockChamber _ _ _).measurableSet
  rw [goeCondBlockMeasure_real_eq_inter_chamber ha hN (hAL_meas.inter hG_meas)]
  refine goeCondBlockMeasure_real_le_of_leftWallShift ha hN hy_ch hk_lt hα0 hα1 (by positivity)
    ((hAL_meas.inter hG_meas).inter hΩ_meas) Set.inter_subset_right ?_
  intro u ⟨⟨hu_L, hu_rig⟩, hu_Ω⟩
  have h3Δ1 : 3 * Δ ≤ 1 := by
    have hpow1 : (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1R (by norm_num)
    have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hyL_bd
    linarith only [h4Δ_910, hpow1, hΔ0]
  have hu_bd : ∀ j : Fin K, |u j| ≤ 3 := fun j ↦ by
    have h1 := abs_le.mp (hu_rig j)
    have h2 := classicalIncLoc_mem_Ioo N (blockIdx (le_of_lt hN) j)
    exact abs_le.mpr
      ⟨by linarith only [h1.1, h2.1, h3Δ1], by linarith only [h1.2, h2.2, h3Δ1]⟩
  have hrpow910 : (N : ℝ) ^ (1 / 10 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
    rw [div_eq_mul_inv ((N : ℝ) ^ (1 / 10 : ℝ)) (N : ℝ), ← Real.rpow_neg_one (N : ℝ),
      ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hsp_lo : (Real.pi : ℝ) * (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤
      classicalIncLoc N (blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩) -
        classicalIncLoc N (blockLeftIdx ha hN).1 := by
    have hle : (blockLeftIdx ha hN).1 ≤ blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩ := by
      rw [Fin.le_def, blockLeftIdx_def, blockIdx_def]; dsimp; omega
    have h1 := classicalIncLoc_sub_ge_real hle
    have hsub : (((blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩).val : ℝ) -
        ((blockLeftIdx ha hN).1.val : ℝ)) = (k_wall : ℝ) + 1 := by
      rw [blockIdx_def, blockLeftIdx_def]; dsimp; rw [Nat.cast_add, Nat.cast_sub ha, Nat.cast_one]
      ring
    rw [hsub] at h1
    have hpow : (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ ((k_wall : ℝ) + 1) / (N : ℝ) := by
      calc (N : ℝ) ^ (-(9 / 10 : ℝ)) = (N : ℝ) ^ (1 / 10 : ℝ) / (N : ℝ) := hrpow910.symm
        _ ≤ ((k_wall : ℝ) + 1) / (N : ℝ) :=
            div_le_div_of_nonneg_right hk_lt_add.le hN_pos.le
    exact (mul_le_mul_of_nonneg_left hpow Real.pi_pos.le).trans h1
  have hsp_hi :
      classicalIncLoc N (blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩) -
        classicalIncLoc N (blockLeftIdx ha hN).1 ≤
      2 * C_sp * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
    have hle : (blockLeftIdx ha hN).1 ≤ blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩ := by
      rw [Fin.le_def, blockLeftIdx_def, blockIdx_def]; dsimp; omega
    have hk_bulkR : ((blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩).val + 1 : ℝ) ≤
        (1 - κ' / 2) * (N : ℝ) := by
      rw [blockIdx_def]; dsimp
      have : ((a + k_wall : ℕ) : ℝ) + 1 ≤ (a + K : ℝ) := by
        exact_mod_cast (by omega : a + k_wall + 1 ≤ a + K)
      have hκN_nn : 0 ≤ κ' * (N : ℝ) := mul_nonneg hκ'_pos.le hN_pos.le
      linarith only [this, haK_hi, hκN_nn]
    have h1 := classicalIncLoc_sub_le_bulk hN1 hκ2_mem hle hL_bulk.1 hk_bulkR
    have hsub : (((blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩).val -
        (blockLeftIdx ha hN).1.val : ℕ) : ℝ) = (k_wall : ℝ) + 1 := by
      rw [blockIdx_def, blockLeftIdx_def]; dsimp
      have : a + k_wall - (a - 1) = k_wall + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hsub] at h1
    have hk1_pos : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
    have hk2 : (k_wall : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 10 : ℝ) := by
      linarith only [hk_le_rpow, hk1_pos]
    calc classicalIncLoc N (blockIdx (le_of_lt hN) ⟨k_wall, hk_lt⟩) -
          classicalIncLoc N (blockLeftIdx ha hN).1
        ≤ C_sp * ((k_wall : ℝ) + 1) / (N : ℝ) := h1
      _ ≤ C_sp * (2 * (N : ℝ) ^ (1 / 10 : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 hCsp_pos.le) hN_pos.le
      _ = 2 * C_sp * ((N : ℝ) ^ (1 / 10 : ℝ) / (N : ℝ)) := by ring
      _ = 2 * C_sp * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by rw [hrpow910]
  have huk_lo : 2 * (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤
      u ⟨k_wall, hk_lt⟩ - y (blockLeftIdx ha hN) := by
    have h1 := (abs_le.mp (hu_rig ⟨k_wall, hk_lt⟩)).1
    have h2 := (abs_le.mp hyL_bd).2
    have hrp_pos := Real.rpow_pos_of_pos hN_pos (-(9 / 10 : ℝ))
    have hpi3 : 3 * (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ Real.pi * (N : ℝ) ^ (-(9 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le hrp_pos.le
    linarith only [h1, h2, hsp_lo, h4Δ_910, hpi3]
  have hu0_pos : 0 < u ⟨0, by omega⟩ - y (blockLeftIdx ha hN) := by
    have := ((blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu_Ω).2
      ⟨0, by omega⟩).1
    linarith only [this]
  have hv0_ge : 2 * (N : ℝ) ^ (-(13 / 10 : ℝ)) ≤
      leftWallShiftMap k_wall hk_lt α u ⟨0, by omega⟩ - y (blockLeftIdx ha hN) := by
    rw [leftWallShiftMap_apply]
    simp only [Nat.pos_of_ne_zero (by omega : k_wall ≠ 0), ↓reduceIte]
    have h_id : (1 - α) * u ⟨k_wall, hk_lt⟩ + α * u ⟨0, by omega⟩ -
        y (blockLeftIdx ha hN) =
        (1 - α) * (u ⟨k_wall, hk_lt⟩ - y (blockLeftIdx ha hN)) +
          α * (u ⟨0, by omega⟩ - y (blockLeftIdx ha hN)) := by ring
    rw [h_id, h1mα]
    have hmul : (N : ℝ) ^ (-(2 / 5 : ℝ)) * (2 * (N : ℝ) ^ (-(9 / 10 : ℝ))) ≤
        (N : ℝ) ^ (-(2 / 5 : ℝ)) * (u ⟨k_wall, hk_lt⟩ - y (blockLeftIdx ha hN)) :=
      mul_le_mul_of_nonneg_left huk_lo (Real.rpow_nonneg hN_pos.le _)
    have hpow : (N : ℝ) ^ (-(2 / 5 : ℝ)) * (2 * (N : ℝ) ^ (-(9 / 10 : ℝ))) =
        2 * (N : ℝ) ^ (-(13 / 10 : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add hN_pos]; congr 2; norm_num
    linarith only [hmul, hpow, mul_pos hα0 hu0_pos]
  have hgap_ratio : u ⟨0, by omega⟩ - y (blockLeftIdx ha hN) ≤
      ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
        (leftWallShiftMap k_wall hk_lt α u ⟨0, by omega⟩ - y (blockLeftIdx ha hN)) := by
    have hmul : ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
        (2 * (N : ℝ) ^ (-(13 / 10 : ℝ))) = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have : (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) ^ (-(13 / 10 : ℝ)) =
          (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      linarith only [this]
    calc u ⟨0, by omega⟩ - y (blockLeftIdx ha hN)
        ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := hu_L.le
      _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) * (2 * (N : ℝ) ^ (-(13 / 10 : ℝ))) :=
          hmul.symm
      _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
            (leftWallShiftMap k_wall hk_lt α u ⟨0, by omega⟩ - y (blockLeftIdx ha hN)) :=
          mul_le_mul_of_nonneg_left hv0_ge (by positivity)
  have hdiff_hi : u ⟨k_wall, hk_lt⟩ - u ⟨0, by omega⟩ ≤
      (2 * C_sp + 1) * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
    have h1 := (abs_le.mp (hu_rig ⟨k_wall, hk_lt⟩)).2
    have h2 := (abs_le.mp hyL_bd).1
    linarith only [h1, h2, hu0_pos, hsp_hi, h4Δ_910]
  have hdiff_nn : 0 ≤ u ⟨k_wall, hk_lt⟩ - u ⟨0, by omega⟩ := by
    have := (blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu_Ω).1
    exact sub_nonneg.mpr (this.monotone (by rw [Fin.le_def]; dsimp; omega))
  have hgauss : (3 / 2 : ℝ) * (N : ℝ) * (k_wall : ℝ) * (1 - α) *
      (u ⟨k_wall, hk_lt⟩ - u ⟨0, by omega⟩) ≤ 1 / 4 := by
    rw [h1mα]
    calc (3 / 2 : ℝ) * (N : ℝ) * (k_wall : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) *
          (u ⟨k_wall, hk_lt⟩ - u ⟨0, by omega⟩)
        ≤ (3 / 2 : ℝ) * (N : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) *
            (N : ℝ) ^ (-(2 / 5 : ℝ)) *
            ((2 * C_sp + 1) * (N : ℝ) ^ (-(9 / 10 : ℝ))) := by gcongr
      _ = (3 / 2 : ℝ) * (2 * C_sp + 1) *
            ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) *
              (N : ℝ) ^ (-(2 / 5 : ℝ)) * (N : ℝ) ^ (-(9 / 10 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = (3 / 2 : ℝ) * (2 * C_sp + 1) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; norm_num
      _ ≤ 1 / 4 := hb5
  have hsum_bd := sum_right_ext_inv_le ha hN hκ'_pos hN_pos hN1R ha_lo haK_hi hκN
    hK_sub_ge hK_half hk_lt hy (hu_rig ⟨k_wall, hk_lt⟩) hΔ_edge hΔ_far
  have hsum_nn : 0 ≤ ∑ r : BlockExt N a K,
      if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk_lt⟩)⁻¹ else 0 := by
    refine Finset.sum_nonneg fun r _ ↦ ?_
    split_ifs with hr
    · have hnot : ¬r.1.val < a := by omega
      have := block_ext_gap_pos_wall ha hN hy_ch hu_Ω ⟨k_wall, hk_lt⟩ r
      simp only [hnot, ↓reduceIte] at this; exact (inv_pos.mpr this).le
    · norm_num
  have hright : (k_wall : ℝ) * (1 - α) * (u ⟨k_wall, hk_lt⟩ - u ⟨0, by omega⟩) *
      (∑ r : BlockExt N a K,
        if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk_lt⟩)⁻¹ else 0) ≤ 1 / 4 := by
    rw [h1mα]
    calc (k_wall : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) *
          (u ⟨k_wall, hk_lt⟩ - u ⟨0, by omega⟩) *
          (∑ r : BlockExt N a K,
            if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk_lt⟩)⁻¹ else 0)
        ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) *
            ((2 * C_sp + 1) * (N : ℝ) ^ (-(9 / 10 : ℝ))) *
            (C_sum * (N : ℝ) * (11 * (N : ℝ) ^ (1 / 10 : ℝ))) := by
          have hsum' : (∑ r : BlockExt N a K,
              if a + K ≤ r.1.val then (y r - u ⟨k_wall, hk_lt⟩)⁻¹ else 0) ≤
              C_sum * (N : ℝ) * (11 * (N : ℝ) ^ (1 / 10 : ℝ)) :=
            hsum_bd.trans (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
          gcongr
      _ = 11 * (2 * C_sp + 1) * C_sum *
            ((N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) *
              (N : ℝ) ^ (-(9 / 10 : ℝ)) * (N : ℝ) ^ (1 : ℝ) *
              (N : ℝ) ^ (1 / 10 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 11 * (2 * C_sp + 1) * C_sum * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
            ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; norm_num
      _ ≤ 1 / 4 := hb6
  have hw := condBlockWeight_le_leftWallShift ha hN hy_ch hk_pos hk_lt hα_half hα1 hu_Ω hu_bd
    hkK_small (by positivity) hgap_ratio hgauss hright
  have hexp_le : 2 * Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) *
      ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) ≤
      4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * α ^ k_wall := by
    have hexp_sq : Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) = Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
    have hnn : 0 ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg hN_pos.le _
    calc 2 * Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) *
          ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)))
        = (Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)) *
            (N : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
      _ = Real.exp (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [hexp_sq]
      _ ≤ 2 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := mul_le_mul_of_nonneg_right hexp2 hnn
      _ = 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * (1 / 2 : ℝ) := by ring
      _ ≤ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * α ^ k_wall :=
          mul_le_mul_of_nonneg_left hα_pow_ge (by positivity)
  calc condBlockWeight ha hN y u
      ≤ ENNReal.ofReal (2 * Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) *
          ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)))) *
          condBlockWeight ha hN y (leftWallShiftMap k_wall hk_lt α u) := hw
    _ ≤ ENNReal.ofReal (4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * α ^ k_wall) *
          condBlockWeight ha hN y (leftWallShiftMap k_wall hk_lt α u) := by
        gcongr
    _ = ENNReal.ofReal (4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * ENNReal.ofReal (α ^ k_wall) *
          condBlockWeight ha hN y (leftWallShiftMap k_wall hk_lt α u) := by
        rw [ENNReal.ofReal_mul (by positivity)]

private lemma wallGap_right_event_le {N a K k_wall : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ α : ℝ} (hκ'_pos : 0 < κ') (hκ2_mem : κ' / 2 ∈ Ioo (0 : ℝ) (1 / 2))
    (hN1 : 1 ≤ N) (hN_pos : 0 < (N : ℝ)) (hN1R : 1 ≤ (N : ℝ))
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ)) (haK_hi : (a + K : ℝ) ≤ (1 - κ') * (N : ℝ))
    (_hκN : 2 ≤ (κ' / 2) * (N : ℝ)) (hk_pos : 1 ≤ k_wall) (hk_lt : k_wall < K)
    (hk_le_rpow : (k_wall : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hk_lt_add : (N : ℝ) ^ (1 / 10 : ℝ) < (k_wall : ℝ) + 1)
    (hK_sub_ge : (K : ℝ) - (k_wall : ℝ) ≥ 2)
    (hK_half : (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) - (k_wall : ℝ))
    (h1mα : 1 - α = (N : ℝ) ^ (-(2 / 5 : ℝ)))
    (hα_half : 1 / 2 ≤ α) (hα0 : 0 < α) (hα1 : α < 1)
    (hkK_small : ((k_wall * K : ℕ) : ℝ) * (1 - α) ≤ 1 / 4)
    (hα_pow_ge : 1 / 2 ≤ α ^ k_wall)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ)
    (hy_ch : y ∈ extWeylChamber N a K)
    (hyR_bd : |y (blockRightIdx hN) - classicalIncLoc N (blockRightIdx hN).1| ≤
      bulkRigidityScale N κ' τ)
    (hR_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) ∧
      ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ))
    (h4Δ_910 : 4 * bulkRigidityScale N κ' τ ≤ (N : ℝ) ^ (-(9 / 10 : ℝ)))
    (hΔ_edge : 16 * bulkRigidityScale N κ' τ ≤
      Real.pi * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))))
    (hΔ_far : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 3 * bulkRigidityScale N κ' τ ≤
      κ' * Real.pi / 8)
    (hlog_bd : 1 + Real.log (N : ℝ) ≤ 11 * (N : ℝ) ^ (1 / 10 : ℝ))
    (hb5 : (3 / 2 : ℝ) * (2 * (2 * Real.pi / Real.sqrt (κ' / 2)) + 1) *
      (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 4)
    (hb6 : 11 * (2 * (2 * Real.pi / Real.sqrt (κ' / 2)) + 1) *
      (2 / Real.pi + 8 / (κ' * Real.pi)) * (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 4) :
    (goeCondBlockMeasure ha hN y).real
      ({u : Fin K → ℝ |
          y (blockRightIdx hN) - u ⟨K - 1, by omega⟩ < (N : ℝ) ^ (-(3 / 2 : ℝ))} ∩
        {u | ∀ j : Fin K,
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤
            3 * bulkRigidityScale N κ' τ}) ≤
      4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  set C_sp : ℝ := 2 * Real.pi / Real.sqrt (κ' / 2)
  have hCsp_pos : 0 < C_sp := by positivity
  set C_sum : ℝ := 2 / Real.pi + 8 / (κ' * Real.pi)
  set Δ : ℝ := bulkRigidityScale N κ' τ
  set Ω := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  let G_rig : Set (Fin K → ℝ) := {u | ∀ j : Fin K,
    |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ 3 * Δ}
  let A_R : Set (Fin K → ℝ) := {u | y (blockRightIdx hN) - u ⟨K - 1, by omega⟩ <
    (N : ℝ) ^ (-(3 / 2 : ℝ))}
  have hG_meas : MeasurableSet G_rig := by
    have : G_rig = ⋂ j : Fin K,
        {u | |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ 3 * Δ} := by
      ext u; simp [G_rig]
    rw [this]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le ((continuous_apply j).sub continuous_const).abs continuous_const).measurableSet
  have hAR_meas : MeasurableSet A_R :=
    (isOpen_lt (continuous_const.sub (continuous_apply _)) continuous_const).measurableSet
  have hΩ_meas : MeasurableSet Ω := (isOpen_blockChamber _ _ _).measurableSet
  rw [goeCondBlockMeasure_real_eq_inter_chamber ha hN (hAR_meas.inter hG_meas)]
  refine goeCondBlockMeasure_real_le_of_rightWallShift ha hN hy_ch hk_lt hα0 hα1 (by positivity)
    ((hAR_meas.inter hG_meas).inter hΩ_meas) Set.inter_subset_right ?_
  intro u ⟨⟨hu_R, hu_rig⟩, hu_Ω⟩
  have h3Δ1 : 3 * Δ ≤ 1 := by
    have hpow1 : (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1R (by norm_num)
    have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hyR_bd
    linarith only [h4Δ_910, hpow1, hΔ0]
  have hu_bd : ∀ j : Fin K, |u j| ≤ 3 := fun j ↦ by
    have h1 := abs_le.mp (hu_rig j)
    have h2 := classicalIncLoc_mem_Ioo N (blockIdx (le_of_lt hN) j)
    exact abs_le.mpr
      ⟨by linarith only [h1.1, h2.1, h3Δ1], by linarith only [h1.2, h2.2, h3Δ1]⟩
  have hrpow910 : (N : ℝ) ^ (1 / 10 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
    rw [div_eq_mul_inv ((N : ℝ) ^ (1 / 10 : ℝ)) (N : ℝ), ← Real.rpow_neg_one (N : ℝ),
      ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hsp_lo : (Real.pi : ℝ) * (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hN).1 -
        classicalIncLoc N (blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩) := by
    have hle : blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩ ≤
        (blockRightIdx hN).1 := by
      rw [Fin.le_def, blockRightIdx_def, blockIdx_def]; dsimp; omega
    have h1 := classicalIncLoc_sub_ge_real hle
    have hsub : (((blockRightIdx hN).1.val : ℝ) -
        ((blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩).val : ℝ)) =
        (k_wall : ℝ) + 1 := by
      rw [blockIdx_def, blockRightIdx_def]; dsimp
      have h2 : k_wall ≤ K - 1 := by omega
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub h2, Nat.cast_sub (by omega : 1 ≤ K)]
      push_cast; ring
    rw [hsub] at h1
    have hpow : (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ ((k_wall : ℝ) + 1) / (N : ℝ) := by
      calc (N : ℝ) ^ (-(9 / 10 : ℝ)) = (N : ℝ) ^ (1 / 10 : ℝ) / (N : ℝ) := hrpow910.symm
        _ ≤ ((k_wall : ℝ) + 1) / (N : ℝ) :=
            div_le_div_of_nonneg_right hk_lt_add.le hN_pos.le
    exact (mul_le_mul_of_nonneg_left hpow Real.pi_pos.le).trans h1
  have hsp_hi :
      classicalIncLoc N (blockRightIdx hN).1 -
        classicalIncLoc N (blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩) ≤
      2 * C_sp * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
    have hle : blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩ ≤
        (blockRightIdx hN).1 := by
      rw [Fin.le_def, blockRightIdx_def, blockIdx_def]; dsimp; omega
    have hk_bulkL : (κ' / 2) * (N : ℝ) ≤
        ((blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩).val + 1 : ℝ) := by
      rw [blockIdx_def]; dsimp
      have ha1 : (a : ℝ) + 1 ≤ ((a + (K - 1 - k_wall) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : a + 1 ≤ a + (K - 1 - k_wall) + 1)
      have hkap : (κ' / 2) * (N : ℝ) ≤ κ' * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ'_pos]) hN_pos.le
      linarith only [ha1, ha_lo, hkap]
    have h1 := classicalIncLoc_sub_le_bulk hN1 hκ2_mem hle hk_bulkL hR_bulk.2
    have hsub : (((blockRightIdx hN).1.val -
        (blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩).val : ℕ) : ℝ) =
        (k_wall : ℝ) + 1 := by
      rw [blockIdx_def, blockRightIdx_def]; dsimp
      have : a + K - (a + (K - 1 - k_wall)) = k_wall + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hsub] at h1
    have hk1_pos : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
    have hk2 : (k_wall : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 10 : ℝ) := by
      linarith only [hk_le_rpow, hk1_pos]
    calc classicalIncLoc N (blockRightIdx hN).1 -
          classicalIncLoc N (blockIdx (le_of_lt hN) ⟨K - 1 - k_wall, by omega⟩)
        ≤ C_sp * ((k_wall : ℝ) + 1) / (N : ℝ) := h1
      _ ≤ C_sp * (2 * (N : ℝ) ^ (1 / 10 : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 hCsp_pos.le) hN_pos.le
      _ = 2 * C_sp * ((N : ℝ) ^ (1 / 10 : ℝ) / (N : ℝ)) := by ring
      _ = 2 * C_sp * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by rw [hrpow910]
  have huk_lo : 2 * (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤
      y (blockRightIdx hN) - u ⟨K - 1 - k_wall, by omega⟩ := by
    have h1 := (abs_le.mp (hu_rig ⟨K - 1 - k_wall, by omega⟩)).2
    have h2 := (abs_le.mp hyR_bd).1
    have hrp_pos := Real.rpow_pos_of_pos hN_pos (-(9 / 10 : ℝ))
    have hpi3 : 3 * (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ Real.pi * (N : ℝ) ^ (-(9 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le hrp_pos.le
    linarith only [h1, h2, hsp_lo, h4Δ_910, hpi3]
  have huR_pos : 0 < y (blockRightIdx hN) - u ⟨K - 1, by omega⟩ := by
    have := ((blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu_Ω).2
      ⟨K - 1, by omega⟩).2
    linarith only [this]
  have hvR_ge : 2 * (N : ℝ) ^ (-(13 / 10 : ℝ)) ≤
      y (blockRightIdx hN) - rightWallShiftMap k_wall hk_lt α u ⟨K - 1, by omega⟩ := by
    rw [rightWallShiftMap_apply]
    have hcond : K - k_wall ≤ K - 1 := by omega
    simp only [hcond, ↓reduceIte]
    have h_id : y (blockRightIdx hN) -
        ((1 - α) * u ⟨K - 1 - k_wall, by omega⟩ + α * u ⟨K - 1, by omega⟩) =
        (1 - α) * (y (blockRightIdx hN) - u ⟨K - 1 - k_wall, by omega⟩) +
          α * (y (blockRightIdx hN) - u ⟨K - 1, by omega⟩) := by ring
    rw [h_id, h1mα]
    have hmul : (N : ℝ) ^ (-(2 / 5 : ℝ)) * (2 * (N : ℝ) ^ (-(9 / 10 : ℝ))) ≤
        (N : ℝ) ^ (-(2 / 5 : ℝ)) *
          (y (blockRightIdx hN) - u ⟨K - 1 - k_wall, by omega⟩) :=
      mul_le_mul_of_nonneg_left huk_lo (Real.rpow_nonneg hN_pos.le _)
    have hpow : (N : ℝ) ^ (-(2 / 5 : ℝ)) * (2 * (N : ℝ) ^ (-(9 / 10 : ℝ))) =
        2 * (N : ℝ) ^ (-(13 / 10 : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add hN_pos]; congr 2; norm_num
    linarith only [hmul, hpow, mul_pos hα0 huR_pos]
  have hgap_ratio : y (blockRightIdx hN) - u ⟨K - 1, by omega⟩ ≤
      ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
        (y (blockRightIdx hN) - rightWallShiftMap k_wall hk_lt α u ⟨K - 1, by omega⟩) := by
    have hmul : ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
        (2 * (N : ℝ) ^ (-(13 / 10 : ℝ))) = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have : (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) ^ (-(13 / 10 : ℝ)) =
          (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      linarith only [this]
    calc y (blockRightIdx hN) - u ⟨K - 1, by omega⟩
        ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := hu_R.le
      _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) * (2 * (N : ℝ) ^ (-(13 / 10 : ℝ))) :=
          hmul.symm
      _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
            (y (blockRightIdx hN) - rightWallShiftMap k_wall hk_lt α u ⟨K - 1, by omega⟩) :=
          mul_le_mul_of_nonneg_left hvR_ge (by positivity)
  have hdiff_hi : u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩ ≤
      (2 * C_sp + 1) * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
    have h1 := (abs_le.mp (hu_rig ⟨K - 1 - k_wall, by omega⟩)).1
    have h2 := (abs_le.mp hyR_bd).2
    linarith only [h1, h2, huR_pos, hsp_hi, h4Δ_910]
  have hdiff_nn : 0 ≤ u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩ := by
    have := (blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu_Ω).1
    exact sub_nonneg.mpr (this.monotone (by rw [Fin.le_def]; dsimp; omega))
  have hgauss : (3 / 2 : ℝ) * (N : ℝ) * (k_wall : ℝ) * (1 - α) *
      (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) ≤ 1 / 4 := by
    rw [h1mα]
    calc (3 / 2 : ℝ) * (N : ℝ) * (k_wall : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) *
          (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩)
        ≤ (3 / 2 : ℝ) * (N : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) *
            (N : ℝ) ^ (-(2 / 5 : ℝ)) *
            ((2 * C_sp + 1) * (N : ℝ) ^ (-(9 / 10 : ℝ))) := by gcongr
      _ = (3 / 2 : ℝ) * (2 * C_sp + 1) *
            ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) *
              (N : ℝ) ^ (-(2 / 5 : ℝ)) * (N : ℝ) ^ (-(9 / 10 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = (3 / 2 : ℝ) * (2 * C_sp + 1) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; norm_num
      _ ≤ 1 / 4 := hb5
  have hsum_bd := sum_left_ext_inv_le ha hN hκ'_pos hN_pos hN1R ha_lo haK_hi
    hK_sub_ge hK_half hk_lt hy (hu_rig ⟨K - 1 - k_wall, by omega⟩) hΔ_edge hΔ_far
  have hsum_nn : 0 ≤ ∑ r : BlockExt N a K,
      if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0 := by
    refine Finset.sum_nonneg fun r _ ↦ ?_
    split_ifs with hr
    · have := block_ext_gap_pos_wall ha hN hy_ch hu_Ω ⟨K - 1 - k_wall, by omega⟩ r
      simp only [hr, ↓reduceIte] at this; exact (inv_pos.mpr this).le
    · norm_num
  have hleft : (k_wall : ℝ) * (1 - α) *
      (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) *
      (∑ r : BlockExt N a K,
        if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) ≤ 1 / 4 := by
    rw [h1mα]
    calc (k_wall : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) *
          (u ⟨K - 1, by omega⟩ - u ⟨K - 1 - k_wall, by omega⟩) *
          (∑ r : BlockExt N a K,
            if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0)
        ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) *
            ((2 * C_sp + 1) * (N : ℝ) ^ (-(9 / 10 : ℝ))) *
            (C_sum * (N : ℝ) * (11 * (N : ℝ) ^ (1 / 10 : ℝ))) := by
          have hsum' : (∑ r : BlockExt N a K,
              if r.1.val < a then (u ⟨K - 1 - k_wall, by omega⟩ - y r)⁻¹ else 0) ≤
              C_sum * (N : ℝ) * (11 * (N : ℝ) ^ (1 / 10 : ℝ)) :=
            hsum_bd.trans (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
          gcongr
      _ = 11 * (2 * C_sp + 1) * C_sum *
            ((N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) *
              (N : ℝ) ^ (-(9 / 10 : ℝ)) * (N : ℝ) ^ (1 : ℝ) *
              (N : ℝ) ^ (1 / 10 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 11 * (2 * C_sp + 1) * C_sum * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
            ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; norm_num
      _ ≤ 1 / 4 := hb6
  have hw := condBlockWeight_le_rightWallShift ha hN hy_ch hk_pos hk_lt hα_half hα1 hu_Ω hu_bd
    hkK_small (by positivity) hgap_ratio hgauss hleft
  have hexp_le : 2 * Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) *
      ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) ≤
      4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * α ^ k_wall := by
    have hexp_sq : Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) = Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith only [Real.exp_one_lt_d9]
      nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
    have hnn : 0 ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg hN_pos.le _
    calc 2 * Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) *
          ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)))
        = (Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)) *
            (N : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
      _ = Real.exp (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [hexp_sq]
      _ ≤ 2 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := mul_le_mul_of_nonneg_right hexp2 hnn
      _ = 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * (1 / 2 : ℝ) := by ring
      _ ≤ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * α ^ k_wall :=
          mul_le_mul_of_nonneg_left hα_pow_ge (by positivity)
  calc condBlockWeight ha hN y u
      ≤ ENNReal.ofReal (2 * Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) *
          ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)))) *
          condBlockWeight ha hN y (rightWallShiftMap k_wall hk_lt α u) := hw
    _ ≤ ENNReal.ofReal (4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * α ^ k_wall) *
          condBlockWeight ha hN y (rightWallShiftMap k_wall hk_lt α u) := by
        gcongr
    _ = ENNReal.ofReal (4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * ENNReal.ofReal (α ^ k_wall) *
          condBlockWeight ha hN y (rightWallShiftMap k_wall hk_lt α u) := by
        rw [ENNReal.ofReal_mul (by positivity)]

/-- Uniform polynomial `9 * N^{-1/5}` wall-repulsion bound on `σ_y` for every rigid exterior
configuration `y ∈ extRigidEvent N a K τ`. -/
theorem goeCondBlockMeasure_wallGap_compl_le {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 100) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (N a K : ℕ) (ha : 1 ≤ a) (hK1 : 1 ≤ K)
      (hN : a + K < N), N₀ ≤ N →
      κ' * (N : ℝ) ≤ (a + 1 : ℝ) →
      (a + K : ℝ) ≤ (1 - κ') * (N : ℝ) →
      (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
      (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
      ∀ y ∈ extRigidEvent N a K τ,
        (goeCondBlockMeasure ha hN y).real
          {u : Fin K → ℝ |
            u ⟨0, hK1⟩ - y (blockLeftIdx ha hN) < (N : ℝ) ^ (-(3 / 2 : ℝ)) ∨
            y (blockRightIdx hN) - u ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ <
              (N : ℝ) ^ (-(3 / 2 : ℝ))} ≤
          9 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩
  obtain ⟨N_rig, hN_rig⟩ := uniform_condBlock_rigidity hκ' hτ_pos hτ_le
  set C_Δ : ℝ := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  have hCΔ_pos : 0 < C_Δ := by positivity
  set C_sp : ℝ := 2 * Real.pi / Real.sqrt (κ' / 2)
  have hCsp_pos : 0 < C_sp := by positivity
  set C_sum : ℝ := 2 / Real.pi + 8 / (κ' * Real.pi)
  have hCsum_pos : 0 < C_sum := by positivity
  obtain ⟨N_1, _, hN_1⟩ := exists_nat_rpow_neg_le_rep
    (C := (1 : ℝ)) (α := -(1 / 20 : ℝ)) (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨N_2, _, hN_2⟩ := exists_nat_rpow_neg_le_rep
    (C := (2 : ℝ)) (α := -(1 / 10 : ℝ)) (ε := 1) (by norm_num) (by norm_num)
  obtain ⟨N_3, _, hN_3⟩ := exists_nat_rpow_neg_le_rep
    (C := 16 * C_Δ) (α := -(1 / 10 : ℝ) + 4 * τ) (ε := 1)
    (by linarith [hτ_le]) (by norm_num)
  obtain ⟨N_4, _, hN_4⟩ := exists_nat_rpow_neg_le_rep
    (C := 40 + 3 * C_Δ) (α := -(2 / 3 : ℝ) + 4 * τ) (ε := κ' * Real.pi / 8)
    (by linarith [hτ_le]) (by positivity)
  obtain ⟨N_5, _, hN_5⟩ := exists_nat_rpow_neg_le_rep
    (C := (3 / 2 : ℝ) * (2 * C_sp + 1)) (α := -(1 / 5 : ℝ)) (ε := 1 / 4)
    (by norm_num) (by norm_num)
  obtain ⟨N_6, _, hN_6⟩ := exists_nat_rpow_neg_le_rep
    (C := 11 * (2 * C_sp + 1) * C_sum) (α := -(1 / 10 : ℝ)) (ε := 1 / 4)
    (by norm_num) (by norm_num)
  obtain ⟨N_7, _, hN_7⟩ := exists_nat_rpow_neg_le_rep
    (C := 4 / κ') (α := -(1 : ℝ)) (ε := 1) (by norm_num) (by norm_num)
  let N₀ := max 4 (max N_rig (max N_1 (max N_2 (max N_3 (max N_4 (max N_5 (max N_6 N_7)))))))
  refine ⟨N₀, le_max_left _ _, fun N a K ha hK1 hN hN_ge ha_lo haK_hi hK_lo hK_hi y hy ↦ ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_rig_ge : N_rig ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge
  have hN1_ge : N_1 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge
  have hN2_ge : N_2 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge
  have hN3_ge : N_3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hN_ge
  have hN4_ge : N_4 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hN_ge
  have hN5_ge : N_5 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))))).trans hN_ge
  have hN6_ge : N_6 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hN_ge
  have hN7_ge : N_7 ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hN_ge
  have hb1 : (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 8 := by simpa using hN_1 N hN1_ge
  have hb2 : 2 * (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 := hN_2 N hN2_ge
  have hb3 : 16 * C_Δ * (N : ℝ) ^ (-(1 / 10 : ℝ) + 4 * τ) ≤ 1 := hN_3 N hN3_ge
  have hb4 : (40 + 3 * C_Δ) * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 8 :=
    hN_4 N hN4_ge
  have hb5 : (3 / 2 : ℝ) * (2 * C_sp + 1) * (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 4 :=
    hN_5 N hN5_ge
  have hb6 : 11 * (2 * C_sp + 1) * C_sum * (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := hN_6 N hN6_ge
  have hκN : 2 ≤ (κ' / 2) * (N : ℝ) := by
    have h1 := hN_7 N hN7_ge
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_div, div_le_one (mul_pos hκ'_pos hN_pos)] at h1
    linarith only [h1]
  -- Parameters: k_wall = ⌊N^{1/10}⌋, α = 1 - N^{-2/5}
  let k_wall : ℕ := Nat.floor ((N : ℝ) ^ (1 / 10 : ℝ))
  have hk_le_rpow : (k_wall : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hk_lt_add : (N : ℝ) ^ (1 / 10 : ℝ) < (k_wall : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hrpow10_ge2 : 2 ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 2 := by linarith only [hb2]
    have hinv : (N : ℝ) ^ (1 / 10 : ℝ) = ((N : ℝ) ^ (-(1 / 10 : ℝ)))⁻¹ := by
      rw [Real.rpow_neg hN_pos.le, inv_inv]
    rw [hinv]
    exact (le_inv_comm₀ (by positivity) (by positivity)).mpr (by linarith only [h1])
  have hk_pos : 1 ≤ k_wall := by
    have : 2 ≤ k_wall := Nat.le_floor hrpow10_ge2
    omega
  have hk_pos_R : (1 : ℝ) ≤ k_wall := by exact_mod_cast hk_pos
  have hN_rel320 : (N : ℝ) ^ (1 / 10 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) =
      (N : ℝ) ^ (-(3 / 20 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hN320_le : (N : ℝ) ^ (-(3 / 20 : ℝ)) ≤ 1 / 8 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hN1R
      (show -(3 / 20 : ℝ) ≤ -(1 / 20 : ℝ) by norm_num)
    linarith only [hpow, hb1]
  have hk_le_K4 : (k_wall : ℝ) ≤ (1 / 4 : ℝ) * (K : ℝ) := by
    have h1 : (k_wall : ℝ) ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc (k_wall : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hk_le_rpow
        _ = (N : ℝ) ^ (-(3 / 20 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        _ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hN320_le (by positivity)
    linarith only [h1, hK_lo]
  have hK4_ge1 : (4 : ℝ) ≤ (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      exact Real.one_le_rpow hN1R (by norm_num)
    have h2 : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg hN_pos.le (1 / 4 : ℝ))
      linarith only [h1, hmul]
    linarith only [h2, hK_lo]
  have hk_lt : k_wall < K := by
    have : (k_wall : ℝ) < (K : ℝ) := by linarith only [hk_le_K4, hK4_ge1]
    exact_mod_cast this
  have hK_sub_ge : (K : ℝ) - (k_wall : ℝ) ≥ 2 := by linarith only [hk_le_K4, hK4_ge1]
  have hk : k_wall < K - 1 := by
    have : k_wall + 1 < K := by
      exact_mod_cast (by linarith only [hK_sub_ge] : (k_wall : ℝ) + 1 < (K : ℝ))
    omega
  have hK_half : (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) - (k_wall : ℝ) := by
    linarith only [hk_le_K4, hK_lo]
  let α : ℝ := 1 - (N : ℝ) ^ (-(2 / 5 : ℝ))
  have h1mα : 1 - α = (N : ℝ) ^ (-(2 / 5 : ℝ)) := by dsimp only [α]; ring
  have hN25_le : (N : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 1 / 8 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hN1R
      (show -(2 / 5 : ℝ) ≤ -(1 / 20 : ℝ) by norm_num)
    linarith only [hpow, hb1]
  have hα_half : 1 / 2 ≤ α := by dsimp only [α]; linarith only [hN25_le]
  have hα0 : 0 < α := by linarith only [hα_half]
  have hα1 : α < 1 := by
    have hr := Real.rpow_pos_of_pos hN_pos (-(2 / 5 : ℝ))
    dsimp only [α]; linarith only [hr]
  have hkK_small : ((k_wall * K : ℕ) : ℝ) * (1 - α) ≤ 1 / 4 := by
    push_cast
    rw [h1mα]
    calc (k_wall : ℝ) * (K : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ))
        ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) *
            (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
          gcongr
      _ = (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; norm_num
      _ ≤ 1 / 8 := hb1
      _ ≤ 1 / 4 := by norm_num
  have hk_small : (k_wall : ℝ) * (1 - α) ≤ 1 / 2 := by
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by linarith only [hK4_ge1]
    have h1 : (k_wall : ℝ) * (1 - α) * 1 ≤ (k_wall : ℝ) * (1 - α) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hK_ge1
        (mul_nonneg (Nat.cast_nonneg k_wall) (by linarith only [hα1]))
    have h2 : (k_wall : ℝ) * (1 - α) * (K : ℝ) = ((k_wall * K : ℕ) : ℝ) * (1 - α) := by
      push_cast; ring
    linarith only [h1, h2, hkK_small]
  have hα_pow_ge : 1 / 2 ≤ α ^ k_wall := rpow_ge_half_of_small hα0 hα1.le hk_small
  -- Rigidity and Δ bounds
  set Δ := bulkRigidityScale N κ' τ
  have hΔ_eq : Δ = C_Δ * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    dsimp only [Δ, C_Δ]; rw [bulkRigidityScale_def]
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  have h4Δ_910 : 4 * Δ ≤ (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
        (N : ℝ) ^ (-(1 / 10 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hΔ_eq, hpow]
    calc 4 * (C_Δ * ((N : ℝ) ^ (-(1 / 10 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(9 / 10 : ℝ))))
        ≤ 16 * C_Δ * (N : ℝ) ^ (-(1 / 10 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
          have hnn : 0 ≤ C_Δ * (N : ℝ) ^ (-(1 / 10 : ℝ) + 4 * τ) *
              (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
            positivity
          linarith only [hnn]
      _ ≤ 1 * (N : ℝ) ^ (-(9 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right hb3 (Real.rpow_nonneg hN_pos.le _)
      _ = _ := one_mul _
  have hΔ_edge : 16 * Δ ≤ Real.pi * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
        (N : ℝ) ^ (-(1 / 10 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have h910 : (N : ℝ) ^ (-(9 / 10 : ℝ)) =
        (N : ℝ) ^ (-(3 / 20 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hle : (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [h910]
      exact mul_le_mul_of_nonneg_right hN320_le (Real.rpow_nonneg hN_pos.le _)
    have h1 : 16 * Δ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [hΔ_eq, hpow]
      calc 16 * (C_Δ * ((N : ℝ) ^ (-(1 / 10 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(9 / 10 : ℝ))))
          = 16 * C_Δ * (N : ℝ) ^ (-(1 / 10 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(9 / 10 : ℝ)) := by
            ring
        _ ≤ 1 * (N : ℝ) ^ (-(9 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right hb3 (Real.rpow_nonneg hN_pos.le _)
        _ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by linarith only [hle]
    have hpi : (1 / 8 : ℝ) ≤ Real.pi * (1 / 4 : ℝ) := by linarith only [Real.pi_gt_three]
    calc 16 * Δ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := h1
      _ ≤ (Real.pi * (1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpi (Real.rpow_nonneg hN_pos.le _)
      _ = Real.pi * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
  have hΔ_far : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 3 * Δ ≤ κ' * Real.pi / 8 := by
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only)
    have hΔ_le : Δ ≤ C_Δ * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) := by
      rw [hΔ_eq]
      exact mul_le_mul_of_nonneg_left hpow hCΔ_pos.le
    calc 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) + 3 * Δ
        ≤ 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) +
            3 * (C_Δ * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ)) := by linarith only [hΔ_le]
      _ = (40 + 3 * C_Δ) * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) := by ring
      _ ≤ κ' * Real.pi / 8 := hb4
  have h3Δ_le1 : 3 * Δ ≤ 1 := by
    have h910_le1 : (N : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1R (by norm_num)
    linarith only [h4Δ_910, h910_le1, hΔ_pos]
  have hlog_bd : 1 + Real.log (N : ℝ) ≤ 11 * (N : ℝ) ^ (1 / 10 : ℝ) := by
    have hpow10 : (N : ℝ) = ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℝ) := by
      rw [← Real.rpow_mul hN_pos.le]; norm_num
    have hlog_rpow : Real.log (N : ℝ) = 10 * Real.log ((N : ℝ) ^ (1 / 10 : ℝ)) := by
      conv_lhs => rw [hpow10]
      rw [Real.log_rpow (Real.rpow_pos_of_pos hN_pos _)]
    have hlog1 : Real.log ((N : ℝ) ^ (1 / 10 : ℝ)) ≤ (N : ℝ) ^ (1 / 10 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos _)
    linarith only [hlog_rpow, hlog1, hrpow10_ge2]
  -- Bulk membership of boundary and anchor indices
  have hL_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockLeftIdx ha hN).1.val + 1 : ℝ) ∧
      ((blockLeftIdx ha hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
    have hL_eq : ((blockLeftIdx ha hN).1.val + 1 : ℝ) = (a : ℝ) := by
      rw [blockLeftIdx_def]; dsimp; rw [Nat.cast_sub ha, Nat.cast_one]; ring
    rw [hL_eq]
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hκN_nn : 0 ≤ κ' * (N : ℝ) := mul_nonneg hκ'_pos.le hN_pos.le
    exact ⟨by linarith only [ha_lo, hκN], by linarith only [haK_hi, hK_nn, hκN_nn]⟩
  have hR_bulk : (κ' / 2) * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) ∧
      ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
    have hR_eq : ((blockRightIdx hN).1.val + 1 : ℝ) = (a : ℝ) + (K : ℝ) + 1 := by
      rw [blockRightIdx_def]; dsimp; rw [Nat.cast_add]
    rw [hR_eq]
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hκN_nn : 0 ≤ κ' * (N : ℝ) := mul_nonneg hκ'_pos.le hN_pos.le
    exact ⟨by linarith only [ha_lo, hK_nn, hκN_nn], by linarith only [haK_hi, hκN]⟩
  have hy_ch : y ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hy).1
  have hy_all := (extRigidEvent_def N a K τ ▸ hy).2
  have hyL_bd := (hy_all (blockLeftIdx ha hN)).trans
    (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos hL_bulk.1 hL_bulk.2)
  have hyR_bd := (hy_all (blockRightIdx hN)).trans
    (rigidityTol_le_bulkRigidityScale hN1 hκ'_pos hR_bulk.1 hR_bulk.2)
  -- Rigidity event on block
  let G_rig : Set (Fin K → ℝ) := {u | ∀ j : Fin K,
    |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ 3 * Δ}
  let A_L : Set (Fin K → ℝ) := {u | u ⟨0, by omega⟩ - y (blockLeftIdx ha hN) <
    (N : ℝ) ^ (-(3 / 2 : ℝ))}
  let A_R : Set (Fin K → ℝ) := {u | y (blockRightIdx hN) - u ⟨K - 1, by omega⟩ <
    (N : ℝ) ^ (-(3 / 2 : ℝ))}
  -- Rigidity tail bound
  have hrig_compl : (goeCondBlockMeasure ha hN y).real G_rigᶜ ≤ (N : ℝ) ^ (-(95 : ℝ)) := by
    have hsub : G_rigᶜ = {u : Fin K → ℝ | ∃ j : Fin K,
        3 * Δ < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
      ext u; simp [G_rig]
    rw [hsub]
    exact hN_rig N a K ha hN hN_rig_ge ha_lo haK_hi hK_hi y hy
  -- Left and right wall event bounds
  have hAL_bd : (goeCondBlockMeasure ha hN y).real (A_L ∩ G_rig) ≤
      4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
    wallGap_left_event_le ha hN hκ'_pos hκ2_mem hN1 hN_pos hN1R ha_lo haK_hi hκN
      hk_pos hk_lt hk_le_rpow hk_lt_add hK_sub_ge hK_half h1mα hα_half hα0 hα1 hkK_small
      hα_pow_ge hy hy_ch hyL_bd hL_bulk h4Δ_910 hΔ_edge hΔ_far hlog_bd hb5 hb6
  have hAR_bd : (goeCondBlockMeasure ha hN y).real (A_R ∩ G_rig) ≤
      4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
    wallGap_right_event_le ha hN hκ'_pos hκ2_mem hN1 hN_pos hN1R ha_lo haK_hi hκN
      hk_pos hk_lt hk_le_rpow hk_lt_add hK_sub_ge hK_half h1mα hα_half hα0 hα1 hkK_small
      hα_pow_ge hy hy_ch hyR_bd hR_bulk h4Δ_910 hΔ_edge hΔ_far hlog_bd hb5 hb6
  -- Union bound
  have hprob : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy_ch
  let μ : Measure (Fin K → ℝ) := goeCondBlockMeasure ha hN y
  let SL : Set (Fin K → ℝ) := A_L ∩ G_rig
  let SR : Set (Fin K → ℝ) := A_R ∩ G_rig
  let SGc : Set (Fin K → ℝ) := G_rigᶜ
  let S_wall : Set (Fin K → ℝ) := {u : Fin K → ℝ |
    u ⟨0, hK1⟩ - y (blockLeftIdx ha hN) < (N : ℝ) ^ (-(3 / 2 : ℝ)) ∨
    y (blockRightIdx hN) - u ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ <
      (N : ℝ) ^ (-(3 / 2 : ℝ))}
  have hsub_ev : S_wall ⊆ (SL ∪ SR) ∪ SGc := by
    intro u hu
    by_cases hG : u ∈ G_rig
    · rcases hu with hL | hR
      · exact Or.inl (Or.inl ⟨hL, hG⟩)
      · exact Or.inl (Or.inr ⟨hR, hG⟩)
    · exact Or.inr hG
  have hpow95 : (N : ℝ) ^ (-(95 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
  have hu1 : μ ((SL ∪ SR) ∪ SGc) ≤ μ (SL ∪ SR) + μ SGc :=
    measure_union_le (SL ∪ SR) SGc
  have hu2 : μ (SL ∪ SR) ≤ μ SL + μ SR := measure_union_le SL SR
  have hm_le : μ S_wall ≤ μ SL + μ SR + μ SGc :=
    (measure_mono hsub_ev).trans (hu1.trans (add_le_add hu2 le_rfl))
  have htop : ∀ S : Set (Fin K → ℝ), μ S ≠ ⊤ := fun S ↦
    ne_top_of_le_ne_top
      (by rw [show μ Set.univ = 1 from hprob.measure_univ]; exact ENNReal.one_ne_top)
      (measure_mono (Set.subset_univ S))
  have hSL_top : μ SL ≠ ⊤ := htop SL
  have hSR_top : μ SR ≠ ⊤ := htop SR
  have hSGc_top : μ SGc ≠ ⊤ := htop SGc
  have hreal_le : μ.real S_wall ≤ μ.real SL + μ.real SR + μ.real SGc := by
    rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def]
    have h12 : μ SL + μ SR ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hSL_top, hSR_top⟩
    have hsum_ne : μ SL + μ SR + μ SGc ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h12, hSGc_top⟩
    calc (μ S_wall).toReal
        ≤ (μ SL + μ SR + μ SGc).toReal := ENNReal.toReal_mono hsum_ne hm_le
      _ = (μ SL + μ SR).toReal + (μ SGc).toReal := ENNReal.toReal_add h12 hSGc_top
      _ = (μ SL).toReal + (μ SR).toReal + (μ SGc).toReal := by
          rw [ENNReal.toReal_add hSL_top hSR_top]
  have hsum_bd : μ.real SL + μ.real SR + μ.real SGc ≤
      4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) + 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) +
        (N : ℝ) ^ (-(95 : ℝ)) :=
    add_le_add (add_le_add hAL_bd hAR_bd) hrig_compl
  linarith only [hreal_le, hsum_bd, hpow95]

end ProbabilityTheory

end
