/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.LocalizedFixedCmp

import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRigidity

/-!
# Subblock Comparison for Localized Fixed-Energy Conditional GOE Measures

Proves:
1. `abs_goeCondBlock_subBlock_eq_superblock_le`: compares the expectation of
   `blockResProd` on a subblock `[A + off, A + off + K)` under the superblock measure
   `goeCondBlockMeasure hA hNL z_big` with the classical-anchor subblock expectation.
2. `abs_goeCondBlock_superblock_shift_le`: compares two subblocks `[A + off, A + off + K)`
   and `[A + off', A + off' + K)` under the same superblock measure when
   `|off' - off| ≤ C_m N^{4τ}`.
3. `exists_N0_goeCondBlock_localizedFixedCmp_le`: combines Steps 1 and 2 with density switching
   to prove fixed-energy localized comparison between classical anchors `(a, y₀)` and
   `(a', y₁)`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

private lemma exists_nat_rpow_neg_le_sbc {C α ε : ℝ} (hC : 0 < C) (hα : α < 0)
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  have hα_pos : 0 < -α := neg_pos.mpr hα
  let B : ℝ := (C / ε) ^ ((-α)⁻¹)
  obtain ⟨N₀_nat, hN₀_nat⟩ := exists_nat_gt B
  refine ⟨max 4 N₀_nat, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by
    have : 4 ≤ N := (le_max_left 4 N₀_nat).trans hN
    exact_mod_cast (by omega : 0 < N)
  have hB_lt : B < N :=
    lt_of_lt_of_le hN₀_nat (by exact_mod_cast (le_max_right 4 N₀_nat).trans hN)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_nonneg hC.le hε.le) _
  have hpow : C / ε ≤ (N : ℝ) ^ (-α) := by
    have h1 := Real.rpow_le_rpow hB_nn hB_lt.le hα_pos.le
    have hinv : B ^ (-α) = C / ε := by
      dsimp only [B]
      rw [← Real.rpow_mul (div_nonneg hC.le hε.le), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    linarith only [h1, hinv]
  have hNα_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  calc C * (N : ℝ) ^ α = C / (N : ℝ) ^ (-α) := by rw [Real.rpow_neg hN_pos.le, div_inv_eq_mul]
    _ ≤ ε := by
        rw [div_le_iff₀ hNα_pos]
        have := (div_le_iff₀ hε).mp hpow
        linarith only [this]

private lemma stdSemicircleDensity_le_one_sbc (t : ℝ) : stdSemicircleDensity t ≤ 1 := by
  rw [stdSemicircleDensity_def]
  have h4t : Real.sqrt (4 - t ^ 2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg t]⟩
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  linarith

private lemma stdSemicircleDensity_nonneg_sbc (t : ℝ) : 0 ≤ stdSemicircleDensity t := by
  rw [stdSemicircleDensity_def]
  positivity

/-! ### 1. Superblock-to-subblock comparison -/

lemma abs_goeCondBlock_subBlock_eq_superblock_le {E κ' τ C_m C_E_tot R η M₀ ε : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hCm : 0 ≤ C_m) (hCE : 0 ≤ C_E_tot)
    {k : ℕ} (hk : 1 ≤ k) (hkτ : (k : ℝ) * τ ≤ 1 / 1000)
    (hR : 0 < R) (hη : 0 < η) (hM₀ : 0 < M₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N A L off K : ℕ) (hA : 1 ≤ A) (hNL : A + L < N) (hoff1 : 1 ≤ off)
        (hL_sub : off + K < L),
        N₀ ≤ N →
        (κ' / 2) * (N : ℝ) ≤ (A : ℝ) + 1 →
        ((A + L : ℕ) : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) →
        κ' * (N : ℝ) ≤ (A + off : ℝ) + 1 →
        ((A + off + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (L : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ((L - K : ℕ) : ℝ) ≤ 2 * C_m * (N : ℝ) ^ (4 * τ) + 2 →
        ∀ {E₁ : ℝ}, |E₁ - E| ≤ C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
        (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (E₁ - classicalIncLoc N
                (blockLeftIdx (by omega : 1 ≤ A + off) (by omega : (A + off) + K < N)).1)
              (classicalIncLoc N
                (blockRightIdx (by omega : (A + off) + K < N)).1 - E₁) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        let z_big : BlockExt N A L → ℝ := fun r ↦ classicalIncLoc N r.1
        let y₀ : BlockExt N (A + off) K → ℝ := fun r ↦ classicalIncLoc N r.1
        let subBlock : (Fin L → ℝ) → (Fin K → ℝ) :=
          fun w j ↦ w ⟨off + j.val, by omega⟩
        let ρ₁ := stdSemicircleDensity E₁
        |(∫ w, blockResProd ρ₁ N K k x η M₀ E₁ (subBlock w)
            ∂(goeCondBlockMeasure hA hNL z_big)) -
         (∫ u, blockResProd ρ₁ N K k x η M₀ E₁ u
            ∂(goeCondBlockMeasure (by omega : 1 ≤ A + off)
              (by omega : (A + off) + K < N) y₀))| ≤ ε := by
  let c_E : ℝ := min (2 + E) (2 - E) / 2
  have hcE_pos : 0 < c_E := by
    dsimp only [c_E]
    exact div_pos (lt_min (by linarith [hE.1]) (by linarith [hE.2])) zero_lt_two
  have hcE_lt2 : c_E < 2 := by
    dsimp only [c_E]
    have h1 : min (2 + E) (2 - E) < 4 := by
      calc min (2 + E) (2 - E) ≤ 2 + E := min_le_left _ _
        _ < 4 := by linarith [hE.2]
    linarith
  have hcE_mem : c_E ∈ Ioo (0 : ℝ) 2 := ⟨hcE_pos, hcE_lt2⟩
  let B_res : ℝ := ((4 / 3 : ℝ) * M₀) ^ k
  have hBres_pos : 0 < B_res := by dsimp only [B_res]; positivity
  let C_sharp : ℝ := (k : ℝ) * ((4 / 3 : ℝ) * M₀) ^ (k - 1) * (2 * M₀ / η)
  have hCsh_nn : 0 ≤ C_sharp := by dsimp only [C_sharp]; positivity
  have hκ'2_mem : κ' / 2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩
  obtain ⟨N_rig, hN_rig⟩ := uniform_condBlock_rigidity hκ'2_mem (by positivity : 0 < τ / 2)
    (by linarith)
  obtain ⟨N_tol, hN_tol1, hN_tol⟩ := rigidity_tau_half_le_rigidityTol hκ' hτ_pos
  obtain ⟨N_cmp, C_E_cmp, C_cmp, hCE_cmp, hCcmp_pos, hcmp⟩ :=
    fixed_energy_blockResProd_comparison_of_cap_loc_uniform hκ' hτ_pos hτ_le hk hkτ
      hcE_mem hR hη hM₀
  let C_E_max : ℝ := max C_E_tot C_E_cmp
  have hCEmax_nn : 0 ≤ C_E_max := le_trans hCE (le_max_left _ _)
  obtain ⟨N_far, C_far, hN_far16, hCfar_pos, hfar⟩ :=
    farPhiInd_subExtMerge_abs_le hE hκ' hτ_pos hτ_le hCm (by positivity : 0 ≤ C_E_max)
  obtain ⟨N_E1, _, hN_E1⟩ := exists_nat_rpow_neg_le_sbc (show 0 < C_E_tot + 1 by positivity)
    (α := -(1 : ℝ) + 4 * τ) (by linarith) hcE_pos
  obtain ⟨N_Bloc, _, hN_Bloc⟩ := exists_nat_rpow_neg_le_sbc hCfar_pos
    (α := -(1 / 25 : ℝ) + 2 * τ) (by linarith) hCE_cmp
  obtain ⟨N_e1, _, hN_e1⟩ := exists_nat_rpow_neg_le_sbc hCcmp_pos
    (α := -(1 / 35 : ℝ)) (by norm_num) (show 0 < ε / 4 by positivity)
  obtain ⟨N_e2, _, hN_e2⟩ :=
    exists_nat_rpow_neg_le_sbc (show 0 < C_sharp * C_far + 1 by positivity)
      (α := -(1 / 25 : ℝ) + 6 * τ) (by linarith) (show 0 < ε / 4 by positivity)
  obtain ⟨N_e3, _, hN_e3⟩ := exists_nat_rpow_neg_le_sbc (show 0 < 2 * B_res by positivity)
    (α := -(95 : ℝ)) (by norm_num) (show 0 < ε / 2 by positivity)
  let N₀ : ℕ := max 16 (max N_rig (max N_tol (max N_cmp (max N_far
    (max N_E1 (max N_Bloc (max N_e1 (max N_e2 N_e3))))))))
  refine ⟨N₀, le_max_left _ _, fun N A L off K hA hNL hoff1 hL_sub hN_ge hA_lo hAL_hi
      ha_lo haK_hi hK_lo hL_ub hLK E₁ hE1_bd hsep x hx ↦ ?_⟩
  intro z_big y₀ subBlock ρ₁
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_mem : max N_rig (max N_tol (max N_cmp (max N_far
      (max N_E1 (max N_Bloc (max N_e1 (max N_e2 N_e3))))))) ≤ N :=
    (le_max_right _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have ha : 1 ≤ A + off := by omega
  have hN : (A + off) + K < N := by omega
  have hK_ub : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    (by exact_mod_cast (by omega : K ≤ L) : (K : ℝ) ≤ (L : ℝ)).trans hL_ub
  have hρ1_nn : 0 ≤ ρ₁ := stdSemicircleDensity_nonneg_sbc E₁
  have hρ1_le : ρ₁ ≤ 1 := stdSemicircleDensity_le_one_sbc E₁
  have hz_rig : z_big ∈ extRigidEvent N A L (τ / 2) :=
    classicalIncLoc_mem_extRigidEvent_lfc hN1 (τ / 2)
  have hz_ch : z_big ∈ extWeylChamber N A L := by
    have h := hz_rig; rw [extRigidEvent_def] at h; exact h.1
  have hy0_rig : y₀ ∈ extRigidEvent N (A + off) K τ :=
    classicalIncLoc_mem_extRigidEvent_lfc hN1 τ
  have htol : ∀ i : Fin N, 3 * bulkRigidityScale N (κ' / 2) (τ / 2) ≤ rigidityTol N τ i :=
    hN_tol N ((le_max_left _ _).trans ((le_max_right _ _).trans hN_mem))
  have hE1_mem : E₁ ∈ Icc (-2 + c_E) (2 - c_E) := by
    have h1 := hN_E1 N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem)))))
    have h2 : C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ c_E :=
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _)).trans h1
    have h3 := abs_le.mp (hE1_bd.trans h2)
    have hL2 : -2 + 2 * c_E ≤ E := by
      have : c_E ≤ (2 + E) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_lt_two.le
      linarith
    have hR2 : E ≤ 2 - 2 * c_E := by
      have : c_E ≤ (2 - E) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_lt_two.le
      linarith
    exact ⟨by linarith, by linarith⟩
  let σ_big := goeCondBlockMeasure hA hNL z_big
  let proj : (Fin L → ℝ) → (BlockExt L off K → ℝ) := fun w r ↦ w r.1
  let ν_ext := σ_big.map proj
  have _ : IsProbabilityMeasure σ_big := isProbabilityMeasure_goeCondBlockMeasure hA hNL hz_ch
  have hy0_ch : y₀ ∈ extWeylChamber N (A + off) K := by
    have h := hy0_rig; rw [extRigidEvent_def] at h; exact h.1
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y₀) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy0_ch
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  let G : (Fin L → ℝ) → ℝ := fun w ↦ blockResProd ρ₁ N K k x η M₀ E₁ (subBlock w)
  have hsub_meas : Measurable subBlock :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨off + j.val, by omega⟩ : Fin L)
  have hG_meas : Measurable G :=
    ((continuous_blockResProd ρ₁ N K k x hη.ne' hM₀.ne').comp
      (continuous_const.prodMk continuous_id)).measurable.comp hsub_meas
  have hG_bd : ∀ w, |G w| ≤ B_res := fun w ↦
    abs_blockResProd_le hρ1_nn hη.le hM₀ N K k x E₁ (subBlock w)
  obtain ⟨hdis, hH_int⟩ :=
    integral_goeCondBlock_subblock_disintegration hA hNL hoff1 hL_sub hz_ch hG_meas hG_bd
  have hmerge_eq : ∀ u (y_loc : BlockExt L off K → ℝ),
      G (blockMerge (le_of_lt hL_sub) u y_loc) = blockResProd ρ₁ N K k x η M₀ E₁ u := by
    intro u y_loc
    dsimp only [G]
    congr 1; funext j
    dsimp only [subBlock]
    rw [blockMerge_def]
    dsimp
    split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
  let H : (BlockExt L off K → ℝ) → ℝ := fun y_loc ↦
    ∫ u, blockResProd ρ₁ N K k x η M₀ E₁ u
      ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))
  have hH_int' : Integrable H ν_ext := by
    refine hH_int.congr (ae_of_all _ fun y_loc ↦ ?_)
    dsimp only [H]
    exact congrArg (fun f ↦ ∫ u, f u ∂(goeCondBlockMeasure ha hN
      (subExtMerge hL_sub hNL z_big y_loc))) (funext fun u ↦ hmerge_eq u y_loc)
  have hdis' : ∫ w, G w ∂σ_big = ∫ y_loc, H y_loc ∂ν_ext := by
    rw [hdis]
    refine integral_congr_ae (ae_of_all _ fun y_loc ↦ ?_)
    dsimp only [H]
    exact congrArg (fun f ↦ ∫ u, f u ∂(goeCondBlockMeasure ha hN
      (subExtMerge hL_sub hNL z_big y_loc))) (funext fun u ↦ hmerge_eq u y_loc)
  have hmap_eq : ∫ y_loc, H y_loc ∂ν_ext = ∫ w, H (proj w) ∂σ_big :=
    integral_map hproj_meas.aemeasurable hH_int'.aestronglyMeasurable
  have hHp_int : Integrable (fun w ↦ H (proj w)) σ_big :=
    (integrable_map_measure hH_int'.aestronglyMeasurable hproj_meas.aemeasurable).mp hH_int'
  let C_anc : ℝ :=
    ∫ u, blockResProd ρ₁ N K k x η M₀ E₁ u ∂(goeCondBlockMeasure ha hN y₀)
  have hCanc_bd : |C_anc| ≤ B_res := by
    dsimp only [C_anc]
    calc |∫ u, blockResProd ρ₁ N K k x η M₀ E₁ u ∂(goeCondBlockMeasure ha hN y₀)|
        ≤ ∫ u, |blockResProd ρ₁ N K k x η M₀ E₁ u|
            ∂(goeCondBlockMeasure ha hN y₀) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _u, B_res ∂(goeCondBlockMeasure ha hN y₀) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun u ↦ ?_)
          exact abs_blockResProd_le hρ1_nn hη.le hM₀ N K k x E₁ u
      _ = B_res := by simp
  let ch_big : Set (Fin L → ℝ) :=
    blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL))
  let rig_big : Set (Fin L → ℝ) :=
    {w : Fin L → ℝ | ∀ i : Fin L,
      |w i - classicalIncLoc N ⟨A + i.val, by omega⟩| ≤
        3 * bulkRigidityScale N (κ' / 2) (τ / 2)}
  have hch_ae : ∀ᵐ w ∂σ_big, w ∈ ch_big := by
    rw [ae_iff]
    change σ_big ch_bigᶜ = 0
    dsimp only [σ_big, ch_big]
    rw [goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hch : MeasurableSet
        (blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL))) :=
      (isOpen_blockChamber L _ _).measurableSet
    rw [withDensity_apply _ hch.compl, Measure.restrict_restrict hch.compl, compl_inter_self,
      Measure.restrict_empty]
    simp
  have hrig_meas : MeasurableSet rig_big := by
    have heq : rig_big = ⋂ i : Fin L, {w : Fin L → ℝ |
        |w i - classicalIncLoc N ⟨A + i.val, by omega⟩| ≤
          3 * bulkRigidityScale N (κ' / 2) (τ / 2)} := by ext w; simp [rig_big]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply i).sub_const _)) measurable_const
  have hrig_compl : σ_big.real rig_bigᶜ ≤ (N : ℝ) ^ (-(95 : ℝ)) := by
    have hAL_hi' : (A : ℝ) + (L : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
      simpa [Nat.cast_add] using hAL_hi
    have hr := hN_rig N A L hA hNL (le_trans (le_max_left _ _) hN_mem)
      hA_lo hAL_hi' hL_ub z_big hz_rig
    have hcompl : rig_bigᶜ = {w : Fin L → ℝ | ∃ i : Fin L,
        3 * bulkRigidityScale N (κ' / 2) (τ / 2) <
          |w i - classicalIncLoc N (blockIdx (le_of_lt hNL) i)|} := by
      ext w; simp [rig_big, blockIdx_def]
    rw [hcompl]; exact hr
  let B_loc : ℝ := C_far * (N : ℝ) ^ (-(26 / 25 : ℝ) + 6 * τ)
  have hBloc_nn : 0 ≤ B_loc := by dsimp only [B_loc]; positivity
  have hBloc_le : B_loc ≤ C_E_cmp * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    have h1 := hN_Bloc N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN_mem))))))
    have hpow : (N : ℝ) ^ (-(26 / 25 : ℝ) + 6 * τ) =
        (N : ℝ) ^ (-(1 / 25 : ℝ) + 2 * τ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc B_loc =
          (C_far * (N : ℝ) ^ (-(1 / 25 : ℝ) + 2 * τ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          dsimp only [B_loc]; rw [hpow]; ring
      _ ≤ C_E_cmp * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by gcongr
  have hgood_bd : ∀ w ∈ ch_big ∩ rig_big, |H (proj w) - C_anc| ≤ ε / 2 := fun w hw ↦ by
    let y_eff := subExtMerge hL_sub hNL z_big (proj w)
    have hy_eff_rig : y_eff ∈ extRigidEvent N (A + off) K τ :=
      subExtMerge_mem_extRigidEvent_of_rig hA hNL hL_sub htol hw.1 hw.2
    have hy_eff_loc : ∀ r : BlockExt N (A + off) K, A ≤ r.1.val → r.1.val < A + L →
        |y_eff r - classicalIncLoc N r.1| ≤ 3 * bulkRigidityScale N (κ' / 2) (τ / 2) := by
      intro r hr1 hr2
      dsimp only [y_eff, proj]
      rw [subExtMerge_def]
      simp only [hr1, hr2, and_self, ↓reduceDIte]
      have h_eq : (⟨A + (r.1.val - A), by omega⟩ : Fin N) = r.1 := by ext; dsimp; omega
      have h1 := hw.2 ⟨r.1.val - A, by omega⟩
      rwa [h_eq] at h1
    have hfar_w : ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ E' ∈ Icc (E₁ - C_E_cmp * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
                   (E₁ + C_E_cmp * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)),
          |farPhiInd ha hN ((N : ℝ) ^ (-(24 / 25 : ℝ))) y_eff y₀ s E'| ≤ B_loc := by
      intro s hs E' hE'
      have hE'max : E' ∈ Icc (E₁ - C_E_max * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
                             (E₁ + C_E_max * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by
        have hle : C_E_cmp * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
            C_E_max * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)
        exact ⟨by linarith [hE'.1], by linarith [hE'.2]⟩
      have hE1max : |E₁ - E| ≤ C_E_max * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
        hE1_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _))
      exact hfar N A L off K hA hNL hoff1 hL_sub
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hN_mem))))
        ha_lo haK_hi hL_ub hLK hE1max hsep hy_eff_rig hy_eff_loc s hs E' hE'max
    have ha_lo' : κ' * (N : ℝ) ≤ ((A + off : ℕ) : ℝ) + 1 := by
      simpa [Nat.cast_add] using ha_lo
    obtain ⟨E₂, hE2_bd, hcmp_w⟩ :=
      hcmp hE1_mem N (A + off) K ha hN
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem)))
        ha_lo' haK_hi hK_lo hK_ub hsep x hx hy_eff_rig hy0_rig B_loc hBloc_nn hBloc_le hfar_w
    have hE2_lip :
        |∫ u, blockResProd ρ₁ N K k x η M₀ E₂ u ∂(goeCondBlockMeasure ha hN y₀) -
          C_anc| ≤ C_sharp * (N : ℝ) * B_loc := by
      dsimp only [C_anc]
      have hInt : ∀ E',
          Integrable (fun u ↦ blockResProd ρ₁ N K k x η M₀ E' u)
            (goeCondBlockMeasure ha hN y₀) := fun E' ↦
        Integrable.of_bound
          (Measurable.aestronglyMeasurable
            (((continuous_blockResProd ρ₁ N K k x hη.ne' hM₀.ne').comp
              (continuous_const.prodMk continuous_id)).measurable))
          B_res (ae_of_all _ fun u ↦ by
            simpa [Real.norm_eq_abs] using abs_blockResProd_le hρ1_nn hη.le hM₀ N K k x E' u)
      rw [← integral_sub (hInt E₂) (hInt E₁)]
      calc |∫ u, (blockResProd ρ₁ N K k x η M₀ E₂ u -
              blockResProd ρ₁ N K k x η M₀ E₁ u) ∂(goeCondBlockMeasure ha hN y₀)|
          ≤ ∫ u, |blockResProd ρ₁ N K k x η M₀ E₂ u -
              blockResProd ρ₁ N K k x η M₀ E₁ u| ∂(goeCondBlockMeasure ha hN y₀) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _u, C_sharp * (N : ℝ) * B_loc ∂(goeCondBlockMeasure ha hN y₀) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun u ↦ ?_)
            have hsh := abs_blockResProd_sub_energy_sharp_le hρ1_nn hη hM₀ N K k x u E₂ E₁
            have h1 :
                (k : ℝ) * ((4 / 3 : ℝ) * M₀) ^ (k - 1) *
                  (2 * M₀ * (N : ℝ) * ρ₁ / η) ≤
                  C_sharp * (N : ℝ) := by
              dsimp only [C_sharp]
              have hρ_bd : 2 * M₀ * (N : ℝ) * ρ₁ / η ≤ 2 * M₀ / η * (N : ℝ) := by
                calc 2 * M₀ * (N : ℝ) * ρ₁ / η
                    = (2 * M₀ / η * (N : ℝ)) * ρ₁ := by ring
                  _ ≤ (2 * M₀ / η * (N : ℝ)) * 1 := by gcongr
                  _ = 2 * M₀ / η * (N : ℝ) := mul_one _
              calc (k : ℝ) * ((4 / 3 : ℝ) * M₀) ^ (k - 1) *
                      (2 * M₀ * (N : ℝ) * ρ₁ / η)
                  ≤ (k : ℝ) * ((4 / 3 : ℝ) * M₀) ^ (k - 1) *
                      (2 * M₀ / η * (N : ℝ)) := by gcongr
                _ = ((k : ℝ) * ((4 / 3 : ℝ) * M₀) ^ (k - 1) * (2 * M₀ / η)) *
                      (N : ℝ) := by ring
            exact hsh.trans (mul_le_mul h1 hE2_bd (abs_nonneg _) (by positivity))
        _ = C_sharp * (N : ℝ) * B_loc := by simp
    have hpow_sh : C_sharp * (N : ℝ) * B_loc ≤ ε / 4 := by
      have h1 := hN_e2 N ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        hN_mem))))))))
      have hpow : (N : ℝ) * (N : ℝ) ^ (-(26 / 25 : ℝ) + 6 * τ) =
          (N : ℝ) ^ (-(1 / 25 : ℝ) + 6 * τ) := by
        rw [mul_comm (N : ℝ), ← Real.rpow_add_one hN_pos.ne']; congr 1; ring
      calc C_sharp * (N : ℝ) * B_loc
          = (C_sharp * C_far) * ((N : ℝ) * (N : ℝ) ^ (-(26 / 25 : ℝ) + 6 * τ)) := by
            dsimp only [B_loc]; ring
        _ = (C_sharp * C_far) * (N : ℝ) ^ (-(1 / 25 : ℝ) + 6 * τ) := by rw [hpow]
        _ ≤ (C_sharp * C_far + 1) * (N : ℝ) ^ (-(1 / 25 : ℝ) + 6 * τ) := by
            gcongr; linarith
        _ ≤ ε / 4 := h1
    have hcmp_bd : C_cmp * (N : ℝ) ^ (-(1 / 35 : ℝ)) ≤ ε / 4 :=
      hN_e1 N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hN_mem)))))))
    have htri := abs_sub_le (H (proj w))
      (∫ u, blockResProd ρ₁ N K k x η M₀ E₂ u ∂(goeCondBlockMeasure ha hN y₀)) C_anc
    change |H (proj w) - C_anc| ≤ ε / 2
    linarith [htri, hcmp_w, hcmp_bd, hE2_lip, hpow_sh]
  have hae_bd : ∀ᵐ w ∂σ_big,
      |H (proj w) - C_anc| ≤ ε / 2 + rig_bigᶜ.indicator (fun _ ↦ 2 * B_res) w := by
    refine hch_ae.mono fun w hw_ch ↦ ?_
    by_cases hw_rig : w ∈ rig_big
    · rw [Set.indicator_of_notMem (notMem_compl_iff.mpr hw_rig), add_zero]
      exact hgood_bd w ⟨hw_ch, hw_rig⟩
    · rw [Set.indicator_of_mem (mem_compl hw_rig)]
      let y_eff := subExtMerge hL_sub hNL z_big (proj w)
      have hy_eff_ch : y_eff ∈ extWeylChamber N (A + off) K :=
        subExtMerge_mem_extWeylChamber_of_blockChamber hA hNL hL_sub hz_ch hw_ch
      have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y_eff) :=
        isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff_ch
      have hH_bd : |H (proj w)| ≤ B_res := by
        dsimp only [H]
        calc |∫ u, blockResProd ρ₁ N K k x η M₀ E₁ u ∂(goeCondBlockMeasure ha hN y_eff)|
            ≤ ∫ u, |blockResProd ρ₁ N K k x η M₀ E₁ u|
                ∂(goeCondBlockMeasure ha hN y_eff) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _u, B_res ∂(goeCondBlockMeasure ha hN y_eff) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun u ↦ ?_)
              exact abs_blockResProd_le hρ1_nn hη.le hM₀ N K k x E₁ u
          _ = B_res := by simp
      have hsub := abs_sub_le (H (proj w)) 0 C_anc
      rw [sub_zero, zero_sub, abs_neg] at hsub
      linarith [hsub, hH_bd, hCanc_bd]
  have hind_int :
      Integrable (fun w ↦ ε / 2 + rig_bigᶜ.indicator (fun _ ↦ 2 * B_res) w) σ_big :=
    (integrable_const _).add ((integrable_const (2 * B_res)).indicator hrig_meas.compl)
  calc |∫ w, G w ∂σ_big - C_anc|
      = |∫ w, (H (proj w) - C_anc) ∂σ_big| := by
        rw [hdis', hmap_eq]
        rw [show (∫ w, H (proj w) ∂σ_big) - C_anc =
            (∫ w, H (proj w) ∂σ_big) - ∫ _w, C_anc ∂σ_big by simp,
          ← integral_sub hHp_int (integrable_const C_anc)]
    _ ≤ ∫ w, |H (proj w) - C_anc| ∂σ_big := abs_integral_le_integral_abs
    _ ≤ ∫ w, (ε / 2 + rig_bigᶜ.indicator (fun _ ↦ 2 * B_res) w) ∂σ_big :=
        integral_mono_ae (hHp_int.sub (integrable_const C_anc)).abs hind_int hae_bd
    _ = ε / 2 + 2 * B_res * σ_big.real rig_bigᶜ := by
        rw [integral_add (integrable_const _)
            ((integrable_const (2 * B_res)).indicator hrig_meas.compl),
          integral_const, smul_eq_mul, probReal_univ, one_mul,
          integral_indicator hrig_meas.compl, setIntegral_const, smul_eq_mul,
          Measure.real_def, mul_comm (2 * B_res)]
    _ ≤ ε / 2 + 2 * B_res * (N : ℝ) ^ (-(95 : ℝ)) := by gcongr
    _ ≤ ε / 2 + ε / 2 := by
        have h3 := hN_e3 N ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          hN_mem))))))))
        linarith
    _ = ε := add_halves ε

/-! ### 2. Same-superblock subblock index shift -/

private lemma card_subblock_diff_le (off off' K L : ℕ) (hL_sub : off + K < L)
    (hL_sub' : off' + K < L) (hK1 : 1 ≤ K) :
    let S : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦
      off ≤ i.val ∧ i.val < off + K ∧ K ≤ 4 * (i.val - off) ∧ 4 * (i.val - off) ≤ 3 * K
    let S' : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦
      off' ≤ i.val ∧ i.val < off' + K ∧
        K ≤ 4 * (i.val - off') ∧ 4 * (i.val - off') ≤ 3 * K
    let m_abs : ℕ := ((off' : ℤ) - (off : ℤ)).natAbs
    ((S \ S').card : ℝ) ≤ 2 * (m_abs : ℝ) + 8 ∧
    ((S' \ S).card : ℝ) ≤ 2 * (m_abs : ℝ) + 8 := by
  intro S S' m_abs
  have haux : ∀ (o o' : ℕ) (ho : o + K < L) (ho' : o' + K < L),
      let T : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦
        o ≤ i.val ∧ i.val < o + K ∧ K ≤ 4 * (i.val - o) ∧ 4 * (i.val - o) ≤ 3 * K
      let T' : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦
        o' ≤ i.val ∧ i.val < o' + K ∧ K ≤ 4 * (i.val - o') ∧ 4 * (i.val - o') ≤ 3 * K
      let d : ℕ := ((o' : ℤ) - (o : ℤ)).natAbs
      ((T \ T').card : ℝ) ≤ 2 * (d : ℝ) + 8 := by
    intro o o' ho ho' T T' d
    let I1 : Finset ℕ := Finset.Ico (o + K / 4) (o + K / 4 + d + 3)
    let I2 : Finset ℕ := Finset.Ico (o + (3 * K) / 4 - d - 2) (o + (3 * K) / 4 + 3)
    have hsub : (T \ T').image Fin.val ⊆ I1 ∪ I2 := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
      rcases hi with ⟨⟨_, hoi, hiK, hKlo, hKhi⟩, hnot⟩
      have hnot' : ¬(o' ≤ i.val ∧ i.val < o' + K ∧ K ≤ 4 * (i.val - o') ∧
          4 * (i.val - o') ≤ 3 * K) := fun h ↦ hnot ⟨Finset.mem_univ _, h⟩
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
      by_cases hlow : 4 * (i.val - o) < K + 4 * d + 8
      · left; omega
      · by_cases hhigh : 3 * K < 4 * (i.val - o) + 4 * d + 8
        · right; omega
        · exfalso; apply hnot'; omega
    have hcard : (T \ T').card ≤ I1.card + I2.card := by
      calc (T \ T').card
          = ((T \ T').image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (I1 ∪ I2).card := Finset.card_le_card hsub
        _ ≤ I1.card + I2.card := Finset.card_union_le _ _
    have hI1 : I1.card ≤ d + 3 := by dsimp only [I1]; rw [Nat.card_Ico]; omega
    have hI2 : I2.card ≤ d + 5 := by dsimp only [I2]; rw [Nat.card_Ico]; omega
    have hnat : (T \ T').card ≤ 2 * d + 8 := by omega
    exact_mod_cast hnat
  have h1 := haux off off' hL_sub hL_sub'
  have h2 := haux off' off hL_sub' hL_sub
  have hd : ((off : ℤ) - (off' : ℤ)).natAbs = m_abs := by
    dsimp only [m_abs]; omega
  rw [hd] at h2
  exact ⟨h1, h2⟩

private lemma goeCond_subblock_good_bd {N A L off off' K k : ℕ}
    (hNL : A + L < N) (hL_sub : off + K < L) (hL_sub' : off' + K < L)
    (hN1 : 1 ≤ N) (hK32 : 32 ≤ K) (hK1 : 1 ≤ K)
    {κ' τ C_m C_mid R η M₀ E₁ ρ_min ε : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hCm : 0 ≤ C_m)
    (_hCmid : 0 ≤ C_mid) (hη : 0 < η) (hM₀ : 0 < M₀)
    (hρmin_pos : 0 < ρ_min) (hK_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ))
    (hm_bd : |(((off' : ℤ) - (off : ℤ) : ℤ) : ℝ)| ≤ C_m * (N : ℝ) ^ (4 * τ))
    (hm_le_K16 : ((off' : ℤ) - (off : ℤ)).natAbs ≤ K / 16)
    (hmid_bd : |E₁ - classicalIncLoc N ⟨A + off + K / 2, by omega⟩| ≤
      C_mid * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
    (hρ1_lo : ρ_min ≤ stdSemicircleDensity E₁)
    (hN_err : (120 * (κ' / 4) ^ (-(1 / 3 : ℝ)) + C_mid + 1) *
      (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) ≤ 1 / 40)
    (hN_R : (16 * R + 1) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ρ_min)
    (hN_e1 : ((k : ℝ) * ((4 / 3 : ℝ) * M₀) ^ (k - 1) *
      ((4 * C_m + 16) * (η / (((1 / 16 : ℝ) * ρ_min) ^ 2))) + 1) *
      (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ) ≤ ε / 2)
    (x : Fin k → ℝ) (hx : ∀ r, |x r| ≤ R) (w : Fin L → ℝ)
    (hw : ∀ i : Fin L, |w i - classicalIncLoc N ⟨A + i.val, by omega⟩| ≤
      3 * bulkRigidityScale N (κ' / 2) (τ / 2)) :
    |blockResProd (stdSemicircleDensity E₁) N K k x η M₀ E₁
        (fun j : Fin K ↦ w ⟨off + j.val, by omega⟩) -
      blockResProd (stdSemicircleDensity E₁) N K k x η M₀ E₁
        (fun j : Fin K ↦ w ⟨off' + j.val, by omega⟩)| ≤ ε / 2 := by
  let ρ₁ := stdSemicircleDensity E₁
  have hρ1_nn : 0 ≤ ρ₁ := stdSemicircleDensity_nonneg_sbc E₁
  have hρ1_le : ρ₁ ≤ 1 := stdSemicircleDensity_le_one_sbc E₁
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let C_rig : ℝ := 120 * (κ' / 4) ^ (-(1 / 3 : ℝ))
  have hκ'_pos : 0 < κ' := hκ'.1
  have hCrig_pos : 0 < C_rig := by dsimp only [C_rig]; positivity
  let C_sh : ℝ := (k : ℝ) * ((4 / 3 : ℝ) * M₀) ^ (k - 1) *
    ((4 * C_m + 16) * (η / (((1 / 16 : ℝ) * ρ_min) ^ 2)))
  have hCsh_nn : 0 ≤ C_sh := by dsimp only [C_sh]; positivity
  let m_abs : ℕ := ((off' : ℤ) - (off : ℤ)).natAbs
  have hm_abs_le : (m_abs : ℝ) ≤ C_m * (N : ℝ) ^ (4 * τ) := by
    have heq : (m_abs : ℝ) = |(((off' : ℤ) - (off : ℤ) : ℤ) : ℝ)| := by
      dsimp only [m_abs]; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rwa [heq]
  let S : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦
    off ≤ i.val ∧ i.val < off + K ∧ K ≤ 4 * (i.val - off) ∧ 4 * (i.val - off) ≤ 3 * K
  let S' : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦
    off' ≤ i.val ∧ i.val < off' + K ∧
      K ≤ 4 * (i.val - off') ∧ 4 * (i.val - off') ≤ 3 * K
  have hcard := card_subblock_diff_le off off' K L hL_sub hL_sub' hK1
  have him_sum_eq : ∀ (o : ℕ) (ho : o + K < L) (T : Finset (Fin L))
      (hT : T = Finset.univ.filter fun i : Fin L ↦
        o ≤ i.val ∧ i.val < o + K ∧ K ≤ 4 * (i.val - o) ∧ 4 * (i.val - o) ≤ 3 * K)
      (x_val : ℝ),
      imResBlk ρ₁ N K x_val η E₁ (fun j : Fin K ↦ w ⟨o + j.val, by omega⟩) =
        ∑ i ∈ T, lorentzTerm ρ₁ N x_val η E₁ (w i) := by
    intro o ho T hT x_val
    rw [imResBlk_def]
    refine Finset.sum_bij (fun j _ ↦ ⟨o + j.val, by omega⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [hT, Finset.mem_filter]; rw [blkInSet_def, Finset.mem_filter] at hj
      refine ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, ?_, ?_⟩
      · dsimp; have : o + j.val - o = j.val := by omega
        rw [this]; exact hj.2.1
      · dsimp; have : o + j.val - o = j.val := by omega
        rw [this]; exact hj.2.2
    · intro j₁ _ j₂ _ heq
      ext
      have : (⟨o + j₁.val, by omega⟩ : Fin L).val =
          (⟨o + j₂.val, by omega⟩ : Fin L).val := congrArg Fin.val heq
      dsimp at this; omega
    · intro i hi
      rw [hT, Finset.mem_filter] at hi
      refine ⟨⟨i.val - o, by omega⟩, ?_, ?_⟩
      · rw [blkInSet_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi.2.2.2.1, hi.2.2.2.2⟩
      · ext; dsimp; omega
  let C_lor : ℝ := η / (((1 / 16 : ℝ) * ρ_min) ^ 2)
  have hpt_lor : ∀ i ∈ (S \ S') ∪ (S' \ S), ∀ r : Fin k,
      lorentzTerm ρ₁ N (x r) η E₁ (w i) ≤ C_lor * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro i hi r
    have hdist_nat : K / 8 ≤ ((i.val : ℤ) - (off + K / 2 : ℤ)).natAbs := by
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hi
      rcases hi with ⟨hiS, hiS'⟩ | ⟨hiS', hiS⟩
      · rw [Finset.mem_filter] at hiS hiS'
        have hnot : ¬(off' ≤ i.val ∧ i.val < off' + K ∧ K ≤ 4 * (i.val - off') ∧
            4 * (i.val - off') ≤ 3 * K) := fun h ↦ hiS' ⟨Finset.mem_univ _, h⟩
        rcases hiS with ⟨_, h1, h2, h3, h4⟩
        by_cases hlow : 4 * (i.val - off) < K + 4 * ((off' : ℤ) - (off : ℤ)).natAbs + 8
        · omega
        · by_cases hhigh : 3 * K < 4 * (i.val - off) + 4 * ((off' : ℤ) - (off : ℤ)).natAbs + 8
          · omega
          · exfalso; apply hnot; omega
      · rw [Finset.mem_filter] at hiS' hiS
        have hnot : ¬(off ≤ i.val ∧ i.val < off + K ∧ K ≤ 4 * (i.val - off) ∧
            4 * (i.val - off) ≤ 3 * K) := fun h ↦ hiS ⟨Finset.mem_univ _, h⟩
        rcases hiS' with ⟨_, h1, h2, h3, h4⟩; omega
    let idx_i : Fin N := ⟨A + i.val, by omega⟩
    let idx_m : Fin N := ⟨A + off + K / 2, by omega⟩
    have hloc_sep : (3 / 20 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        |classicalIncLoc N idx_i - classicalIncLoc N idx_m| := by
      have hnat_eq : ((i.val : ℤ) - (off + K / 2 : ℤ)).natAbs =
          if idx_i ≤ idx_m then idx_m.val - idx_i.val else idx_i.val - idx_m.val := by
        dsimp only [idx_i, idx_m]
        split_ifs with hle
        · have : A + i.val ≤ A + off + K / 2 := hle; omega
        · have : A + off + K / 2 < A + i.val := by exact_mod_cast (not_le.mp hle)
          omega
      have hsp_lb : Real.pi * ((K : ℝ) / 10 / (N : ℝ)) ≤
          |classicalIncLoc N idx_i - classicalIncLoc N idx_m| := by
        have hK10_nat : (K : ℝ) / 10 ≤ ((K / 8 : ℕ) : ℝ) := by
          have : K ≤ 10 * (K / 8) := by omega
          have hreal : (K : ℝ) ≤ 10 * ((K / 8 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hdist_r : (K : ℝ) / 10 ≤
            (if idx_i ≤ idx_m then ((idx_m.val - idx_i.val : ℕ) : ℝ)
             else ((idx_i.val - idx_m.val : ℕ) : ℝ)) := by
          have hcast :
              ((K / 8 : ℕ) : ℝ) ≤ (((i.val : ℤ) - (off + K / 2 : ℤ)).natAbs : ℝ) := by
            exact_mod_cast hdist_nat
          rw [hnat_eq] at hcast; split_ifs at hcast ⊢ <;> linarith
        by_cases hle : idx_i ≤ idx_m
        · have hsp := classicalIncLoc_sub_ge_real hle
          rw [abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
          have hsub : ((idx_m.val - idx_i.val : ℕ) : ℝ) =
              (idx_m.val : ℝ) - (idx_i.val : ℝ) := Nat.cast_sub (Fin.le_def.mp hle)
          calc Real.pi * ((K : ℝ) / 10 / (N : ℝ))
              ≤ Real.pi * (((idx_m.val : ℝ) - (idx_i.val : ℝ)) / (N : ℝ)) := by
                gcongr; rw [← hsub]; simp only [hle, ↓reduceIte] at hdist_r; exact hdist_r
            _ ≤ classicalIncLoc N idx_m - classicalIncLoc N idx_i := hsp
        · have hgt : idx_m ≤ idx_i := le_of_not_ge hle
          have hsp := classicalIncLoc_sub_ge_real hgt
          rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hgt))]
          have hsub : ((idx_i.val - idx_m.val : ℕ) : ℝ) =
              (idx_i.val : ℝ) - (idx_m.val : ℝ) := Nat.cast_sub (Fin.le_def.mp hgt)
          calc Real.pi * ((K : ℝ) / 10 / (N : ℝ))
              ≤ Real.pi * (((idx_i.val : ℝ) - (idx_m.val : ℝ)) / (N : ℝ)) := by
                gcongr; rw [← hsub]; simp only [hle, ↓reduceIte] at hdist_r; exact hdist_r
            _ ≤ classicalIncLoc N idx_i - classicalIncLoc N idx_m := hsp
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hrel : (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) := by
        symm
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; norm_num
      calc (3 / 20 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
          = 3 * (((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 10 / (N : ℝ)) := by rw [hrel]; ring
        _ ≤ Real.pi * ((K : ℝ) / 10 / (N : ℝ)) := by gcongr
        _ ≤ |classicalIncLoc N idx_i - classicalIncLoc N idx_m| := hsp_lb
    have hw_err :
        |w i - classicalIncLoc N idx_i| ≤ C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      have h1 := hw i; rw [bulkRigidityScale_def] at h1
      have hpow_le :
          (N : ℝ) ^ (-(1 : ℝ) + 4 * (τ / 2)) ≤ (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)
      have h2 : (κ' / 2) / 2 = κ' / 4 := by ring
      rw [h2] at h1
      calc |w i - classicalIncLoc N idx_i|
          ≤ 3 * (40 * (κ' / 4) ^ (-(1 / 3 : ℝ)) *
              (N : ℝ) ^ (-(1 : ℝ) + 4 * (τ / 2))) := h1
        _ = C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * (τ / 2)) := by dsimp only [C_rig]; ring
        _ ≤ C_rig * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
            mul_le_mul_of_nonneg_left hpow_le hCrig_pos.le
    have herr_tot : (C_rig + C_mid) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
        (1 / 40 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
          (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hNr : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := Real.rpow_nonneg hN_pos.le _
      have hN34 : (0 : ℝ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hN_pos.le _
      calc (C_rig + C_mid) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
          ≤ (C_rig + C_mid + 1) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
            mul_le_mul_of_nonneg_right (by linarith) hNr
        _ = ((C_rig + C_mid + 1) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ)) *
              (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hpow]; ring
        _ ≤ (1 / 40 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_err hN34
    have hwi_E1 : (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |w i - E₁| := by
      have htri := abs_sub_le (classicalIncLoc N idx_i) (w i) (classicalIncLoc N idx_m)
      have htri2 := abs_sub_le (w i) E₁ (classicalIncLoc N idx_m)
      rw [abs_sub_comm (classicalIncLoc N idx_i) (w i)] at htri
      have hcomb : |classicalIncLoc N idx_i - classicalIncLoc N idx_m| ≤
          |w i - classicalIncLoc N idx_i| + |w i - E₁| + |E₁ - classicalIncLoc N idx_m| := by
        linarith
      have hge : (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          (3 / 20 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) -
            (1 / 40 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hN_pos.le _
        linarith
      have herr_sum : |w i - classicalIncLoc N idx_i| + |E₁ - classicalIncLoc N idx_m| ≤
          (C_rig + C_mid) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by linarith [hmid_bd, hw_err]
      linarith
    have hden_d : (1 / 16 : ℝ) * ρ_min * (N : ℝ) ^ (1 / 4 : ℝ) ≤
        |x r - (N : ℝ) * ρ₁ * (w i - E₁)| := by
      have hR_bd : R ≤ (1 / 16 : ℝ) * ρ_min * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hpos : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
        have h1 := hN_R; rw [Real.rpow_neg hN_pos.le, mul_inv_le_iff₀ hpos] at h1
        linarith
      have hNρ_lb : (1 / 8 : ℝ) * ρ_min * (N : ℝ) ^ (1 / 4 : ℝ) ≤
          |(N : ℝ) * ρ₁ * (w i - E₁)| := by
        have hpow : (N : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [mul_comm, ← Real.rpow_add_one hN_pos.ne']; ring_nf
        rw [abs_mul, abs_mul, abs_of_nonneg hN_pos.le, abs_of_nonneg hρ1_nn]
        calc (1 / 8 : ℝ) * ρ_min * (N : ℝ) ^ (1 / 4 : ℝ)
            = (N : ℝ) * ρ_min * ((1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
              rw [← hpow]; ring
          _ ≤ (N : ℝ) * ρ₁ * |w i - E₁| := by gcongr
      have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * ρ₁ * (w i - E₁)) (x r)
      rw [abs_sub_comm] at htri; have hx_bd : |x r| ≤ R := hx r; linarith
    rw [lorentzTerm_def]
    have hden_lb : (((1 / 16 : ℝ) * ρ_min) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤
        (x r - (N : ℝ) * ρ₁ * (w i - E₁)) ^ 2 + η ^ 2 := by
      have hsq : (((1 / 16 : ℝ) * ρ_min) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ)) =
          ((1 / 16 : ℝ) * ρ_min * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        have hpow : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
          congr 1; norm_num
        calc (((1 / 16 : ℝ) * ρ_min) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ))
            = ((1 / 16 : ℝ) * ρ_min) ^ 2 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by
              rw [hpow]
          _ = ((1 / 16 : ℝ) * ρ_min * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by rw [← mul_pow]
      have hsq_le : ((1 / 16 : ℝ) * ρ_min * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤
          (x r - (N : ℝ) * ρ₁ * (w i - E₁)) ^ 2 := by
        rw [← sq_abs (x r - (N : ℝ) * ρ₁ * (w i - E₁))]
        exact sq_le_sq' (by
          have hnn : 0 ≤ (1 / 16 : ℝ) * ρ_min * (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
          linarith) hden_d
      linarith [sq_nonneg η]
    have hden_pos : 0 < ((1 / 16 : ℝ) * ρ_min) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
    calc ρ₁ * η / ((x r - (N : ℝ) * ρ₁ * (w i - E₁)) ^ 2 + η ^ 2)
        ≤ (1 * η) / (((1 / 16 : ℝ) * ρ_min) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hρ1_le hη.le) hden_pos hden_lb
      _ = C_lor * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [C_lor]; rw [one_mul, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hN_pos.le]
          ring
  let u1 : Fin K → ℝ := fun j ↦ w ⟨off + j.val, by omega⟩
  let u2 : Fin K → ℝ := fun j ↦ w ⟨off' + j.val, by omega⟩
  have him_diff : ∀ r : Fin k,
      |imResBlk ρ₁ N K (x r) η E₁ u1 - imResBlk ρ₁ N K (x r) η E₁ u2| ≤
        ((4 * C_m + 16) * C_lor) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ) := fun r ↦ by
    rw [him_sum_eq off hL_sub S rfl (x r), him_sum_eq off' hL_sub' S' rfl (x r)]
    have hsplit : ∑ i ∈ S, lorentzTerm ρ₁ N (x r) η E₁ (w i) -
        ∑ i ∈ S', lorentzTerm ρ₁ N (x r) η E₁ (w i) =
        ∑ i ∈ S \ S', lorentzTerm ρ₁ N (x r) η E₁ (w i) -
        ∑ i ∈ S' \ S, lorentzTerm ρ₁ N (x r) η E₁ (w i) := by
      have hS := Finset.sum_sdiff (Finset.inter_subset_left : S ∩ S' ⊆ S)
        (f := fun i ↦ lorentzTerm ρ₁ N (x r) η E₁ (w i))
      have hS' := Finset.sum_sdiff (Finset.inter_subset_right : S ∩ S' ⊆ S')
        (f := fun i ↦ lorentzTerm ρ₁ N (x r) η E₁ (w i))
      have hs1 : S \ (S ∩ S') = S \ S' := by ext i; simp
      have hs2 : S' \ (S ∩ S') = S' \ S := by ext i; simp
      rw [hs1] at hS; rw [hs2] at hS'; linarith
    rw [hsplit]
    have hnn : ∀ i : Fin L, 0 ≤ lorentzTerm ρ₁ N (x r) η E₁ (w i) := fun i ↦
      lorentzTerm_nonneg hρ1_nn hη.le N (x r) E₁ (w i)
    have htri : |∑ i ∈ S \ S', lorentzTerm ρ₁ N (x r) η E₁ (w i) -
          ∑ i ∈ S' \ S, lorentzTerm ρ₁ N (x r) η E₁ (w i)| ≤
        ∑ i ∈ S \ S', lorentzTerm ρ₁ N (x r) η E₁ (w i) +
        ∑ i ∈ S' \ S, lorentzTerm ρ₁ N (x r) η E₁ (w i) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i),
        abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i)]
    have h1_sum : ∑ i ∈ S \ S', lorentzTerm ρ₁ N (x r) η E₁ (w i) ≤
        ((S \ S').card : ℝ) * (C_lor * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
      calc ∑ i ∈ S \ S', lorentzTerm ρ₁ N (x r) η E₁ (w i)
          ≤ ∑ _i ∈ S \ S', (C_lor * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun i hi ↦ hpt_lor i (Finset.mem_union_left _ hi) r
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2_sum : ∑ i ∈ S' \ S, lorentzTerm ρ₁ N (x r) η E₁ (w i) ≤
        ((S' \ S).card : ℝ) * (C_lor * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
      calc ∑ i ∈ S' \ S, lorentzTerm ρ₁ N (x r) η E₁ (w i)
          ≤ ∑ _i ∈ S' \ S, (C_lor * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun i hi ↦ hpt_lor i (Finset.mem_union_right _ hi) r
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_tot : ((S \ S').card : ℝ) + ((S' \ S).card : ℝ) ≤
        (4 * C_m + 16) * (N : ℝ) ^ (4 * τ) := by
      have hcard1 : ((S \ S').card : ℝ) ≤ 2 * (m_abs : ℝ) + 8 := by
        dsimp only [S, S', m_abs]; exact hcard.1
      have hcard2 : ((S' \ S).card : ℝ) ≤ 2 * (m_abs : ℝ) + 8 := by
        dsimp only [S, S', m_abs]; exact hcard.2
      have h1_pow : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) := Real.one_le_rpow h1_le_N (by positivity)
      calc ((S \ S').card : ℝ) + ((S' \ S).card : ℝ)
          ≤ (2 * (m_abs : ℝ) + 8) + (2 * (m_abs : ℝ) + 8) := add_le_add hcard1 hcard2
        _ = 4 * (m_abs : ℝ) + 16 := by ring
        _ ≤ 4 * (C_m * (N : ℝ) ^ (4 * τ)) + 16 * (N : ℝ) ^ (4 * τ) := by
            linarith [hm_abs_le, h1_pow]
        _ = (4 * C_m + 16) * (N : ℝ) ^ (4 * τ) := by ring
    have hpow : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) =
        (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc |∑ i ∈ S \ S', lorentzTerm ρ₁ N (x r) η E₁ (w i) -
            ∑ i ∈ S' \ S, lorentzTerm ρ₁ N (x r) η E₁ (w i)|
        ≤ (((S \ S').card : ℝ) + ((S' \ S).card : ℝ)) *
            (C_lor * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by linarith
      _ ≤ ((4 * C_m + 16) * (N : ℝ) ^ (4 * τ)) * (C_lor * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = ((4 * C_m + 16) * C_lor) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ) := by rw [← hpow]; ring
  have hprod_diff : |blockResProd ρ₁ N K k x η M₀ E₁ u1 -
        blockResProd ρ₁ N K k x η M₀ E₁ u2| ≤
      C_sh * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ) := by
    have hB_nn : 0 ≤ (4 / 3 : ℝ) * M₀ := by positivity
    rw [blockResProd_def, blockResProd_def]
    have hprod := abs_finsetProd_sub_le (Finset.univ : Finset (Fin k)) hB_nn
      (fun r _ ↦ ⟨smoothCap_nonneg hM₀ (imResBlk_nonneg hρ1_nn hη.le N K (x r) E₁ u1),
        smoothCap_le hM₀ _⟩)
      (fun r _ ↦ ⟨smoothCap_nonneg hM₀ (imResBlk_nonneg hρ1_nn hη.le N K (x r) E₁ u2),
        smoothCap_le hM₀ _⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    have hsum : ∑ r : Fin k, |smoothCap M₀ (imResBlk ρ₁ N K (x r) η E₁ u1) -
          smoothCap M₀ (imResBlk ρ₁ N K (x r) η E₁ u2)| ≤
        (k : ℝ) * (((4 * C_m + 16) * C_lor) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ)) := by
      calc ∑ r : Fin k, |smoothCap M₀ (imResBlk ρ₁ N K (x r) η E₁ u1) -
            smoothCap M₀ (imResBlk ρ₁ N K (x r) η E₁ u2)|
          ≤ ∑ r : Fin k, |imResBlk ρ₁ N K (x r) η E₁ u1 -
              imResBlk ρ₁ N K (x r) η E₁ u2| :=
            Finset.sum_le_sum fun r _ ↦ smoothCap_sub_le hM₀ _ _
        _ ≤ ∑ _r : Fin k, (((4 * C_m + 16) * C_lor) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ)) :=
            Finset.sum_le_sum fun r _ ↦ him_diff r
        _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc |∏ r : Fin k, smoothCap M₀ (imResBlk ρ₁ N K (x r) η E₁ u1) -
            ∏ r : Fin k, smoothCap M₀ (imResBlk ρ₁ N K (x r) η E₁ u2)|
        ≤ ((4 / 3 : ℝ) * M₀) ^ (k - 1) * ∑ r : Fin k,
            |smoothCap M₀ (imResBlk ρ₁ N K (x r) η E₁ u1) -
              smoothCap M₀ (imResBlk ρ₁ N K (x r) η E₁ u2)| := hprod
      _ ≤ ((4 / 3 : ℝ) * M₀) ^ (k - 1) *
            ((k : ℝ) * (((4 * C_m + 16) * C_lor) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ))) := by
          gcongr
      _ = C_sh * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ) := by dsimp only [C_sh, C_lor]; ring
  have h2 : C_sh * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ) ≤
      (C_sh + 1) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 4 * τ) := by gcongr; linarith
  exact hprod_diff.trans (h2.trans hN_e1)

lemma abs_goeCondBlock_superblock_shift_le {E κ' τ C_m C_E_tot C_mid R η M₀ ε : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hCm : 0 ≤ C_m) (hCE : 0 ≤ C_E_tot)
    (hCmid : 0 ≤ C_mid) {k : ℕ} (hk : 1 ≤ k) (hR : 0 < R) (hη : 0 < η) (hM₀ : 0 < M₀)
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N A L off off' K : ℕ) (hA : 1 ≤ A) (hNL : A + L < N)
        (hL_sub : off + K < L) (hL_sub' : off' + K < L),
        N₀ ≤ N →
        (κ' / 2) * (N : ℝ) ≤ (A : ℝ) + 1 →
        ((A + L : ℕ) : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (L : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (|(((off' : ℤ) - (off : ℤ) : ℤ) : ℝ)|) ≤ C_m * (N : ℝ) ^ (4 * τ) →
        ∀ {E₁ : ℝ}, |E₁ - E| ≤ C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
        |E₁ - classicalIncLoc N ⟨A + off + K / 2, by omega⟩| ≤
          C_mid * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        let z_big : BlockExt N A L → ℝ := fun r ↦ classicalIncLoc N r.1
        let subBlock : (Fin L → ℝ) → (Fin K → ℝ) :=
          fun w j ↦ w ⟨off + j.val, by omega⟩
        let subBlock' : (Fin L → ℝ) → (Fin K → ℝ) :=
          fun w j ↦ w ⟨off' + j.val, by omega⟩
        let ρ₁ := stdSemicircleDensity E₁
        |(∫ w, blockResProd ρ₁ N K k x η M₀ E₁ (subBlock w)
            ∂(goeCondBlockMeasure hA hNL z_big)) -
         (∫ w, blockResProd ρ₁ N K k x η M₀ E₁ (subBlock' w)
            ∂(goeCondBlockMeasure hA hNL z_big))| ≤ ε := by
  let c_E : ℝ := min (2 + E) (2 - E) / 2
  have hcE_pos : 0 < c_E := by
    dsimp only [c_E]; exact div_pos (lt_min (by linarith [hE.1]) (by linarith [hE.2])) zero_lt_two
  let ρ_min : ℝ := Real.sqrt (2 * c_E) / (2 * Real.pi)
  have hρmin_pos : 0 < ρ_min := by dsimp only [ρ_min]; positivity
  let B_res : ℝ := ((4 / 3 : ℝ) * M₀) ^ k
  have hBres_pos : 0 < B_res := by dsimp only [B_res]; positivity
  let C_rig : ℝ := 120 * (κ' / 4) ^ (-(1 / 3 : ℝ))
  let C_sh : ℝ := (k : ℝ) * ((4 / 3 : ℝ) * M₀) ^ (k - 1) *
    ((4 * C_m + 16) * (η / (((1 / 16 : ℝ) * ρ_min) ^ 2)))
  have hκ'2_mem : κ' / 2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩
  obtain ⟨N_rig, hN_rig⟩ := uniform_condBlock_rigidity hκ'2_mem (by positivity : 0 < τ / 2)
    (by linarith)
  obtain ⟨N_K32, _, hN_K32⟩ := exists_nat_rpow_neg_le_sbc (show 0 < (64 : ℝ) by norm_num)
    (α := -(1 / 4 : ℝ)) (by norm_num) (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨N_mK, _, hN_mK⟩ := exists_nat_rpow_neg_le_sbc (show 0 < 32 * C_m + 1 by positivity)
    (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨N_E1, _, hN_E1⟩ := exists_nat_rpow_neg_le_sbc (show 0 < C_E_tot + 1 by positivity)
    (α := -(1 : ℝ) + 4 * τ) (by linarith) hcE_pos
  obtain ⟨N_err, _, hN_err⟩ := exists_nat_rpow_neg_le_sbc
    (show 0 < C_rig + C_mid + 1 by have := hκ'.1; dsimp only [C_rig]; positivity)
    (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (show 0 < (1 / 40 : ℝ) by norm_num)
  obtain ⟨N_R, _, hN_R⟩ := exists_nat_rpow_neg_le_sbc (show 0 < 16 * R + 1 by positivity)
    (α := -(1 / 4 : ℝ)) (by norm_num) hρmin_pos
  obtain ⟨N_e1, _, hN_e1⟩ := exists_nat_rpow_neg_le_sbc
    (show 0 < C_sh + 1 by dsimp only [C_sh]; positivity)
    (α := -(1 / 2 : ℝ) + 4 * τ) (by linarith) (show 0 < ε / 2 by positivity)
  obtain ⟨N_e2, _, hN_e2⟩ := exists_nat_rpow_neg_le_sbc (show 0 < 2 * B_res by positivity)
    (α := -(95 : ℝ)) (by norm_num) (show 0 < ε / 2 by positivity)
  let N₀ : ℕ := max 16 (max N_rig (max N_K32 (max N_mK (max N_E1
    (max N_err (max N_R (max N_e1 N_e2)))))))
  refine ⟨N₀, le_max_left _ _, fun N A L off off' K hA hNL hL_sub hL_sub' hN_ge
      hA_lo hAL_hi hK_lo hL_ub hm_bd E₁ hE1_bd hmid_bd x hx ↦ ?_⟩
  intro z_big subBlock subBlock' ρ₁
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_mem : max N_rig (max N_K32 (max N_mK (max N_E1
      (max N_err (max N_R (max N_e1 N_e2)))))) ≤ N := (le_max_right _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hK32 : 32 ≤ K := by
    have h1 := hN_K32 N ((le_max_left _ _).trans ((le_max_right _ _).trans hN_mem))
    have hN14_ge : (32 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      rw [Real.rpow_neg hN_pos.le, mul_inv_le_iff₀ hpos, one_mul] at h1; linarith
    exact_mod_cast hN14_ge.trans hK_lo
  have hK1 : 1 ≤ K := by omega
  let m_abs : ℕ := ((off' : ℤ) - (off : ℤ)).natAbs
  have hm_abs_le : (m_abs : ℝ) ≤ C_m * (N : ℝ) ^ (4 * τ) := by
    have heq : (m_abs : ℝ) = |(((off' : ℤ) - (off : ℤ) : ℤ) : ℝ)| := by
      dsimp only [m_abs]; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rwa [heq]
  have hm_le_K16 : m_abs ≤ K / 16 := by
    have h1 := hN_mK N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN_mem)))
    have hmK_real : 16 * (m_abs : ℝ) ≤ (K : ℝ) := by
      have hpow : (N : ℝ) ^ (4 * τ) =
          (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hcm_bd : 32 * C_m * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) ≤ 1 := by
        calc 32 * C_m * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ)
            ≤ (32 * C_m + 1) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by gcongr; linarith
          _ ≤ 1 := h1
      calc 16 * (m_abs : ℝ)
          ≤ 16 * (C_m * (N : ℝ) ^ (4 * τ)) := by gcongr
        _ = (32 * C_m * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ)) *
              ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by rw [hpow]; ring
        _ ≤ 1 * (K : ℝ) := mul_le_mul hcm_bd hK_lo (by positivity) (by norm_num)
        _ = (K : ℝ) := one_mul _
    have hmK_nat : 16 * m_abs ≤ K := by exact_mod_cast hmK_real
    omega
  have hz_rig : z_big ∈ extRigidEvent N A L (τ / 2) :=
    classicalIncLoc_mem_extRigidEvent_lfc hN1 (τ / 2)
  have hz_ch : z_big ∈ extWeylChamber N A L := by
    have h := hz_rig; rw [extRigidEvent_def] at h; exact h.1
  let σ_big := goeCondBlockMeasure hA hNL z_big
  have _ : IsProbabilityMeasure σ_big := isProbabilityMeasure_goeCondBlockMeasure hA hNL hz_ch
  have hE1_mem : E₁ ∈ Icc (-2 + c_E) (2 - c_E) := by
    have h1 := hN_E1 N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem))))
    have h2 : C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ c_E :=
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _)).trans h1
    have h3 := abs_le.mp (hE1_bd.trans h2)
    have hL2 : -2 + 2 * c_E ≤ E := by
      have : c_E ≤ (2 + E) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_lt_two.le
      linarith
    have hR2 : E ≤ 2 - 2 * c_E := by
      have : c_E ≤ (2 - E) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_lt_two.le
      linarith
    exact ⟨by linarith, by linarith⟩
  have hρ1_lo : ρ_min ≤ ρ₁ := by
    dsimp only [ρ₁, ρ_min]; rw [stdSemicircleDensity_def, ← div_eq_inv_mul]
    have h4 : 2 * c_E ≤ 4 - E₁ ^ 2 := by
      have hc2 : c_E ≤ 2 := by
        dsimp only [c_E]
        have : min (2 + E) (2 - E) ≤ 4 := by linarith [min_le_left (2 + E) (2 - E), hE.2]
        linarith
      nlinarith [hE1_mem.1, hE1_mem.2]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h4) (by positivity)
  have hρ1_nn : 0 ≤ ρ₁ := stdSemicircleDensity_nonneg_sbc E₁
  let rig_big : Set (Fin L → ℝ) :=
    {w : Fin L → ℝ | ∀ i : Fin L,
      |w i - classicalIncLoc N ⟨A + i.val, by omega⟩| ≤
        3 * bulkRigidityScale N (κ' / 2) (τ / 2)}
  have hrig_meas : MeasurableSet rig_big := by
    have heq : rig_big = ⋂ i : Fin L, {w : Fin L → ℝ |
        |w i - classicalIncLoc N ⟨A + i.val, by omega⟩| ≤
          3 * bulkRigidityScale N (κ' / 2) (τ / 2)} := by ext w; simp [rig_big]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply i).sub_const _)) measurable_const
  have hrig_compl : σ_big.real rig_bigᶜ ≤ (N : ℝ) ^ (-(95 : ℝ)) := by
    have hAL_hi' : (A : ℝ) + (L : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
      simpa [Nat.cast_add] using hAL_hi
    have hr := hN_rig N A L hA hNL (le_trans (le_max_left _ _) hN_mem)
      hA_lo hAL_hi' hL_ub z_big hz_rig
    have hcompl : rig_bigᶜ = {w : Fin L → ℝ | ∃ i : Fin L,
        3 * bulkRigidityScale N (κ' / 2) (τ / 2) <
          |w i - classicalIncLoc N (blockIdx (le_of_lt hNL) i)|} := by
      ext w; simp [rig_big, blockIdx_def]
    rw [hcompl]; exact hr
  have hgood_bd : ∀ w ∈ rig_big,
      |blockResProd ρ₁ N K k x η M₀ E₁ (subBlock w) -
        blockResProd ρ₁ N K k x η M₀ E₁ (subBlock' w)| ≤ ε / 2 := fun w hw ↦
    goeCond_subblock_good_bd hNL hL_sub hL_sub' hN1 hK32 hK1 hκ' hτ_pos hCm hCmid hη hM₀
      hρmin_pos hK_lo hm_bd hm_le_K16 hmid_bd hρ1_lo
      (hN_err N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem))))))
      (hN_R N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        hN_mem)))))))
      (hN_e1 N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hN_mem)))))))) x hx w hw
  let G1 : (Fin L → ℝ) → ℝ := fun w ↦ blockResProd ρ₁ N K k x η M₀ E₁ (subBlock w)
  let G2 : (Fin L → ℝ) → ℝ :=
    fun w ↦ blockResProd ρ₁ N K k x η M₀ E₁ (subBlock' w)
  have hsub1_meas : Measurable subBlock :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨off + j.val, by omega⟩ : Fin L)
  have hsub2_meas : Measurable subBlock' :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨off' + j.val, by omega⟩ : Fin L)
  have hres_meas : Measurable (blockResProd ρ₁ N K k x η M₀ E₁) :=
    ((continuous_blockResProd ρ₁ N K k x hη.ne' hM₀.ne').comp
      (continuous_const.prodMk continuous_id)).measurable
  have hG1_int : Integrable G1 σ_big := Integrable.of_bound
    (hres_meas.comp hsub1_meas).aestronglyMeasurable
    B_res (ae_of_all _ fun w ↦ by
      simpa [Real.norm_eq_abs] using
        abs_blockResProd_le hρ1_nn hη.le hM₀ N K k x E₁ (subBlock w))
  have hG2_int : Integrable G2 σ_big := Integrable.of_bound
    (hres_meas.comp hsub2_meas).aestronglyMeasurable
    B_res (ae_of_all _ fun w ↦ by
      simpa [Real.norm_eq_abs] using
        abs_blockResProd_le hρ1_nn hη.le hM₀ N K k x E₁ (subBlock' w))
  have hae_bd : ∀ᵐ w ∂σ_big,
      |G1 w - G2 w| ≤ ε / 2 + rig_bigᶜ.indicator (fun _ ↦ 2 * B_res) w := by
    refine ae_of_all _ fun w ↦ ?_
    by_cases hw : w ∈ rig_big
    · rw [Set.indicator_of_notMem (notMem_compl_iff.mpr hw), add_zero]
      exact hgood_bd w hw
    · rw [Set.indicator_of_mem (mem_compl hw)]
      have h1 := abs_blockResProd_le hρ1_nn hη.le hM₀ N K k x E₁ (subBlock w)
      have h2 := abs_blockResProd_le hρ1_nn hη.le hM₀ N K k x E₁ (subBlock' w)
      have htri := abs_sub (G1 w) (G2 w)
      dsimp only [G1, G2] at htri ⊢
      linarith
  have hind_int :
      Integrable (fun w ↦ ε / 2 + rig_bigᶜ.indicator (fun _ ↦ 2 * B_res) w) σ_big :=
    (integrable_const _).add ((integrable_const (2 * B_res)).indicator hrig_meas.compl)
  calc |∫ w, G1 w ∂σ_big - ∫ w, G2 w ∂σ_big|
      = |∫ w, (G1 w - G2 w) ∂σ_big| := by rw [← integral_sub hG1_int hG2_int]
    _ ≤ ∫ w, |G1 w - G2 w| ∂σ_big := abs_integral_le_integral_abs
    _ ≤ ∫ w, (ε / 2 + rig_bigᶜ.indicator (fun _ ↦ 2 * B_res) w) ∂σ_big :=
        integral_mono_ae (hG1_int.sub hG2_int).abs hind_int hae_bd
    _ = ε / 2 + 2 * B_res * σ_big.real rig_bigᶜ := by
        rw [integral_add (integrable_const _)
            ((integrable_const (2 * B_res)).indicator hrig_meas.compl),
          integral_const, smul_eq_mul, probReal_univ, one_mul,
          integral_indicator hrig_meas.compl, setIntegral_const, smul_eq_mul,
          Measure.real_def, mul_comm (2 * B_res)]
    _ ≤ ε / 2 + 2 * B_res * (N : ℝ) ^ (-(95 : ℝ)) := by gcongr
    _ ≤ ε / 2 + ε / 2 := by
        have h2 := hN_e2 N ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem)))))))
        linarith
    _ = ε := add_halves ε

/-! ### 3. Main localized fixed-energy comparison theorem -/

private lemma goeCondBlockMeasure_congr_anchor {N a b K : ℕ} (hab : a = b)
    (ha : 1 ≤ a) (hNa : a + K < N) (hb : 1 ≤ b) (hNb : b + K < N) :
    goeCondBlockMeasure ha hNa (fun r : BlockExt N a K ↦ classicalIncLoc N r.1) =
      goeCondBlockMeasure hb hNb (fun r : BlockExt N b K ↦ classicalIncLoc N r.1) := by
  subst hab; rfl

private lemma sep_congr_a {N a b K : ℕ} (hab : a = b) (ha : 1 ≤ a) (hNa : a + K < N)
    (hb : 1 ≤ b) (hNb : b + K < N) :
    (blockLeftIdx ha hNa).1 = (blockLeftIdx hb hNb).1 ∧
    (blockRightIdx hNa).1 = (blockRightIdx hNb).1 := by
  subst hab; exact ⟨rfl, rfl⟩

private lemma sep_aux_sbc {N K b : ℕ} (hb : 1 ≤ b) (hbN : b + K < N) (hN1 : 1 ≤ N)
    (hK4 : 4 ≤ K) (hK_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ))
    {τ C_mid1 E₁ : ℝ}
    (hN_sep : (C_mid1 + 1) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) ≤ 1 / 24)
    (hbm : |classicalIncLoc N ⟨b + K / 2, by omega⟩ - E₁| ≤
      C_mid1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) :
    (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      min (E₁ - classicalIncLoc N (blockLeftIdx hb hbN).1)
          (classicalIncLoc N (blockRightIdx hbN).1 - E₁) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hK4' : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
  have hK3_L :
      (K : ℝ) / 3 ≤ ((b + K / 2 : ℕ) : ℝ) - ((blockLeftIdx hb hbN).1.val : ℝ) := by
    rw [blockLeftIdx_def]; dsimp; rw [Nat.cast_add, Nat.cast_sub hb, Nat.cast_one]
    have h2 : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
    linarith
  have hK3_R : (K : ℝ) / 3 ≤
      ((blockRightIdx hbN).1.val : ℝ) - ((⟨b + K / 2, by omega⟩ : Fin N).val : ℝ) := by
    rw [blockRightIdx_def]; dsimp; rw [Nat.cast_add, Nat.cast_add]
    have h1 : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.mul_div_le K 2
    linarith
  have hspL := classicalIncLoc_sub_ge_real
    (show (blockLeftIdx hb hbN).1 ≤ ⟨b + K / 2, by omega⟩ by
      rw [Fin.le_def, blockLeftIdx_def]; dsimp; omega)
  have hspR := classicalIncLoc_sub_ge_real
    (show ⟨b + K / 2, by omega⟩ ≤ (blockRightIdx hbN).1 by
      rw [Fin.le_def, blockRightIdx_def]; dsimp; omega)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrel : (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) := by
    symm; rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; norm_num
  have hgapL : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N ⟨b + K / 2, by omega⟩ - classicalIncLoc N (blockLeftIdx hb hbN).1 := by
    have h1 := le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hK3_L hN_pos.le) Real.pi_pos.le) hspL
    calc (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
        = 3 * (((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 3 / (N : ℝ)) := by rw [hrel]; ring
      _ ≤ Real.pi * ((K : ℝ) / 3 / (N : ℝ)) :=
          mul_le_mul hpi3.le (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hK_lo (by norm_num)) hN_pos.le)
            (by positivity) Real.pi_pos.le
      _ ≤ _ := h1
  have hgapR : (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      classicalIncLoc N (blockRightIdx hbN).1 - classicalIncLoc N ⟨b + K / 2, by omega⟩ := by
    have h1 := le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hK3_R hN_pos.le) Real.pi_pos.le) hspR
    calc (1 / 2 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
        = 3 * (((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) / 3 / (N : ℝ)) := by rw [hrel]; ring
      _ ≤ Real.pi * ((K : ℝ) / 3 / (N : ℝ)) :=
          mul_le_mul hpi3.le (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hK_lo (by norm_num)) hN_pos.le)
            (by positivity) Real.pi_pos.le
      _ ≤ _ := h1
  have hNN : (0 : ℝ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hN_pos.le _
  have herr_s : C_mid1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
      (1 / 24 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) =
        (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hNr : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := Real.rpow_nonneg hN_pos.le _
    calc C_mid1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
        ≤ (C_mid1 + 1) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
          mul_le_mul_of_nonneg_right (by linarith) hNr
      _ = ((C_mid1 + 1) * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ)) *
            (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hpow]; ring
      _ ≤ (1 / 24 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hN_sep hNN
  have hbm_abs := abs_le.mp (hbm.trans herr_s)
  exact le_min (by linarith) (by linarith)

private lemma localizedFixedCmp_sub_step {N A L off K k : ℕ} (hA : 1 ≤ A) (hNL : A + L < N)
    (_hoff1 : 1 ≤ off) (hL_sub : off + K < L) {a : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hA_off : A + off = a) {η M₀ E₁ ε5 : ℝ} (x : Fin k → ℝ)
    (hraw :
      let z_big : BlockExt N A L → ℝ := fun r ↦ classicalIncLoc N r.1
      let y₀ : BlockExt N (A + off) K → ℝ := fun r ↦ classicalIncLoc N r.1
      let subBlock : (Fin L → ℝ) → (Fin K → ℝ) :=
        fun w j ↦ w ⟨off + j.val, by omega⟩
      let ρ₁ := stdSemicircleDensity E₁
      |(∫ w, blockResProd ρ₁ N K k x η M₀ E₁ (subBlock w)
          ∂(goeCondBlockMeasure hA hNL z_big)) -
       (∫ u, blockResProd ρ₁ N K k x η M₀ E₁ u
         ∂(goeCondBlockMeasure (by omega : 1 ≤ A + off) (by omega : A + off + K < N) y₀))| ≤
        ε5) :
    |(∫ w, blockResProd (stdSemicircleDensity E₁) N K k x η M₀ E₁
        (fun j : Fin K ↦ w ⟨off + j.val, by omega⟩)
        ∂(goeCondBlockMeasure hA hNL (fun r ↦ classicalIncLoc N r.1))) -
     (∫ u, blockResProd (stdSemicircleDensity E₁) N K k x η M₀ E₁ u
        ∂(goeCondBlockMeasure ha hN (fun r ↦ classicalIncLoc N r.1)))| ≤ ε5 := by
  have hm := goeCondBlockMeasure_congr_anchor hA_off (by omega) (by omega) ha hN
  dsimp only at hraw; rwa [hm] at hraw

theorem exists_N0_goeCondBlock_localizedFixedCmp_le {E κ' τ C_m C_E C_mid R η M₀ ε : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hCm : 0 ≤ C_m) (hCE : 0 ≤ C_E)
    (hCmid : 0 ≤ C_mid) {k : ℕ} (hk : 1 ≤ k) (hkτ : (k : ℝ) * τ ≤ 1 / 1000)
    (hR : 0 < R) (hη : 0 < η) (hM₀ : 0 < M₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N a a' K : ℕ) (ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
        (hK1 : 1 ≤ K), N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a : ℝ) + 1 → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        κ' * (N : ℝ) ≤ (a' : ℝ) + 1 → ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) →
        (|(((a' : ℤ) - (a : ℤ) : ℤ) : ℝ)|) ≤ C_m * (N : ℝ) ^ (4 * τ) →
        ∀ {E₁ : ℝ}, |E₁ - E| ≤ C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
        |classicalIncLoc N ⟨a + K / 2, by omega⟩ - E| ≤ C_mid / (N : ℝ) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
        let y₀ : BlockExt N a K → ℝ := fun r ↦ classicalIncLoc N r.1
        let y₁ : BlockExt N a' K → ℝ := fun r' ↦ classicalIncLoc N r'.1
        let ρ₀ := stdSemicircleDensity E
        |(∫ u, blockResProd ρ₀ N K k x η M₀ E₁ u ∂(goeCondBlockMeasure ha' hN' y₁)) -
          (∫ u, blockResProd ρ₀ N K k x η M₀ E₁ u
            ∂(goeCondBlockMeasure ha hN y₀))| ≤ ε := by
  let κ₀ : ℝ := min (κ' / 2) (min (E + 2) (2 - E))
  have hκ₀_pos : 0 < κ₀ := by
    dsimp only [κ₀]; exact lt_min (by linarith [hκ'.1]) (lt_min (by linarith [hE.1])
      (by linarith [hE.2]))
  have hκ₀_le : κ₀ ≤ κ' / 2 := min_le_left _ _
  have hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨hκ₀_pos, lt_of_le_of_lt hκ₀_le (by linarith [hκ'.2])⟩
  let C_sp : ℝ := 2 * Real.pi / Real.sqrt κ₀
  have hCsp_nn : 0 ≤ C_sp := by dsimp only [C_sp]; positivity
  let C_mid1 : ℝ := C_mid + C_E + C_sp * C_m
  have hCmid1_nn : 0 ≤ C_mid1 := by dsimp only [C_mid1]; positivity
  let ε5 : ℝ := ε / 5
  have hε5 : 0 < ε5 := by dsimp only [ε5]; positivity
  obtain ⟨N_sub, _, hN_sub⟩ := abs_goeCondBlock_subBlock_eq_superblock_le
    hE hκ' hτ_pos hτ_le hCm hCE hk hkτ hR hη hM₀ hε5
  obtain ⟨N_sh, _, hN_sh⟩ := abs_goeCondBlock_superblock_shift_le
    hE hκ' hτ_pos hτ_le hCm hCE hCmid1_nn hk hR hη hM₀ hε5
  obtain ⟨N_rho, _, hN_rho⟩ :=
    abs_integral_blockResProd_rho_sub_le hκ' hτ_pos (by linarith) hk hR.le hη hM₀ hCmid1_nn
      (by norm_num : (0 : ℝ) ≤ 0) hCE hε5 hE
  obtain ⟨N_κ', _, hN_κ'⟩ := exists_nat_rpow_neg_le_sbc
    (div_pos (show (0 : ℝ) < 4 by norm_num) hκ'.1)
    (α := -(1 : ℝ)) (by norm_num) (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨N_L, _, hN_L⟩ := exists_nat_rpow_neg_le_sbc (show 0 < C_m + 3 by positivity)
    (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (show 0 < (1 / 4 : ℝ) by norm_num)
  obtain ⟨N_K48, _, hN_K48⟩ := exists_nat_rpow_neg_le_sbc (show 0 < (96 : ℝ) by norm_num)
    (α := -(1 / 4 : ℝ)) (by norm_num) (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨N_sep, _, hN_sep⟩ := exists_nat_rpow_neg_le_sbc (show 0 < C_mid1 + 1 by positivity)
    (α := -(1 / 4 : ℝ) + 4 * τ) (by linarith) (show 0 < (1 / 24 : ℝ) by norm_num)
  let N₀ : ℕ := max 16 (max N_sub (max N_sh (max N_rho
    (max N_κ' (max N_L (max N_K48 N_sep))))))
  refine ⟨N₀, le_max_left _ _, fun N a a' K ha hN ha' hN' hK1 hN_ge ha_lo haK_hi
      ha'_lo ha'K_hi hK_lo hK_ub hm_bd E₁ hE1_bd hmid_bd x hx ↦ ?_⟩
  intro y₀ y₁ ρ₀
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_mem : max N_sub (max N_sh (max N_rho
      (max N_κ' (max N_L (max N_K48 N_sep))))) ≤ N := (le_max_right _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNκ' : 4 ≤ κ' * (N : ℝ) := by
    have h1 := hN_κ' N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem))))
    rw [Real.rpow_neg_one] at h1
    have h2 : (4 / κ') / (N : ℝ) ≤ 1 := by simpa [div_eq_mul_inv] using h1
    rw [div_le_one hN_pos] at h2
    calc 4 = κ' * (4 / κ') := by field_simp [hκ'.1.ne']
      _ ≤ κ' * (N : ℝ) := mul_le_mul_of_nonneg_left h2 hκ'.1.le
  have hmin_ge2 : 2 ≤ min a a' := by
    have h2a : (2 : ℝ) ≤ (a : ℝ) := by linarith
    have h2a' : (2 : ℝ) ≤ (a' : ℝ) := by linarith
    have ha2 : 2 ≤ a := by exact_mod_cast h2a
    have ha'2 : 2 ≤ a' := by exact_mod_cast h2a'
    exact le_min ha2 ha'2
  let m_abs : ℕ := ((a' : ℤ) - (a : ℤ)).natAbs
  have hm_abs_eq : (m_abs : ℝ) = |(((a' : ℤ) - (a : ℤ) : ℤ) : ℝ)| := by
    dsimp only [m_abs]; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hm_abs_le : (m_abs : ℝ) ≤ C_m * (N : ℝ) ^ (4 * τ) := hm_abs_eq ▸ hm_bd
  let A : ℕ := min a a' - 1
  let off : ℕ := a - A
  let off' : ℕ := a' - A
  let L : ℕ := (max a a' + K + 1) - A
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have hoff1 : 1 ≤ off := by dsimp only [A, off]; omega
  have hoff1' : 1 ≤ off' := by dsimp only [A, off']; omega
  have hL_sub : off + K < L := by dsimp only [A, off, L]; omega
  have hL_sub' : off' + K < L := by dsimp only [A, off', L]; omega
  have hA_off : A + off = a := by dsimp only [A, off]; omega
  have hA_off' : A + off' = a' := by dsimp only [A, off']; omega
  have hAL_hi : ((A + L : ℕ) : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
    have h1 : A + L = max a a' + K + 1 := by dsimp only [A, L]; omega
    have hmax_le : ((max a a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) := by
      rcases le_total a a' with hle | hle
      · rw [max_eq_right hle]; exact ha'K_hi
      · rw [max_eq_left hle]; exact haK_hi
    have h2 : ((A + L : ℕ) : ℝ) = ((max a a' + K : ℕ) : ℝ) + 1 := by
      rw [h1, Nat.cast_add, Nat.cast_one]
    linarith
  have hNL : A + L < N := by
    have h1 : ((A + L : ℕ) : ℝ) < (N : ℝ) := by
      have hpos : 0 < (κ' / 2) * (N : ℝ) := by linarith
      linarith
    exact_mod_cast h1
  have hA_lo : (κ' / 2) * (N : ℝ) ≤ (A : ℝ) + 1 := by
    have h1 : A + 1 = min a a' := by dsimp only [A]; omega
    have hmin_le : κ' * (N : ℝ) ≤ min (a : ℝ) (a' : ℝ) + 1 := by
      rcases le_total (a : ℝ) (a' : ℝ) with hle | hle
      · rw [min_eq_left hle]; exact ha_lo
      · rw [min_eq_right hle]; exact ha'_lo
    have h2 : (A : ℝ) + 1 = min (a : ℝ) (a' : ℝ) := by
      have : ((A + 1 : ℕ) : ℝ) = ((min a a' : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_min] using this
    linarith
  have hL_ub : (L : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : L = m_abs + K + 2 := by dsimp only [A, L, m_abs]; omega
    have h2 : (C_m + 3) * (N : ℝ) ^ (4 * τ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hL := hN_L N ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        hN_mem)))))
      have hpow : (N : ℝ) ^ (4 * τ) =
          (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hN_pos.le _)
    have h1_pow : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) := Real.one_le_rpow h1_le_N (by positivity)
    calc (L : ℝ) = (m_abs : ℝ) + (K : ℝ) + 2 := by rw [h1]; push_cast; ring
      _ ≤ C_m * (N : ℝ) ^ (4 * τ) +
            (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) + 2 * (N : ℝ) ^ (4 * τ) := by
          gcongr; linarith
      _ ≤ (C_m + 3) * (N : ℝ) ^ (4 * τ) + (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
          linarith [Real.rpow_nonneg hN_pos.le (4 * τ)]
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) +
            (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
          linarith
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hLK : ((L - K : ℕ) : ℝ) ≤ 2 * C_m * (N : ℝ) ^ (4 * τ) + 2 := by
    have h1 : L - K = m_abs + 2 := by dsimp only [A, L, m_abs]; omega
    rw [h1, Nat.cast_add]; push_cast
    linarith [mul_nonneg hCm (Real.rpow_nonneg hN_pos.le (4 * τ))]
  have hK48 : 48 ≤ K := by
    have h1 := hN_K48 N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN_mem))))))
    have hN14 : (48 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      rw [Real.rpow_neg hN_pos.le, mul_inv_le_iff₀ hpos, one_mul] at h1
      linarith
    exact_mod_cast hN14.trans hK_lo
  have hmid_E1 : |classicalIncLoc N ⟨a + K / 2, by omega⟩ - E₁| ≤
      C_mid1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) := Real.one_le_rpow h1_le_N (by positivity)
    have hNinv : C_mid / (N : ℝ) ≤ C_mid * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      calc C_mid / (N : ℝ) = C_mid * (N : ℝ) ^ (-(1 : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg_one]
        _ ≤ C_mid * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by gcongr; linarith
    have htri := abs_sub_le (classicalIncLoc N ⟨a + K / 2, by omega⟩) E E₁
    rw [abs_sub_comm E E₁] at htri
    calc |classicalIncLoc N ⟨a + K / 2, by omega⟩ - E₁|
        ≤ C_mid * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) +
            C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          linarith [hmid_bd, hE1_bd]
      _ ≤ C_mid1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          dsimp only [C_mid1]; rw [add_mul, add_mul]
          linarith [mul_nonneg (mul_nonneg hCsp_nn hCm)
            (Real.rpow_nonneg hN_pos.le (-(1 : ℝ) + 4 * τ))]
  have haK2_bulk : κ₀ * (N : ℝ) ≤ ((a + K / 2 : ℕ) + 1 : ℝ) ∧
      ((a + K / 2 : ℕ) + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
    have haK_le : (a : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast haK_hi
    have hK2_add1 : ((K / 2 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast (by omega : K / 2 + 1 ≤ K)
    have hκ₀N : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by gcongr; linarith [hκ₀_le, hκ'.1]
    have h1κ₀ : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      gcongr; linarith [hκ₀_le, hκ'.1]
    rw [Nat.cast_add]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (K / 2)], by linarith⟩
  have ha'K2_bulk : κ₀ * (N : ℝ) ≤ ((a' + K / 2 : ℕ) + 1 : ℝ) ∧
      ((a' + K / 2 : ℕ) + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
    have ha'K_le : (a' : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by exact_mod_cast ha'K_hi
    have hK2_add1 : ((K / 2 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast (by omega : K / 2 + 1 ≤ K)
    have hκ₀N : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by gcongr; linarith [hκ₀_le, hκ'.1]
    have h1κ₀ : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      gcongr; linarith [hκ₀_le, hκ'.1]
    rw [Nat.cast_add]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (K / 2)], by linarith⟩
  have hmid'_E1 : |classicalIncLoc N ⟨a' + K / 2, by omega⟩ - E₁| ≤
      C_mid1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    have hdiv : C_sp * (m_abs : ℝ) / (N : ℝ) ≤
        (C_sp * C_m) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc]
      have hpow : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 : ℝ)) =
          (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      calc C_sp * ((m_abs : ℝ) * (N : ℝ) ^ (-(1 : ℝ)))
          ≤ C_sp * ((C_m * (N : ℝ) ^ (4 * τ)) * (N : ℝ) ^ (-(1 : ℝ))) := by gcongr
        _ = (C_sp * C_m) * ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 : ℝ))) := by ring
        _ = _ := by rw [hpow]
    have hdiff_sh : |classicalIncLoc N ⟨a' + K / 2, by omega⟩ -
        classicalIncLoc N ⟨a + K / 2, by omega⟩| ≤
        (C_sp * C_m) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      rcases le_or_gt (a + K / 2) (a' + K / 2) with hle | hgt
      · have h1 := classicalIncLoc_sub_le_bulk hN1 hκ₀ (by exact hle :
            (⟨a + K / 2, by omega⟩ : Fin N) ≤ ⟨a' + K / 2, by omega⟩)
          haK2_bulk.1 ha'K2_bulk.2
        have hnat : a' + K / 2 - (a + K / 2) = m_abs := by dsimp only [m_abs]; omega
        rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
        dsimp at h1; rw [hnat] at h1
        dsimp only [C_sp] at hdiv ⊢; exact h1.trans hdiv
      · have hle : a' + K / 2 ≤ a + K / 2 := le_of_lt hgt
        have h1 := classicalIncLoc_sub_le_bulk hN1 hκ₀ (by exact hle :
            (⟨a' + K / 2, by omega⟩ : Fin N) ≤ ⟨a + K / 2, by omega⟩)
          ha'K2_bulk.1 haK2_bulk.2
        rw [abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
        have hnat : a + K / 2 - (a' + K / 2) = m_abs := by dsimp only [m_abs]; omega
        dsimp at h1; rw [hnat] at h1
        dsimp only [C_sp] at hdiv ⊢; exact h1.trans hdiv
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) := Real.one_le_rpow h1_le_N (by positivity)
    have hNinv : C_mid / (N : ℝ) ≤ C_mid * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      calc C_mid / (N : ℝ) = C_mid * (N : ℝ) ^ (-(1 : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg_one]
        _ ≤ C_mid * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by gcongr; linarith
    have htri := abs_sub_le (classicalIncLoc N ⟨a' + K / 2, by omega⟩)
      (classicalIncLoc N ⟨a + K / 2, by omega⟩) E₁
    have htri2 := abs_sub_le (classicalIncLoc N ⟨a + K / 2, by omega⟩) E E₁
    rw [abs_sub_comm E E₁] at htri2
    calc |classicalIncLoc N ⟨a' + K / 2, by omega⟩ - E₁|
        ≤ (C_sp * C_m) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) +
            C_mid * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) +
            C_E * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by linarith
      _ = C_mid1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by dsimp only [C_mid1]; ring
  have hN_sep' := hN_sep N ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN_mem))))))
  have hsep_a := sep_aux_sbc ha hN hN1 (by omega) hK_lo hN_sep' hmid_E1
  have hsep_a' := sep_aux_sbc ha' hN' hN1 (by omega) hK_lo hN_sep' hmid'_E1
  let z_big : BlockExt N A L → ℝ := fun r ↦ classicalIncLoc N r.1
  let subBlock : (Fin L → ℝ) → (Fin K → ℝ) := fun w j ↦ w ⟨off + j.val, by omega⟩
  let subBlock' : (Fin L → ℝ) → (Fin K → ℝ) := fun w j ↦ w ⟨off' + j.val, by omega⟩
  let ρ₁ := stdSemicircleDensity E₁
  let F0 := blockResProd ρ₀ N K k x η M₀ E₁
  let F1 := blockResProd ρ₁ N K k x η M₀ E₁
  have hK_ub1 : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN_pos.le _
    linarith
  have hE1_triv : |E₁ - E₁| ≤ 0 / (N : ℝ) := by rw [sub_self, abs_zero, zero_div]
  have hstep1 :
      |∫ u, F0 u ∂(goeCondBlockMeasure ha' hN' y₁) -
        ∫ u, F1 u ∂(goeCondBlockMeasure ha' hN' y₁)| ≤ ε5 := by
    have hy1_rig : y₁ ∈ extRigidEvent N a' K τ := classicalIncLoc_mem_extRigidEvent_lfc hN1 τ
    have hmid'_rpow : |classicalIncLoc N (blockIdx (le_of_lt hN') ⟨K / 2, by omega⟩) - E₁| ≤
        C_mid1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have heq : (blockIdx (le_of_lt hN') ⟨K / 2, by omega⟩ : Fin N) =
          ⟨a' + K / 2, by omega⟩ := by ext; rw [blockIdx_def]
      rw [heq]
      exact hmid'_E1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)) hCmid1_nn)
    exact hN_rho N a' K ha' hN'
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem)))
      ha'_lo ha'K_hi hK_ub1 hE1_bd ⟨K / 2, by omega⟩ hmid'_rpow hE1_triv x hx hy1_rig
  have hstep2 :
      |∫ w, F1 (subBlock' w) ∂(goeCondBlockMeasure hA hNL z_big) -
        ∫ u, F1 u ∂(goeCondBlockMeasure ha' hN' y₁)| ≤ ε5 := by
    have hs := sep_congr_a hA_off' (by omega) (by omega) ha' hN'
    have h1 : κ' * (N : ℝ) ≤ (A + off' : ℝ) + 1 := by
      have : (A : ℝ) + (off' : ℝ) = (a' : ℝ) := by exact_mod_cast hA_off'
      linarith
    have h2 : ((A + off' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) := hA_off' ▸ ha'K_hi
    have hsep' := hsep_a'; rw [← hs.1, ← hs.2] at hsep'
    have hraw := hN_sub N A L off' K hA hNL hoff1' hL_sub' ((le_max_left _ _).trans hN_mem)
      hA_lo hAL_hi h1 h2 hK_lo hL_ub hLK hE1_bd hsep' x hx
    dsimp only [F1, ρ₁, subBlock', y₁, z_big]
    exact localizedFixedCmp_sub_step hA hNL hoff1' hL_sub' ha' hN' hA_off' x hraw
  have hstep3 :
      |∫ w, F1 (subBlock w) ∂(goeCondBlockMeasure hA hNL z_big) -
        ∫ w, F1 (subBlock' w) ∂(goeCondBlockMeasure hA hNL z_big)| ≤ ε5 := by
    have hm_off : |(((off' : ℤ) - (off : ℤ) : ℤ) : ℝ)| ≤ C_m * (N : ℝ) ^ (4 * τ) := by
      have : ((off' : ℤ) - (off : ℤ) : ℤ) = (a' : ℤ) - (a : ℤ) := by
        dsimp only [A, off, off']; omega
      rw [this]; exact hm_bd
    have hmid_off : |E₁ - classicalIncLoc N ⟨A + off + K / 2, by omega⟩| ≤
        C_mid1 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      have : (⟨A + off + K / 2, by omega⟩ : Fin N) = ⟨a + K / 2, by omega⟩ := by
        ext; dsimp; omega
      rw [this, abs_sub_comm]; exact hmid_E1
    exact hN_sh N A L off off' K hA hNL hL_sub hL_sub'
      ((le_max_left _ _).trans ((le_max_right _ _).trans hN_mem))
      hA_lo hAL_hi hK_lo hL_ub hm_off hE1_bd hmid_off x hx
  have hstep4 :
      |∫ w, F1 (subBlock w) ∂(goeCondBlockMeasure hA hNL z_big) -
        ∫ u, F1 u ∂(goeCondBlockMeasure ha hN y₀)| ≤ ε5 := by
    have hs := sep_congr_a hA_off (by omega) (by omega) ha hN
    have h1 : κ' * (N : ℝ) ≤ (A + off : ℝ) + 1 := by
      have : (A : ℝ) + (off : ℝ) = (a : ℝ) := by exact_mod_cast hA_off
      linarith
    have h2 : ((A + off + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) := hA_off ▸ haK_hi
    have hsep' := hsep_a; rw [← hs.1, ← hs.2] at hsep'
    have hraw := hN_sub N A L off K hA hNL hoff1 hL_sub ((le_max_left _ _).trans hN_mem)
      hA_lo hAL_hi h1 h2 hK_lo hL_ub hLK hE1_bd hsep' x hx
    dsimp only [F1, ρ₁, subBlock, y₀, z_big]
    exact localizedFixedCmp_sub_step hA hNL hoff1 hL_sub ha hN hA_off x hraw
  have hstep5 :
      |∫ u, F0 u ∂(goeCondBlockMeasure ha hN y₀) -
        ∫ u, F1 u ∂(goeCondBlockMeasure ha hN y₀)| ≤ ε5 := by
    have hy0_rig : y₀ ∈ extRigidEvent N a K τ := classicalIncLoc_mem_extRigidEvent_lfc hN1 τ
    have hmid_rpow : |classicalIncLoc N (blockIdx (le_of_lt hN) ⟨K / 2, by omega⟩) - E₁| ≤
        C_mid1 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have heq : (blockIdx (le_of_lt hN) ⟨K / 2, by omega⟩ : Fin N) =
          ⟨a + K / 2, by omega⟩ := by ext; rw [blockIdx_def]
      rw [heq]
      exact hmid_E1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)) hCmid1_nn)
    exact hN_rho N a K ha hN
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem)))
      ha_lo haK_hi hK_ub1 hE1_bd ⟨K / 2, by omega⟩ hmid_rpow hE1_triv x hx hy0_rig
  let I0 := ∫ u, F0 u ∂(goeCondBlockMeasure ha' hN' y₁)
  let I1 := ∫ u, F1 u ∂(goeCondBlockMeasure ha' hN' y₁)
  let I2 := ∫ w, F1 (subBlock' w) ∂(goeCondBlockMeasure hA hNL z_big)
  let I3 := ∫ w, F1 (subBlock w) ∂(goeCondBlockMeasure hA hNL z_big)
  let I4 := ∫ u, F1 u ∂(goeCondBlockMeasure ha hN y₀)
  let I5 := ∫ u, F0 u ∂(goeCondBlockMeasure ha hN y₀)
  change |I0 - I1| ≤ ε5 at hstep1
  change |I2 - I1| ≤ ε5 at hstep2; rw [abs_sub_comm] at hstep2
  change |I3 - I2| ≤ ε5 at hstep3; rw [abs_sub_comm] at hstep3
  change |I3 - I4| ≤ ε5 at hstep4
  change |I5 - I4| ≤ ε5 at hstep5; rw [abs_sub_comm] at hstep5
  have t1 := abs_sub_le I0 I1 I2; have t2 := abs_sub_le I2 I3 I4
  have t3 := abs_sub_le I0 I2 I4; have t4 := abs_sub_le I0 I4 I5
  change |I0 - I5| ≤ ε; dsimp only [ε5] at hstep1 hstep2 hstep3 hstep4 hstep5; linarith

end ProbabilityTheory
