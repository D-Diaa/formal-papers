/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockResolvent
public import PaperLib.Probability.RandomMatrixUniversality.BGG.FixedEnergyComparison

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fixed-Energy Comparison for Interior Block Resolvent Products

Extends `BGG.FixedEnergyComparison` from shift-invariant gap observables `blockGapFn` to the
energy-dependent `C¹` smooth-capped interior block resolvent product `blockResProd`:
along `y_s = extInterp y y' s`, solving the piecewise Picard-Lindelöf characteristic ODE
`E'(s) = farPhi (w_L s) (w_R s) (S_far s) y y' y_s (E s)` produces exact cancellation between
`∂_E (blockResProd ... E u) * E'(s) = -(∑_j ∂_{u_j} F) * φ(E s)` and the IBP covariance term
`∫ (∑_j ∂_{u_j} F * φ(u_j)) * w`, bounding the residual difference via MVT and
`BlockResolvent.sum_abs_sub_mul_blockResProdDeriv_le` by `O(N^{-1/35})`.

Exports:
1. `fixed_energy_blockResProd_comparison`: global `O(N^{-1/35})` fixed-energy comparison between
   any `y, y' ∈ extRigidEvent N a K τ`, with `|E₁ - E₀| ≤ C * N^{-1 + 4τ}`.
2. `localized_fixed_energy_blockResProd_comparison`: sharper `|E₁ - E₀| ≤ C * N^{-1 - 1/35}` when
   `y` and `y'` agree outside a set `S_diff` of size `≤ C_s * N^{4τ}` (used in `BlockShiftInv`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Elementary `rpow` and `wallBlockWeight` continuity / differentiation helpers -/

private lemma rpow_neg95_mul_quarter_le {N : ℕ} (hN1 : 1 ≤ N) :
    (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(95 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 35 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  rw [← Real.rpow_add hN_pos]
  exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)

private lemma exists_nat_rpow_neg_le_res {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  set C' := max 0 C
  have hC'_nn : 0 ≤ C' := le_max_left 0 C
  have hC_le : C ≤ C' := le_max_right 0 C
  have hma : 0 < -α := neg_pos.mpr hα
  set B := (C' / ε) ^ (-α)⁻¹
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 B)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := (le_max_left 1 N₀).trans hN
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hBN : B ≤ (N : ℝ) := by
    have h1 : max 1 B ≤ (N₀ : ℝ) := hN₀
    have h2 : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN)
    exact (le_max_right 1 B).trans (h1.trans h2)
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
    _ = C' / (N : ℝ) ^ (-α) := by
        rw [Real.rpow_neg hN_pos.le, div_inv_eq_mul]
    _ ≤ ε := by
        rw [div_le_iff₀ hNα_pos]
        have := (div_le_iff₀ hε).mp hpow
        linarith only [this]

private lemma measure_restrict_closedBox_hyperplane_res {K : ℕ} {A B : ℝ} (j : Fin K) (c : ℝ) :
    (volume.restrict (closedBox K A B)) {u : Fin K → ℝ | u j = c} = 0 := by
  have hmeas : MeasurableSet {u : Fin K → ℝ | u j = c} :=
    isClosed_eq (continuous_apply j) continuous_const |>.measurableSet
  rw [Measure.restrict_apply hmeas]
  have heq : {u : Fin K → ℝ | u j = c} ∩ closedBox K A B =
      Set.univ.pi (fun k : Fin K ↦ if k = j then {c} ∩ Icc A B else Icc A B) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, closedBox_def, Set.mem_univ_pi]
    constructor
    · rintro ⟨huj, hbox⟩ k
      split_ifs with hkj
      · subst hkj; exact ⟨huj, hbox k⟩
      · exact hbox k
    · intro h
      refine ⟨?_, fun k ↦ ?_⟩
      · have hj := h j
        simp only [↓reduceIte, Set.mem_inter_iff, Set.mem_singleton_iff] at hj
        exact hj.1
      · have hk := h k
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte, Set.mem_inter_iff] at hk; exact hk.2
        · simpa [hkj] using hk
  rw [heq, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [↓reduceIte]
  exact le_antisymm ((measure_mono Set.inter_subset_left).trans (by simp)) zero_le

private lemma continuous_extInterp_apply {N a K : ℕ} (y y' : BlockExt N a K → ℝ)
    (r : BlockExt N a K) : Continuous (fun t : ℝ ↦ extInterp y y' t r) := by
  have heq : (fun t : ℝ ↦ extInterp y y' t r) = fun t ↦ (1 - t) * y r + t * y' r :=
    funext fun t ↦ extInterp_def y y' t r
  rw [heq]
  exact ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

private lemma exists_wallBlockWeight_bound {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (Δ₀ : ℝ) (y y' : BlockExt N a K → ℝ) {t_lo t_hi A B : ℝ}
    (_ht_le : t_lo ≤ t_hi) (_hAB : A ≤ B) :
    ∃ M_w : ℝ, 0 ≤ M_w ∧ ∀ t ∈ Icc t_lo t_hi, ∀ u ∈ closedBox K A B,
      |wallBlockWeight ha hN Δ₀ (extInterp y y' t) u| ≤ M_w := by
  let raw : (ℝ × (Fin K → ℝ)) → ℝ := fun p ↦
    Real.exp (-((N : ℝ) / 4) * ∑ j : Fin K, (p.2 j) ^ 2) *
      (∏ q : {q : Fin K × Fin K // q.1 < q.2}, |p.2 q.1.2 - p.2 q.1.1|) *
      (∏ j : Fin K, ∏ r : BlockExt N a K, |p.2 j - extInterp y y' p.1 r|)
  have hraw_cont : Continuous raw := by
    refine ((Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp continuous_snd).pow 2))).mul
      (continuous_finsetProd _ fun q _ ↦
        continuous_abs.comp (((continuous_apply q.1.2).comp continuous_snd).sub
          ((continuous_apply q.1.1).comp continuous_snd)))).mul ?_
    refine continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun r _ ↦ ?_
    exact continuous_abs.comp (((continuous_apply j).comp continuous_snd).sub
      ((continuous_extInterp_apply y y' r).comp continuous_fst))
  have hcpt : IsCompact (Icc t_lo t_hi ×ˢ closedBox K A B) :=
    isCompact_Icc.prod (isCompact_closedBox K A B)
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn hraw_cont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun t ht u hu ↦ ?_⟩
  have hbd := hM₀ (t, u) ⟨ht, hu⟩
  rw [Real.norm_eq_abs] at hbd
  rw [wallBlockWeight_def, abs_mul]
  have hwf_abs : |wallFactor (le_of_lt hN) Δ₀ u| ≤ 1 := by
    rw [abs_of_nonneg (wallFactor_nonneg (le_of_lt hN) Δ₀ u)]
    exact wallFactor_le_one (le_of_lt hN) Δ₀ u
  have hcw_le : |condBlockWeightReal ha hN (extInterp y y' t) u| ≤ max M₀ 0 := by
    rw [condBlockWeightReal_def]
    by_cases hmem : u ∈ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
        (extInterp y y' t (blockRightIdx hN))
    · rw [Set.indicator_of_mem hmem]
      refine le_trans ?_ (hbd.trans (le_max_left _ _))
      dsimp only [raw]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hp1 : |∏ q : {q : Fin K × Fin K // q.1 < q.2}, (u q.1.2 - u q.1.1)| =
          ∏ q : {q : Fin K × Fin K // q.1 < q.2}, |u q.1.2 - u q.1.1| :=
        Finset.abs_prod _ _
      have hp2 : |∏ j : Fin K, ∏ r : BlockExt N a K,
            if r.1.val < a then u j - extInterp y y' t r
            else extInterp y y' t r - u j| =
          ∏ j : Fin K, ∏ r : BlockExt N a K, |u j - extInterp y y' t r| := by
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        split_ifs <;> [exact rfl; exact abs_sub_comm _ _]
      rw [hp1, hp2]
      have hraw_nn : 0 ≤ raw (t, u) :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
          (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      rw [abs_of_nonneg hraw_nn]
      refine le_of_eq ?_
      dsimp only [raw]
      congr 2; congr 1
      rw [neg_div]
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      exact le_max_right _ _
  calc |condBlockWeightReal ha hN (extInterp y y' t) u| * |wallFactor (le_of_lt hN) Δ₀ u|
      ≤ max M₀ 0 * 1 := mul_le_mul hcw_le hwf_abs (abs_nonneg _) (le_max_right _ _)
    _ = max M₀ 0 := mul_one _

private lemma continuousAt_wallBlockWeight_of_not_hyperplane {N a K : ℕ} (ha : 1 ≤ a)
    (hN : a + K < N) {Δ₀ : ℝ} {y y' : BlockExt N a K → ℝ} {s : ℝ}
    (_hs : extInterp y y' s ∈ extWeylChamber N a K) {u : Fin K → ℝ}
    (hne : ∀ j : Fin K, u j ≠ extInterp y y' s (blockLeftIdx ha hN) ∧
      u j ≠ extInterp y y' s (blockRightIdx hN)) :
    ContinuousAt (fun t : ℝ ↦ wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) s := by
  have hcL := continuous_extInterp_apply y y' (blockLeftIdx ha hN)
  have hcR := continuous_extInterp_apply y y' (blockRightIdx hN)
  have hwf_c : ContinuousAt (fun _ : ℝ ↦ wallFactor (le_of_lt hN) Δ₀ u) s := continuousAt_const
  by_cases hsm : StrictMono u
  · by_cases hmem : u ∈ blockChamber K (extInterp y y' s (blockLeftIdx ha hN))
        (extInterp y y' s (blockRightIdx hN))
    · have hopen : IsOpen {t : ℝ | ∀ j : Fin K,
          extInterp y y' t (blockLeftIdx ha hN) < u j ∧
            u j < extInterp y y' t (blockRightIdx hN)} := by
        have heq : {t : ℝ | ∀ j : Fin K,
            extInterp y y' t (blockLeftIdx ha hN) < u j ∧
              u j < extInterp y y' t (blockRightIdx hN)} =
            ⋂ j : Fin K, ({t : ℝ | extInterp y y' t (blockLeftIdx ha hN) < u j} ∩
              {t : ℝ | u j < extInterp y y' t (blockRightIdx hN)}) := by
          ext t; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun j ↦
          (isOpen_lt hcL continuous_const).inter (isOpen_lt continuous_const hcR)
      have hch_s := (blockChamber_def K _ _ ▸ hmem).2
      let poly : ℝ → ℝ := fun t ↦
        (Real.exp (-((N : ℝ)) / 4 * ∑ j : Fin K, u j ^ 2) *
          ∏ p : {p : Fin K × Fin K // p.1 < p.2}, (u p.1.2 - u p.1.1)) *
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            if (r : ℕ) < a then u j - extInterp y y' t r else extInterp y y' t r - u j
      have hpoly_c : Continuous poly := by
        refine continuous_const.mul (continuous_finsetProd _ fun j _ ↦
          continuous_finsetProd _ fun r _ ↦ ?_)
        have hyr := continuous_extInterp_apply y y' r
        by_cases hlt : (r : ℕ) < a <;> simp only [hlt, ↓reduceIte]
        · exact continuous_const.sub hyr
        · exact hyr.sub continuous_const
      have hev : (fun t : ℝ ↦ wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) =ᶠ[𝓝 s]
          fun t ↦ poly t * wallFactor (le_of_lt hN) Δ₀ u := by
        filter_upwards [hopen.mem_nhds hch_s] with t ht
        have hmt : u ∈ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
            (extInterp y y' t (blockRightIdx hN)) := by
          rw [blockChamber_def]; exact ⟨hsm, ht⟩
        rw [wallBlockWeight_def, condBlockWeightReal_def, Set.indicator_of_mem hmt]
      exact (hpoly_c.continuousAt.mul hwf_c).congr hev.symm
    · have hex : ∃ j : Fin K, u j < extInterp y y' s (blockLeftIdx ha hN) ∨
          extInterp y y' s (blockRightIdx hN) < u j := by
        by_contra h; push Not at h; apply hmem
        rw [blockChamber_def]; refine ⟨hsm, fun j ↦ ⟨?_, ?_⟩⟩
        · exact lt_of_le_of_ne (h j).1 (hne j).1.symm
        · exact lt_of_le_of_ne (h j).2 (hne j).2
      obtain ⟨j, hj | hj⟩ := hex
      · have hev : (fun t : ℝ ↦ wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) =ᶠ[𝓝 s]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const hcL).mem_nhds hj] with t ht
          have hnt : u ∉ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
              (extInterp y y' t (blockRightIdx hN)) := fun hc ↦ by
            rw [blockChamber_def] at hc; linarith [(hc.2 j).1, ht]
          rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hnt, zero_mul]
        exact continuousAt_const.congr hev.symm
      · have hev : (fun t : ℝ ↦ wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) =ᶠ[𝓝 s]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt hcR continuous_const).mem_nhds hj] with t ht
          have hnt : u ∉ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
              (extInterp y y' t (blockRightIdx hN)) := fun hc ↦ by
            rw [blockChamber_def] at hc; linarith [(hc.2 j).2, ht]
          rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hnt, zero_mul]
        exact continuousAt_const.congr hev.symm
  · have hzero : ∀ t : ℝ, wallBlockWeight ha hN Δ₀ (extInterp y y' t) u = 0 := fun t ↦ by
      have hnt : u ∉ blockChamber K (extInterp y y' t (blockLeftIdx ha hN))
          (extInterp y y' t (blockRightIdx hN)) := fun hc ↦ by
        rw [blockChamber_def] at hc; exact hsm hc.1
      rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hnt, zero_mul]
    exact continuousAt_const.congr (Eventually.of_forall fun t ↦ (hzero t).symm)

theorem hasDerivAt_wallBlockExpect_with_param {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    {s₀ t_lo t_hi : ℝ} (hs₀ : s₀ ∈ Ioo t_lo t_hi) (ht_sub : Icc t_lo t_hi ⊆ Icc (0 : ℝ) 1)
    {F : ℝ → (Fin K → ℝ) → ℝ} {dF : (Fin K → ℝ) → ℝ}
    {M_F L_F : ℝ} (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F)
    (hF_meas : ∀ t ∈ Icc t_lo t_hi, Measurable (F t))
    (hF_bd : ∀ t ∈ Icc t_lo t_hi, ∀ u, |F t u| ≤ M_F)
    (hF_lip : ∀ t ∈ Icc t_lo t_hi, ∀ u, |F t u - F s₀ u| ≤ L_F * |t - s₀|)
    (hF_deriv : ∀ u, HasDerivWithinAt (fun t ↦ F t u) (dF u) (Icc t_lo t_hi) s₀)
    (hZ_pos : 0 < wallBlockZ ha hN Δ₀ (extInterp y y' s₀)) :
    HasDerivAt
      (fun t : ℝ ↦ wallBlockExpect ha hN Δ₀ (extInterp y y' t) (F t))
      ((((∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
            (extInterp y y' s₀ (blockRightIdx hN)),
            dF u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u) +
          ∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
            (extInterp y y' s₀ (blockRightIdx hN)),
            F s₀ u * extForce y y' s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u) *
          wallBlockZ ha hN Δ₀ (extInterp y y' s₀) -
        (∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
            (extInterp y y' s₀ (blockRightIdx hN)),
            F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u) *
          (∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
            (extInterp y y' s₀ (blockRightIdx hN)),
            extForce y y' s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u)) /
        (wallBlockZ ha hN Δ₀ (extInterp y y' s₀)) ^ 2) s₀ := by
  have hs₀_01 : s₀ ∈ Icc (0 : ℝ) 1 := ht_sub ⟨hs₀.1.le, hs₀.2.le⟩
  have hnhds : Icc t_lo t_hi ∈ 𝓝 s₀ := Icc_mem_nhds hs₀.1 hs₀.2
  have hcL : Continuous (fun t : ℝ ↦ extInterp y y' t (blockLeftIdx ha hN)) :=
    continuous_extInterp_apply y y' (blockLeftIdx ha hN)
  have hcR : Continuous (fun t : ℝ ↦ extInterp y y' t (blockRightIdx hN)) :=
    continuous_extInterp_apply y y' (blockRightIdx hN)
  obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcL.continuousOn (s := Icc t_lo t_hi))
  obtain ⟨BR, hBR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcR.continuousOn (s := Icc t_lo t_hi))
  set A : ℝ := -max (max BL BR) 1
  set B : ℝ := max (max BL BR) 1
  have hAB : A ≤ B := by
    have hpos : (0 : ℝ) ≤ max (max BL BR) 1 := le_trans zero_le_one (le_max_right _ _)
    dsimp only [A, B]; linarith
  have hA_le : ∀ t ∈ Icc t_lo t_hi, A ≤ extInterp y y' t (blockLeftIdx ha hN) := fun t ht ↦ by
    have h := (abs_le.mp (by simpa [Real.norm_eq_abs] using hBL t ht)).1
    have : BL ≤ B := le_trans (le_max_left BL BR) (le_max_left _ 1)
    dsimp only [A, B] at *; linarith
  have hB_ge : ∀ t ∈ Icc t_lo t_hi, extInterp y y' t (blockRightIdx hN) ≤ B := fun t ht ↦ by
    have h := (abs_le.mp (by simpa [Real.norm_eq_abs] using hBR t ht)).2
    have : BR ≤ B := le_trans (le_max_right BL BR) (le_max_left _ 1)
    dsimp only [B] at *; linarith
  obtain ⟨M_w, hMw_nn, hMw_bd⟩ := exists_wallBlockWeight_bound ha hN Δ₀ y y'
    (t_lo := t_lo) (t_hi := t_hi) (_ht_le := by linarith [hs₀.1, hs₀.2]) (_hAB := hAB)
  -- Derivative of the fixed-`s₀` observable integral
  have hfixed := hasDerivAt_setIntegral_mul_wallBlockWeight ha hN hΔ hy hy'
    (hF_meas s₀ ⟨hs₀.1.le, hs₀.2.le⟩) hMF (hF_bd s₀ ⟨hs₀.1.le, hs₀.2.le⟩) hs₀_01
  -- Derivative of the denominator `Z`
  have hden := hasDerivAt_setIntegral_mul_wallBlockWeight ha hN hΔ hy hy'
    (F := fun _ ↦ (1 : ℝ)) measurable_const zero_le_one (fun _ ↦ by norm_num) hs₀_01
  simp only [one_mul] at hden
  -- Show the numerator `t ↦ ∫ F t u * w_t u` has the desired derivative via difference quotient
  set num : ℝ → ℝ := fun t ↦ ∫ u in closedBox K (extInterp y y' t (blockLeftIdx ha hN))
    (extInterp y y' t (blockRightIdx hN)), F t u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u
  set num_fix : ℝ → ℝ := fun t ↦ ∫ u in closedBox K (extInterp y y' t (blockLeftIdx ha hN))
    (extInterp y y' t (blockRightIdx hN)), F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u
  set μ := volume.restrict (closedBox K A B)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, closedBox_def, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hdiff_dq : Tendsto (fun t : ℝ ↦ (t - s₀)⁻¹ *
      (∫ u in closedBox K A B, (F t u - F s₀ u) * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u))
      (𝓝[≠] s₀)
      (𝓝 (∫ u in closedBox K A B, dF u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u)) := by
    let g : ℝ → (Fin K → ℝ) → ℝ := fun t u ↦
      ((t - s₀)⁻¹ * (F t u - F s₀ u)) * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u
    have hrew : (fun t : ℝ ↦ (t - s₀)⁻¹ *
        (∫ u in closedBox K A B, (F t u - F s₀ u) *
          wallBlockWeight ha hN Δ₀ (extInterp y y' t) u)) = fun t ↦ ∫ u, g t u ∂μ := by
      funext t
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_closedBox K A B) fun u _ ↦ ?_
      dsimp only [g]; ring
    rw [hrew]
    have hy_s₀ : extInterp y y' s₀ ∈ extWeylChamber N a K :=
      extInterp_mem_extWeylChamber hy hy' hs₀_01
    have hbad_null : μ (⋃ j : Fin K,
        ({u : Fin K → ℝ | u j = extInterp y y' s₀ (blockLeftIdx ha hN)} ∪
         {u : Fin K → ℝ | u j = extInterp y y' s₀ (blockRightIdx hN)})) = 0 := by
      refine le_antisymm ?_ zero_le
      calc μ (⋃ j : Fin K, _)
          ≤ ∑ j : Fin K, μ ({u | u j = extInterp y y' s₀ (blockLeftIdx ha hN)} ∪
              {u | u j = extInterp y y' s₀ (blockRightIdx hN)}) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ j : Fin K, (μ {u | u j = extInterp y y' s₀ (blockLeftIdx ha hN)} +
              μ {u | u j = extInterp y y' s₀ (blockRightIdx hN)}) :=
            Finset.sum_le_sum fun j _ ↦ measure_union_le _ _
        _ = 0 := by
            simp only [μ, measure_restrict_closedBox_hyperplane_res, add_zero,
              Finset.sum_const_zero]
    have hgood_ae : ∀ᵐ u ∂μ, u ∉ ⋃ j : Fin K,
        ({u : Fin K → ℝ | u j = extInterp y y' s₀ (blockLeftIdx ha hN)} ∪
         {u : Fin K → ℝ | u j = extInterp y y' s₀ (blockRightIdx hN)}) := by
      rw [ae_iff]; simp only [not_not]; exact hbad_null
    have hmeas_g : ∀ᶠ t in 𝓝[≠] s₀, AEStronglyMeasurable (g t) μ := by
      filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
      exact (((hF_meas t ht).sub (hF_meas s₀ ⟨hs₀.1.le, hs₀.2.le⟩)).const_mul _).mul
        (continuous_wallBlockWeight ha hN Δ₀ (extInterp y y' t)).measurable |>.aestronglyMeasurable
    have hbound : ∀ᶠ t in 𝓝[≠] s₀, ∀ᵐ u ∂μ, ‖g t u‖ ≤ L_F * M_w := by
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht hne_t
      filter_upwards [ae_restrict_mem (measurableSet_closedBox K A B)] with u hu
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
      have hsub_pos : 0 < |t - s₀| := abs_pos.mpr (sub_ne_zero.mpr hne_t)
      have h1 : |t - s₀|⁻¹ * |F t u - F s₀ u| ≤ L_F := by
        rw [inv_mul_le_iff₀ hsub_pos, mul_comm |t - s₀| L_F]
        exact hF_lip t ht u
      exact mul_le_mul h1 (hMw_bd t ht u hu) (abs_nonneg _) hLF
    have htend : ∀ᵐ u ∂μ, Tendsto (fun t ↦ g t u) (𝓝[≠] s₀)
        (𝓝 (dF u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u)) := by
      filter_upwards [hgood_ae] with u hu
      have hne : ∀ j : Fin K, u j ≠ extInterp y y' s₀ (blockLeftIdx ha hN) ∧
          u j ≠ extInterp y y' s₀ (blockRightIdx hN) := fun j ↦ by
        constructor <;> intro heq <;> apply hu <;> exact Set.mem_iUnion.mpr ⟨j, by simp [heq]⟩
      have hdw : Tendsto (fun t : ℝ ↦ wallBlockWeight ha hN Δ₀ (extInterp y y' t) u)
          (𝓝[≠] s₀) (𝓝 (wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u)) :=
        (continuousAt_wallBlockWeight_of_not_hyperplane ha hN (Δ₀ := Δ₀) hy_s₀
          hne).tendsto.mono_left nhdsWithin_le_nhds
      have hdF_nhds : HasDerivAt (fun t ↦ F t u) (dF u) s₀ :=
        (hF_deriv u).hasDerivAt hnhds
      have hdq := (hasDerivAt_iff_tendsto_slope.mp hdF_nhds)
      have hslope_eq (t : ℝ) : (t - s₀)⁻¹ * (F t u - F s₀ u) =
          slope (fun τ ↦ F τ u) s₀ t := by
        rw [slope_def_field, inv_mul_eq_div]
      rw [show (fun t ↦ g t u) = fun t ↦ slope (fun τ ↦ F τ u) s₀ t *
          wallBlockWeight ha hN Δ₀ (extInterp y y' t) u from by
        funext t; dsimp only [g]; rw [hslope_eq t]]
      exact hdq.mul hdw
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L_F * M_w)
      hmeas_g hbound (integrable_const _) htend
  have hnum_deriv : HasDerivAt num
      ((∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
          (extInterp y y' s₀ (blockRightIdx hN)),
          dF u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u) +
        ∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
          (extInterp y y' s₀ (blockRightIdx hN)),
          F s₀ u * extForce y y' s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u) s₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hsplit : ∀ᶠ t in 𝓝[≠] s₀,
        slope num s₀ t = (t - s₀)⁻¹ * (∫ u in closedBox K A B,
          (F t u - F s₀ u) * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) +
          slope num_fix s₀ t := by
      filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
      rw [slope_def_field, slope_def_field]
      dsimp only [num, num_fix]
      have hbox_t : ∫ u in closedBox K (extInterp y y' t (blockLeftIdx ha hN))
            (extInterp y y' t (blockRightIdx hN)),
            F t u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u =
          ∫ u in closedBox K A B, F t u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u :=
        (setIntegral_mul_wallBlockWeight_eq_box ha hN Δ₀ (extInterp y y' t)
          (hA_le t ht) (hB_ge t ht) (F t)).symm
      have hbox_tf : ∫ u in closedBox K (extInterp y y' t (blockLeftIdx ha hN))
            (extInterp y y' t (blockRightIdx hN)),
            F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u =
          ∫ u in closedBox K A B, F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u :=
        (setIntegral_mul_wallBlockWeight_eq_box ha hN Δ₀ (extInterp y y' t)
          (hA_le t ht) (hB_ge t ht) (F s₀)).symm
      have hi1 : IntegrableOn (fun u ↦ F t u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u)
          (closedBox K A B) := by
        refine Integrable.mono'
          ((continuous_wallBlockWeight ha hN Δ₀ (extInterp y y' t)).continuousOn
            |>.integrableOn_compact (isCompact_closedBox K A B) |>.const_mul M_F)
          ((hF_meas t ht).mul (continuous_wallBlockWeight ha hN Δ₀
            (extInterp y y' t)).measurable).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (wallBlockWeight_nonneg ha hN Δ₀ (extInterp_mem_extWeylChamber hy hy' (ht_sub ht)) u)]
        exact mul_le_mul_of_nonneg_right (hF_bd t ht u)
          (wallBlockWeight_nonneg ha hN Δ₀ (extInterp_mem_extWeylChamber hy hy' (ht_sub ht)) u)
      have hi2 : IntegrableOn (fun u ↦ F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u)
          (closedBox K A B) := by
        refine Integrable.mono'
          ((continuous_wallBlockWeight ha hN Δ₀ (extInterp y y' t)).continuousOn
            |>.integrableOn_compact (isCompact_closedBox K A B) |>.const_mul M_F)
          ((hF_meas s₀ ⟨hs₀.1.le, hs₀.2.le⟩).mul (continuous_wallBlockWeight ha hN Δ₀
            (extInterp y y' t)).measurable).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (wallBlockWeight_nonneg ha hN Δ₀ (extInterp_mem_extWeylChamber hy hy' (ht_sub ht)) u)]
        exact mul_le_mul_of_nonneg_right (hF_bd s₀ ⟨hs₀.1.le, hs₀.2.le⟩ u)
          (wallBlockWeight_nonneg ha hN Δ₀ (extInterp_mem_extWeylChamber hy hy' (ht_sub ht)) u)
      rw [hbox_t, hbox_tf]
      have hsub_int : (∫ u in closedBox K A B,
            F t u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) -
          (∫ u in closedBox K A B,
            F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) =
          ∫ u in closedBox K A B,
            (F t u - F s₀ u) * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u := by
        rw [← integral_sub hi1 hi2]
        refine setIntegral_congr_fun (measurableSet_closedBox K A B) fun u _ ↦ by ring
      have heq_dq : ((∫ u in closedBox K A B,
              F t u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) -
            ∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
              (extInterp y y' s₀ (blockRightIdx hN)),
              F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u) / (t - s₀) =
          (t - s₀)⁻¹ * ((∫ u in closedBox K A B,
              F t u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) -
            (∫ u in closedBox K A B,
              F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u)) +
          ((∫ u in closedBox K A B,
              F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' t) u) -
            ∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
              (extInterp y y' s₀ (blockRightIdx hN)),
              F s₀ u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u) / (t - s₀) := by ring
      rw [heq_dq, hsub_int]
    have hbox_dF : ∫ u in closedBox K A B,
        dF u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u =
        ∫ u in closedBox K (extInterp y y' s₀ (blockLeftIdx ha hN))
          (extInterp y y' s₀ (blockRightIdx hN)),
          dF u * wallBlockWeight ha hN Δ₀ (extInterp y y' s₀) u :=
      setIntegral_mul_wallBlockWeight_eq_box ha hN Δ₀ (extInterp y y' s₀)
        (hA_le s₀ ⟨hs₀.1.le, hs₀.2.le⟩) (hB_ge s₀ ⟨hs₀.1.le, hs₀.2.le⟩) dF
    rw [← hbox_dF]
    exact (hdiff_dq.add (hasDerivAt_iff_tendsto_slope.mp hfixed)).congr'
      (hsplit.mono fun _ h ↦ h.symm)
  rw [wallBlockZ_def] at hZ_pos
  have hquot := hnum_deriv.div hden hZ_pos.ne'
  refine (hquot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [wallBlockExpect_def, wallBlockZ_def]; rfl
  · rw [wallBlockZ_def]

/-! ### 2. Unnormalized covariance + energy-derivative cancellation for `blockResProd` -/

private lemma exists_uniform_bound_on_block_intervals_res {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    {ψ : ℝ → ℝ}
    (hψ_cont : ∀ k : Fin K, ContinuousOn ψ
      (Icc (classicalIncLoc N (blockIdx h k) - Δ₀)
        (classicalIncLoc N (blockIdx h k) + Δ₀))) :
    ∃ M ≥ (0 : ℝ), ∀ k : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx h k)| < Δ₀ → |ψ t| ≤ M := by
  have hfin : ∀ k : Fin K, ∃ M : ℝ, ∀ t ∈ Icc
      (classicalIncLoc N (blockIdx h k) - Δ₀)
      (classicalIncLoc N (blockIdx h k) + Δ₀), |ψ t| ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ_cont k)
    exact ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩
  choose M hM using hfin
  refine ⟨∑ k : Fin K, max (M k) 0, Finset.sum_nonneg fun k _ ↦ le_max_right _ _, fun k t ht ↦ ?_⟩
  have hm := abs_lt.mp ht
  exact (hM k t ⟨by linarith, by linarith⟩).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (fun i _ ↦ le_max_right (M i) 0)
      (Finset.mem_univ k)))

private lemma integrableOn_mul_of_bounded_cont_res {K : ℕ} {a b : ℝ}
    {F H w : (Fin K → ℝ) → ℝ} (hF_cont : ContinuousOn F (closedBox K a b))
    {M_F : ℝ} (hF_bd : ∀ u, |F u| ≤ M_F)
    (hHw : IntegrableOn (fun u ↦ H u * w u) (closedBox K a b)) :
    IntegrableOn (fun u ↦ F u * H u * w u) (closedBox K a b) := by
  have hrew : (fun u ↦ F u * H u * w u) = fun u ↦ F u * (H u * w u) :=
    funext fun u ↦ mul_assoc _ _ _
  rw [hrew]
  refine Integrable.mono' (hHw.norm.const_mul M_F)
    ((hF_cont.aestronglyMeasurable (measurableSet_closedBox K a b)).mul hHw.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hF_bd u) (norm_nonneg _)

private lemma blockDiscreteOp_eq_discreteOp0_res {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ φ' φ'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K) :
    blockDiscreteOp y φ φ' φ'' u k = discreteOp0 y φ φ' φ'' u k := by
  rw [blockDiscreteOp_def, discreteOp0_def]

theorem abs_cov_deriv_blockResProd_le {N a K k : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (hK1 : 1 ≤ K) (hk1 : 1 ≤ k) {Δ₀ : ℝ} (hΔ : 0 < Δ₀)
    {y y' : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : Fin k → ℝ} {ρ₀ η M R : ℝ} (hρ : 0 < ρ₀) (hη : 0 < η) (hM : 0 < M)
    (hx : ∀ r, |x r| ≤ R) (E' E_dot : ℝ)
    {φ φ' φ'' b b' b'' : ℝ → ℝ}
    (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    (hb_m : Measurable b) (hb'_m : Measurable b')
    (hφ_cont : ∀ j : Fin K, ContinuousOn φ
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)))
    (hφ_deriv : ∀ j : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀),
      HasDerivAt φ (φ' t) t)
    (hφ'_cont : ∀ j : Fin K, ContinuousOn φ'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)))
    (hφ'_deriv : ∀ j : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀),
      HasDerivAt φ' (φ'' t) t)
    (hb_cont : ∀ j : Fin K, ContinuousOn b
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)))
    (hb_deriv : ∀ j : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀),
      HasDerivAt b (b' t) t)
    (hb'_cont : ∀ j : Fin K, ContinuousOn b'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)))
    (hb'_deriv : ∀ j : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀),
      HasDerivAt b' (b'' t) t)
    (hdom_op : ∀ u ∈ rigidBlockDomain ha hN Δ₀ (extInterp y y' s), ∀ j : Fin K,
      |(∑ r : BlockExt N a K, (y' r - y r) / (u j - extInterp y y' s r) ^ 2) -
          discreteOp0 (extInterp y y' s) φ φ' φ'' u j| ≤
        discreteOp0 (extInterp y y' s) b b' b'' u j +
          ((1 / Δ₀ ^ 2) *
            wallPhiDeriv2 ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀) * b (u j) +
            (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀) *
                b' (u j)))
    {M_φ M_φ' B_int C_wall ε_step : ℝ} (hMφ : 0 ≤ M_φ) (hMφ' : 0 ≤ M_φ')
    (hBint : 0 ≤ B_int) (hCw : 0 ≤ C_wall) (hε_step : 0 ≤ ε_step)
    (hCw_bd : ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall)
    (hφ_bd : ∀ j : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ t| ≤ M_φ)
    (hφ_diff : ∀ u ∈ rigidBlockDomain ha hN Δ₀ (extInterp y y' s),
      ∀ j ∈ blkInSet K, |φ (u j) - E_dot| ≤ M_φ' * |u j - E'| + ε_step)
    (hb_int : ∀ u ∈ rigidBlockDomain ha hN Δ₀ (extInterp y y' s),
      ∀ j ∈ blkInSet K, b (u j) ≤ B_int) :
    let y_s := extInterp y y' s
    let box := closedBox K (y_s (blockLeftIdx ha hN)) (y_s (blockRightIdx hN))
    let w := wallBlockWeight ha hN Δ₀ y_s
    let Z := wallBlockZ ha hN Δ₀ y_s
    let F := blockResProd ρ₀ N K k x η M E'
    let dF : (Fin K → ℝ) → ℝ := fun u ↦
      -(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u) * E_dot
    let M_F : ℝ := ((4 / 3 : ℝ) * M) ^ k
    let P_sum : ℝ :=
      2 * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * (ρ₀ / η) + 8 * (η / ρ₀)) +
        (R / ρ₀) * ((2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) *
          (ρ₀ ^ 2 / η ^ 2) + 8)
    let C_sum : ℝ :=
      (2 * ((Nat.ceil (4 * (N : ℝ) * Δ₀) + 1 : ℕ) : ℝ) + 1) * ((N : ℝ) * ρ₀ ^ 2 / η ^ 2) +
        8 * (N : ℝ)
    |((∫ u in box, dF u * w u) + ∫ u in box, F u * extForce y y' s u * w u) * Z -
      (∫ u in box, F u * w u) * (∫ u in box, extForce y y' s u * w u)| ≤
      (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
        (ε_step + B_int) * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) * Z ^ 2 +
        2 * M_F * Z * ((K : ℝ) * (M_φ / Δ₀) * C_wall * (condBlockZ ha hN y_s).toReal *
          (goeCondBlockMeasure ha hN y_s).real
            {u : Fin K → ℝ | ∃ j : Fin K,
              Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}) := by
  intro y_s box w Z F dF M_F P_sum C_sum
  have _ := hk1
  have hN1 : 1 ≤ N := by omega
  have hy_s : y_s ∈ extWeylChamber N a K := extInterp_mem_extWeylChamber hy hy' hs
  have hyLR : y_s (blockLeftIdx ha hN) ≤ y_s (blockRightIdx hN) := by
    have hext := extWeylChamber_def N a K ▸ hy_s
    have hlt : (blockLeftIdx ha hN).1 < (blockRightIdx hN).1 := by
      rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega
    exact (hext _ _ hlt).le
  have hZ_eq : Z = ∫ u in box, w u := wallBlockZ_def ha hN Δ₀ y_s
  have hZ_nn : 0 ≤ Z := by
    rw [hZ_eq]
    exact setIntegral_nonneg (measurableSet_closedBox K _ _)
      fun u _ ↦ wallBlockWeight_nonneg ha hN Δ₀ hy_s u
  have hw_int : IntegrableOn w box :=
    (continuous_wallBlockWeight ha hN Δ₀ y_s).continuousOn.integrableOn_compact
      (isCompact_closedBox K _ _)
  have hF_cont : Continuous F :=
    (continuous_blockResProd ρ₀ N K k x hη.ne' hM.ne').comp (continuous_const.prodMk continuous_id)
  have hF_bd : ∀ u, |F u| ≤ M_F := fun u ↦ abs_blockResProd_le hρ.le hη.le hM N K k x E' u
  have hMF_nn : 0 ≤ M_F := by dsimp only [M_F]; positivity
  have hd_cont : ∀ j : Fin K, Continuous (blockResProdDeriv ρ₀ N K k x η M E' j) := fun j ↦
    (continuous_blockResProdDeriv ρ₀ N K k x hη.ne' hM.ne' j).comp
      (continuous_const.prodMk continuous_id)
  have hdF_cont : Continuous dF :=
    (continuous_finsetSum _ fun j _ ↦ hd_cont j).neg.mul continuous_const
  obtain ⟨M₁φ, hM₁φ, hφ'_bd⟩ :=
    exists_uniform_bound_on_block_intervals_res (le_of_lt hN) Δ₀ hφ'_cont
  obtain ⟨M₀b, hM₀b, hb_bd⟩ :=
    exists_uniform_bound_on_block_intervals_res (le_of_lt hN) Δ₀ hb_cont
  obtain ⟨M₁b, hM₁b, hb'_bd⟩ :=
    exists_uniform_bound_on_block_intervals_res (le_of_lt hN) Δ₀ hb'_cont
  set H₁ : (Fin K → ℝ) → ℝ := fun u ↦ -blockDivRig (le_of_lt hN) Δ₀ y_s φ φ' u
  set H₂ : (Fin K → ℝ) → ℝ := fun u ↦ blockDivWall (le_of_lt hN) Δ₀ φ u
  set H₃ : (Fin K → ℝ) → ℝ := fun u ↦ extForce y y' s u + blockDiv0 y_s φ φ' u
  have hsplit : ∀ u, extForce y y' s u = H₁ u + H₂ u + H₃ u := fun u ↦
    extForce_three_term_decomp (le_of_lt hN) Δ₀ y y' s φ φ' u
  have hH₁_int : IntegrableOn (fun u ↦ H₁ u * w u) box := by
    have h := (integrableOn_blockDivRig_mul_wallBlockWeight ha hN hΔ hy_s hφ_m hφ'_m
      hMφ hM₁φ hφ_bd hφ'_bd).neg
    refine h.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [Pi.neg_apply, H₁, w]; ring
  have hH₂_int : IntegrableOn (fun u ↦ H₂ u * w u) box :=
    integrableOn_blockDivWall_mul_wallBlockWeight ha hN hΔ hy_s hφ_m hMφ hφ_bd
  have hH₃_int : IntegrableOn (fun u ↦ H₃ u * w u) box := by
    have h1 := integrableOn_extForce_mul_wallBlockWeight ha hN hΔ hy_s le_rfl le_rfl
    have h2 := integrableOn_blockDiv0_mul_wallBlockWeight ha hN hΔ hy_s hφ_m hφ'_m
      hMφ hM₁φ hφ_bd hφ'_bd
    refine (h1.add h2).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [Pi.add_apply, H₃, w]; ring
  have hFH₁_int := integrableOn_mul_of_bounded_cont_res hF_cont.continuousOn hF_bd hH₁_int
  have hFH₂_int := integrableOn_mul_of_bounded_cont_res hF_cont.continuousOn hF_bd hH₂_int
  have hFH₃_int := integrableOn_mul_of_bounded_cont_res hF_cont.continuousOn hF_bd hH₃_int
  have hdFw_int : IntegrableOn (fun u ↦ dF u * w u) box :=
    (hdF_cont.mul (continuous_wallBlockWeight ha hN Δ₀ y_s)).continuousOn.integrableOn_compact
      (isCompact_closedBox K _ _)
  have hsum_F : ∫ u in box, F u * extForce y y' s u * w u =
      (∫ u in box, F u * H₁ u * w u) + (∫ u in box, F u * H₂ u * w u) +
        (∫ u in box, F u * H₃ u * w u) := by
    have h12 : IntegrableOn (fun u ↦ F u * H₁ u * w u + F u * H₂ u * w u) box :=
      hFH₁_int.add hFH₂_int
    have heq : (fun u ↦ F u * extForce y y' s u * w u) =
        fun u ↦ (F u * H₁ u * w u + F u * H₂ u * w u) + F u * H₃ u * w u := by
      funext u; rw [hsplit u]; ring
    rw [heq, integral_add h12 hFH₃_int, integral_add hFH₁_int hFH₂_int]
  have hsum_H : ∫ u in box, extForce y y' s u * w u =
      (∫ u in box, H₁ u * w u) + (∫ u in box, H₂ u * w u) +
        (∫ u in box, H₃ u * w u) := by
    have h12 : IntegrableOn (fun u ↦ H₁ u * w u + H₂ u * w u) box := hH₁_int.add hH₂_int
    have heq : (fun u ↦ extForce y y' s u * w u) =
        fun u ↦ (H₁ u * w u + H₂ u * w u) + H₃ u * w u := by
      funext u; rw [hsplit u]; ring
    rw [heq, integral_add h12 hH₃_int, integral_add hH₁_int hH₂_int]
  set cov1 : ℝ := (∫ u in box, F u * H₁ u * w u) * Z -
    (∫ u in box, F u * w u) * (∫ u in box, H₁ u * w u)
  set term1 : ℝ := (∫ u in box, dF u * w u) * Z + cov1
  set cov2 : ℝ := (∫ u in box, F u * H₂ u * w u) * Z -
    (∫ u in box, F u * w u) * (∫ u in box, H₂ u * w u)
  set cov3 : ℝ := (∫ u in box, F u * H₃ u * w u) * Z -
    (∫ u in box, F u * w u) * (∫ u in box, H₃ u * w u)
  have hcov_eq : ((∫ u in box, dF u * w u) + ∫ u in box, F u * extForce y y' s u * w u) * Z -
      (∫ u in box, F u * w u) * (∫ u in box, extForce y y' s u * w u) =
      term1 + cov2 + cov3 := by
    rw [hsum_F, hsum_H]; dsimp only [term1, cov1, cov2, cov3]; ring
  -- Term 1: `∫ dF * w * Z + cov1 = (∫ ∑ j, d_j * (φ(u_j) - E_dot) * w) * Z`
  obtain ⟨C_coord, hC_nn, hC_sum, hC_bd⟩ := exists_coord_bound_blockResProdDeriv hN1 hK1
    (le_of_lt hN) x hρ hη hM hΔ E'
  have hterm1 : |term1| ≤
      (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
        ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) * Z ^ 2 := by
    have hibp := cov_neg_blockDivRig_eq ha hN hΔ hy_s
      (F := F) (dF := fun j u ↦ blockResProdDeriv ρ₀ N K k x η M E' j u)
      hF_cont.continuousOn
      (fun u _ j ↦ hasDerivAt_blockResProd_coord ρ₀ N K k x hη.ne' hM.ne' E' u j)
      (fun j ↦ (hd_cont j).continuousOn)
      hφ_m hφ'_m hφ_cont hφ_deriv hφ'_cont
    have hcov1_eq : cov1 = (∫ u in box,
        (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * φ (u j)) * w u) * Z := hibp
    have hcancel_int : (∫ u in box, dF u * w u) +
        (∫ u in box, (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * φ (u j)) * w u) =
        ∫ u in box, (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u *
          (φ (u j) - E_dot)) * w u := by
      have hpair_int : IntegrableOn (fun u ↦
          (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * φ (u j)) * w u) box := by
        have hrew : (fun u ↦ (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u *
            φ (u j)) * w u) =
            fun u ↦ ∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * φ (u j) * w u := by
          funext u; rw [Finset.sum_mul]
        rw [hrew]
        refine integrable_finsetSum _ fun j _ ↦ ?_
        obtain ⟨Md, hMd⟩ := (isCompact_closedBox K _ _).exists_bound_of_continuousOn
          (hd_cont j).continuousOn
        refine Integrable.mono' (hw_int.const_mul (max Md 0 * M_φ))
          ((((hd_cont j).continuousOn.aestronglyMeasurable (measurableSet_closedBox K _ _)).mul
            (hφ_m.comp (measurable_pi_apply j)).aestronglyMeasurable).mul
            (continuous_wallBlockWeight ha hN Δ₀ y_s).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (measurableSet_closedBox K _ _)] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
        by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
        · have h := hMd u hu; rw [Real.norm_eq_abs] at h
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (h.trans (le_max_left _ _))
              (hφ_bd j (u j) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) j))
              (abs_nonneg _) (le_max_right _ _))
            (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
        · dsimp only [w]
          rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx, mul_zero, mul_zero,
            mul_zero]
      rw [← integral_add hdFw_int hpair_int]
      refine setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ ?_
      dsimp only [dF]
      rw [← add_mul]
      congr 1
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hdiff_int : IntegrableOn (fun u ↦
        (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * (φ (u j) - E_dot)) * w u) box := by
      have hrew : (fun u ↦ (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u *
          (φ (u j) - E_dot)) * w u) =
          fun u ↦ (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * φ (u j)) * w u +
            dF u * w u := by
        funext u; dsimp only [dF]
        have : ∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * (φ (u j) - E_dot) =
            (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * φ (u j)) +
            (-(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u) * E_dot) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        rw [this, add_mul]
      have hpair_int : IntegrableOn (fun u ↦
          (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * φ (u j)) * w u) box := by
        have hrew2 : (fun u ↦ (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u *
            φ (u j)) * w u) =
            fun u ↦ ∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * φ (u j) * w u := by
          funext u; rw [Finset.sum_mul]
        rw [hrew2]
        refine integrable_finsetSum _ fun j _ ↦ ?_
        obtain ⟨Md, hMd⟩ := (isCompact_closedBox K _ _).exists_bound_of_continuousOn
          (hd_cont j).continuousOn
        refine Integrable.mono' (hw_int.const_mul (max Md 0 * M_φ))
          ((((hd_cont j).continuousOn.aestronglyMeasurable (measurableSet_closedBox K _ _)).mul
            (hφ_m.comp (measurable_pi_apply j)).aestronglyMeasurable).mul
            (continuous_wallBlockWeight ha hN Δ₀ y_s).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (measurableSet_closedBox K _ _)] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
        by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
        · have h := hMd u hu; rw [Real.norm_eq_abs] at h
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (h.trans (le_max_left _ _))
              (hφ_bd j (u j) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) j))
              (abs_nonneg _) (le_max_right _ _))
            (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
        · dsimp only [w]
          rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx, mul_zero, mul_zero,
            mul_zero]
      rw [hrew]; exact hpair_int.add hdFw_int
    have hpt1 : ∀ u ∈ box,
        ‖(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * (φ (u j) - E_dot)) * w u‖ ≤
          (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
            ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) * w u := fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
      by_cases hdom : u ∈ rigidBlockDomain ha hN Δ₀ y_s
      · have hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀ :=
          (rigidBlockDomain_def ha hN Δ₀ y_s ▸ hdom).2
        have hsum_d_bd : ∑ j : Fin K, |blockResProdDeriv ρ₀ N K k x η M E' j u| ≤
            (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum := by
          calc ∑ j : Fin K, |blockResProdDeriv ρ₀ N K k x η M E' j u|
              ≤ ∑ j : Fin K, C_coord j := Finset.sum_le_sum fun j _ ↦ hC_bd u hbx j
            _ ≤ (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum := hC_sum
        have hsum_bd : |∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * (φ (u j) - E_dot)| ≤
            M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
              ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) := by
          calc |∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u * (φ (u j) - E_dot)|
              ≤ ∑ j : Fin K, |blockResProdDeriv ρ₀ N K k x η M E' j u * (φ (u j) - E_dot)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin K, (M_φ' * (|u j - E'| * |blockResProdDeriv ρ₀ N K k x η M E' j u|) +
                  ε_step * |blockResProdDeriv ρ₀ N K k x η M E' j u|) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                by_cases hj : j ∈ blkInSet K
                · rw [abs_mul]
                  calc |blockResProdDeriv ρ₀ N K k x η M E' j u| * |φ (u j) - E_dot|
                      ≤ |blockResProdDeriv ρ₀ N K k x η M E' j u| *
                          (M_φ' * |u j - E'| + ε_step) :=
                        mul_le_mul_of_nonneg_left (hφ_diff u hdom j hj) (abs_nonneg _)
                    _ = M_φ' * (|u j - E'| * |blockResProdDeriv ρ₀ N K k x η M E' j u|) +
                          ε_step * |blockResProdDeriv ρ₀ N K k x η M E' j u| := by ring
                · have hzero : blockResProdDeriv ρ₀ N K k x η M E' j u = 0 := by
                    rw [blockResProdDeriv_def, ite_eq_right hj]
                  simp [hzero]
            _ = M_φ' * (∑ j : Fin K, |u j - E'| * |blockResProdDeriv ρ₀ N K k x η M E' j u|) +
                  ε_step * (∑ j : Fin K, |blockResProdDeriv ρ₀ N K k x η M E' j u|) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ ≤ M_φ' * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum) +
                  ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left
                    (sum_abs_sub_mul_blockResProdDeriv_le hN1 hK1 (le_of_lt hN) hρ hη hM hΔ hx E'
                      hbx) hMφ')
                  (mul_le_mul_of_nonneg_left hsum_d_bd hε_step)
            _ = M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
                  ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) := by ring
        exact mul_le_mul_of_nonneg_right hsum_bd (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
      · dsimp only [w]; rw [wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hdom, mul_zero, mul_zero]
    have hterm1_eq : term1 = (∫ u in box, (∑ j : Fin K,
        blockResProdDeriv ρ₀ N K k x η M E' j u * (φ (u j) - E_dot)) * w u) * Z := by
      dsimp only [term1]
      rw [hcov1_eq, ← add_mul, hcancel_int]
    rw [hterm1_eq, abs_mul, abs_of_nonneg hZ_nn]
    have hint_le : |∫ u in box, (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u *
          (φ (u j) - E_dot)) * w u| ≤
        (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
          ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) * Z := by
      calc |∫ u in box, _ * w u|
          ≤ ∫ u in box, ‖(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u *
              (φ (u j) - E_dot)) * w u‖ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun u ↦ (∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M E' j u *
                (φ (u j) - E_dot)) * w u)
        _ ≤ ∫ u in box, (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
              ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) * w u :=
            setIntegral_mono_on hdiff_int.norm (hw_int.const_mul _)
              (measurableSet_closedBox K _ _) hpt1
        _ = (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
              ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) * Z := by
            rw [hZ_eq]; exact integral_const_mul _ _
    calc |∫ u in box, _ * w u| * Z
        ≤ ((M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
            ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) * Z) * Z :=
          mul_le_mul_of_nonneg_right hint_le hZ_nn
      _ = (M_φ' * (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * P_sum +
            ε_step * ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum)) * Z ^ 2 := by ring
  -- Term 2: `blockDivWall φ`
  have hterm2 : |cov2| ≤ 2 * M_F * Z * ((K : ℝ) * (M_φ / Δ₀) * C_wall *
      (condBlockZ ha hN y_s).toReal * (goeCondBlockMeasure ha hN y_s).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}) := by
    have hFw_le : |∫ u in box, F u * w u| ≤ M_F * Z := by
      have hFw_int : IntegrableOn (fun u ↦ F u * w u) box :=
        (hF_cont.mul (continuous_wallBlockWeight ha hN Δ₀ y_s)).continuousOn.integrableOn_compact
          (isCompact_closedBox K _ _)
      calc |∫ u in box, F u * w u|
          ≤ ∫ u in box, ‖F u * w u‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun u ↦ F u * w u)
        _ ≤ ∫ u in box, M_F * w u :=
            setIntegral_mono_on hFw_int.norm (hw_int.const_mul M_F)
              (measurableSet_closedBox K _ _) fun u _ ↦ by
                rw [Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
                exact mul_le_mul_of_nonneg_right (hF_bd u)
                  (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
        _ = M_F * Z := by rw [hZ_eq]; exact integral_const_mul _ _
    have hH2_abs_le : |∫ u in box, H₂ u * w u| ≤ ∫ u in box, |H₂ u| * w u := by
      calc |∫ u in box, H₂ u * w u|
          ≤ ∫ u in box, ‖H₂ u * w u‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun u ↦ H₂ u * w u)
        _ = ∫ u in box, |H₂ u| * w u :=
            setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
    have hFH2_abs_le : |∫ u in box, F u * H₂ u * w u| ≤ M_F * ∫ u in box, |H₂ u| * w u := by
      have hH2_norm_eq : (fun u ↦ ‖H₂ u * w u‖) = fun u ↦ |H₂ u| * w u := funext fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
      have habs_int : IntegrableOn (fun u ↦ |H₂ u| * w u) box := by
        rw [← hH2_norm_eq]; exact hH₂_int.norm
      calc |∫ u in box, F u * H₂ u * w u|
          ≤ ∫ u in box, ‖F u * H₂ u * w u‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun u ↦ F u * H₂ u * w u)
        _ ≤ ∫ u in box, M_F * (|H₂ u| * w u) :=
            setIntegral_mono_on hFH₂_int.norm (habs_int.const_mul M_F)
              (measurableSet_closedBox K _ _) fun u _ ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
                calc |F u| * |H₂ u| * w u ≤ M_F * |H₂ u| * w u :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hF_bd u)
                        (abs_nonneg _)) (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
                  _ = M_F * (|H₂ u| * w u) := by ring
        _ = M_F * ∫ u in box, |H₂ u| * w u := integral_const_mul _ _
    have hH2_eq_abs : ∫ u in box, |H₂ u| * w u =
        ∫ u in box, |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
          wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| * w u := by
      refine setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ ?_
      congr 1
      dsimp only [H₂]
      rw [blockDivWall_def]
      have hneg : (∑ j : Fin K, φ (u j) * blockScoreWall (le_of_lt hN) Δ₀ u j) =
          -(∑ j : Fin K, φ (u j) * (1 / Δ₀) *
            wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockScoreWall_def]; ring
      rw [hneg, abs_neg]
    have hwall_bd := setIntegral_abs_wallDiv_le ha hN hΔ hy_s hCw hCw_bd hφ_m hMφ hφ_bd
    have hcov2_bd : |cov2| ≤ 2 * M_F * Z * ∫ u in box, |H₂ u| * w u := by
      dsimp only [cov2]
      calc |(∫ u in box, F u * H₂ u * w u) * Z -
              (∫ u in box, F u * w u) * (∫ u in box, H₂ u * w u)|
          ≤ |(∫ u in box, F u * H₂ u * w u) * Z| +
              |(∫ u in box, F u * w u) * (∫ u in box, H₂ u * w u)| := abs_sub _ _
        _ = |∫ u in box, F u * H₂ u * w u| * Z +
              |∫ u in box, F u * w u| * |∫ u in box, H₂ u * w u| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hZ_nn]
        _ ≤ (M_F * ∫ u in box, |H₂ u| * w u) * Z +
              (M_F * Z) * ∫ u in box, |H₂ u| * w u :=
            add_le_add (mul_le_mul_of_nonneg_right hFH2_abs_le hZ_nn)
              (mul_le_mul hFw_le hH2_abs_le (abs_nonneg _) (mul_nonneg hMF_nn hZ_nn))
        _ = 2 * M_F * Z * ∫ u in box, |H₂ u| * w u := by ring
    exact hcov2_bd.trans (by
      rw [hH2_eq_abs]
      exact mul_le_mul_of_nonneg_left hwall_bd (by positivity))
  -- Term 3: `extForce + blockDiv0 φ` via `HolleyFKG` sandwich with `C_in` linear envelope
  have hterm3 : |cov3| ≤ ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) * B_int * Z ^ 2 := by
    obtain ⟨C, hC_nn, hC_sum, hC_bd⟩ := exists_coord_bound_blockResProdDeriv hN1 hK1 (le_of_lt hN)
      x hρ hη hM hΔ E'
    let C_in : Fin K → ℝ := fun j ↦ if j ∈ blkInSet K then C j else 0
    have hCin_nn : ∀ j, 0 ≤ C_in j := fun j ↦ by
      dsimp only [C_in]; split_ifs <;> [exact hC_nn j; exact le_rfl]
    have hCin_bd : ∀ u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀, ∀ j : Fin K,
        |blockResProdDeriv ρ₀ N K k x η M E' j u| ≤ C_in j := fun u hu j ↦ by
      dsimp only [C_in]
      by_cases hj : j ∈ blkInSet K
      · simp only [ite_eq_left hj]; exact hC_bd u hu j
      · have hzero : blockResProdDeriv ρ₀ N K k x η M E' j u = 0 := by
          rw [blockResProdDeriv_def, ite_eq_right hj]
        simp [hj, hzero]
    set Ω := rigidBlockDomain ha hN Δ₀ y_s
    let M_env : (Fin K → ℝ) → ℝ := fun u ↦ ∑ j : Fin K, C_in j * u j
    let W : (Fin K → ℝ) → ℝ := fun u ↦ -blockDivRig (le_of_lt hN) Δ₀ y_s b b' u
    have hM_cont : Continuous M_env :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    have hM_deriv : ∀ u : Fin K → ℝ, ∀ j : Fin K,
        HasDerivAt (fun t : ℝ ↦ M_env (Function.update u j t)) (C_in j) (u j) := fun u j ↦ by
      have hsplit : (fun t : ℝ ↦ M_env (Function.update u j t)) =
          fun t ↦ C_in j * t + ∑ i ∈ Finset.univ.erase j, C_in i * u i := by
        funext t; dsimp only [M_env]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hsplit]
      exact (((hasDerivAt_id' (u j)).const_mul (C_in j)).add_const _).congr_deriv (by ring)
    obtain ⟨CM_raw, hCM_raw⟩ :=
      (isCompact_closedBox K _ _).exists_bound_of_continuousOn hM_cont.continuousOn
    have hM_bd : ∀ u ∈ Ω, |M_env u| ≤ max CM_raw 0 := fun u hu ↦ by
      have hsub := rigidBlockDomain_subset_closedBox ha hN Δ₀ y_s le_rfl le_rfl hu
      have h := hCM_raw u hsub; rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    have hMpF_mono : MonotoneOn (fun u ↦ M_env u + F u) Ω :=
      monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg ha hN
        (df := fun j u ↦ C_in j + blockResProdDeriv ρ₀ N K k x η M E' j u)
        (fun u _ j ↦ (hM_deriv u j).fun_add
          (hasDerivAt_blockResProd_coord ρ₀ N K k x hη.ne' hM.ne' E' u j))
        (fun u hu j ↦ by
          have habs := hCin_bd u (rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu).2 j
          linarith [(abs_le.mp habs).1])
    have hMmF_mono : MonotoneOn (fun u ↦ M_env u - F u) Ω :=
      monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg ha hN
        (df := fun j u ↦ C_in j - blockResProdDeriv ρ₀ N K k x η M E' j u)
        (fun u _ j ↦ (hM_deriv u j).fun_sub
          (hasDerivAt_blockResProd_coord ρ₀ N K k x hη.ne' hM.ne' E' u j))
        (fun u hu j ↦ by
          have habs := hCin_bd u (rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu).2 j
          linarith [(abs_le.mp habs).2])
    have hH₃_cont : ContinuousOn H₃ Ω := by
      refine ((continuousOn_extForce ha hN hy_s).mono (by
        dsimp only [Ω]; rw [rigidBlockDomain_def]; exact Set.inter_subset_left)).add ?_
      exact continuousOn_blockDiv0 ha hN hy_s
        (fun j ↦ (hφ_cont j).mono Ioo_subset_Icc_self)
        (fun j ↦ (hφ'_cont j).mono Ioo_subset_Icc_self)
    have hW_cont : ContinuousOn W Ω :=
      (continuousOn_blockDivRig ha hN hΔ hy_s
        (fun j ↦ (hb_cont j).mono Ioo_subset_Icc_self)
        (fun j ↦ (hb'_cont j).mono Ioo_subset_Icc_self)).neg
    have hH₃_deriv : ∀ u ∈ Ω, ∀ j : Fin K,
        HasDerivAt (fun t : ℝ ↦ H₃ (Function.update u j t))
          ((∑ r : BlockExt N a K, (y' r - y r) / (u j - y_s r) ^ 2) -
            discreteOp0 y_s φ φ' φ'' u j) (u j) := by
      intro u hu j
      have hu' : u ∈ blockChamber K (y_s (blockLeftIdx ha hN)) (y_s (blockRightIdx hN)) ∩
          rigidBlockBox N a K (le_of_lt hN) Δ₀ := rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu
      have huj_mem : u j ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀) := by
        have hlt := abs_lt.mp ((rigidBlockBox_def _ _ _ _ _ ▸ hu'.2) j)
        exact ⟨by linarith, by linarith⟩
      have hd1 := hasDerivAt_extForce_coord ha hN hy_s hu'.1 j
      have hd2 := (hasDerivAt_neg_blockDiv0_coord ha hN hy_s hu'.1 j
        (hφ_deriv j (u j) huj_mem) (hφ'_deriv j (u j) huj_mem)).fun_neg
      have hd2' : HasDerivAt (fun t : ℝ ↦ blockDiv0 y_s φ φ' (Function.update u j t))
          (-discreteOp0 y_s φ φ' φ'' u j) (u j) := by
        simpa only [neg_neg] using hd2
      exact (hd1.fun_add hd2').congr_deriv (by ring)
    have hW_deriv : ∀ u ∈ Ω, ∀ j : Fin K,
        HasDerivAt (fun t : ℝ ↦ W (Function.update u j t))
          (discreteOp0 y_s b b' b'' u j +
            ((1 / Δ₀ ^ 2) *
              wallPhiDeriv2 ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀) *
                b (u j) +
              (1 / Δ₀) *
                wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀) *
                b' (u j))) (u j) := by
      intro u hu j
      have hu' : u ∈ blockChamber K (y_s (blockLeftIdx ha hN)) (y_s (blockRightIdx hN)) ∩
          rigidBlockBox N a K (le_of_lt hN) Δ₀ := rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu
      have huj_mem : u j ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
          (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀) := by
        have hlt := abs_lt.mp ((rigidBlockBox_def _ _ _ _ _ ▸ hu'.2) j)
        exact ⟨by linarith, by linarith⟩
      exact hasDerivAt_neg_blockDivRig_coord ha hN hΔ hy_s hu j
        (hb_deriv j (u j) huj_mem) (hb'_deriv j (u j) huj_mem)
    have hWpH_mono : MonotoneOn (fun u ↦ W u + H₃ u) Ω :=
      monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg ha hN
        (fun u hu j ↦ (hW_deriv u hu j).fun_add (hH₃_deriv u hu j))
        (fun u hu j ↦ by
          have hd_le := hdom_op u hu j
          linarith [(abs_le.mp hd_le).1])
    have hWmH_mono : MonotoneOn (fun u ↦ W u - H₃ u) Ω :=
      monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg ha hN
        (fun u hu j ↦ (hW_deriv u hu j).fun_sub (hH₃_deriv u hu j))
        (fun u hu j ↦ by
          have hd_le := hdom_op u hu j
          linarith [(abs_le.mp hd_le).2])
    have hW_int : IntegrableOn (fun u ↦ W u * w u) box := by
      have h := (integrableOn_blockDivRig_mul_wallBlockWeight ha hN hΔ hy_s hb_m hb'_m
        hM₀b hM₁b hb_bd hb'_bd).neg
      refine h.congr (ae_of_all _ fun u ↦ ?_)
      dsimp only [Pi.neg_apply, W, w]; ring
    have hfkg := abs_cov_le_cov_of_monotone_sandwich hyLR
      (isOpen_rigidBlockDomain ha hN Δ₀ y_s)
      (fun u hu v hv ↦ rigidBlockDomain_sup_inf ha hN Δ₀ y_s hu hv)
      (continuous_wallBlockWeight ha hN Δ₀ y_s).continuousOn
      (fun u _ ↦ wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
      (fun u _ hnot ↦ wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hnot)
      (fun u _ v _ ↦ wallBlockWeight_logSupermodular ha hN Δ₀ hy_s u v)
      hF_cont.continuousOn hM_cont.continuousOn hH₃_cont hW_cont
      hMpF_mono hMmF_mono hWpH_mono hWmH_mono
      hMF_nn (le_max_right CM_raw 0) (fun u _ ↦ hF_bd u) hM_bd hH₃_int hW_int
    have hibp_M := cov_neg_blockDivRig_eq ha hN hΔ hy_s
      (F := M_env) (dF := fun j _ ↦ C_in j)
      hM_cont.continuousOn (fun u _ j ↦ hM_deriv u j) (fun _ ↦ continuousOn_const)
      hb_m hb'_m hb_cont hb_deriv hb'_cont
    have hb_pair_int : IntegrableOn
        (fun u ↦ (∑ j : Fin K, C_in j * b (u j)) * w u) box := by
      have hrew : (fun u ↦ (∑ j : Fin K, C_in j * b (u j)) * w u) =
          fun u ↦ ∑ j : Fin K, C_in j * b (u j) * w u := by
        funext u; rw [Finset.sum_mul]
      rw [hrew]
      refine integrable_finsetSum _ fun j _ ↦ ?_
      refine Integrable.mono' (hw_int.const_mul (C_in j * M₀b))
        (((measurable_const.mul (hb_m.comp (measurable_pi_apply j))).mul
          (continuous_wallBlockWeight ha hN Δ₀ y_s).measurable).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hCin_nn j),
        abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
      by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb_bd j (u j) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) j))
            (hCin_nn j))
          (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
      · dsimp only [w]
        rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx, mul_zero, mul_zero, mul_zero]
    have hMW_le : (∫ u in box, (∑ j : Fin K, C_in j * b (u j)) * w u) ≤
        ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) * B_int * Z := by
      calc (∫ u in box, (∑ j : Fin K, C_in j * b (u j)) * w u)
          ≤ ∫ u in box, ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) * B_int * w u :=
            setIntegral_mono_on hb_pair_int (hw_int.const_mul _)
              (measurableSet_closedBox K _ _) fun u _ ↦ by
                by_cases hdom : u ∈ Ω
                · have hsum_cb : ∑ j : Fin K, C_in j * b (u j) ≤
                      ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) * B_int := by
                    calc ∑ j : Fin K, C_in j * b (u j)
                        ≤ ∑ j : Fin K, C_in j * B_int :=
                          Finset.sum_le_sum fun j _ ↦ by
                            dsimp only [C_in]; split_ifs with hj
                            · exact mul_le_mul_of_nonneg_left (hb_int u hdom j hj) (hC_nn j)
                            · simp
                      _ = (∑ j : Fin K, C_in j) * B_int := (Finset.sum_mul _ _ _).symm
                      _ ≤ (∑ j : Fin K, C j) * B_int := by
                          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) hBint
                          dsimp only [C_in]; split_ifs <;> [exact le_rfl; exact hC_nn j]
                      _ ≤ ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) * B_int :=
                          mul_le_mul_of_nonneg_right hC_sum hBint
                  exact mul_le_mul_of_nonneg_right hsum_cb (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
                · dsimp only [w]
                  rw [wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hdom, mul_zero, mul_zero]
        _ = ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) * B_int * Z := by
            rw [hZ_eq]; exact integral_const_mul _ _
    have hfkg' : |cov3| ≤ (∫ u in box, M_env u * W u * w u) * Z -
        (∫ u in box, M_env u * w u) * (∫ u in box, W u * w u) := by
      dsimp only [cov3]; rw [hZ_eq]; exact hfkg
    calc |cov3|
        ≤ (∫ u in box, M_env u * W u * w u) * Z -
            (∫ u in box, M_env u * w u) * (∫ u in box, W u * w u) := hfkg'
      _ = (∫ u in box, (∑ j : Fin K, C_in j * b (u j)) * w u) * Z := hibp_M
      _ ≤ (((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) * B_int * Z) * Z :=
          mul_le_mul_of_nonneg_right hMW_le hZ_nn
      _ = ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * C_sum) * B_int * Z ^ 2 := by ring
  rw [hcov_eq]
  have htri : |term1 + cov2 + cov3| ≤ |term1| + |cov2| + |cov3| := by
    linarith [abs_add_le (term1 + cov2) cov3, abs_add_le term1 cov2]
  linarith

end ProbabilityTheory
