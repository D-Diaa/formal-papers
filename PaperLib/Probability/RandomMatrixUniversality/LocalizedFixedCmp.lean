/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.FixedEnergyCmp
public import PaperLib.Probability.RandomMatrixUniversality.BlockShiftInv

import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRigidity
import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierTuning
import PaperLib.Probability.RandomMatrixUniversality.BGG.FarFieldProfile
import PaperLib.Probability.RandomMatrixUniversality.BGG.TricomiKernel
import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylLocalized
import PaperLib.Probability.RandomMatrixUniversality.BlockShiftPot

/-!
# Superblock Disintegration and Rigidity Transfer for Localized Comparison

Supporting lemmas for localized fixed-energy comparison via superblock disintegration:

## Main definitions and results
- `subExtMerge`: merges a superblock exterior `BlockExt N A L → ℝ` with a local subblock
  exterior `BlockExt L off K → ℝ` into `BlockExt N (A + off) K → ℝ`.
- `integral_goeCondBlock_subblock_disintegration`: subblock disintegration for
  `goeCondBlockMeasure` on `[A, A + L)` into interior subblock `[A + off, A + off + K)` and
  local exterior `BlockExt L off K`.
- `abs_blockResProd_sub_energy_sharp_le`: sharp energy-Lipschitz estimate for `blockResProd`.
- `rigidity_tau_half_le_rigidityTol`, `subExtMerge_mem_extRigidEvent_of_rig`: rigidity transfer
  (`τ / 2 ↦ τ`) for `subExtMerge`.
- `farPhiInd_subExtMerge_abs_le`: quantitative `C_far` bound on `farPhiInd` for `subExtMerge`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Subblock exterior merge and disintegration -/

/-- Merge superblock exterior `z_big : BlockExt N A L → ℝ` and local subblock exterior
`y_loc : BlockExt L off K → ℝ` into `BlockExt N (A + off) K → ℝ`. -/
@[expose] def subExtMerge {N A L off K : ℕ} (_hL_sub : off + K < L) (_hNL : A + L < N)
    (z_big : BlockExt N A L → ℝ) (y_loc : BlockExt L off K → ℝ)
    (r : BlockExt N (A + off) K) : ℝ :=
  if h : A ≤ r.1.val ∧ r.1.val < A + L then
    y_loc ⟨⟨r.1.val - A, by omega⟩, by
      rcases r.2 with hr | hr
      · left; change r.1.val - A < off; omega
      · right; change off + K ≤ r.1.val - A; omega⟩
  else
    z_big ⟨r.1, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.subExtMerge`. -/
theorem subExtMerge_def {N A L off K : ℕ} (hL_sub : off + K < L) (hNL : A + L < N)
    (z_big : BlockExt N A L → ℝ) (y_loc : BlockExt L off K → ℝ)
    (r : BlockExt N (A + off) K) :
    subExtMerge hL_sub hNL z_big y_loc r =
      if h : A ≤ r.1.val ∧ r.1.val < A + L then
        y_loc ⟨⟨r.1.val - A, by omega⟩, by
          rcases r.2 with hr | hr
          · left; change r.1.val - A < off; omega
          · right; change off + K ≤ r.1.val - A; omega⟩
      else
        z_big ⟨r.1, by omega⟩ := rfl

private lemma measurable_subExtMerge {N A L off K : ℕ} (hL_sub : off + K < L)
    (hNL : A + L < N) (z_big : BlockExt N A L → ℝ) :
    Measurable (fun y_loc : BlockExt L off K → ℝ ↦ subExtMerge hL_sub hNL z_big y_loc) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  dsimp only [subExtMerge]
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

private lemma blockMerge_subBlock_eq {N A L off K : ℕ} (hL_sub : off + K < L) (hNL : A + L < N)
    (u : Fin K → ℝ) (y_loc : BlockExt L off K → ℝ) (z_big : BlockExt N A L → ℝ) :
    blockMerge (le_of_lt hNL) (blockMerge (le_of_lt hL_sub) u y_loc) z_big =
      blockMerge (by omega : (A + off) + K ≤ N) u (subExtMerge hL_sub hNL z_big y_loc) := by
  funext k
  simp only [blockMerge_def, subExtMerge]
  split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)

private lemma measurable_blockMerge_left {L off K : ℕ} (hL_sub : off + K < L)
    (y_loc : BlockExt L off K → ℝ) :
    Measurable (fun u : Fin K → ℝ ↦ blockMerge (le_of_lt hL_sub) u y_loc) := by
  have heq : (fun u : Fin K → ℝ ↦ blockMerge (le_of_lt hL_sub) u y_loc) =
      fun u ↦ (blockSplitEquiv (le_of_lt hL_sub)).symm (u, y_loc) :=
    funext fun u ↦ (blockSplitEquiv_symm_apply (le_of_lt hL_sub) (u, y_loc)).symm
  rw [heq]
  exact (blockSplitEquiv (le_of_lt hL_sub)).symm.measurable.comp
    (measurable_id.prodMk measurable_const)

private lemma extBlockWeight_pos_and_ne_top {N A L : ℕ} {z : BlockExt N A L → ℝ}
    (hz : z ∈ extWeylChamber N A L) :
    0 < extBlockWeight N A L z ∧ extBlockWeight N A L z ≠ ⊤ := by
  rw [extBlockWeight_def, Set.indicator_of_mem hz]
  rw [extWeylChamber_def] at hz
  refine ⟨ENNReal.ofReal_pos.mpr ?_, ENNReal.ofReal_ne_top⟩
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun p _ ↦ sub_pos.mpr (hz p.1.1 p.1.2 p.2))

lemma subExtMerge_mem_extWeylChamber_of_blockChamber {N A L off K : ℕ}
    (hA : 1 ≤ A) (hNL : A + L < N) (hL_sub : off + K < L)
    {z_big : BlockExt N A L → ℝ} (hz : z_big ∈ extWeylChamber N A L)
    {w : Fin L → ℝ}
    (hw : w ∈ blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL))) :
    subExtMerge hL_sub hNL z_big (fun r : BlockExt L off K ↦ w r.1) ∈
      extWeylChamber N (A + off) K := by
  rw [extWeylChamber_def] at hz ⊢
  rw [blockChamber_def] at hw
  intro p q hpq
  have hpq' : p.1.val < q.1.val := Fin.lt_def.mp hpq
  dsimp only [subExtMerge]
  split_ifs with hp hq hq2
  · exact hw.1 (Fin.lt_def.mpr (by dsimp; omega))
  · have hq_ge : A + L ≤ q.1.val := by
      rcases q.2 with h | h <;> omega
    have hw_R : w ⟨p.1.val - A, by omega⟩ < z_big (blockRightIdx hNL) := (hw.2 _).2
    rcases eq_or_lt_of_le hq_ge with h_eq | h_lt
    · have hbr : blockRightIdx hNL = ⟨q.1, by omega⟩ :=
        Subtype.ext (Fin.ext (by rw [blockRightIdx_def]; dsimp; exact h_eq))
      rwa [← hbr]
    · have hz_lt : z_big (blockRightIdx hNL) < z_big ⟨q.1, by omega⟩ :=
        hz _ _ (by rw [Fin.lt_def, blockRightIdx_def]; exact h_lt)
      exact hw_R.trans hz_lt
  · have hp_lt : p.1.val < A := by
      rcases p.2 with h | h <;> omega
    have hw_L : z_big (blockLeftIdx hA hNL) < w ⟨q.1.val - A, by omega⟩ := (hw.2 _).1
    have hp_le : p.1.val ≤ A - 1 := by omega
    rcases eq_or_lt_of_le hp_le with h_eq | h_lt
    · have hbl : blockLeftIdx hA hNL = ⟨p.1, by omega⟩ :=
        Subtype.ext (Fin.ext (by rw [blockLeftIdx_def]; dsimp; exact h_eq.symm))
      rwa [← hbl]
    · have hz_lt : z_big ⟨p.1, by omega⟩ < z_big (blockLeftIdx hA hNL) :=
        hz _ _ (by rw [Fin.lt_def, blockLeftIdx_def]; exact h_lt)
      exact hz_lt.trans hw_L
  · exact hz ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ hpq

private lemma condBlockWeight_subBlock_mul {N A L off K : ℕ}
    (hA : 1 ≤ A) (hNL : A + L < N) (hoff1 : 1 ≤ off) (hL_sub : off + K < L)
    (z_big : BlockExt N A L → ℝ) (u : Fin K → ℝ) (y_loc : BlockExt L off K → ℝ) :
    condBlockWeight hA hNL z_big (blockMerge (le_of_lt hL_sub) u y_loc) *
        extBlockWeight N A L z_big =
      condBlockWeight (by omega : 1 ≤ A + off) (by omega : (A + off) + K < N)
          (subExtMerge hL_sub hNL z_big y_loc) u *
        extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc) := by
  rw [← goeWeylWeight_blockMerge hA hNL (blockMerge (le_of_lt hL_sub) u y_loc) z_big,
    ← goeWeylWeight_blockMerge (by omega : 1 ≤ A + off) (by omega : (A + off) + K < N)
      u (subExtMerge hL_sub hNL z_big y_loc),
    blockMerge_subBlock_eq hL_sub hNL u y_loc z_big]

private lemma measurable_condBlockWeight_uncurry_lfc {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) :
    Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      condBlockWeight ha hN p.2 p.1) := by
  set S : Set ((Fin K → ℝ) × (BlockExt N a K → ℝ)) :=
    {p | p.1 ∈ blockChamber K (p.2 (blockLeftIdx ha hN)) (p.2 (blockRightIdx hN))}
  have hS_open : IsOpen S := by
    have heq : S = (Prod.fst ⁻¹' dysonWeylChamber K) ∩
        (⋂ j : Fin K, {p : (Fin K → ℝ) × (BlockExt N a K → ℝ) |
          p.2 (blockLeftIdx ha hN) < p.1 j}) ∩
        (⋂ j : Fin K, {p : (Fin K → ℝ) × (BlockExt N a K → ℝ) |
          p.1 j < p.2 (blockRightIdx hN)}) := by
      ext ⟨u, y⟩
      simp only [S, mem_ofPred_eq, blockChamber_def, mem_inter_iff, mem_preimage,
        mem_dysonWeylChamber_iff, mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun j ↦ (h2 j).1⟩, fun j ↦ (h2 j).2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun j ↦ ⟨h2 j, h3 j⟩⟩⟩
    rw [heq]
    refine (((isOpen_dysonWeylChamber K).preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt
        ((continuous_apply (blockLeftIdx ha hN)).comp continuous_snd)
        ((continuous_apply j).comp continuous_fst))).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt
        ((continuous_apply j).comp continuous_fst)
        ((continuous_apply (blockRightIdx hN)).comp continuous_snd))
  have heq : (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      condBlockWeight ha hN p.2 p.1) =
      S.indicator (fun p ↦ ENNReal.ofReal
        (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.1 j) ^ 2) *
          (∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.1 q.1.2 - p.1 q.1.1)) *
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then p.1 j - p.2 r else p.2 r - p.1 j))) := by
    ext ⟨u, y⟩
    by_cases hmem : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
    · have hmem' : (u, y) ∈ S := hmem
      rw [condBlockWeight_def, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    · have hmem' : (u, y) ∉ S := hmem
      rw [condBlockWeight_def, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  rw [heq]
  refine Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp ?_) hS_open.measurableSet
  have h1 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.1 j) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_fst).pow 2))
  have h2 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      ∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.1 q.1.2 - p.1 q.1.1)) :=
    continuous_finsetProd _ fun q _ ↦
      ((continuous_apply q.1.2).comp continuous_fst).sub
        ((continuous_apply q.1.1).comp continuous_fst)
  have h3 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then p.1 j - p.2 r else p.2 r - p.1 j)) :=
    continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun r _ ↦ by
      split_ifs
      · exact ((continuous_apply j).comp continuous_fst).sub
          ((continuous_apply r).comp continuous_snd)
      · exact ((continuous_apply r).comp continuous_snd).sub
          ((continuous_apply j).comp continuous_fst)
  exact ((h1.mul h2).mul h3).measurable

private lemma measurable_condBlockWeight_lfc {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) : Measurable (condBlockWeight ha hN y) :=
  (measurable_condBlockWeight_uncurry_lfc ha hN).comp (measurable_id.prodMk measurable_const)

private lemma measurable_extBlockWeight_lfc (N a K : ℕ) :
    Measurable (extBlockWeight N a K) := by
  have heq : extBlockWeight N a K = (extWeylChamber N a K).indicator
      (fun z ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ r : BlockExt N a K, (z r) ^ 2) *
        ∏ p : {rs : BlockExt N a K × BlockExt N a K // rs.1.1 < rs.2.1}, (z p.1.2 - z p.1.1))) :=
    funext fun y ↦ extBlockWeight_def N a K y
  rw [heq]
  refine Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp ?_)
    (isOpen_extWeylChamber N a K).measurableSet
  have h1 : Continuous (fun z : BlockExt N a K → ℝ ↦
      Real.exp (-(N : ℝ) / 4 * ∑ r : BlockExt N a K, (z r) ^ 2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun r _ ↦ (continuous_apply r).pow 2))
  have h2 : Continuous (fun z : BlockExt N a K → ℝ ↦
      ∏ p : {rs : BlockExt N a K × BlockExt N a K // rs.1.1 < rs.2.1}, (z p.1.2 - z p.1.1)) :=
    continuous_finsetProd _ fun p _ ↦ (continuous_apply p.1.2).sub (continuous_apply p.1.1)
  exact (h1.mul h2).measurable

private lemma condBlockZ_eq_lintegral_lfc {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) :
    condBlockZ ha hN y = ∫⁻ u, condBlockWeight ha hN y u ∂volume := by
  rw [condBlockZ_def, ← lintegral_indicator
    (isOpen_blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).measurableSet]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  · rw [Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu, condBlockWeight_of_not_mem ha hN hu]

private lemma measurable_condBlockZ_lfc {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) :
    Measurable (condBlockZ ha hN) := by
  have heq : condBlockZ ha hN = fun y ↦ ∫⁻ u, condBlockWeight ha hN y u ∂volume :=
    funext (condBlockZ_eq_lintegral_lfc ha hN)
  rw [heq]
  exact ((measurable_condBlockWeight_uncurry_lfc ha hN).comp measurable_swap).lintegral_prod_right'

private lemma lintegral_goeCondBlock_subblock_disintegration {N A L off K : ℕ}
    (hA : 1 ≤ A) (hNL : A + L < N) (hoff1 : 1 ≤ off) (hL_sub : off + K < L)
    {z_big : BlockExt N A L → ℝ} (hz : z_big ∈ extWeylChamber N A L)
    {g : (Fin L → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    let σ_big := goeCondBlockMeasure hA hNL z_big
    let proj : (Fin L → ℝ) → (BlockExt L off K → ℝ) := fun w r ↦ w r.1
    let ν_ext := σ_big.map proj
    let ha : 1 ≤ A + off := by omega
    let hN : (A + off) + K < N := by omega
    ∫⁻ w, g w ∂σ_big =
      ∫⁻ y_loc, (∫⁻ u, g (blockMerge (le_of_lt hL_sub) u y_loc)
        ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ∂ν_ext := by
  intro σ_big proj ν_ext ha hN
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hy_eff_meas : Measurable (fun y_loc : BlockExt L off K → ℝ ↦
      subExtMerge hL_sub hNL z_big y_loc) := measurable_subExtMerge hL_sub hNL z_big
  obtain ⟨hE_pos, hE_ne⟩ := extBlockWeight_pos_and_ne_top hz
  obtain ⟨hZb_pos, hZb_ne⟩ := condBlockZ_pos_and_ne_top hA hNL hz
  let d_ext : (BlockExt L off K → ℝ) → ℝ≥0∞ := fun y_loc ↦
    (condBlockZ hA hNL z_big)⁻¹ * ((extBlockWeight N A L z_big)⁻¹ *
      (extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc) *
        condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc)))
  have hd_meas : Measurable d_ext :=
    measurable_const.mul (measurable_const.mul
      (((measurable_extBlockWeight_lfc N (A + off) K).comp hy_eff_meas).mul
        ((measurable_condBlockZ_lfc ha hN).comp hy_eff_meas)))
  have hν_eq : ν_ext = volume.withDensity d_ext := by
    ext s hs
    rw [Measure.map_apply hproj_meas hs, withDensity_apply _ hs, ← lintegral_indicator hs]
    dsimp only [σ_big]
    rw [goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      withDensity_apply _ (hproj_meas hs), Measure.restrict_restrict (hproj_meas hs),
      ← lintegral_indicator
        ((hproj_meas hs).inter (isOpen_blockChamber L _ _).measurableSet)]
    have hind : ((proj ⁻¹' s) ∩ blockChamber L (z_big (blockLeftIdx hA hNL))
          (z_big (blockRightIdx hNL))).indicator (condBlockWeight hA hNL z_big) =
        fun w ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (proj w) *
          condBlockWeight hA hNL z_big w := by
      funext w
      by_cases hw : w ∈ blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL))
      · by_cases hws : proj w ∈ s
        · have hm : w ∈ (proj ⁻¹' s) ∩ blockChamber L (z_big (blockLeftIdx hA hNL))
              (z_big (blockRightIdx hNL)) := ⟨hws, hw⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hws, one_mul]
        · have hn : w ∉ (proj ⁻¹' s) ∩
              blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL)) :=
            fun h ↦ hws h.1
          rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hws, zero_mul]
      · have hn : w ∉ (proj ⁻¹' s) ∩
            blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL)) :=
          fun h ↦ hw h.2
        rw [Set.indicator_of_notMem hn, condBlockWeight_of_not_mem hA hNL hw, mul_zero]
    rw [hind]
    have hmp := (measurePreserving_blockSplitEquiv (le_of_lt hL_sub)).symm
    have hF_meas : Measurable (fun w : Fin L → ℝ ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (proj w) * condBlockWeight hA hNL z_big w) :=
      ((measurable_const.indicator hs).comp hproj_meas).mul
        (measurable_condBlockWeight_lfc hA hNL z_big)
    rw [← hmp.lintegral_comp hF_meas]
    have hprod_eq : (fun p : (Fin K → ℝ) × (BlockExt L off K → ℝ) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (proj ((blockSplitEquiv (le_of_lt hL_sub)).symm p)) *
          condBlockWeight hA hNL z_big ((blockSplitEquiv (le_of_lt hL_sub)).symm p)) =
        fun p ↦ (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
          ((extBlockWeight N A L z_big)⁻¹ *
            extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big p.2))) *
          condBlockWeight ha hN (subExtMerge hL_sub hNL z_big p.2) p.1 := by
      funext ⟨u, y_loc⟩
      have hproj_bm : proj ((blockSplitEquiv (le_of_lt hL_sub)).symm (u, y_loc)) = y_loc := by
        funext r; simp [proj, blockSplitEquiv_symm_apply]
      rw [hproj_bm, blockSplitEquiv_symm_apply]
      have hmul := condBlockWeight_subBlock_mul hA hNL hoff1 hL_sub z_big u y_loc
      have hcw_eq : condBlockWeight hA hNL z_big (blockMerge (le_of_lt hL_sub) u y_loc) =
          (extBlockWeight N A L z_big)⁻¹ *
            (condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u *
              extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc)) := by
        calc condBlockWeight hA hNL z_big (blockMerge (le_of_lt hL_sub) u y_loc)
            = (extBlockWeight N A L z_big)⁻¹ *
                (condBlockWeight hA hNL z_big (blockMerge (le_of_lt hL_sub) u y_loc) *
                  extBlockWeight N A L z_big) := by
                rw [mul_comm (condBlockWeight _ _ _ _), ← mul_assoc,
                  ENNReal.inv_mul_cancel hE_pos.ne' hE_ne, one_mul]
          _ = _ := by rw [hmul]
      rw [hcw_eq]; ring
    have hprod_meas : Measurable (fun p : (Fin K → ℝ) × (BlockExt L off K → ℝ) ↦
        (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
          ((extBlockWeight N A L z_big)⁻¹ *
            extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big p.2))) *
          condBlockWeight ha hN (subExtMerge hL_sub hNL z_big p.2) p.1) :=
      (((measurable_const.indicator hs).comp measurable_snd).mul
        (measurable_const.mul ((measurable_extBlockWeight_lfc N (A + off) K).comp
          (hy_eff_meas.comp measurable_snd)))).mul
        ((measurable_condBlockWeight_uncurry_lfc ha hN).comp
          (measurable_fst.prodMk (hy_eff_meas.comp measurable_snd)))
    rw [hprod_eq, lintegral_prod_symm _ hprod_meas.aemeasurable]
    have hinner : ∀ y_loc : BlockExt L off K → ℝ,
        ∫⁻ u, (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y_loc *
            ((extBlockWeight N A L z_big)⁻¹ *
              extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc))) *
            condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume =
          s.indicator (fun y' ↦ (extBlockWeight N A L z_big)⁻¹ *
            (extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y') *
              condBlockZ ha hN (subExtMerge hL_sub hNL z_big y'))) y_loc := fun y_loc ↦ by
      rw [lintegral_const_mul _ (measurable_condBlockWeight_lfc ha hN _),
        ← condBlockZ_eq_lintegral_lfc ha hN]
      by_cases hy : y_loc ∈ s
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, zero_mul]
    simp_rw [hinner]
    have hmul_meas : Measurable (s.indicator fun y' ↦ (extBlockWeight N A L z_big)⁻¹ *
        (extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y') *
          condBlockZ ha hN (subExtMerge hL_sub hNL z_big y'))) :=
      (measurable_const.mul (((measurable_extBlockWeight_lfc N (A + off) K).comp hy_eff_meas).mul
        ((measurable_condBlockZ_lfc ha hN).comp hy_eff_meas))).indicator hs
    rw [← lintegral_const_mul _ hmul_meas]
    refine lintegral_congr fun y_loc ↦ ?_
    by_cases hy : y_loc ∈ s
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  let f_inner : (BlockExt L off K → ℝ) → ℝ≥0∞ := fun y_loc ↦
    ∫⁻ u, g (blockMerge (le_of_lt hL_sub) u y_loc)
      ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))
  have hf_inner_eq : ∀ y_loc : BlockExt L off K → ℝ,
      f_inner y_loc = (condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
        ∫⁻ u, g (blockMerge (le_of_lt hL_sub) u y_loc) *
          condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume := fun y_loc ↦ by
    dsimp only [f_inner]
    let y_eff := subExtMerge hL_sub hNL z_big y_loc
    have hch : MeasurableSet (blockChamber K (y_eff (blockLeftIdx ha hN))
        (y_eff (blockRightIdx hN))) :=
      (isOpen_blockChamber K _ _).measurableSet
    rw [goeCondBlockMeasure_def, lintegral_smul_measure]
    congr 1
    have hg_u : Measurable (fun u : Fin K → ℝ ↦ g (blockMerge (le_of_lt hL_sub) u y_loc)) :=
      hg.comp (measurable_blockMerge_left hL_sub y_loc)
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_condBlockWeight_lfc ha hN y_eff)
      hg_u, ← lintegral_indicator hch]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ blockChamber K (y_eff (blockLeftIdx ha hN)) (y_eff (blockRightIdx hN))
    · simp only [Set.indicator_of_mem hu, Pi.mul_apply, mul_comm]
      dsimp only [y_eff]
    · simp only [Set.indicator_of_notMem hu]
      have h0 : condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u = 0 :=
        condBlockWeight_of_not_mem ha hN hu
      rw [h0, mul_zero]
  have hf_inner_meas : Measurable f_inner := by
    have heq : f_inner = fun y_loc ↦
        (condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
          ∫⁻ u, g (blockMerge (le_of_lt hL_sub) u y_loc) *
            condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume :=
      funext hf_inner_eq
    rw [heq]
    refine ((measurable_condBlockZ_lfc ha hN).comp hy_eff_meas).inv.mul ?_
    have hbm_meas : Measurable (fun p : (BlockExt L off K → ℝ) × (Fin K → ℝ) ↦
        blockMerge (le_of_lt hL_sub) p.2 p.1) := by
      have heq2 : (fun p : (BlockExt L off K → ℝ) × (Fin K → ℝ) ↦
          blockMerge (le_of_lt hL_sub) p.2 p.1) =
          (blockSplitEquiv (le_of_lt hL_sub)).symm ∘ Prod.swap :=
        funext fun p ↦ (blockSplitEquiv_symm_apply (le_of_lt hL_sub) (p.2, p.1)).symm
      rw [heq2]
      exact (blockSplitEquiv (le_of_lt hL_sub)).symm.measurable.comp measurable_swap
    exact ((hg.comp hbm_meas).mul
      ((measurable_condBlockWeight_uncurry_lfc ha hN).comp
        (measurable_snd.prodMk (hy_eff_meas.comp measurable_fst)))).lintegral_prod_right'
  rw [hν_eq, lintegral_withDensity_eq_lintegral_mul _ hd_meas hf_inner_meas]
  dsimp only [σ_big]
  have hch_big : MeasurableSet
      (blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL))) :=
    (isOpen_blockChamber L _ _).measurableSet
  rw [goeCondBlockMeasure_def, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_condBlockWeight_lfc hA hNL z_big) hg,
    ← lintegral_indicator hch_big]
  have hlhs_eq : ∫⁻ w, (blockChamber L (z_big (blockLeftIdx hA hNL))
        (z_big (blockRightIdx hNL))).indicator (condBlockWeight hA hNL z_big * g) w ∂volume =
      ∫⁻ w, g w * condBlockWeight hA hNL z_big w ∂volume := by
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL))
    · simp only [Set.indicator_of_mem hw, Pi.mul_apply, mul_comm]
    · simp only [Set.indicator_of_notMem hw, condBlockWeight_of_not_mem hA hNL hw, mul_zero]
  rw [hlhs_eq]
  have hmp := (measurePreserving_blockSplitEquiv (le_of_lt hL_sub)).symm
  have hgw_meas : Measurable (fun w : Fin L → ℝ ↦ g w * condBlockWeight hA hNL z_big w) :=
    hg.mul (measurable_condBlockWeight_lfc hA hNL z_big)
  rw [← hmp.lintegral_comp hgw_meas]
  have hprod_meas2 : Measurable (fun p : (Fin K → ℝ) × (BlockExt L off K → ℝ) ↦
      g ((blockSplitEquiv (le_of_lt hL_sub)).symm p) *
        condBlockWeight hA hNL z_big ((blockSplitEquiv (le_of_lt hL_sub)).symm p)) :=
    hgw_meas.comp (blockSplitEquiv (le_of_lt hL_sub)).symm.measurable
  rw [lintegral_prod_symm _ hprod_meas2.aemeasurable, smul_eq_mul,
    ← lintegral_const_mul _ hprod_meas2.lintegral_prod_left']
  refine lintegral_congr fun y_loc ↦ ?_
  have hrw : ∀ u : Fin K → ℝ,
      g ((blockSplitEquiv (le_of_lt hL_sub)).symm (u, y_loc)) *
          condBlockWeight hA hNL z_big ((blockSplitEquiv (le_of_lt hL_sub)).symm (u, y_loc)) =
        ((extBlockWeight N A L z_big)⁻¹ *
          extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc)) *
          (g (blockMerge (le_of_lt hL_sub) u y_loc) *
            condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u) := fun u ↦ by
    rw [blockSplitEquiv_symm_apply]
    have hmul := condBlockWeight_subBlock_mul hA hNL hoff1 hL_sub z_big u y_loc
    have hcw : condBlockWeight hA hNL z_big (blockMerge (le_of_lt hL_sub) u y_loc) =
        (extBlockWeight N A L z_big)⁻¹ *
          (condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u *
            extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc)) := by
      calc condBlockWeight hA hNL z_big (blockMerge (le_of_lt hL_sub) u y_loc)
          = (extBlockWeight N A L z_big)⁻¹ *
              (condBlockWeight hA hNL z_big (blockMerge (le_of_lt hL_sub) u y_loc) *
                extBlockWeight N A L z_big) := by
              rw [mul_comm (condBlockWeight _ _ _ _), ← mul_assoc,
                ENNReal.inv_mul_cancel hE_pos.ne' hE_ne, one_mul]
        _ = _ := by rw [hmul]
    rw [hcw]; ring
  simp_rw [hrw]
  have hg_prod_meas : Measurable (fun u : Fin K → ℝ ↦
      g (blockMerge (le_of_lt hL_sub) u y_loc) *
        condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u) := by
    have hbm_u : Measurable (fun u : Fin K → ℝ ↦ blockMerge (le_of_lt hL_sub) u y_loc) :=
      measurable_blockMerge_left hL_sub y_loc
    exact (hg.comp hbm_u).mul (measurable_condBlockWeight_lfc ha hN _)
  rw [Pi.mul_apply, lintegral_const_mul _ hg_prod_meas, hf_inner_eq y_loc]
  by_cases hy_eff : subExtMerge hL_sub hNL z_big y_loc ∈ extWeylChamber N (A + off) K
  · obtain ⟨hZ_pos, hZ_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy_eff
    dsimp only [d_ext]
    calc (condBlockZ hA hNL z_big)⁻¹ *
            ((extBlockWeight N A L z_big)⁻¹ *
              extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc) *
              ∫⁻ u, g (blockMerge (le_of_lt hL_sub) u y_loc) *
                condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume)
        = (condBlockZ hA hNL z_big)⁻¹ *
            ((extBlockWeight N A L z_big)⁻¹ *
              extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc) *
              ((condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc) *
                  (condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹) *
                ∫⁻ u, g (blockMerge (le_of_lt hL_sub) u y_loc) *
                  condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume)) := by
            rw [ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne, one_mul]
      _ = ((condBlockZ hA hNL z_big)⁻¹ * ((extBlockWeight N A L z_big)⁻¹ *
            (extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc) *
              condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc)))) *
            ((condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
              ∫⁻ u, g (blockMerge (le_of_lt hL_sub) u y_loc) *
                condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume) := by ring
  · have hE0 : extBlockWeight N (A + off) K (subExtMerge hL_sub hNL z_big y_loc) = 0 := by
      rw [extBlockWeight_def, Set.indicator_of_notMem hy_eff]
    dsimp only [d_ext]
    simp [hE0]

private lemma ae_subExtMerge_mem_extWeylChamber {N A L off K : ℕ}
    (hA : 1 ≤ A) (hNL : A + L < N) (hL_sub : off + K < L)
    {z_big : BlockExt N A L → ℝ} (hz : z_big ∈ extWeylChamber N A L) :
    let σ_big := goeCondBlockMeasure hA hNL z_big
    let proj : (Fin L → ℝ) → (BlockExt L off K → ℝ) := fun w r ↦ w r.1
    ∀ᵐ y_loc ∂(σ_big.map proj),
      subExtMerge hL_sub hNL z_big y_loc ∈ extWeylChamber N (A + off) K := by
  intro σ_big proj
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  rw [ae_map_iff hproj_meas.aemeasurable ((measurable_subExtMerge hL_sub hNL z_big)
    (isOpen_extWeylChamber N (A + off) K).measurableSet)]
  rw [ae_iff]
  have hsub : {w : Fin L → ℝ |
      subExtMerge hL_sub hNL z_big (proj w) ∉ extWeylChamber N (A + off) K} ⊆
      (blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL)))ᶜ := by
    intro w hw hmem
    exact hw (subExtMerge_mem_extWeylChamber_of_blockChamber hA hNL hL_sub hz hmem)
  refine measure_mono_null hsub ?_
  dsimp only [σ_big]
  rw [goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hch : MeasurableSet
      (blockChamber L (z_big (blockLeftIdx hA hNL)) (z_big (blockRightIdx hNL))) :=
    (isOpen_blockChamber L _ _).measurableSet
  rw [withDensity_apply _ hch.compl, Measure.restrict_restrict hch.compl, compl_inter_self,
    Measure.restrict_empty]
  simp

lemma integral_goeCondBlock_subblock_disintegration {N A L off K : ℕ}
    (hA : 1 ≤ A) (hNL : A + L < N) (hoff1 : 1 ≤ off) (hL_sub : off + K < L)
    {z_big : BlockExt N A L → ℝ} (hz : z_big ∈ extWeylChamber N A L)
    {G : (Fin L → ℝ) → ℝ} (hG_meas : Measurable G) {M : ℝ} (hM : ∀ w, |G w| ≤ M) :
    let σ_big := goeCondBlockMeasure hA hNL z_big
    let proj : (Fin L → ℝ) → (BlockExt L off K → ℝ) := fun w r ↦ w r.1
    let ν_ext := σ_big.map proj
    let ha : 1 ≤ A + off := by omega
    let hN : (A + off) + K < N := by omega
    (∫ w, G w ∂σ_big =
      ∫ y_loc, (∫ u, G (blockMerge (le_of_lt hL_sub) u y_loc)
        ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ∂ν_ext) ∧
    Integrable (fun y_loc ↦ ∫ u, G (blockMerge (le_of_lt hL_sub) u y_loc)
      ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ν_ext := by
  intro σ_big proj ν_ext ha hN
  have _ : IsProbabilityMeasure σ_big := isProbabilityMeasure_goeCondBlockMeasure hA hNL hz
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have _ : IsProbabilityMeasure ν_ext :=
    (Measure.isProbabilityMeasure_map_iff (μ := σ_big) hproj_meas.aemeasurable).mpr inferInstance
  have hy_eff_meas : Measurable (fun y_loc : BlockExt L off K → ℝ ↦
      subExtMerge hL_sub hNL z_big y_loc) := measurable_subExtMerge hL_sub hNL z_big
  have hbm_meas : Measurable (fun p : (BlockExt L off K → ℝ) × (Fin K → ℝ) ↦
      blockMerge (le_of_lt hL_sub) p.2 p.1) := by
    have heq : (fun p : (BlockExt L off K → ℝ) × (Fin K → ℝ) ↦
        blockMerge (le_of_lt hL_sub) p.2 p.1) =
        (blockSplitEquiv (le_of_lt hL_sub)).symm ∘ Prod.swap :=
      funext fun p ↦ (blockSplitEquiv_symm_apply (le_of_lt hL_sub) (p.2, p.1)).symm
    rw [heq]
    exact (blockSplitEquiv (le_of_lt hL_sub)).symm.measurable.comp measurable_swap
  have hae : ∀ᵐ y_loc ∂ν_ext,
      subExtMerge hL_sub hNL z_big y_loc ∈ extWeylChamber N (A + off) K :=
    ae_subExtMerge_mem_extWeylChamber hA hNL hL_sub hz
  have hnonneg : ∀ (H : (Fin L → ℝ) → ℝ), Measurable H → (∀ w, 0 ≤ H w) →
      (∀ w, H w ≤ max M 0) →
      ∫ w, H w ∂σ_big =
        ∫ y_loc, (∫ u, H (blockMerge (le_of_lt hL_sub) u y_loc)
          ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ∂ν_ext := by
    intro H hH_meas hH_nn hH_bd
    have hH_int : Integrable H σ_big :=
      Integrable.of_bound hH_meas.aestronglyMeasurable (max M 0)
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hH_nn w)] using hH_bd w)
    let F_nn : (BlockExt L off K → ℝ) → ℝ≥0∞ := fun y_loc ↦
      (condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
        ∫⁻ u, ENNReal.ofReal (H (blockMerge (le_of_lt hL_sub) u y_loc)) *
          condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume
    have hF_nn_meas : Measurable F_nn := by
      refine ((measurable_condBlockZ_lfc ha hN).comp hy_eff_meas).inv.mul ?_
      exact (((ENNReal.continuous_ofReal.measurable.comp hH_meas).comp hbm_meas).mul
        ((measurable_condBlockWeight_uncurry_lfc ha hN).comp
          (measurable_snd.prodMk (hy_eff_meas.comp measurable_fst)))).lintegral_prod_right'
    let F_real : (BlockExt L off K → ℝ) → ℝ := fun y_loc ↦
      ∫ u, H (blockMerge (le_of_lt hL_sub) u y_loc)
        ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))
    have hF_ae : F_real =ᵐ[ν_ext] fun y_loc ↦ (F_nn y_loc).toReal := by
      refine hae.mono fun y_loc hy_eff ↦ ?_
      have _ : IsProbabilityMeasure
          (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
        isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff
      have hHu_meas : Measurable (fun u : Fin K → ℝ ↦
          H (blockMerge (le_of_lt hL_sub) u y_loc)) :=
        hH_meas.comp (measurable_blockMerge_left hL_sub y_loc)
      have hHu_int : Integrable (fun u : Fin K → ℝ ↦
          H (blockMerge (le_of_lt hL_sub) u y_loc))
          (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
        Integrable.of_bound hHu_meas.aestronglyMeasurable (max M 0)
          (ae_of_all _ fun u ↦ by
            simpa [Real.norm_eq_abs, abs_of_nonneg (hH_nn _)] using hH_bd _)
      have hlint := ofReal_integral_eq_lintegral_ofReal hHu_int (ae_of_all _ fun u ↦ hH_nn _)
      have hlin_eq : ∫⁻ u, ENNReal.ofReal (H (blockMerge (le_of_lt hL_sub) u y_loc))
            ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) = F_nn y_loc := by
        dsimp only [F_nn]
        let y_eff := subExtMerge hL_sub hNL z_big y_loc
        have hch : MeasurableSet (blockChamber K (y_eff (blockLeftIdx ha hN))
            (y_eff (blockRightIdx hN))) := (isOpen_blockChamber K _ _).measurableSet
        rw [goeCondBlockMeasure_def, lintegral_smul_measure]
        congr 1
        have hm : Measurable (fun u : Fin K → ℝ ↦
            ENNReal.ofReal (H (blockMerge (le_of_lt hL_sub) u y_loc))) :=
          ENNReal.continuous_ofReal.measurable.comp hHu_meas
        rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_condBlockWeight_lfc ha hN y_eff)
          hm, ← lintegral_indicator hch]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ blockChamber K (y_eff (blockLeftIdx ha hN)) (y_eff (blockRightIdx hN))
        · simp only [Set.indicator_of_mem hu, Pi.mul_apply, mul_comm]
          dsimp only [y_eff]
        · simp only [Set.indicator_of_notMem hu]
          have h0 : condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u = 0 :=
            condBlockWeight_of_not_mem ha hN hu
          rw [h0, mul_zero]
      have hnonneg_int : 0 ≤ F_real y_loc := integral_nonneg fun u ↦ hH_nn _
      dsimp only
      rw [← hlin_eq, ← hlint, ENNReal.toReal_ofReal hnonneg_int]
    have hF_bd : ∀ᵐ y_loc ∂ν_ext, ‖F_real y_loc‖ ≤ max M 0 := by
      refine hae.mono fun y_loc hy_eff ↦ ?_
      have _ : IsProbabilityMeasure
          (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
        isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u ↦ hH_nn _)]
      have hHu_meas : Measurable (fun u : Fin K → ℝ ↦
          H (blockMerge (le_of_lt hL_sub) u y_loc)) :=
        hH_meas.comp (measurable_blockMerge_left hL_sub y_loc)
      have hHu_int : Integrable (fun u : Fin K → ℝ ↦
          H (blockMerge (le_of_lt hL_sub) u y_loc))
          (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
        Integrable.of_bound hHu_meas.aestronglyMeasurable (max M 0)
          (ae_of_all _ fun u ↦ by
            simpa [Real.norm_eq_abs, abs_of_nonneg (hH_nn _)] using hH_bd _)
      calc ∫ u, H (blockMerge (le_of_lt hL_sub) u y_loc)
              ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))
          ≤ ∫ _u, max M 0
              ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
            integral_mono hHu_int (integrable_const _) fun u ↦ hH_bd _
        _ = max M 0 := by simp
    have hF_aesm : AEStronglyMeasurable F_real ν_ext :=
      hF_nn_meas.ennreal_toReal.aestronglyMeasurable.congr hF_ae.symm
    have hF_int : Integrable F_real ν_ext := Integrable.of_bound hF_aesm (max M 0) hF_bd
    have hofReal_eq : ENNReal.ofReal (∫ w, H w ∂σ_big) =
        ENNReal.ofReal (∫ y_loc, F_real y_loc ∂ν_ext) := by
      have hdis := lintegral_goeCondBlock_subblock_disintegration hA hNL hoff1 hL_sub hz
        (ENNReal.continuous_ofReal.measurable.comp hH_meas)
      dsimp only [σ_big, ν_ext, proj, ha, hN, Function.comp_def] at hdis ⊢
      rw [ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hH_nn),
        ofReal_integral_eq_lintegral_ofReal hF_int
          (ae_of_all _ fun y_loc ↦ integral_nonneg fun _ ↦ hH_nn _),
        hdis]
      refine lintegral_congr_ae (hae.mono fun y_loc hy_eff ↦ ?_)
      have _ : IsProbabilityMeasure
          (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
        isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff
      have hHu_meas : Measurable (fun u : Fin K → ℝ ↦
          H (blockMerge (le_of_lt hL_sub) u y_loc)) :=
        hH_meas.comp (measurable_blockMerge_left hL_sub y_loc)
      have hHu_int : Integrable (fun u : Fin K → ℝ ↦
          H (blockMerge (le_of_lt hL_sub) u y_loc))
          (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
        Integrable.of_bound hHu_meas.aestronglyMeasurable (max M 0)
          (ae_of_all _ fun u ↦ by
            simpa [Real.norm_eq_abs, abs_of_nonneg (hH_nn _)] using hH_bd _)
      exact (ofReal_integral_eq_lintegral_ofReal hHu_int (ae_of_all _ fun _ ↦ hH_nn _)).symm
    have h1 : 0 ≤ ∫ w, H w ∂σ_big := integral_nonneg fun _ ↦ hH_nn _
    have h2 : 0 ≤ ∫ y_loc, F_real y_loc ∂ν_ext :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ hH_nn _
    exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hofReal_eq
  let Gp : (Fin L → ℝ) → ℝ := fun w ↦ max (G w) 0
  let Gn : (Fin L → ℝ) → ℝ := fun w ↦ max (-G w) 0
  have hGp_meas : Measurable Gp := hG_meas.max measurable_const
  have hGn_meas : Measurable Gn := hG_meas.neg.max measurable_const
  have hGp_bd : ∀ w, Gp w ≤ max M 0 := fun w ↦
    max_le ((le_abs_self _).trans ((hM w).trans (le_max_left M 0))) (le_max_right M 0)
  have hGn_bd : ∀ w, Gn w ≤ max M 0 := fun w ↦
    max_le ((neg_le_abs _).trans ((hM w).trans (le_max_left M 0))) (le_max_right M 0)
  have hG_split : G = fun w ↦ Gp w - Gn w := by
    funext w; dsimp only [Gp, Gn]; linarith [max_zero_sub_max_neg_zero_eq_self (G w)]
  have hGp_int : Integrable Gp σ_big := Integrable.of_bound hGp_meas.aestronglyMeasurable (max M 0)
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (G w) 0)]
      exact hGp_bd w)
  have hGn_int : Integrable Gn σ_big := Integrable.of_bound hGn_meas.aestronglyMeasurable (max M 0)
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (-G w) 0)]
      exact hGn_bd w)
  have hsub_ext : (fun y_loc ↦ ∫ u, G (blockMerge (le_of_lt hL_sub) u y_loc)
        ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) =ᵐ[ν_ext]
      (fun y_loc ↦ (∫ u, Gp (blockMerge (le_of_lt hL_sub) u y_loc)
          ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) -
        (∫ u, Gn (blockMerge (le_of_lt hL_sub) u y_loc)
          ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)))) := by
    refine hae.mono fun y_loc hy_eff ↦ ?_
    have _ : IsProbabilityMeasure
        (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
      isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff
    have hbm_u : Measurable (fun u : Fin K → ℝ ↦ blockMerge (le_of_lt hL_sub) u y_loc) :=
      measurable_blockMerge_left hL_sub y_loc
    have hp_i : Integrable (fun u ↦ Gp (blockMerge (le_of_lt hL_sub) u y_loc))
        (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
      Integrable.of_bound (hGp_meas.comp hbm_u).aestronglyMeasurable (max M 0)
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (G _) 0)]
          exact hGp_bd _)
    have hn_i : Integrable (fun u ↦ Gn (blockMerge (le_of_lt hL_sub) u y_loc))
        (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
      Integrable.of_bound (hGn_meas.comp hbm_u).aestronglyMeasurable (max M 0)
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (-G _) 0)]
          exact hGn_bd _)
    calc ∫ u, G (blockMerge (le_of_lt hL_sub) u y_loc)
            ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))
        = ∫ u, (Gp (blockMerge (le_of_lt hL_sub) u y_loc) -
            Gn (blockMerge (le_of_lt hL_sub) u y_loc))
            ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
          congrArg (fun f ↦ ∫ u, f (blockMerge (le_of_lt hL_sub) u y_loc)
            ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) hG_split
      _ = _ := integral_sub hp_i hn_i
  have hFp_int : Integrable (fun y_loc ↦ ∫ u, Gp (blockMerge (le_of_lt hL_sub) u y_loc)
        ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ν_ext := by
    have hF_nn_meas : Measurable (fun y_loc ↦
        (condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
          ∫⁻ u, ENNReal.ofReal (Gp (blockMerge (le_of_lt hL_sub) u y_loc)) *
            condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume) :=
      ((measurable_condBlockZ_lfc ha hN).comp hy_eff_meas).inv.mul
        ((((ENNReal.continuous_ofReal.measurable.comp hGp_meas).comp hbm_meas).mul
          ((measurable_condBlockWeight_uncurry_lfc ha hN).comp
            (measurable_snd.prodMk (hy_eff_meas.comp measurable_fst)))).lintegral_prod_right')
    refine Integrable.of_bound ?_ (max M 0) ?_
    · have hp_ae : (fun y_loc ↦ ∫ u, Gp (blockMerge (le_of_lt hL_sub) u y_loc)
            ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) =ᵐ[ν_ext]
          (fun y_loc ↦ ((condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
            ∫⁻ u, ENNReal.ofReal (Gp (blockMerge (le_of_lt hL_sub) u y_loc)) *
              condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume).toReal) := by
        refine hae.mono fun y_loc hy_eff ↦ ?_
        have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff
        have hbm_u : Measurable (fun u : Fin K → ℝ ↦ blockMerge (le_of_lt hL_sub) u y_loc) :=
          measurable_blockMerge_left hL_sub y_loc
        have hp_i : Integrable (fun u ↦ Gp (blockMerge (le_of_lt hL_sub) u y_loc))
            (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
          Integrable.of_bound (hGp_meas.comp hbm_u).aestronglyMeasurable (max M 0)
            (ae_of_all _ fun u ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (G _) 0)]
              exact hGp_bd _)
        have hlint :=
          ofReal_integral_eq_lintegral_ofReal hp_i (ae_of_all _ fun _ ↦ le_max_right _ 0)
        have hlin_eq : ∫⁻ u, ENNReal.ofReal (Gp (blockMerge (le_of_lt hL_sub) u y_loc))
              ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) =
            (condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
              ∫⁻ u, ENNReal.ofReal (Gp (blockMerge (le_of_lt hL_sub) u y_loc)) *
                condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume := by
          let y_eff := subExtMerge hL_sub hNL z_big y_loc
          have hch : MeasurableSet (blockChamber K (y_eff (blockLeftIdx ha hN))
              (y_eff (blockRightIdx hN))) := (isOpen_blockChamber K _ _).measurableSet
          rw [goeCondBlockMeasure_def, lintegral_smul_measure]
          congr 1
          have hm : Measurable (fun u : Fin K → ℝ ↦
              ENNReal.ofReal (Gp (blockMerge (le_of_lt hL_sub) u y_loc))) :=
            ENNReal.continuous_ofReal.measurable.comp (hGp_meas.comp hbm_u)
          rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_condBlockWeight_lfc ha hN y_eff)
            hm, ← lintegral_indicator hch]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ blockChamber K (y_eff (blockLeftIdx ha hN)) (y_eff (blockRightIdx hN))
          · simp only [Set.indicator_of_mem hu, Pi.mul_apply, mul_comm]
            dsimp only [y_eff]
          · simp only [Set.indicator_of_notMem hu]
            have h0 : condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u = 0 :=
              condBlockWeight_of_not_mem ha hN hu
            rw [h0, mul_zero]
        dsimp only
        rw [← hlin_eq, ← hlint,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_right _ 0)]
      exact hF_nn_meas.ennreal_toReal.aestronglyMeasurable.congr hp_ae.symm
    · refine hae.mono fun y_loc hy_eff ↦ ?_
      have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ le_max_right _ 0)]
      have hbm_u : Measurable (fun u : Fin K → ℝ ↦ blockMerge (le_of_lt hL_sub) u y_loc) :=
        measurable_blockMerge_left hL_sub y_loc
      have hp_i : Integrable (fun u ↦ Gp (blockMerge (le_of_lt hL_sub) u y_loc))
          (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
        Integrable.of_bound (hGp_meas.comp hbm_u).aestronglyMeasurable (max M 0)
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (G _) 0)]
            exact hGp_bd _)
      calc ∫ u, Gp (blockMerge (le_of_lt hL_sub) u y_loc)
              ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))
          ≤ ∫ _u, max M 0 ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
            integral_mono hp_i (integrable_const _) fun u ↦ hGp_bd _
        _ = max M 0 := by simp
  have hFn_int : Integrable (fun y_loc ↦ ∫ u, Gn (blockMerge (le_of_lt hL_sub) u y_loc)
        ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ν_ext := by
    have hF_nn_meas : Measurable (fun y_loc ↦
        (condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
          ∫⁻ u, ENNReal.ofReal (Gn (blockMerge (le_of_lt hL_sub) u y_loc)) *
            condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume) :=
      ((measurable_condBlockZ_lfc ha hN).comp hy_eff_meas).inv.mul
        ((((ENNReal.continuous_ofReal.measurable.comp hGn_meas).comp hbm_meas).mul
          ((measurable_condBlockWeight_uncurry_lfc ha hN).comp
            (measurable_snd.prodMk (hy_eff_meas.comp measurable_fst)))).lintegral_prod_right')
    refine Integrable.of_bound ?_ (max M 0) ?_
    · have hn_ae : (fun y_loc ↦ ∫ u, Gn (blockMerge (le_of_lt hL_sub) u y_loc)
            ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) =ᵐ[ν_ext]
          (fun y_loc ↦ ((condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
            ∫⁻ u, ENNReal.ofReal (Gn (blockMerge (le_of_lt hL_sub) u y_loc)) *
              condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume).toReal) := by
        refine hae.mono fun y_loc hy_eff ↦ ?_
        have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff
        have hbm_u : Measurable (fun u : Fin K → ℝ ↦ blockMerge (le_of_lt hL_sub) u y_loc) :=
          measurable_blockMerge_left hL_sub y_loc
        have hn_i : Integrable (fun u ↦ Gn (blockMerge (le_of_lt hL_sub) u y_loc))
            (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
          Integrable.of_bound (hGn_meas.comp hbm_u).aestronglyMeasurable (max M 0)
            (ae_of_all _ fun u ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (-G _) 0)]
              exact hGn_bd _)
        have hlint :=
          ofReal_integral_eq_lintegral_ofReal hn_i (ae_of_all _ fun _ ↦ le_max_right _ 0)
        have hlin_eq : ∫⁻ u, ENNReal.ofReal (Gn (blockMerge (le_of_lt hL_sub) u y_loc))
              ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) =
            (condBlockZ ha hN (subExtMerge hL_sub hNL z_big y_loc))⁻¹ *
              ∫⁻ u, ENNReal.ofReal (Gn (blockMerge (le_of_lt hL_sub) u y_loc)) *
                condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u ∂volume := by
          let y_eff := subExtMerge hL_sub hNL z_big y_loc
          have hch : MeasurableSet (blockChamber K (y_eff (blockLeftIdx ha hN))
              (y_eff (blockRightIdx hN))) := (isOpen_blockChamber K _ _).measurableSet
          rw [goeCondBlockMeasure_def, lintegral_smul_measure]
          congr 1
          have hm : Measurable (fun u : Fin K → ℝ ↦
              ENNReal.ofReal (Gn (blockMerge (le_of_lt hL_sub) u y_loc))) :=
            ENNReal.continuous_ofReal.measurable.comp (hGn_meas.comp hbm_u)
          rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_condBlockWeight_lfc ha hN y_eff)
            hm, ← lintegral_indicator hch]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ blockChamber K (y_eff (blockLeftIdx ha hN)) (y_eff (blockRightIdx hN))
          · simp only [Set.indicator_of_mem hu, Pi.mul_apply, mul_comm]
            dsimp only [y_eff]
          · simp only [Set.indicator_of_notMem hu]
            have h0 : condBlockWeight ha hN (subExtMerge hL_sub hNL z_big y_loc) u = 0 :=
              condBlockWeight_of_not_mem ha hN hu
            rw [h0, mul_zero]
        dsimp only
        rw [← hlin_eq, ← hlint,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_max_right _ 0)]
      exact hF_nn_meas.ennreal_toReal.aestronglyMeasurable.congr hn_ae.symm
    · refine hae.mono fun y_loc hy_eff ↦ ?_
      have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy_eff
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ le_max_right _ 0)]
      have hbm_u : Measurable (fun u : Fin K → ℝ ↦ blockMerge (le_of_lt hL_sub) u y_loc) :=
        measurable_blockMerge_left hL_sub y_loc
      have hn_i : Integrable (fun u ↦ Gn (blockMerge (le_of_lt hL_sub) u y_loc))
          (goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
        Integrable.of_bound (hGn_meas.comp hbm_u).aestronglyMeasurable (max M 0)
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (-G _) 0)]
            exact hGn_bd _)
      calc ∫ u, Gn (blockMerge (le_of_lt hL_sub) u y_loc)
              ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))
          ≤ ∫ _u, max M 0 ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)) :=
            integral_mono hn_i (integrable_const _) fun u ↦ hGn_bd _
        _ = max M 0 := by simp
  refine ⟨?_, (hFp_int.sub hFn_int).congr hsub_ext.symm⟩
  calc ∫ w, G w ∂σ_big
      = ∫ w, (Gp w - Gn w) ∂σ_big := congrArg (fun f ↦ ∫ w, f w ∂σ_big) hG_split
    _ = (∫ w, Gp w ∂σ_big) - (∫ w, Gn w ∂σ_big) := integral_sub hGp_int hGn_int
    _ = (∫ y_loc, (∫ u, Gp (blockMerge (le_of_lt hL_sub) u y_loc)
          ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ∂ν_ext) -
        (∫ y_loc, (∫ u, Gn (blockMerge (le_of_lt hL_sub) u y_loc)
          ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ∂ν_ext) := by
        rw [hnonneg Gp hGp_meas (fun _ ↦ le_max_right _ _) hGp_bd,
          hnonneg Gn hGn_meas (fun _ ↦ le_max_right _ _) hGn_bd]
    _ = ∫ y_loc, ((∫ u, Gp (blockMerge (le_of_lt hL_sub) u y_loc)
          ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) -
        (∫ u, Gn (blockMerge (le_of_lt hL_sub) u y_loc)
          ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc)))) ∂ν_ext :=
        (integral_sub hFp_int hFn_int).symm
    _ = ∫ y_loc, (∫ u, G (blockMerge (le_of_lt hL_sub) u y_loc)
          ∂(goeCondBlockMeasure ha hN (subExtMerge hL_sub hNL z_big y_loc))) ∂ν_ext :=
        integral_congr_ae hsub_ext.symm

/-! ### 2. Rigidity transfer (`τ/2 ↦ τ`), sharp `E`-Lipschitz, and `farPhiInd` bound -/

lemma classicalIncLoc_mem_extRigidEvent_lfc {N a K : ℕ} (_hN1 : 1 ≤ N) (τ : ℝ) :
    (fun r : BlockExt N a K ↦ classicalIncLoc N r.1) ∈ extRigidEvent N a K τ := by
  rw [extRigidEvent_def, extWeylChamber_def]
  refine ⟨fun p q hpq ↦ strictMono_classicalIncLoc N hpq, fun r ↦ ?_⟩
  rw [sub_self, abs_zero]
  exact rigidityTol_nonneg N τ r.1

private lemma smoothCapDeriv_mul_le_lfc {M y : ℝ} (hM : 0 < M) (hy : 0 ≤ y) :
    smoothCapDeriv M y * y ≤ 2 * M := by
  by_cases h : y ≤ 2 * M
  · exact (mul_le_of_le_one_left hy (smoothCapDeriv_bounds M y).2).trans h
  · have hgt1 : 1 < (y - M) / M := (lt_div_iff₀ hM).mpr (by linarith)
    rw [smoothCapDeriv_def, unitCapDeriv_def, ite_eq_right (by linarith),
      ite_eq_right (not_le.mpr hgt1), zero_mul]
    positivity

private lemma abs_lorentzTermDeriv_le_mul_lorentzTerm_lfc {ρ₀ η : ℝ} (_hρ : 0 ≤ ρ₀)
    (hη : 0 < η) (N : ℕ) (x_val E' t : ℝ) :
    |lorentzTermDeriv ρ₀ N x_val η E' t| ≤
      ((N : ℝ) * ρ₀ / η) * lorentzTerm ρ₀ N x_val η E' t := by
  rw [lorentzTermDeriv_def, lorentzTerm_def, abs_div]
  set d := x_val - (N : ℝ) * ρ₀ * (t - E')
  have hden_pos : 0 < d ^ 2 + η ^ 2 := by positivity
  rw [abs_of_pos (pow_pos hden_pos 2), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ) * ρ₀ ^ 2 * η)]
  have h2am : 2 * η * |d| ≤ d ^ 2 + η ^ 2 := by
    have h := sq_nonneg (|d| - η)
    have hsq : |d| ^ 2 = d ^ 2 := sq_abs d
    linarith
  rw [div_le_iff₀ (pow_pos hden_pos 2)]
  calc 2 * (N : ℝ) * ρ₀ ^ 2 * η * |d|
      = (N : ℝ) * ρ₀ ^ 2 * (2 * η * |d|) := by ring
    _ ≤ (N : ℝ) * ρ₀ ^ 2 * (d ^ 2 + η ^ 2) := mul_le_mul_of_nonneg_left h2am (by positivity)
    _ = ((N : ℝ) * ρ₀ / η * (ρ₀ * η / (d ^ 2 + η ^ 2))) * (d ^ 2 + η ^ 2) ^ 2 := by
        field_simp [hη.ne', hden_pos.ne']

lemma abs_blockResProd_sub_energy_sharp_le {ρ₀ η M : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 < η)
    (hM : 0 < M) (N K k : ℕ) (x : Fin k → ℝ) (u : Fin K → ℝ) (E₁ E₂ : ℝ) :
    |blockResProd ρ₀ N K k x η M E₁ u - blockResProd ρ₀ N K k x η M E₂ u| ≤
      ((k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * (2 * M * (N : ℝ) * ρ₀ / η)) *
        |E₁ - E₂| := by
  set L_E : ℝ :=
    (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * (2 * M * (N : ℝ) * ρ₀ / η)
  have hL_nn : 0 ≤ L_E := by dsimp only [L_E]; positivity
  let f : ℝ → ℝ := fun s ↦ blockResProd ρ₀ N K k x η M s u
  let f' : ℝ → ℝ := fun s ↦ -∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M s j u
  have hf_der : ∀ s, HasDerivAt f (f' s) s := fun s ↦
    hasDerivAt_blockResProd_energy ρ₀ N K k x hη.ne' hM.ne' s u
  have hbound : ∀ c : ℝ, |f' c| ≤ L_E := fun c ↦ by
    change |-(∑ j : Fin K, blockResProdDeriv ρ₀ N K k x η M c j u)| ≤ L_E
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsplit : (∑ j : Fin K, |blockResProdDeriv ρ₀ N K k x η M c j u|) ≤
        ∑ j ∈ blkInSet K, ∑ r : Fin k,
          ((4 / 3 : ℝ) * M) ^ (k - 1) *
            smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u) *
            |lorentzTermDeriv ρ₀ N (x r) η c (u j)| := by
      have hsum_blk : (∑ j : Fin K, |blockResProdDeriv ρ₀ N K k x η M c j u|) =
          ∑ j ∈ blkInSet K, |blockResProdDeriv ρ₀ N K k x η M c j u| := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ blkInSet K)]
        have h1 : Finset.univ.filter (· ∈ blkInSet K) = blkInSet K := by
          ext j; simp
        have h2 : ∑ j ∈ Finset.univ.filter (· ∉ blkInSet K),
            |blockResProdDeriv ρ₀ N K k x η M c j u| = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_filter] at hj
          simp only [blockResProdDeriv_def, hj.2, ↓reduceIte, abs_zero]
        rw [h1, h2, add_zero]
      rw [hsum_blk]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [blockResProdDeriv_def, hj, ↓reduceIte]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have hprod : |∏ s ∈ Finset.univ.erase r,
          smoothCap M (imResBlk ρ₀ N K (x s) η c u)| ≤ ((4 / 3 : ℝ) * M) ^ (k - 1) := by
        rw [Finset.abs_prod]
        calc ∏ s ∈ Finset.univ.erase r, |smoothCap M (imResBlk ρ₀ N K (x s) η c u)|
            ≤ ∏ _s ∈ Finset.univ.erase r, ((4 / 3 : ℝ) * M) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ ?_
              rw [abs_of_nonneg (smoothCap_nonneg hM
                (imResBlk_nonneg hρ hη.le N K (x s) c u))]
              exact smoothCap_le hM _
          _ = ((4 / 3 : ℝ) * M) ^ (k - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                Finset.card_fin]
      have hcap : |smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u)| =
          smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u) :=
        abs_of_nonneg (smoothCapDeriv_bounds M _).1
      rw [hcap]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod (smoothCapDeriv_bounds M _).1) (abs_nonneg _)
    calc ∑ j : Fin K, |blockResProdDeriv ρ₀ N K k x η M c j u|
        ≤ ∑ j ∈ blkInSet K, ∑ r : Fin k, ((4 / 3 : ℝ) * M) ^ (k - 1) *
            smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u) *
            |lorentzTermDeriv ρ₀ N (x r) η c (u j)| := hsplit
      _ = ∑ r : Fin k, ((4 / 3 : ℝ) * M) ^ (k - 1) *
            smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u) *
            ∑ j ∈ blkInSet K, |lorentzTermDeriv ρ₀ N (x r) η c (u j)| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ r : Fin k, ((4 / 3 : ℝ) * M) ^ (k - 1) *
            smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u) *
            (((N : ℝ) * ρ₀ / η) * imResBlk ρ₀ N K (x r) η c u) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (by positivity) (smoothCapDeriv_bounds M _).1)
          have hsub : ∑ j ∈ blkInSet K, |lorentzTermDeriv ρ₀ N (x r) η c (u j)| ≤
              ∑ j ∈ blkInSet K,
                ((N : ℝ) * ρ₀ / η) * lorentzTerm ρ₀ N (x r) η c (u j) :=
            Finset.sum_le_sum fun j _ ↦
              abs_lorentzTermDeriv_le_mul_lorentzTerm_lfc hρ hη N (x r) c (u j)
          calc ∑ j ∈ blkInSet K, |lorentzTermDeriv ρ₀ N (x r) η c (u j)|
              ≤ ((N : ℝ) * ρ₀ / η) *
                  ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N (x r) η c (u j) := by
                rwa [← Finset.mul_sum] at hsub
            _ = ((N : ℝ) * ρ₀ / η) * imResBlk ρ₀ N K (x r) η c u := by
                rw [imResBlk_def]
      _ ≤ ∑ _r : Fin k, ((4 / 3 : ℝ) * M) ^ (k - 1) * (2 * M * (N : ℝ) * ρ₀ / η) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hcap := smoothCapDeriv_mul_le_lfc hM (imResBlk_nonneg hρ hη.le N K (x r) c u)
          have hrew : ((4 / 3 : ℝ) * M) ^ (k - 1) *
              smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u) *
              (((N : ℝ) * ρ₀ / η) * imResBlk ρ₀ N K (x r) η c u) =
              ((4 / 3 : ℝ) * M) ^ (k - 1) * (((N : ℝ) * ρ₀ / η) *
                (smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u) *
                  imResBlk ρ₀ N K (x r) η c u)) := by ring
          rw [hrew]
          have h1 : ((N : ℝ) * ρ₀ / η) *
              (smoothCapDeriv M (imResBlk ρ₀ N K (x r) η c u) *
                imResBlk ρ₀ N K (x r) η c u) ≤
              ((N : ℝ) * ρ₀ / η) * (2 * M) :=
            mul_le_mul_of_nonneg_left hcap (by positivity)
          calc ((4 / 3 : ℝ) * M) ^ (k - 1) * (((N : ℝ) * ρ₀ / η) * _)
              ≤ ((4 / 3 : ℝ) * M) ^ (k - 1) * (((N : ℝ) * ρ₀ / η) * (2 * M)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((4 / 3 : ℝ) * M) ^ (k - 1) * (2 * M * (N : ℝ) * ρ₀ / η) := by ring
      _ = L_E := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp only [L_E]; ring
  have hf_aux : ∀ a b : ℝ, a < b → |f a - f b| ≤ L_E * |a - b| := fun a b hab ↦ by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun s _ ↦ (hf_der s).continuousAt.continuousWithinAt) fun s _ ↦ hf_der s
    have hdiff : f b - f a = f' c * (b - a) := (div_eq_iff (sub_pos.mpr hab).ne').mp hc.symm
    rw [abs_sub_comm a b, abs_sub_comm (f a) (f b), hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hbound c) (sub_pos.mpr hab).le
  rcases lt_trichotomy E₁ E₂ with hlt | rfl | hgt
  · exact hf_aux E₁ E₂ hlt
  · simp
  · rw [abs_sub_comm E₁ E₂, abs_sub_comm (f E₁) (f E₂)]
    exact hf_aux E₂ E₁ hgt

lemma rigidity_tau_half_le_rigidityTol {κ' τ : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ i : Fin N,
      3 * bulkRigidityScale N (κ' / 2) (τ / 2) ≤ rigidityTol N τ i := by
  have hκ'_pos : 0 < κ' := hκ'.1
  obtain ⟨N₁, hN₁⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 2 * τ) (by positivity)
    (3 * (κ' / 4) ^ (-(1 / 3 : ℝ)))
  refine ⟨max 1 N₁, le_max_left _ _, fun N hN i ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hm_ge : (1 : ℝ) ≤ (min (i.val + 1) (N - i.val) : ℕ) := by
    have : 1 ≤ min (i.val + 1) (N - i.val) := le_min (Nat.succ_pos _) (Nat.sub_pos_of_lt i.isLt)
    exact_mod_cast this
  have hm_le : ((min (i.val + 1) (N - i.val) : ℕ) : ℝ) ≤ (N : ℝ) := by
    have : min (i.val + 1) (N - i.val) ≤ N := (min_le_right _ _).trans (Nat.sub_le _ _)
    exact_mod_cast this
  have hpow_min : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      ((min (i.val + 1) (N - i.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hm_le (by norm_num)
  have hN1_bd := hN₁ N ((le_max_right _ _).trans hN)
  have hinv_tau : 3 * (κ' / 4) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 * τ)) ≤ 1 := by
    have hpow_pos : 0 < (N : ℝ) ^ (2 * τ) := Real.rpow_pos_of_pos hN_pos _
    rw [Real.rpow_neg hN_pos.le, mul_inv_le_iff₀ hpow_pos, one_mul]
    exact hN1_bd
  have hr_lb : 40 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ rigidityTol N τ i := by
    rw [rigidityTol_def]
    calc 40 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
        = 40 * ((N : ℝ) ^ (4 * τ) *
            (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; ring
      _ = 40 * (N : ℝ) ^ (4 * τ) *
            (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by ring
      _ ≤ 40 * (N : ℝ) ^ (4 * τ) *
            ((min (i.val + 1) (N - i.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
            (N : ℝ) ^ (-(2 / 3 : ℝ)) := by gcongr
  have hscale : 3 * bulkRigidityScale N (κ' / 2) (τ / 2) =
      (3 * (κ' / 4) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 * τ))) *
        (40 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by
    rw [bulkRigidityScale_def]
    have h1 : (κ' / 2) / 2 = κ' / 4 := by ring
    have h2 : -(1 : ℝ) + 4 * (τ / 2) = (-(2 * τ)) + (-(1 : ℝ) + 4 * τ) := by ring
    rw [h1, h2, Real.rpow_add hN_pos]; ring
  calc 3 * bulkRigidityScale N (κ' / 2) (τ / 2)
      ≤ 1 * (40 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by rw [hscale]; gcongr
    _ = 40 * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := one_mul _
    _ ≤ rigidityTol N τ i := hr_lb

lemma subExtMerge_mem_extRigidEvent_of_rig {N A L off K : ℕ}
    (hA : 1 ≤ A) (hNL : A + L < N) (hL_sub : off + K < L) {κ' τ : ℝ}
    (h_tol : ∀ i : Fin N, 3 * bulkRigidityScale N (κ' / 2) (τ / 2) ≤ rigidityTol N τ i)
    {w : Fin L → ℝ}
    (hw_ch : w ∈ blockChamber L (classicalIncLoc N (blockLeftIdx hA hNL).1)
      (classicalIncLoc N (blockRightIdx hNL).1))
    (hw_rig : ∀ i : Fin L,
      |w i - classicalIncLoc N ⟨A + i.val, by omega⟩| ≤
        3 * bulkRigidityScale N (κ' / 2) (τ / 2)) :
    let z_big : BlockExt N A L → ℝ := fun r ↦ classicalIncLoc N r.1
    subExtMerge hL_sub hNL z_big (fun r : BlockExt L off K ↦ w r.1) ∈
      extRigidEvent N (A + off) K τ := by
  intro z_big
  have hz_ch : z_big ∈ extWeylChamber N A L := by
    rw [extWeylChamber_def]
    exact fun p q hpq ↦ strictMono_classicalIncLoc N hpq
  rw [extRigidEvent_def]
  refine ⟨subExtMerge_mem_extWeylChamber_of_blockChamber hA hNL hL_sub hz_ch hw_ch,
    fun r ↦ ?_⟩
  dsimp only [subExtMerge]
  split_ifs with hr
  · have h_eq : (⟨A + (r.1.val - A), by omega⟩ : Fin N) = r.1 := by ext; dsimp; omega
    have h1 := hw_rig ⟨r.1.val - A, by omega⟩
    rw [h_eq] at h1
    exact h1.trans (h_tol r.1)
  · dsimp only [z_big]
    rw [sub_self, abs_zero]
    exact rigidityTol_nonneg N τ r.1

lemma farPhiInd_subExtMerge_abs_le {E κ' τ C_m C_E_tot : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hCm : 0 ≤ C_m) (hCE : 0 ≤ C_E_tot) :
    ∃ (N₀ : ℕ) (C_far : ℝ), 16 ≤ N₀ ∧ 0 < C_far ∧
      ∀ (N A L off K : ℕ) (hA : 1 ≤ A) (hNL : A + L < N) (hoff1 : 1 ≤ off)
        (hL_sub : off + K < L), N₀ ≤ N →
        κ' * (N : ℝ) ≤ (A + off : ℝ) + 1 →
        ((A + off + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (L : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ((L - K : ℕ) : ℝ) ≤ 2 * C_m * (N : ℝ) ^ (4 * τ) + 2 →
        ∀ {E₁ : ℝ},
          |E₁ - E| ≤ C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) →
          (1 / 3 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
            min (E₁ - classicalIncLoc N
                  (blockLeftIdx (by omega : 1 ≤ A + off) (by omega : (A + off) + K < N)).1)
                (classicalIncLoc N
                  (blockRightIdx (by omega : (A + off) + K < N)).1 - E₁) →
          ∀ {y_loc : BlockExt L off K → ℝ},
            let z_big : BlockExt N A L → ℝ := fun r ↦ classicalIncLoc N r.1
            let y_eff := subExtMerge hL_sub hNL z_big y_loc
            let y₀ : BlockExt N (A + off) K → ℝ := fun r ↦ classicalIncLoc N r.1
            y_eff ∈ extRigidEvent N (A + off) K τ →
            (∀ r : BlockExt N (A + off) K, A ≤ r.1.val → r.1.val < A + L →
              |y_eff r - classicalIncLoc N r.1| ≤
                3 * bulkRigidityScale N (κ' / 2) (τ / 2)) →
            ∀ s ∈ Icc (0 : ℝ) 1,
            ∀ E' ∈ Icc (E₁ - C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
                       (E₁ + C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)),
              |farPhiInd (by omega : 1 ≤ A + off) (by omega : (A + off) + K < N)
                ((N : ℝ) ^ (-(24 / 25 : ℝ))) y_eff y₀ s E'| ≤
                C_far * (N : ℝ) ^ (-(26 / 25 : ℝ) + 6 * τ) := by
  let c_E : ℝ := min (2 + E) (2 - E) / 2
  have hcE_pos : 0 < c_E := by
    have : 0 < 2 + E := by linarith [hE.1]
    have : 0 < 2 - E := by linarith [hE.2]
    dsimp only [c_E]; positivity
  let ρ_min : ℝ := Real.sqrt (2 * c_E) / (2 * Real.pi)
  have hρmin_pos : 0 < ρ_min := by dsimp only [ρ_min]; positivity
  have hκ'_pos : 0 < κ' := hκ'.1
  let κ₀ : ℝ := κ' / 2
  have hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by dsimp only [κ₀]; linarith, by dsimp only [κ₀]; linarith [hκ'.2]⟩
  let C_sp : ℝ := 2 * Real.pi / Real.sqrt κ₀
  let C_bulk : ℝ := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  let C_rig : ℝ := 120 * (κ' / 4) ^ (-(1 / 3 : ℝ))
  let C_w : ℝ := 2 * C_sp + 2 * C_bulk + 4
  let C_far : ℝ := (2 * C_m + 2) * C_rig * (2 * C_w / Real.pi) / ρ_min
  have hCsp_nn : 0 ≤ C_sp := by dsimp only [C_sp]; positivity
  have hCbulk_pos : 0 < C_bulk := by dsimp only [C_bulk]; positivity
  have hCrig_pos : 0 < C_rig := by dsimp only [C_rig]; positivity
  have hCw_pos : 0 < C_w := by dsimp only [C_w]; positivity
  have hCfar_pos : 0 < C_far := by dsimp only [C_far]; positivity
  obtain ⟨N₁, hN₁⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := (1 : ℝ) - 4 * τ) (by linarith)
    ((2 * C_E_tot) / c_E)
  obtain ⟨N₂, hN₂⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := (1 / 4 : ℝ) - 4 * τ) (by linarith)
      (12 * (2 * C_E_tot + C_bulk))
  obtain ⟨N₃, hN₃⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := (1 : ℝ)) one_pos (2 / κ')
  refine ⟨max 16 (max N₁ (max N₂ N₃)), C_far, le_max_left _ _, hCfar_pos, ?_⟩
  intro N A L off K hA hNL hoff1 hL_sub hN_ge ha_lo haK_hi hL_ub hLK E₁ hE1_bd hsep
    y_loc z_big y_eff y₀ hy_eff hy_eff_rig s hs E' hE'_mem
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have ha : 1 ≤ A + off := by omega
  have hN : (A + off) + K < N := by omega
  have hE'1_bd : |E' - E₁| ≤ C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) :=
    abs_le.mpr ⟨by linarith [hE'_mem.1], by linarith [hE'_mem.2]⟩
  have hE'_E_bd : |E' - E| ≤ 2 * C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    calc |E' - E| = |(E' - E₁) + (E₁ - E)| := by ring_nf
      _ ≤ |E' - E₁| + |E₁ - E| := abs_add_le _ _
      _ ≤ C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) +
            C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := add_le_add hE'1_bd hE1_bd
      _ = 2 * C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by ring
  have hN1_bd : |E' - E| ≤ c_E := by
    have hpow := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN_ge))
    have hp_pos : 0 < (N : ℝ) ^ ((1 : ℝ) - 4 * τ) := Real.rpow_pos_of_pos hN_pos _
    have hdiv : (2 * C_E_tot) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ c_E := by
      rw [show -(1 : ℝ) + 4 * τ = -((1 : ℝ) - 4 * τ) by ring, Real.rpow_neg hN_pos.le,
        ← div_eq_mul_inv, div_le_iff₀ hp_pos]
      rw [div_le_iff₀ hcE_pos] at hpow
      linarith
    exact hE'_E_bd.trans hdiv
  have hρE'_lo : ρ_min ≤ stdSemicircleDensity E' :=
    (abs_stdSemicircleDensity_sub_le hE hN1_bd).1
  set L_0 : ℝ := (N : ℝ) ^ (-(24 / 25 : ℝ))
  have hL0_pos : 0 < L_0 := Real.rpow_pos_of_pos hN_pos _
  set y_s : BlockExt N (A + off) K → ℝ := extInterp y_eff y₀ s
  set y_L : ℝ := y_s (blockLeftIdx ha hN)
  set y_R : ℝ := y_s (blockRightIdx hN)
  rw [farPhiInd_def]
  by_cases hE'_win : E' ∈ Icc (y_L - L_0) (y_R + L_0)
  · rw [Set.indicator_of_mem hE'_win, farPhi_def, farG_def]
    have hy0_rig : y₀ ∈ extRigidEvent N (A + off) K τ :=
      classicalIncLoc_mem_extRigidEvent_lfc hN1 τ
    have hys_rig : y_s ∈ extRigidEvent N (A + off) K τ :=
      extInterp_mem_extRigidEvent hy_eff hy0_rig hs
    rw [extRigidEvent_def, extWeylChamber_def] at hys_rig
    have hy_LR : y_L < y_R := by
      refine hys_rig.1 (blockLeftIdx ha hN) (blockRightIdx hN) ?_
      rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega
    have hw_lt : y_L - 2 * L_0 < y_R + 2 * L_0 := by linarith only [hy_LR, hL0_pos]
    have hE'_w : E' ∈ Icc (y_L - 2 * L_0) (y_R + 2 * L_0) :=
      ⟨by linarith only [hE'_win.1, hL0_pos], by linarith only [hE'_win.2, hL0_pos]⟩
    let S_far := Finset.univ.filter fun r : BlockExt N (A + off) K ↦
      y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
    let S_diff := Finset.univ.filter fun r : BlockExt N (A + off) K ↦
      A ≤ r.1.val ∧ r.1.val < A + L
    have hzero : ∀ r : BlockExt N (A + off) K, r ∉ S_diff → y₀ r - y_eff r = 0 := by
      intro r hr
      simp only [S_diff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      dsimp only [y_eff, subExtMerge]
      simp only [hr, ↓reduceDIte]
      dsimp only [y₀, z_big]
      ring
    have hsum_eq : (∑ r ∈ S_far, (y₀ r - y_eff r) *
          tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E') =
        ∑ r ∈ S_far ∩ S_diff, (y₀ r - y_eff r) *
          tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E' := by
      rw [← Finset.sum_filter_add_sum_filter_not S_far (· ∈ S_diff)]
      have hsub1 : (S_far.filter (· ∈ S_diff)) = S_far ∩ S_diff := by
        ext r; simp [Finset.mem_inter, Finset.mem_filter]
      have hsub2 : ∑ r ∈ S_far.filter (· ∉ S_diff), (y₀ r - y_eff r) *
            tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E' = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_filter] at hr
        rw [hzero r hr.2, zero_mul]
      rw [hsub1, hsub2, add_zero]
    have hcard_diff : ((S_far ∩ S_diff).card : ℝ) ≤ (2 * C_m + 2) * (N : ℝ) ^ (4 * τ) := by
      have hinj : Function.Injective (fun r : BlockExt N (A + off) K ↦ r.1.val) := by
        intro r₁ r₂ heq; ext; exact heq
      have himg_sub : (S_diff.image (fun r : BlockExt N (A + off) K ↦ r.1.val)) ⊆
          Finset.Ico A (A + L) \ Finset.Ico (A + off) (A + off + K) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨r, hr, rfl⟩
        simp only [S_diff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico]
        have hr_ext := r.2
        exact ⟨hr, by omega⟩
      have hico_sub : Finset.Ico (A + off) (A + off + K) ⊆ Finset.Ico A (A + L) := by
        intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
      have hcard_nat : (S_far ∩ S_diff).card ≤ L - K := by
        calc (S_far ∩ S_diff).card
            ≤ S_diff.card := Finset.card_le_card Finset.inter_subset_right
          _ = (S_diff.image (fun r : BlockExt N (A + off) K ↦ r.1.val)).card :=
              (Finset.card_image_of_injective S_diff hinj).symm
          _ ≤ (Finset.Ico A (A + L) \ Finset.Ico (A + off) (A + off + K)).card :=
              Finset.card_le_card himg_sub
          _ = (Finset.Ico A (A + L)).card - (Finset.Ico (A + off) (A + off + K)).card :=
              Finset.card_sdiff_of_subset hico_sub
          _ = L - K := by simp [Nat.card_Ico]
      have h1 : ((S_far ∩ S_diff).card : ℝ) ≤ ((L - K : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (4 * τ) :=
        Real.one_le_rpow h1_le_N (by positivity)
      calc ((S_far ∩ S_diff).card : ℝ)
          ≤ 2 * C_m * (N : ℝ) ^ (4 * τ) + 2 := h1.trans hLK
        _ ≤ 2 * C_m * (N : ℝ) ^ (4 * τ) + 2 * (N : ℝ) ^ (4 * τ) := by linarith only [hpow1]
        _ = (2 * C_m + 2) * (N : ℝ) ^ (4 * τ) := by ring
    have hL_bulk_bd : (blockLeftIdx ha hN).1.val + 1 ≤ N ∧
        κ₀ * (N : ℝ) ≤ ((blockLeftIdx ha hN).1.val + 1 : ℝ) ∧
        ((blockRightIdx hN).1.val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      have hN3_bd := hN₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hN_ge)))
      have hκ_N : 2 ≤ κ' * (N : ℝ) := by
        rw [Real.rpow_one, div_le_iff₀ hκ'_pos] at hN3_bd
        linarith only [hN3_bd]
      refine ⟨by rw [blockLeftIdx_def]; dsimp; omega, ?_, ?_⟩
      · rw [blockLeftIdx_def]; dsimp
        have hsub : ((A + off - 1 : ℕ) : ℝ) + 1 = (A : ℝ) + (off : ℝ) := by
          rw [Nat.cast_sub ha, Nat.cast_one, Nat.cast_add]; ring
        rw [hsub]
        have h2 : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) - 1 := by
          dsimp only [κ₀]; linarith only [hκ_N]
        linarith only [ha_lo, h2]
      · rw [blockRightIdx_def]; dsimp; push_cast
        have h1 : (A : ℝ) + (off : ℝ) + (K : ℝ) ≤ (1 - κ') * (N : ℝ) := by
          push_cast at haK_hi; exact haK_hi
        have h2 : (1 - κ') * (N : ℝ) + 1 ≤ (1 - κ₀) * (N : ℝ) := by
          dsimp only [κ₀]; linarith only [hκ_N]
        linarith only [h1, h2]
    have hyL_err : |y_L - classicalIncLoc N (blockLeftIdx ha hN).1| ≤
        C_bulk * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      have h1 := hys_rig.2 (blockLeftIdx ha hN)
      have hkR : ((blockLeftIdx ha hN).1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) := by
        have hle : (blockLeftIdx ha hN).1.val ≤ (blockRightIdx hN).1.val := by
          rw [blockLeftIdx_def, blockRightIdx_def]; dsimp; omega
        have : ((blockLeftIdx ha hN).1.val : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) := by
          exact_mod_cast Nat.le_trans hle (Nat.le_succ _)
        exact this.trans hL_bulk_bd.2.2
      have h2 := rigidityTol_le_bulkRigidityScale_of_le (τ := τ) hN1 hκ'.1 hL_bulk_bd.2.1 hkR
      rw [bulkRigidityScale_def] at h2
      exact h1.trans h2
    have hyR_err : |y_R - classicalIncLoc N (blockRightIdx hN).1| ≤
        C_bulk * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      have h1 := hys_rig.2 (blockRightIdx hN)
      have hkL : (κ' / 2) * (N : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) := by
        have hle : (blockLeftIdx ha hN).1.val ≤ (blockRightIdx hN).1.val := by
          rw [blockLeftIdx_def, blockRightIdx_def]; dsimp; omega
        have : ((blockLeftIdx ha hN).1.val + 1 : ℝ) ≤ ((blockRightIdx hN).1.val + 1 : ℝ) := by
          exact_mod_cast Nat.succ_le_succ hle
        exact hL_bulk_bd.2.1.trans this
      have hkR : ((blockRightIdx hN).1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) :=
        le_trans (by linarith only [hL_bulk_bd.2.2]) hL_bulk_bd.2.2
      have h2 := rigidityTol_le_bulkRigidityScale_of_le (τ := τ) hN1 hκ'.1 hkL hkR
      rw [bulkRigidityScale_def] at h2
      exact h1.trans h2
    have hw_width : (y_R + 2 * L_0) - (y_L - 2 * L_0) ≤ C_w * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hLR_le : (blockLeftIdx ha hN).1 ≤ (blockRightIdx hN).1 := by
        rw [Fin.le_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega
      have hsp := classicalIncLoc_sub_le_bulk hN1 hκ₀ hLR_le hL_bulk_bd.2.1 hL_bulk_bd.2.2
      have hdiff_idx : (blockRightIdx hN).1.val - (blockLeftIdx ha hN).1.val = K + 1 := by
        rw [blockRightIdx_def, blockLeftIdx_def]; dsimp; omega
      rw [hdiff_idx] at hsp
      have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hKL : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : K ≤ L)
        have h1N : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
          Real.one_le_rpow h1_le_N (by norm_num)
        push_cast; linarith only [hKL, hL_ub, h1N]
      have hsp_bd : classicalIncLoc N (blockRightIdx hN).1 -
          classicalIncLoc N (blockLeftIdx ha hN).1 ≤ 2 * C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc _ ≤ C_sp * ((K + 1 : ℕ) : ℝ) / (N : ℝ) := hsp
          _ ≤ C_sp * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) / (N : ℝ) := by gcongr
          _ = 2 * C_sp * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ))) := by
              rw [Real.rpow_neg_one]; ring
          _ = 2 * C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
              rw [← Real.rpow_add hN_pos]; congr 2; norm_num
      have hpow_blk : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith only [hτ_le])
      have hpow_L0 : L_0 ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_N (by norm_num)
      calc (y_R + 2 * L_0) - (y_L - 2 * L_0)
          = (y_R - classicalIncLoc N (blockRightIdx hN).1) -
              (y_L - classicalIncLoc N (blockLeftIdx ha hN).1) +
              (classicalIncLoc N (blockRightIdx hN).1 -
                classicalIncLoc N (blockLeftIdx ha hN).1) + 4 * L_0 := by ring
        _ ≤ C_bulk * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) +
              C_bulk * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) +
              2 * C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) + 4 * L_0 := by
            linarith only [(abs_le.mp hyR_err).2, (abs_le.mp hyL_err).1, hsp_bd]
        _ ≤ 2 * C_bulk * (N : ℝ) ^ (-(3 / 4 : ℝ)) + 2 * C_sp * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
              4 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hpow_blk hCbulk_pos.le
            linarith only [h1, hpow_L0]
        _ = (2 * C_sp + 2 * C_bulk + 4) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
    have hpt_term : ∀ r ∈ S_far ∩ S_diff,
        |(y₀ r - y_eff r) * tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E'| ≤
          (C_rig * (N : ℝ) ^ (-(1 : ℝ) + 2 * τ)) *
            ((2 * C_w / Real.pi) * (N : ℝ) ^ (24 / 25 : ℝ)) := fun r hr ↦ by
      rw [Finset.mem_inter] at hr
      have hr_far : y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r :=
        (Finset.mem_filter.mp hr.1).2
      have hr_diff : A ≤ r.1.val ∧ r.1.val < A + L := (Finset.mem_filter.mp hr.2).2
      have hnum : |y₀ r - y_eff r| ≤ C_rig * (N : ℝ) ^ (-(1 : ℝ) + 2 * τ) := by
        rw [abs_sub_comm]
        have h1 := hy_eff_rig r hr_diff.1 hr_diff.2
        rw [bulkRigidityScale_def] at h1
        have h2 : (κ' / 2) / 2 = κ' / 4 := by ring
        have h3 : -(1 : ℝ) + 4 * (τ / 2) = -(1 : ℝ) + 2 * τ := by ring
        rw [h2, h3] at h1
        calc |y_eff r - y₀ r| ≤ 3 * (40 * (κ' / 4) ^ (-(1 / 3 : ℝ)) *
            (N : ℝ) ^ (-(1 : ℝ) + 2 * τ)) := h1
          _ = C_rig * (N : ℝ) ^ (-(1 : ℝ) + 2 * τ) := by dsimp only [C_rig]; ring
      have hfar_out : y_s r < y_L - 2 * L_0 ∨ y_R + 2 * L_0 < y_s r := by
        rcases hr_far with hL | hR
        · exact Or.inl (by linarith only [hL, hL0_pos])
        · exact Or.inr (by linarith only [hR, hL0_pos])
      have hprod_lb : L_0 ^ 2 ≤ (y_s r - (y_L - 2 * L_0)) * (y_s r - (y_R + 2 * L_0)) := by
        rcases hr_far with hL | hR
        · have h1 : L_0 ≤ (y_L - 2 * L_0) - y_s r := by linarith only [hL]
          have h2 : L_0 ≤ (y_R + 2 * L_0) - y_s r := by linarith only [hL, hy_LR, hL0_pos]
          calc L_0 ^ 2 = L_0 * L_0 := sq L_0
            _ ≤ ((y_L - 2 * L_0) - y_s r) * ((y_R + 2 * L_0) - y_s r) :=
                mul_le_mul h1 h2 hL0_pos.le (hL0_pos.le.trans h1)
            _ = (y_s r - (y_L - 2 * L_0)) * (y_s r - (y_R + 2 * L_0)) := by ring
        · have h1 : L_0 ≤ y_s r - (y_L - 2 * L_0) := by linarith only [hR, hy_LR, hL0_pos]
          have h2 : L_0 ≤ y_s r - (y_R + 2 * L_0) := by linarith only [hR]
          calc L_0 ^ 2 = L_0 * L_0 := sq L_0
            _ ≤ (y_s r - (y_L - 2 * L_0)) * (y_s r - (y_R + 2 * L_0)) :=
                mul_le_mul h1 h2 hL0_pos.le (hL0_pos.le.trans h1)
      have hsqrt_lb : L_0 ≤
          Real.sqrt ((y_s r - (y_L - 2 * L_0)) * (y_s r - (y_R + 2 * L_0))) :=
        (Real.sqrt_sq hL0_pos.le).symm.trans_le (Real.sqrt_le_sqrt hprod_lb)
      have hsep_small : (2 * C_E_tot + C_bulk) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
          (1 / 12 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have hpow := hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hN_ge)))
        have hp_pos : 0 < (N : ℝ) ^ ((1 / 4 : ℝ) - 4 * τ) := Real.rpow_pos_of_pos hN_pos _
        have h1 : (2 * C_E_tot + C_bulk) * (N : ℝ) ^ (-((1 / 4 : ℝ) - 4 * τ)) ≤ 1 / 12 := by
          rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_iff₀ hp_pos]
          linarith only [hpow]
        calc (2 * C_E_tot + C_bulk) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)
            = ((2 * C_E_tot + C_bulk) * (N : ℝ) ^ (-((1 / 4 : ℝ) - 4 * τ))) *
                (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
          _ ≤ (1 / 12 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by gcongr
      have hsum_err : C_E_tot * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) +
            C_bulk * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
          (2 * C_E_tot + C_bulk) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
        have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by positivity
        nlinarith [hCE]
      have hdist_E' : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |y_s r - E'| := by
        have hsepL := (le_min_iff.mp hsep).1
        have hsepR := (le_min_iff.mp hsep).2
        rcases r.2 with hrL | hrR
        · have hle : r.1 ≤ (blockLeftIdx ha hN).1 := by
            rw [Fin.le_def, blockLeftIdx_def]; dsimp; omega
          have hy_le : y_s r ≤ y_L := hle.eq_or_lt.elim
            (fun heq ↦ (congrArg y_s (Subtype.ext heq)).le) fun hlt ↦ (hys_rig.1 _ _ hlt).le
          have h_lb : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ E' - y_s r := by
            linarith only [hsepL, (abs_le.mp hE'1_bd).1, (abs_le.mp hyL_err).2, hy_le,
              hsep_small, hsum_err]
          rw [abs_sub_comm]; exact h_lb.trans (le_abs_self _)
        · have hle : (blockRightIdx hN).1 ≤ r.1 := by
            rw [Fin.le_def, blockRightIdx_def]; dsimp; omega
          have hy_ge : y_R ≤ y_s r := hle.eq_or_lt.elim
            (fun heq ↦ (congrArg y_s (Subtype.ext heq)).le) fun hlt ↦ (hys_rig.1 _ _ hlt).le
          have h_lb : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ y_s r - E' := by
            linarith only [hsepR, (abs_le.mp hE'1_bd).2, (abs_le.mp hyR_err).1, hy_ge,
              hsep_small, hsum_err]
          exact h_lb.trans (le_abs_self _)
      have htk_nn : 0 ≤ tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E' :=
        tricomiKernel_nonneg hw_lt hfar_out hE'_w
      have htk_fin : |tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E'| ≤
          (2 * C_w / Real.pi) * (N : ℝ) ^ (24 / 25 : ℝ) := by
        rw [abs_of_nonneg htk_nn]
        have hden_pos : 0 < 2 * Real.pi * L_0 * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
          positivity
        calc tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E'
            ≤ ((y_R + 2 * L_0) - (y_L - 2 * L_0)) /
                (2 * Real.pi * Real.sqrt ((y_s r - (y_L - 2 * L_0)) *
                  (y_s r - (y_R + 2 * L_0))) * |y_s r - E'|) :=
              tricomiKernel_le hw_lt hfar_out hE'_w
          _ ≤ (C_w * (N : ℝ) ^ (-(3 / 4 : ℝ))) /
                (2 * Real.pi * L_0 * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))) := by
              have hnum_nn : 0 ≤ (y_R + 2 * L_0) - (y_L - 2 * L_0) := sub_nonneg.mpr hw_lt.le
              gcongr
          _ = (2 * C_w / Real.pi) * (N : ℝ) ^ (24 / 25 : ℝ) := by
              dsimp only [L_0]; rw [div_eq_iff hden_pos.ne']
              have hpow_mul : (N : ℝ) ^ (24 / 25 : ℝ) * (N : ℝ) ^ (-(24 / 25 : ℝ)) = 1 := by
                rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
              calc C_w * (N : ℝ) ^ (-(3 / 4 : ℝ))
                  = (C_w * ((N : ℝ) ^ (24 / 25 : ℝ) * (N : ℝ) ^ (-(24 / 25 : ℝ)))) *
                      (N : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [hpow_mul, mul_one]
                _ = (2 * C_w / Real.pi) * (N : ℝ) ^ (24 / 25 : ℝ) *
                      (2 * Real.pi * (N : ℝ) ^ (-(24 / 25 : ℝ)) *
                        (1 / 4 * (N : ℝ) ^ (-(3 / 4 : ℝ)))) := by
                    field_simp [Real.pi_ne_zero]; ring
      rw [abs_mul]; exact mul_le_mul hnum htk_fin (abs_nonneg _) (by positivity)
    have hpow_tot : (N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (4 * τ) *
        (N : ℝ) ^ (-(1 : ℝ) + 2 * τ) * (N : ℝ) ^ (24 / 25 : ℝ) =
        (N : ℝ) ^ (-(26 / 25 : ℝ) + 6 * τ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hρmin_pos hρE'_lo), div_le_iff₀
      (lt_of_lt_of_le hρmin_pos hρE'_lo), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 / (N : ℝ))), hsum_eq]
    calc (1 / (N : ℝ)) * |∑ r ∈ S_far ∩ S_diff, (y₀ r - y_eff r) *
            tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E'|
        ≤ (1 / (N : ℝ)) * ∑ r ∈ S_far ∩ S_diff, |(y₀ r - y_eff r) *
            tricomiKernel (y_L - 2 * L_0) (y_R + 2 * L_0) (y_s r) E'| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (N : ℝ)) * ∑ _r ∈ S_far ∩ S_diff, (C_rig * (N : ℝ) ^ (-(1 : ℝ) + 2 * τ)) *
              ((2 * C_w / Real.pi) * (N : ℝ) ^ (24 / 25 : ℝ)) := by
          gcongr with r hr; exact hpt_term r hr
      _ = (N : ℝ) ^ (-(1 : ℝ)) * ((S_far ∩ S_diff).card : ℝ) *
            (C_rig * (N : ℝ) ^ (-(1 : ℝ) + 2 * τ)) *
            ((2 * C_w / Real.pi) * (N : ℝ) ^ (24 / 25 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_neg_one]; ring
      _ ≤ (N : ℝ) ^ (-(1 : ℝ)) * ((2 * C_m + 2) * (N : ℝ) ^ (4 * τ)) *
            (C_rig * (N : ℝ) ^ (-(1 : ℝ) + 2 * τ)) *
            ((2 * C_w / Real.pi) * (N : ℝ) ^ (24 / 25 : ℝ)) := by gcongr
      _ = (C_far * ρ_min) * (N : ℝ) ^ (-(26 / 25 : ℝ) + 6 * τ) := by
          dsimp only [C_far]; rw [← hpow_tot]; field_simp [hρmin_pos.ne']
      _ ≤ (C_far * (N : ℝ) ^ (-(26 / 25 : ℝ) + 6 * τ)) * stdSemicircleDensity E' := by
          rw [mul_comm C_far ρ_min, mul_assoc, mul_comm ρ_min]; gcongr
  · rw [Set.indicator_of_notMem hE'_win, abs_zero]; positivity

end ProbabilityTheory
