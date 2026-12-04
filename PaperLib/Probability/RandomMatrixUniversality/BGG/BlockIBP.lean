/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockScore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by Parts for Wall-Localized Conditional Block Weights

Proves exact 1D Fubini + Fundamental Theorem of Calculus integration by parts for
`wallBlockWeight` on `closedBox K yL yR`:

1. `setIntegral_coord_ibp`: single-coordinate IBP identity vanishing via boundary zeros of
   `wallBlockWeight` on each 1D slice `(L, R) ⊆ [yL, yR]`.
2. `setIntegral_mul_neg_blockDivRig`: total IBP identity
   `∫ F * (-blockDivRig φ) * w = ∫ (∑_j ∂_j F * φ(u_j)) * w`.
3. `setIntegral_neg_blockDivRig_eq_zero`: zero-mean identity `∫ (-blockDivRig φ) * w = 0`.
4. `cov_neg_blockDivRig_eq`: exact unnormalized covariance identity matching `HolleyFKG`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Fubini decomposition & coordinatewise derivative of `wallBlockWeight` -/

private lemma setIntegral_closedBox_insertNth {n : ℕ} (k : Fin (n + 1)) {a b : ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IntegrableOn f (closedBox (n + 1) a b)) :
    ∫ x in closedBox (n + 1) a b, f x =
      ∫ z in closedBox n a b, ∫ t in Icc a b, f (k.insertNth t z) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) k
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  have he_inv (p : ℝ × (Fin n → ℝ)) : e.symm p = k.insertNth p.1 p.2 := rfl
  have hpre : e ⁻¹' (Icc a b ×ˢ closedBox n a b) = closedBox (n + 1) a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, closedBox_def, Set.mem_pi, Set.mem_univ,
      forall_true_left, e, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨hk, htail⟩ i
      by_cases hik : i = k
      · subst hik; exact hk
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; exact htail j
    · intro hx; exact ⟨hx k, fun j ↦ hx (k.succAbove j)⟩
  have hpre_img : e.symm '' (Icc a b ×ˢ closedBox n a b) = closedBox (n + 1) a b := by
    rw [← hpre]; ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa using hp
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
  have hmp_symm : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := hmp.symm e
  have h1 : ∫ x in closedBox (n + 1) a b, f x =
      ∫ p in Icc a b ×ˢ closedBox n a b, f (k.insertNth p.1 p.2)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    rw [← hpre_img, hmp_symm.setIntegral_image_emb e.symm.measurableEmbedding f
      (Icc a b ×ˢ closedBox n a b)]
    refine setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_closedBox n a b))
      fun p _ ↦ by rw [he_inv]
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (k.insertNth p.1 p.2))
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        ((volume : Measure (Fin n → ℝ)).restrict (closedBox n a b))) := by
    rw [Measure.prod_restrict]
    have hcomp := (hmp_symm.integrableOn_comp_preimage e.symm.measurableEmbedding
      (s := closedBox (n + 1) a b) (f := f)).mpr hf
    have hpre2 : e.symm ⁻¹' closedBox (n + 1) a b = Icc a b ×ˢ closedBox n a b := by
      rw [← hpre_img, Set.preimage_image_eq _ e.symm.injective]
    rw [hpre2] at hcomp
    exact hcomp
  rw [h1, ← Measure.prod_restrict]
  exact integral_prod_symm (fun p : ℝ × (Fin n → ℝ) ↦ f (k.insertNth p.1 p.2)) hint_prod

/-- Inside `rigidBlockDomain`, `t ↦ wallBlockWeight (update u k t)` has derivative
`blockScoreRig * wallBlockWeight`. -/
theorem hasDerivAt_wallBlockWeight_update {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (_hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {u : Fin K → ℝ} {k : Fin K} {t : ℝ}
    (ht : Function.update u k t ∈ rigidBlockDomain ha hN Δ₀ y) :
    HasDerivAt (fun s : ℝ ↦ wallBlockWeight ha hN Δ₀ y (Function.update u k s))
      (blockScoreRig (le_of_lt hN) Δ₀ y (Function.update u k t) k *
        wallBlockWeight ha hN Δ₀ y (Function.update u k t)) t := by
  have hopen := isOpen_rigidBlockDomain ha hN Δ₀ y
  have hupd_cont : Continuous (fun s : ℝ ↦ Function.update u k s) :=
    continuous_pi fun j ↦ by
      by_cases h : j = k
      · subst h; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne h]; exact continuous_const
  have hmem_nhds :
      {s : ℝ | Function.update u k s ∈ rigidBlockDomain ha hN Δ₀ y} ∈ 𝓝 t :=
    (hopen.preimage hupd_cont).mem_nhds ht
  have hev : (fun s : ℝ ↦ wallBlockWeight ha hN Δ₀ y (Function.update u k s)) =ᶠ[𝓝 t]
      fun s ↦ blockPolyRaw y (Function.update u k s) *
        wallFactor (le_of_lt hN) Δ₀ (Function.update u k s) := by
    filter_upwards [hmem_nhds] with s hs
    rw [wallBlockWeight_def, condBlockWeightReal_eq_blockPolyRaw,
      Set.indicator_of_mem (rigidBlockDomain_def ha hN Δ₀ y ▸ hs).1]
  have hd_poly := hasDerivAt_blockPolyRaw_update y k u t
  have hpoly_val := blockPolyDerivCoord_eq_score0_mul ha hN hy
    (rigidBlockDomain_def ha hN Δ₀ y ▸ ht).1 k
  have hwf_eq : (fun s : ℝ ↦ wallFactor (le_of_lt hN) Δ₀ (Function.update u k s)) =
      fun s ↦ wallExp ((s - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
        ∏ i ∈ Finset.univ.erase k,
          wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) := by
    funext s
    rw [wallFactor_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hd_lin : HasDerivAt
      (fun s : ℝ ↦ (s - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀)
      (1 / Δ₀) t := by
    simpa using ((hasDerivAt_id' t).sub_const _).div_const Δ₀
  have hd_wf : HasDerivAt (fun s : ℝ ↦ wallFactor (le_of_lt hN) Δ₀ (Function.update u k s))
      (blockScoreWall (le_of_lt hN) Δ₀ (Function.update u k t) k *
        wallFactor (le_of_lt hN) Δ₀ (Function.update u k t)) t := by
    rw [hwf_eq]
    have hcomp := (hasDerivAt_wallExp _).comp t hd_lin
    have hmul := hcomp.mul_const (∏ i ∈ Finset.univ.erase k,
      wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀))
    refine hmul.congr_deriv ?_
    have hws := wallScore_mul_wallFactor_eq (le_of_lt hN) Δ₀ (Function.update u k t) k
    rw [Function.update_self] at hws
    have hprod_eq : (∏ i ∈ Finset.univ.erase k,
        wallExp ((Function.update u k t i -
          classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀)) =
        ∏ i ∈ Finset.univ.erase k,
          wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hws, hprod_eq]; ring
  have hd_prod := hd_poly.fun_mul hd_wf
  refine (hd_prod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hraw : blockPolyRaw y (Function.update u k t) =
      condBlockWeightReal ha hN y (Function.update u k t) := by
    rw [condBlockWeightReal_eq_blockPolyRaw,
      Set.indicator_of_mem (rigidBlockDomain_def ha hN Δ₀ y ▸ ht).1]
  rw [hpoly_val, hraw, blockScoreRig_def, wallBlockWeight_def]
  ring

/-! ### 2. Shared integrability helper for coordinatewise IBP terms -/

private lemma integrableOn_coord_ibp_term {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    (k : Fin K) {F : (Fin K → ℝ) → ℝ} {dFk : (Fin K → ℝ) → ℝ}
    (hF_cont : ContinuousOn F (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    (hdF_cont : ContinuousOn dFk (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    {φ φ' : ℝ → ℝ} (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (_hM₁ : 0 ≤ M₁)
    (hφ_bd : ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) k)| < Δ₀ → |φ t| ≤ M₀)
    (hφ'_bd : ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) k)| < Δ₀ → |φ' t| ≤ M₁) :
    IntegrableOn (fun u ↦ (dFk u * φ (u k) +
        F u * (φ' (u k) + φ (u k) * blockScoreRig (le_of_lt hN) Δ₀ y u k)) *
        wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  set box := closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  obtain ⟨MF, hMF⟩ := (isCompact_closedBox K _ _).exists_bound_of_continuousOn hF_cont
  obtain ⟨MdF, hMdF⟩ := (isCompact_closedBox K _ _).exists_bound_of_continuousOn hdF_cont
  have hw : IntegrableOn (wallBlockWeight ha hN Δ₀ y) box :=
    (continuous_wallBlockWeight ha hN Δ₀ y).continuousOn.integrableOn_compact
      (isCompact_closedBox K _ _)
  have ht1 : IntegrableOn (fun u ↦ dFk u * φ (u k) * wallBlockWeight ha hN Δ₀ y u) box := by
    refine Integrable.mono' (hw.const_mul (max MdF 0 * M₀))
      (((hdF_cont.aestronglyMeasurable (measurableSet_closedBox _ _ _)).mul
        (hφ_m.comp (measurable_pi_apply k)).aestronglyMeasurable).mul
        (continuous_wallBlockWeight ha hN Δ₀ y).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBox _ _ _)] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
    by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
    · have hbd := hMdF u hu
      rw [Real.norm_eq_abs] at hbd
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hbd.trans (le_max_left _ _))
          (hφ_bd (u k) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) k))
          (abs_nonneg _) (le_max_right _ _))
        (wallBlockWeight_nonneg ha hN Δ₀ hy u)
    · rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx, mul_zero, mul_zero, mul_zero]
  have hi_a : IntegrableOn (fun u ↦ φ' (u k) * wallBlockWeight ha hN Δ₀ y u) box := by
    refine Integrable.mono' (hw.const_mul M₁)
      ((hφ'_m.comp (measurable_pi_apply k)).mul
        (continuous_wallBlockWeight ha hN Δ₀ y).measurable).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
    by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
    · exact mul_le_mul_of_nonneg_right
        (hφ'_bd (u k) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) k))
        (wallBlockWeight_nonneg ha hN Δ₀ hy u)
    · rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx, mul_zero, mul_zero, mul_zero]
  have hi_b : IntegrableOn (fun u ↦ φ (u k) *
      (blockScore0 y u k * wallBlockWeight ha hN Δ₀ y u)) box := by
    have hsc0 := integrableOn_blockScore0_mul_wallBlockWeight ha hN Δ₀ hy k
    refine Integrable.mono' (hsc0.norm.const_mul M₀)
      ((hφ_m.comp (measurable_pi_apply k)).mul
        ((measurable_blockScore0 y k).mul
          (continuous_wallBlockWeight ha hN Δ₀ y).measurable)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
    · exact mul_le_mul_of_nonneg_right
        (hφ_bd (u k) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) k)) (abs_nonneg _)
    · simp [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx]
  have hi_c : IntegrableOn (fun u ↦ φ (u k) *
      (blockScoreWall (le_of_lt hN) Δ₀ u k * wallBlockWeight ha hN Δ₀ y u)) box :=
    integrableOn_mul_blockScoreWall_mul_wallBlockWeight ha hN hΔ hy hφ_m hM₀ k hφ_bd
  have hsum_i := (hi_a.add hi_b).add hi_c
  have ht2 : IntegrableOn (fun u ↦ F u * (φ' (u k) * wallBlockWeight ha hN Δ₀ y u +
      φ (u k) * (blockScore0 y u k * wallBlockWeight ha hN Δ₀ y u) +
      φ (u k) * (blockScoreWall (le_of_lt hN) Δ₀ u k *
        wallBlockWeight ha hN Δ₀ y u))) box := by
    refine Integrable.mono' (hsum_i.norm.const_mul (max MF 0))
      ((hF_cont.aestronglyMeasurable (measurableSet_closedBox _ _ _)).mul
        hsum_i.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBox _ _ _)] with u hu
    rw [norm_mul, Real.norm_eq_abs]
    have hbd := hMF u hu
    rw [Real.norm_eq_abs] at hbd
    exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (norm_nonneg _)
  have heq : (fun u ↦ (dFk u * φ (u k) +
      F u * (φ' (u k) + φ (u k) * blockScoreRig (le_of_lt hN) Δ₀ y u k)) *
      wallBlockWeight ha hN Δ₀ y u) =
      fun u ↦ dFk u * φ (u k) * wallBlockWeight ha hN Δ₀ y u +
        F u * (φ' (u k) * wallBlockWeight ha hN Δ₀ y u +
          φ (u k) * (blockScore0 y u k * wallBlockWeight ha hN Δ₀ y u) +
          φ (u k) * (blockScoreWall (le_of_lt hN) Δ₀ u k *
            wallBlockWeight ha hN Δ₀ y u)) := by
    funext u; rw [blockScoreRig_def]; ring
  rw [heq]
  exact ht1.add ht2

/-! ### 3. 1D slice integration by parts via FTC -/

private lemma slice_ibp_zero {N a n : ℕ} (ha : 1 ≤ a) (hN : a + (n + 1) < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a (n + 1) → ℝ}
    (hy : y ∈ extWeylChamber N a (n + 1)) (k : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℝ} {dF : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hF_cont : ContinuousOn F (closedBox (n + 1)
      (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    (hF_deriv : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y,
      HasDerivAt (fun s : ℝ ↦ F (Function.update u k s)) (dF k u) (u k))
    (hdF_cont : ContinuousOn (dF k) (closedBox (n + 1)
      (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hφ_deriv : ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    {z : Fin n → ℝ}
    (hz : z ∈ closedBox n (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    ∫ t in Icc (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      (dF k (k.insertNth t z) * φ t +
        F (k.insertNth t z) *
          (φ' t + φ t * blockScoreRig (le_of_lt hN) Δ₀ y (k.insertNth t z) k)) *
        wallBlockWeight ha hN Δ₀ y (k.insertNth t z) = 0 := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set γ := classicalIncLoc N (blockIdx (le_of_lt hN) k)
  set ins : ℝ → (Fin (n + 1) → ℝ) := fun t ↦ k.insertNth t z
  have hins_cont : Continuous ins :=
    continuous_pi fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp only [ins, Fin.insertNth_apply_same]; exact continuous_id
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simp only [ins, Fin.insertNth_apply_succAbove]; exact continuous_const
  by_cases hex : ∃ t ∈ Icc yL yR, ins t ∈ rigidBlockDomain ha hN Δ₀ y
  · set leftB : ℝ := if h : k.val = 0 then yL else z ⟨k.val - 1, by omega⟩
    set rightB : ℝ := if h : k.val = n then yR else z ⟨k.val, by omega⟩
    set L : ℝ := max leftB (γ - Δ₀)
    set R : ℝ := min rightB (γ + Δ₀)
    have hdom_iff : ∀ t : ℝ, ins t ∈ rigidBlockDomain ha hN Δ₀ y ↔ L < t ∧ t < R := by
      obtain ⟨t₀, _, ht₀⟩ := hex
      have ht₀' := rigidBlockDomain_def ha hN Δ₀ y ▸ ht₀
      have hch₀ := blockChamber_def (n + 1) yL yR ▸ ht₀'.1
      have hbx₀ := rigidBlockBox_def N a (n + 1) (le_of_lt hN) Δ₀ ▸ ht₀'.2
      intro t
      constructor
      · intro ht
        have ht' := rigidBlockDomain_def ha hN Δ₀ y ▸ ht
        have hch := blockChamber_def (n + 1) yL yR ▸ ht'.1
        have hbx := rigidBlockBox_def N a (n + 1) (le_of_lt hN) Δ₀ ▸ ht'.2
        have ht_box : γ - Δ₀ < t ∧ t < γ + Δ₀ := by
          have := abs_lt.mp (by simpa [ins] using hbx k)
          exact ⟨by linarith, by linarith⟩
        have hL_lt : leftB < t := by
          dsimp only [leftB]
          split_ifs with hk0
          · simpa [ins] using (hch.2 k).1
          · set p : Fin n := ⟨k.val - 1, by omega⟩
            have hp_lt : k.succAbove p < k := by
              rw [Fin.succAbove_of_castSucc_lt]
              · exact Fin.lt_def.mpr (by dsimp [p]; omega)
              · exact Fin.lt_def.mpr (by dsimp [p]; omega)
            simpa [ins] using hch.1 hp_lt
        have hR_gt : t < rightB := by
          dsimp only [rightB]
          split_ifs with hkn
          · simpa [ins] using (hch.2 k).2
          · set p : Fin n := ⟨k.val, by omega⟩
            have hk_lt : k < k.succAbove p := by
              rw [Fin.succAbove_of_le_castSucc]
              · exact Fin.lt_def.mpr (by dsimp [p]; omega)
              · exact Fin.le_def.mpr (by dsimp [p]; omega)
            simpa [ins] using hch.1 hk_lt
        exact ⟨max_lt hL_lt ht_box.1, lt_min hR_gt ht_box.2⟩
      · rintro ⟨hLt, htR⟩
        have hleft_lt : leftB < t := lt_of_le_of_lt (le_max_left _ _) hLt
        have hright_gt : t < rightB := lt_of_lt_of_le htR (min_le_left _ _)
        have hg_lo : γ - Δ₀ < t := lt_of_le_of_lt (le_max_right _ _) hLt
        have hg_hi : t < γ + Δ₀ := lt_of_lt_of_le htR (min_le_right _ _)
        rw [rigidBlockDomain_def]
        refine ⟨?_, ?_⟩
        · rw [blockChamber_def]
          refine ⟨?_, ?_⟩
          · intro i j hij
            by_cases hik : i = k
            · subst i
              obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hij)
              have hle_k : k.val ≤ q.val := by
                by_contra hlt_k; push Not at hlt_k
                have : k.succAbove q < k := by
                  rw [Fin.succAbove_of_castSucc_lt]
                  · exact Fin.lt_def.mpr (by simp; omega)
                  · exact Fin.lt_def.mpr (by simp; omega)
                exact lt_asymm hij this
              have hkn : k.val ≠ n := by omega
              have hright_eq : rightB = z ⟨k.val, by omega⟩ := by
                simp only [rightB, hkn, ↓reduceDIte]
              rw [hright_eq] at hright_gt
              simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              rcases eq_or_lt_of_le hle_k with hq | hq
              · have : q = ⟨k.val, by omega⟩ := Fin.ext hq.symm
                rw [this]; exact hright_gt
              · have hmono : z ⟨k.val, by omega⟩ < z q := by
                  have hlt_sa : k.succAbove ⟨k.val, by omega⟩ < k.succAbove q :=
                    Fin.strictMono_succAbove k (Fin.lt_def.mpr hq)
                  simpa [ins] using hch₀.1 hlt_sa
                exact lt_trans hright_gt hmono
            · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hik
              by_cases hjk : j = k
              · subst j
                have hp_lt : p.val < k.val := by
                  by_contra hge; push Not at hge
                  have : k < k.succAbove p := by
                    rw [Fin.succAbove_of_le_castSucc]
                    · exact Fin.lt_def.mpr (by simp; omega)
                    · exact Fin.le_def.mpr (by simp; omega)
                  exact lt_asymm hij this
                have hk0 : k.val ≠ 0 := by omega
                have hleft_eq : leftB = z ⟨k.val - 1, by omega⟩ := by
                  simp only [leftB, hk0, ↓reduceDIte]
                rw [hleft_eq] at hleft_lt
                simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                rcases eq_or_lt_of_le (show p.val ≤ k.val - 1 by omega) with hp | hp
                · have : p = ⟨k.val - 1, by omega⟩ := Fin.ext hp
                  rw [this]; exact hleft_lt
                · have hmono : z p < z ⟨k.val - 1, by omega⟩ := by
                    have hlt_sa : k.succAbove p < k.succAbove ⟨k.val - 1, by omega⟩ :=
                      Fin.strictMono_succAbove k (Fin.lt_def.mpr hp)
                    simpa [ins] using hch₀.1 hlt_sa
                  exact lt_trans hmono hleft_lt
              · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hjk
                simpa [ins] using hch₀.1 hij
          · intro i
            by_cases hik : i = k
            · subst i
              simp only [ins, Fin.insertNth_apply_same]
              constructor
              · dsimp only [leftB] at hleft_lt
                split_ifs at hleft_lt with hk0
                · exact hleft_lt
                · have := (hch₀.2 (k.succAbove ⟨k.val - 1, by omega⟩)).1
                  simp only [ins, Fin.insertNth_apply_succAbove] at this
                  exact lt_trans this hleft_lt
              · dsimp only [rightB] at hright_gt
                split_ifs at hright_gt with hkn
                · exact hright_gt
                · have := (hch₀.2 (k.succAbove ⟨k.val, by omega⟩)).2
                  simp only [ins, Fin.insertNth_apply_succAbove] at this
                  exact lt_trans hright_gt this
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              simpa [ins] using hch₀.2 (k.succAbove j)
        · rw [rigidBlockBox_def]
          intro i
          by_cases hik : i = k
          · subst i
            simp only [ins, Fin.insertNth_apply_same]
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            simpa [ins] using hbx₀ (k.succAbove j)
    obtain ⟨t₀, _, ht₀⟩ := hex
    have hLtR : L < R := lt_trans ((hdom_iff t₀).mp ht₀).1 ((hdom_iff t₀).mp ht₀).2
    have hyL_le_L : yL ≤ L := by
      refine le_trans ?_ (le_max_left _ _)
      dsimp only [leftB]
      split_ifs with hk0
      · exact le_rfl
      · exact ((closedBox_def n yL yR ▸ hz) ⟨k.val - 1, by omega⟩ trivial).1
    have hR_le_yR : R ≤ yR := by
      refine le_trans (min_le_left _ _) ?_
      dsimp only [rightB]
      split_ifs with hkn
      · exact le_rfl
      · exact ((closedBox_def n yL yR ▸ hz) ⟨k.val, by omega⟩ trivial).2
    have hIcc_sub_γ : Icc L R ⊆ Icc (γ - Δ₀) (γ + Δ₀) := fun t ht ↦
      ⟨le_trans (le_max_right _ _) ht.1, le_trans ht.2 (min_le_right _ _)⟩
    have hIcc_sub_y : Icc L R ⊆ Icc yL yR := fun t ht ↦
      ⟨le_trans hyL_le_L ht.1, le_trans ht.2 hR_le_yR⟩
    have hIcc_sub_box : MapsTo ins (Icc L R) (closedBox (n + 1) yL yR) := by
      intro t ht
      rw [closedBox_def]
      intro i _
      by_cases hik : i = k
      · subst hik; simpa [ins] using hIcc_sub_y ht
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simpa [ins] using (closedBox_def n yL yR ▸ hz) j trivial
    set integrand : ℝ → ℝ := fun t ↦
      (dF k (ins t) * φ t +
        F (ins t) * (φ' t + φ t * blockScoreRig (le_of_lt hN) Δ₀ y (ins t) k)) *
        wallBlockWeight ha hN Δ₀ y (ins t)
    set contDeriv : ℝ → ℝ := fun t ↦
      dF k (ins t) * φ t * wallBlockWeight ha hN Δ₀ y (ins t) +
        F (ins t) * φ' t * wallBlockWeight ha hN Δ₀ y (ins t) +
        F (ins t) * φ t * (blockPolyDerivCoord y k (ins t) *
          wallFactor (le_of_lt hN) Δ₀ (ins t)) +
        F (ins t) * φ t * (condBlockWeightReal ha hN y (ins t) *
          ((1 / Δ₀) * wallExpDeriv ((t - γ) / Δ₀) *
            ∏ i ∈ Finset.univ.erase k,
              wallExp ((ins t i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀)))
    have hcongr_oo : ∀ t ∈ Ioo L R, integrand t = contDeriv t := by
      intro t ht
      have hdom := (hdom_iff t).mpr ht
      have hsc0 := blockPolyDerivCoord_eq_score0_mul ha hN hy
        (rigidBlockDomain_def ha hN Δ₀ y ▸ hdom).1 k
      have hscw := wallScore_mul_wallFactor_eq (le_of_lt hN) Δ₀ (ins t) k
      simp only [ins, Fin.insertNth_apply_same] at hscw
      dsimp only [integrand, contDeriv]
      rw [blockScoreRig_def, wallBlockWeight_def]
      calc (dF k (ins t) * φ t +
            F (ins t) * (φ' t + φ t * (blockScore0 y (ins t) k +
              blockScoreWall (le_of_lt hN) Δ₀ (ins t) k))) *
            (condBlockWeightReal ha hN y (ins t) * wallFactor (le_of_lt hN) Δ₀ (ins t))
          = dF k (ins t) * φ t * (condBlockWeightReal ha hN y (ins t) *
              wallFactor (le_of_lt hN) Δ₀ (ins t)) +
            F (ins t) * φ' t * (condBlockWeightReal ha hN y (ins t) *
              wallFactor (le_of_lt hN) Δ₀ (ins t)) +
            F (ins t) * φ t * ((blockScore0 y (ins t) k * condBlockWeightReal ha hN y (ins t)) *
              wallFactor (le_of_lt hN) Δ₀ (ins t)) +
            F (ins t) * φ t * (condBlockWeightReal ha hN y (ins t) *
              (blockScoreWall (le_of_lt hN) Δ₀ (ins t) k *
                wallFactor (le_of_lt hN) Δ₀ (ins t))) := by ring
        _ = _ := by rw [← hsc0, hscw]
    have hsub_zero : ∀ t ∈ Icc yL yR, t ∉ Ioo L R → integrand t = 0 := by
      intro t _ hnot
      have hnot_dom : ins t ∉ rigidBlockDomain ha hN Δ₀ y :=
        fun hd ↦ hnot ((hdom_iff t).mp hd)
      dsimp only [integrand]
      rw [wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hnot_dom, mul_zero]
    have hint_eq1 : ∫ t in Icc yL yR, integrand t = ∫ t in Ioo L R, integrand t := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet
        (fun t ht ↦ hIcc_sub_y ⟨ht.1.le, ht.2.le⟩) ?_
      filter_upwards with t ht
      exact hsub_zero t ht.1 ht.2
    have hint_eq2 : ∫ t in Ioo L R, integrand t = ∫ t in L..R, contDeriv t := by
      rw [intervalIntegral.integral_of_le hLtR.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hcongr_oo t ht
    have hcd_cont : ContinuousOn contDeriv (Icc L R) := by
      have h1 : ContinuousOn (fun t ↦ dF k (ins t)) (Icc L R) :=
        hdF_cont.comp hins_cont.continuousOn hIcc_sub_box
      have h2 : ContinuousOn (fun t ↦ F (ins t)) (Icc L R) :=
        hF_cont.comp hins_cont.continuousOn hIcc_sub_box
      have h3 : ContinuousOn φ (Icc L R) := hφ_cont.mono hIcc_sub_γ
      have h4 : ContinuousOn φ' (Icc L R) := hφ'_cont.mono hIcc_sub_γ
      have h5 : ContinuousOn (fun t ↦ wallBlockWeight ha hN Δ₀ y (ins t)) (Icc L R) :=
        ((continuous_wallBlockWeight ha hN Δ₀ y).comp hins_cont).continuousOn
      have h6 : ContinuousOn (fun t ↦ blockPolyDerivCoord y k (ins t) *
          wallFactor (le_of_lt hN) Δ₀ (ins t)) (Icc L R) :=
        (((continuous_blockPolyDerivCoord y k).comp hins_cont).mul
          ((continuous_wallFactor (le_of_lt hN) Δ₀).comp hins_cont)).continuousOn
      have h7 : ContinuousOn (fun t ↦ condBlockWeightReal ha hN y (ins t) *
          ((1 / Δ₀) * wallExpDeriv ((t - γ) / Δ₀) *
            ∏ i ∈ Finset.univ.erase k,
              wallExp ((ins t i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀)))
          (Icc L R) := by
        have hcw := (continuous_condBlockWeightReal ha hN y).comp hins_cont
        have hwd := continuous_wallExpDeriv.comp
          ((continuous_sub_right γ).div_const Δ₀)
        have hwp : Continuous (fun t ↦ ∏ i ∈ Finset.univ.erase k,
            wallExp ((ins t i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀)) :=
          continuous_finset_prod_real_aux _ fun i _ ↦
            contDiff_one_wallExp.continuous.comp
              (((continuous_sub_right (classicalIncLoc N (blockIdx (le_of_lt hN) i))).comp
                ((continuous_apply i).comp hins_cont)).div_const Δ₀)
        exact (hcw.mul ((continuous_const.mul hwd).mul hwp)).continuousOn
      exact ((((h1.mul h3).mul h5).add ((h2.mul h4).mul h5)).add
        (((h2.mul h3).mul h6).add ((h2.mul h3).mul h7))).congr fun _ _ ↦ by
        simp only [contDeriv, Pi.add_apply, Pi.mul_apply]; ring
    set g : ℝ → ℝ := fun t ↦ F (ins t) * φ t * wallBlockWeight ha hN Δ₀ y (ins t)
    have hg_cont : ContinuousOn g (Icc L R) :=
      ((hF_cont.comp hins_cont.continuousOn hIcc_sub_box).mul (hφ_cont.mono hIcc_sub_γ)).mul
        ((continuous_wallBlockWeight ha hN Δ₀ y).comp hins_cont).continuousOn
    have hg_deriv : ∀ t ∈ Ioo L R, HasDerivAt g (contDeriv t) t := by
      intro t ht
      have hdom := (hdom_iff t).mpr ht
      have hupd_eq : ∀ s : ℝ, Function.update (ins t) k s = ins s := fun s ↦ by
        ext i
        by_cases hik : i = k
        · subst hik; simp [ins]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simp [ins, Fin.succAbove_ne k j]
      have hdF : HasDerivAt (fun s ↦ F (ins s)) (dF k (ins t)) t := by
        have h := hF_deriv (ins t) hdom
        simp_rw [hupd_eq] at h
        simpa [ins] using h
      have ht_γ : t ∈ Ioo (γ - Δ₀) (γ + Δ₀) :=
        ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      have hdφ : HasDerivAt φ (φ' t) t := hφ_deriv t ht_γ
      have hdw : HasDerivAt (fun s ↦ wallBlockWeight ha hN Δ₀ y (ins s))
          (blockScoreRig (le_of_lt hN) Δ₀ y (ins t) k *
            wallBlockWeight ha hN Δ₀ y (ins t)) t := by
        have h := hasDerivAt_wallBlockWeight_update ha hN hΔ hy (u := ins t) (k := k) (t := t)
          (by rw [hupd_eq t]; exact hdom)
        simp_rw [hupd_eq] at h
        exact h
      refine ((hdF.fun_mul hdφ).fun_mul hdw).congr_deriv ?_
      rw [← hcongr_oo t ht]
      dsimp only [integrand]
      ring
    have hg_L : g L = 0 := by
      have hnot : ins L ∉ rigidBlockDomain ha hN Δ₀ y := by
        rw [hdom_iff]; exact fun h ↦ lt_irrefl L h.1
      dsimp only [g]
      rw [wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hnot, mul_zero]
    have hg_R : g R = 0 := by
      have hnot : ins R ∉ rigidBlockDomain ha hN Δ₀ y := by
        rw [hdom_iff]; exact fun h ↦ lt_irrefl R h.2
      dsimp only [g]
      rw [wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hnot, mul_zero]
    rw [hint_eq1, hint_eq2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hLtR.le hg_cont hg_deriv
      (hcd_cont.intervalIntegrable_of_Icc hLtR.le)]
    rw [hg_R, hg_L, sub_self]
  · push Not at hex
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [wallBlockWeight_eq_zero_of_not_mem ha hN hΔ (hex t ht), mul_zero]

/-! ### 4. Public IBP & covariance theorems -/

/-- **Single-coordinate IBP** on `closedBox K yL yR` for `wallBlockWeight`. -/
theorem setIntegral_coord_ibp {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    (k : Fin K) {F : (Fin K → ℝ) → ℝ} {dF : Fin K → (Fin K → ℝ) → ℝ}
    (hF_cont : ContinuousOn F (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    (hF_deriv : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y,
      HasDerivAt (fun s : ℝ ↦ F (Function.update u k s)) (dF k u) (u k))
    (hdF_cont : ContinuousOn (dF k)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    {φ φ' : ℝ → ℝ} (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    (hφ_cont : ContinuousOn φ
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hφ_deriv : ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀))) :
    ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      (dF k u * φ (u k) +
        F u * (φ' (u k) + φ (u k) * blockScoreRig (le_of_lt hN) Δ₀ y u k)) *
        wallBlockWeight ha hN Δ₀ y u = 0 := by
  cases K with
  | zero => exact Fin.elim0 k
  | succ n =>
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'_cont
    have hint_all := integrableOn_coord_ibp_term ha hN hΔ hy k hF_cont hdF_cont hφ_m hφ'_m
      (M₀ := max M₀ 0) (M₁ := max M₁ 0) (le_max_right _ _) (le_max_right _ _)
      (fun t ht ↦ by
        have hm := abs_lt.mp ht
        have h := hM₀ t ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs] at h
        exact h.trans (le_max_left _ _))
      (fun t ht ↦ by
        have hm := abs_lt.mp ht
        have h := hM₁ t ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs] at h
        exact h.trans (le_max_left _ _))
    rw [setIntegral_closedBox_insertNth k hint_all]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    simpa only [Fin.insertNth_apply_same] using
      slice_ibp_zero ha hN hΔ hy k hF_cont hF_deriv hdF_cont hφ_cont hφ_deriv hφ'_cont hz

private lemma exists_uniform_bound_on_intervals {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    {ψ : ℝ → ℝ}
    (hψ_cont : ∀ k : Fin K, ContinuousOn ψ
      (Icc (classicalIncLoc N (blockIdx h k) - Δ₀)
        (classicalIncLoc N (blockIdx h k) + Δ₀))) :
    ∃ M ≥ (0 : ℝ), ∀ k : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx h k)| < Δ₀ → |ψ t| ≤ M := by
  cases K with
  | zero => exact ⟨0, le_rfl, fun k ↦ Fin.elim0 k⟩
  | succ n =>
    have hfin : ∀ k : Fin (n + 1), ∃ M : ℝ, ∀ t ∈ Icc
        (classicalIncLoc N (blockIdx h k) - Δ₀)
        (classicalIncLoc N (blockIdx h k) + Δ₀), |ψ t| ≤ M := fun k ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ_cont k)
      exact ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩
    choose M hM using hfin
    refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun k ↦ max (M k) 0),
      le_trans (le_max_right _ _)
        (Finset.le_sup' (fun k : Fin (n + 1) ↦ max (M k) 0) (Finset.mem_univ 0)),
      fun k t ht ↦ ?_⟩
    have hm := abs_lt.mp ht
    exact (hM k t ⟨by linarith, by linarith⟩).trans
      ((le_max_left _ _).trans (Finset.le_sup' (fun k ↦ max (M k) 0) (Finset.mem_univ k)))

/-- **Total integration by parts**:
`∫ F * (-blockDivRig φ) * w = ∫ (∑_j ∂_j F * φ(u_j)) * w` on `closedBox K yL yR`. -/
theorem setIntegral_mul_neg_blockDivRig {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {F : (Fin K → ℝ) → ℝ} {dF : Fin K → (Fin K → ℝ) → ℝ}
    (hF_cont : ContinuousOn F (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    (hF_deriv : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y, ∀ k : Fin K,
      HasDerivAt (fun s : ℝ ↦ F (Function.update u k s)) (dF k u) (u k))
    (hdF_cont : ∀ k : Fin K, ContinuousOn (dF k)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    {φ φ' : ℝ → ℝ} (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    (hφ_cont : ∀ k : Fin K, ContinuousOn φ
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hφ_deriv : ∀ k : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt φ (φ' t) t)
    (hφ'_cont : ∀ k : Fin K, ContinuousOn φ'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀))) :
    ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      F u * (-blockDivRig (le_of_lt hN) Δ₀ y φ φ' u) * wallBlockWeight ha hN Δ₀ y u =
    ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      (∑ k : Fin K, dF k u * φ (u k)) * wallBlockWeight ha hN Δ₀ y u := by
  set box := closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  obtain ⟨MF, hMF⟩ := (isCompact_closedBox K _ _).exists_bound_of_continuousOn hF_cont
  obtain ⟨M₀, hM₀, hφ_bd⟩ :=
    exists_uniform_bound_on_intervals (le_of_lt hN) Δ₀ hφ_cont
  obtain ⟨M₁, hM₁, hφ'_bd⟩ :=
    exists_uniform_bound_on_intervals (le_of_lt hN) Δ₀ hφ'_cont
  have hdiv_int := integrableOn_blockDivRig_mul_wallBlockWeight ha hN hΔ hy hφ_m hφ'_m
    hM₀ hM₁ hφ_bd hφ'_bd
  have hFdiv_int : IntegrableOn (fun u ↦ F u * blockDivRig (le_of_lt hN) Δ₀ y φ φ' u *
      wallBlockWeight ha hN Δ₀ y u) box := by
    have hrew : (fun u ↦ F u * blockDivRig (le_of_lt hN) Δ₀ y φ φ' u *
        wallBlockWeight ha hN Δ₀ y u) =
        fun u ↦ F u * (blockDivRig (le_of_lt hN) Δ₀ y φ φ' u *
          wallBlockWeight ha hN Δ₀ y u) := funext fun u ↦ mul_assoc _ _ _
    rw [hrew]
    refine Integrable.mono' (hdiv_int.norm.const_mul (max MF 0))
      ((hF_cont.aestronglyMeasurable (measurableSet_closedBox _ _ _)).mul
        hdiv_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBox _ _ _)] with u hu
    rw [norm_mul, Real.norm_eq_abs]
    have h := hMF u hu
    rw [Real.norm_eq_abs] at h
    exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg _)
  have hgrad_int : IntegrableOn (fun u ↦ (∑ k : Fin K, dF k u * φ (u k)) *
      wallBlockWeight ha hN Δ₀ y u) box := by
    have hrew : (fun u ↦ (∑ k : Fin K, dF k u * φ (u k)) * wallBlockWeight ha hN Δ₀ y u) =
        fun u ↦ ∑ k : Fin K, dF k u * φ (u k) * wallBlockWeight ha hN Δ₀ y u := by
      funext u; rw [Finset.sum_mul]
    rw [hrew]
    refine integrable_finsetSum _ fun k _ ↦ ?_
    obtain ⟨MdF, hMdF⟩ := (isCompact_closedBox K _ _).exists_bound_of_continuousOn (hdF_cont k)
    have hw : IntegrableOn (wallBlockWeight ha hN Δ₀ y) box :=
      (continuous_wallBlockWeight ha hN Δ₀ y).continuousOn.integrableOn_compact
        (isCompact_closedBox K _ _)
    refine Integrable.mono' (hw.const_mul (max MdF 0 * M₀))
      ((((hdF_cont k).aestronglyMeasurable (measurableSet_closedBox _ _ _)).mul
        (hφ_m.comp (measurable_pi_apply k)).aestronglyMeasurable).mul
        (continuous_wallBlockWeight ha hN Δ₀ y).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBox _ _ _)] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
    by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
    · have h := hMdF u hu
      rw [Real.norm_eq_abs] at h
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (h.trans (le_max_left _ _))
          (hφ_bd k (u k) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) k))
          (abs_nonneg _) (le_max_right _ _))
        (wallBlockWeight_nonneg ha hN Δ₀ hy u)
    · rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx, mul_zero, mul_zero, mul_zero]
  have hsum_zero : ∫ u in box, ((∑ k : Fin K, dF k u * φ (u k)) *
      wallBlockWeight ha hN Δ₀ y u +
      F u * blockDivRig (le_of_lt hN) Δ₀ y φ φ' u * wallBlockWeight ha hN Δ₀ y u) = 0 := by
    have hrew : (fun u ↦ (∑ k : Fin K, dF k u * φ (u k)) * wallBlockWeight ha hN Δ₀ y u +
        F u * blockDivRig (le_of_lt hN) Δ₀ y φ φ' u * wallBlockWeight ha hN Δ₀ y u) =
        fun u ↦ ∑ k : Fin K, (dF k u * φ (u k) +
          F u * (φ' (u k) + φ (u k) * blockScoreRig (le_of_lt hN) Δ₀ y u k)) *
          wallBlockWeight ha hN Δ₀ y u := by
      funext u
      rw [blockDivRig_eq_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, integral_finsetSum]
    · exact Finset.sum_eq_zero fun k _ ↦
        setIntegral_coord_ibp ha hN hΔ hy k hF_cont (fun u hu ↦ hF_deriv u hu k) (hdF_cont k)
          hφ_m hφ'_m (hφ_cont k) (hφ_deriv k) (hφ'_cont k)
    · intro k _
      exact integrableOn_coord_ibp_term ha hN hΔ hy k hF_cont (hdF_cont k) hφ_m hφ'_m
        hM₀ hM₁ (hφ_bd k) (hφ'_bd k)
  rw [integral_add hgrad_int hFdiv_int] at hsum_zero
  have hneg : (∫ u in box, F u * (-blockDivRig (le_of_lt hN) Δ₀ y φ φ' u) *
      wallBlockWeight ha hN Δ₀ y u) =
      -(∫ u in box, F u * blockDivRig (le_of_lt hN) Δ₀ y φ φ' u *
        wallBlockWeight ha hN Δ₀ y u) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun (measurableSet_closedBox _ _ _) fun u _ ↦ by ring
  linarith

/-- Specialization of `setIntegral_mul_neg_blockDivRig` to `F ≡ 1`:
`∫ (-blockDivRig φ) * wallBlockWeight = 0`. -/
theorem setIntegral_neg_blockDivRig_eq_zero {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {φ φ' : ℝ → ℝ} (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    (hφ_cont : ∀ k : Fin K, ContinuousOn φ
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hφ_deriv : ∀ k : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt φ (φ' t) t)
    (hφ'_cont : ∀ k : Fin K, ContinuousOn φ'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀))) :
    ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      (-blockDivRig (le_of_lt hN) Δ₀ y φ φ' u) * wallBlockWeight ha hN Δ₀ y u = 0 := by
  have h := setIntegral_mul_neg_blockDivRig ha hN hΔ hy
    (F := fun _ ↦ (1 : ℝ)) (dF := fun _ _ ↦ (0 : ℝ))
    continuousOn_const (fun _ _ _ ↦ hasDerivAt_const _ _) (fun _ ↦ continuousOn_const)
    hφ_m hφ'_m hφ_cont hφ_deriv hφ'_cont
  simpa using h

/-- Unnormalized covariance identity for `-blockDivRig φ` matching `HolleyFKG` format:
`(∫ F * (-div φ) * w) * Z - (∫ F * w) * (∫ (-div φ) * w) =
  (∫ (∑_j ∂_j F * φ(u_j)) * w) * Z`. -/
theorem cov_neg_blockDivRig_eq {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {F : (Fin K → ℝ) → ℝ} {dF : Fin K → (Fin K → ℝ) → ℝ}
    (hF_cont : ContinuousOn F (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    (hF_deriv : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y, ∀ k : Fin K,
      HasDerivAt (fun s : ℝ ↦ F (Function.update u k s)) (dF k u) (u k))
    (hdF_cont : ∀ k : Fin K, ContinuousOn (dF k)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
    {φ φ' : ℝ → ℝ} (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    (hφ_cont : ∀ k : Fin K, ContinuousOn φ
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hφ_deriv : ∀ k : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt φ (φ' t) t)
    (hφ'_cont : ∀ k : Fin K, ContinuousOn φ'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀))) :
    (∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      F u * (-blockDivRig (le_of_lt hN) Δ₀ y φ φ' u) * wallBlockWeight ha hN Δ₀ y u) *
      wallBlockZ ha hN Δ₀ y -
    (∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      F u * wallBlockWeight ha hN Δ₀ y u) *
      (∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        (-blockDivRig (le_of_lt hN) Δ₀ y φ φ' u) * wallBlockWeight ha hN Δ₀ y u) =
    (∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
      (∑ k : Fin K, dF k u * φ (u k)) * wallBlockWeight ha hN Δ₀ y u) *
      wallBlockZ ha hN Δ₀ y := by
  rw [setIntegral_mul_neg_blockDivRig ha hN hΔ hy hF_cont hF_deriv hdF_cont
      hφ_m hφ'_m hφ_cont hφ_deriv hφ'_cont,
    setIntegral_neg_blockDivRig_eq_zero ha hN hΔ hy hφ_m hφ'_m hφ_cont hφ_deriv hφ'_cont,
    mul_zero, sub_zero]

end ProbabilityTheory
