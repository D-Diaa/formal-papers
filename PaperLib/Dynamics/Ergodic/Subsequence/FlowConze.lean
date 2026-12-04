/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.Subsequence.FlowSweeping
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Dynamics.Ergodic.Subsequence.FlowTransference
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.ContinuousFlow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Real.Irrational

/-!
# Conze Maximal Principle and Strong Sweeping Out Criterion for Flows

This module establishes the continuous-time Conze maximal principle for measure-preserving
`ℝ`-flows (`PaperLib.Dynamics.conze_maximal_principle_flows`), the Conze--ABJLRW large-maximal-set
criterion for strong sweeping out (`PaperLib.Dynamics.isStrongSweepingOut_of_large_maximal_set`),
together with weak-type `(1, 1)` bounds and sharpness results for the constant-zero sequence.

## Main declarations

- `PaperLib.Dynamics.conze_maximal_principle_flows`: Conze's maximal inequality transference from a
  single aperiodic countably separated probability-preserving `ℝ`-flow to every jointly measurable
  `SFinite` measure-preserving `ℝ`-flow with the same constant.
- `PaperLib.Dynamics.isStrongSweepingOut_of_large_maximal_set`: Conze--ABJLRW theorem showing that
  arbitrarily large finite-horizon maximal sets force `IsStrongSweepingOut`.
- `PaperLib.Dynamics.conze_maximal_principle_flows_zero`,
  `PaperLib.Dynamics.not_exists_large_maximal_set_zero`,
  `PaperLib.Dynamics.not_conze_maximal_const_lt_one`: weak-type `(1, 1)` bounds and sharpness
  results for the constant-zero sequence `s = 0`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Rokhlin Tower Coordinate and Conze's Maximal Principle for Flows -/

section ConzeMaximalPrinciple

private lemma exists_rokhlin_tower_coord {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    (haper : μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0)
    {H : ℝ} (hH : 0 < H) :
    ∃ (F : Set X) (ν₀ : Measure X) (τ : X → ℝ),
      MeasurableSet F ∧ IsFiniteMeasure ν₀ ∧ ν₀ Fᶜ = 0 ∧ 0 < ν₀ F ∧ ν₀ F ≠ ⊤ ∧
      Measurable τ ∧
      (∀ t₁ ∈ Set.Ico 0 H, ∀ t₂ ∈ Set.Ico 0 H, t₁ ≠ t₂ →
        Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ ·) '' F)) ∧
      MeasurableSet (⋃ t ∈ Set.Ico 0 H, (t +ᵥ · : X → X) '' F) ∧
      (∀ x ∈ F, ∀ u ∈ Set.Ico 0 H, τ (u +ᵥ x) = u) ∧
      (∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ico 0 H →
        MeasurableSet (⋃ t ∈ A, (t +ᵥ · : X → X) '' F) ∧
          μ (⋃ t ∈ A, (t +ᵥ · : X → X) '' F) = ν₀ F * volume A) ∧
      (∀ f : X → ℝ≥0∞, Measurable f →
        ∫⁻ y in (⋃ t ∈ Set.Ico 0 H, (t +ᵥ · : X → X) '' F), f y ∂μ =
          ∫⁻ x in F, ∫⁻ t in Set.Ico 0 H, f (t +ᵥ x) ∂volume ∂ν₀) := by
  have : IsAperiodicVAdd ℝ X μ := ⟨haper⟩
  obtain ⟨F, ν₀, hFm, hν₀_fin, hν₀_compl, hdisj, hTm, hcompl, hslice, hdisint⟩ :=
    MeasureTheory.exists_continuous_rokhlin_tower (μ := μ) hH
      (show (0 : ℝ≥0∞) < 1 / 2 by norm_num)
  let T_tower : Set X := ⋃ t ∈ Set.Ico 0 H, (t +ᵥ · : X → X) '' F
  have hT_pos : 0 < μ T_tower := by
    have h1 : μ Set.univ ≤ μ T_tower + μ (Set.univ \ T_tower) :=
      (measure_mono (show Set.univ ⊆ T_tower ∪ (Set.univ \ T_tower) from fun x _ ↦
        (em (x ∈ T_tower)).elim Or.inl fun hx ↦ Or.inr ⟨trivial, hx⟩)).trans
        (measure_union_le _ _)
    rw [measure_univ] at h1
    by_contra h0
    have hμ0 : μ T_tower = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hμ0, zero_add] at h1
    exact (by norm_num : ¬ ((1 : ℝ≥0∞) < 1 / 2)) (h1.trans_lt hcompl)
  have hν₀_pos : 0 < ν₀ F := by
    have hmul : μ T_tower = ν₀ F * volume (Set.Ico 0 H) :=
      (hslice (Set.Ico 0 H) measurableSet_Ico Subset.rfl).2
    exact pos_iff_ne_zero.mpr fun h0 ↦ hT_pos.ne' (by rw [hmul, h0, zero_mul])
  let Q_H := {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < H}
  let S_q : Q_H → Set X := fun q ↦ ⋃ t ∈ Set.Ico (q.1 : ℝ) H, (t +ᵥ · : X → X) '' F
  have hSq_m : ∀ q : Q_H, MeasurableSet (S_q q) := fun q ↦
    (hslice (Set.Ico (q.1 : ℝ) H) measurableSet_Ico (Set.Ico_subset_Ico_left q.2.1)).1
  let τ_enn : X → ℝ≥0∞ := fun z ↦
    ⨆ q : Q_H, (S_q q).indicator (fun _ ↦ ENNReal.ofReal (q.1 : ℝ)) z
  have hτ_enn_m : Measurable τ_enn := Measurable.iSup fun q ↦
    measurable_const.indicator (hSq_m q)
  let τ : X → ℝ := fun z ↦ (τ_enn z).toReal
  have hτm : Measurable τ := hτ_enn_m.ennreal_toReal
  have hτ_val : ∀ x ∈ F, ∀ u ∈ Set.Ico 0 H, τ (u +ᵥ x) = u := by
    intro x hx u hu
    have hle : τ_enn (u +ᵥ x) ≤ ENNReal.ofReal u := by
      refine iSup_le fun q ↦ ?_
      by_cases hz : u +ᵥ x ∈ S_q q
      · rw [indicator_of_mem hz]
        rcases Set.mem_iUnion₂.mp hz with ⟨t, htI, x', hx', heq⟩
        have htu : t = u := by
          by_contra hne
          exact Set.disjoint_left.mp
            (hdisj t ⟨q.2.1.trans htI.1, htI.2⟩ u hu hne) ⟨x', hx', rfl⟩ ⟨x, hx, heq.symm⟩
        exact ENNReal.ofReal_le_ofReal (htu ▸ htI.1)
      · rw [indicator_of_notMem hz]; exact bot_le
    have hge : ENNReal.ofReal u ≤ τ_enn (u +ᵥ x) := by
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · simp
      · refine le_of_forall_lt fun b hb ↦ ?_
        obtain ⟨r, hr_nn, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = b :=
          ⟨b.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb.trans_le le_top).ne⟩
        obtain ⟨q, hqr, hqu⟩ := exists_rat_btwn ((ENNReal.ofReal_lt_ofReal_iff hu_pos).mp hb)
        let qH : Q_H := ⟨q, hr_nn.trans hqr.le, hqu.trans hu.2⟩
        have hz_mem : u +ᵥ x ∈ S_q qH := Set.mem_iUnion₂.mpr ⟨u, ⟨hqu.le, hu.2⟩, x, hx, rfl⟩
        exact ((ENNReal.ofReal_lt_ofReal_iff (hr_nn.trans_lt hqr)).mpr hqr).trans_le <|
          (by rw [indicator_of_mem hz_mem] :
            ENNReal.ofReal (q : ℝ) =
              (S_q qH).indicator (fun _ ↦ ENNReal.ofReal (q : ℝ)) (u +ᵥ x)).trans_le
          (le_iSup
            (fun q' : Q_H ↦ (S_q q').indicator (fun _ ↦ ENNReal.ofReal (q'.1 : ℝ)) (u +ᵥ x)) qH)
    simp [τ, le_antisymm hle hge, hu.1]
  exact ⟨F, ν₀, τ, hFm, hν₀_fin, hν₀_compl, hν₀_pos, measure_ne_top ν₀ F, hτm,
    hdisj, hTm, hτ_val, hslice, hdisint⟩

private lemma upperLebesgueDensity_le_of_finHorizon_helper {s : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
    [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    (haper : μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0)
    (hmax : ∀ (f : X → ℝ), Integrable f μ → ∀ γ : ℝ, 0 < γ →
      μ {x : X | ∃ N : ℕ, 1 ≤ N ∧ γ ≤ flowSubseqAverage s f N x} ≤
        (ENNReal.ofReal C / ENNReal.ofReal γ) * ENNReal.ofReal (∫ x, |f x| ∂μ))
    (P : ℕ) {φ₀ : ℝ → ℝ} (hφ₀m : Measurable φ₀) (hφ₀_loc : LocallyIntegrable φ₀ volume)
    {γ' : ℝ} (hγ' : 0 < γ') :
    upperLebesgueDensity {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s φ₀ N t} ≤
      (ENNReal.ofReal C / ENNReal.ofReal γ') *
        funUpperLebesgueDensity (fun t ↦ ENNReal.ofReal |φ₀ t|) := by
  let G : Set ℝ := {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s φ₀ N t}
  have hGm : MeasurableSet G := by
    have : G = ⋃ N ∈ Finset.Icc 1 P, (fun t ↦ flowSubseqAverage s φ₀ N t) ⁻¹' Set.Ici γ' := by
      ext; simp [G]
    exact this ▸ MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 P)) fun N _ ↦
      measurableSet_Ici.preimage (measurable_flowSubseqAverage s hφ₀m N)
  let R : ℝ := ∑ k ∈ Finset.range P, |s k|
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs_bd : ∀ k < P, |s k| ≤ R := fun k hk ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_range.mpr hk)
  let K : ℝ≥0∞ := ENNReal.ofReal C / ENNReal.ofReal γ'
  have hK_ne_top : K ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr hγ').ne'
  have hL_bound : ∀ L : ℝ, 0 < L →
      volume (G ∩ Set.Ico 0 L) ≤ K * ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u| := by
    intro L hL
    let H : ℝ := L + 2 * R
    have hH : 0 < H := by dsimp [H]; linarith
    obtain ⟨F, ν₀, τ, hFm, _, _, hν₀_pos, hν₀_top, hτm, _, hTm, hτ_val, hslice, hdisint⟩ :=
      exists_rokhlin_tower_coord μ haper hH
    let T_tower : Set X := ⋃ t ∈ Set.Ico 0 H, (t +ᵥ · : X → X) '' F
    let f : X → ℝ := T_tower.indicator (fun z ↦ φ₀ (τ z - R))
    have hfm : Measurable f := (hφ₀m.comp (hτm.sub_const R)).indicator hTm
    have hfin_int : ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u| < ∞ := by
      have hfi :=
        (hφ₀_loc.integrableOn_isCompact (isCompact_Icc (a := -R) (b := L + R))).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hfi
      simp_rw [Real.eNorm_eq_ofReal_abs] at hfi
      exact (lintegral_mono_set Set.Ico_subset_Icc_self).trans_lt hfi
    have hf_lint_eq : ∫⁻ y, ENNReal.ofReal |f y| ∂μ =
        ν₀ F * ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u| := by
      rw [← setLIntegral_univ, ← lintegral_add_compl (fun y ↦ ENNReal.ofReal |f y|) hTm,
        setLIntegral_eq_zero hTm.compl fun y hy ↦ by simp [f, show y ∉ T_tower from hy],
        add_zero, Measure.restrict_univ,
        hdisint (fun y ↦ ENNReal.ofReal |f y|)
          ((continuous_abs.measurable.comp hfm).ennreal_ofReal)]
      have hinner : ∀ x ∈ F, (∫⁻ t in Set.Ico 0 H, ENNReal.ofReal |f (t +ᵥ x)|) =
          ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u| := fun x hx ↦ by
        have hcongr : Set.EqOn (fun t ↦ ENNReal.ofReal |f (t +ᵥ x)|)
            (fun t ↦ ENNReal.ofReal |φ₀ (t - R)|) (Set.Ico 0 H) := fun t ht ↦ by
          have htT : t +ᵥ x ∈ T_tower := Set.mem_iUnion₂.mpr ⟨t, ht, x, hx, rfl⟩
          simp [f, indicator_of_mem htT, hτ_val x hx t ht]
        rw [setLIntegral_congr_fun measurableSet_Ico hcongr]
        have himg : (fun t : ℝ ↦ t - R) ⁻¹' Set.Ico (-R) (L + R) = Set.Ico 0 H := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ico, H]
          exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
            fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        have hmp := (measurePreserving_sub_right volume R).setLIntegral_comp_preimage_emb
          (measurableEmbedding_subRight R) (fun u ↦ ENNReal.ofReal |φ₀ u|) (Set.Ico (-R) (L + R))
        rwa [himg] at hmp
      rw [setLIntegral_congr_fun hFm hinner, setLIntegral_const]
      ring
    have hf_int : Integrable f μ := by
      refine ⟨hfm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simp_rw [Real.eNorm_eq_ofReal_abs, hf_lint_eq]
      exact ENNReal.mul_lt_top hν₀_top.lt_top hfin_int
    have hofReal_int : ENNReal.ofReal (∫ x, |f x| ∂μ) =
        ν₀ F * ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u| := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact hf_lint_eq
    let G_L : Set ℝ := G ∩ Set.Ico 0 L
    let A_L : Set ℝ := (fun u ↦ u - R) ⁻¹' G_L
    have hGLm : MeasurableSet G_L := hGm.inter measurableSet_Ico
    have hAL_sub : A_L ⊆ Set.Ico 0 H := fun u hu ↦
      ⟨by linarith [hu.2.1, hR_nn], by dsimp [H]; linarith [hu.2.2, hR_nn]⟩
    let B_L : Set X := ⋃ u ∈ A_L, (u +ᵥ · : X → X) '' F
    have hBL_meas : μ B_L = ν₀ F * volume G_L := by
      rw [(hslice A_L ((measurable_id.sub_const R) hGLm) hAL_sub).2,
        (measurePreserving_sub_right volume R).measure_preimage hGLm.nullMeasurableSet]
    have hBL_sub : B_L ⊆ {y : X | ∃ N : ℕ, 1 ≤ N ∧ γ' ≤ flowSubseqAverage s f N y} := by
      rintro y hyB
      rcases Set.mem_iUnion₂.mp hyB with ⟨u, huA, x, hxF, rfl⟩
      obtain ⟨N, hN, hγ_N⟩ := huA.1
      refine ⟨N, (Finset.mem_Icc.mp hN).1, hγ_N.trans_eq ?_⟩
      simp only [flowSubseqAverage_def]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsk := abs_le.mp (hs_bd k ((Finset.mem_range.mp hk).trans_le (Finset.mem_Icc.mp hN).2))
      have hsku_I : s k + u ∈ Set.Ico 0 H :=
        ⟨by linarith [huA.2.1, hsk.1], by dsimp [H]; linarith [huA.2.2, hsk.2]⟩
      have hsku_T : (s k + u) +ᵥ x ∈ T_tower :=
        Set.mem_iUnion₂.mpr ⟨s k + u, hsku_I, x, hxF, rfl⟩
      rw [vadd_vadd]
      simp only [f, indicator_of_mem hsku_T, hτ_val x hxF (s k + u) hsku_I, vadd_eq_add]
      congr 1; ring
    have hmul : ν₀ F * volume G_L ≤
        ν₀ F * (K * ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u|) := by
      calc ν₀ F * volume G_L = μ B_L := hBL_meas.symm
        _ ≤ μ {y : X | ∃ N : ℕ, 1 ≤ N ∧ γ' ≤ flowSubseqAverage s f N y} := measure_mono hBL_sub
        _ ≤ K * ENNReal.ofReal (∫ x, |f x| ∂μ) := hmax f hf_int γ' hγ'
        _ = ν₀ F * (K * ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u|) := by
            rw [hofReal_int]; ring
    exact (ENNReal.mul_le_mul_iff_right hν₀_pos.ne' hν₀_top).mp hmul
  let B_lim : ℝ≥0∞ := funUpperLebesgueDensity (fun t ↦ ENNReal.ofReal |φ₀ t|)
  by_cases hC0 : C = 0
  · subst hC0
    have hK0 : K = 0 := by simp [K]
    have hG0 : upperLebesgueDensity G = 0 := by
      rw [upperLebesgueDensity_def]
      refine le_antisymm (limsup_le_of_le (by isBoundedDefault) ?_) bot_le
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      have hvol0 : volume (G ∩ Set.Ico 0 L) = 0 := by
        have := hL_bound L hL; rwa [hK0, zero_mul, nonpos_iff_eq_zero] at this
      have hvol_cc : volume (G ∩ Set.Icc 0 L) = volume (G ∩ Set.Ico 0 L) :=
        le_antisymm ((measure_mono (show G ∩ Set.Icc 0 L ⊆ (G ∩ Set.Ico 0 L) ∪ {L} from
          fun t ⟨htG, ht0, htL⟩ ↦ eq_or_lt_of_le htL |>.elim
            (fun h ↦ Or.inr (by simp [h])) fun h ↦ Or.inl ⟨htG, ht0, h⟩)).trans
          ((measure_union_le _ _).trans (by simp [hvol0])))
          (measure_mono (Set.inter_subset_inter_right G Set.Ico_subset_Icc_self))
      simp [hvol_cc, hvol0]
    simpa [G] using hG0.le
  by_cases hB_top : B_lim = ∞
  · have hKpos : K ≠ 0 :=
      (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hC (Ne.symm hC0))).ne'
        ENNReal.ofReal_ne_top).ne'
    simp [K, B_lim, hB_top, ENNReal.mul_top hKpos]
  let M₀ : ℝ≥0∞ := ∫⁻ t in Set.Ico (-R) 0, ENNReal.ofReal |φ₀ t|
  have hM₀_top : M₀ < ∞ := by
    have hfi :=
      (hφ₀_loc.integrableOn_isCompact (isCompact_Icc (a := -R) (b := 0))).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfi
    simp_rw [Real.eNorm_eq_ofReal_abs] at hfi
    exact (lintegral_mono_set Set.Ico_subset_Icc_self).trans_lt hfi
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let δ_err : ℝ := (ε : ℝ) / (2 * (K.toReal + 1))
  have hδ_pos : 0 < δ_err := by have := ENNReal.toReal_nonneg (a := K); positivity
  let r : ℝ := B_lim.toReal + δ_err
  have hr_pos : 0 < r := by have := ENNReal.toReal_nonneg (a := B_lim); linarith
  have hB_lt_r : B_lim < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hB_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
  have h_ev_shift : ∀ᶠ L : ℝ in atTop, (∫⁻ t in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ t|) /
      ENNReal.ofReal (L + R) < ENNReal.ofReal r := by
    rw [show B_lim = limsup (fun J : ℝ ↦ (∫⁻ t in Set.Icc 0 J, ENNReal.ofReal |φ₀ t|) /
        ENNReal.ofReal J) atTop from funUpperLebesgueDensity_def _] at hB_lt_r
    exact (tendsto_atTop_add_const_right atTop R tendsto_id).eventually
      (eventually_lt_of_limsup_lt hB_lt_r)
  have h_ev_M₀ : ∀ᶠ L : ℝ in atTop, M₀ / ENNReal.ofReal L ≤ ENNReal.ofReal (δ_err / 2) := by
    have htend : Tendsto (fun L : ℝ ↦ M₀ / ENNReal.ofReal L) atTop (nhds 0) := by
      simpa [ENNReal.div_top] using ENNReal.Tendsto.const_div
        ENNReal.tendsto_ofReal_atTop (Or.inr hM₀_top.ne)
    exact (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))).mono
      fun _ h ↦ h.le
  have h_ev_ratio : ∀ᶠ L : ℝ in atTop, (L + R) / L ≤ 1 + δ_err / (2 * (r + 1)) := by
    have htend : Tendsto (fun L : ℝ ↦ (L + R) / L) atTop (nhds 1) := by
      have heq : (fun L : ℝ ↦ (L + R) / L) =ᶠ[atTop] fun L : ℝ ↦ 1 + R * L⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL; field_simp [hL.ne']
      exact Tendsto.congr' heq.symm <| by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_inv_atTop_zero.comp tendsto_id).const_mul R)
    exact (htend.eventually (gt_mem_nhds (lt_add_of_pos_right 1 (by positivity)))).mono
      fun _ h ↦ h.le
  rw [upperLebesgueDensity_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_ev_shift, h_ev_M₀, h_ev_ratio] with
    L hL hB_sh hM₀_sh hrat_sh
  have hvol_cc : volume (G ∩ Set.Icc 0 L) = volume (G ∩ Set.Ico 0 L) :=
    le_antisymm ((measure_mono (show G ∩ Set.Icc 0 L ⊆ (G ∩ Set.Ico 0 L) ∪ {L} from
      fun t ⟨htG, ht0, htL⟩ ↦ eq_or_lt_of_le htL |>.elim
        (fun h ↦ Or.inr (by simp [h])) fun h ↦ Or.inl ⟨htG, ht0, h⟩)).trans
      ((measure_union_le _ _).trans (by simp)))
      (measure_mono (Set.inter_subset_inter_right G Set.Ico_subset_Icc_self))
  have hint_split : ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u| ≤
      M₀ + ∫⁻ u in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ u| :=
    (lintegral_mono_set (show Set.Ico (-R) (L + R) ⊆ Set.Ico (-R) 0 ∪ Set.Icc 0 (L + R) from
      fun t ⟨ht1, ht2⟩ ↦ if ht0 : t < 0 then Or.inl ⟨ht1, ht0⟩
        else Or.inr ⟨not_lt.mp ht0, ht2.le⟩)).trans (lintegral_union_le _ _ _)
  have hLR_pos : 0 < L + R := by linarith
  have hdiv_eq : (∫⁻ u in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ u|) / ENNReal.ofReal L =
      ENNReal.ofReal ((L + R) / L) *
        ((∫⁻ u in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ u|) / ENNReal.ofReal (L + R)) := by
    rw [ENNReal.ofReal_div_of_pos hL, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc (∫⁻ u in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ u|) * (ENNReal.ofReal L)⁻¹
        = (ENNReal.ofReal (L + R) * (ENNReal.ofReal (L + R))⁻¹) *
            ((∫⁻ u in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ u|) * (ENNReal.ofReal L)⁻¹) := by
          rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hLR_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]
      _ = ENNReal.ofReal (L + R) * (ENNReal.ofReal L)⁻¹ *
            ((∫⁻ u in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ u|) * (ENNReal.ofReal (L + R))⁻¹) := by
          ring
  have hinner_le : (∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u|) / ENNReal.ofReal L ≤
      ENNReal.ofReal r + ENNReal.ofReal δ_err := by
    calc (∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u|) / ENNReal.ofReal L
        ≤ (M₀ + ∫⁻ u in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ u|) / ENNReal.ofReal L :=
          ENNReal.div_le_div_right hint_split _
      _ = M₀ / ENNReal.ofReal L +
            (∫⁻ u in Set.Icc 0 (L + R), ENNReal.ofReal |φ₀ u|) / ENNReal.ofReal L :=
          ENNReal.add_div
      _ ≤ ENNReal.ofReal (δ_err / 2) +
            ENNReal.ofReal (1 + δ_err / (2 * (r + 1))) * ENNReal.ofReal r := by
          gcongr; rw [hdiv_eq]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal hrat_sh) hB_sh.le
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal δ_err := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add hr_pos.le hδ_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : δ_err / (2 * (r + 1)) * r ≤ δ_err / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hr_pos, hδ_pos]
          linarith
  calc volume (G ∩ Set.Icc 0 L) / ENNReal.ofReal L
      = volume (G ∩ Set.Ico 0 L) / ENNReal.ofReal L := by rw [hvol_cc]
    _ ≤ (K * ∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u|) / ENNReal.ofReal L :=
        ENNReal.div_le_div_right (hL_bound L hL) _
    _ = K * ((∫⁻ u in Set.Ico (-R) (L + R), ENNReal.ofReal |φ₀ u|) / ENNReal.ofReal L) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    _ ≤ K * (ENNReal.ofReal r + ENNReal.ofReal δ_err) := mul_le_mul_right hinner_le K
    _ = K * ENNReal.ofReal (B_lim.toReal + 2 * δ_err) := by
        rw [← ENNReal.ofReal_add hr_pos.le hδ_pos.le]; congr 2; dsimp [r]; ring
    _ ≤ K * B_lim + (ε : ℝ≥0∞) := by
        have hK_eq : K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK_ne_top).symm
        have hB_eq : B_lim = ENNReal.ofReal B_lim.toReal := (ENNReal.ofReal_toReal hB_top).symm
        have hK_bd : K.toReal * (2 * δ_err) ≤ (ε : ℝ) := by
          have hne : K.toReal + 1 ≠ 0 := by linarith [ENNReal.toReal_nonneg (a := K)]
          have h1 : K.toReal * (2 * δ_err) = (ε : ℝ) * (K.toReal / (K.toReal + 1)) := by
            dsimp [δ_err]; field_simp [hne]
          rw [h1]
          exact mul_le_of_le_one_right ε.2
            ((div_le_one (by linarith [ENNReal.toReal_nonneg (a := K)])).mpr (by linarith))
        calc K * ENNReal.ofReal (B_lim.toReal + 2 * δ_err)
            = ENNReal.ofReal K.toReal * ENNReal.ofReal (B_lim.toReal + 2 * δ_err) := by
              conv_lhs => rw [hK_eq]
          _ = ENNReal.ofReal (K.toReal * (B_lim.toReal + 2 * δ_err)) :=
              (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
          _ ≤ ENNReal.ofReal (K.toReal * B_lim.toReal + (ε : ℝ)) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (K.toReal * B_lim.toReal) + ENNReal.ofReal (ε : ℝ) :=
              ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ε.2
          _ = K * B_lim + (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← hK_eq, ← hB_eq,
                ENNReal.ofReal_coe_nnreal]

/-- **Conze's maximal principle for flows**: if a sequence `s : ℕ → ℝ` satisfies the weak-type
`(1, 1)` maximal inequality with constant `C ≥ 0` on a single aperiodic countably separated
probability-preserving `ℝ`-flow `(X, μ)`, then the same weak-type `(1, 1)` maximal inequality
with constant `C` holds on every jointly measurable `SFinite` measure-preserving `ℝ`-flow
`(Y, ν)`. -/
theorem conze_maximal_principle_flows.{u, v} {s : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
    [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    (haper : μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0)
    (hmax : ∀ (f : X → ℝ), Integrable f μ → ∀ γ : ℝ, 0 < γ →
      μ {x : X | (γ : EReal) ≤
          ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s f N.1 x : EReal)} ≤
        (ENNReal.ofReal C / ENNReal.ofReal γ) * ENNReal.ofReal (∫ x, |f x| ∂μ))
    {Y : Type v} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    [AddAction ℝ Y] [MeasurableVAdd₂ ℝ Y] [VAddInvariantMeasure ℝ Y ν]
    {g : Y → ℝ} (hg : Integrable g ν) {γ : ℝ} (hγ : 0 < γ) :
    ν {y : Y | (γ : EReal) ≤
        ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage s g N.1 y : EReal)} ≤
      (ENNReal.ofReal C / ENNReal.ofReal γ) * ENNReal.ofReal (∫ y, |g y| ∂ν) := by
  have hmax_ex : ∀ (f : X → ℝ), Integrable f μ → ∀ γ' : ℝ, 0 < γ' →
      μ {x : X | ∃ N : ℕ, 1 ≤ N ∧ γ' ≤ flowSubseqAverage s f N x} ≤
        (ENNReal.ofReal C / ENNReal.ofReal γ') * ENNReal.ofReal (∫ x, |f x| ∂μ) := by
    intro f hf γ' hγ'
    refine (measure_mono ?_).trans (hmax f hf γ' hγ')
    rintro x ⟨N, hN, hx⟩
    exact (EReal.coe_le_coe_iff.mpr hx).trans
      (le_iSup (fun M : {M : ℕ // 1 ≤ M} ↦ (flowSubseqAverage s f M.1 x : EReal)) ⟨N, hN⟩)
  refine calderon_transference_integrable_finHorizon hC (fun P φ hφ γ' hγ' ↦ ?_) ν hg hγ
  let φ₀ : ℝ → ℝ := hφ.aestronglyMeasurable.mk φ
  have hφ₀m : Measurable φ₀ := hφ.aestronglyMeasurable.measurable_mk
  have hφ_ae : φ =ᵐ[volume] φ₀ := hφ.aestronglyMeasurable.ae_eq_mk
  have hset_ae : {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s φ N t} =ᵐ[volume]
      {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s φ₀ N t} := by
    have hall : ∀ᵐ t ∂volume, ∀ k : ℕ, φ (s k + t) = φ₀ (s k + t) :=
      ae_all_iff.mpr fun k ↦
        (measurePreserving_add_left volume (s k)).quasiMeasurePreserving.ae_eq_comp hφ_ae
    refine Eventually.set_eq (hall.mono fun t ht ↦ ?_)
    have heqN : ∀ N, flowSubseqAverage s φ N t = flowSubseqAverage s φ₀ N t := fun N ↦ by
      simp only [flowSubseqAverage_def, vadd_eq_add]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ ht k
    simp [heqN]
  have hd_set :
      upperLebesgueDensity {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s φ N t} =
      upperLebesgueDensity {t : ℝ | ∃ N ∈ Finset.Icc 1 P, γ' ≤ flowSubseqAverage s φ₀ N t} := by
    rw [upperLebesgueDensity_def, upperLebesgueDensity_def]
    exact limsup_congr (Eventually.of_forall fun J ↦ by
      congr 1; exact measure_congr (hset_ae.inter EventuallyEqSet.rfl))
  have hd_fun :
      funUpperLebesgueDensity (fun t ↦ ENNReal.ofReal |φ t|) =
      funUpperLebesgueDensity (fun t ↦ ENNReal.ofReal |φ₀ t|) := by
    rw [funUpperLebesgueDensity_def, funUpperLebesgueDensity_def]
    exact limsup_congr (Eventually.of_forall fun J ↦ by
      congr 1; exact lintegral_congr_ae (ae_restrict_of_ae
        (hφ_ae.mono fun t ht ↦ congrArg (fun r ↦ ENNReal.ofReal |r|) ht)))
  rw [hd_set, hd_fun]
  exact upperLebesgueDensity_le_of_finHorizon_helper hC μ haper hmax_ex P hφ₀m (hφ.congr hφ_ae) hγ'

end ConzeMaximalPrinciple

/-! ### 2. Conze--ABJLRW Large-Maximal-Set Criterion for Strong Sweeping Out -/

section LargeMaximalSetStrongSweeping

private noncomputable def periodicWrap (R M u : ℝ) : ℝ := u - M * ⌊(u + R) / M⌋

private lemma measurable_periodicWrap (R M : ℝ) : Measurable (periodicWrap R M) :=
  measurable_id.sub <| measurable_const.mul <|
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_id.add measurable_const).div_const M).floor

private lemma periodicWrap_eq_self {R M : ℝ} (hM : 0 < M) {u : ℝ}
    (hu : u ∈ Set.Ico (-R) (-R + M)) : periodicWrap R M u = u := by
  have hfl : ⌊(u + R) / M⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg (by linarith [hu.1]) hM.le, (div_lt_one hM).mpr (by linarith [hu.2])⟩
  simp [periodicWrap, hfl]

private lemma periodicWrap_add_int_mul (R : ℝ) {M : ℝ} (hM : 0 < M) (u : ℝ) (m : ℤ) :
    periodicWrap R M (u + (m : ℝ) * M) = periodicWrap R M u := by
  have hdiv : (u + (m : ℝ) * M + R) / M = (u + R) / M + (m : ℝ) := by field_simp [hM.ne']; ring
  dsimp only [periodicWrap]; rw [hdiv, Int.floor_add_intCast]; push_cast; ring

private lemma periodicWrap_mem_Ico (R : ℝ) {M : ℝ} (hM : 0 < M) (u : ℝ) :
    periodicWrap R M u ∈ Set.Ico (-R) (-R + M) := by
  have h1 : (⌊(u + R) / M⌋ : ℝ) * M ≤ u + R := (le_div_iff₀ hM).mp (Int.floor_le _)
  have h2 : u + R < ((⌊(u + R) / M⌋ : ℝ) + 1) * M := (div_lt_iff₀ hM).mp (Int.lt_floor_add_one _)
  dsimp only [periodicWrap]; exact ⟨by linarith, by linarith⟩

private lemma periodicWrap_zero_periodicWrap {L : ℝ} (hL : 0 < L) (u v : ℝ) :
    periodicWrap 0 L (periodicWrap 0 L u - v) = periodicWrap 0 L (u - v) := by
  rw [show periodicWrap 0 L u - v = (u - v) + (-(⌊(u + 0) / L⌋) : ℤ) * L by
    dsimp [periodicWrap]; push_cast; ring, periodicWrap_add_int_mul 0 hL]

private lemma volume_Ico_periodic {S : Set ℝ} (hS : MeasurableSet S) {L : ℝ} (hL : 0 < L)
    (hper : ∀ u (m : ℤ), (u + (m : ℝ) * L ∈ S) ↔ u ∈ S) (a : ℝ) :
    volume (S ∩ Set.Ico a (a + L)) = volume (S ∩ Set.Ico 0 L) := by
  let m : ℤ := ⌊a / L⌋
  let c : ℝ := ((m : ℝ) + 1) * L
  have hmL : (m : ℝ) * L ≤ a := (le_div_iff₀ hL).mp (Int.floor_le _)
  have ha_lt_c : a < c := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hsplit1 : volume (S ∩ Set.Ico a (a + L)) =
      volume (S ∩ Set.Ico a c) + volume (S ∩ Set.Ico c (a + L)) := by
    have hdisj : Disjoint (S ∩ Set.Ico a c) (S ∩ Set.Ico c (a + L)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_ge h2.2.1
    rw [← Set.Ico_union_Ico_eq_Ico ha_lt_c.le (by dsimp [c]; linarith),
      Set.inter_union_distrib_left, measure_union hdisj (hS.inter measurableSet_Ico)]
  have h_eq1 : volume (S ∩ Set.Ico a c) = volume (S ∩ Set.Ico (a - (m : ℝ) * L) L) := by
    have himg : (fun t ↦ t + (m : ℝ) * L) ⁻¹' (S ∩ Set.Ico a c) =
        S ∩ Set.Ico (a - (m : ℝ) * L) L := by
      ext t; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, c]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(hper t m).mp h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨(hper t m).mpr h1, by linarith, by linarith⟩⟩
    rw [← himg, (measurePreserving_add_right volume ((m : ℝ) * L)).measure_preimage
      (hS.inter measurableSet_Ico).nullMeasurableSet]
  have h_eq2 : volume (S ∩ Set.Ico c (a + L)) = volume (S ∩ Set.Ico 0 (a - (m : ℝ) * L)) := by
    have himg : (fun t ↦ t + ((m + 1 : ℤ) : ℝ) * L) ⁻¹' (S ∩ Set.Ico c (a + L)) =
        S ∩ Set.Ico 0 (a - (m : ℝ) * L) := by
      ext t; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, c]; push_cast
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(hper t (m + 1)).mp (by simpa [add_mul] using h1),
          by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨by simpa [add_mul] using (hper t (m + 1)).mpr h1,
          by linarith, by linarith⟩⟩
    rw [← himg, (measurePreserving_add_right volume (((m + 1 : ℤ) : ℝ) * L)).measure_preimage
      (hS.inter measurableSet_Ico).nullMeasurableSet]
  rw [hsplit1, h_eq1, h_eq2, add_comm]
  have hdisj2 : Disjoint (S ∩ Set.Ico 0 (a - (m : ℝ) * L)) (S ∩ Set.Ico (a - (m : ℝ) * L) L) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_ge h2.2.1
  conv_rhs =>
    rw [← Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr hmL) (by dsimp [c] at ha_lt_c; linarith),
      Set.inter_union_distrib_left, measure_union hdisj2 (hS.inter measurableSet_Ico)]

private lemma volume_Ioc_periodic {S : Set ℝ} (hS : MeasurableSet S) {L : ℝ} (hL : 0 < L)
    (hper : ∀ u (m : ℤ), (u + (m : ℝ) * L ∈ S) ↔ u ∈ S) (a : ℝ) :
    volume (S ∩ Set.Ioc a (a + L)) = volume (S ∩ Set.Ico 0 L) :=
  (le_antisymm
    ((measure_mono (show S ∩ Set.Ioc a (a + L) ⊆ (S ∩ Set.Ico a (a + L)) ∪ {a + L} from
      fun _ ⟨htS, hta, htL⟩ ↦ eq_or_lt_of_le htL |>.elim
        (fun h ↦ Or.inr (by simp [h])) fun h ↦ Or.inl ⟨htS, hta.le, h⟩)).trans
      ((measure_union_le _ _).trans (by simp)))
    ((measure_mono (show S ∩ Set.Ico a (a + L) ⊆ (S ∩ Set.Ioc a (a + L)) ∪ {a} from
      fun _ ⟨htS, hta, htL⟩ ↦ eq_or_lt_of_le hta |>.elim
        (fun h ↦ Or.inr (by simp [h])) fun h ↦ Or.inl ⟨htS, h, htL.le⟩)).trans
      ((measure_union_le _ _).trans (by simp)))).trans (volume_Ico_periodic hS hL hper a)

private lemma volume_wrap_mul_Ico {K : ℕ} {L : ℝ} (hL : 0 < L) {A : Set ℝ}
    (hAm : MeasurableSet A) (hAL : A ⊆ Set.Ico 0 L) :
    volume {u ∈ Set.Ico 0 ((K : ℝ) * L) | periodicWrap 0 L u ∈ A} = (K : ℝ≥0∞) * volume A := by
  have hS_eq : {u ∈ Set.Ico 0 ((K : ℝ) * L) | periodicWrap 0 L u ∈ A} =
      ⋃ m ∈ Finset.range K, (fun t : ℝ ↦ t + (m : ℝ) * L) '' A := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_iUnion, Set.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hu0, huK⟩, huA⟩
      let m : ℕ := ⌊u / L⌋₊
      have hmK : m < K := (Nat.floor_lt (div_nonneg hu0 hL.le)).mpr ((div_lt_iff₀ hL).mpr huK)
      have hfl : (⌊(u + 0) / L⌋ : ℤ) = (m : ℤ) := by
        rw [add_zero]
        exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le (div_nonneg hu0 hL.le),
          by exact_mod_cast Nat.lt_floor_add_one (u / L)⟩
      have hwrap : periodicWrap 0 L u = u - (m : ℝ) * L := by
        dsimp [periodicWrap]; rw [hfl]; push_cast; ring
      exact ⟨m, hmK, periodicWrap 0 L u, huA, by rw [hwrap]; ring⟩
    · rintro ⟨m, hmK, t, htA, rfl⟩
      have htI := hAL htA
      have hm_le : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hmK
      refine ⟨⟨add_nonneg htI.1 (mul_nonneg (Nat.cast_nonneg m) hL.le),
        by nlinarith [htI.2, hL]⟩, ?_⟩
      have hper : periodicWrap 0 L (t + ((m : ℤ) : ℝ) * L) = periodicWrap 0 L t :=
        periodicWrap_add_int_mul 0 hL t m
      rw [show (m : ℝ) = ((m : ℤ) : ℝ) by norm_cast, hper,
        periodicWrap_eq_self hL (by simpa using htI)]
      exact htA
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
      fun m ↦ (fun t : ℝ ↦ t + (m : ℝ) * L) '' A := by
    intro m₁ _ m₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      nlinarith [(hAL ht₁).2, (hAL ht₂).1]
    · have hm : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hlt
      nlinarith [(hAL ht₂).2, (hAL ht₁).1]
  have himg_eq : ∀ m : ℕ, (fun t : ℝ ↦ t + (m : ℝ) * L) '' A = (fun u ↦ u - (m : ℝ) * L) ⁻¹' A :=
    fun m ↦ by ext u; exact ⟨fun ⟨t, ht, htu⟩ ↦ by subst htu; simpa using ht,
      fun hu ↦ ⟨u - (m : ℝ) * L, hu, by ring⟩⟩
  rw [hS_eq, measure_biUnion_finset hdisj fun m _ ↦ by
    rw [himg_eq]; exact (measurable_id.sub_const _) hAm]
  have hterm : ∀ m ∈ Finset.range K, volume ((fun t : ℝ ↦ t + (m : ℝ) * L) '' A) = volume A :=
    fun m _ ↦ by
      rw [himg_eq]
      exact (measurePreserving_sub_right volume ((m : ℝ) * L)).measure_preimage
        hAm.nullMeasurableSet
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma exists_fubini_shift_step {L : ℝ} (hL : 0 < L) {G_fin A : Set ℝ}
    (hGm : MeasurableSet G_fin) (hGL : G_fin ⊆ Set.Ico 0 L)
    (hAm : MeasurableSet A) (hAL : A ⊆ Set.Ico 0 L) :
    let α : ℝ := (volume G_fin).toReal / L
    ∃ v ∈ Set.Ico 0 L,
      volume (A ∩ {u ∈ Set.Ico 0 L | periodicWrap 0 L (u - v) ∉ G_fin}) ≤
        ENNReal.ofReal (1 - α) * volume A := by
  intro α
  have hG_vol_le : volume G_fin ≤ ENNReal.ofReal L :=
    (measure_mono hGL).trans_eq (by rw [Real.volume_Ico, sub_zero])
  have hG_vol_ne_top : volume G_fin ≠ ∞ := (hG_vol_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hαL : ENNReal.ofReal (α * L) = volume G_fin := by
    dsimp [α]; rw [div_mul_cancel₀ _ hL.ne', ENNReal.ofReal_toReal hG_vol_ne_top]
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hL]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_vol_le
    rwa [ENNReal.toReal_ofReal hL.le] at this
  have hα_nn : 0 ≤ α := div_nonneg ENNReal.toReal_nonneg hL.le
  let G_per : Set ℝ := (periodicWrap 0 L) ⁻¹' G_fin
  have hG_per_m : MeasurableSet G_per := (measurable_periodicWrap 0 L) hGm
  have hG_per_eq : ∀ u (m : ℤ), (u + (m : ℝ) * L ∈ G_per) ↔ u ∈ G_per := fun u m ↦ by
    simp [G_per, periodicWrap_add_int_mul 0 hL u m]
  have hG_per_Ico : G_per ∩ Set.Ico 0 L = G_fin := by
    ext t; simp only [G_per, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨htG, htI⟩ ↦ by rwa [periodicWrap_eq_self hL (by simpa using htI)] at htG,
      fun htG ↦ ⟨by rwa [periodicWrap_eq_self hL (by simpa using hGL htG)], hGL htG⟩⟩
  let S_bad : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 ∈ Set.Ico 0 L ∧ p.1 - p.2 ∉ G_per}
  have hS_bad_m : MeasurableSet S_bad := by
    have h1 : S_bad = (A ×ˢ Set.Ico 0 L) ∩ ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' G_perᶜ) := by
      ext p; simp [S_bad, and_assoc]
    rw [h1]
    exact (hAm.prod measurableSet_Ico).inter ((measurable_fst.sub measurable_snd) hG_per_m.compl)
  let F_ind : ℝ × ℝ → ℝ≥0∞ := S_bad.indicator 1
  have hF_m : Measurable F_ind := measurable_one.indicator hS_bad_m
  have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun u v ↦ F_ind (u, v)) hF_m.aemeasurable
  have hlhs_u : ∀ u : ℝ, ∫⁻ v : ℝ, F_ind (u, v) ∂volume =
      A.indicator (fun _ ↦ ENNReal.ofReal ((1 - α) * L)) u := fun u ↦ by
    by_cases huA : u ∈ A
    · rw [indicator_of_mem huA]
      let B_v : Set ℝ := Set.Ico 0 L ∩ (fun v ↦ u - v) ⁻¹' G_perᶜ
      have hset : (fun v ↦ F_ind (u, v)) = B_v.indicator 1 := by
        ext v; dsimp only [F_ind]
        by_cases hv : v ∈ B_v
        · rw [Set.indicator_of_mem (⟨huA, hv.1, hv.2⟩ : (u, v) ∈ S_bad), Set.indicator_of_mem hv]
          simp only [Pi.one_apply]
        · rw [Set.indicator_of_notMem (fun h : (u, v) ∈ S_bad ↦ hv ⟨h.2.1, h.2.2⟩),
            Set.indicator_of_notMem hv]
      have hmeas_v : MeasurableSet B_v :=
        measurableSet_Ico.inter ((measurable_const.sub measurable_id) hG_per_m.compl)
      rw [hset, lintegral_indicator_one₀ hmeas_v.nullMeasurableSet]
      have hpre : B_v = (fun v ↦ u - v) ⁻¹' (G_perᶜ ∩ Set.Ioc (u - L) u) := by
        ext v; simp only [B_v, Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage,
          Set.mem_compl_iff, Set.mem_Ioc]
        exact ⟨fun ⟨⟨hv0, hvL⟩, hnv⟩ ↦ ⟨hnv, by linarith, by linarith⟩,
          fun ⟨hnv, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, hnv⟩⟩
      have hmp : MeasurePreserving (fun v : ℝ ↦ u - v) volume volume :=
        volume.measurePreserving_sub_left u
      rw [hpre, hmp.measure_preimage (hG_per_m.compl.inter measurableSet_Ioc).nullMeasurableSet,
        show Set.Ioc (u - L) u = Set.Ioc (u - L) ((u - L) + L) by ring_nf,
        volume_Ioc_periodic hG_per_m.compl hL (fun x m ↦ not_congr (hG_per_eq x m)) (u - L)]
      have hcomp_eq : volume (G_perᶜ ∩ Set.Ico 0 L) + volume (G_per ∩ Set.Ico 0 L) =
          ENNReal.ofReal L := by
        have hun : (G_perᶜ ∩ Set.Ico 0 L) ∪ (G_per ∩ Set.Ico 0 L) = Set.Ico 0 L := by
          ext t; by_cases ht : t ∈ G_per <;> simp [ht]
        have hdisj : Disjoint (G_perᶜ ∩ Set.Ico 0 L) (G_per ∩ Set.Ico 0 L) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 h2.1
        rw [← measure_union hdisj (hG_per_m.inter measurableSet_Ico), hun,
          Real.volume_Ico, sub_zero]
      rw [hG_per_Ico, ← hαL] at hcomp_eq
      have hsub_eq : ENNReal.ofReal L = ENNReal.ofReal ((1 - α) * L) + ENNReal.ofReal (α * L) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hα_le1) hL.le)
          (mul_nonneg hα_nn hL.le)]
        congr 1; ring
      rw [add_comm] at hcomp_eq
      rw [add_comm (ENNReal.ofReal ((1 - α) * L))] at hsub_eq
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hcomp_eq.trans hsub_eq)
    · rw [indicator_of_notMem huA]
      have h0 : ∀ v, F_ind (u, v) = 0 := fun v ↦ by
        dsimp only [F_ind]; exact Set.indicator_of_notMem (fun h : (u, v) ∈ S_bad ↦ huA h.1) 1
      simp_rw [h0]; rw [lintegral_zero]
  let φ : ℝ → ℝ≥0∞ := fun v ↦ volume (A ∩ {u ∈ Set.Ico 0 L | periodicWrap 0 L (u - v) ∉ G_fin})
  have hφ_eq : ∀ v ∈ Set.Ico 0 L, φ v = ∫⁻ u : ℝ, F_ind (u, v) ∂volume := fun v hv ↦ by
    let B_u : Set ℝ := A ∩ {u ∈ Set.Ico 0 L | periodicWrap 0 L (u - v) ∉ G_fin}
    have hset : (fun u ↦ F_ind (u, v)) = B_u.indicator 1 := by
      ext u; dsimp only [F_ind]
      by_cases hu : u ∈ B_u
      · have hu_np : u - v ∉ G_per := by
          simpa only [G_per, Set.mem_preimage] using hu.2.2
        rw [Set.indicator_of_mem (⟨hu.1, hv, hu_np⟩ : (u, v) ∈ S_bad), Set.indicator_of_mem hu]
        simp only [Pi.one_apply]
      · have h1 : (u, v) ∉ S_bad := fun h ↦ by
          refine hu ⟨h.1, hAL h.1, ?_⟩
          simpa only [G_per, Set.mem_preimage] using h.2.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hu]
    have hm : MeasurableSet B_u := hAm.inter (measurableSet_Ico.inter
      (((measurable_periodicWrap 0 L).comp (measurable_id.sub_const v)) hGm.compl))
    rw [hset, lintegral_indicator_one₀ hm.nullMeasurableSet]
  have hφ_eq_all : ∀ v, (Set.Ico 0 L).indicator φ v = ∫⁻ u : ℝ, F_ind (u, v) ∂volume := fun v ↦ by
    by_cases hv : v ∈ Set.Ico 0 L
    · rw [indicator_of_mem hv, hφ_eq v hv]
    · rw [indicator_of_notMem hv]
      have h0 : ∀ u, F_ind (u, v) = 0 := fun u ↦ by
        dsimp only [F_ind]; exact Set.indicator_of_notMem (fun h : (u, v) ∈ S_bad ↦ hv h.2.1) 1
      simp_rw [h0]; rw [lintegral_zero]
  have hint_eq : ∫⁻ v in Set.Ico 0 L, φ v ∂volume =
      ENNReal.ofReal L * (ENNReal.ofReal (1 - α) * volume A) := by
    rw [← lintegral_indicator measurableSet_Ico]
    simp_rw [hφ_eq_all]
    rw [← hswap]
    simp_rw [hlhs_u]
    rw [lintegral_indicator hAm, setLIntegral_const, ENNReal.ofReal_mul (sub_nonneg.mpr hα_le1)]
    ring
  let C_val : ℝ≥0∞ := ENNReal.ofReal (1 - α) * volume A
  have hC_ne_top : C_val ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (((measure_mono hAL).trans_eq (by rw [Real.volume_Ico, sub_zero])).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hF_m' : Measurable (Function.uncurry fun u v ↦ F_ind (u, v)) := hF_m
  have hφ_m : Measurable (fun v ↦ ∫⁻ u : ℝ, F_ind (u, v) ∂volume) := hF_m'.lintegral_prod_left
  by_contra hno
  have hgt : ∀ v ∈ Set.Ico 0 L, C_val < φ v := fun v hv ↦ not_le.mp fun hle ↦ hno ⟨v, hv, hle⟩
  have hdiff_zero :
      ∫⁻ v in Set.Ico 0 L, ((∫⁻ u : ℝ, F_ind (u, v) ∂volume) - C_val) ∂volume = 0 := by
    have h1 : ∫⁻ v in Set.Ico 0 L, (∫⁻ u : ℝ, F_ind (u, v) ∂volume) ∂volume =
        ENNReal.ofReal L * C_val +
          ∫⁻ v in Set.Ico 0 L, ((∫⁻ u : ℝ, F_ind (u, v) ∂volume) - C_val) ∂volume := by
      calc ∫⁻ v in Set.Ico 0 L, (∫⁻ u : ℝ, F_ind (u, v) ∂volume) ∂volume
          = ∫⁻ v in Set.Ico 0 L, ((∫⁻ u : ℝ, F_ind (u, v) ∂volume) - C_val + C_val) ∂volume :=
            setLIntegral_congr_fun measurableSet_Ico fun v hv ↦
              (tsub_add_cancel_of_le (hφ_eq v hv ▸ (hgt v hv).le)).symm
        _ = ENNReal.ofReal L * C_val +
              ∫⁻ v in Set.Ico 0 L, ((∫⁻ u : ℝ, F_ind (u, v) ∂volume) - C_val) ∂volume := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ico,
              sub_zero, mul_comm, add_comm]
    have hlhs_eq : ∫⁻ v in Set.Ico 0 L, (∫⁻ u : ℝ, F_ind (u, v) ∂volume) ∂volume =
        ENNReal.ofReal L * C_val := by
      rw [← hint_eq]; exact setLIntegral_congr_fun measurableSet_Ico fun v hv ↦ (hφ_eq v hv).symm
    exact (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC_ne_top)).mp
      (by rw [← h1, hlhs_eq, add_zero])
  have hae := ae_iff.mp ((lintegral_eq_zero_iff (hφ_m.sub measurable_const)).mp hdiff_zero)
  have hzero : volume (Set.Ico 0 L) = 0 := by
    have h1 := measure_mono_null (fun v hv ↦ by
      dsimp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply]
      rw [← hφ_eq v hv]; exact (tsub_pos_of_lt (hgt v hv)).ne') hae
    rwa [Measure.restrict_apply measurableSet_Ico, Set.inter_self] at h1
  rw [Real.volume_Ico, sub_zero] at hzero
  exact (ENNReal.ofReal_pos.mpr hL).ne' hzero

private lemma exists_fubini_shifts {L : ℝ} (hL : 0 < L) {G_fin : Set ℝ}
    (hGm : MeasurableSet G_fin) (hGL : G_fin ⊆ Set.Ico 0 L) (M : ℕ) :
    let α : ℝ := (volume G_fin).toReal / L
    ∃ v : Fin M → ℝ, (∀ i, v i ∈ Set.Ico 0 L) ∧
      volume {u ∈ Set.Ico 0 L | ∀ i : Fin M, periodicWrap 0 L (u - v i) ∉ G_fin} ≤
        ENNReal.ofReal ((1 - α) ^ M) * ENNReal.ofReal L := by
  intro α
  have hG_vol_le : volume G_fin ≤ ENNReal.ofReal L :=
    (measure_mono hGL).trans_eq (by rw [Real.volume_Ico, sub_zero])
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hL]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_vol_le
    rwa [ENNReal.toReal_ofReal hL.le] at this
  induction M with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    rw [show {u ∈ Set.Ico 0 L | ∀ i : Fin 0, periodicWrap 0 L (u - Fin.elim0 i) ∉ G_fin} =
        Set.Ico 0 L by ext u; simp, Real.volume_Ico, sub_zero, pow_zero, ENNReal.ofReal_one,
      one_mul]
  | succ m ih =>
    obtain ⟨v_m, hv_m_mem, hv_m_bd⟩ := ih
    let A : Set ℝ := {u ∈ Set.Ico 0 L | ∀ i : Fin m, periodicWrap 0 L (u - v_m i) ∉ G_fin}
    have hAm : MeasurableSet A := by
      rw [show A = Set.Ico 0 L ∩ ⋂ i : Fin m,
          (fun u ↦ periodicWrap 0 L (u - v_m i)) ⁻¹' G_finᶜ by ext u; simp [A]]
      exact measurableSet_Ico.inter <| MeasurableSet.iInter fun i ↦
        ((measurable_periodicWrap 0 L).comp (measurable_id.sub_const _)) hGm.compl
    obtain ⟨v_last, hv_last_mem, hv_last_bd⟩ :=
      exists_fubini_shift_step hL hGm hGL hAm fun _ hu ↦ hu.1
    let v : Fin (m + 1) → ℝ := Fin.snoc v_m v_last
    refine ⟨v, Fin.lastCases (by simpa [v] using hv_last_mem)
      (fun j ↦ by simpa [v] using hv_m_mem j), ?_⟩
    have hset_eq : {u ∈ Set.Ico 0 L | ∀ i : Fin (m + 1), periodicWrap 0 L (u - v i) ∉ G_fin} =
        A ∩ {u ∈ Set.Ico 0 L | periodicWrap 0 L (u - v_last) ∉ G_fin} := by
      ext u; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨huI, hall⟩ ↦ ⟨⟨huI, fun j ↦ by simpa [v] using hall (Fin.castSucc j)⟩,
          huI, by simpa [v] using hall (Fin.last m)⟩,
        fun ⟨⟨huI, hm_all⟩, _, hlast⟩ ↦ ⟨huI, Fin.lastCases (by simpa [v] using hlast)
          (fun j ↦ by simpa [v] using hm_all j)⟩⟩
    rw [hset_eq]
    calc volume (A ∩ {u ∈ Set.Ico 0 L | periodicWrap 0 L (u - v_last) ∉ G_fin})
        ≤ ENNReal.ofReal (1 - α) * volume A := hv_last_bd
      _ ≤ ENNReal.ofReal (1 - α) * (ENNReal.ofReal ((1 - α) ^ m) * ENNReal.ofReal L) :=
          mul_le_mul_right hv_m_bd _
      _ = ENNReal.ofReal ((1 - α) ^ (m + 1)) * ENNReal.ofReal L := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hα_le1), pow_succ']

private lemma exists_finite_window_density_gap {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {E G : Set ℝ}
    (hgap : ENNReal.ofReal C * upperLebesgueDensity E < upperLebesgueDensity G) :
    ∃ J : ℝ, 1 < J ∧
      ENNReal.ofReal C * volume (E ∩ Set.Ico (-R) (J + R)) < volume (G ∩ Set.Ico 0 J) := by
  have hdE_top : upperLebesgueDensity E ≠ ∞ :=
    ((upperLebesgueDensity_le_one E).trans_lt ENNReal.one_lt_top).ne
  have hdG_top : upperLebesgueDensity G ≠ ∞ :=
    ((upperLebesgueDensity_le_one G).trans_lt ENNReal.one_lt_top).ne
  let dE : ℝ := (upperLebesgueDensity E).toReal
  let dG : ℝ := (upperLebesgueDensity G).toReal
  have hdG_pos : 0 < dG := ENNReal.toReal_pos (bot_le.trans_lt hgap).ne' hdG_top
  have hd_lt : C * dE < dG := (ENNReal.ofReal_lt_ofReal_iff hdG_pos).mp <| by
    rwa [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hdE_top, ENNReal.ofReal_toReal hdG_top]
  let δ_gap : ℝ := (dG - C * dE) / 4
  have hδ_pos : 0 < δ_gap := by dsimp [δ_gap]; linarith
  have hev_E : ∀ᶠ J : ℝ in atTop,
      volume (E ∩ Set.Icc 0 J) / ENNReal.ofReal J < ENNReal.ofReal (dE + δ_gap / (C + 1)) := by
    refine eventually_lt_of_limsup_lt ?_
    rw [← upperLebesgueDensity_def, ← ENNReal.ofReal_toReal hdE_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (lt_add_of_pos_right dE (by positivity))
  have hev_R : ∀ᶠ J : ℝ in atTop,
      ENNReal.ofReal (2 * R) / ENNReal.ofReal J < ENNReal.ofReal (δ_gap / (C + 1)) := by
    have htend :
        Tendsto (fun J : ℝ ↦ ENNReal.ofReal (2 * R) / ENNReal.ofReal J) atTop (nhds 0) := by
      simpa only [ENNReal.div_top] using ENNReal.Tendsto.const_div
        ENNReal.tendsto_ofReal_atTop (Or.inr ENNReal.ofReal_ne_top)
    exact htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  have hfreq_G : ∃ᶠ J : ℝ in atTop,
      ENNReal.ofReal (dG - δ_gap) < volume (G ∩ Set.Icc 0 J) / ENNReal.ofReal J := by
    refine frequently_lt_of_lt_limsup (by isBoundedDefault) ?_
    rw [← upperLebesgueDensity_def, ← ENNReal.ofReal_toReal hdG_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hdG_pos).mpr (by linarith)
  obtain ⟨J, hJG, hJ1, hJE, hJR⟩ :=
    (hfreq_G.and_eventually ((eventually_gt_atTop (1 : ℝ)).and (hev_E.and hev_R))).exists
  have hJ_pos : 0 < J := by linarith
  have hE_meas_le : volume (E ∩ Set.Ico (-R) (J + R)) ≤
      volume (E ∩ Set.Icc 0 J) + ENNReal.ofReal (2 * R) := by
    have hcov : E ∩ Set.Ico (-R) (J + R) ⊆
        (E ∩ Set.Icc 0 J) ∪ (Set.Ico (-R) 0 ∪ Set.Ico J (J + R)) := fun t ⟨htE, ht1, ht2⟩ ↦
      if ht0 : t < 0 then Or.inr (Or.inl ⟨ht1, ht0⟩)
      else if htJ : t ≤ J then Or.inl ⟨htE, not_lt.mp ht0, htJ⟩
      else Or.inr (Or.inr ⟨(not_le.mp htJ).le, ht2⟩)
    calc volume (E ∩ Set.Ico (-R) (J + R))
        ≤ volume ((E ∩ Set.Icc 0 J) ∪ (Set.Ico (-R) 0 ∪ Set.Ico J (J + R))) := measure_mono hcov
      _ ≤ volume (E ∩ Set.Icc 0 J) + (volume (Set.Ico (-R) 0) + volume (Set.Ico J (J + R))) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ = volume (E ∩ Set.Icc 0 J) + ENNReal.ofReal (2 * R) := by
          rw [Real.volume_Ico, Real.volume_Ico, sub_neg_eq_add, zero_add, add_sub_cancel_left,
            ← ENNReal.ofReal_add hR hR, two_mul]
  have hdiv_E_lt : volume (E ∩ Set.Ico (-R) (J + R)) / ENNReal.ofReal J <
      ENNReal.ofReal (dE + 2 * δ_gap / (C + 1)) := by
    calc volume (E ∩ Set.Ico (-R) (J + R)) / ENNReal.ofReal J
        ≤ (volume (E ∩ Set.Icc 0 J) + ENNReal.ofReal (2 * R)) / ENNReal.ofReal J :=
          ENNReal.div_le_div_right hE_meas_le _
      _ = volume (E ∩ Set.Icc 0 J) / ENNReal.ofReal J +
            ENNReal.ofReal (2 * R) / ENNReal.ofReal J := ENNReal.add_div
      _ < ENNReal.ofReal (dE + δ_gap / (C + 1)) + ENNReal.ofReal (δ_gap / (C + 1)) :=
          ENNReal.add_lt_add hJE hJR
      _ = ENNReal.ofReal (dE + 2 * δ_gap / (C + 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hG_co_cc : volume (G ∩ Set.Ico 0 J) = volume (G ∩ Set.Icc 0 J) :=
    le_antisymm (measure_mono (Set.inter_subset_inter_right G Set.Ico_subset_Icc_self))
      ((measure_mono (show G ∩ Set.Icc 0 J ⊆ (G ∩ Set.Ico 0 J) ∪ {J} from
        fun t ⟨htG, ht0, htJ⟩ ↦ eq_or_lt_of_le htJ |>.elim
          (fun h ↦ Or.inr (by simp [h])) fun h ↦ Or.inl ⟨htG, ht0, h⟩)).trans
        ((measure_union_le _ _).trans (by simp)))
  have hmul_div_lt :
      ENNReal.ofReal C * (volume (E ∩ Set.Ico (-R) (J + R)) / ENNReal.ofReal J) <
      volume (G ∩ Set.Ico 0 J) / ENNReal.ofReal J := by
    have h2 : ENNReal.ofReal C * ENNReal.ofReal (dE + 2 * δ_gap / (C + 1)) <
        ENNReal.ofReal (dG - δ_gap) := by
      rw [← ENNReal.ofReal_mul hC]
      refine (ENNReal.ofReal_lt_ofReal_iff (by
        have : 0 ≤ C * dE := mul_nonneg hC ENNReal.toReal_nonneg; dsimp [δ_gap]; linarith)).mpr ?_
      have hC_rat : C * (2 * δ_gap / (C + 1)) ≤ 2 * δ_gap := by
        rw [show C * (2 * δ_gap / (C + 1)) = 2 * δ_gap * (C / (C + 1)) by ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
      dsimp [δ_gap] at hC_rat ⊢; linarith
    rw [hG_co_cc]
    exact ((mul_le_mul_right hdiv_E_lt.le _).trans_lt h2).trans hJG
  refine ⟨J, hJ1, ?_⟩
  rw [show ENNReal.ofReal C * (volume (E ∩ Set.Ico (-R) (J + R)) / ENNReal.ofReal J) =
      (ENNReal.ofReal C * volume (E ∩ Set.Ico (-R) (J + R))) / ENNReal.ofReal J by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]] at hmul_div_lt
  exact (ENNReal.div_lt_div_iff_left (ENNReal.ofReal_pos.mpr hJ_pos).ne'
    ENNReal.ofReal_ne_top).mp hmul_div_lt

private lemma exists_tower_sweeping_stage.{u, v} {s : ℕ → ℝ}
    {X : Type u} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (μ : Measure X)
    [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    (haper : μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0)
    (hmax : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ P₀ : ℕ, 0 < P₀ → ∀ C : ℝ, 0 < C →
      ∃ (P : ℕ), P₀ < P ∧
        ∃ (X' : Type v) (_ : MeasurableSpace X') (μ' : Measure X')
          (_ : IsProbabilityMeasure μ') (_ : AddAction ℝ X')
          (_ : MeasurableVAdd₂ ℝ X') (_ : VAddInvariantMeasure ℝ X' μ')
          (E' : Set X'),
          MeasurableSet E' ∧
          ENNReal.ofReal C * μ' E' <
            μ' {x : X' | ∃ N ∈ Finset.Icc P₀ P,
              1 - ε ≤ flowSubseqAverage s (E'.indicator 1) N x})
    {ε_sweep : ℝ} (hε_sweep : 0 < ε_sweep) (k : ℕ) :
    ∃ (P : ℕ) (F_k Exc_k : Set X),
      k + 1 < P ∧ MeasurableSet F_k ∧ MeasurableSet Exc_k ∧
      μ F_k < ENNReal.ofReal (min (ε_sweep * (2 : ℝ)⁻¹ ^ (k + 2)) (1 / 2)) ∧
      μ Exc_k ≤ ENNReal.ofReal (3 * ((2 : ℝ)⁻¹ ^ (k + 3))) ∧
      ∀ x ∉ Exc_k, ∃ N ∈ Finset.Icc (k + 1) P,
        1 - min (1 / ((k : ℝ) + 2)) (1 / 2) ≤ flowSubseqAverage s (F_k.indicator 1) N x := by
  let ε_k : ℝ := min (1 / ((k : ℝ) + 2)) (1 / 2)
  let δ_k : ℝ := (2 : ℝ)⁻¹ ^ (k + 3)
  let η_k : ℝ := min (ε_sweep * (2 : ℝ)⁻¹ ^ (k + 2)) (1 / 2)
  have hε_k_pos : 0 < ε_k := lt_min (by positivity) (by norm_num)
  have hε_k_lt : ε_k < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_pos : 0 < δ_k := by positivity
  have hδ_lt_one : δ_k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hη_pos : 0 < η_k := lt_min (by positivity) (by norm_num)
  let C_k : ℝ := (Real.log (1 / δ_k) + 2) / η_k + 1
  have hlog_nn : 0 ≤ Real.log (1 / δ_k) := Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_lt_one.le)
  have hC_k_pos : 0 < C_k := by dsimp [C_k]; positivity
  obtain ⟨P, hPk, X', _, μ', _, _, _, _, E', hE'm, hE'_gt⟩ :=
    hmax ε_k hε_k_pos hε_k_lt (k + 1) (Nat.succ_pos k) C_k hC_k_pos
  obtain ⟨E, hEm, hgap⟩ : ∃ E : Set ℝ, MeasurableSet E ∧
      ENNReal.ofReal C_k * upperLebesgueDensity E <
        upperLebesgueDensity {t : ℝ | ∃ N ∈ Finset.Icc (k + 1) P,
          1 - ε_k ≤ flowSubseqAverage s (E.indicator 1) N t} := by
    by_contra hno
    exact hE'_gt.not_ge (calderon_transference_sets hC_k_pos.le
      (fun E hEm ↦ not_lt.mp fun hlt ↦ hno ⟨E, hEm, hlt⟩) μ' hE'm)
  let G : Set ℝ := {t : ℝ | ∃ N ∈ Finset.Icc (k + 1) P,
    1 - ε_k ≤ flowSubseqAverage s (E.indicator 1) N t}
  have hGm : MeasurableSet G := by
    have : G = ⋃ N ∈ Finset.Icc (k + 1) P,
        (fun t ↦ flowSubseqAverage s (E.indicator 1) N t) ⁻¹' Set.Ici (1 - ε_k) := by ext; simp [G]
    exact this ▸ MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc (k + 1) P)) fun N _ ↦
      measurableSet_Ici.preimage (measurable_flowSubseqAverage s (measurable_one.indicator hEm) N)
  let R : ℝ := ∑ j ∈ Finset.range P, |s j|
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs_bd : ∀ j < P, |s j| ≤ R := fun j hj ↦
    Finset.single_le_sum (fun m _ ↦ abs_nonneg (s m)) (Finset.mem_range.mpr hj)
  obtain ⟨J, hJ1, hfin_gap⟩ := exists_finite_window_density_gap hC_k_pos.le hR_nn hgap
  let L : ℝ := J + 2 * R
  have hL : 0 < L := by dsimp [L]; linarith
  let E_fin : Set ℝ := E ∩ Set.Ico (-R) (J + R)
  let G_fin : Set ℝ := G ∩ Set.Ico 0 J
  have hE_fin_m : MeasurableSet E_fin := hEm.inter measurableSet_Ico
  have hG_fin_m : MeasurableSet G_fin := hGm.inter measurableSet_Ico
  have hG_fin_L : G_fin ⊆ Set.Ico 0 L := fun t ht ↦ ⟨ht.2.1, by dsimp [L]; linarith [ht.2.2]⟩
  have hG_fin_le_L : volume G_fin ≤ ENNReal.ofReal L :=
    (measure_mono hG_fin_L).trans_eq (by rw [Real.volume_Ico, sub_zero])
  have hG_fin_top : volume G_fin ≠ ∞ := (hG_fin_le_L.trans_lt ENNReal.ofReal_lt_top).ne
  have hG_fin_real_pos : 0 < (volume G_fin).toReal :=
    ENNReal.toReal_pos (bot_le.trans_lt hfin_gap).ne' hG_fin_top
  have hE_fin_top : volume E_fin ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  let E_per : Set ℝ := (periodicWrap R L) ⁻¹' E_fin
  have hE_per_m : MeasurableSet E_per := (measurable_periodicWrap R L) hE_fin_m
  have hE_per_eq : ∀ u (m : ℤ), (u + (m : ℝ) * L ∈ E_per) ↔ u ∈ E_per := fun u m ↦ by
    simp [E_per, periodicWrap_add_int_mul R hL u m]
  have hE_per_Ico0 : volume (E_per ∩ Set.Ico 0 L) = volume E_fin := by
    rw [← volume_Ico_periodic hE_per_m hL hE_per_eq (-R)]
    congr 1; ext t; simp only [E_per, Set.mem_inter_iff, Set.mem_preimage]
    have hI : Set.Ico (-R) (-R + L) = Set.Ico (-R) (J + R) := by dsimp [L]; ring_nf
    exact ⟨fun ⟨ht1, ht2⟩ ↦ by rwa [periodicWrap_eq_self hL ht2] at ht1,
      fun ht ↦ have ht2 : t ∈ Set.Ico (-R) (-R + L) := hI ▸ ht.2
        ⟨by rwa [periodicWrap_eq_self hL ht2], ht2⟩⟩
  let α : ℝ := (volume G_fin).toReal / L
  have hα_pos : 0 < α := div_pos hG_fin_real_pos hL
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hL]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_fin_le_L
    rwa [ENNReal.toReal_ofReal hL.le] at this
  let M : ℕ := Nat.ceil (Real.log (1 / δ_k) / α) + 1
  obtain ⟨v, _, hv_bd⟩ := exists_fubini_shifts hL hG_fin_m hG_fin_L M
  let Bad_L : Set ℝ := {u ∈ Set.Ico 0 L | ∀ i : Fin M, periodicWrap 0 L (u - v i) ∉ G_fin}
  have hBad_L_m : MeasurableSet Bad_L := by
    have h1 : Bad_L = Set.Ico 0 L ∩ ⋂ i : Fin M,
        (fun u ↦ periodicWrap 0 L (u - v i)) ⁻¹' G_finᶜ := by ext u; simp [Bad_L]
    rw [h1]; exact measurableSet_Ico.inter <| MeasurableSet.iInter fun i ↦
      ((measurable_periodicWrap 0 L).comp (measurable_id.sub_const _)) hG_fin_m.compl
  have hBad_L_le : volume Bad_L ≤ ENNReal.ofReal (δ_k * L) := by
    have hpow : (1 - α) ^ M ≤ δ_k := by
      have h1a : 1 - α ≤ Real.exp (-α) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-α)
      have hMa : Real.log (1 / δ_k) ≤ (M : ℝ) * α :=
        (div_le_iff₀ hα_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
      calc (1 - α) ^ M ≤ (Real.exp (-α)) ^ M := pow_le_pow_left₀ (sub_nonneg.mpr hα_le1) h1a M
        _ = Real.exp (-((M : ℝ) * α)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (1 / δ_k)) := Real.exp_le_exp.mpr (neg_le_neg hMa)
        _ = δ_k := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
    calc volume Bad_L ≤ ENNReal.ofReal ((1 - α) ^ M) * ENNReal.ofReal L := hv_bd
      _ ≤ ENNReal.ofReal δ_k * ENNReal.ofReal L :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) bot_le
      _ = ENNReal.ofReal (δ_k * L) := (ENNReal.ofReal_mul hδ_pos.le).symm
  let E_star : Set ℝ := {u ∈ Set.Ico 0 L | ∃ i : Fin M, u - v i ∈ E_per}
  have hE_star_m : MeasurableSet E_star := by
    have h1 : E_star = Set.Ico 0 L ∩ ⋃ i : Fin M, (fun u ↦ u - v i) ⁻¹' E_per := by
      ext u; simp [E_star]
    rw [h1]; exact measurableSet_Ico.inter <|
      MeasurableSet.iUnion fun i ↦ (measurable_id.sub_const _) hE_per_m
  have hE_star_lt : volume E_star < ENNReal.ofReal (η_k * L) := by
    have hterm : ∀ i : Fin M,
        volume {u ∈ Set.Ico 0 L | u - v i ∈ E_per} = volume E_fin := fun i ↦ by
      have himg : {u ∈ Set.Ico 0 L | u - v i ∈ E_per} =
          (fun u ↦ u - v i) ⁻¹' (E_per ∩ Set.Ico (-v i) (-v i + L)) := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
        exact ⟨fun ⟨⟨hu0, huL⟩, huE⟩ ↦ ⟨huE, by linarith, by linarith⟩,
          fun ⟨huE, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, huE⟩⟩
      rw [himg, (measurePreserving_sub_right volume (v i)).measure_preimage
        (hE_per_m.inter measurableSet_Ico).nullMeasurableSet,
        volume_Ico_periodic hE_per_m hL hE_per_eq (-v i), hE_per_Ico0]
    have hsum_le : volume E_star ≤ (M : ℝ≥0∞) * volume E_fin := by
      calc volume E_star ≤ volume (⋃ i : Fin M, {u ∈ Set.Ico 0 L | u - v i ∈ E_per}) :=
            measure_mono fun u ⟨huI, i, hi⟩ ↦ Set.mem_iUnion.mpr ⟨i, huI, hi⟩
        _ ≤ ∑ i : Fin M, volume {u ∈ Set.Ico 0 L | u - v i ∈ E_per} := measure_iUnion_fintype_le _ _
        _ = (M : ℝ≥0∞) * volume E_fin := by
            rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    by_cases hE0 : volume E_fin = 0
    · rw [nonpos_iff_eq_zero.mp (hsum_le.trans (by simp [hE0]))]
      exact ENNReal.ofReal_pos.mpr (mul_pos hη_pos hL)
    · have hC_mul_lt : C_k * (volume E_fin).toReal < (volume G_fin).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hG_fin_real_pos).mp <| by
          rwa [ENNReal.ofReal_mul hC_k_pos.le, ENNReal.ofReal_toReal hE_fin_top,
            ENNReal.ofReal_toReal hG_fin_top]
      have hM_lt_real : (M : ℝ) * (volume E_fin).toReal < η_k * L := by
        have hM_le : (M : ℝ) ≤ Real.log (1 / δ_k) / α + 2 := by
          have := Nat.ceil_lt_add_one (div_nonneg hlog_nn hα_pos.le)
          dsimp [M]; push_cast; linarith
        have h3 : (volume E_fin).toReal / α < L / C_k := by
          rw [show (volume G_fin).toReal = α * L by
            dsimp [α]; exact (div_mul_cancel₀ _ hL.ne').symm] at hC_mul_lt
          rw [div_lt_div_iff₀ hα_pos hC_k_pos]; nlinarith
        have h5 : (Real.log (1 / δ_k) + 2) * (L / C_k) < η_k * L := by
          rw [mul_div_assoc', div_lt_iff₀ hC_k_pos]
          have : Real.log (1 / δ_k) + 2 < η_k * C_k := by
            dsimp [C_k]; rw [mul_add, mul_div_cancel₀ _ hη_pos.ne']; linarith
          nlinarith
        calc (M : ℝ) * (volume E_fin).toReal
            ≤ (Real.log (1 / δ_k) / α + 2) * (volume E_fin).toReal :=
              mul_le_mul_of_nonneg_right hM_le ENNReal.toReal_nonneg
          _ = (Real.log (1 / δ_k) + 2 * α) * ((volume E_fin).toReal / α) := by
              field_simp [hα_pos.ne']
          _ < (Real.log (1 / δ_k) + 2 * α) * (L / C_k) :=
              mul_lt_mul_of_pos_left h3 (by positivity)
          _ ≤ (Real.log (1 / δ_k) + 2) * (L / C_k) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ < η_k * L := h5
      refine hsum_le.trans_lt ?_
      rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_toReal hE_fin_top,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hη_pos hL)).mpr hM_lt_real
  let K : ℕ := Nat.ceil (2 * R / (δ_k * L)) + 1
  let H : ℝ := (K : ℝ) * L
  have hH_pos : 0 < H := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hL
  have h2R_lt : 2 * R < δ_k * H := by
    have hK_gt : 2 * R / (δ_k * L) < (K : ℝ) :=
      (Nat.le_ceil _).trans_lt (by dsimp [K]; push_cast; linarith)
    calc 2 * R = (2 * R / (δ_k * L)) * (δ_k * L) := (div_mul_cancel₀ _ (mul_pos hδ_pos hL).ne').symm
      _ < (K : ℝ) * (δ_k * L) := mul_lt_mul_of_pos_right hK_gt (mul_pos hδ_pos hL)
      _ = δ_k * H := by dsimp [H]; ring
  have h2R_lt_H : 2 * R < H := h2R_lt.trans (mul_lt_of_lt_one_left hH_pos hδ_lt_one)
  have : IsAperiodicVAdd ℝ X μ := ⟨haper⟩
  obtain ⟨F_tw, ν₀, _, _, _, _, hTm_tw, hcompl_tw, hslice_tw, _⟩ :=
    MeasureTheory.exists_continuous_rokhlin_tower (μ := μ) hH_pos (ENNReal.ofReal_pos.mpr hδ_pos)
  let T_tower : Set X := ⋃ u ∈ Set.Ico 0 H, (u +ᵥ · : X → X) '' F_tw
  have hν₀_H_le : ν₀ F_tw * ENNReal.ofReal H ≤ 1 := by
    have hT_eq := (hslice_tw (Set.Ico 0 H) measurableSet_Ico Subset.rfl).2
    rw [Real.volume_Ico, sub_zero] at hT_eq
    exact hT_eq ▸ (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hKL_eq : (K : ℝ≥0∞) * ENNReal.ofReal L = ENNReal.ofReal H := by
    rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  let A_Fk : Set ℝ := {u ∈ Set.Ico 0 H | periodicWrap 0 L u ∈ E_star}
  let F_k : Set X := ⋃ u ∈ A_Fk, (u +ᵥ · : X → X) '' F_tw
  obtain ⟨hFk_m, hFk_meas⟩ := hslice_tw A_Fk
    (measurableSet_Ico.inter ((measurable_periodicWrap 0 L) hE_star_m)) fun _ hu ↦ hu.1
  have hFk_lt : μ F_k < ENNReal.ofReal η_k := by
    rw [hFk_meas, volume_wrap_mul_Ico hL hE_star_m fun _ hu ↦ hu.1]
    refine (ENNReal.mul_lt_mul_iff_left (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).mp ?_
    calc ν₀ F_tw * ((K : ℝ≥0∞) * volume E_star) * ENNReal.ofReal L
        = (ν₀ F_tw * ENNReal.ofReal H) * volume E_star := by rw [← hKL_eq]; ring
      _ ≤ 1 * volume E_star := mul_le_mul_of_nonneg_right hν₀_H_le bot_le
      _ < ENNReal.ofReal η_k * ENNReal.ofReal L := by
          rw [one_mul, ← ENNReal.ofReal_mul hη_pos.le]; exact hE_star_lt
  let A_end : Set ℝ := Set.Ico 0 R ∪ Set.Ico (H - R) H
  let A_bad : Set ℝ := {u ∈ Set.Ico 0 H | periodicWrap 0 L u ∈ Bad_L}
  let Exc_end : Set X := ⋃ u ∈ A_end, (u +ᵥ · : X → X) '' F_tw
  let Exc_bad : Set X := ⋃ u ∈ A_bad, (u +ᵥ · : X → X) '' F_tw
  obtain ⟨hExc_end_m, hExc_end_meas⟩ := hslice_tw A_end
    (measurableSet_Ico.union measurableSet_Ico) fun u hu ↦
      hu.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le (by linarith)⟩) fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩
  obtain ⟨hExc_bad_m, hExc_bad_meas⟩ := hslice_tw A_bad
    (measurableSet_Ico.inter ((measurable_periodicWrap 0 L) hBad_L_m)) fun _ hu ↦ hu.1
  let Exc_k : Set X := (Set.univ \ T_tower) ∪ Exc_end ∪ Exc_bad
  have hExc_end_le : μ Exc_end ≤ ENNReal.ofReal δ_k := by
    have hvol_end : volume A_end ≤ ENNReal.ofReal (2 * R) := (measure_union_le _ _).trans_eq <| by
      rw [Real.volume_Ico, sub_zero, Real.volume_Ico, sub_sub_cancel,
        ← ENNReal.ofReal_add hR_nn hR_nn, two_mul]
    rw [hExc_end_meas]
    refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hH_pos).ne'
      ENNReal.ofReal_ne_top).mp ?_
    calc ν₀ F_tw * volume A_end * ENNReal.ofReal H = (ν₀ F_tw * ENNReal.ofReal H) * volume A_end :=
          by ring
      _ ≤ 1 * ENNReal.ofReal (δ_k * H) :=
          mul_le_mul' hν₀_H_le (hvol_end.trans (ENNReal.ofReal_le_ofReal h2R_lt.le))
      _ = ENNReal.ofReal δ_k * ENNReal.ofReal H := by rw [one_mul, ENNReal.ofReal_mul hδ_pos.le]
  have hExc_bad_le : μ Exc_bad ≤ ENNReal.ofReal δ_k := by
    rw [hExc_bad_meas, volume_wrap_mul_Ico hL hBad_L_m fun _ hu ↦ hu.1]
    refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).mp ?_
    calc ν₀ F_tw * ((K : ℝ≥0∞) * volume Bad_L) * ENNReal.ofReal L
        = (ν₀ F_tw * ENNReal.ofReal H) * volume Bad_L := by rw [← hKL_eq]; ring
      _ ≤ 1 * ENNReal.ofReal (δ_k * L) := mul_le_mul' hν₀_H_le hBad_L_le
      _ = ENNReal.ofReal δ_k * ENNReal.ofReal L := by rw [one_mul, ENNReal.ofReal_mul hδ_pos.le]
  have hExc_le : μ Exc_k ≤ ENNReal.ofReal (3 * δ_k) :=
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)).trans <|
      (add_le_add (add_le_add hcompl_tw.le hExc_end_le) hExc_bad_le).trans_eq <| by
        rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le,
          ← ENNReal.ofReal_add (by linarith) hδ_pos.le]; congr 1; ring
  refine ⟨P, F_k, Exc_k, hPk, hFk_m,
    ((MeasurableSet.univ.diff hTm_tw).union hExc_end_m).union hExc_bad_m, hFk_lt, hExc_le, ?_⟩
  intro x hx_nexc
  have hxT : x ∈ T_tower := by by_contra hnt; exact hx_nexc (Or.inl (Or.inl ⟨trivial, hnt⟩))
  rcases Set.mem_iUnion₂.mp hxT with ⟨u, huI, y, hyF, rfl⟩
  have hu_nend : u ∉ A_end :=
    fun huA ↦ hx_nexc (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨u, huA, y, hyF, rfl⟩)))
  have hu_nbad : u ∉ A_bad :=
    fun huB ↦ hx_nexc (Or.inr (Set.mem_iUnion₂.mpr ⟨u, huB, y, hyF, rfl⟩))
  have hu_R : R ≤ u ∧ u < H - R :=
    ⟨not_lt.mp fun hlt ↦ hu_nend (Or.inl ⟨huI.1, hlt⟩),
      not_le.mp fun hle ↦ hu_nend (Or.inr ⟨hle, huI.2⟩)⟩
  obtain ⟨i, hiG⟩ : ∃ i : Fin M, periodicWrap 0 L (u - v i) ∈ G_fin := by
    by_contra hno; push Not at hno
    exact hu_nbad ⟨huI, ⟨by simpa using periodicWrap_mem_Ico 0 hL u,
      fun i ↦ by rw [periodicWrap_zero_periodicWrap hL]; exact hno i⟩⟩
  let t : ℝ := periodicWrap 0 L (u - v i)
  obtain ⟨N, hN, hγN⟩ := hiG.1
  refine ⟨N, hN, hγN.trans ?_⟩
  simp only [flowSubseqAverage_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
  have hsj_bd := abs_le.mp (hs_bd j ((Finset.mem_range.mp hj).trans_le (Finset.mem_Icc.mp hN).2))
  have hsju_I : s j + u ∈ Set.Ico 0 H :=
    ⟨by linarith [hu_R.1, hsj_bd.1], by linarith [hu_R.2, hsj_bd.2]⟩
  let m : ℤ := ⌊(u - v i + 0) / L⌋
  have hm : u - v i = t + (m : ℝ) * L := by dsimp [t, periodicWrap]; ring
  by_cases hmem : s j + t ∈ E
  · have hsjt_Eper : s j + t ∈ E_per := by
      simp only [E_per, Set.mem_preimage]
      rw [periodicWrap_eq_self hL ⟨by linarith [hiG.2.1, hsj_bd.1],
        by dsimp [L]; linarith [hiG.2.2, hsj_bd.2]⟩]
      exact ⟨hmem, by linarith [hiG.2.1, hsj_bd.1], by linarith [hiG.2.2, hsj_bd.2]⟩
    have hwrap_Eper : periodicWrap 0 L (s j + u) - v i ∈ E_per := by
      rw [show periodicWrap 0 L (s j + u) - v i =
          (s j + t) + ((m - ⌊(s j + u + 0) / L⌋ : ℤ) : ℝ) * L by
        dsimp [periodicWrap]; push_cast; linarith]
      exact (hE_per_eq (s j + t) _).mpr hsjt_Eper
    have hFk_mem : s j +ᵥ (u +ᵥ y) ∈ F_k := by
      rw [vadd_vadd]
      exact Set.mem_iUnion₂.mpr ⟨s j + u,
        ⟨hsju_I, by simpa using periodicWrap_mem_Ico 0 hL (s j + u), i, hwrap_Eper⟩, y, hyF, rfl⟩
    rw [Set.indicator_of_mem (show s j +ᵥ t ∈ E from hmem), Set.indicator_of_mem hFk_mem]
    simp only [Pi.one_apply, le_rfl]
  · rw [Set.indicator_of_notMem (show s j +ᵥ t ∉ E from hmem)]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- **Conze--ABJLRW large-maximal-set criterion for strong sweeping out**: if for every
`ε ∈ (0, 1)`, `P₀ ≥ 1`, and `C > 0`, there exist a horizon `P > P₀` and a probability-preserving
`ℝ`-flow `(X', μ')` with a measurable set `E'` satisfying
`ENNReal.ofReal C * μ' E' <`
`  μ' {x | ∃ N ∈ [P₀, P], 1 - ε ≤ flowSubseqAverage s (E'.indicator 1) N x}`,
then `s` is strong sweeping out (`IsStrongSweepingOut s`). -/
theorem isStrongSweepingOut_of_large_maximal_set.{u, v} {s : ℕ → ℝ}
    (hmax : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ P₀ : ℕ, 0 < P₀ → ∀ C : ℝ, 0 < C →
      ∃ (P : ℕ), P₀ < P ∧
        ∃ (X' : Type v) (_ : MeasurableSpace X') (μ' : Measure X')
          (_ : IsProbabilityMeasure μ') (_ : AddAction ℝ X')
          (_ : MeasurableVAdd₂ ℝ X') (_ : VAddInvariantMeasure ℝ X' μ')
          (E' : Set X'),
          MeasurableSet E' ∧
          ENNReal.ofReal C * μ' E' <
            μ' {x : X' | ∃ N ∈ Finset.Icc P₀ P,
              1 - ε ≤ flowSubseqAverage s (E'.indicator 1) N x}) :
    IsStrongSweepingOut.{u} s := by
  rw [isStrongSweepingOut_iff, isDeltaSweepingOut_iff]
  intro X _ _ μ _ _ _ _ haper ε_sweep hε_sweep
  choose P F Exc hPk hFm hExcm hF_lt hExc_le hgood using fun k : ℕ ↦
    exists_tower_sweeping_stage.{u, v} μ haper hmax hε_sweep k
  let F_star : Set X := ⋃ k : ℕ, F k
  have hF_star_m : MeasurableSet F_star := MeasurableSet.iUnion hFm
  have hgeom_F : ∑' k : ℕ, ENNReal.ofReal (ε_sweep * (2 : ℝ)⁻¹ ^ (k + 2)) =
      ENNReal.ofReal (ε_sweep / 2) := by
    have hsum_r : Summable (fun k : ℕ ↦ ε_sweep * (2 : ℝ)⁻¹ ^ (k + 2)) := by
      simp_rw [pow_add, ← one_div]
      exact (summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ 2)).mul_left ε_sweep
    have hsum_val : ∑' k : ℕ, ε_sweep * (2 : ℝ)⁻¹ ^ (k + 2) = ε_sweep / 2 := by
      simp_rw [pow_add, ← one_div, ← mul_assoc]
      rw [tsum_mul_right, tsum_mul_left, tsum_geometric_two]; norm_num; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_r, hsum_val]
  have hF_star_lt : μ F_star < ENNReal.ofReal ε_sweep := by
    have hle2 : ∑' k : ℕ, μ (F k) ≤
        ∑' k : ℕ, ENNReal.ofReal (ε_sweep * (2 : ℝ)⁻¹ ^ (k + 2)) :=
      tsum_le_tsum fun k ↦ (hF_lt k).le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact ((measure_iUnion_le F).trans (hle2.trans_eq hgeom_F)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε_sweep).mpr (half_lt_self hε_sweep))
  have hExc_sum : ∑' k : ℕ, μ (Exc k) ≠ ∞ := by
    have hgeom_E : ∑' k : ℕ, ENNReal.ofReal (3 * (2 : ℝ)⁻¹ ^ (k + 3)) =
        ENNReal.ofReal (3 / 4) := by
      have hsum_r : Summable (fun k : ℕ ↦ (3 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 3)) := by
        simp_rw [pow_add, ← one_div]
        exact (summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ 3)).mul_left 3
      have hsum_val : ∑' k : ℕ, (3 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 3) = 3 / 4 := by
        simp_rw [pow_add, ← one_div, ← mul_assoc]
        rw [tsum_mul_right, tsum_mul_left, tsum_geometric_two]; norm_num
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_r, hsum_val]
    exact (((tsum_le_tsum hExc_le).trans_eq hgeom_E).trans_lt ENNReal.ofReal_lt_top).ne
  have hae_not_exc : ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, x ∉ Exc k := by
    have hnull := measure_limsup_atTop_eq_zero hExc_sum
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, not_eventually, not_not, Filter.limsup_eq_iInf_iSup,
      Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hx ⊢
    intro s hs; obtain ⟨k, hk, hxk⟩ := Filter.frequently_iff.mp hx hs; exact ⟨k, hk, hxk⟩
  refine ⟨F_star, hF_star_m, hF_star_lt, ?_⟩
  filter_upwards [hae_not_exc] with x hx
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ flowSubseqAverage s (F_star.indicator 1) N x) := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall fun N ↦ ?_)⟩
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [flowSubseqAverage_def]
      have hsum : ∑ k ∈ Finset.range N, F_star.indicator (1 : X → ℝ) (s k +ᵥ x) ≤ (N : ℝ) :=
        (Finset.sum_le_sum fun k _ ↦ show F_star.indicator (1 : X → ℝ) (s k +ᵥ x) ≤ 1 from
          Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _).trans_eq (by simp)
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
        (inv_mul_cancel₀ hpos.ne')
  refine le_of_forall_lt fun r hr ↦ ?_
  let r' : ℝ := (r + 1) / 2
  have hr_lt : r < r' := by dsimp [r']; linarith
  have hr'_lt : r' < 1 := by dsimp [r']; linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hx
  obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hr'_lt)
  refine hr_lt.trans_le (le_limsup_of_frequently_le (frequently_atTop.mpr fun M₀ ↦ ?_) hbdd)
  let k : ℕ := max K₀ (max M₀ (k₁ + 1))
  obtain ⟨N, hN_Icc, hN_ge⟩ := hgood k x (hK₀ k (le_max_left _ _))
  have hN_ge_M₀ : M₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans
    ((Nat.le_succ k).trans (Finset.mem_Icc.mp hN_Icc).1)
  have havg_mono : flowSubseqAverage s ((F k).indicator 1) N x ≤
      flowSubseqAverage s (F_star.indicator 1) N x := by
    simp only [flowSubseqAverage_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    exact Set.indicator_le_indicator_of_subset (Set.subset_iUnion F k) (fun _ ↦ zero_le_one) _
  have hεk_lt : min (1 / ((k : ℝ) + 2)) (1 / 2) < 1 - r' := by
    refine (min_le_left _ _).trans_lt ?_
    have hk_le : (k₁ : ℝ) + 1 ≤ (k : ℝ) + 2 := by
      exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans (by omega : k ≤ k + 2))
    exact (one_div_le_one_div_of_le (by positivity) hk_le).trans_lt hk₁
  exact ⟨N, hN_ge_M₀, (by linarith : r' ≤ 1 - min (1 / ((k : ℝ) + 2)) (1 / 2)).trans
    (hN_ge.trans havg_mono)⟩

end LargeMaximalSetStrongSweeping

/-! ### 3. standard Lean axioms Nontrivial Witnesses and Sharpness -/

section Witnesses

private structure IrrationalTorusFlow : Type where
  toTorus : UnitAddTorus (Fin 2)

private def irrationalTorusFlowEquiv : IrrationalTorusFlow ≃ UnitAddTorus (Fin 2) :=
  ⟨fun x ↦ x.toTorus, fun p ↦ ⟨p⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : MeasurableSpace IrrationalTorusFlow :=
  .comap irrationalTorusFlowEquiv inferInstance

private def irrationalTorusFlowMeasEquiv : IrrationalTorusFlow ≃ᵐ UnitAddTorus (Fin 2) :=
  ⟨irrationalTorusFlowEquiv, measurable_iff_comap_le.mpr le_rfl,
    fun _ ⟨_, ht, h⟩ ↦ h ▸ by simpa [Set.preimage_preimage] using ht⟩

private noncomputable def irrationalTorusFlowMeasure : Measure IrrationalTorusFlow :=
  Measure.map irrationalTorusFlowMeasEquiv.symm (volume : Measure (UnitAddTorus (Fin 2)))

private instance : IsProbabilityMeasure irrationalTorusFlowMeasure := ⟨by
  rw [irrationalTorusFlowMeasure,
    Measure.map_apply irrationalTorusFlowMeasEquiv.symm.measurable .univ,
    Set.preimage_univ, measure_univ]⟩

private instance : MeasurableSpace.CountablySeparated IrrationalTorusFlow := by
  have : MeasurableSpace.CountablyGenerated IrrationalTorusFlow := .comap _
  have : MeasurableSingletonClass IrrationalTorusFlow :=
    ⟨fun x ↦ ⟨{irrationalTorusFlowEquiv x}, measurableSet_singleton _, by
      ext y; simp [irrationalTorusFlowEquiv.injective.eq_iff]⟩⟩
  infer_instance

private noncomputable instance : AddAction ℝ IrrationalTorusFlow where
  vadd t x := ⟨@VAdd.vadd ℝ (UnitAddTorus (Fin 2))
    (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd t x.toTorus⟩
  zero_vadd x := irrationalTorusFlowEquiv.injective <|
    (torusLinearAddAction ![1, Real.sqrt 2]).zero_vadd x.toTorus
  add_vadd s t x := irrationalTorusFlowEquiv.injective <|
    (torusLinearAddAction ![1, Real.sqrt 2]).add_vadd s t x.toTorus

private instance : MeasurableVAdd₂ ℝ IrrationalTorusFlow :=
  ⟨irrationalTorusFlowMeasEquiv.symm.measurable.comp <|
    (measurableVAdd₂_torusLinear ![1, Real.sqrt 2]).measurable_vadd.comp
      (measurable_fst.prodMk (irrationalTorusFlowMeasEquiv.measurable.comp measurable_snd))⟩

private lemma irrationalTorusFlow_vaddInvariant :
    VAddInvariantMeasure ℝ IrrationalTorusFlow irrationalTorusFlowMeasure := by
  have hinv := vaddInvariantMeasure_torusLinear ![1, Real.sqrt 2]
  refine ⟨fun t s hs ↦ ?_⟩
  rw [irrationalTorusFlowMeasure,
    Measure.map_apply irrationalTorusFlowMeasEquiv.symm.measurable (measurable_const_vadd t hs),
    Measure.map_apply irrationalTorusFlowMeasEquiv.symm.measurable hs]
  exact hinv.measure_preimage_vadd t (irrationalTorusFlowMeasEquiv.symm.measurable hs)

private lemma irrationalTorusFlow_aperiodic :
    irrationalTorusFlowMeasure
      {x : IrrationalTorusFlow | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 := by
  have hempty : {x : IrrationalTorusFlow | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x⟩ ⟨a, b, hab, heq⟩
    have h1 := congrArg IrrationalTorusFlow.toTorus heq
    have hc0 := congrFun h1 0
    have hc1 := congrFun h1 1
    change @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
        (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd a x 0 =
      @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
        (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd b x 0 at hc0
    change @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
        (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd a x 1 =
      @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
        (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd b x 1 at hc1
    rw [torusLinearAddAction_vadd, torusLinearAddAction_vadd,
      Matrix.cons_val_zero, mul_one, mul_one] at hc0
    rw [torusLinearAddAction_vadd, torusLinearAddAction_vadd,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hc1
    have hc0' : (((a - b : ℝ) : UnitAddCircle)) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]; exact add_right_cancel hc0
    have hc1' : ((((a - b) * Real.sqrt 2 : ℝ) : UnitAddCircle)) = 0 := by
      rw [sub_mul, AddCircle.coe_sub, sub_eq_zero]; exact add_right_cancel hc1
    rw [AddCircle.coe_eq_zero_iff] at hc0' hc1'
    simp only [zsmul_eq_mul, mul_one] at hc0' hc1'
    obtain ⟨m₀, hm₀⟩ := hc0'
    obtain ⟨m₁, hm₁⟩ := hc1'
    have hm₀_ne : (m₀ : ℝ) ≠ 0 := fun h0 ↦
      sub_ne_zero.mpr hab (by rw [h0] at hm₀; exact hm₀.symm)
    exact irrational_sqrt_two ⟨(m₁ : ℚ) / (m₀ : ℚ), by
      push_cast; field_simp [hm₀_ne]; rw [hm₀, hm₁]⟩
  rw [hempty, measure_empty]

private lemma flowSubseqAverage_zero_seq {X : Type*} [AddAction ℝ X] (f : X → ℝ) {N : ℕ}
    (hN : 1 ≤ N) (x : X) : flowSubseqAverage 0 f N x = f x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [flowSubseqAverage_def, inv_mul_cancel_left₀ hN0]

/-- **Active non-vacuity witness for `conze_maximal_principle_flows`**: applying Conze's maximal
principle on the aperiodic irrational-slope linear flow `(1, √2)` on `UnitAddTorus (Fin 2)`
establishes the weak-type `(1, 1)` maximal inequality with constant `C = 1` for the constant-zero
sequence `0 : ℕ → ℝ` on every jointly measurable `SFinite` measure-preserving `ℝ`-flow. -/
theorem conze_maximal_principle_flows_zero.{v} {Y : Type v} [MeasurableSpace Y] (ν : Measure Y)
    [SFinite ν] [AddAction ℝ Y] [MeasurableVAdd₂ ℝ Y] [VAddInvariantMeasure ℝ Y ν]
    {g : Y → ℝ} (hg : Integrable g ν) {γ : ℝ} (hγ : 0 < γ) :
    ν {y : Y | (γ : EReal) ≤
        ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage 0 g N.1 y : EReal)} ≤
      (ENNReal.ofReal 1 / ENNReal.ofReal γ) * ENNReal.ofReal (∫ y, |g y| ∂ν) := by
  have : VAddInvariantMeasure ℝ IrrationalTorusFlow irrationalTorusFlowMeasure :=
    irrationalTorusFlow_vaddInvariant
  refine conze_maximal_principle_flows.{0, v} zero_le_one irrationalTorusFlowMeasure
    irrationalTorusFlow_aperiodic (fun f hf γ' hγ' ↦ ?_) ν hg hγ
  have hsub :
      {x : IrrationalTorusFlow | (γ' : EReal) ≤
        ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage 0 f N.1 x : EReal)} ⊆
      {x : IrrationalTorusFlow | ENNReal.ofReal γ' ≤ ENNReal.ofReal |f x|} := by
    intro x hx
    have hsup_eq :
        (⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage 0 f N.1 x : EReal)) = (f x : EReal) := by
      refine le_antisymm (iSup_le fun N ↦ ?_) ?_
      · rw [flowSubseqAverage_zero_seq f N.2 x]
      · exact le_of_eq_of_le (by rw [flowSubseqAverage_zero_seq f le_rfl x])
          (le_iSup (fun N : {N : ℕ // 1 ≤ N} ↦ (flowSubseqAverage 0 f N.1 x : EReal)) ⟨1, le_rfl⟩)
    simp only [Set.mem_ofPred_eq] at hx
    rw [hsup_eq, EReal.coe_le_coe_iff] at hx
    exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self (f x)))
  calc irrationalTorusFlowMeasure
        {x : IrrationalTorusFlow | (γ' : EReal) ≤
          ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage 0 f N.1 x : EReal)}
      ≤ irrationalTorusFlowMeasure {x | ENNReal.ofReal γ' ≤ ENNReal.ofReal |f x|} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (∫ x, |f x| ∂irrationalTorusFlowMeasure) / ENNReal.ofReal γ' := by
        refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hγ').ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
        rw [mul_comm, ofReal_integral_eq_lintegral_ofReal hf.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact mul_meas_ge_le_lintegral₀ hf.abs.aemeasurable.ennreal_ofReal _
    _ = (ENNReal.ofReal 1 / ENNReal.ofReal γ') *
          ENNReal.ofReal (∫ x, |f x| ∂irrationalTorusFlowMeasure) := by
        rw [ENNReal.ofReal_one, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]

/-- **Negative witness**: the constant-zero sequence `0 : ℕ → ℝ` violates the large-maximal-set
hypothesis of `isStrongSweepingOut_of_large_maximal_set` (with `ε = 1/2`, `P₀ = 1`, `C = 2`). -/
theorem not_exists_large_maximal_set_zero.{v} :
    ¬ (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ P₀ : ℕ, 0 < P₀ → ∀ C : ℝ, 0 < C →
      ∃ (P : ℕ), P₀ < P ∧
        ∃ (X' : Type v) (_ : MeasurableSpace X') (μ' : Measure X')
          (_ : IsProbabilityMeasure μ') (_ : AddAction ℝ X')
          (_ : MeasurableVAdd₂ ℝ X') (_ : VAddInvariantMeasure ℝ X' μ')
          (E' : Set X'),
          MeasurableSet E' ∧
          ENNReal.ofReal C * μ' E' <
            μ' {x : X' | ∃ N ∈ Finset.Icc P₀ P,
              1 - ε ≤ flowSubseqAverage 0 (E'.indicator 1) N x}) := by
  intro hmax
  obtain ⟨P, hP, X', _, μ', _, _, _, _, E', _, hlt⟩ :=
    hmax (1 / 2) (by norm_num) (by norm_num) 1 one_pos 2 (by norm_num)
  have hset_eq : {x : X' | ∃ N ∈ Finset.Icc 1 P,
      1 - (1 / 2 : ℝ) ≤ flowSubseqAverage 0 (E'.indicator 1) N x} = E' := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨N, hN, hx⟩ ↦ ?_, fun hxE ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hP.le⟩,
      by rw [flowSubseqAverage_zero_seq _ le_rfl]; simp [hxE]⟩⟩
    rw [flowSubseqAverage_zero_seq _ (Finset.mem_Icc.mp hN).1] at hx
    by_contra hxE; simp [hxE] at hx; linarith
  rw [hset_eq] at hlt
  exact hlt.not_ge (le_mul_of_one_le_left bot_le (by norm_num))

/-- **Sharpness witness**: for the constant-zero sequence `0 : ℕ → ℝ`, the weak-type `(1, 1)`
maximal inequality fails on the `[Nontrivial]` aperiodic flow `UnitAddTorus (Fin 2)` whenever
`C < 1`. -/
theorem not_conze_maximal_const_lt_one {C : ℝ} (hC : C < 1) :
    ¬ (∀ {X : Type} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
      (μ : Measure X) [IsProbabilityMeasure μ] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X]
      [VAddInvariantMeasure ℝ X μ],
      μ {x : X | ∃ a b : ℝ, a ≠ b ∧ a +ᵥ x = b +ᵥ x} = 0 →
      ∀ (f : X → ℝ), Integrable f μ → ∀ γ : ℝ, 0 < γ →
        μ {x : X | (γ : EReal) ≤
            ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage 0 f N.1 x : EReal)} ≤
          (ENNReal.ofReal C / ENNReal.ofReal γ) * ENNReal.ofReal (∫ x, |f x| ∂μ)) := by
  intro hmax
  have := irrationalTorusFlow_vaddInvariant
  have hbound := hmax irrationalTorusFlowMeasure irrationalTorusFlow_aperiodic
    (fun _ ↦ 1) (integrable_const 1) 1 one_pos
  rw [show {x : IrrationalTorusFlow | ((1 : ℝ) : EReal) ≤
      ⨆ N : {N : ℕ // 1 ≤ N}, (flowSubseqAverage 0 (fun _ ↦ (1 : ℝ)) N.1 x : EReal)} =
      Set.univ from
    Set.eq_univ_iff_forall.mpr fun x ↦
      le_of_eq_of_le (by rw [flowSubseqAverage_zero_seq _ le_rfl])
        (le_iSup (fun N : {N : ℕ // 1 ≤ N} ↦
          (flowSubseqAverage 0 (fun _ ↦ (1 : ℝ)) N.1 x : EReal)) ⟨1, le_rfl⟩),
    measure_univ] at hbound
  simp only [abs_one, integral_const, smul_eq_mul, mul_one, ENNReal.ofReal_one, div_one,
    measureReal_def, measure_univ, ENNReal.toReal_one] at hbound
  exact (ENNReal.ofReal_lt_one.mpr hC).not_ge (by simpa using hbound)

end Witnesses

end PaperLib.Dynamics
