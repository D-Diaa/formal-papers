/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FlatGradientShell
public import PaperLib.Analysis.Sobolev.ShellDrift
public import PaperLib.Analysis.Sobolev.SignReduction

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Multi-Shell Center-Drift Summation and Good-Radius Grid

Right-continuity at `0` of `normalizedFlatGradientRatio`, layer-cake symmetric-difference bounds on
`[tMax, ∞)` and `(0, tMax)`, one-dimensional good-radius grid and gap lemma, and Cauchy–Schwarz
multi-shell center-drift summation (`\label{lem:msd-adjacent-drift}`).

## Main results

* `PaperLib.Analysis.Sobolev.tendsto_normalizedFlatGradientRatio_atTop_zero`
* `PaperLib.Analysis.Sobolev.setIntegral_symmDiff_Ici_le`
* `PaperLib.Analysis.Sobolev.setIntegral_symmDiff_Ioo_le_of_center_drift`
* `PaperLib.Analysis.Sobolev.one_dim_good_grid_and_gaps`
* `PaperLib.Analysis.Sobolev.sum_adjacent_shell_drift_le`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization
  PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise symmDiff

/-! ### 1. Right-Continuity of `normalizedFlatGradientRatio` and Finite Cauchy–Schwarz -/

private lemma schwarzSymm_eq_canonical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {f₂ : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₂ : (1 : ℝ≥0∞) < 2} {q₂ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar : uStar = @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f₂ hΩ₂ p₂ q₂ u) :
    ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar := by
  intro hΩ₁ f₁ p₁ q₁
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f₁ f₂, Subsingleton.elim p₁ p₂,
    Subsingleton.elim q₁ q₂, huStar]

private lemma exists_measurable_ae_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ∃ v_mk : EuclideanSpace ℝ (Fin n) → ℝ, Measurable v_mk ∧
      W1p.value (u : W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v_mk := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm := (Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω 2))).aemeasurable
  exact ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk⟩

private lemma exists_measurable_ae_grad_norm_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ∃ G_mk : EuclideanSpace ℝ (Fin n) → ℝ, Measurable G_mk ∧
      (fun x ↦ ‖W1p.gradient (u : W1p volume Ω 2) x‖)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] G_mk := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm := (Lp.aestronglyMeasurable (W1p.gradient (u : W1p volume Ω 2))).norm.aemeasurable
  exact ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk⟩

private lemma sub_eq_deficit_mul {a b d : ℝ} (hb : b ≠ 0) (hd : d = a / b - 1) : a - b = d * b := by
  rw [hd]; field_simp [hb]

private lemma distributionFun_zero_eq_support {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω 2)) 0 =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} := by
  rw [distributionFun_restrict_eq]; congr 1; ext x; simp only [mem_sep_iff, abs_pos]

/-- Right-continuity at `0` of `normalizedFlatGradientRatio` along any antitone nonnegative
sequence converging to `0`. -/
theorem tendsto_normalizedFlatGradientRatio_atTop_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    {δSeq : ℕ → ℝ} (hanti : Antitone δSeq) (hnn : ∀ k, 0 ≤ δSeq k)
    (hlim : Tendsto δSeq atTop (𝓝 0)) :
    Tendsto (fun k ↦ normalizedFlatGradientRatio hΩ u (δSeq k)) atTop
      (𝓝 (normalizedFlatGradientRatio hΩ u 0)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
    volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl; clear_value uStar
  let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
  let σ := Real.sqrt ((∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / m₀)
  let M_sup := essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
    (volume.restrict (Ω : Set E))
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  obtain ⟨g_mk, hg_m, hg_ae⟩ := exists_measurable_ae_w1p0 uStar
  obtain ⟨G_mk, hG_m, hG_ae⟩ := exists_measurable_ae_grad_norm_w1p0 uStar
  let S_mk : ℝ → Set E := fun δ ↦
    {x ∈ (Ωs : Set E) | G_mk x ≤ δ * σ ∧ 0 < g_mk x ∧ ENNReal.ofReal (g_mk x) < M_sup}
  have hm_Smk : ∀ δ : ℝ, MeasurableSet (S_mk δ) := fun δ ↦
    Ωs.isOpen.measurableSet.inter ((measurableSet_le hG_m measurable_const).inter
      ((measurableSet_lt measurable_const hg_m).inter
        (measurableSet_lt hg_m.ennreal_ofReal measurable_const)))
  have hratio_eq : ∀ δ : ℝ, normalizedFlatGradientRatio hΩ u δ = volume.real (S_mk δ) / m₀ :=
    fun δ ↦ by
      rw [normalizedFlatGradientRatio_def]; dsimp only; rw [huStar_eq]; congr 1
      refine measureReal_congr ?_
      have hg_all := (ae_restrict_iff' Ωs.isOpen.measurableSet).1 hg_ae
      have hG_all := (ae_restrict_iff' Ωs.isOpen.measurableSet).1 hG_ae
      refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
        filter_upwards [hg_all, hG_all] with x hx1 hx2 hm
      · rcases hm with ⟨⟨hxΩ, h1, h2, h3⟩, hnot⟩
        rw [hx2 hxΩ] at h1; rw [hx1 hxΩ] at h2 h3; exact hnot ⟨hxΩ, h1, h2, h3⟩
      · rcases hm with ⟨⟨hxΩ, h1, h2, h3⟩, hnot⟩
        rw [← hx2 hxΩ] at h1; rw [← hx1 hxΩ] at h2 h3; exact hnot ⟨hxΩ, h1, h2, h3⟩
  simp_rw [hratio_eq]
  have hS_anti : Antitone (fun k : ℕ ↦ S_mk (δSeq k)) := fun _ _ hij _ hx ↦
    ⟨hx.1, hx.2.1.trans (mul_le_mul_of_nonneg_right (hanti hij) hσ_nn), hx.2.2⟩
  have hiInter : (⋂ k : ℕ, S_mk (δSeq k)) = S_mk 0 := by
    ext x; simp only [mem_iInter, S_mk, mem_sep_iff]
    refine ⟨fun hx ↦ ⟨(hx 0).1, le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [zero_mul] using hlim.mul_const σ)
      (Eventually.of_forall fun k ↦ (hx k).2.1), (hx 0).2.2⟩, fun hx k ↦
      ⟨hx.1, hx.2.1.trans (by rw [zero_mul]; exact mul_nonneg (hnn k) hσ_nn), hx.2.2⟩⟩
  have hfin_k : ∀ δ : ℝ, volume (S_mk δ) ≠ ∞ := fun _ ↦
    ((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne
  have hvol_lim : Tendsto (fun k : ℕ ↦ volume (S_mk (δSeq k))) atTop (𝓝 (volume (S_mk 0))) := by
    rw [← hiInter]; exact tendsto_measure_iInter_atTop
      (fun k ↦ (hm_Smk (δSeq k)).nullMeasurableSet) hS_anti ⟨0, hfin_k (δSeq 0)⟩
  have hreal_lim : Tendsto (fun k : ℕ ↦ volume.real (S_mk (δSeq k))) atTop
      (𝓝 (volume.real (S_mk 0))) := by
    simp only [measureReal_def]; exact (ENNReal.tendsto_toReal (hfin_k 0)).comp hvol_lim
  exact hreal_lim.div_const m₀

private lemma finset_sum_sqrt_mul_sqrt_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) ≤
      Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  have hLHS_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (b i))
  have ha_eq : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
  have hb_eq : ∑ i ∈ s, Real.sqrt (b i) ^ 2 = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hb i hi)
  rw [ha_eq, hb_eq] at hcs
  rw [← Real.sqrt_sq hLHS_nn, ← Real.sqrt_mul (Finset.sum_nonneg ha)]
  exact Real.sqrt_le_sqrt hcs

/-! ### 2. Layer-Cake Upper-Tail and Main-Shell Symmetric-Difference Estimates -/

private lemma setIntegral_distributionFun_Ici_eq_posPartAbove {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    IntegrableOn μu (Ici t₀) volume ∧
      ∫ t in Ici t₀, μu t =
        ∫ x in (Ωs : Set E), max (W1p.value (uStar : W1p volume Ωs 2) x - t₀) 0 := by
  intro E Ωs uStar μu
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl; clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ωs : Set E)) :=
    isFiniteMeasure_restrict.2 hΩs_bdd.measure_lt_top.ne
  let ν : Measure E := volume.restrict (Ωs : Set E)
  let f : E → ℝ := fun x ↦ max (W1p.value (uStar : W1p volume Ωs 2) x - t₀) 0
  have hf_int : Integrable f ν :=
    (((Lp.memLp (W1p.value (uStar : W1p volume Ωs 2))).integrable one_le_two).sub
      (integrable_const t₀)).sup (integrable_const 0)
  have hlay := Measure.lintegral_enorm_sub_eq_lintegral_measure_symmDiff_setOf_lt ν
    hf_int.aestronglyMeasurable.aemeasurable
    (aemeasurable_const : AEMeasurable (fun _ : E ↦ (0 : ℝ)) ν)
  have hIio0 : ∀ s < (0 : ℝ), ν ({x : E | s < f x} ∆ {x : E | s < (0 : ℝ)}) = 0 := fun s hs ↦ by
    have h1 : {x : E | s < f x} = univ := eq_univ_of_forall fun _ ↦ hs.trans_le (le_max_right _ _)
    have h2 : {x : E | s < (0 : ℝ)} = univ := eq_univ_of_forall fun _ ↦ hs
    simp [h1, h2]
  have hcompl0 : ∫⁻ s in (Ioi (0 : ℝ))ᶜ, ν ({x : E | s < f x} ∆ {x : E | s < (0 : ℝ)}) = 0 := by
    rw [compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm]
    exact setLIntegral_eq_zero measurableSet_Iio hIio0
  have hsplit_s : ∫⁻ s : ℝ, ν ({x : E | s < f x} ∆ {x : E | s < (0 : ℝ)}) =
      ∫⁻ s in Ioi (0 : ℝ), ν ({x : E | s < f x} ∆ {x : E | s < (0 : ℝ)}) := by
    rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl0, add_zero]
  have hnn_uS : 0 ≤ᵐ[ν] W1p.value (uStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
  have hIoi_eq : ∀ s > (0 : ℝ),
      ν ({x : E | s < f x} ∆ {x : E | s < (0 : ℝ)}) = ENNReal.ofReal (μu (s + t₀)) := fun s hs ↦ by
    have hem : {x : E | s < (0 : ℝ)} = ∅ := eq_empty_of_forall_notMem fun _ h ↦ hs.not_gt h
    have hset : {x : E | s < f x} =
        {x : E | s + t₀ < W1p.value (uStar : W1p volume Ωs 2) x} := by
      ext x; change (s < max (W1p.value (uStar : W1p volume Ωs 2) x - t₀) 0) ↔
        s + t₀ < W1p.value (uStar : W1p volume Ωs 2) x
      exact ⟨fun h ↦ by
          rcases le_or_gt (W1p.value (uStar : W1p volume Ωs 2) x - t₀) 0 with hle | hgt
          · linarith [max_eq_right hle ▸ h]
          · linarith [max_eq_left hgt.le ▸ h],
        fun h ↦ lt_max_of_lt_left (by linarith)⟩
    have hμ_eq : μu (s + t₀) =
        volume.real {x ∈ (Ωs : Set E) | s + t₀ < W1p.value (uStar : W1p volume Ωs 2) x} := by
      have h := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u
        (by linarith : 0 ≤ s + t₀)
      rw [huStar_eq] at h; dsimp only [μu]
      rw [← h, distributionFun_restrict_eq_of_nonneg hnn_uS (s + t₀)]
    have hfin : volume {x ∈ (Ωs : Set E) |
        s + t₀ < W1p.value (uStar : W1p volume Ωs 2) x} ≠ ∞ :=
      ((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne
    have hsd_em : {x : E | s < f x} ∆ (∅ : Set E) = {x : E | s < f x} := by
      ext x; simp [Set.mem_symmDiff]
    rw [hem, hsd_em, hset, hμ_eq, measureReal_def, ENNReal.ofReal_toReal hfin,
      Measure.restrict_apply' Ωs.isOpen.measurableSet]
    congr 1; ext x; exact and_comm
  have hμ_anti : Antitone μu :=
    antitone_distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
  have hμ_nn : ∀ t, 0 ≤ μu t := fun t ↦
    distributionFun_nonneg (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2)) t
  have hshift : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (μu (s + t₀)) =
      ∫⁻ t in Ici t₀, ENNReal.ofReal (μu t) := by
    let g_enn : ℝ → ℝ≥0∞ := (Ioi t₀).indicator fun t ↦ ENNReal.ofReal (μu t)
    have hcomp := (measurePreserving_add_right volume t₀).lintegral_comp_emb
      (Homeomorph.addRight t₀).measurableEmbedding g_enn
    have hind_eq : (fun s : ℝ ↦ g_enn (s + t₀)) =
        (Ioi (0 : ℝ)).indicator fun s ↦ ENNReal.ofReal (μu (s + t₀)) := by
      ext s; dsimp only [g_enn]; by_cases hs : 0 < s
      · rw [indicator_of_mem (by linarith : t₀ < s + t₀), indicator_of_mem hs]
      · rw [indicator_of_notMem (by linarith : ¬ t₀ < s + t₀), indicator_of_notMem hs]
    rw [hind_eq, lintegral_indicator measurableSet_Ioi] at hcomp; dsimp only [g_enn] at hcomp
    rwa [lintegral_indicator measurableSet_Ioi,
      setLIntegral_congr (Ioi_ae_eq_Ici (a := t₀))] at hcomp
  have hlint_eq : ∫⁻ x : E, ‖f x - 0‖ₑ ∂ν = ∫⁻ t in Ici t₀, ENNReal.ofReal (μu t) :=
    hlay.trans (hsplit_s.trans ((setLIntegral_congr_fun measurableSet_Ioi hIoi_eq).trans hshift))
  have hfin_rhs : (∫⁻ t in Ici t₀, ENNReal.ofReal (μu t)) ≠ ∞ := by
    rw [← hlint_eq]; exact (hf_int.sub (integrable_const 0)).hasFiniteIntegral.ne
  have hμ_int : IntegrableOn μu (Ici t₀) volume :=
    ⟨hμ_anti.measurable.aestronglyMeasurable.restrict, lt_of_eq_of_lt
      (lintegral_congr fun t ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hμ_nn t)])
      hfin_rhs.lt_top⟩
  refine ⟨hμ_int, ?_⟩
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ le_max_right _ _
  change ∫ t in Ici t₀, μu t = ∫ x, f x ∂ν
  rw [← ENNReal.toReal_ofReal (integral_nonneg hμ_nn),
    ← ENNReal.toReal_ofReal (integral_nonneg hf_nn),
    ofReal_integral_eq_lintegral_ofReal hμ_int (.of_forall hμ_nn),
    ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn), ← hlint_eq]
  congr 1; exact lintegral_congr fun x ↦ by
    rw [sub_zero, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)]

/-- Upper-tail `[tMax, ∞)` symmetric-difference layer-cake bound. -/
theorem setIntegral_symmDiff_Ici_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (c₀ : EuclideanSpace ℝ (Fin n)) {tMax : ℝ} (htMax : 0 < tMax) :
    let E := EuclideanSpace ℝ (Fin n)
    let ωₙ := volume.real (ball (0 : E) 1)
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    ∫ t in Ici tMax, volume.real
        ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) ≤
      2 * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * (μu tMax) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) := by
  intro E ωₙ μu Ωs uStar
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl; clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hsd_int := (integral_abs_indicator_sub_schwarzSymmetrization_eq hn hΩ u c₀).1.mono_set
    (show Ici tMax ⊆ Ioi 0 from fun _ ht ↦ htMax.trans_le ht)
  obtain ⟨hμ_int, hμ_eq⟩ := setIntegral_distributionFun_Ici_eq_posPartAbove hΩ u htMax.le
  rw [huStar_eq] at hμ_eq
  have hμ_nn : ∀ t, 0 ≤ μu t := fun t ↦
    distributionFun_nonneg (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2)) t
  have hpt : ∀ t ∈ Ici tMax, volume.real ({x ∈ (Ω : Set E) |
      t < |W1p.value (u : W1p volume Ω 2) x|} ∆ ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) ≤
      2 * μu t := fun t _ ↦ by
    let Ut := {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
    let Bt := ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹)
    have hfin_U : volume Ut ≠ ∞ := ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
    have hfin_UB : volume (Ut ∪ Bt) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨hfin_U, measure_ball_lt_top.ne⟩) (measure_union_le _ _)
    have h1 := (measureReal_mono symmDiff_subset_union hfin_UB).trans (measureReal_union_le Ut Bt)
    have hU_vol : volume.real Ut = μu t := (distributionFun_restrict_eq _ _).symm
    have hρ_nn : 0 ≤ (μu t / ωₙ) ^ (n : ℝ)⁻¹ :=
      Real.rpow_nonneg (div_nonneg (hμ_nn t) hω_pos.le) _
    have hB_vol : volume.real Bt = μu t := by
      rw [measureReal_ball_eq_pow_mul hn1 c₀ hρ_nn]
      rcases eq_or_lt_of_le (hμ_nn t) with h0 | hpos
      · rw [← h0, zero_div, Real.zero_rpow (inv_ne_zero hn_pos.ne'), zero_pow (by omega), zero_mul]
      · rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (div_pos hpos hω_pos).le,
          inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hω_pos.ne']
    linarith only [h1, hU_vol, hB_vol]
  have htail := setIntegral_posPartAbove_schwarzSymmetrization_le hn hΩ u htMax.le
  dsimp only [Ωs, ωₙ, μu] at htail; rw [huStar_eq] at htail
  calc ∫ t in Ici tMax, volume.real ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹))
      ≤ ∫ t in Ici tMax, 2 * μu t :=
        setIntegral_mono_on hsd_int (hμ_int.const_mul 2) measurableSet_Ici hpt
    _ = 2 * ∫ x in (Ωs : Set E), max (W1p.value (uStar : W1p volume Ωs 2) x - tMax) 0 := by
        rw [integral_const_mul, hμ_eq]
    _ ≤ 2 * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * (μu tMax) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left htail zero_le_two
    _ = _ := by ring

private lemma symmDiff_level_le_of_center_drift {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hfin_U : volume U ≠ ∞)
    (c₀ : EuclideanSpace ℝ (Fin n)) {m₀ μt β D_drift : ℝ}
    (hU_vol : volume.real U = μt) (hμ_pos : 0 < μt) (hμ_le : μt ≤ m₀) (hβ : 0 < β)
    (hD_nn : 0 ≤ D_drift)
    (hρ_lt : (μt / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹ <
      (m₀ / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)
    (hdrift_U : fraenkelAsymmetry volume U ≤ β → ∀ x : EuclideanSpace ℝ (Fin n),
      volume.real (U ∆ ball x
        ((μt / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)) ≤
        2 * β * μt → ‖x - c₀‖ ≤ D_drift) :
    let E := EuclideanSpace ℝ (Fin n)
    let ωₙ := volume.real (ball (0 : E) 1)
    let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
    volume.real (U ∆ ball c₀ ((μt / ωₙ) ^ (n : ℝ)⁻¹)) ≤
      (2 * β * m₀ + 2 * (n : ℝ) * ωₙ * R₀ ^ (n - 1) * D_drift) +
        (2 / β) * (fraenkelAsymmetry volume U * μt) := by
  intro E ωₙ R₀
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  let ρt := (μt / ωₙ) ^ (n : ℝ)⁻¹
  have hρ_pos : 0 < ρt := Real.rpow_pos_of_pos (div_pos hμ_pos hω_pos) _
  have hR₀_pos : 0 < R₀ := hρ_pos.trans hρ_lt
  have hU_ne0 : volume U ≠ 0 := fun hz ↦ hμ_pos.ne'
    (by rw [← hU_vol, measureReal_def, hz, ENNReal.toReal_zero])
  rcases le_or_gt (fraenkelAsymmetry volume U) β with hα_le | hα_gt
  · obtain ⟨xt, hxt⟩ := exists_ball_near_fraenkelAsymmetry hU_ne0 hfin_U hβ
    have hsym_rad : symmetrizedRadius volume U = ρt := by
      rw [symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (by omega), hU_vol]
    rw [hsym_rad, hU_vol] at hxt
    have hxt2 : volume.real (U ∆ ball xt ρt) ≤ 2 * β * μt :=
      hxt.trans (mul_le_mul_of_nonneg_right (by linarith) hμ_pos.le)
    have hdx : ‖xt - c₀‖ ≤ D_drift := hdrift_U hα_le xt hxt2
    have htri_sub : U ∆ ball c₀ ρt ⊆ (U ∆ ball xt ρt) ∪ (ball xt ρt ∆ ball c₀ ρt) := by
      intro z hz; simp only [Set.mem_union, Set.mem_symmDiff] at hz ⊢; tauto
    have hfin1 : volume (U ∆ ball xt ρt) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨hfin_U, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
    have hfin2 : volume (ball xt ρt ∆ ball c₀ ρt) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
    have hsd1 := (measureReal_mono htri_sub
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) (measure_union_le _ _))).trans
      (measureReal_union_le _ _)
    have hsd_ball := (measureReal_symmDiff_ball_le hn1 xt c₀ hρ_pos.le).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_lt.le _)
        (by positivity)) hdx (norm_nonneg _) (by positivity))
    have hnn_2 : 0 ≤ (2 / β) * (fraenkelAsymmetry volume U * μt) :=
      mul_nonneg (by positivity) (mul_nonneg (fraenkelAsymmetry_nonneg _ _) hμ_pos.le)
    linarith only [hsd1, hxt2, hsd_ball, hnn_2,
      mul_le_mul_of_nonneg_left hμ_le (by positivity : 0 ≤ 2 * β)]
  · have hfin_UB : volume (U ∪ ball c₀ ρt) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨hfin_U, measure_ball_lt_top.ne⟩) (measure_union_le _ _)
    have h1 := (measureReal_mono symmDiff_subset_union hfin_UB).trans
      (measureReal_union_le U (ball c₀ ρt))
    have hB_vol : volume.real (ball c₀ ρt) = μt := by
      rw [measureReal_ball_eq_pow_mul hn1 c₀ hρ_pos.le]; dsimp only [ρt]
      rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (div_pos hμ_pos hω_pos).le,
        inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hω_pos.ne']
    have h2μ : 2 * μt ≤ (2 / β) * (fraenkelAsymmetry volume U * μt) := by
      have hm := mul_le_mul_of_nonneg_right ((one_le_div hβ).2 hα_gt.le)
        (mul_nonneg zero_le_two hμ_pos.le)
      calc 2 * μt = 1 * (2 * μt) := (one_mul _).symm
        _ ≤ (fraenkelAsymmetry volume U / β) * (2 * μt) := hm
        _ = (2 / β) * (fraenkelAsymmetry volume U * μt) := by ring
    have hm₀_pos : 0 < m₀ := hμ_pos.trans_le hμ_le
    have hK_nn : 0 ≤ 2 * β * m₀ + 2 * (n : ℝ) * ωₙ * R₀ ^ (n - 1) * D_drift := by positivity
    linarith only [h1, hU_vol, hB_vol, h2μ, hK_nn]

/-- Main-shell `(0, tMax)` symmetric-difference bound under uniform center-drift control `D_drift`
on `2 * β`-near-optimal balls at levels with `α(t) ≤ β`. -/
theorem setIntegral_symmDiff_Ioo_le_of_center_drift {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    (c₀ : EuclideanSpace ℝ (Fin n)) {tMax β D_drift : ℝ}
    (htMax : 0 < tMax) (hβ : 0 < β) (hD_nn : 0 ≤ D_drift)
    (hρ_on_Ioo : ∀ t ∈ Ioo 0 tMax,
      0 < distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t ∧
      (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω 2)) t /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹ <
        (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            W1p.value (u : W1p volume Ω 2) x ≠ 0} /
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)
    (hdrift : ∀ t ∈ Ioo 0 tMax, fraenkelAsymmetry volume
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < |W1p.value (u : W1p volume Ω 2) x|} ≤ β →
      ∀ x : EuclideanSpace ℝ (Fin n),
        volume.real ({y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            t < |W1p.value (u : W1p volume Ω 2) y|} ∆
          ball x ((distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
              (W1p.value (u : W1p volume Ω 2)) t /
            volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)) ≤
          2 * β * distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (W1p.value (u : W1p volume Ω 2)) t → ‖x - c₀‖ ≤ D_drift) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    ∫ t in Ioo 0 tMax, volume.real ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) ≤
      (2 * β * m₀ + 2 * (n : ℝ) * ωₙ * R₀ ^ (n - 1) * D_drift) * tMax +
        (2 / β) * asymmetryIntegralConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) *
          Real.sqrt (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) := by
  intro E m₀ ωₙ R₀ μu Ωs uStar
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hE_orig := hE; rw [huStar_eq] at hE; clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  let α : ℝ → ℝ := fun t ↦
    fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
  let K_low : ℝ := 2 * β * m₀ + 2 * (n : ℝ) * ωₙ * R₀ ^ (n - 1) * D_drift
  have hIoo_sub_Ioi : Ioo 0 tMax ⊆ Ioi (0 : ℝ) := Ioo_subset_Ioi_self
  have hsd_int :=
    (integral_abs_indicator_sub_schwarzSymmetrization_eq hn hΩ u c₀).1.mono_set hIoo_sub_Ioi
  obtain ⟨hαμ_int, hαμ_le⟩ :=
    setIntegral_fraenkelAsymmetry_mul_distributionFun_le hn hΩ u hsupp hE_orig
  rw [huStar_eq] at hαμ_le
  have hμ0 : μu 0 = m₀ := distributionFun_zero_eq_support u
  have hμ_le : ∀ t ∈ Ioo 0 tMax, μu t ≤ m₀ := fun t ht ↦
    hμ0 ▸ antitone_distributionFun (volume.restrict (Ω : Set E))
      (W1p.value (u : W1p volume Ω 2)) ht.1.le
  have hpt : ∀ t ∈ Ioo 0 tMax, volume.real ({x ∈ (Ω : Set E) |
      t < |W1p.value (u : W1p volume Ω 2) x|} ∆ ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) ≤
      K_low + (2 / β) * (α t * μu t) := fun t ht ↦
    symmDiff_level_le_of_center_drift hn
      (((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne) c₀
      (distributionFun_restrict_eq _ _).symm (hρ_on_Ioo t ht).1 (hμ_le t ht)
      hβ hD_nn (hρ_on_Ioo t ht).2 (hdrift t ht)
  have hc_int : Integrable (fun _ : ℝ ↦ K_low) (volume.restrict (Ioo 0 tMax)) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hv_int : Integrable (fun t : ℝ ↦ (2 / β) * (α t * μu t)) (volume.restrict (Ioo 0 tMax)) :=
    (hαμ_int.mono_set hIoo_sub_Ioi).const_mul (2 / β)
  have hdom_int : IntegrableOn (fun t ↦ K_low + (2 / β) * (α t * μu t)) (Ioo 0 tMax) volume :=
    hc_int.add hv_int
  have hint_Ioo_le : ∫ t in Ioo 0 tMax, α t * μu t ≤ ∫ t in Ioi (0 : ℝ), α t * μu t :=
    setIntegral_mono_set hαμ_int (.of_forall fun t ↦ mul_nonneg (fraenkelAsymmetry_nonneg _ _)
      (distributionFun_nonneg (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2)) t))
      (Eventually.of_forall hIoo_sub_Ioi)
  calc ∫ t in Ioo 0 tMax, volume.real ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((μu t / ωₙ) ^ (n : ℝ)⁻¹))
      ≤ ∫ t in Ioo 0 tMax, (K_low + (2 / β) * (α t * μu t)) :=
        setIntegral_mono_on hsd_int hdom_int measurableSet_Ioo hpt
    _ = K_low * tMax + (2 / β) * ∫ t in Ioo 0 tMax, α t * μu t := by
        rw [integral_add hc_int hv_int, setIntegral_const, Real.volume_real_Ioo_of_le htMax.le,
          sub_zero, smul_eq_mul, mul_comm, integral_const_mul]
    _ ≤ K_low * tMax + (2 / β) *
          (asymmetryIntegralConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
            Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) *
            Real.sqrt (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num))) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hint_Ioo_le.trans hαμ_le) (div_nonneg zero_le_two hβ.le))
    _ = _ := by dsimp only [K_low]; ring

/-! ### 3. Disjoint Multi-Shell Coarea Energy Deficit Sum -/

private lemma symm_perimeter_sq_div_integral_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / (-deriv μu t) =
        ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
  intro E Ωs μu Ps
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have h0 := (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩs_bdd uStar
    measurableSet_Ioi subset_rfl).1
  have hnn_uS : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
  have hPs_int : IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) (Ioi 0) volume := by
    refine h0.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    simp only [Ps, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one]
    rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hnn_uS t))]
    congr 2
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      have h := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hs.le
      rwa [huStar_eq] at h)
  have h := setIntegral_norm_gradient_rpow_schwarzSymmetrization_eq_perimeter_div hp1 hp_top hΩ u
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one] at h
  rw [huStar_eq] at h
  refine ⟨hPs_int, (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans h.symm⟩
  congr 2
  exact (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
    have h1 := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hs.le
    rwa [huStar_eq] at h1)).symm

private lemma symm_perimeter_sq_le_grad_on {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA_sub : A ⊆ Ioi 0) :
    ∫ t in A,
        (perimeter volume ⊤ {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
          t < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal ^ 2 /
          (-deriv (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (W1p.value (u : W1p volume Ω 2))) t) ≤
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | |W1p.value (u : W1p volume Ω 2) x| ∈ A},
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
  let Ps : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let Pu : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}).toReal
  have hPu_int : IntegrableOn (fun t ↦ Pu t ^ 2 / (-deriv μu t)) (Ioi 0) volume := by
    simpa only [Pu, μu, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one] using
      (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩ u
        measurableSet_Ioi subset_rfl).1
  obtain ⟨hPs_int, _⟩ := symm_perimeter_sq_div_integral_eq hΩ u uStar huStar_eq
  change IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) _ _ at hPs_int
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_w1p0 u
  have hae : ∀ᵐ t ∂volume.restrict A,
      Ps t ^ 2 / (-deriv μu t) ≤ Pu t ^ 2 / (-deriv μu t) := by
    filter_upwards [ae_restrict_mem hAm,
      ae_restrict_of_ae_restrict_of_subset hA_sub
        (ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ u)] with t ht htop
    have hnm : NullMeasurableSet
        {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} volume :=
      (Ω.isOpen.measurableSet.inter
        (measurableSet_lt measurable_const hv_m.norm)).nullMeasurableSet.congr
        (ae_eq_set_sep_of_ae_eq hv_ae.symm (fun r ↦ t < |r|))
    have hfin : volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ≠ ∞ :=
      ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
    have hfmp := quantitativeIsoperimetricFMP_sq_toReal hn hnm hfin htop.ne
    rw [← distributionFun_restrict_eq] at hfmp
    obtain ⟨_, hPs_val⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u (hA_sub ht).le
    rw [huStar_eq] at hPs_val; change Ps t = _ at hPs_val; rw [← hPs_val] at hfmp
    have h1_le : 1 ≤ 1 + 2 * fraenkelAsymmetry volume
        {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ^ 2 /
          fmpIsoperimetricConst n :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
        (fmpIsoperimetricConst_pos hn).le)
    exact div_le_div_of_nonneg_right ((le_mul_of_one_le_right (sq_nonneg _) h1_le).trans hfmp)
      (neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))
  have hcoarea := setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le hp1 hp_top hΩ u
    hAm hA_sub
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one] at hcoarea
  exact (integral_mono_ae (hPs_int.mono_set hA_sub) (hPu_int.mono_set hA_sub) hae).trans hcoarea

private lemma sum_disjoint_shell_grad_sq_add_compl_le {n : ℕ} {ι : Type*}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2)
    (s : Finset ι) {I : ι → Set ℝ}
    (hIm : ∀ j ∈ s, MeasurableSet (I j)) (hdisj : (s : Set ι).PairwiseDisjoint I) :
    let E := EuclideanSpace ℝ (Fin n)
    (∑ j ∈ s, ∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ I j},
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) +
      (∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ Ioi 0 \ (⋃ j ∈ s, I j)},
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) ≤
    ∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
  intro E; have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let U_s : Set ℝ := ⋃ j ∈ s, I j
  let I_c : Set ℝ := Ioi 0 \ U_s
  have hm_Ic : MeasurableSet I_c := measurableSet_Ioi.diff (s.measurableSet_biUnion hIm)
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_w1p0 u
  have hv_all := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hv_ae
  let S_mk : Set ℝ → Set E := fun A ↦ {x ∈ (Ω : Set E) | |v_mk x| ∈ A}
  have hm_Smk : ∀ {A : Set ℝ}, MeasurableSet A → MeasurableSet (S_mk A) :=
    fun hAm ↦ Ω.isOpen.measurableSet.inter (hv_m.norm hAm)
  have hS_ae : ∀ A : Set ℝ,
      {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ A} =ᵐ[volume] S_mk A := fun A ↦ by
    refine ae_eq_set.2 ⟨?_, ?_⟩ <;> rw [measure_eq_zero_iff_ae_notMem] <;>
      filter_upwards [hv_all] with x hx hm
    · have h2 := hm.1.2; rw [hx hm.1.1] at h2; exact hm.2 ⟨hm.1.1, h2⟩
    · have h2 := hm.1.2; rw [← hx hm.1.1] at h2; exact hm.2 ⟨hm.1.1, h2⟩
  have hgrad_Ω : IntegrableOn (fun x : E ↦ ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2)
      (Ω : Set E) volume := by
    have h0 := (Lp.memLp (W1p.gradient (u : W1p volume Ω 2))).integrable_norm_rpow
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h0; exact h0
  have hdisj_Smk : (s : Set ι).PairwiseDisjoint (fun j ↦ S_mk (I j)) :=
    fun i hi j hj hij ↦ Set.disjoint_left.2 fun x hxi hxj ↦
      Set.disjoint_left.1 (hdisj hi hj hij) hxi.2 hxj.2
  have hunion_Smk : (⋃ j ∈ s, S_mk (I j)) = S_mk U_s := by
    ext x; simp only [mem_iUnion, S_mk, U_s, mem_sep_iff]
    exact ⟨fun ⟨j, hj, hxΩ, hxj⟩ ↦ ⟨hxΩ, j, hj, hxj⟩, fun ⟨hxΩ, j, hj, hxj⟩ ↦ ⟨j, hj, hxΩ, hxj⟩⟩
  have hsum_grad : ∑ j ∈ s, (∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ I j},
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) =
      ∫ x in S_mk U_s, ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ setIntegral_congr_set (hS_ae (I j)),
      ← integral_biUnion_finset s (fun j hj ↦ hm_Smk (hIm j hj)) hdisj_Smk
        (fun j _ ↦ hgrad_Ω.mono_set (sep_subset _ _)), hunion_Smk]
  have hd : Disjoint (S_mk U_s) (S_mk I_c) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2.2 h1.2
  rw [hsum_grad, setIntegral_congr_set (hS_ae I_c), ← setIntegral_union hd (hm_Smk hm_Ic)
    (hgrad_Ω.mono_set (sep_subset _ _)) (hgrad_Ω.mono_set (sep_subset _ _))]
  exact setIntegral_mono_set hgrad_Ω (.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (union_subset (sep_subset _ _) (sep_subset _ _)))

private lemma sum_disjoint_shell_energy_deficit_le {n : ℕ} (hn : 2 ≤ n) {ι : Type*}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    (s : Finset ι) {I : ι → Set ℝ}
    (hIm : ∀ j ∈ s, MeasurableSet (I j)) (hI_sub : ∀ j ∈ s, I j ⊆ Ioi 0)
    (hdisj : (s : Set ι).PairwiseDisjoint I) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    (∀ j ∈ s, 0 ≤ (∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ I j},
          ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) - ∫ t in I j, Ps t ^ 2 / (-deriv μu t)) ∧
      ∑ j ∈ s, ((∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ I j},
          ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) - ∫ t in I j, Ps t ^ 2 / (-deriv μu t)) ≤
      polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) *
        ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
  intro E Ωs uStar μu Ps
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hE_orig := hE; rw [huStar_eq] at hE; clear_value uStar
  obtain ⟨hPs_int, hPs_eq_grad⟩ := symm_perimeter_sq_div_integral_eq hΩ u uStar huStar_eq
  change IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) _ _ at hPs_int
  change ∫ t in Ioi 0, Ps t ^ 2 / (-deriv μu t) =
    ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 at hPs_eq_grad
  refine ⟨fun j hj ↦ sub_nonneg.2
    (symm_perimeter_sq_le_grad_on hn hΩ u uStar huStar_eq (hIm j hj) (hI_sub j hj)), ?_⟩
  let U_s : Set ℝ := ⋃ j ∈ s, I j
  let I_c : Set ℝ := Ioi 0 \ U_s
  have hm_Ic : MeasurableSet I_c := measurableSet_Ioi.diff (s.measurableSet_biUnion hIm)
  have hUs_sub : U_s ⊆ Ioi 0 := iUnion₂_subset hI_sub
  have hsum_Ps : ∑ j ∈ s, ∫ t in I j, Ps t ^ 2 / (-deriv μu t) =
      ∫ t in U_s, Ps t ^ 2 / (-deriv μu t) :=
    (integral_biUnion_finset s hIm hdisj fun j hj ↦ hPs_int.mono_set (hI_sub j hj)).symm
  have hcompl_le := symm_perimeter_sq_le_grad_on hn hΩ u uStar huStar_eq hm_Ic Set.sdiff_subset
  have hgrad_sum_le := sum_disjoint_shell_grad_sq_add_compl_le u s hIm hdisj
  have hPs_total : (∫ t in U_s, Ps t ^ 2 / (-deriv μu t)) +
      (∫ t in I_c, Ps t ^ 2 / (-deriv μu t)) =
      ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
    have hsum := (setIntegral_union disjoint_sdiff_self_right hm_Ic (hPs_int.mono_set hUs_sub)
      (hPs_int.mono_set Set.sdiff_subset)).symm
    rw [Set.union_sdiff_cancel hUs_sub] at hsum; exact hsum.trans hPs_eq_grad
  have hdef := polyaSzegoDeficit_eq_of_pos hΩ u (by norm_num) (by norm_num)
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hE_orig)
  rw [huStar_eq] at hdef; simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hdef
  have hdiff_eq : (∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
      (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) =
      polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) *
        ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 :=
    sub_eq_deficit_mul hE.ne' hdef
  rw [Finset.sum_sub_distrib, hsum_Ps]
  linarith only [hgrad_sum_le, hcompl_le, hPs_total, hdiff_eq]

/-! ### 4. One-Dimensional Good-Radius Grid and Multi-Shell Drift Assembly -/

/-- One-dimensional good-radius grid and gap bound on `(R₁, R₀)` when
`volume.real B_bad < R₀ - R₁`. -/
theorem one_dim_good_grid_and_gaps {R₁ R₀ ℓ : ℝ} {M : ℕ}
    (_hR₁₂ : R₁ < R₀) (hℓ_pos : 0 < ℓ) (_hM_pos : 1 ≤ M) (hspan : R₀ - R₁ = (M : ℝ) * ℓ)
    {B_bad : Set ℝ} (_hm_B : MeasurableSet B_bad) (hB_sub : B_bad ⊆ Ioo R₁ R₀)
    (hB_lt : volume.real B_bad < R₀ - R₁) :
    ∃ (K : ℕ) (_hk : 1 ≤ K) (_hkM : K ≤ M) (mAnchor : Fin K → Fin M) (rAnchor : Fin K → ℝ),
      StrictMono mAnchor ∧ StrictMono rAnchor ∧ (∀ j : Fin K, rAnchor j ∈ Ioo R₁ R₀ \ B_bad) ∧
      (∀ j : Fin (K - 1),
        (mAnchor ⟨j.val + 1, by omega⟩).val = (mAnchor ⟨j.val, by omega⟩).val + 1 →
        rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩ ≤ 2 * ℓ) ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin (K - 1) ↦
          (mAnchor ⟨j.val + 1, by omega⟩).val ≠ (mAnchor ⟨j.val, by omega⟩).val + 1),
        (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩) ≤ 3 * volume.real B_bad) ∧
      (∀ r ∈ Ioo R₁ R₀, ∃ j : Fin K, |r - rAnchor j| ≤ volume.real B_bad + 2 * ℓ) := by
  classical
  let J : Fin M → Set ℝ := fun m ↦ Ioo (R₁ + (m.val : ℝ) * ℓ) (R₁ + ((m.val : ℝ) + 1) * ℓ)
  have hJ_sub : ∀ m : Fin M, J m ⊆ Ioo R₁ R₀ := fun m x hx ↦ by
    have hm_le : (m.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.isLt
    have hm0 : 0 ≤ (m.val : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg (α := ℝ) m.val) hℓ_pos.le
    have hm1 : ((m.val : ℝ) + 1) * ℓ ≤ (M : ℝ) * ℓ := mul_le_mul_of_nonneg_right hm_le hℓ_pos.le
    exact ⟨by linarith only [hx.1, hm0], by linarith only [hx.2, hm1, hspan]⟩
  have hJ_disj : Pairwise fun m₁ m₂ : Fin M ↦ Disjoint (J m₁) (J m₂) := fun m₁ m₂ hne ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (m₁.val : ℝ) + 1 ≤ (m₂.val : ℝ) := by exact_mod_cast hlt
      exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        linarith only [hx1.2, hx2.1, mul_le_mul_of_nonneg_right hle hℓ_pos.le]
    · have hle : (m₂.val : ℝ) + 1 ≤ (m₁.val : ℝ) := by exact_mod_cast hgt
      exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        linarith only [hx2.2, hx1.1, mul_le_mul_of_nonneg_right hle hℓ_pos.le]
  have hJ_vol : ∀ m : Fin M, volume.real (J m) = ℓ := fun m ↦ by
    rw [Real.volume_real_Ioo_of_le (by linarith only [hℓ_pos])]; ring
  have hB_fin : volume B_bad ≠ ∞ := ((measure_mono hB_sub).trans_lt measure_Ioo_lt_top).ne
  have hcard_bad : ∀ S : Finset (Fin M), (∀ m ∈ S, J m ⊆ B_bad) →
      (S.card : ℝ) * ℓ ≤ volume.real B_bad := fun S hS ↦ by
    have hsum : (S.card : ℝ) * ℓ = ∑ m ∈ S, volume.real (J m) := by
      simp_rw [hJ_vol, Finset.sum_const, nsmul_eq_mul]
    have hunion : ∑ m ∈ S, volume.real (J m) = volume.real (⋃ m ∈ S, J m) := by
      simp only [measureReal_def]
      rw [measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦ hJ_disj hne) (fun _ _ ↦ measurableSet_Ioo),
        ENNReal.toReal_sum (fun _ _ ↦ measure_Ioo_lt_top.ne)]
    rw [hsum, hunion]; exact measureReal_mono (iUnion₂_subset hS) hB_fin
  let G : Finset (Fin M) := Finset.univ.filter fun m : Fin M ↦ (J m \ B_bad).Nonempty
  have hnot_G_sub : ∀ m : Fin M, m ∉ G → J m ⊆ B_bad := fun m hm x hxJ ↦ by
    by_contra hxB; exact hm (Finset.mem_filter.2 ⟨Finset.mem_univ m, ⟨x, hxJ, hxB⟩⟩)
  have hG_ne : G.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hle := hcard_bad Finset.univ fun m _ ↦ hnot_G_sub m (by simp [hem])
    rw [Finset.card_univ, Fintype.card_fin, ← hspan] at hle; exact hB_lt.not_ge hle
  let K := G.card
  have hk : 1 ≤ K := Finset.one_le_card.2 hG_ne
  have hkM : K ≤ M := (Finset.card_le_univ G).trans_eq (Fintype.card_fin M)
  let emb : Fin K ↪o Fin M := G.orderEmbOfFin rfl
  have hemb_mem : ∀ j : Fin K, emb j ∈ G := fun j ↦ G.orderEmbOfFin_mem rfl j
  have hemb_surj : ∀ m ∈ G, ∃ j : Fin K, emb j = m := by
    let f_sub : Fin K → {m // m ∈ G} := fun j ↦ ⟨emb j, hemb_mem j⟩
    have hbij := (Fintype.bijective_iff_injective_and_card f_sub).2
      ⟨fun i j hij ↦ emb.injective (congrArg Subtype.val hij), by simp [Fintype.card_coe, K]⟩
    intro m hm; obtain ⟨j, hj⟩ := hbij.2 ⟨m, hm⟩; exact ⟨j, congrArg Subtype.val hj⟩
  let rAnchor : Fin K → ℝ := fun j ↦ ((Finset.mem_filter.1 (hemb_mem j)).2).some
  have hr_mem : ∀ j : Fin K, rAnchor j ∈ J (emb j) \ B_bad := fun j ↦
    ((Finset.mem_filter.1 (hemb_mem j)).2).choose_spec
  have hr_strict : StrictMono rAnchor := fun i j hij ↦ by
    have hle : ((emb i).val : ℝ) + 1 ≤ ((emb j).val : ℝ) := by exact_mod_cast (emb.strictMono hij)
    have hi := (hr_mem i).1; have hj := (hr_mem j).1
    dsimp only [J] at hi hj; rw [mem_Ioo] at hi hj
    linarith only [hi.2, hj.1, mul_le_mul_of_nonneg_right hle hℓ_pos.le]
  have hadj_step : ∀ j : Fin (K - 1),
      (emb ⟨j.val + 1, by omega⟩).val = (emb ⟨j.val, by omega⟩).val + 1 →
        rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩ ≤ 2 * ℓ := fun j heq ↦ by
    have h0 := (hr_mem ⟨j.val, by omega⟩).1; have h1 := (hr_mem ⟨j.val + 1, by omega⟩).1
    have hcast : ((emb ⟨j.val + 1, by omega⟩).val : ℝ) = ((emb ⟨j.val, by omega⟩).val : ℝ) + 1 := by
      exact_mod_cast heq
    dsimp only [J] at h0 h1; rw [mem_Ioo] at h0 h1; rw [hcast] at h1
    have hexp : R₁ + (((emb ⟨j.val, by omega⟩).val : ℝ) + 1 + 1) * ℓ =
        R₁ + ((emb ⟨j.val, by omega⟩).val : ℝ) * ℓ + 2 * ℓ := by ring
    linarith only [h0.1, h1.2, hexp]
  have hbetween_not_G : ∀ (j : Fin (K - 1)) (m : Fin M),
      emb ⟨j.val, by omega⟩ < m → m < emb ⟨j.val + 1, by omega⟩ → m ∉ G :=
    fun j m hm1 hm2 hmG ↦ by
      obtain ⟨q, rfl⟩ := hemb_surj m hmG
      have h1 : j.val < q.val := Fin.lt_def.1 (emb.strictMono.lt_iff_lt.1 hm1)
      have h2 : q.val < j.val + 1 := Fin.lt_def.1 (emb.strictMono.lt_iff_lt.1 hm2)
      omega
  have hgap_card : ∀ (a b : Fin M), a.val < b.val →
      b.val - a.val - 1 ≤ (Finset.univ.filter fun m : Fin M ↦ a < m ∧ m < b).card :=
    fun a b _hab ↦ by
      let d := b.val - a.val - 1
      let g : Fin d → Fin M := fun t ↦ ⟨a.val + 1 + t.val, by omega⟩
      have hginj : Function.Injective g := fun _ _ h ↦ by
        have hv := congrArg Fin.val h; dsimp only [g] at hv; exact Fin.ext (by omega)
      have hgsub : Finset.image g Finset.univ ⊆
          Finset.univ.filter fun m : Fin M ↦ a < m ∧ m < b := fun m hm ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hm
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 (by dsimp [g]; omega),
          Fin.lt_def.2 (by dsimp [g]; omega)⟩
      calc d = (Finset.image g Finset.univ).card := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.card_le_card hgsub
  let Gaps := Finset.univ.filter fun j : Fin (K - 1) ↦
    (emb ⟨j.val + 1, by omega⟩).val ≠ (emb ⟨j.val, by omega⟩).val + 1
  let S_j : Fin (K - 1) → Finset (Fin M) := fun j ↦
    Finset.univ.filter fun m : Fin M ↦
      emb ⟨j.val, by omega⟩ < m ∧ m < emb ⟨j.val + 1, by omega⟩
  have hSj_disj : (Gaps : Set (Fin (K - 1))).PairwiseDisjoint S_j :=
    fun i _ j _ hij ↦ Finset.disjoint_left.2 fun m hmi hmj ↦ by
      have hi := (Finset.mem_filter.1 hmi).2
      have hj := (Finset.mem_filter.1 hmj).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hle : emb ⟨i.val + 1, by omega⟩ ≤ emb ⟨j.val, by omega⟩ :=
          emb.strictMono.monotone (Fin.le_def.2 (by dsimp; omega))
        exact not_lt_of_ge (hle.trans hj.1.le) hi.2
      · have hle : emb ⟨j.val + 1, by omega⟩ ≤ emb ⟨i.val, by omega⟩ :=
          emb.strictMono.monotone (Fin.le_def.2 (by dsimp; omega))
        exact not_lt_of_ge (hle.trans hi.1.le) hj.2
  have hgap_sum : ∑ j ∈ Gaps,
      (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩) ≤
      3 * volume.real B_bad := by
    have hterm : ∀ j ∈ Gaps,
        rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩ ≤
          3 * (((S_j j).card : ℝ) * ℓ) := fun j hj ↦ by
      have hne := (Finset.mem_filter.1 hj).2
      have hlt : (emb ⟨j.val, by omega⟩).val < (emb ⟨j.val + 1, by omega⟩).val :=
        emb.strictMono (Fin.lt_def.2 (by dsimp; omega))
      have hge2 : 1 ≤ (emb ⟨j.val + 1, by omega⟩).val - (emb ⟨j.val, by omega⟩).val - 1 := by omega
      have hc_le := hgap_card (emb ⟨j.val, by omega⟩) (emb ⟨j.val + 1, by omega⟩) hlt
      have h0 := (hr_mem ⟨j.val, by omega⟩).1
      have h1 := (hr_mem ⟨j.val + 1, by omega⟩).1
      dsimp only [J] at h0 h1; rw [mem_Ioo] at h0 h1
      let d_nat := (emb ⟨j.val + 1, by omega⟩).val - (emb ⟨j.val, by omega⟩).val - 1
      have hd_cast : ((emb ⟨j.val + 1, by omega⟩).val : ℝ) + 1 -
          ((emb ⟨j.val, by omega⟩).val : ℝ) = (d_nat : ℝ) + 2 := by
        have hsub : (emb ⟨j.val + 1, by omega⟩).val =
            (emb ⟨j.val, by omega⟩).val + 1 + d_nat := by omega
        rw [hsub]; push_cast; ring
      have hd3 : (d_nat : ℝ) + 2 ≤ 3 * (d_nat : ℝ) := by
        have hd1 : (1 : ℝ) ≤ d_nat := by exact_mod_cast hge2
        linarith only [hd1]
      have hcard_r : (d_nat : ℝ) ≤ (S_j j).card := by exact_mod_cast hc_le
      have hdiff_lt : rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩ ≤
          ((d_nat : ℝ) + 2) * ℓ := by
        have hlin : (R₁ + (((emb ⟨j.val + 1, by omega⟩).val : ℝ) + 1) * ℓ) -
            (R₁ + ((emb ⟨j.val, by omega⟩).val : ℝ) * ℓ) =
            (((emb ⟨j.val + 1, by omega⟩).val : ℝ) + 1 -
              ((emb ⟨j.val, by omega⟩).val : ℝ)) * ℓ := by ring
        rw [hd_cast] at hlin
        linarith only [h0.1, h1.2, hlin]
      exact hdiff_lt.trans ((mul_le_mul_of_nonneg_right
        (hd3.trans (mul_le_mul_of_nonneg_left hcard_r (by norm_num)))
        hℓ_pos.le).trans_eq (by ring))
    calc ∑ j ∈ Gaps, (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩)
        ≤ ∑ j ∈ Gaps, 3 * (((S_j j).card : ℝ) * ℓ) := Finset.sum_le_sum hterm
      _ = 3 * (((Gaps.biUnion S_j).card : ℝ) * ℓ) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.card_biUnion hSj_disj, Nat.cast_sum]
      _ ≤ 3 * volume.real B_bad := by
          refine mul_le_mul_of_nonneg_left (hcard_bad _ fun m hm ↦ ?_) (by norm_num)
          obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.1 hm
          have h2 := (Finset.mem_filter.1 hmj).2
          exact hnot_G_sub m (hbetween_not_G j m h2.1 h2.2)
  refine ⟨K, hk, hkM, emb, rAnchor, emb.strictMono, hr_strict,
    fun j ↦ ⟨hJ_sub (emb j) (hr_mem j).1, (hr_mem j).2⟩, hadj_step, hgap_sum, fun r hr ↦ ?_⟩
  let j_zero : Fin K := ⟨0, by omega⟩
  let j_last : Fin K := ⟨K - 1, by omega⟩
  rcases le_or_gt r (rAnchor j_zero) with hlo | hhi0
  · refine ⟨j_zero, ?_⟩
    let S_lo := Finset.univ.filter fun m : Fin M ↦ m < emb j_zero
    have hS_sub : ∀ m ∈ S_lo, J m ⊆ B_bad := fun m hm ↦ hnot_G_sub m fun hmG ↦ by
      obtain ⟨q, rfl⟩ := hemb_surj m hmG
      exact not_lt_of_ge
        (emb.strictMono.monotone (Fin.le_def.2 (Nat.zero_le q.val) : j_zero ≤ q))
        (Finset.mem_filter.1 hm).2
    let g_lo : Fin (emb j_zero).val → Fin M := fun t ↦ ⟨t.val, by omega⟩
    have hginj : Function.Injective g_lo :=
      fun _ _ h ↦ Fin.ext (by simpa [g_lo] using congrArg Fin.val h)
    have hgsub : Finset.image g_lo Finset.univ ⊆ S_lo := fun m hm ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hm
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 t.isLt⟩
    have hc_lo : (emb j_zero).val ≤ S_lo.card := by
      rw [← Fintype.card_fin (emb j_zero).val, ← Finset.card_univ,
        ← Finset.card_image_of_injective _ hginj]
      exact Finset.card_le_card hgsub
    have hb_lo := hcard_bad S_lo hS_sub
    have hm_r : ((emb j_zero).val : ℝ) ≤ S_lo.card := by exact_mod_cast hc_lo
    have hr0 := (hr_mem j_zero).1; dsimp only [J] at hr0; rw [mem_Ioo] at hr0
    rw [abs_of_nonpos (sub_nonpos.2 hlo)]
    have hexp : R₁ + (((emb j_zero).val : ℝ) + 1) * ℓ = R₁ + ((emb j_zero).val : ℝ) * ℓ + ℓ := by
      ring
    linarith only [hr.1, hr0.2, hexp, hb_lo, hℓ_pos, mul_le_mul_of_nonneg_right hm_r hℓ_pos.le]
  · rcases le_or_gt (rAnchor j_last) r with hhi | hmid
    · refine ⟨j_last, ?_⟩
      let S_hi := Finset.univ.filter fun m : Fin M ↦ emb j_last < m
      have hS_sub : ∀ m ∈ S_hi, J m ⊆ B_bad := fun m hm ↦ hnot_G_sub m fun hmG ↦ by
        obtain ⟨q, rfl⟩ := hemb_surj m hmG
        exact not_lt_of_ge (emb.strictMono.monotone (Fin.le_def.2 (by dsimp [j_last]; omega)))
          (Finset.mem_filter.1 hm).2
      let d_hi := M - 1 - (emb j_last).val
      let g_hi : Fin d_hi → Fin M := fun t ↦ ⟨(emb j_last).val + 1 + t.val, by omega⟩
      have hginj : Function.Injective g_hi := fun _ _ h ↦ by
        have hv := congrArg Fin.val h; dsimp only [g_hi] at hv; exact Fin.ext (by omega)
      have hgsub : Finset.image g_hi Finset.univ ⊆ S_hi := fun m hm ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hm
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 (by dsimp [g_hi]; omega)⟩
      have hc_hi : d_hi ≤ S_hi.card := by
        rw [← Fintype.card_fin d_hi, ← Finset.card_univ, ← Finset.card_image_of_injective _ hginj]
        exact Finset.card_le_card hgsub
      have hb_hi := hcard_bad S_hi hS_sub
      have hm_r : (d_hi : ℝ) ≤ S_hi.card := by exact_mod_cast hc_hi
      have hsum_nat : (emb j_last).val + 1 + d_hi = M := by have := (emb j_last).isLt; omega
      have hsum_r : ((emb j_last).val : ℝ) + 1 + (d_hi : ℝ) = (M : ℝ) := by exact_mod_cast hsum_nat
      have hrL := (hr_mem j_last).1; dsimp only [J] at hrL; rw [mem_Ioo] at hrL
      rw [abs_of_nonneg (sub_nonneg.2 hhi)]
      have hM_mul : (M : ℝ) * ℓ = ((emb j_last).val : ℝ) * ℓ + ℓ + (d_hi : ℝ) * ℓ := by
        rw [← hsum_r]; ring
      linarith only [hr.2, hrL.1, hspan, hM_mul, hb_hi, hℓ_pos,
        mul_le_mul_of_nonneg_right hm_r hℓ_pos.le]
    · let Low := Finset.univ.filter fun j : Fin K ↦ rAnchor j ≤ r
      have hLow_ne : Low.Nonempty := ⟨j_zero, Finset.mem_filter.2 ⟨Finset.mem_univ _, hhi0.le⟩⟩
      let jStar := Low.max' hLow_ne
      have hjS_le : rAnchor jStar ≤ r := (Finset.mem_filter.1 (Low.max'_mem hLow_ne)).2
      have hjS_lt_last : jStar < j_last := lt_of_le_of_ne
        (Fin.le_def.2 (by dsimp [j_last]; omega)) (fun heq ↦ hmid.not_ge (heq ▸ hjS_le))
      have hjS_succ_lt : jStar.val + 1 < K := by dsimp [j_last] at hjS_lt_last; omega
      let jNext : Fin K := ⟨jStar.val + 1, hjS_succ_lt⟩
      have hr_lt_next : r < rAnchor jNext := by
        by_contra hge
        have hle := Low.le_max' jNext (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hge⟩)
        exact (Fin.lt_def.2 (Nat.lt_succ_self jStar.val)).not_ge hle
      refine ⟨jStar, ?_⟩; rw [abs_of_nonneg (sub_nonneg.2 hjS_le)]
      let jStep : Fin (K - 1) := ⟨jStar.val, by omega⟩
      have hlt_emb : (emb jStar).val < (emb jNext).val :=
        emb.strictMono (Fin.lt_def.2 (Nat.lt_succ_self _))
      have hc_mid := hgap_card (emb jStar) (emb jNext) hlt_emb
      have hb_mid := hcard_bad (S_j jStep) fun m hm ↦
        hnot_G_sub m (hbetween_not_G jStep m (Finset.mem_filter.1 hm).2.1
          (Finset.mem_filter.1 hm).2.2)
      let d_mid := (emb jNext).val - (emb jStar).val - 1
      have hm_r : (d_mid : ℝ) ≤ (S_j jStep).card := by exact_mod_cast hc_mid
      have hnat_eq : (emb jNext).val = (emb jStar).val + 1 + d_mid := by omega
      have hcast_eq : ((emb jNext).val : ℝ) + 1 - ((emb jStar).val : ℝ) = (d_mid : ℝ) + 2 := by
        rw [hnat_eq]; push_cast; ring
      have h0 := (hr_mem jStar).1; have h1 := (hr_mem jNext).1
      dsimp only [J] at h0 h1; rw [mem_Ioo] at h0 h1
      have hmul_eq : (R₁ + (((emb jNext).val : ℝ) + 1) * ℓ) -
          (R₁ + ((emb jStar).val : ℝ) * ℓ) = (d_mid : ℝ) * ℓ + 2 * ℓ := by
        calc _ = (((emb jNext).val : ℝ) + 1 - ((emb jStar).val : ℝ)) * ℓ := by ring
          _ = (d_mid : ℝ) * ℓ + 2 * ℓ := by rw [hcast_eq]; ring
      linarith only [hr_lt_next, h0.1, h1.2, hmul_eq, hb_mid,
        mul_le_mul_of_nonneg_right hm_r hℓ_pos.le]

private abbrev stieltjesNegDistMeasure {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) : Measure ℝ :=
  (show Monotone (fun t ↦ -distributionFun
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (W1p.value (u : W1p volume Ω 2)) t)
    from
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
    fun _ _ hle ↦ neg_le_neg (antitone_distributionFun _ _ hle)).stieltjesFunction.measure

private lemma disjoint_intervals_deriv_and_flat_sums_le {n : ℕ} (hn : 2 ≤ n) {ι : Type*}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {tMax δ : ℝ} (htMax : 0 < tMax) (hδ : 0 < δ)
    (hμ_pos_on : ∀ t ∈ Ioo 0 tMax, 0 < distributionFun
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (W1p.value (u : W1p volume Ω 2)) t)
    (s : Finset ι) {tLo tHi : ι → ℝ}
    (ht_ord : ∀ j ∈ s, 0 < tLo j ∧ tLo j < tHi j ∧ tHi j < tMax)
    (hdisj_oc : (s : Set ι).PairwiseDisjoint (fun j ↦ Ioc (tLo j) (tHi j))) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let σ := Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) /
      Real.sqrt m₀
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    let M_st : Measure ℝ := stieltjesNegDistMeasure hΩ u
    (∑ j ∈ s, ∫ t in Ioo (tLo j) (tHi j), (-deriv μu t) ≤ m₀) ∧
      (∑ j ∈ s, ∫ t in {t ∈ Ioo (tLo j) (tHi j) | Ps t / (-deriv μu t) ≤ δ * σ}, (-deriv μu t) ≤
        m₀ * normalizedFlatGradientRatio hΩ u δ) ∧
      (∑ j ∈ s, (M_st.singularPart volume (Ioc (tLo j) (tHi j))).toReal ≤
        m₀ * normalizedFlatGradientRatio hΩ u δ) := by
  intro E m₀ Ωs uStar σ μu Ps M_st
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hE_orig := hE; rw [huStar_eq] at hE
  have hσ_def : σ = Real.sqrt (∫ x in (Ωs : Set E),
      ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) / Real.sqrt m₀ := rfl
  clear_value uStar σ
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hμ_anti : Antitone μu :=
    antitone_distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
  have hIoo_sub_Ioi : Ioo 0 tMax ⊆ Ioi (0 : ℝ) := Ioo_subset_Ioi_self
  have hdisj_oo : (s : Set ι).PairwiseDisjoint (fun j ↦ Ioo (tLo j) (tHi j)) :=
    fun i hi j hj hij ↦ (hdisj_oc hi hj hij).mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  have hIoo_sub : ∀ j ∈ s, Ioo (tLo j) (tHi j) ⊆ Ioo 0 tMax := fun j hj _ ht ↦
    ⟨(ht_ord j hj).1.trans ht.1, ht.2.trans (ht_ord j hj).2.2⟩
  have hIoc_sub : ∀ j ∈ s, Ioc (tLo j) (tHi j) ⊆ Ioo 0 tMax := fun j hj _ ht ↦
    ⟨(ht_ord j hj).1.trans ht.1, ht.2.trans_lt (ht_ord j hj).2.2⟩
  have hd_int : IntegrableOn (fun t ↦ -deriv μu t) (Ioi 0) volume :=
    (integrable_neg_deriv_distributionFun hΩ u).integrableOn
  have hd_nn : ∀ t, 0 ≤ -deriv μu t := fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)
  have hb1 : ∑ j ∈ s, ∫ t in Ioo (tLo j) (tHi j), (-deriv μu t) ≤ m₀ := by
    rw [← integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioo) hdisj_oo
      (fun j hj ↦ hd_int.mono_set ((hIoo_sub j hj).trans hIoo_sub_Ioi))]
    have h1 : ∫ t in ⋃ j ∈ s, Ioo (tLo j) (tHi j), (-deriv μu t) ≤ ∫ t in Ioo 0 tMax, -deriv μu t :=
      setIntegral_mono_set (hd_int.mono_set hIoo_sub_Ioi) (.of_forall hd_nn)
        (Eventually.of_forall (iUnion₂_subset hIoo_sub))
    have h2 : ∫ t in Ioo 0 tMax, (-deriv μu t) ≤ μu 0 - μu tMax :=
      setIntegral_neg_deriv_distributionFun_le hΩ u (htMax.le : (0 : ℝ) ≤ tMax)
    have h0 : μu 0 = m₀ := distributionFun_zero_eq_support u
    have hnn_tMax : 0 ≤ μu tMax :=
      distributionFun_nonneg (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2)) tMax
    linarith only [h1, h2, h0, hnn_tMax]
  obtain ⟨hsing_top, hflat_top⟩ :=
    stieltjes_singularPart_and_flat_slope_le hn hΩ u hsupp hE_orig htMax hμ_pos_on hδ.le
  rw [huStar_eq, Real.sqrt_div hE.le m₀, ← hσ_def] at hflat_top
  have hm_Ps_on : EqOn Ps (fun t : ℝ ↦ (n : ℝ) *
      volume.real (ball (0 : E) 1) ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ))) (Ioi 0) :=
    fun t (ht : 0 < t) ↦ by
      obtain ⟨_, hp⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht.le
      rwa [huStar_eq] at hp
  have hm_F_sub : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Ioi 0 →
      MeasurableSet {t ∈ A | Ps t / (-deriv μu t) ≤ δ * σ} := fun {A} hAm hAs ↦ by
    have heq : {t ∈ A | Ps t / (-deriv μu t) ≤ δ * σ} =
        {t ∈ A | ((n : ℝ) * volume.real (ball (0 : E) 1) ^ (n : ℝ)⁻¹ *
          (μu t) ^ (((n : ℝ) - 1) / (n : ℝ))) / (-deriv μu t) ≤ δ * σ} := by
      ext t; simp only [mem_sep_iff]; exact and_congr_right fun ht ↦ by rw [hm_Ps_on (hAs ht)]
    rw [heq]; exact hAm.inter (measurableSet_le
      (((hμ_anti.measurable.pow_const _).const_mul _).div (measurable_deriv μu).neg)
      measurable_const)
  have hb2 : ∑ j ∈ s, ∫ t in {t ∈ Ioo (tLo j) (tHi j) | Ps t / (-deriv μu t) ≤ δ * σ},
      (-deriv μu t) ≤ m₀ * normalizedFlatGradientRatio hΩ u δ := by
    have hdisj_F : (s : Set ι).PairwiseDisjoint
        (fun j ↦ {t ∈ Ioo (tLo j) (tHi j) | Ps t / (-deriv μu t) ≤ δ * σ}) :=
      fun i hi j hj hij ↦ (hdisj_oo hi hj hij).mono (sep_subset _ _) (sep_subset _ _)
    rw [← integral_biUnion_finset s
      (fun j hj ↦ hm_F_sub measurableSet_Ioo ((hIoo_sub j hj).trans hIoo_sub_Ioi))
      hdisj_F (fun j hj ↦ hd_int.mono_set
        ((sep_subset _ _).trans ((hIoo_sub j hj).trans hIoo_sub_Ioi)))]
    have hsub_F : (⋃ j ∈ s, {t ∈ Ioo (tLo j) (tHi j) | Ps t / (-deriv μu t) ≤ δ * σ}) ⊆
        {t ∈ Ioo 0 tMax | Ps t / (-deriv μu t) ≤ δ * σ} :=
      iUnion₂_subset fun j hj _ ht ↦ ⟨hIoo_sub j hj ht.1, ht.2⟩
    exact (setIntegral_mono_set (hd_int.mono_set ((sep_subset _ _).trans hIoo_sub_Ioi))
      (.of_forall hd_nn) (Eventually.of_forall hsub_F)).trans hflat_top
  have hb3 : ∑ j ∈ s, (M_st.singularPart volume (Ioc (tLo j) (tHi j))).toReal ≤
      m₀ * normalizedFlatGradientRatio hΩ u δ := by
    have hfin_sing : (M_st.singularPart volume) (Ioo 0 tMax) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsing_top
    have hunion_le : ∑ j ∈ s, (M_st.singularPart volume (Ioc (tLo j) (tHi j))).toReal ≤
        (M_st.singularPart volume (Ioo 0 tMax)).toReal := by
      rw [← ENNReal.toReal_sum (fun j hj ↦
        ne_top_of_le_ne_top hfin_sing (measure_mono (hIoc_sub j hj))),
        ← measure_biUnion_finset hdisj_oc (fun _ _ ↦ measurableSet_Ioc)]
      exact ENNReal.toReal_mono hfin_sing (measure_mono (iUnion₂_subset hIoc_sub))
    have h0_le : (M_st.singularPart volume (Ioo 0 tMax)).toReal ≤
        m₀ * normalizedFlatGradientRatio hΩ u 0 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsing_top).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hsupp.le (normalizedFlatGradientRatio_nonneg hΩ u 0)))
    exact hunion_le.trans (h0_le.trans
      (mul_le_mul_of_nonneg_left (normalizedFlatGradientRatio_mono hΩ u hδ.le) hsupp.le))
  exact ⟨hb1, hb2, hb3⟩

private lemma disjoint_intervals_perimeter_sums_le {n : ℕ} (hn : 2 ≤ n) {ι : Type*}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    (hE_orig : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    (s : Finset ι) {tLo tHi : ι → ℝ} (ht_pos : ∀ j ∈ s, 0 < tLo j)
    (hdisj_oo : (s : Set ι).PairwiseDisjoint (fun j ↦ Ioo (tLo j) (tHi j))) :
    let E := EuclideanSpace ℝ (Fin n)
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
    let Ωs := symmetrizedBallOpens volume Ω
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    (∑ j ∈ s, ∫ t in Ioo (tLo j) (tHi j), Ps t ^ 2 / (-deriv μu t) ≤
        ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) ∧
      (∑ j ∈ s, ∫ t in Ioo (tLo j) (tHi j), Ps t ^ 2 / (-deriv μu t) * α t ^ 2 ≤
        (fmpIsoperimetricConst n / 2) * polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) *
          ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) := by
  intro E α Ωs μu Ps
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hIoo_Ioi : ∀ j ∈ s, Ioo (tLo j) (tHi j) ⊆ Ioi (0 : ℝ) :=
    fun j hj _ ht ↦ (ht_pos j hj).trans ht.1
  have hd_nn : ∀ t, 0 ≤ -deriv μu t := fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)
  obtain ⟨hPs_int, hPs_eq_grad⟩ := symm_perimeter_sq_div_integral_eq hΩ u uStar huStar_eq
  change IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) _ _ at hPs_int
  change ∫ t in Ioi 0, Ps t ^ 2 / (-deriv μu t) =
    ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 at hPs_eq_grad
  have hb4 : ∑ j ∈ s, ∫ t in Ioo (tLo j) (tHi j), Ps t ^ 2 / (-deriv μu t) ≤
      ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
    rw [← integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioo) hdisj_oo
      (fun j hj ↦ hPs_int.mono_set (hIoo_Ioi j hj))]
    exact (setIntegral_mono_set hPs_int (.of_forall fun t ↦ div_nonneg (sq_nonneg _) (hd_nn t))
      (Eventually.of_forall (iUnion₂_subset hIoo_Ioi))).trans_eq hPs_eq_grad
  obtain ⟨hFα_int, hFα_le⟩ :=
    setIntegral_perimeter_sq_div_mul_fraenkelAsymmetry_sq_le hn hΩ u hE_orig
  dsimp only [Ωs, μu, α] at hFα_int hFα_le; rw [huStar_eq] at hFα_int hFα_le
  change IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t) * α t ^ 2) _ _ at hFα_int
  have hb5 : ∑ j ∈ s, ∫ t in Ioo (tLo j) (tHi j), Ps t ^ 2 / (-deriv μu t) * α t ^ 2 ≤
      (fmpIsoperimetricConst n / 2) * polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) *
        ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
    rw [← integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioo) hdisj_oo
      (fun j hj ↦ hFα_int.mono_set (hIoo_Ioi j hj))]
    exact (setIntegral_mono_set hFα_int
      (.of_forall fun t ↦ mul_nonneg (div_nonneg (sq_nonneg _) (hd_nn t)) (sq_nonneg _))
      (Eventually.of_forall (iUnion₂_subset hIoo_Ioi))).trans hFα_le
  exact ⟨hb4, hb5⟩

private lemma sum_adjacent_shell_drift_algebra {n : ℕ} (hn : 2 ≤ n) {ι : Type*} (Adj : Finset ι)
    {m₀ ωₙ Gs Eu Mδ θ_top ε_step δ β η : ℝ}
    (hm₀ : 0 < m₀) (hω_pos : 0 < ωₙ) (hGs : 0 < Gs) (hEu_nn : 0 ≤ Eu) (hMδ_nn : 0 ≤ Mδ)
    (hθ_pos : 0 < θ_top) (hθ_lt : θ_top < 1)
    (hε_pos : 0 < ε_step) (hδ_pos : 0 < δ) (hβ_pos : 0 < β) (hη_pos : 0 < η)
    {d_j D_j P_j A_j F_j S_j dist_j : ι → ℝ}
    (hd_nn : ∀ j ∈ Adj, 0 ≤ d_j j) (hD_nn : ∀ j ∈ Adj, 0 ≤ D_j j) (hP_nn : ∀ j ∈ Adj, 0 ≤ P_j j)
    (hA_nn : ∀ j ∈ Adj, 0 ≤ A_j j) (hF_nn : ∀ j ∈ Adj, 0 ≤ F_j j)
    (hb_d : ∑ j ∈ Adj, d_j j ≤ m₀) (hD_sum : ∑ j ∈ Adj, D_j j ≤ Eu * Gs ^ 2)
    (hb_F : ∑ j ∈ Adj, F_j j ≤ m₀ * Mδ) (hb_S : ∑ j ∈ Adj, S_j j ≤ m₀ * Mδ)
    (hb_P : ∑ j ∈ Adj, P_j j ≤ Gs ^ 2)
    (hb_A : ∑ j ∈ Adj, A_j j ≤ (fmpIsoperimetricConst n / 2) * Eu * Gs ^ 2)
    (hstep_each : ∀ j ∈ Adj,
      let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
      let R_top := θ_top ^ (n : ℝ)⁻¹ * R₀
      let σ := Gs / Real.sqrt m₀
      let γ_n := (2 : ℝ) / ((n : ℝ) + 1)
      let E_sh := max 0 (D_j j + halfSpaceShellConst n *
        ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * P_j j +
          (η⁻¹ + β⁻¹ ^ 2) * A_j j + (δ * σ) ^ 2 * F_j j))
      R_top ^ (n - 1) * dist_j j ≤
        halfSpaceShellConst n *
          ((1 / (δ * σ)) * Real.sqrt (d_j j) * Real.sqrt E_sh +
            (ε_step + β ^ γ_n) * d_j j + F_j j +
            (1 / ((δ * σ) ^ 2 * β ^ 2)) * A_j j + S_j j + β * m₀)) :
    let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
    let γ_n := (2 : ℝ) / ((n : ℝ) + 1)
    let E_tot := Eu / δ ^ 2 + halfSpaceShellConst n *
      ((ε_step ^ 2 + β ^ (2 * γ_n) + η) / δ ^ 2 +
        (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * η) + Eu / (δ ^ 2 * β ^ 2)) + Mδ)
    ∑ j ∈ Adj, dist_j j ≤
      halfSpaceShellConst n * ωₙ * θ_top⁻¹ *
        (Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
          (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + (Adj.card : ℝ) * β) * R₀ := by
  intro R₀ γ_n E_tot
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos (div_pos hm₀ hω_pos) _
  let R_top := θ_top ^ (n : ℝ)⁻¹ * R₀
  have hRtop_pos : 0 < R_top := mul_pos (Real.rpow_pos_of_pos hθ_pos _) hR₀_pos
  let σ := Gs / Real.sqrt m₀
  let E_sh : ι → ℝ := fun j ↦ max 0 (D_j j + halfSpaceShellConst n *
    ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * P_j j +
      (η⁻¹ + β⁻¹ ^ 2) * A_j j + (δ * σ) ^ 2 * F_j j))
  have hc_sh := (halfSpaceShellConst_pos hn).le
  have hEsh_sum : (1 / δ ^ 2) * ∑ j ∈ Adj, E_sh j ≤ E_tot * Gs ^ 2 := by
    have hmax_drop : ∀ j ∈ Adj, E_sh j = D_j j + halfSpaceShellConst n *
        ((ε_step ^ 2 + β ^ (2 * γ_n) + η) * P_j j +
          (η⁻¹ + β⁻¹ ^ 2) * A_j j + (δ * σ) ^ 2 * F_j j) := fun j hj ↦ by
      dsimp only [E_sh, γ_n]
      rw [show (4 : ℝ) / ((n : ℝ) + 1) = 2 * ((2 : ℝ) / ((n : ℝ) + 1)) by ring]
      have hp := hP_nn j hj; have ha := hA_nn j hj; have hf := hF_nn j hj
      exact max_eq_right (add_nonneg (hD_nn j hj) (mul_nonneg hc_sh (by positivity)))
    rw [Finset.sum_congr rfl hmax_drop, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hδσ_m0 : (δ * σ) ^ 2 * (m₀ * Mδ) = δ ^ 2 * Mδ * Gs ^ 2 := by
      dsimp only [σ]; rw [mul_pow, div_pow, Real.sq_sqrt hm₀.le]; field_simp [hm₀.ne']
    have p1 := mul_le_mul_of_nonneg_left hb_P (by positivity : 0 ≤ ε_step ^ 2 + β ^ (2 * γ_n) + η)
    have p2 := mul_le_mul_of_nonneg_left hb_A (by positivity : 0 ≤ η⁻¹ + β⁻¹ ^ 2)
    have p3 := (mul_le_mul_of_nonneg_left hb_F (sq_nonneg (δ * σ))).trans_eq hδσ_m0
    have hZ_le :
        (ε_step ^ 2 + β ^ (2 * γ_n) + η) * (∑ j ∈ Adj, P_j j) +
          (η⁻¹ + β⁻¹ ^ 2) * (∑ j ∈ Adj, A_j j) +
          (δ * σ) ^ 2 * (∑ j ∈ Adj, F_j j) ≤
        ((ε_step ^ 2 + β ^ (2 * γ_n) + η) +
          (η⁻¹ + β⁻¹ ^ 2) * (fmpIsoperimetricConst n / 2) * Eu + δ ^ 2 * Mδ) * Gs ^ 2 := by
      linarith
    have htot_raw := add_le_add hD_sum (mul_le_mul_of_nonneg_left hZ_le hc_sh)
    refine (mul_le_mul_of_nonneg_left htot_raw (by positivity)).trans_eq ?_
    dsimp only [E_tot]; field_simp [hδ_pos.ne', hη_pos.ne', hβ_pos.ne']
  have hcs_T1 : ∑ j ∈ Adj,
      (1 / (δ * σ)) * Real.sqrt (d_j j) * Real.sqrt (E_sh j) ≤ m₀ * Real.sqrt E_tot := by
    have h1 : ∑ j ∈ Adj, (1 / (δ * σ)) * Real.sqrt (d_j j) * Real.sqrt (E_sh j) =
        (1 / (δ * σ)) * ∑ j ∈ Adj, Real.sqrt (d_j j) * Real.sqrt (E_sh j) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [h1]
    have hcs := finset_sum_sqrt_mul_sqrt_le Adj (a := d_j) (b := E_sh)
      hd_nn (fun _ _ ↦ le_max_left _ _)
    have hEsh_le : ∑ j ∈ Adj, E_sh j ≤ (E_tot * Gs ^ 2) / (δ ^ 2)⁻¹ :=
      (le_div_iff₀' (inv_pos.2 (sq_pos_of_pos hδ_pos))).2 (by simpa only [one_div] using hEsh_sum)
    have hprod_le := mul_le_mul (Real.sqrt_le_sqrt hb_d) (Real.sqrt_le_sqrt hEsh_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hσ_pos : 0 < σ := div_pos hGs (Real.sqrt_pos.2 hm₀)
    refine (mul_le_mul_of_nonneg_left (hcs.trans hprod_le)
      (by positivity : 0 ≤ 1 / (δ * σ))).trans_eq ?_
    have hEtot_nn : 0 ≤ E_tot := by
      have := halfSpaceShellConst_pos hn; have := fmpIsoperimetricConst_pos hn
      dsimp only [E_tot]; positivity
    have hr : (E_tot * Gs ^ 2) / (δ ^ 2)⁻¹ = δ ^ 2 * E_tot * Gs ^ 2 := by rw [div_inv_eq_mul]; ring
    rw [hr, Real.sqrt_mul (mul_nonneg (sq_nonneg δ) hEtot_nn), Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ_pos.le, Real.sqrt_sq hGs.le]; dsimp only [σ]
    have hsm : Real.sqrt m₀ * Real.sqrt m₀ = m₀ := Real.mul_self_sqrt hm₀.le
    field_simp [hδ_pos.ne', hGs.ne', (Real.sqrt_pos.2 hm₀).ne']
    linear_combination Real.sqrt E_tot * hsm
  have hstep_clean : ∀ j ∈ Adj, R_top ^ (n - 1) * dist_j j ≤
      halfSpaceShellConst n *
        ((1 / (δ * σ)) * Real.sqrt (d_j j) * Real.sqrt (E_sh j) +
          (ε_step + β ^ γ_n) * d_j j + F_j j +
          (1 / ((δ * σ) ^ 2 * β ^ 2)) * A_j j + S_j j + β * m₀) :=
    fun j hj ↦ hstep_each j hj
  have hsum_all := Finset.sum_le_sum hstep_clean
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_all
  have hT4_simp : (1 / ((δ * σ) ^ 2 * β ^ 2)) *
      ((fmpIsoperimetricConst n / 2) * Eu * Gs ^ 2) =
      m₀ * ((fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2))) := by
    dsimp only [σ]; rw [mul_pow, div_pow, Real.sq_sqrt hm₀.le]
    field_simp [hδ_pos.ne', hβ_pos.ne', hGs.ne', hm₀.ne']
  have hsum_bound : R_top ^ (n - 1) * ∑ j ∈ Adj, dist_j j ≤
      halfSpaceShellConst n * m₀ *
        (Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
          (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + (Adj.card : ℝ) * β) := by
    have hσ_pos : 0 < σ := div_pos hGs (Real.sqrt_pos.2 hm₀)
    have p2 := mul_le_mul_of_nonneg_left hb_d (by positivity : 0 ≤ ε_step + β ^ γ_n)
    have p4 := (mul_le_mul_of_nonneg_left hb_A
      (by positivity : 0 ≤ 1 / ((δ * σ) ^ 2 * β ^ 2))).trans_eq hT4_simp
    have hinner_le :
        (∑ x ∈ Adj, (1 / (δ * σ)) * Real.sqrt (d_j x) * Real.sqrt (E_sh x) +
          (ε_step + β ^ γ_n) * (∑ i ∈ Adj, d_j i) + (∑ x ∈ Adj, F_j x) +
          (1 / ((δ * σ) ^ 2 * β ^ 2)) * (∑ i ∈ Adj, A_j i) +
          (∑ x ∈ Adj, S_j x) + β * ((Adj.card : ℝ) * m₀)) ≤
        m₀ * Real.sqrt E_tot + (ε_step + β ^ γ_n) * m₀ + m₀ * Mδ +
          m₀ * ((fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2))) +
          m₀ * Mδ + β * ((Adj.card : ℝ) * m₀) := by linarith only [hcs_T1, p2, hb_F, hb_S, p4]
    exact hsum_all.trans ((mul_le_mul_of_nonneg_left hinner_le hc_sh).trans_eq (by ring))
  rw [← le_div_iff₀' (pow_pos hRtop_pos (n - 1))] at hsum_bound
  have hratio_Rtop : m₀ / R_top ^ (n - 1) ≤ ωₙ * θ_top⁻¹ * R₀ := by
    have hR0_n : R₀ ^ n * ωₙ = m₀ := by
      dsimp only [R₀]
      rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (div_pos hm₀ hω_pos).le,
        inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hω_pos.ne']
    have hR0_split : R₀ ^ n = R₀ ^ (n - 1) * R₀ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    have hθ_le : θ_top ≤ θ_top ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      have hexp : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 (by linarith)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt.le hexp
    have hRt_ge : θ_top * R₀ ^ (n - 1) ≤ R_top ^ (n - 1) := by
      dsimp only [R_top]
      rw [mul_pow, ← Real.rpow_natCast (θ_top ^ _) (n - 1), ← Real.rpow_mul hθ_pos.le,
        Nat.cast_sub hn1, Nat.cast_one,
        show (n : ℝ)⁻¹ * ((n : ℝ) - 1) = ((n : ℝ) - 1) / (n : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hθ_le (pow_nonneg hR₀_pos.le _)
    refine (div_le_div_of_nonneg_left hm₀.le (mul_pos hθ_pos (pow_pos hR₀_pos _)) hRt_ge).trans_eq
      ?_
    rw [← hR0_n, hR0_split]; field_simp [hθ_pos.ne', (pow_pos hR₀_pos (n - 1)).ne']
  have hbig_nn : 0 ≤ Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
      (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + (Adj.card : ℝ) * β := by
    have := fmpIsoperimetricConst_pos hn; positivity
  calc ∑ j ∈ Adj, dist_j j
      ≤ halfSpaceShellConst n * (m₀ / R_top ^ (n - 1)) *
          (Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
            (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + (Adj.card : ℝ) * β) :=
        hsum_bound.trans_eq (by ring)
    _ ≤ halfSpaceShellConst n * (ωₙ * θ_top⁻¹ * R₀) *
          (Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
            (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + (Adj.card : ℝ) * β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_Rtop hc_sh) hbig_nn
    _ = _ := by ring

private lemma single_adjacent_shell_step {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {t₁ t₂ R_top r₁ r₂ ε_step δ β η : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (hRtop_pos : 0 < R_top) (hr₂_ge : R_top ≤ r₂)
    (hε_pos : 0 < ε_step) (hε_small : ε_step ≤ nestedBallDriftThresh n / 16)
    (hδ_pos : 0 < δ) (hβ_pos : 0 < β) (hβ_drift : 4 * β ≤ nestedBallDriftThresh n)
    (hβ_small : nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hr₁_eq : (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₁ /
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹ = r₁)
    (hr₂_eq : (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₂ /
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹ = r₂)
    (hstep : r₁ - r₂ ≤ ε_step * r₂) (y₁ y₂ : EuclideanSpace ℝ (Fin n))
    (hy₁ : volume.real ({x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t₁ < |W1p.value (u : W1p volume Ω 2) x|} ∆ ball y₁ r₁) ≤
      2 * β * distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₁)
    (hy₂ : volume.real ({x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t₂ < |W1p.value (u : W1p volume Ω 2) x|} ∆ ball y₂ r₂) ≤
      2 * β * distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₂) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let σ := Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) /
      Real.sqrt m₀
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
    let M_st : Measure ℝ := stieltjesNegDistMeasure hΩ u
    let E_sh := max 0 (((∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ Ioo t₁ t₂},
          ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
        ∫ t in Ioo t₁ t₂, Ps t ^ 2 / (-deriv μu t)) + halfSpaceShellConst n *
      ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) *
          (∫ t in Ioo t₁ t₂, Ps t ^ 2 / (-deriv μu t)) +
        (η⁻¹ + β⁻¹ ^ 2) * (∫ t in Ioo t₁ t₂, Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
        (δ * σ) ^ 2 * ∫ t in {t ∈ Ioo t₁ t₂ | Ps t / (-deriv μu t) ≤ δ * σ}, (-deriv μu t)))
    R_top ^ (n - 1) * ‖y₂ - y₁‖ ≤
      halfSpaceShellConst n *
        ((1 / (δ * σ)) * Real.sqrt (∫ t in Ioo t₁ t₂, (-deriv μu t)) * Real.sqrt E_sh +
          (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * (∫ t in Ioo t₁ t₂, (-deriv μu t)) +
          (∫ t in {t ∈ Ioo t₁ t₂ | Ps t / (-deriv μu t) ≤ δ * σ}, (-deriv μu t)) +
          (1 / ((δ * σ) ^ 2 * β ^ 2)) * (∫ t in Ioo t₁ t₂, Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
          (M_st.singularPart volume (Ioc t₁ t₂)).toReal + β * m₀) := by
  intro E m₀ Ωs uStar σ μu Ps α M_st E_sh
  have hj0_pos : 0 < (μu t₂ / volume.real (ball (0 : E) 1)) ^ (n : ℝ)⁻¹ := by
    rw [hr₂_eq]; exact hRtop_pos.trans_le hr₂_ge
  have hsh := norm_sub_optimal_ball_shell_le hn hΩ u hsupp hE ht₁ ht₁₂ hε_pos hδ_pos hβ_pos
    hη_pos hη_le hj0_pos (by rw [hr₁_eq, hr₂_eq]; exact hstep) hε_small hβ_drift hβ_small y₁ y₂
    (by rw [hr₁_eq]; exact hy₁) (by rw [hr₂_eq]; exact hy₂)
  have hpow : R_top ^ (n - 1) * ‖y₂ - y₁‖ ≤
      ((μu t₂ / volume.real (ball (0 : E) 1)) ^ (n : ℝ)⁻¹) ^ (n - 1) * ‖y₁ - y₂‖ := by
    rw [hr₂_eq, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRtop_pos.le hr₂_ge (n - 1))
      (norm_nonneg _)
  exact hpow.trans hsh

/-- Multi-shell Cauchy–Schwarz center-drift bound across pairwise disjoint adjacent shells. -/
theorem sum_adjacent_shell_drift_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {tMax θ_top ε_step δ β η : ℝ} (htMax : 0 < tMax) (hθ_pos : 0 < θ_top) (hθ_lt : θ_top < 1)
    (hε_pos : 0 < ε_step) (hε_small : ε_step ≤ nestedBallDriftThresh n / 16)
    (hδ_pos : 0 < δ) (hβ_pos : 0 < β) (hβ_drift : 4 * β ≤ nestedBallDriftThresh n)
    (hβ_small : nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hμ_pos_on : ∀ t ∈ Ioo 0 tMax, 0 < distributionFun
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (W1p.value (u : W1p volume Ω 2)) t)
    {K : ℕ} (_hk : 1 ≤ K) {tAnchor rAnchor : Fin K → ℝ}
    {yAnchor : Fin K → EuclideanSpace ℝ (Fin n)}
    (ht_anti : StrictAnti tAnchor) (ht_mem : ∀ j : Fin K, tAnchor j ∈ Ioo 0 tMax)
    (hr_eq : ∀ j : Fin K,
      (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω 2)) (tAnchor j) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹ = rAnchor j)
    (hr_ge : ∀ j : Fin K,
      θ_top ^ (n : ℝ)⁻¹ * (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (u : W1p volume Ω 2) x ≠ 0} /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹ ≤ rAnchor j)
    (hy_opt : ∀ j : Fin K, volume.real ({x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        tAnchor j < |W1p.value (u : W1p volume Ω 2) x|} ∆ ball (yAnchor j) (rAnchor j)) ≤
      2 * β * distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) (tAnchor j))
    (Adj : Finset (Fin (K - 1))) (hadj_step : ∀ j ∈ Adj,
      rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩ ≤
        ε_step * rAnchor ⟨j.val, by omega⟩) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
    let Eu := polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)
    let Mδ := normalizedFlatGradientRatio hΩ u δ
    let γ_n := (2 : ℝ) / ((n : ℝ) + 1)
    let E_tot := Eu / δ ^ 2 + halfSpaceShellConst n *
      ((ε_step ^ 2 + β ^ (2 * γ_n) + η) / δ ^ 2 +
        (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * η) + Eu / (δ ^ 2 * β ^ 2)) + Mδ)
    ∑ j ∈ Adj, ‖yAnchor ⟨j.val, by omega⟩ - yAnchor ⟨j.val + 1, by omega⟩‖ ≤
      halfSpaceShellConst n * ωₙ * θ_top⁻¹ *
        (Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
          (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + (Adj.card : ℝ) * β) * R₀ := by
  intro E m₀ ωₙ R₀ Eu Mδ γ_n E_tot
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
    volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos (div_pos hsupp hω_pos) _
  let R_top := θ_top ^ (n : ℝ)⁻¹ * R₀
  have hRtop_pos : 0 < R_top := mul_pos (Real.rpow_pos_of_pos hθ_pos _) hR₀_pos
  let Gs := Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2)
  have hGs_pos : 0 < Gs := Real.sqrt_pos.2 hE
  have hGs_sq : Gs ^ 2 = ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 :=
    Real.sq_sqrt hE.le
  let σ := Gs / Real.sqrt m₀
  let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
  let Ps : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
  let α : ℝ → ℝ := fun t ↦
    fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
  let M_st : Measure ℝ := stieltjesNegDistMeasure hΩ u
  let tLo : Fin (K - 1) → ℝ := fun j ↦ tAnchor ⟨j.val + 1, by omega⟩
  let tHi : Fin (K - 1) → ℝ := fun j ↦ tAnchor ⟨j.val, by omega⟩
  have ht_ord : ∀ j ∈ Adj, 0 < tLo j ∧ tLo j < tHi j ∧ tHi j < tMax := fun j _ ↦
    ⟨(ht_mem _).1, ht_anti (Fin.lt_def.2 (Nat.lt_succ_self j.val)), (ht_mem _).2⟩
  have hdisj_oc : (Adj : Set (Fin (K - 1))).PairwiseDisjoint (fun j ↦ Ioc (tLo j) (tHi j)) :=
    fun i _ j _ hij ↦ Set.disjoint_left.2 fun s hsi hsj ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · linarith only [hsi.1, hsj.2, ht_anti.antitone (Fin.le_def.2 (by dsimp; omega) :
          (⟨i.val + 1, by omega⟩ : Fin K) ≤ ⟨j.val, by omega⟩)]
      · linarith only [hsj.1, hsi.2, ht_anti.antitone (Fin.le_def.2 (by dsimp; omega) :
          (⟨j.val + 1, by omega⟩ : Fin K) ≤ ⟨i.val, by omega⟩)]
  have hdisj_oo : (Adj : Set (Fin (K - 1))).PairwiseDisjoint (fun j ↦ Ioo (tLo j) (tHi j)) :=
    fun i hi j hj hij ↦ (hdisj_oc hi hj hij).mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  let d_j : Fin (K - 1) → ℝ := fun j ↦ ∫ t in Ioo (tLo j) (tHi j), (-deriv μu t)
  let P_j : Fin (K - 1) → ℝ := fun j ↦ ∫ t in Ioo (tLo j) (tHi j), Ps t ^ 2 / (-deriv μu t)
  let D_j : Fin (K - 1) → ℝ := fun j ↦
    (∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ Ioo (tLo j) (tHi j)},
      ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) - P_j j
  let A_j : Fin (K - 1) → ℝ := fun j ↦
    ∫ t in Ioo (tLo j) (tHi j), Ps t ^ 2 / (-deriv μu t) * α t ^ 2
  let F_j : Fin (K - 1) → ℝ := fun j ↦
    ∫ t in {t ∈ Ioo (tLo j) (tHi j) | Ps t / (-deriv μu t) ≤ δ * σ}, (-deriv μu t)
  let S_j : Fin (K - 1) → ℝ := fun j ↦ (M_st.singularPart volume (Ioc (tLo j) (tHi j))).toReal
  let dist_j : Fin (K - 1) → ℝ := fun j ↦
    ‖yAnchor ⟨j.val, by omega⟩ - yAnchor ⟨j.val + 1, by omega⟩‖
  obtain ⟨hD_nn, hD_sum⟩ := sum_disjoint_shell_energy_deficit_le hn hΩ u hE Adj
    (fun _ _ ↦ measurableSet_Ioo) (fun j hj _ ht ↦ (ht_ord j hj).1.trans ht.1) hdisj_oo
  obtain ⟨hb1, hb2, hb3⟩ := disjoint_intervals_deriv_and_flat_sums_le hn hΩ u hsupp hE
    htMax hδ_pos hμ_pos_on Adj ht_ord hdisj_oc
  obtain ⟨hb4, hb5⟩ := disjoint_intervals_perimeter_sums_le hn hΩ u uStar huStar_eq hE Adj
    (fun j hj ↦ (ht_ord j hj).1) hdisj_oo
  have hd_nn : ∀ t, 0 ≤ -deriv μu t := fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)
  exact sum_adjacent_shell_drift_algebra hn Adj hsupp hω_pos hGs_pos
    (polyaSzegoDeficit_nonneg hΩ u (by norm_num) (by norm_num))
    (normalizedFlatGradientRatio_nonneg hΩ u δ)
    hθ_pos hθ_lt hε_pos hδ_pos hβ_pos hη_pos (d_j := d_j) (D_j := D_j) (P_j := P_j)
    (A_j := A_j) (F_j := F_j) (S_j := S_j) (dist_j := dist_j)
    (fun _ _ ↦ integral_nonneg hd_nn) hD_nn
    (fun _ _ ↦ integral_nonneg fun t ↦ div_nonneg (sq_nonneg _) (hd_nn t))
    (fun _ _ ↦ integral_nonneg fun t ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (hd_nn t)) (sq_nonneg _))
    (fun _ _ ↦ integral_nonneg hd_nn) hb1 (hD_sum.trans_eq (by rw [hGs_sq])) hb2 hb3
    (hb4.trans_eq hGs_sq.symm) (hb5.trans_eq (by rw [hGs_sq])) fun j hj ↦
    single_adjacent_shell_step hn hΩ u hsupp hE
      (ht_ord j hj).1 (ht_ord j hj).2.1 hRtop_pos (hr_ge ⟨j.val, by omega⟩)
      hε_pos hε_small hδ_pos hβ_pos hβ_drift hβ_small hη_pos hη_le
      (hr_eq ⟨j.val + 1, by omega⟩) (hr_eq ⟨j.val, by omega⟩) (hadj_step j hj)
      (yAnchor ⟨j.val + 1, by omega⟩) (yAnchor ⟨j.val, by omega⟩)
      (hy_opt ⟨j.val + 1, by omega⟩) (hy_opt ⟨j.val, by omega⟩)

end PaperLib.Analysis.Sobolev

end
