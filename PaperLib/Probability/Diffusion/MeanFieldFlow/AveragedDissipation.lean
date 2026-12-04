/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.MeanFieldFlow.Dissipation

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Density

/-!
# Time-Averaged Entropy Dissipation Along Positive-Time Regular Flows

This module proves continuous differentiability and the nonnegativity-of-KL dissipation bound for
$t \mapsto \mathcal{H}(\hat{\nu}_t^i \mid \rho_t^i)$ along positive-time regular flows
`PaperLib.ProbabilityTheory.IsRegularTimeAveragedFlow` via $L \log L$-dominated differentiation
under the Duhamel representation:

1. `PaperLib.ProbabilityTheory.hasDerivAt_klDiv_proximalRefMeasure_nuHat`: exact derivative
   formula on $(0, \infty)$.
2. `PaperLib.ProbabilityTheory.continuousOn_klDiv_proximalRefMeasure_nuHat`: continuity of the
   derivative on $(0, \infty)$.
3. `PaperLib.ProbabilityTheory.deriv_klDiv_proximalRefMeasure_nuHat_le`: dissipation upper bound
   replacing $\int \log(\hat{p}_t^i / q_t^i)(p_t^i - \hat{p}_t^i)$ with
   $\mathcal{H}(\nu_t^i \mid \rho_t^i) - \mathcal{H}(\hat{\nu}_t^i \mid \rho_t^i)$.

## Main declarations

* `PaperLib.ProbabilityTheory.averagedEntropyDissipationRHS`,
  `PaperLib.ProbabilityTheory.averagedEntropyDissipationRHS_def`,
  `PaperLib.ProbabilityTheory.hasDerivAt_klDiv_proximalRefMeasure_nuHat`,
  `PaperLib.ProbabilityTheory.continuousOn_klDiv_proximalRefMeasure_nuHat`,
  `PaperLib.ProbabilityTheory.deriv_klDiv_proximalRefMeasure_nuHat_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

section AveragedEntropyDissipation

variable {K : ℕ} {dims : Fin K → ℕ}

private lemma integrable_torus_of_continuous' {d : ℕ} {f : Dynamics.EuclideanTorus d → ℝ}
    (hf : Continuous f) : Integrable f (euclideanTorusHaar d) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma compact_abs_max' {E : Type*} [TopologicalSpace E] [CompactSpace E]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ × E → ℝ}
    (hFc : ContinuousOn F (Icc a b ×ˢ Set.univ)) (hne : Nonempty E) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ z : E, |F (t, z)| ≤ M := by
  have hne' : (Icc a b ×ˢ (Set.univ : Set E)).Nonempty :=
    ⟨(a, Classical.arbitrary E), ⟨le_rfl, hab⟩, mem_univ _⟩
  obtain ⟨q₀, _, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn hne' hFc.abs
  exact ⟨|F q₀|, abs_nonneg _, fun t ht z ↦ hmax ⟨ht, mem_univ z⟩⟩

private lemma compact_interval_abs_max' {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, |f t| ≤ M := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hfc.abs
  exact ⟨|f t₀|, abs_nonneg _, fun t ht ↦ hmax ht⟩

private lemma hasDerivAt_τ_of_contDiffOn' {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Ici 0))
    {t : ℝ} (ht : 0 < t) : HasDerivAt τ (deriv τ t) t := by
  have hc : ContDiffAt ℝ 1 τ t := hτ.contDiffAt (Ici_mem_nhds ht)
  exact (hc.differentiableAt one_ne_zero).hasDerivAt

private lemma continuousOn_deriv_τ' {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Ici 0)) :
    ContinuousOn (deriv τ) (Ioi 0) := by
  have hcd : ContDiffOn ℝ 1 τ (Ioi 0) := hτ.mono Ioi_subset_Ici_self
  have hfc : ContinuousOn (fderivWithin ℝ τ (Ioi 0)) (Ioi 0) :=
    hcd.continuousOn_fderivWithin isOpen_Ioi.uniqueDiffOn le_rfl
  exact (hfc.clm_apply (continuousOn_const (c := (1 : ℝ)))).congr fun t ht ↦ by
    dsimp only; rw [fderivWithin_of_isOpen isOpen_Ioi ht]; rfl

private lemma continuousOn_torusHaar_integral_Ioo' {d : ℕ} {t₁ t₂ : ℝ}
    {F : ℝ → Dynamics.EuclideanTorus d → ℝ} {env : Dynamics.EuclideanTorus d → ℝ}
    (henv : Integrable env (euclideanTorusHaar d))
    (hmeas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (F s) (euclideanTorusHaar d))
    (hbnd : ∀ s ∈ Ioo t₁ t₂, ∀ z, |F s z| ≤ env z)
    (hca : ∀ s ∈ Ioo t₁ t₂, ∀ z, ContinuousAt (fun r ↦ F r z) s) :
    ContinuousOn (fun s ↦ ∫ z, F s z ∂euclideanTorusHaar d) (Ioo t₁ t₂) := by
  intro s hs
  refine (continuousAt_of_dominated (bound := env)
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) hmeas)
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ .of_forall fun z ↦
      (Real.norm_eq_abs _).symm ▸ hbnd r hr z)
    henv (.of_forall fun z ↦ hca s hs z)).continuousWithinAt

private lemma hasDerivAt_torusHaar_integral_Ioo' {d : ℕ} {t₁ t₂ : ℝ}
    {F F' : ℝ → Dynamics.EuclideanTorus d → ℝ} {env : Dynamics.EuclideanTorus d → ℝ}
    (henv : Integrable env (euclideanTorusHaar d))
    (hF_int : ∀ s ∈ Ioo t₁ t₂, Integrable (F s) (euclideanTorusHaar d))
    (hF_meas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (F s) (euclideanTorusHaar d))
    (hF'_meas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (F' s) (euclideanTorusHaar d))
    (hbnd : ∀ s ∈ Ioo t₁ t₂, ∀ z, |F' s z| ≤ env z)
    (hdiff : ∀ s ∈ Ioo t₁ t₂, ∀ z, HasDerivAt (fun r ↦ F r z) (F' s z) s) :
    ∀ s ∈ Ioo t₁ t₂, HasDerivAt (fun r ↦ ∫ z, F r z ∂euclideanTorusHaar d)
      (∫ z, F' s z ∂euclideanTorusHaar d) s := fun s hs ↦
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hs.1 hs.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) hF_meas) (hF_int s hs) (hF'_meas s hs)
    (.of_forall fun z r hr ↦ by rw [Real.norm_eq_abs]; exact hbnd r hr z)
    henv (.of_forall fun z r hr ↦ hdiff r hr z)).2

private lemma llogl_envelope_le {u c C M : ℝ} (hu : 0 ≤ u)
    (hC : 0 ≤ C) (hM : 0 ≤ M) :
    (1 + |Real.log c| + Real.log (1 + u + C)) * (M + u + C) ≤
      (1 + |Real.log c| + Real.log (2 + C)) * (M + 1 + C) +
      (1 + |Real.log c| + Real.log (2 + C)) * u +
      (1 + M + C) * |u * Real.log u| := by
  have hlog2 : 0 ≤ Real.log (2 + C) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ 1 + |Real.log c| + Real.log (2 + C) := by positivity
  rcases le_total u 1 with hu1 | hu1
  · have h1 : Real.log (1 + u + C) ≤ Real.log (2 + C) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : M + u + C ≤ M + 1 + C := by linarith
    have hprod : (1 + |Real.log c| + Real.log (1 + u + C)) * (M + u + C) ≤
        (1 + |Real.log c| + Real.log (2 + C)) * (M + 1 + C) :=
      mul_le_mul (by linarith) h2 (by linarith) hA
    linarith [mul_nonneg hA hu,
      mul_nonneg (show 0 ≤ 1 + M + C by linarith) (abs_nonneg (u * Real.log u))]
  · have h1 : 1 + u + C ≤ (2 + C) * u := by nlinarith
    have hlog_le : Real.log (1 + u + C) ≤ Real.log (2 + C) + Real.log u := by
      calc Real.log (1 + u + C) ≤ Real.log ((2 + C) * u) := Real.log_le_log (by linarith) h1
        _ = Real.log (2 + C) + Real.log u := Real.log_mul (by linarith) (by linarith)
    have h2 : M + u + C ≤ (1 + M + C) * u := by nlinarith
    have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    have h_abs_eq : u * Real.log u = |u * Real.log u| :=
      (abs_of_nonneg (mul_nonneg hu hlog_u_nn)).symm
    calc (1 + |Real.log c| + Real.log (1 + u + C)) * (M + u + C)
        ≤ ((1 + |Real.log c| + Real.log (2 + C)) + Real.log u) * (M + u + C) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = (1 + |Real.log c| + Real.log (2 + C)) * (M + u + C) + Real.log u * (M + u + C) :=
          add_mul _ _ _
      _ ≤ (1 + |Real.log c| + Real.log (2 + C)) * ((M + 1 + C) + u) +
            Real.log u * ((1 + M + C) * u) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA)
            (mul_le_mul_of_nonneg_left h2 hlog_u_nn)
      _ = (1 + |Real.log c| + Real.log (2 + C)) * (M + 1 + C) +
            (1 + |Real.log c| + Real.log (2 + C)) * u + (1 + M + C) * |u * Real.log u| := by
          rw [← h_abs_eq]; ring

private lemma continuousOn_duhamel_integral_prod {d : ℕ} {α : ℝ → ℝ}
    {p : ℝ → Dynamics.EuclideanTorus d → ℝ} {t₁ t₂ : ℝ}
    (hα_cc : ContinuousOn α (Icc t₁ t₂)) (hα_all : ContinuousOn α (Ici 0))
    (hp_cc : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus d ↦ p q.1 q.2)
      (Icc t₁ t₂ ×ˢ Set.univ))
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus d ↦
      ∫ r in t₁..q.1, α r * Real.exp (-(cumAvgRate α q.1 - cumAvgRate α r)) * p r q.2)
      (Icc t₁ t₂ ×ˢ Set.univ) := by
  have heq_sub : ∀ q ∈ Icc t₁ t₂ ×ˢ (Set.univ : Set (Dynamics.EuclideanTorus d)),
      (∫ r in t₁..q.1, α r * Real.exp (-(cumAvgRate α q.1 - cumAvgRate α r)) * p r q.2) =
        Real.exp (-cumAvgRate α q.1) *
          ∫ r in t₁..q.1, α r * Real.exp (cumAvgRate α r) * p r q.2 := fun q _ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [show Real.exp (-cumAvgRate α q.1) * (α r * Real.exp (cumAvgRate α r) * p r q.2) =
      α r * (Real.exp (-cumAvgRate α q.1) * Real.exp (cumAvgRate α r)) * p r q.2 by ring,
      ← Real.exp_add,
      show -cumAvgRate α q.1 + cumAvgRate α r = -(cumAvgRate α q.1 - cumAvgRate α r) by ring]
  let g_rz : ℝ × Dynamics.EuclideanTorus d → ℝ :=
    fun q ↦ α q.1 * Real.exp (cumAvgRate α q.1) * p q.1 q.2
  have hfst_cc : ContinuousOn (Prod.fst : ℝ × Dynamics.EuclideanTorus d → ℝ)
      (Icc t₁ t₂ ×ˢ Set.univ) := continuousOn_fst
  have hg_rz : ContinuousOn g_rz (Icc t₁ t₂ ×ˢ Set.univ) :=
    ((hα_cc.comp hfst_cc fun _ hq ↦ hq.1).mul
      (Real.continuous_exp.comp_continuousOn ((continuousOn_cumAvgRate hα_all).comp
        hfst_cc fun _ hq ↦ ht₁.le.trans hq.1.1))).mul
      hp_cc
  obtain ⟨Mg, hMg_nn, hMg⟩ := compact_abs_max' ht₁₂.le hg_rz inferInstance
  have hg_uc : UniformContinuousOn g_rz (Icc t₁ t₂ ×ˢ Set.univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hg_rz
  have h_split : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus d ↦
      Real.exp (-cumAvgRate α q.1) * ∫ r in t₁..q.1, g_rz (r, q.2)) (Icc t₁ t₂ ×ˢ Set.univ) := by
    refine (Real.continuous_exp.comp_continuousOn ((continuousOn_cumAvgRate hα_all).comp
      hfst_cc fun _ hq ↦ ht₁.le.trans hq.1.1).neg).mul ?_
    intro q₀ hq₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hg_ball⟩ := Metric.uniformContinuousOn_iff.mp hg_uc
      (ε / (2 * (t₂ - t₁ + 1))) (by positivity)
    refine ⟨min δ₁ (ε / (2 * (Mg + 1))), lt_min hδ₁ (by positivity), fun q hq hdist ↦ ?_⟩
    have hq1_dist : dist q.1 q₀.1 < ε / (2 * (Mg + 1)) :=
      (le_max_left _ _ |>.trans_lt hdist).trans_le (min_le_right _ _)
    have hq2_dist : dist q.2 q₀.2 < δ₁ :=
      (le_max_right _ _ |>.trans_lt hdist).trans_le (min_le_left _ _)
    have hg_int : ∀ z, IntervalIntegrable (fun r ↦ g_rz (r, z)) volume t₁ t₂ := fun z ↦
      (hg_rz.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hr, mem_univ z⟩)
        |>.intervalIntegrable_of_Icc ht₁₂.le
    have hq_uIcc : uIcc t₁ q.1 ⊆ uIcc t₁ t₂ := by
      rw [uIcc_of_le hq.1.1, uIcc_of_le ht₁₂.le]; exact Icc_subset_Icc_right hq.1.2
    have hq₀_uIcc : uIcc t₁ q₀.1 ⊆ uIcc t₁ t₂ := by
      rw [uIcc_of_le hq₀.1.1, uIcc_of_le ht₁₂.le]; exact Icc_subset_Icc_right hq₀.1.2
    have hdiff1 : |(∫ r in t₁..q.1, g_rz (r, q.2)) - (∫ r in t₁..q.1, g_rz (r, q₀.2))| ≤
        ε / 2 := by
      rw [← intervalIntegral.integral_sub ((hg_int q.2).mono_set hq_uIcc)
        ((hg_int q₀.2).mono_set hq_uIcc), ← Real.norm_eq_abs]
      calc ‖∫ r in t₁..q.1, (g_rz (r, q.2) - g_rz (r, q₀.2))‖
          ≤ ∫ r in t₁..q.1, ‖g_rz (r, q.2) - g_rz (r, q₀.2)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hq.1.1
        _ ≤ ∫ _r in t₁..q.1, ε / (2 * (t₂ - t₁ + 1)) :=
            intervalIntegral.integral_mono_on hq.1.1
              (((hg_int q.2).mono_set hq_uIcc).sub
                ((hg_int q₀.2).mono_set hq_uIcc)).norm
              intervalIntegrable_const fun r hr ↦ by
                have hrc : r ∈ Icc t₁ t₂ := ⟨hr.1, hr.2.trans hq.1.2⟩
                have hpd : dist (r, q.2) (r, q₀.2) < δ₁ := by simp [Prod.dist_eq, hq2_dist]
                exact (hg_ball (r, q.2) ⟨hrc, mem_univ _⟩ (r, q₀.2) ⟨hrc, mem_univ _⟩ hpd).le
        _ = (q.1 - t₁) * (ε / (2 * (t₂ - t₁ + 1))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (t₂ - t₁ + 1) * (ε / (2 * (t₂ - t₁ + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith [hq.1.2]) (by positivity)
        _ = ε / 2 := by field_simp
    have hdiff2 : |(∫ r in t₁..q.1, g_rz (r, q₀.2)) - ∫ r in t₁..q₀.1, g_rz (r, q₀.2)| <
        ε / 2 := by
      have hint_sub :
          (∫ r in t₁..q.1, g_rz (r, q₀.2)) - ∫ r in t₁..q₀.1, g_rz (r, q₀.2) =
            ∫ r in q₀.1..q.1, g_rz (r, q₀.2) :=
        intervalIntegral.integral_interval_sub_left
          ((hg_int q₀.2).mono_set hq_uIcc) ((hg_int q₀.2).mono_set hq₀_uIcc)
      rw [hint_sub, ← Real.norm_eq_abs]
      calc ‖∫ r in q₀.1..q.1, g_rz (r, q₀.2)‖
          ≤ Mg * |q.1 - q₀.1| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
            hMg r (uIcc_subset_Icc hq₀.1 hq.1 (uIoc_subset_uIcc hr)) q₀.2
        _ < (Mg + 1) * (ε / (2 * (Mg + 1))) := by
            rw [← Real.dist_eq]
            rcases hMg_nn.eq_or_lt with h0 | _
            · rw [← h0, zero_mul]; positivity
            · exact mul_lt_mul' (by linarith) hq1_dist dist_nonneg (by positivity)
        _ = ε / 2 := by field_simp
    rw [Real.dist_eq]
    calc |(∫ r in t₁..q.1, g_rz (r, q.2)) - (∫ r in t₁..q₀.1, g_rz (r, q₀.2))|
        ≤ |(∫ r in t₁..q.1, g_rz (r, q.2)) - (∫ r in t₁..q.1, g_rz (r, q₀.2))| +
          |(∫ r in t₁..q.1, g_rz (r, q₀.2)) - (∫ r in t₁..q₀.1, g_rz (r, q₀.2))| :=
          abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff1 hdiff2
      _ = ε := add_halves ε
  exact h_split.congr heq_sub

private lemma duhamel_rep_properties {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    let pTilde : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦
      Real.exp (-(cumAvgRate α s - cumAvgRate α t₁)) * pHat i t₁ z +
        ∫ r in t₁..s, α r * Real.exp (-(cumAvgRate α s - cumAvgRate α r)) * p i r z
    ∃ (c_tilde C_T p_max α_max : ℝ), 0 < c_tilde ∧ 0 ≤ C_T ∧ 0 ≤ p_max ∧ 0 ≤ α_max ∧
      (∀ t ∈ Icc t₁ t₂, ∀ z, |p i t z| ≤ p_max) ∧
      (∀ t ∈ Icc t₁ t₂, |α t| ≤ α_max) ∧
      (∀ s ∈ Icc t₁ t₂, pTilde s =ᵐ[euclideanTorusHaar (dims i)] pHat i s) ∧
      (∀ s ∈ Icc t₁ t₂, ∀ z, c_tilde ≤ pTilde s z ∧ pTilde s z ≤ pHat i t₁ z + C_T) ∧
      (∀ s ∈ Ioo t₁ t₂, ∀ z, HasDerivAt (fun x ↦ pTilde x z) (α s * (p i s z - pTilde s z)) s) ∧
      (∀ s ∈ Icc t₁ t₂, AEStronglyMeasurable (pTilde s) (euclideanTorusHaar (dims i))) := by
  intro pTilde
  have hα_cc : ContinuousOn α (Icc t₁ t₂) := h.toWeak.α_cont.mono fun _ hs ↦ ht₁.le.trans hs.1
  have hp_cc : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ p i q.1 q.2)
      (Icc t₁ t₂ ×ˢ Set.univ) :=
    (h.p_cont i).mono (Set.prod_mono_left fun _ hs ↦ ht₁.trans_le hs.1)
  obtain ⟨p_max, hp_max_nn, hp_max⟩ := compact_abs_max' ht₁₂.le hp_cc inferInstance
  obtain ⟨α_max, hα_max_nn, hα_max⟩ := compact_interval_abs_max' ht₁₂.le hα_cc
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := h.pHat_lower_bound i ht₁ ht₁₂.le
  let c_tilde : ℝ := min 1 (Real.exp (-(cumAvgRate α t₂ - cumAvgRate α t₁)) * c₀)
  have hc_tilde_pos : 0 < c_tilde := lt_min zero_lt_one (mul_pos (Real.exp_pos _) hc₀_pos)
  let C_T : ℝ := (t₂ - t₁) * (α_max * p_max)
  have hC_T_nn : 0 ≤ C_T := mul_nonneg (sub_nonneg.mpr ht₁₂.le) (mul_nonneg hα_max_nn hp_max_nn)
  have hA_mono : ∀ ⦃a b : ℝ⦄, t₁ ≤ a → a ≤ b → b ≤ t₂ → cumAvgRate α a ≤ cumAvgRate α b := by
    intro a b ha hab _
    rw [cumAvgRate_def, cumAvgRate_def, ← intervalIntegral.integral_add_adjacent_intervals
      ((h.toWeak.α_cont.mono fun (_ : ℝ) (hx : _ ∈ Icc 0 a) ↦ hx.1).intervalIntegrable_of_Icc
        (ht₁.le.trans ha))
      ((h.toWeak.α_cont.mono fun (_ : ℝ) (hx : _ ∈ Icc a b) ↦
        ht₁.le.trans (ha.trans hx.1)).intervalIntegrable_of_Icc hab)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun r hr ↦
      h.toWeak.α_nonneg (ht₁.le.trans (ha.trans hr.1))]
  have hpTilde_int_cont := continuousOn_duhamel_integral_prod hα_cc h.toWeak.α_cont hp_cc ht₁ ht₁₂
  refine ⟨c_tilde, C_T, p_max, α_max, hc_tilde_pos, hC_T_nn, hp_max_nn, hα_max_nn,
    hp_max, hα_max, fun s hs ↦ (h.duhamel_density i ht₁ hs.1).mono fun _ hz ↦ hz.symm,
    fun s hs z ↦ ⟨?_, ?_⟩, fun s hs z ↦ ?_, fun s hs ↦ ?_⟩
  · have h_int_nn : 0 ≤ ∫ r in t₁..s, α r * Real.exp (-(cumAvgRate α s - cumAvgRate α r)) *
        p i r z := intervalIntegral.integral_nonneg hs.1 fun r hr ↦ mul_nonneg (mul_nonneg
      (h.toWeak.α_nonneg (ht₁.le.trans hr.1)) (Real.exp_pos _).le)
      (h.p_pos i (ht₁.trans_le hr.1) z).le
    have h_exp_ge : Real.exp (-(cumAvgRate α t₂ - cumAvgRate α t₁)) ≤
        Real.exp (-(cumAvgRate α s - cumAvgRate α t₁)) :=
      Real.exp_le_exp.mpr (neg_le_neg (sub_le_sub_right (hA_mono hs.1 hs.2 le_rfl) _))
    calc c_tilde ≤ Real.exp (-(cumAvgRate α t₂ - cumAvgRate α t₁)) * c₀ := min_le_right _ _
      _ ≤ Real.exp (-(cumAvgRate α s - cumAvgRate α t₁)) * pHat i t₁ z :=
          mul_le_mul h_exp_ge (hc₀ t₁ ⟨le_rfl, ht₁₂.le⟩ z) hc₀_pos.le (Real.exp_pos _).le
      _ ≤ pTilde s z := le_add_of_nonneg_right h_int_nn
  · have h_exp1 : Real.exp (-(cumAvgRate α s - cumAvgRate α t₁)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr (hA_mono le_rfl hs.1 hs.2)))
    have h_t₁s_cont : ContinuousOn
        (fun r ↦ α r * Real.exp (-(cumAvgRate α s - cumAvgRate α r)) * p i r z) (Icc t₁ s) :=
      ((hα_cc.mono (Icc_subset_Icc_right hs.2)).mul
        (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.sub ((continuousOn_cumAvgRate h.toWeak.α_cont).mono fun _
            (hr : _ ∈ Icc t₁ s) ↦ ht₁.le.trans hr.1)).neg))).mul
        (hp_cc.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦
          ⟨Icc_subset_Icc_right hs.2 hr, mem_univ _⟩)
    have h_t₁s_int : IntervalIntegrable
        (fun r ↦ α r * Real.exp (-(cumAvgRate α s - cumAvgRate α r)) * p i r z) volume t₁ s :=
      h_t₁s_cont.intervalIntegrable_of_Icc hs.1
    have h_int_le : ∫ r in t₁..s, α r * Real.exp (-(cumAvgRate α s - cumAvgRate α r)) * p i r z ≤
        C_T := by
      calc ∫ r in t₁..s, α r * Real.exp (-(cumAvgRate α s - cumAvgRate α r)) * p i r z
          ≤ ∫ _r in t₁..s, α_max * p_max := intervalIntegral.integral_mono_on hs.1
            h_t₁s_int intervalIntegrable_const fun r hr ↦ by
            have hr_cc : r ∈ Icc t₁ t₂ := ⟨hr.1, hr.2.trans hs.2⟩
            have hexp : Real.exp (-(cumAvgRate α s - cumAvgRate α r)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr (hA_mono hr.1 hr.2 hs.2)))
            calc α r * Real.exp (-(cumAvgRate α s - cumAvgRate α r)) * p i r z
                ≤ α_max * 1 * p_max := mul_le_mul
                  (mul_le_mul ((le_abs_self _).trans (hα_max r hr_cc)) hexp (Real.exp_pos _).le
                    hα_max_nn) ((le_abs_self _).trans (hp_max r hr_cc z))
                  (h.p_pos i (ht₁.trans_le hr.1) z).le (mul_nonneg hα_max_nn zero_le_one)
              _ = α_max * p_max := by ring
        _ = (s - t₁) * (α_max * p_max) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ C_T := mul_le_mul_of_nonneg_right (sub_le_sub_right hs.2 t₁)
            (mul_nonneg hα_max_nn hp_max_nn)
    calc pTilde s z ≤ 1 * pHat i t₁ z + C_T := add_le_add
          (mul_le_mul_of_nonneg_right h_exp1 (h.pHat_nonneg i ht₁ z)) h_int_le
      _ = pHat i t₁ z + C_T := by ring
  · have hs_pos := ht₁.trans hs.1
    let g_r : ℝ → ℝ := fun r ↦ α r * Real.exp (cumAvgRate α r) * p i r z
    have hg_cont : ContinuousOn g_r (Icc t₁ t₂) :=
      (hα_cc.mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_cumAvgRate h.toWeak.α_cont).mono fun r hr ↦ ht₁.le.trans hr.1))).mul
        (hp_cc.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hr, mem_univ z⟩)
    have hg_deriv : HasDerivAt (fun x ↦ ∫ r in t₁..x, g_r r) (g_r s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hfact : (fun x ↦ pTilde x z) = fun x ↦ Real.exp (-cumAvgRate α x) *
        (Real.exp (cumAvgRate α t₁) * pHat i t₁ z + ∫ r in t₁..x, g_r r) := by
      ext x; dsimp only [pTilde, g_r]
      rw [mul_add, ← mul_assoc, ← Real.exp_add, ← intervalIntegral.integral_const_mul]
      congr 1
      · rw [show -cumAvgRate α x + cumAvgRate α t₁ = -(cumAvgRate α x - cumAvgRate α t₁) by ring]
      · refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [show Real.exp (-cumAvgRate α x) * (α r * Real.exp (cumAvgRate α r) * p i r z) =
          α r * (Real.exp (-cumAvgRate α x) * Real.exp (cumAvgRate α r)) * p i r z by ring,
          ← Real.exp_add,
          show -cumAvgRate α x + cumAvgRate α r = -(cumAvgRate α x - cumAvgRate α r) by ring]
    rw [hfact]
    have hA_d : HasDerivAt (fun x ↦ Real.exp (-cumAvgRate α x))
        (-(α s * Real.exp (-cumAvgRate α s))) s :=
      ((hasDerivAt_cumAvgRate h.toWeak.α_cont hs_pos).neg.exp).congr_deriv
        (by dsimp only [Pi.neg_apply]; ring)
    have hpT_fact := congrFun hfact s
    refine (hA_d.mul (hg_deriv.const_add (Real.exp (cumAvgRate α t₁) * pHat i t₁ z))).congr_deriv ?_
    have hexp0 : Real.exp (-cumAvgRate α s) * Real.exp (cumAvgRate α s) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [g_r] at *
    calc -(α s * Real.exp (-cumAvgRate α s)) *
          (Real.exp (cumAvgRate α t₁) * pHat i t₁ z +
            ∫ r in t₁..s, α r * Real.exp (cumAvgRate α r) * p i r z) +
          Real.exp (-cumAvgRate α s) * (α s * Real.exp (cumAvgRate α s) * p i s z)
        = -(α s * (Real.exp (-cumAvgRate α s) *
            (Real.exp (cumAvgRate α t₁) * pHat i t₁ z +
              ∫ r in t₁..s, α r * Real.exp (cumAvgRate α r) * p i r z))) +
            α s * (Real.exp (-cumAvgRate α s) * Real.exp (cumAvgRate α s)) * p i s z := by ring
      _ = -(α s * pTilde s z) +
            α s * (Real.exp (-cumAvgRate α s) * Real.exp (cumAvgRate α s)) * p i s z := by
            rw [← hpT_fact]
      _ = α s * (p i s z - pTilde s z) := by rw [hexp0]; ring
  · exact ((h.pHat_integrable i ht₁).aestronglyMeasurable.const_mul _).add
      (hpTilde_int_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun z ↦ ⟨hs, mem_univ z⟩).aestronglyMeasurable

private lemma hasDerivAt_entropy_nuHat {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (_ht₁₂ : t₁ < t₂)
    {c_tilde C_T p_max α_max : ℝ} (hc_tilde_pos : 0 < c_tilde) (hC_T_nn : 0 ≤ C_T)
    (hp_max_nn : 0 ≤ p_max) (hα_max_nn : 0 ≤ α_max)
    (hp_max : ∀ t ∈ Icc t₁ t₂, ∀ z, |p i t z| ≤ p_max)
    (hα_max : ∀ t ∈ Icc t₁ t₂, |α t| ≤ α_max)
    (pTilde : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ)
    (hpTilde_ae : ∀ s ∈ Icc t₁ t₂, pTilde s =ᵐ[euclideanTorusHaar (dims i)] pHat i s)
    (hpTilde_bnds : ∀ s ∈ Icc t₁ t₂, ∀ z, c_tilde ≤ pTilde s z ∧ pTilde s z ≤ pHat i t₁ z + C_T)
    (hpTilde_deriv : ∀ s ∈ Ioo t₁ t₂, ∀ z,
      HasDerivAt (fun x ↦ pTilde x z) (α s * (p i s z - pTilde s z)) s)
    (hpTilde_meas : ∀ s ∈ Icc t₁ t₂,
      AEStronglyMeasurable (pTilde s) (euclideanTorusHaar (dims i))) :
    let H₁ : ℝ → ℝ := fun s ↦ ∫ z, pTilde s z * Real.log (pTilde s z) ∂euclideanTorusHaar (dims i)
    let G₁' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ :=
      fun s z ↦ (Real.log (pTilde s z) + 1) * (α s * (p i s z - pTilde s z))
    let env₁ : Dynamics.EuclideanTorus (dims i) → ℝ := fun z ↦
      α_max * ((1 + |Real.log c_tilde| + Real.log (2 + C_T)) * (p_max + 1 + C_T) +
        (1 + |Real.log c_tilde| + Real.log (2 + C_T)) * pHat i t₁ z +
        (1 + p_max + C_T) * |pHat i t₁ z * Real.log (pHat i t₁ z)|)
    Integrable env₁ (euclideanTorusHaar (dims i)) ∧
      (∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (G₁' s) (euclideanTorusHaar (dims i))) ∧
      (∀ s ∈ Ioo t₁ t₂, ∀ z, |G₁' s z| ≤ env₁ z) ∧
      (∀ s ∈ Ioo t₁ t₂, HasDerivAt H₁ (∫ z, G₁' s z ∂euclideanTorusHaar (dims i)) s) ∧
      ContinuousOn (fun s ↦ ∫ z, G₁' s z ∂euclideanTorusHaar (dims i)) (Ioo t₁ t₂) := by
  intro H₁ G₁' env₁
  have henv₁_int : Integrable env₁ (euclideanTorusHaar (dims i)) :=
    ((integrable_const _).add ((h.pHat_integrable i ht₁).const_mul _)).add
      ((h.pHat_mul_log_integrable i ht₁).abs.const_mul _) |>.const_mul _
  have hG₁'_bound : ∀ s ∈ Ioo t₁ t₂, ∀ z, |G₁' s z| ≤ env₁ z := fun s hs z ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    have hpT_lb := (hpTilde_bnds s hs_cc z).1; have hpT_ub := (hpTilde_bnds s hs_cc z).2
    have hlog_bnd : |Real.log (pTilde s z) + 1| ≤
        1 + |Real.log c_tilde| + Real.log (1 + pHat i t₁ z + C_T) := by
      have h1 : |Real.log (pTilde s z)| ≤
          |Real.log c_tilde| + Real.log (1 + pHat i t₁ z + C_T) := by
        rw [abs_le]
        exact ⟨by linarith [Real.log_le_log hc_tilde_pos hpT_lb, neg_abs_le (Real.log c_tilde),
          Real.log_nonneg (by linarith [h.pHat_nonneg i ht₁ z] : 1 ≤ 1 + pHat i t₁ z + C_T)],
          (Real.log_le_log (lt_of_lt_of_le hc_tilde_pos hpT_lb) (by linarith)).trans
            (le_add_of_nonneg_left (abs_nonneg _))⟩
      calc |Real.log (pTilde s z) + 1| ≤ |Real.log (pTilde s z)| + 1 :=
            (abs_add_le (Real.log (pTilde s z)) 1).trans_eq (by rw [abs_one])
        _ ≤ _ := by linarith
    have hdiff_bnd : |α s * (p i s z - pTilde s z)| ≤ α_max * (p_max + pHat i t₁ z + C_T) := by
      rw [abs_mul]
      refine mul_le_mul (hα_max s hs_cc) ?_ (abs_nonneg _) hα_max_nn
      calc |p i s z - pTilde s z| ≤ |p i s z| + |pTilde s z| := abs_sub _ _
        _ ≤ p_max + (pHat i t₁ z + C_T) := add_le_add (hp_max s hs_cc z)
            (by rw [abs_of_pos (lt_of_lt_of_le hc_tilde_pos hpT_lb)]; exact hpT_ub)
        _ = p_max + pHat i t₁ z + C_T := by ring
    have hpos_arg : 1 ≤ 1 + pHat i t₁ z + C_T := by linarith [h.pHat_nonneg i ht₁ z]
    calc |G₁' s z| = |Real.log (pTilde s z) + 1| * |α s * (p i s z - pTilde s z)| := abs_mul _ _
      _ ≤ (1 + |Real.log c_tilde| + Real.log (1 + pHat i t₁ z + C_T)) *
            (α_max * (p_max + pHat i t₁ z + C_T)) :=
          mul_le_mul hlog_bnd hdiff_bnd (abs_nonneg _) (by
            have := Real.log_nonneg hpos_arg
            positivity)
      _ = α_max * ((1 + |Real.log c_tilde| + Real.log (1 + pHat i t₁ z + C_T)) *
            (p_max + pHat i t₁ z + C_T)) := by ring
      _ ≤ env₁ z := mul_le_mul_of_nonneg_left
          (llogl_envelope_le (h.pHat_nonneg i ht₁ z) hC_T_nn hp_max_nn) hα_max_nn
  have hG₁'_meas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (G₁' s) (euclideanTorusHaar (dims i)) :=
    fun s hs ↦ ((Real.measurable_log.comp_aemeasurable
      (hpTilde_meas s (Ioo_subset_Icc_self hs)).aemeasurable).aestronglyMeasurable.add
      aestronglyMeasurable_const).mul (aestronglyMeasurable_const.mul
        ((h.p_contDiff i (ht₁.trans hs.1)).continuous.aestronglyMeasurable.sub
          (hpTilde_meas s (Ioo_subset_Icc_self hs))))
  refine ⟨henv₁_int, hG₁'_meas, hG₁'_bound,
    hasDerivAt_torusHaar_integral_Ioo' henv₁_int
      (fun s hs ↦ (h.pHat_mul_log_integrable i (ht₁.trans hs.1)).congr
        ((hpTilde_ae s (Ioo_subset_Icc_self hs)).symm.mono fun z hz ↦ by dsimp only; rw [hz]))
      (fun r hr ↦ (hpTilde_meas r (Ioo_subset_Icc_self hr)).mul
        (Real.measurable_log.comp_aemeasurable
          (hpTilde_meas r (Ioo_subset_Icc_self hr)).aemeasurable).aestronglyMeasurable)
      hG₁'_meas hG₁'_bound (fun r hr z ↦ by
        have hpT_pos := lt_of_lt_of_le hc_tilde_pos (hpTilde_bnds r (Ioo_subset_Icc_self hr) z).1
        have hdr := hpTilde_deriv r hr z
        exact (hdr.mul (hdr.log hpT_pos.ne')).congr_deriv
          (by dsimp only [G₁']; field_simp [hpT_pos.ne'])),
    continuousOn_torusHaar_integral_Ioo' henv₁_int hG₁'_meas hG₁'_bound
      fun s hs z ↦ (((hpTilde_deriv s hs z).continuousAt.log
        (lt_of_lt_of_le hc_tilde_pos (hpTilde_bnds s (Ioo_subset_Icc_self hs) z).1).ne').add
          continuousAt_const).mul
        ((h.toWeak.α_cont.continuousAt (Ici_mem_nhds (ht₁.trans hs.1))).mul
          ((h.p_hasDerivAt i (ht₁.trans hs.1) z).continuousAt.sub
            (hpTilde_deriv s hs z).continuousAt))⟩

private lemma hasDerivAt_potential_nuHat {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    {c_tilde C_T p_max α_max : ℝ} (hc_tilde_pos : 0 < c_tilde) (hα_max_nn : 0 ≤ α_max)
    (hp_max : ∀ t ∈ Icc t₁ t₂, ∀ z, |p i t z| ≤ p_max)
    (hα_max : ∀ t ∈ Icc t₁ t₂, |α t| ≤ α_max)
    (pTilde : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ)
    (hpTilde_bnds : ∀ s ∈ Icc t₁ t₂, ∀ z, c_tilde ≤ pTilde s z ∧ pTilde s z ≤ pHat i t₁ z + C_T)
    (hpTilde_deriv : ∀ s ∈ Ioo t₁ t₂, ∀ z,
      HasDerivAt (fun x ↦ pTilde x z) (α s * (p i s z - pTilde s z)) s)
    (hpTilde_meas : ∀ s ∈ Icc t₁ t₂,
      AEStronglyMeasurable (pTilde s) (euclideanTorusHaar (dims i))) :
    let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s)
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    let V : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦ proximalPotential I νHat s i z
    let VDot : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦
      α s * ∑ j ∈ Finset.univ.erase i, signedInteractionStar (I.pot i j) (ν j s) (νHat j s) z
    let H₂ : ℝ → ℝ := fun s ↦ ∫ z, V s z * pTilde s z ∂euclideanTorusHaar (dims i)
    let G₂' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ :=
      fun s z ↦ VDot s z * pTilde s z + V s z * (α s * (p i s z - pTilde s z))
    (∀ s ∈ Ioo t₁ t₂, HasDerivAt H₂ (∫ z, G₂' s z ∂euclideanTorusHaar (dims i)) s) ∧
      ContinuousOn H₂ (Ioo t₁ t₂) ∧
      ContinuousOn (fun s ↦ ∫ z, G₂' s z ∂euclideanTorusHaar (dims i)) (Ioo t₁ t₂) := by
  intro ν νHat V VDot H₂ G₂'
  have hVc := continuousOn_proximalPotential_prod h.toWeak i
  have hVDotc := continuousOn_proximalPotentialDot_prod h.toWeak i
  obtain ⟨V_max, hV_max_nn, hV_max⟩ := compact_abs_max' ht₁₂.le
    (hVc.mono (Set.prod_mono_left fun _ hs ↦ ht₁.le.trans hs.1)) inferInstance
  obtain ⟨VDot_max, _, hVDot_max⟩ := compact_abs_max' ht₁₂.le
    (hVDotc.mono (Set.prod_mono_left fun _ hs ↦ ht₁.le.trans hs.1)) inferInstance
  let env₂ : Dynamics.EuclideanTorus (dims i) → ℝ := fun z ↦
    VDot_max * (pHat i t₁ z + C_T) + V_max * (α_max * (p_max + pHat i t₁ z + C_T))
  have hint_u0 : Integrable (pHat i t₁) (euclideanTorusHaar (dims i)) := h.pHat_integrable i ht₁
  have henv₂_int : Integrable env₂ (euclideanTorusHaar (dims i)) :=
    ((hint_u0.add (integrable_const _)).const_mul _).add
      (((integrable_const _).add hint_u0 |>.add (integrable_const _)).const_mul _ |>.const_mul _)
  have hG₂'_bound : ∀ s ∈ Ioo t₁ t₂, ∀ z, |G₂' s z| ≤ env₂ z := fun s hs z ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    have hpT_nn : 0 ≤ pTilde s z := (lt_of_lt_of_le hc_tilde_pos (hpTilde_bnds s hs_cc z).1).le
    have hpT_ub := (hpTilde_bnds s hs_cc z).2
    have hdiff_bnd : |α s * (p i s z - pTilde s z)| ≤ α_max * (p_max + pHat i t₁ z + C_T) := by
      rw [abs_mul]
      refine mul_le_mul (hα_max s hs_cc) ?_ (abs_nonneg _) hα_max_nn
      calc |p i s z - pTilde s z| ≤ |p i s z| + |pTilde s z| := abs_sub _ _
        _ ≤ p_max + (pHat i t₁ z + C_T) := add_le_add (hp_max s hs_cc z)
            (by rw [abs_of_nonneg hpT_nn]; exact hpT_ub)
        _ = p_max + pHat i t₁ z + C_T := by ring
    calc |G₂' s z| ≤ |VDot s z * pTilde s z| + |V s z * (α s * (p i s z - pTilde s z))| :=
          abs_add_le _ _
      _ = |VDot s z| * |pTilde s z| + |V s z| * |α s * (p i s z - pTilde s z)| := by
          simp only [abs_mul]
      _ ≤ VDot_max * (pHat i t₁ z + C_T) + V_max * (α_max * (p_max + pHat i t₁ z + C_T)) := by
          gcongr
          · exact hVDot_max s hs_cc z
          · rw [abs_of_nonneg hpT_nn]; exact hpT_ub
          · exact hV_max s hs_cc z
  have hG₂'_meas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (G₂' s) (euclideanTorusHaar (dims i)) :=
    fun s hs ↦ by
      have hs_pos := ht₁.trans hs.1
      have hpT_m := hpTilde_meas s (Ioo_subset_Icc_self hs)
      have hV_m : AEStronglyMeasurable (V s) (euclideanTorusHaar (dims i)) :=
        (hVc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
          ⟨hs_pos.le, mem_univ _⟩).aestronglyMeasurable
      have hVD_m : AEStronglyMeasurable (VDot s) (euclideanTorusHaar (dims i)) :=
        (hVDotc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
          ⟨hs_pos.le, mem_univ _⟩).aestronglyMeasurable
      exact (hVD_m.mul hpT_m).add (hV_m.mul (aestronglyMeasurable_const.mul
        ((h.p_contDiff i hs_pos).continuous.aestronglyMeasurable.sub hpT_m)))
  have hH₂_bnd : ∀ s ∈ Ioo t₁ t₂, ∀ z, |V s z * pTilde s z| ≤ V_max * (pHat i t₁ z + C_T) :=
    fun s hs z ↦ by
      have hpT_nn : 0 ≤ pTilde s z :=
        (lt_of_lt_of_le hc_tilde_pos (hpTilde_bnds s (Ioo_subset_Icc_self hs) z).1).le
      rw [abs_mul, abs_of_nonneg hpT_nn]
      exact mul_le_mul (hV_max s (Ioo_subset_Icc_self hs) z)
        (hpTilde_bnds s (Ioo_subset_Icc_self hs) z).2 hpT_nn hV_max_nn
  have hH₂_meas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (fun z ↦ V s z * pTilde s z)
      (euclideanTorusHaar (dims i)) := fun s hs ↦
    (hVc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨(ht₁.trans hs.1).le, mem_univ _⟩).aestronglyMeasurable.mul
      (hpTilde_meas s (Ioo_subset_Icc_self hs))
  have henv₂_0 : Integrable (fun z ↦ V_max * (pHat i t₁ z + C_T)) (euclideanTorusHaar (dims i)) :=
    (hint_u0.add (integrable_const _)).const_mul V_max
  refine ⟨hasDerivAt_torusHaar_integral_Ioo' henv₂_int
      (fun s hs ↦ henv₂_0.mono' (hH₂_meas s hs)
        (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hH₂_bnd s hs z))
      hH₂_meas hG₂'_meas hG₂'_bound
      (fun r hr z ↦ (h.toWeak.hasDerivAt_proximalPotential i (ht₁.trans hr.1) z).mul
        (hpTilde_deriv r hr z)),
    continuousOn_torusHaar_integral_Ioo' henv₂_0 hH₂_meas hH₂_bnd
      (fun s hs z ↦ by
        have hnb : Ici (0 : ℝ) ×ˢ (Set.univ : Set (Dynamics.EuclideanTorus (dims i))) ∈
            𝓝 (s, z) := Filter.mem_of_superset
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₁.trans hs.1, mem_univ z⟩)
          (Set.prod_mono_left Ioi_subset_Ici_self)
        have hV_ca : ContinuousAt (fun r ↦ V r z) s :=
          (hVc.continuousAt hnb).comp (f := fun r : ℝ ↦ (r, z))
            (continuousAt_id.prodMk continuousAt_const)
        exact hV_ca.mul (hpTilde_deriv s hs z).continuousAt),
    continuousOn_torusHaar_integral_Ioo' henv₂_int hG₂'_meas hG₂'_bound fun s hs z ↦ by
      have hs_pos := ht₁.trans hs.1
      have hnb : Ici (0 : ℝ) ×ˢ (Set.univ : Set (Dynamics.EuclideanTorus (dims i))) ∈
          𝓝 (s, z) := Filter.mem_of_superset
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs_pos, mem_univ z⟩)
        (Set.prod_mono_left Ioi_subset_Ici_self)
      have hV_ca : ContinuousAt (fun r ↦ V r z) s :=
        (hVc.continuousAt hnb).comp (f := fun r : ℝ ↦ (r, z))
          (continuousAt_id.prodMk continuousAt_const)
      have hVD_ca : ContinuousAt (fun r ↦ VDot r z) s :=
        (hVDotc.continuousAt hnb).comp (f := fun r : ℝ ↦ (r, z))
          (continuousAt_id.prodMk continuousAt_const)
      exact (hVD_ca.mul (hpTilde_deriv s hs z).continuousAt).add
        (hV_ca.mul ((h.toWeak.α_cont.continuousAt (Ici_mem_nhds hs_pos)).mul
          ((h.p_hasDerivAt i hs_pos z).continuousAt.sub (hpTilde_deriv s hs z).continuousAt)))⟩

/-- Exact time derivative of $t \mapsto \mathcal{H}(\hat{\nu}_t^i \mid \rho_t^i)$ along a regular
time-averaged flow: log-ratio averaging flux, cross-interaction drift variation, and
annealing temperature variation. -/
@[expose] def averagedEntropyDissipationRHS (I : PairwiseInteraction K dims)
    (τ α : ℝ → ℝ) (p pHat : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ)
    (i : Fin K) (t : ℝ) : ℝ :=
  let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s);
  let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s);
  (α t * ∫ z, Real.log (pHat i t z /
      proximalGibbsDensity (τ t) (proximalPotential I νHat t i) z) *
      (p i t z - pHat i t z) ∂euclideanTorusHaar (dims i) +
    (α t / τ t) * ∑ j ∈ Finset.univ.erase i,
      (∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z ∂νHat i t -
        ∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
          ∂proximalRefMeasure I τ νHat t i)) +
    (deriv τ t / τ t ^ 2) *
      (∫ z, proximalPotential I νHat t i z ∂proximalRefMeasure I τ νHat t i -
        ∫ z, proximalPotential I νHat t i z ∂νHat i t)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.averagedEntropyDissipationRHS`. -/
lemma averagedEntropyDissipationRHS_def (I : PairwiseInteraction K dims)
    (τ α : ℝ → ℝ) (p pHat : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ)
    (i : Fin K) (t : ℝ) :
    averagedEntropyDissipationRHS I τ α p pHat i t =
      (let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s);
      let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s);
      (α t * ∫ z, Real.log (pHat i t z /
          proximalGibbsDensity (τ t) (proximalPotential I νHat t i) z) *
          (p i t z - pHat i t z) ∂euclideanTorusHaar (dims i) +
        (α t / τ t) * ∑ j ∈ Finset.univ.erase i,
          (∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z ∂νHat i t -
            ∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
              ∂proximalRefMeasure I τ νHat t i)) +
        (deriv τ t / τ t ^ 2) *
          (∫ z, proximalPotential I νHat t i z ∂proximalRefMeasure I τ νHat t i -
            ∫ z, proximalPotential I νHat t i z ∂νHat i t)) := rfl

private lemma hasDerivAt_klDiv_proximalRefMeasure_nuHat_aux {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    let H := fun t ↦ (InformationTheory.klDiv (νHat i t) (proximalRefMeasure I τ νHat t i)).toReal
    (∀ t ∈ Ioo t₁ t₂, HasDerivAt H (averagedEntropyDissipationRHS I τ α p pHat i t) t) ∧
      ContinuousOn (averagedEntropyDissipationRHS I τ α p pHat i) (Ioo t₁ t₂) := by
  intro νHat H
  let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s)
  have hZ := hasDerivAt_partition_proximalRefMeasure h.toWeak h.τ_contDiff i ht₁ ht₁₂
  let V : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦ proximalPotential I νHat s i z
  let VDot : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦
    α s * ∑ j ∈ Finset.univ.erase i, signedInteractionStar (I.pot i j) (ν j s) (νHat j s) z
  let Z : ℝ → ℝ := fun s ↦ ∫ z, Real.exp (-V s z / τ s) ∂euclideanTorusHaar (dims i)
  let pTilde : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦
    Real.exp (-(cumAvgRate α s - cumAvgRate α t₁)) * pHat i t₁ z +
      ∫ r in t₁..s, α r * Real.exp (-(cumAvgRate α s - cumAvgRate α r)) * p i r z
  obtain ⟨c_tilde, C_T, p_max, α_max, hc_tilde_pos, hC_T_nn, hp_max_nn, hα_max_nn,
    hp_max, hα_max, hpTilde_ae, hpTilde_bnds, hpTilde_deriv, hpTilde_meas⟩ :=
    duhamel_rep_properties h i ht₁ ht₁₂
  obtain ⟨henv₁_int, hG₁'_meas, hG₁'_bound, hH₁_deriv, hG₁'_cont⟩ :=
    hasDerivAt_entropy_nuHat h i ht₁ ht₁₂ hc_tilde_pos hC_T_nn hp_max_nn hα_max_nn hp_max hα_max
      pTilde hpTilde_ae hpTilde_bnds hpTilde_deriv hpTilde_meas
  obtain ⟨hH₂_deriv, hH₂_cont, hG₂'_cont⟩ :=
    hasDerivAt_potential_nuHat h i ht₁ ht₁₂ hc_tilde_pos hα_max_nn hp_max hα_max
      pTilde hpTilde_bnds hpTilde_deriv hpTilde_meas
  have hVc := continuousOn_proximalPotential_prod h.toWeak i
  have hVDotc := continuousOn_proximalPotentialDot_prod h.toWeak i
  obtain ⟨V_max, _, hV_max⟩ := compact_abs_max' ht₁₂.le
    (hVc.mono (Set.prod_mono_left fun _ hs ↦ ht₁.le.trans hs.1)) inferInstance
  obtain ⟨VDot_max, _, hVDot_max⟩ := compact_abs_max' ht₁₂.le
    (hVDotc.mono (Set.prod_mono_left fun _ hs ↦ ht₁.le.trans hs.1)) inferInstance
  let H₁ : ℝ → ℝ := fun s ↦ ∫ z, pTilde s z * Real.log (pTilde s z) ∂euclideanTorusHaar (dims i)
  let G₁' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ :=
    fun s z ↦ (Real.log (pTilde s z) + 1) * (α s * (p i s z - pTilde s z))
  let H₂ : ℝ → ℝ := fun s ↦ ∫ z, V s z * pTilde s z ∂euclideanTorusHaar (dims i)
  let G₂' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ :=
    fun s z ↦ VDot s z * pTilde s z + V s z * (α s * (p i s z - pTilde s z))
  have hH_eq : EqOn H (fun s ↦ H₁ s + (τ s)⁻¹ * H₂ s + Real.log (Z s)) (Ioo t₁ t₂) := fun s hs ↦ by
    have hs_pos := ht₁.trans hs.1; have hs_cc := Ioo_subset_Icc_self hs
    have hmeas_eq : (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ pTilde s) =
        νHat i s := withDensity_congr_ae ((hpTilde_ae s hs_cc).mono fun z hz ↦ by
      change ENNReal.ofReal (pTilde s z) = ENNReal.ofReal (pHat i s z)
      exact congrArg ENNReal.ofReal hz)
    dsimp only [H, H₁, H₂, Z]
    rw [← hmeas_eq]
    exact klDiv_withDensity_proximalRefMeasure_eq h i hs_pos
      (fun z ↦ (lt_of_lt_of_le hc_tilde_pos (hpTilde_bnds s hs_cc z).1).le)
      ((h.pHat_integrable i hs_pos).congr (hpTilde_ae s hs_cc).symm)
      ((h.pHat_mul_log_integrable i hs_pos).congr
        ((hpTilde_ae s hs_cc).symm.mono fun z hz ↦ by dsimp only; rw [hz]))
      (Or.inr hmeas_eq)
  have hZ_pos : ∀ s ∈ Ioo t₁ t₂, 0 < Z s := fun s hs ↦ by
    let _ (j : Fin K) : IsProbabilityMeasure (νHat j s) :=
      h.toWeak.prob_νHat j (ht₁.trans hs.1).le
    exact integral_exp_neg_div_pos_of_continuous (τ s)
      (isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i).continuous
  have h_raw_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt
      (fun s ↦ H₁ s + (τ s)⁻¹ * H₂ s + Real.log (Z s))
      ((∫ z, G₁' t z ∂euclideanTorusHaar (dims i)) +
        ((-(deriv τ t / τ t ^ 2)) * H₂ t + (τ t)⁻¹ * ∫ z, G₂' t z ∂euclideanTorusHaar (dims i)) +
        (∫ z, Real.exp (-V t z / τ t) * (-(VDot t z * τ t - V t z * deriv τ t) / τ t ^ 2)
          ∂euclideanTorusHaar (dims i)) / Z t) t :=
    fun t ht ↦ by
      have ht_pos := ht₁.trans ht.1
      have hτd :=
        (hasDerivAt_τ_of_contDiffOn' h.τ_contDiff ht_pos).inv (h.toWeak.τ_pos ht_pos.le).ne'
      exact ((hH₁_deriv t ht).add ((hτd.mul (hH₂_deriv t ht)).congr_deriv
        (by simp only [Pi.inv_apply]; ring))).add ((hZ.1 t ht).log (hZ_pos t ht).ne')
  have h_eq_H' : ∀ t ∈ Ioo t₁ t₂,
      ((∫ z, G₁' t z ∂euclideanTorusHaar (dims i)) +
        ((-(deriv τ t / τ t ^ 2)) * H₂ t + (τ t)⁻¹ * ∫ z, G₂' t z ∂euclideanTorusHaar (dims i)) +
        (∫ z, Real.exp (-V t z / τ t) *
          (-(VDot t z * τ t - V t z * deriv τ t) / τ t ^ 2) ∂euclideanTorusHaar (dims i)) / Z t) =
      averagedEntropyDissipationRHS I τ α p pHat i t := fun t ht ↦ by
    have ht_pos := ht₁.trans ht.1; have ht_cc := Ioo_subset_Icc_self ht
    have hτ_pos := h.toWeak.τ_pos ht_pos.le
    let _ (j : Fin K) : IsProbabilityMeasure (ν j t) := h.toWeak.prob_ν j ht_pos.le
    let _ (j : Fin K) : IsProbabilityMeasure (νHat j t) := h.toWeak.prob_νHat j ht_pos.le
    have hp_cd := h.p_contDiff i ht_pos
    have hV_cd : IsTorusContDiff 2 (V t) :=
      isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i
    let q_t := proximalGibbsDensity (τ t) (V t)
    have hq_cd : IsTorusContDiff 2 q_t := isTorusContDiff_proximalGibbsDensity hV_cd
    have hq_pos : ∀ z, 0 < q_t z := proximalGibbsDensity_pos_of_continuous (τ t) hV_cd.continuous
    have hZt_pos := hZ_pos t ht
    have hae := hpTilde_ae t ht_cc
    have hint_diff : Integrable (fun z ↦ α t * (p i t z - pHat i t z))
        (euclideanTorusHaar (dims i)) :=
      (hp_cd.integrable_euclideanTorusHaar.sub (h.pHat_integrable i ht_pos)).const_mul _
    have hint_zero : ∫ z, α t * (p i t z - pHat i t z) ∂euclideanTorusHaar (dims i) = 0 := by
      have hp_mass : ∫ z, p i t z ∂euclideanTorusHaar (dims i) = 1 :=
        integral_density_eq_one (fun z ↦ (h.p_pos i ht_pos z).le)
          hp_cd.integrable_euclideanTorusHaar inferInstance
      have hpHat_mass : ∫ z, pHat i t z ∂euclideanTorusHaar (dims i) = 1 :=
        integral_density_eq_one (h.pHat_nonneg i ht_pos) (h.pHat_integrable i ht_pos) inferInstance
      rw [integral_const_mul, integral_sub hp_cd.integrable_euclideanTorusHaar
        (h.pHat_integrable i ht_pos), hp_mass, hpHat_mass, sub_self, mul_zero]
    have hG₁_ae : (fun z ↦ G₁' t z) =ᵐ[euclideanTorusHaar (dims i)] fun z ↦
        Real.log (pHat i t z) * (α t * (p i t z - pHat i t z)) + α t * (p i t z - pHat i t z) := by
      filter_upwards [hae] with z hz; dsimp only [G₁', pTilde] at hz ⊢; rw [hz]; ring
    have hint_G₁ : Integrable (fun z ↦ Real.log (pHat i t z) * (α t * (p i t z - pHat i t z)))
        (euclideanTorusHaar (dims i)) := by
      have hint1 : Integrable (G₁' t) (euclideanTorusHaar (dims i)) :=
        henv₁_int.mono' (hG₁'_meas t ht) (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact hG₁'_bound t ht z)
      exact ((hint1.congr hG₁_ae).sub hint_diff).congr
        (.of_forall fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    have hG₁_eq : ∫ z, G₁' t z ∂euclideanTorusHaar (dims i) =
        ∫ z, Real.log (pHat i t z) * (α t * (p i t z - pHat i t z))
          ∂euclideanTorusHaar (dims i) := by
      rw [integral_congr_ae hG₁_ae, integral_add hint_G₁ hint_diff, hint_zero, add_zero]
    have hG₂_ae : (fun z ↦ (τ t)⁻¹ * G₂' t z) =ᵐ[euclideanTorusHaar (dims i)] fun z ↦
        (τ t)⁻¹ * (VDot t z * pHat i t z) +
          (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)) := by
      filter_upwards [hae] with z hz; dsimp only [G₂', pTilde] at hz ⊢; rw [hz]; ring
    have hint_VDpH : Integrable (fun z ↦ (τ t)⁻¹ * (VDot t z * pHat i t z))
        (euclideanTorusHaar (dims i)) := by
      refine (h.pHat_integrable i ht_pos).const_mul (|(τ t)⁻¹| * VDot_max) |>.mono'
        (aestronglyMeasurable_const.mul ((hVDotc.comp_continuous (continuous_const.prodMk
          continuous_id) fun _ ↦ ⟨ht_pos.le, mem_univ _⟩).aestronglyMeasurable.mul
          (h.pHat_integrable i ht_pos).aestronglyMeasurable)) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h.pHat_nonneg i ht_pos z)]
      have hVD : |VDot t z| ≤ VDot_max := hVDot_max t ht_cc z
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hVD (h.pHat_nonneg i ht_pos z)) (abs_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm
    have hint_VpDiff : Integrable (fun z ↦ (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)))
        (euclideanTorusHaar (dims i)) := by
      refine ((hp_cd.integrable_euclideanTorusHaar.add (h.pHat_integrable i ht_pos)).const_mul
        (|(τ t)⁻¹| * V_max * |α t|)).mono'
        ((aestronglyMeasurable_const.mul hV_cd.continuous.aestronglyMeasurable).mul
          (aestronglyMeasurable_const.mul (hp_cd.continuous.aestronglyMeasurable.sub
            (h.pHat_integrable i ht_pos).aestronglyMeasurable))) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      calc |(τ t)⁻¹| * |V t z| * (|α t| * |p i t z - pHat i t z|)
          ≤ |(τ t)⁻¹| * V_max * (|α t| * (p i t z + pHat i t z)) := by
            gcongr
            · exact hV_max t ht_cc z
            · exact (abs_sub _ _).trans (by rw [abs_of_pos (h.p_pos i ht_pos z),
                abs_of_nonneg (h.pHat_nonneg i ht_pos z)])
        _ = |(τ t)⁻¹| * V_max * |α t| * (p i t z + pHat i t z) := by ring
    have hG₂_eq : (τ t)⁻¹ * ∫ z, G₂' t z ∂euclideanTorusHaar (dims i) =
        (τ t)⁻¹ * ∫ z, VDot t z * pHat i t z ∂euclideanTorusHaar (dims i) +
        ∫ z, (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)) ∂euclideanTorusHaar (dims i) := by
      rw [← integral_const_mul, integral_congr_ae hG₂_ae, integral_add hint_VDpH hint_VpDiff,
        integral_const_mul]
    have hlog_add_eq : ∫ z, Real.log (pHat i t z) * (α t * (p i t z - pHat i t z))
          ∂euclideanTorusHaar (dims i) +
        ∫ z, (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)) ∂euclideanTorusHaar (dims i) =
        α t * ∫ z, Real.log (pHat i t z / q_t z) * (p i t z - pHat i t z)
          ∂euclideanTorusHaar (dims i) := by
      have hint_zero2 : ∫ z, Real.log (Z t) * (α t * (p i t z - pHat i t z))
          ∂euclideanTorusHaar (dims i) = 0 := by rw [integral_const_mul, hint_zero, mul_zero]
      have h_mul_eq : (fun z ↦ Real.log (pHat i t z) * (α t * (p i t z - pHat i t z)) +
            (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)) +
            Real.log (Z t) * (α t * (p i t z - pHat i t z))) =ᵐ[euclideanTorusHaar (dims i)]
          fun z ↦ α t * (Real.log (pHat i t z / q_t z) * (p i t z - pHat i t z)) := by
        filter_upwards [hae] with z hz
        have hpHat_pos : 0 < pHat i t z := by
          rw [← hz]; exact lt_of_lt_of_le hc_tilde_pos (hpTilde_bnds t ht_cc z).1
        have hlog_q : Real.log (q_t z) = -(V t z / τ t) - Real.log (Z t) := by
          dsimp only [q_t, proximalGibbsDensity_apply, Z]
          rw [Real.log_div (Real.exp_pos _).ne' hZt_pos.ne', Real.log_exp, neg_div]
        rw [Real.log_div hpHat_pos.ne' (hq_pos z).ne', hlog_q]
        field_simp [hτ_pos.ne']; ring
      have hsum_int : ∫ z, Real.log (pHat i t z) * (α t * (p i t z - pHat i t z))
            ∂euclideanTorusHaar (dims i) +
          ∫ z, (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)) ∂euclideanTorusHaar (dims i) =
          ∫ z, (Real.log (pHat i t z) * (α t * (p i t z - pHat i t z)) +
            (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z))) +
            Real.log (Z t) * (α t * (p i t z - pHat i t z)) ∂euclideanTorusHaar (dims i) := by
        rw [← integral_add hint_G₁ hint_VpDiff, ← add_zero (∫ _, _ ∂_), ← hint_zero2,
          ← integral_add (f := fun z ↦ Real.log (pHat i t z) * (α t * (p i t z - pHat i t z)) +
            (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)))
            (g := fun z ↦ Real.log (Z t) * (α t * (p i t z - pHat i t z)))
            (hint_G₁.add hint_VpDiff) (hint_diff.const_mul (Real.log (Z t)))]
      rw [hsum_int, integral_congr_ae h_mul_eq, integral_const_mul]
    have hV_int_νHat : H₂ t = ∫ z, V t z ∂νHat i t := by
      calc H₂ t = ∫ z, V t z * pHat i t z ∂euclideanTorusHaar (dims i) :=
            integral_congr_ae (hae.mono fun z hz ↦ by dsimp only [H₂, pTilde] at hz ⊢; rw [hz])
        _ = ∫ z, V t z ∂νHat i t := (integral_withDensity_ofReal_mul
            (h.pHat_integrable i ht_pos).aestronglyMeasurable (h.pHat_nonneg i ht_pos)).symm
    have hV_int_ρ : ∫ z, V t z * q_t z ∂euclideanTorusHaar (dims i) =
        ∫ z, V t z ∂proximalRefMeasure I τ νHat t i := by
      rw [proximalRefMeasure_apply, proximalGibbs_eq_withDensity]
      exact (integral_withDensity_ofReal_mul hq_cd.continuous.aestronglyMeasurable
        fun z ↦ (hq_pos z).le).symm
    have hVDot_int_νHat : ∫ z, VDot t z * pHat i t z ∂euclideanTorusHaar (dims i) =
        ∫ z, VDot t z ∂νHat i t :=
      (integral_withDensity_ofReal_mul (h.pHat_integrable i ht_pos).aestronglyMeasurable
        (h.pHat_nonneg i ht_pos)).symm
    have hVDot_int_ρ : ∫ z, VDot t z * q_t z ∂euclideanTorusHaar (dims i) =
        ∫ z, VDot t z ∂proximalRefMeasure I τ νHat t i := by
      rw [proximalRefMeasure_apply, proximalGibbs_eq_withDensity]
      exact (integral_withDensity_ofReal_mul hq_cd.continuous.aestronglyMeasurable
        fun z ↦ (hq_pos z).le).symm
    rw [hG₁_eq, hG₂_eq, div_partition_proximalRefMeasure_eq h.toWeak i ht_pos,
      hVDot_int_νHat, hVDot_int_ρ, hV_int_νHat, hV_int_ρ]
    calc (∫ z, Real.log (pHat i t z) * (α t * (p i t z - pHat i t z))
            ∂euclideanTorusHaar (dims i)) +
          ((-(deriv τ t / τ t ^ 2)) * ∫ z, V t z ∂νHat i t +
            ((τ t)⁻¹ * ∫ z, VDot t z ∂νHat i t +
              ∫ z, (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)) ∂euclideanTorusHaar (dims i))) +
          (-((τ t)⁻¹ * ∫ z, VDot t z ∂proximalRefMeasure I τ νHat t i) +
            (deriv τ t / τ t ^ 2) * ∫ z, V t z ∂proximalRefMeasure I τ νHat t i)
        = (∫ z, Real.log (pHat i t z) * (α t * (p i t z - pHat i t z))
              ∂euclideanTorusHaar (dims i) +
            ∫ z, (τ t)⁻¹ * V t z * (α t * (p i t z - pHat i t z)) ∂euclideanTorusHaar (dims i)) +
          (τ t)⁻¹ * (∫ z, VDot t z ∂νHat i t - ∫ z, VDot t z ∂proximalRefMeasure I τ νHat t i) +
          (deriv τ t / τ t ^ 2) *
            (∫ z, V t z ∂proximalRefMeasure I τ νHat t i - ∫ z, V t z ∂νHat i t) := by ring
      _ = averagedEntropyDissipationRHS I τ α p pHat i t := by
          rw [averagedEntropyDissipationRHS_def]
          dsimp only [ν, νHat, V, VDot, Z, H₁, G₁', H₂, G₂']
          rw [hlog_add_eq, integral_proximalPotentialDot_sub h.toWeak i ht_pos (νHat i t)]
          ring
  refine ⟨fun t ht ↦ ((h_raw_deriv t ht).congr_deriv (h_eq_H' t ht)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hr ↦ hH_eq hr), ?_⟩
  have hτ_cont : ContinuousOn τ (Icc t₁ t₂) :=
    h.τ_contDiff.continuousOn.mono fun _ hs ↦ ht₁.le.trans hs.1
  have hτ'_cont : ContinuousOn (deriv τ) (Icc t₁ t₂) :=
    (continuousOn_deriv_τ' h.τ_contDiff).mono fun _ hs ↦ ht₁.trans_le hs.1
  have hτ_oo := hτ_cont.mono Ioo_subset_Icc_self
  have hτ'_oo := hτ'_cont.mono Ioo_subset_Icc_self
  have hraw_cont : ContinuousOn (fun t ↦
      (∫ z, G₁' t z ∂euclideanTorusHaar (dims i)) +
        ((-(deriv τ t / τ t ^ 2)) * H₂ t + (τ t)⁻¹ * ∫ z, G₂' t z ∂euclideanTorusHaar (dims i)) +
        (∫ z, Real.exp (-V t z / τ t) *
          (-(VDot t z * τ t - V t z * deriv τ t) / τ t ^ 2) ∂euclideanTorusHaar (dims i)) / Z t)
      (Ioo t₁ t₂) :=
    (hG₁'_cont.add (((hτ'_oo.div (hτ_oo.pow 2) fun t ht ↦ pow_ne_zero 2
      (h.toWeak.τ_pos (ht₁.trans ht.1).le).ne').neg.mul hH₂_cont).add
      ((hτ_oo.inv₀ fun t ht ↦ (h.toWeak.τ_pos (ht₁.trans ht.1).le).ne').mul hG₂'_cont))).add
      (hZ.2.1.div hZ.2.2 fun s hs ↦ (hZ_pos s hs).ne')
  exact hraw_cont.congr fun t ht ↦ (h_eq_H' t ht).symm

/-- **Time-averaged entropy dissipation identity** (`\label{lem:mff-averaged-dissipation}`):
for every `0 < t`, $t \mapsto \mathcal{H}(\hat{\nu}_t^i \mid \rho_t^i)$ is differentiable at `t`
with exact derivative `averagedEntropyDissipationRHS I τ α p pHat i t`. -/
theorem hasDerivAt_klDiv_proximalRefMeasure_nuHat {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) {t : ℝ} (ht : 0 < t) :
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    HasDerivAt
      (fun s ↦ (InformationTheory.klDiv (νHat i s) (proximalRefMeasure I τ νHat s i)).toReal)
      (averagedEntropyDissipationRHS I τ α p pHat i t) t :=
  (hasDerivAt_klDiv_proximalRefMeasure_nuHat_aux h i (half_pos ht)
    ((half_lt_self ht).trans (lt_two_mul_self ht))).1 t
    ⟨half_lt_self ht, lt_two_mul_self ht⟩

/-- Continuity on `(0, ∞)` of the derivative of
$t \mapsto \mathcal{H}(\hat{\nu}_t^i \mid \rho_t^i)$. -/
theorem continuousOn_klDiv_proximalRefMeasure_nuHat {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) :
    ContinuousOn (averagedEntropyDissipationRHS I τ α p pHat i) (Ioi 0) := fun t ht ↦
  ((hasDerivAt_klDiv_proximalRefMeasure_nuHat_aux h i (half_pos ht)
    ((half_lt_self ht).trans (lt_two_mul_self ht))).2 t
      ⟨half_lt_self ht, lt_two_mul_self ht⟩).continuousAt
    (Ioo_mem_nhds (half_lt_self ht) (lt_two_mul_self ht)) |>.continuousWithinAt

/-- **Time-averaged entropy dissipation upper bound** (`\label{lem:mff-averaged-dissipation}`):
splitting $\log(\hat{p}_t^i / q_t^i) = \log(p_t^i / q_t^i) - \log(p_t^i / \hat{p}_t^i)$ and using
$\mathcal{H}(\nu_t^i \mid \hat{\nu}_t^i) \ge 0$ bounds the first term by
$\alpha_t (\mathcal{H}(\nu_t^i \mid \rho_t^i) - \mathcal{H}(\hat{\nu}_t^i \mid \rho_t^i))$. -/
theorem deriv_klDiv_proximalRefMeasure_nuHat_le {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) {t : ℝ} (ht : 0 < t) :
    let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s)
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    averagedEntropyDissipationRHS I τ α p pHat i t ≤
      α t * ((InformationTheory.klDiv (ν i t) (proximalRefMeasure I τ νHat t i)).toReal -
          (InformationTheory.klDiv (νHat i t) (proximalRefMeasure I τ νHat t i)).toReal) +
        (α t / τ t) * ∑ j ∈ Finset.univ.erase i,
          (∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z ∂νHat i t -
            ∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
              ∂proximalRefMeasure I τ νHat t i) +
        (deriv τ t / τ t ^ 2) *
          (∫ z, proximalPotential I νHat t i z ∂proximalRefMeasure I τ νHat t i -
            ∫ z, proximalPotential I νHat t i z ∂νHat i t) := by
  intro ν νHat
  rw [averagedEntropyDissipationRHS_def]
  have hτ_pos := h.toWeak.τ_pos ht.le
  have hα_nn := h.toWeak.α_nonneg ht.le
  let _ (j : Fin K) : IsProbabilityMeasure (ν j t) := h.toWeak.prob_ν j ht.le
  let _ (j : Fin K) : IsProbabilityMeasure (νHat j t) := h.toWeak.prob_νHat j ht.le
  let V := proximalPotential I νHat t i
  have hV_cd : IsTorusContDiff 2 V := isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i
  let q_t := proximalGibbsDensity (τ t) V
  have hq_cd : IsTorusContDiff 2 q_t := isTorusContDiff_proximalGibbsDensity hV_cd
  have hq_pos : ∀ z, 0 < q_t z := proximalGibbsDensity_pos_of_continuous (τ t) hV_cd.continuous
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := h.pHat_lower_bound i ht le_rfl
  have hpHat_pos : ∀ z, 0 < pHat i t z := fun z ↦ lt_of_lt_of_le hc₀_pos (hc₀ t ⟨le_rfl, le_rfl⟩ z)
  have hp_cd := h.p_contDiff i ht; have hp_pos := h.p_pos i ht
  obtain ⟨zmax, _, hzmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hp_cd.continuous.continuousOn
  let p_max := p i t zmax
  have hp_max : ∀ z, p i t z ≤ p_max := fun z ↦ hzmax (mem_univ z)
  have hp_max_nn : 0 ≤ p_max := (hp_pos 0).le.trans (hp_max 0)
  let Z := ∫ z, Real.exp (-V z / τ t) ∂euclideanTorusHaar (dims i)
  have hZ_pos : 0 < Z := integral_exp_neg_div_pos_of_continuous (τ t) hV_cd.continuous
  have hlog_q : ∀ z, Real.log (q_t z) = -((τ t)⁻¹ * V z) - Real.log Z := fun z ↦ by
    dsimp only [q_t, proximalGibbsDensity_apply, Z]
    rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
  have hlog_pHat_int : Integrable (fun z ↦ Real.log (pHat i t z))
      (euclideanTorusHaar (dims i)) := by
    refine ((integrable_const |Real.log c₀|).add (h.pHat_integrable i ht)).mono'
      (Real.measurable_log.comp_aemeasurable
        (h.pHat_integrable i ht).aemeasurable).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hpz_nn := h.pHat_nonneg i ht z
    have hc_pos := abs_nonneg (Real.log c₀)
    refine ⟨?_, ?_⟩
    · have h1 := Real.log_le_log hc₀_pos (hc₀ t ⟨le_rfl, le_rfl⟩ z)
      have hneg := neg_abs_le (Real.log c₀)
      change -(|Real.log c₀| + pHat i t z) ≤ Real.log (pHat i t z)
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (hpHat_pos z)
      change Real.log (pHat i t z) ≤ |Real.log c₀| + pHat i t z
      linarith
  have hp_log_pHat_int : Integrable (fun z ↦ Real.log (pHat i t z) * p i t z)
      (euclideanTorusHaar (dims i)) := by
    refine (hlog_pHat_int.abs.const_mul p_max).mono'
      (hlog_pHat_int.aestronglyMeasurable.mul hp_cd.continuous.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp_pos z)]
    exact (mul_le_mul_of_nonneg_left (hp_max z) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hVZ_cont : Continuous (fun z ↦ (τ t)⁻¹ * V z + Real.log Z) :=
    (continuous_const.mul hV_cd.continuous).add continuous_const
  have hp_log_q_int : Integrable (fun z ↦ Real.log (p i t z / q_t z) * p i t z)
      (euclideanTorusHaar (dims i)) :=
    integrable_torus_of_continuous' <|
      (Real.continuousOn_log.comp_continuous (hp_cd.continuous.div hq_cd.continuous
        fun z ↦ (hq_pos z).ne') fun z ↦ (div_pos (hp_pos z) (hq_pos z)).ne').mul
        hp_cd.continuous
  have hpHat_log_q_int : Integrable (fun z ↦ Real.log (pHat i t z / q_t z) * pHat i t z)
      (euclideanTorusHaar (dims i)) := by
    have heq : (fun z ↦ Real.log (pHat i t z / q_t z) * pHat i t z) =
        fun z ↦ pHat i t z * Real.log (pHat i t z) + ((τ t)⁻¹ * V z + Real.log Z) * pHat i t z := by
      ext z; rw [Real.log_div (hpHat_pos z).ne' (hq_pos z).ne', hlog_q z]; ring
    rw [heq]
    obtain ⟨M_VZ, hM_VZ⟩ := (isCompact_range hVZ_cont.abs).bddAbove
    refine (h.pHat_mul_log_integrable i ht).add
      (((h.pHat_integrable i ht).const_mul (max M_VZ 0)).mono'
        (hVZ_cont.aestronglyMeasurable.mul (h.pHat_integrable i ht).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.pHat_nonneg i ht z)]
    exact mul_le_mul_of_nonneg_right
      ((hM_VZ ⟨z, rfl⟩).trans (le_max_left _ _)) (h.pHat_nonneg i ht z)
  have hp_log_pHat_q_int : Integrable (fun z ↦ Real.log (pHat i t z / q_t z) * p i t z)
      (euclideanTorusHaar (dims i)) := by
    have heq : (fun z ↦ Real.log (pHat i t z / q_t z) * p i t z) =
        fun z ↦ Real.log (pHat i t z) * p i t z + ((τ t)⁻¹ * V z + Real.log Z) * p i t z := by
      ext z; rw [Real.log_div (hpHat_pos z).ne' (hq_pos z).ne', hlog_q z]; ring
    rw [heq]
    exact hp_log_pHat_int.add (integrable_torus_of_continuous' (hVZ_cont.mul hp_cd.continuous))
  have hp_mass : ∫ z, p i t z ∂euclideanTorusHaar (dims i) = 1 :=
    integral_density_eq_one (fun z ↦ (hp_pos z).le) hp_cd.integrable_euclideanTorusHaar
      inferInstance
  have hpHat_mass : ∫ z, pHat i t z ∂euclideanTorusHaar (dims i) = 1 :=
    integral_density_eq_one (h.pHat_nonneg i ht) (h.pHat_integrable i ht) inferInstance
  have hkl_ν : (InformationTheory.klDiv (ν i t) (proximalRefMeasure I τ νHat t i)).toReal =
      ∫ z, Real.log (p i t z / q_t z) * p i t z ∂euclideanTorusHaar (dims i) := by
    rw [klDiv_withDensity_proximalRefMeasure_eq h i ht (fun z ↦ (hp_pos z).le)
      hp_cd.integrable_euclideanTorusHaar
      (integrable_torus_of_continuous' (Real.continuous_mul_log.comp hp_cd.continuous))
      (Or.inl rfl)]
    have hint1 := integrable_torus_of_continuous' (Real.continuous_mul_log.comp hp_cd.continuous)
    have hint2 := integrable_torus_of_continuous'
      (continuous_const.mul (hV_cd.continuous.mul hp_cd.continuous) :
        Continuous fun z ↦ (τ t)⁻¹ * (V z * p i t z))
    have heq : (fun z ↦ Real.log (p i t z / q_t z) * p i t z) = fun z ↦
        (p i t z * Real.log (p i t z) + (τ t)⁻¹ * (V z * p i t z)) + Real.log Z * p i t z := by
      ext z; rw [Real.log_div (hp_pos z).ne' (hq_pos z).ne', hlog_q z]; ring
    rw [heq, integral_add (f := fun z ↦ p i t z * Real.log (p i t z) + (τ t)⁻¹ * (V z * p i t z))
        (g := fun z ↦ Real.log Z * p i t z) (hint1.add hint2)
        (hp_cd.integrable_euclideanTorusHaar.const_mul _),
      integral_add (f := fun z ↦ p i t z * Real.log (p i t z))
        (g := fun z ↦ (τ t)⁻¹ * (V z * p i t z)) hint1 hint2,
      integral_const_mul, integral_const_mul, hp_mass, mul_one]
  have hkl_νHat : (InformationTheory.klDiv (νHat i t) (proximalRefMeasure I τ νHat t i)).toReal =
      ∫ z, Real.log (pHat i t z / q_t z) * pHat i t z ∂euclideanTorusHaar (dims i) := by
    rw [klDiv_withDensity_proximalRefMeasure_eq h i ht (h.pHat_nonneg i ht)
      (h.pHat_integrable i ht) (h.pHat_mul_log_integrable i ht) (Or.inr rfl)]
    have heq : (fun z ↦ Real.log (pHat i t z / q_t z) * pHat i t z) =
        fun z ↦ (pHat i t z * Real.log (pHat i t z) +
          (τ t)⁻¹ * (V z * pHat i t z)) + Real.log Z * pHat i t z := by
      ext z; rw [Real.log_div (hpHat_pos z).ne' (hq_pos z).ne', hlog_q z]; ring
    obtain ⟨M_V, hM_V⟩ := (isCompact_range hV_cd.continuous.abs).bddAbove
    have hint_VpH : Integrable (fun z ↦ (τ t)⁻¹ * (V z * pHat i t z))
        (euclideanTorusHaar (dims i)) := by
      refine ((h.pHat_integrable i ht).const_mul (|(τ t)⁻¹| * max M_V 0)).mono'
        (aestronglyMeasurable_const.mul (hV_cd.continuous.aestronglyMeasurable.mul
          (h.pHat_integrable i ht).aestronglyMeasurable)) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h.pHat_nonneg i ht z)]
      have hVz : |V z| ≤ max M_V 0 := (hM_V ⟨z, rfl⟩).trans (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hVz (h.pHat_nonneg i ht z)) (abs_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm
    rw [heq, integral_add (f := fun z ↦ pHat i t z * Real.log (pHat i t z) +
          (τ t)⁻¹ * (V z * pHat i t z)) (g := fun z ↦ Real.log Z * pHat i t z)
        ((h.pHat_mul_log_integrable i ht).add hint_VpH) ((h.pHat_integrable i ht).const_mul _),
      integral_add (f := fun z ↦ pHat i t z * Real.log (pHat i t z))
        (g := fun z ↦ (τ t)⁻¹ * (V z * pHat i t z)) (h.pHat_mul_log_integrable i ht) hint_VpH,
      integral_const_mul, integral_const_mul, hpHat_mass, mul_one]
  have hgibbs : ∫ z, Real.log (pHat i t z / q_t z) * p i t z ∂euclideanTorusHaar (dims i) ≤
      ∫ z, Real.log (p i t z / q_t z) * p i t z ∂euclideanTorusHaar (dims i) := by
    have hp_le : ∀ z, Real.log (pHat i t z / q_t z) * p i t z ≤
        Real.log (p i t z / q_t z) * p i t z - (p i t z - pHat i t z) := fun z ↦ by
      have hlog_ineq : Real.log (pHat i t z / p i t z) ≤ pHat i t z / p i t z - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hpHat_pos z) (hp_pos z))
      have hsplit : Real.log (pHat i t z / q_t z) =
          Real.log (p i t z / q_t z) + Real.log (pHat i t z / p i t z) := by
        rw [← Real.log_mul (div_pos (hp_pos z) (hq_pos z)).ne'
          (div_pos (hpHat_pos z) (hp_pos z)).ne']
        congr 1; field_simp [(hp_pos z).ne']
      rw [hsplit, add_mul]
      have hmul : Real.log (pHat i t z / p i t z) * p i t z ≤ -(p i t z - pHat i t z) := by
        calc Real.log (pHat i t z / p i t z) * p i t z ≤
              (pHat i t z / p i t z - 1) * p i t z :=
            mul_le_mul_of_nonneg_right hlog_ineq (hp_pos z).le
          _ = -(p i t z - pHat i t z) := by field_simp [(hp_pos z).ne']; ring
      linarith
    calc ∫ z, Real.log (pHat i t z / q_t z) * p i t z ∂euclideanTorusHaar (dims i)
        ≤ ∫ z, (Real.log (p i t z / q_t z) * p i t z - (p i t z - pHat i t z))
            ∂euclideanTorusHaar (dims i) :=
          integral_mono hp_log_pHat_q_int
            (hp_log_q_int.sub (hp_cd.integrable_euclideanTorusHaar.sub (h.pHat_integrable i ht)))
            hp_le
      _ = ∫ z, Real.log (p i t z / q_t z) * p i t z ∂euclideanTorusHaar (dims i) := by
          rw [integral_sub hp_log_q_int
            (hp_cd.integrable_euclideanTorusHaar.sub (h.pHat_integrable i ht))
              (f := fun z ↦ Real.log (p i t z / q_t z) * p i t z)
              (g := fun z ↦ p i t z - pHat i t z),
            integral_sub hp_cd.integrable_euclideanTorusHaar (h.pHat_integrable i ht),
            hp_mass, hpHat_mass, sub_self, sub_zero]
  have hdiff_int : ∫ z, Real.log (pHat i t z / q_t z) * (p i t z - pHat i t z)
        ∂euclideanTorusHaar (dims i) ≤
      (InformationTheory.klDiv (ν i t) (proximalRefMeasure I τ νHat t i)).toReal -
        (InformationTheory.klDiv (νHat i t) (proximalRefMeasure I τ νHat t i)).toReal := by
    rw [show (fun z ↦ Real.log (pHat i t z / q_t z) * (p i t z - pHat i t z)) =
        fun z ↦ Real.log (pHat i t z / q_t z) * p i t z -
          Real.log (pHat i t z / q_t z) * pHat i t z from funext fun z ↦ mul_sub _ _ _,
      integral_sub hp_log_pHat_q_int hpHat_log_q_int, hkl_ν, hkl_νHat]
    exact sub_le_sub_right hgibbs _
  dsimp only
  gcongr

end AveragedEntropyDissipation

end PaperLib.ProbabilityTheory
