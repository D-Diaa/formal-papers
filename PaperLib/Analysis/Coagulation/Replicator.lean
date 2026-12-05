module

public import PaperLib.Analysis.Coagulation.MercerKernel
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import TauCeti.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Replicator Dynamics, Variance Dissipation, Gelation Bounds, and Stationary Profiles

Time-rescaled evolutionary replicator dynamics for the normalized second-moment profile
$p_t(x) = m_2(x, t) / M_2(t)$ of the discrete spatial multiplicative Smoluchowski equation
(`PaperLib.Analysis.Coagulation.Spatial`, `PaperLib.Analysis.Coagulation.MercerKernel`):

1. **Time rescaling and replicator ODE**: `Coagulation.preGelInterval`, `Coagulation.tauRescale`,
   `Coagulation.invTauRescale`, `Coagulation.normProfile`, `Coagulation.alphaPayoff`,
   `Coagulation.hasDerivWithinAt_riccati_of_Ico_sum`, `Coagulation.hasDerivWithinAt_normProfile`,
   `Coagulation.hasDerivWithinAt_normProfile_rescaled`,
   `Coagulation.normProfile_rescaled_le_exp_mul`.
2. **Variance dissipation and sharp Mercer gelation bounds**:
   `Coagulation.hasDerivWithinAt_alphaPayoff_rescaled`,
   `Coagulation.alphaPayoff_rescaled_monotoneOn`, `Coagulation.alphaPayoff_monotoneOn`,
   `Coagulation.inv_M2_bounds`, `Coagulation.mercer_gelationTime_lower_bound`,
   `Coagulation.mercer_gelationTime_upper_bound`,
   `Coagulation.mercer_gelationTime_bounds_compare_kernelInf_kernelSup`.
3. **Stationary profiles and non-gelation**: `Coagulation.IsStationaryProfile`,
   `Coagulation.isStationaryProfile_iff_normProfile_eq`,
   `Coagulation.gelationTime_eq_of_isStationaryProfile`,
   `Coagulation.kernelMulVec_eq_zero_of_kernelQuadForm_eq_zero`,
   `Coagulation.nonGelation_of_alphaPayoff_zero`,
   `Coagulation.isStationaryProfile_uniform_iff_constant_row_sum`,
   `Coagulation.isStochasticMatrix_inv_mul_of_constant_row_sum`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Coagulation

/-! ### Section 3: Time Rescaling, Replicator ODE, Variance Dissipation, and Mercer Bounds -/

section TimeRescale

/-- The pre-gelation time interval $[0, T_{\mathrm{gel}}) \subset \mathbb{R}$. -/
def preGelInterval (T_gel : ℝ≥0∞) : Set ℝ := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_gel}

theorem preGelInterval_def (T_gel : ℝ≥0∞) :
    preGelInterval T_gel = {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T_gel} := rfl

@[simp] lemma preGelInterval_top : preGelInterval ⊤ = Ici 0 := by ext t; simp [preGelInterval_def]

lemma preGelInterval_of_ne_top {T_gel : ℝ≥0∞} (hT : T_gel ≠ ⊤) :
    preGelInterval T_gel = Ico 0 T_gel.toReal := by
  ext t; simp only [preGelInterval_def, Set.mem_ofPred_eq, Set.mem_Ico, and_congr_right_iff]
  exact fun ht ↦ ENNReal.ofReal_lt_iff_lt_toReal ht hT

lemma zero_mem_preGelInterval {T_gel : ℝ≥0∞} (hT : 0 < T_gel) :
    (0 : ℝ) ∈ preGelInterval T_gel := ⟨le_rfl, by simpa using hT⟩

lemma convex_preGelInterval (T_gel : ℝ≥0∞) : Convex ℝ (preGelInterval T_gel) := by
  by_cases hT : T_gel = ⊤
  · subst hT; rw [preGelInterval_top]; exact convex_Ici 0
  · rw [preGelInterval_of_ne_top hT]; exact convex_Ico 0 T_gel.toReal

lemma Icc_subset_preGelInterval {T_gel : ℝ≥0∞} {t : ℝ} (ht : t ∈ preGelInterval T_gel) :
    Icc 0 t ⊆ preGelInterval T_gel := fun _ hs ↦
  ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht.2⟩

lemma preGelInterval_mem_nhds {T_gel : ℝ≥0∞} {t : ℝ} (ht0 : 0 < t)
    (ht : t ∈ preGelInterval T_gel) : preGelInterval T_gel ∈ 𝓝 t := by
  by_cases hT : T_gel = ⊤
  · subst hT; rw [preGelInterval_top]; exact Ici_mem_nhds ht0
  · rw [preGelInterval_of_ne_top hT] at ht ⊢; exact Ico_mem_nhds ht0 ht.2

private lemma exists_gt_mem_preGelInterval {T_gel : ℝ≥0∞} {t : ℝ}
    (ht : t ∈ preGelInterval T_gel) : ∃ T₁ : ℝ, t < T₁ ∧ ENNReal.ofReal T₁ < T_gel := by
  by_cases hT : T_gel = ⊤
  · subst hT; exact ⟨t + 1, by linarith, ENNReal.ofReal_lt_top⟩
  · rw [preGelInterval_of_ne_top hT] at ht; rcases ht with ⟨ht0, htlt⟩
    exact ⟨(t + T_gel.toReal) / 2, by linarith,
      (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hT).2 (by linarith)⟩

lemma hasDerivWithinAt_preGelInterval_of_Ico {f : ℝ → ℝ} {f' : ℝ} {T_gel : ℝ≥0∞} {t : ℝ}
    (ht : t ∈ preGelInterval T_gel)
    (h : ∀ T₁ : ℝ, t < T₁ → ENNReal.ofReal T₁ < T_gel → HasDerivWithinAt f f' (Ico 0 T₁) t) :
    HasDerivWithinAt f f' (preGelInterval T_gel) t := by
  obtain ⟨T₁, htT₁, hT₁⟩ := exists_gt_mem_preGelInterval ht
  exact (h T₁ htT₁ hT₁).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio T₁, isOpen_Iio, htT₁, fun _ hs ↦ ⟨hs.2.1, hs.1⟩⟩)

lemma le_of_forall_mem_preGelInterval_le {T_gel C : ℝ≥0∞}
    (h : ∀ t ∈ preGelInterval T_gel, ENNReal.ofReal t ≤ C) : T_gel ≤ C := by
  by_contra hlt; push Not at hlt
  have hCtop : C ≠ ⊤ := hlt.ne_top
  have hCnn : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  obtain ⟨t, hCt, htT⟩ : ∃ t : ℝ, C.toReal < t ∧ ENNReal.ofReal t < T_gel := by
    by_cases hT : T_gel = ⊤
    · subst hT; exact ⟨max C.toReal 0 + 1,
        by linarith [le_max_left C.toReal 0], ENNReal.ofReal_lt_top⟩
    · have hltR : C.toReal < T_gel.toReal := (ENNReal.toReal_lt_toReal hCtop hT).2 hlt
      exact ⟨(C.toReal + T_gel.toReal) / 2, by linarith,
        (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hT).2 (by linarith)⟩
  have hlt' : C < ENNReal.ofReal t := by
    rwa [← ENNReal.ofReal_toReal hCtop, ENNReal.ofReal_lt_ofReal_iff (hCnn.trans_lt hCt)]
  exact hlt'.not_ge (h t ⟨hCnn.trans hCt.le, htT⟩)

/-- Rescaled time variable $\tau(t) = \int_0^t M_2(s)\,ds$. -/
noncomputable def tauRescale (M2 : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, M2 s

theorem tauRescale_def (M2 : ℝ → ℝ) (t : ℝ) : tauRescale M2 t = ∫ s in (0 : ℝ)..t, M2 s := rfl

@[simp] lemma tauRescale_zero (M2 : ℝ → ℝ) : tauRescale M2 0 = 0 := intervalIntegral.integral_same

/-- Inverse time-rescaling map $t(\tau)$ on $[0, \infty)$ into $[0, T_{\mathrm{gel}})$. -/
noncomputable def invTauRescale (M2 : ℝ → ℝ) (T_gel : ℝ≥0∞) (τ : ℝ) : ℝ :=
  Function.invFunOn (tauRescale M2) (preGelInterval T_gel) τ

theorem invTauRescale_def (M2 : ℝ → ℝ) (T_gel : ℝ≥0∞) (τ : ℝ) :
    invTauRescale M2 T_gel τ = Function.invFunOn (tauRescale M2) (preGelInterval T_gel) τ := rfl

section TauRescaleProps
lemma continuousOn_of_hasDerivWithinAt {f f' : ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t) : ContinuousOn f s :=
  fun t ht ↦ (hf t ht).continuousWithinAt

lemma monotoneOn_of_hasDerivWithinAt_preGel {f f' : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hf : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt f (f' t) (preGelInterval T_gel) t)
    (hf' : ∀ t ∈ preGelInterval T_gel, 0 ≤ f' t) : MonotoneOn f (preGelInterval T_gel) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_preGelInterval T_gel)
    (continuousOn_of_hasDerivWithinAt hf) (fun t ht ↦ (hf t (interior_subset ht)).mono
      interior_subset) fun t ht ↦ hf' t (interior_subset ht)

lemma antitoneOn_of_hasDerivWithinAt_preGel {f f' : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hf : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt f (f' t) (preGelInterval T_gel) t)
    (hf' : ∀ t ∈ preGelInterval T_gel, f' t ≤ 0) : AntitoneOn f (preGelInterval T_gel) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_preGelInterval T_gel)
    (continuousOn_of_hasDerivWithinAt hf) (fun t ht ↦ (hf t (interior_subset ht)).mono
      interior_subset) fun t ht ↦ hf' t (interior_subset ht)

private lemma tauRescale_intervalIntegrable {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hM2 : ContinuousOn M2 (preGelInterval T_gel)) {t : ℝ} (ht : t ∈ preGelInterval T_gel) :
    IntervalIntegrable M2 volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
    (hM2.mono (Icc_subset_preGelInterval ht)).integrableOn_Icc

lemma hasDerivWithinAt_tauRescale {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hM2 : ContinuousOn M2 (preGelInterval T_gel)) {t : ℝ} (ht : t ∈ preGelInterval T_gel) :
    HasDerivWithinAt (tauRescale M2) (M2 t) (preGelInterval T_gel) t := by
  refine hasDerivWithinAt_preGelInterval_of_Ico ht fun T₁ htT₁ hT₁ ↦ ?_
  have hcont : ContinuousOn M2 (Icc 0 T₁) :=
    hM2.mono fun _ hs ↦ ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hT₁⟩
  have hint := tauRescale_intervalIntegrable hM2 ht
  by_cases ht0 : t = 0
  · subst ht0
    have hmem : Icc 0 T₁ ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin.2 ⟨Iio T₁, isOpen_Iio, htT₁, fun _ hs ↦ ⟨hs.2.le, hs.1.le⟩⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0) hint
      ((hcont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc 0).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hcont 0 ⟨le_rfl, htT₁.le⟩).mono_of_mem_nhdsWithin hmem)).mono fun _ hs ↦ hs.1
  · have hmem : Icc 0 T₁ ∈ 𝓝 t := Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0)) htT₁
    have hmeas : StronglyMeasurableAtFilter M2 (𝓝 t) := by
      have h1 := hcont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
      rwa [nhdsWithin_eq_nhds.2 hmem] at h1
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hcont.continuousAt hmem)).hasDerivWithinAt

lemma hasStrictDerivAt_tauRescale {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hM2 : ContinuousOn M2 (preGelInterval T_gel)) {t : ℝ} (ht0 : 0 < t)
    (ht : t ∈ preGelInterval T_gel) : HasStrictDerivAt (tauRescale M2) (M2 t) t := by
  obtain ⟨T₁, htT₁, hT₁⟩ := exists_gt_mem_preGelInterval ht
  have hcont : ContinuousOn M2 (Icc 0 T₁) :=
    hM2.mono fun _ hs ↦ ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hT₁⟩
  have hmeas : StronglyMeasurableAtFilter M2 (𝓝 t) := by
    have h1 := hcont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
    rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht0 htT₁)] at h1
  exact intervalIntegral.integral_hasStrictDerivAt_right (tauRescale_intervalIntegrable hM2 ht)
    hmeas (hM2.continuousAt (preGelInterval_mem_nhds ht0 ht))

lemma tauRescale_strictMonoOn {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hM2_cont : ContinuousOn M2 (preGelInterval T_gel))
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t) :
    StrictMonoOn (tauRescale M2) (preGelInterval T_gel) := by
  intro s hs t ht hst
  have hsub : Icc s t ⊆ preGelInterval T_gel := fun _ hu ↦
    ⟨hs.1.trans hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans_lt ht.2⟩
  have hintst : IntervalIntegrable M2 volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst.le).2 (hM2_cont.mono hsub).integrableOn_Icc
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hintst
    (fun u hu ↦ hM2_pos u (hsub (Ioo_subset_Icc_self hu))) hst
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (tauRescale_intervalIntegrable hM2_cont hs) hintst
  dsimp only [tauRescale]; linarith

lemma tauRescale_nonneg {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 ≤ M2 t) {t : ℝ} (ht : t ∈ preGelInterval T_gel) :
    0 ≤ tauRescale M2 t :=
  intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hM2_pos s (Icc_subset_preGelInterval ht hs)

lemma tauRescale_surjOn_Ici {M2 M2' : ℝ → ℝ} {T_gel : ℝ≥0∞} {B : ℝ}
    (hT_pos : 0 < T_gel) (hM2_0 : 0 < M2 0) (hB : 0 ≤ B)
    (hM2_deriv : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2 (M2' t) (preGelInterval T_gel) t)
    (hM2'_bounds : ∀ t ∈ preGelInterval T_gel, 0 ≤ M2' t ∧ M2' t ≤ B * M2 t ^ 2)
    (h_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0) := by
  have hM2_cont := continuousOn_of_hasDerivWithinAt hM2_deriv
  have hM2_ge : ∀ t ∈ preGelInterval T_gel, M2 0 ≤ M2 t := fun t ht ↦
    (monotoneOn_of_hasDerivWithinAt_preGel hM2_deriv fun s hs ↦ (hM2'_bounds s hs).1)
      (zero_mem_preGelInterval hT_pos) ht ht.1
  have hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t := fun t ht ↦ hM2_0.trans_le (hM2_ge t ht)
  have htau_cont : ContinuousOn (tauRescale M2) (preGelInterval T_gel) :=
    continuousOn_of_hasDerivWithinAt fun t ht ↦ hasDerivWithinAt_tauRescale hM2_cont ht
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0; exact ⟨0, zero_mem_preGelInterval hT_pos, tauRescale_zero M2⟩
  · have hex : ∃ t ∈ preGelInterval T_gel, y ≤ tauRescale M2 t := by
      by_cases hT : T_gel = ⊤
      · subst hT; refine ⟨y / M2 0, ⟨div_nonneg hy hM2_0.le, ENNReal.ofReal_lt_top⟩, ?_⟩
        have hle := intervalIntegral.integral_mono_on (div_nonneg hy hM2_0.le)
          intervalIntegrable_const (tauRescale_intervalIntegrable hM2_cont
            ⟨div_nonneg hy hM2_0.le, ENNReal.ofReal_lt_top⟩) fun s hs ↦
              hM2_ge s (by rw [preGelInterval_top]; exact hs.1)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
        calc y = (y / M2 0) * M2 0 := by field_simp [hM2_0.ne']
          _ ≤ tauRescale M2 (y / M2 0) := hle
      · have hTpos : 0 < T_gel.toReal := ENNReal.toReal_pos hT_pos.ne' hT
        have hlog_le : ∀ t ∈ preGelInterval T_gel,
            Real.log (M2 t) - Real.log (M2 0) ≤ B * tauRescale M2 t := fun t ht ↦ by
          have hg_anti := antitoneOn_of_hasDerivWithinAt_preGel
            (fun s hs ↦ (((hM2_deriv s hs).log (hM2_pos s hs).ne').sub
              ((hasDerivWithinAt_tauRescale hM2_cont hs).const_mul B)).congr (fun _ _ ↦ rfl) rfl)
            fun s hs ↦ by
              rw [sub_nonpos, div_le_iff₀ (hM2_pos s hs)]; nlinarith [(hM2'_bounds s hs).2]
          have hle := hg_anti (zero_mem_preGelInterval hT_pos) ht ht.1
          simp only [Pi.sub_apply, tauRescale_zero, mul_zero, sub_zero] at hle; linarith
        have hev1 : ∀ᶠ t in 𝓝[<] T_gel.toReal,
            Real.log (M2 0) + B * y + 1 ≤ Real.log (M2 t) :=
          tendsto_atTop.1 (Real.tendsto_log_atTop.comp (h_blowup hT)) _
        have hev2 : ∀ᶠ t in 𝓝[<] T_gel.toReal, 0 ≤ t ∧ t < T_gel.toReal :=
          eventually_nhdsWithin_iff.2
            (eventually_of_mem (Ici_mem_nhds hTpos) fun _ ht hlt ↦ ⟨ht, hlt⟩)
        obtain ⟨t, htlog, ht0, htlt⟩ := (hev1.and hev2).exists
        have htmem : t ∈ preGelInterval T_gel := by
          rw [preGelInterval_of_ne_top hT]; exact ⟨ht0, htlt⟩
        have hBy : B * y + 1 ≤ B * tauRescale M2 t := by linarith [hlog_le t htmem, htlog]
        exact ⟨t, htmem, by nlinarith⟩
    obtain ⟨t, htmem, hyle⟩ := hex
    obtain ⟨s, hsIcc, hs_eq⟩ := (intermediate_value_Icc htmem.1
      (htau_cont.mono (Icc_subset_preGelInterval htmem))) ⟨by rw [tauRescale_zero]; exact hy, hyle⟩
    exact ⟨s, Icc_subset_preGelInterval htmem hsIcc, hs_eq⟩

lemma invTauRescale_mem_preGelInterval {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hsurj : SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0)) {τ : ℝ} (hτ : 0 ≤ τ) :
    invTauRescale M2 T_gel τ ∈ preGelInterval T_gel := Function.invFunOn_mem (hsurj hτ)

lemma tauRescale_invTauRescale {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hsurj : SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0)) {τ : ℝ} (hτ : 0 ≤ τ) :
    tauRescale M2 (invTauRescale M2 T_gel τ) = τ := Function.invFunOn_eq (hsurj hτ)

lemma invTauRescale_tauRescale {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hM2_cont : ContinuousOn M2 (preGelInterval T_gel))
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t) {t : ℝ} (ht : t ∈ preGelInterval T_gel) :
    invTauRescale M2 T_gel (tauRescale M2 t) = t :=
  (tauRescale_strictMonoOn hM2_cont hM2_pos).injOn
    (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht (Function.invFunOn_eq ⟨t, ht, rfl⟩)

lemma invTauRescale_zero {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hT : 0 < T_gel)
    (hM2_cont : ContinuousOn M2 (preGelInterval T_gel))
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t) : invTauRescale M2 T_gel 0 = 0 := by
  conv_lhs => rw [← tauRescale_zero M2]
  exact invTauRescale_tauRescale hM2_cont hM2_pos (zero_mem_preGelInterval hT)

lemma invTauRescale_strictMonoOn {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hM2_cont : ContinuousOn M2 (preGelInterval T_gel))
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t)
    (hsurj : SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0)) :
    StrictMonoOn (invTauRescale M2 T_gel) (Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt; by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · have hsame := congrArg (tauRescale M2) heq
    rw [tauRescale_invTauRescale hsurj hτ₁, tauRescale_invTauRescale hsurj hτ₂] at hsame
    exact hlt.ne hsame.symm
  · have hlt' := (tauRescale_strictMonoOn hM2_cont hM2_pos)
      (invTauRescale_mem_preGelInterval hsurj hτ₂) (invTauRescale_mem_preGelInterval hsurj hτ₁) hgt
    rw [tauRescale_invTauRescale hsurj hτ₂, tauRescale_invTauRescale hsurj hτ₁] at hlt'
    exact hlt.asymm hlt'

lemma invTauRescale_image_Ici {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}
    (hM2_cont : ContinuousOn M2 (preGelInterval T_gel))
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t)
    (hsurj : SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0)) :
    invTauRescale M2 T_gel '' Ici 0 = preGelInterval T_gel := by
  ext t
  exact ⟨fun ⟨_, hτ, h⟩ ↦ h ▸ invTauRescale_mem_preGelInterval hsurj hτ,
    fun ht ↦ ⟨tauRescale M2 t, tauRescale_nonneg (fun u hu ↦ (hM2_pos u hu).le) ht,
      invTauRescale_tauRescale hM2_cont hM2_pos ht⟩⟩

lemma invTauRescale_continuousOn {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hT_pos : 0 < T_gel)
    (hM2_cont : ContinuousOn M2 (preGelInterval T_gel))
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t)
    (hsurj : SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0)) :
    ContinuousOn (invTauRescale M2 T_gel) (Ici 0) := by
  have hstrict := invTauRescale_strictMonoOn hM2_cont hM2_pos hsurj
  have himg := invTauRescale_image_Ici hM2_cont hM2_pos hsurj
  intro τ hτ; by_cases hτ0 : τ = 0
  · subst hτ0
    refine hstrict.continuousWithinAt_right_of_image_mem_nhdsWithin
      (self_mem_nhdsWithin : Ici (0 : ℝ) ∈ 𝓝[≥] 0) ?_
    rw [himg, invTauRescale_zero hT_pos hM2_cont hM2_pos]
    by_cases hT : T_gel = ⊤
    · subst hT; rw [preGelInterval_top]; exact self_mem_nhdsWithin
    · rw [preGelInterval_of_ne_top hT]; exact Ico_mem_nhdsGE (ENNReal.toReal_pos hT_pos.ne' hT)
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
    have ht_pos : 0 < invTauRescale M2 T_gel τ := by
      simpa [invTauRescale_zero hT_pos hM2_cont hM2_pos] using hstrict Set.self_mem_Ici hτ hτpos
    exact (hstrict.continuousAt_of_image_mem_nhds (Ici_mem_nhds hτpos) (by
      rw [himg]; exact preGelInterval_mem_nhds ht_pos
        (invTauRescale_mem_preGelInterval hsurj hτ))).continuousWithinAt

lemma hasDerivWithinAt_invTauRescale {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hT_pos : 0 < T_gel)
    (hM2_cont : ContinuousOn M2 (preGelInterval T_gel))
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t)
    (hsurj : SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0)) {τ : ℝ} (hτ : τ ∈ Ici 0) :
    HasDerivWithinAt (invTauRescale M2 T_gel) (M2 (invTauRescale M2 T_gel τ))⁻¹ (Ici 0) τ := by
  set t := invTauRescale M2 T_gel τ
  have ht_mem := invTauRescale_mem_preGelInterval hsurj hτ
  have hmaps : Tendsto (invTauRescale M2 T_gel) (𝓝[Ici 0 \ {τ}] τ)
      (𝓝[preGelInterval T_gel \ {t}] t) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(invTauRescale_continuousOn hT_pos hM2_cont hM2_pos hsurj τ hτ).mono sdiff_subset, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ' hτ'
    refine ⟨invTauRescale_mem_preGelInterval hsurj hτ'.1, fun heq ↦ hτ'.2 ?_⟩
    have := congrArg (tauRescale M2) heq
    rwa [tauRescale_invTauRescale hsurj hτ'.1, tauRescale_invTauRescale hsurj hτ] at this
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (((hasDerivWithinAt_iff_tendsto_slope.1
    (hasDerivWithinAt_tauRescale hM2_cont ht_mem)).comp hmaps).inv₀
      (hM2_pos t ht_mem).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ' hτ'
  have hne_t : invTauRescale M2 T_gel τ' ≠ invTauRescale M2 T_gel τ := fun heq ↦ hτ'.2 <| by
    have := congrArg (tauRescale M2) heq
    rwa [tauRescale_invTauRescale hsurj hτ'.1, tauRescale_invTauRescale hsurj hτ] at this
  dsimp only [Function.comp_apply]
  rw [slope_def_field, slope_def_field, tauRescale_invTauRescale hsurj hτ'.1,
    tauRescale_invTauRescale hsurj hτ]
  have hsub1 : τ' - τ ≠ 0 := sub_ne_zero.2 hτ'.2
  have hsub2 : invTauRescale M2 T_gel τ' - invTauRescale M2 T_gel τ ≠ 0 := sub_ne_zero.2 hne_t
  field_simp

lemma hasStrictDerivAt_invTauRescale {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hT_pos : 0 < T_gel)
    (hM2_cont : ContinuousOn M2 (preGelInterval T_gel))
    (hM2_pos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t)
    (hsurj : SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0)) {τ : ℝ} (hτ : 0 < τ) :
    HasStrictDerivAt (invTauRescale M2 T_gel) (M2 (invTauRescale M2 T_gel τ))⁻¹ τ := by
  set t := invTauRescale M2 T_gel τ; have ht_mem := invTauRescale_mem_preGelInterval hsurj hτ.le
  have ht_pos : 0 < t := by
    simpa [invTauRescale_zero hT_pos hM2_cont hM2_pos] using
      invTauRescale_strictMonoOn hM2_cont hM2_pos hsurj Set.self_mem_Ici hτ.le hτ
  refine (hasStrictDerivAt_tauRescale hM2_cont ht_pos ht_mem).of_local_left_inverse
    ((invTauRescale_continuousOn hT_pos hM2_cont hM2_pos hsurj τ hτ.le).continuousAt
      (Ici_mem_nhds hτ)) (hM2_pos t ht_mem).ne' ?_
  filter_upwards [Ici_mem_nhds hτ] with τ' hτ'; exact tauRescale_invTauRescale hsurj hτ'
end TauRescaleProps
end TimeRescale

section ReplicatorDynamics

variable {S : Type*}

/-- Normalized spatial second-moment profile $p_t(x) = m_2(x, t) / M_2(t)$. -/
noncomputable def normProfile (m2 : ℝ → S → ℝ) (M2 : ℝ → ℝ) (t : ℝ) (x : S) : ℝ :=
  m2 t x / M2 t

theorem normProfile_def (m2 : ℝ → S → ℝ) (M2 : ℝ → ℝ) (t : ℝ) :
    normProfile m2 M2 t = fun x ↦ m2 t x / M2 t := rfl

@[simp, grind =]
theorem normProfile_apply (m2 : ℝ → S → ℝ) (M2 : ℝ → ℝ) (t : ℝ) (x : S) :
    normProfile m2 M2 t x = m2 t x / M2 t := rfl

/-- Time-dependent quadratic payoff $\alpha(t) = \langle p_t, G p_t \rangle$. -/
noncomputable def alphaPayoff (G : S → S → ℝ) (m2 : ℝ → S → ℝ) (M2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  kernelQuadForm G (normProfile m2 M2 t)

theorem alphaPayoff_def (G : S → S → ℝ) (m2 : ℝ → S → ℝ) (M2 : ℝ → ℝ) (t : ℝ) :
    alphaPayoff G m2 M2 t = kernelQuadForm G (normProfile m2 M2 t) := rfl

lemma isProbProfile_normProfile {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {t : ℝ}
    (hm2 : ∀ x, 0 ≤ m2 t x) (hM2_sum : HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 t) :
    IsProbProfile (normProfile m2 M2 t) := by
  refine ⟨fun x ↦ div_nonneg (hm2 x) hM2_pos.le, ?_⟩
  have h := hM2_sum.div_const (M2 t); rwa [div_self hM2_pos.ne'] at h

lemma alphaPayoff_nonneg {G : S → S → ℝ} (hG : ∀ x y, 0 ≤ G x y) {m2 : ℝ → S → ℝ}
    {M2 : ℝ → ℝ} {t : ℝ} (hm2 : ∀ x, 0 ≤ m2 t x) : 0 ≤ alphaPayoff G m2 M2 t :=
  tsum_nonneg fun x ↦ tsum_nonneg fun y ↦ by
    rw [show G x y * normProfile m2 M2 t x * normProfile m2 M2 t y =
      G x y * (m2 t x * m2 t y) / M2 t ^ 2 by simp [normProfile_apply]; ring]
    exact div_nonneg (mul_nonneg (hG x y) (mul_nonneg (hm2 x) (hm2 y))) (sq_nonneg _)

lemma alphaPayoff_mul_sq_eq_tsum_mul_kernelMulVec {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {t : ℝ}
    (hm2 : ∀ x, 0 ≤ m2 t x) (hM2_sum : HasSum (m2 t) (M2 t)) (hM2_ne : M2 t ≠ 0) :
    alphaPayoff G m2 M2 t * M2 t ^ 2 = ∑' x : S, m2 t x * kernelMulVec G (m2 t) x := by
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  have hm2_abs : Summable fun x ↦ |m2 t x| :=
    hM2_sum.summable.congr fun x ↦ (abs_of_nonneg (hm2 x)).symm
  have hp_abs : Summable fun x ↦ |normProfile m2 M2 t x| :=
    (hm2_abs.div_const |M2 t|).congr fun x ↦ by simp [normProfile_apply, abs_div]
  have hrow (x : S) : m2 t x * kernelMulVec G (m2 t) x =
      (normProfile m2 M2 t x * kernelMulVec G (normProfile m2 M2 t) x) * M2 t ^ 2 := by
    have hsum_x : Summable fun y ↦ G x y * m2 t y := summable_kernelMulVec_terms hM hm2_abs x
    have hmul_inv : ∑' y, G x y * (m2 t y * (M2 t)⁻¹) = (∑' y, G x y * m2 t y) * (M2 t)⁻¹ := by
      rw [← Summable.tsum_mul_right (M2 t)⁻¹ hsum_x]
      exact tsum_congr fun y ↦ by ring
    simp only [normProfile_apply, kernelMulVec_apply, div_eq_mul_inv, hmul_inv]
    field_simp [hM2_ne]
  have hs_p : Summable fun x ↦ normProfile m2 M2 t x * kernelMulVec G (normProfile m2 M2 t) x := by
    have hs_m : Summable fun x ↦ m2 t x * kernelMulVec G (m2 t) x :=
      Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hm2 x) (kernelMulVec_nonneg hG.1 hm2 x))
        (fun x ↦ mul_le_mul_of_nonneg_left (by
          calc ∑' y, G x y * m2 t y ≤ ∑' y, B * m2 t y :=
                (summable_kernelMulVec_terms hM hm2_abs x).tsum_le_tsum
                  (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (hm2 y))
                  (hM2_sum.summable.mul_left B)
            _ = B * M2 t := by rw [hM2_sum.summable.tsum_mul_left, hM2_sum.tsum_eq]) (hm2 x))
        (hM2_sum.summable.mul_right (B * M2 t))
    exact (hs_m.div_const (M2 t ^ 2)).congr fun x ↦ by rw [hrow x]; field_simp [hM2_ne]
  rw [alphaPayoff_def, kernelQuadForm_eq_tsum_mul_kernelMulVec hM hp_abs, ← hs_p.tsum_mul_right]
  exact tsum_congr fun x ↦ (hrow x).symm

/-- Bridge from `Ico 0 T₁` local/global second-moment ODEs (`Riccati.lean`) to `preGelInterval`. -/
theorem hasDerivWithinAt_riccati_of_Ico_sum {G : S → S → ℝ} {B : ℝ} {m2 : ℝ → S → ℝ}
    {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞} (hG : IsBoundedNonnegKernel G B)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_Ico : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < T_gel → ∀ t ∈ Ico 0 T₁, ∀ x,
      HasDerivWithinAt (fun s ↦ m2 s x) (m2 t x * kernelMulVec G (m2 t) x) (Ico 0 T₁) t)
    (hM2_Ico : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < T_gel → ∀ t ∈ Ico 0 T₁,
      HasDerivWithinAt M2 (∑' x, m2 t x * kernelMulVec G (m2 t) x) (Ico 0 T₁) t) :
    (∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t) ∧
      (∀ t ∈ preGelInterval T_gel,
        HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t) := by
  refine ⟨fun t ht x ↦ hasDerivWithinAt_preGelInterval_of_Ico ht fun T₁ htT₁ hT₁ ↦
      hm2_Ico T₁ (ht.1.trans_lt htT₁) hT₁ t ⟨ht.1, htT₁⟩ x,
    fun t ht ↦ hasDerivWithinAt_preGelInterval_of_Ico ht fun T₁ htT₁ hT₁ ↦ ?_⟩
  have hT₁_pos : 0 < T₁ := ht.1.trans_lt htT₁
  have hmono : MonotoneOn M2 (Ico 0 T₁) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T₁)
    (fun s hs ↦ (hM2_Ico T₁ hT₁_pos hT₁ s hs).continuousWithinAt)
    (fun s hs ↦ (hM2_Ico T₁ hT₁_pos hT₁ s (interior_subset hs)).mono interior_subset)
    fun s hs ↦ tsum_nonneg fun x ↦ by
      have hs' : s ∈ preGelInterval T_gel :=
        ⟨(interior_subset hs).1, (ENNReal.ofReal_le_ofReal (interior_subset hs).2.le).trans_lt hT₁⟩
      exact mul_nonneg (hm2_nonneg s hs' x) (kernelMulVec_nonneg hG.1 (hm2_nonneg s hs') x)
  have hM2t_pos : 0 < M2 t := hM2_pos.trans_le (hmono ⟨le_rfl, hT₁_pos⟩ ⟨ht.1, htT₁⟩ ht.1)
  exact (hM2_Ico T₁ hT₁_pos hT₁ t ⟨ht.1, htT₁⟩).congr_deriv
    (alphaPayoff_mul_sq_eq_tsum_mul_kernelMulVec hG (hm2_nonneg t ht) (hM2_hasSum t ht)
      hM2t_pos.ne').symm

private lemma nonempty_of_hasSum_pos {α : Type*} {f : α → ℝ} {s : ℝ}
    (hf : HasSum f s) (hs : 0 < s) : Nonempty α := by
  by_contra hemp; have : IsEmpty α := not_nonempty_iff.mp hemp
  linarith [hf.unique hasSum_empty]

private lemma hasDerivWithinAt_tsum_of_uniform_bound {ι : Type*}
    {F F' : ι → ℝ → ℝ} {u : ι → ℝ} {a b τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc a b) (hu : Summable u)
    (hF : ∀ i, ∀ τ ∈ Icc a b, HasDerivWithinAt (F i) (F' i τ) (Icc a b) τ)
    (hF_sum : ∀ τ ∈ Icc a b, Summable fun i ↦ F i τ)
    (hF'_bd : ∀ i, ∀ τ ∈ Icc a b, |F' i τ| ≤ u i) :
    HasDerivWithinAt (fun τ ↦ ∑' i, F i τ) (∑' i, F' i τ₀) (Icc a b) τ₀ := by
  classical
  have hF'_sum (τ : ℝ) (hτ : τ ∈ Icc a b) : Summable fun i ↦ F' i τ :=
    Summable.of_norm_bounded hu fun i ↦ by simpa [Real.norm_eq_abs] using hF'_bd i τ hτ
  have hF_diff (i : ι) (τ : ℝ) (hτ : τ ∈ Icc a b) :
      |F i τ - F i τ₀ - F' i τ₀ * (τ - τ₀)| ≤ 2 * u i * |τ - τ₀| := by
    let g : ℝ → ℝ := fun s ↦ F i s - F' i τ₀ * (s - τ₀)
    have hg_d : ∀ s ∈ Icc a b, HasDerivWithinAt g (F' i s - F' i τ₀) (Icc a b) s :=
      fun s hs ↦ (((hF i s hs).sub (((hasDerivWithinAt_id (x := s) (s := Icc a b)).sub_const
        τ₀).const_mul (F' i τ₀))).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
    have hg_b : ∀ s ∈ Icc a b,
        ‖ContinuousLinearMap.toSpanSingleton ℝ (F' i s - F' i τ₀)‖ ≤ 2 * u i := fun s hs ↦ by
      rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      exact (abs_sub (F' i s) (F' i τ₀)).trans (by linarith [hF'_bd i s hs, hF'_bd i τ₀ hτ₀])
    rw [show F i τ - F i τ₀ - F' i τ₀ * (τ - τ₀) = g τ - g τ₀ by dsimp [g]; ring]
    simpa [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs ↦ (hg_d s hs).hasFDerivWithinAt) hg_b hτ₀ hτ
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.1 hu.hasSum (ε / 4) (by positivity)
  have hAA := hA A Subset.rfl
  have htail : ∑' i : {i : ι // i ∉ A}, u i < ε / 4 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hu.sum_le_tsum A fun i _ ↦
      (abs_nonneg _).trans (hF'_bd i τ₀ hτ₀)))] at hAA
    linarith [hu.sum_add_tsum_subtype_compl A]
  have hfin_tend := Metric.tendsto_nhds.1 (hasDerivWithinAt_iff_tendsto.1
    (HasDerivWithinAt.fun_sum (u := A) fun i _ ↦ hF i τ₀ hτ₀)) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, hfin_tend] with τ hτIcc hτfin
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hτfin ⊢
  by_cases hτeq : τ = τ₀
  · subst hτeq; simpa [Real.norm_eq_abs] using hε
  · have hpos : 0 < |τ - τ₀| := abs_pos.2 (sub_ne_zero.2 hτeq)
    let D : ι → ℝ := fun i ↦ F i τ - F i τ₀ - F' i τ₀ * (τ - τ₀)
    have hD_sum : Summable D :=
      (((hF_sum τ hτIcc).sub (hF_sum τ₀ hτ₀)).sub ((hF'_sum τ₀ hτ₀).mul_right (τ - τ₀))).congr
        fun _ ↦ rfl
    have hsplit : (∑' i, F i τ) - (∑' i, F i τ₀) - (∑' i, F' i τ₀) * (τ - τ₀) =
        (∑ i ∈ A, D i) + (∑' i : {i : ι // i ∉ A}, D i) := by
      rw [show (∑' i, F i τ) - (∑' i, F i τ₀) - (∑' i, F' i τ₀) * (τ - τ₀) = ∑' i, D i by
        rw [← (hF_sum τ hτIcc).tsum_sub (hF_sum τ₀ hτ₀),
          ← (hF'_sum τ₀ hτ₀).tsum_mul_right (τ - τ₀),
          ← ((hF_sum τ hτIcc).sub (hF_sum τ₀ hτ₀)).tsum_sub ((hF'_sum τ₀ hτ₀).mul_right _)],
        ← hD_sum.sum_add_tsum_subtype_compl A]
    have hD_tail_sum : Summable fun i : {i : ι // i ∉ A} ↦ ‖D i‖ := Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun i ↦ by simpa [Real.norm_eq_abs, D] using hF_diff i τ hτIcc)
      ((hu.subtype _).mul_left 2 |>.mul_right |τ - τ₀|)
    have hD_tail_bd : |∑' i : {i : ι // i ∉ A}, D i| ≤
        2 * (∑' i : {i : ι // i ∉ A}, u i) * |τ - τ₀| :=
      (norm_tsum_le_tsum_norm hD_tail_sum).trans <|
        ((hD_tail_sum.congr fun _ ↦ Real.norm_eq_abs _).tsum_le_tsum
          (fun i : {i : ι // i ∉ A} ↦ hF_diff i.1 τ hτIcc)
          ((hu.subtype _).mul_left 2 |>.mul_right |τ - τ₀|)).trans_eq
          (by rw [tsum_mul_right, tsum_mul_left])
    have hfin_bd : |∑ i ∈ A, D i| < (ε / 2) * |τ - τ₀| := by
      rw [show ∑ i ∈ A, D i = (∑ i ∈ A, F i τ) - (∑ i ∈ A, F i τ₀) - (∑ i ∈ A, F' i τ₀) * (τ - τ₀)
        by simp [D, Finset.sum_sub_distrib, Finset.sum_mul]]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (τ - τ₀),
        inv_mul_lt_iff₀ hpos, mul_comm |τ - τ₀|] at hτfin
      exact hτfin
    have htot : |(∑' i, F i τ) - (∑' i, F i τ₀) - (∑' i, F' i τ₀) * (τ - τ₀)| < ε * |τ - τ₀| := by
      rw [hsplit]
      calc |(∑ i ∈ A, D i) + ∑' i : {i : ι // i ∉ A}, D i|
          ≤ |∑ i ∈ A, D i| + |∑' i : {i : ι // i ∉ A}, D i| := abs_add_le _ _
        _ < (ε / 2) * |τ - τ₀| + 2 * (∑' i : {i : ι // i ∉ A}, u i) * |τ - τ₀| :=
            add_lt_add_of_lt_of_le hfin_bd hD_tail_bd
        _ ≤ (ε / 2) * |τ - τ₀| + (ε / 2) * |τ - τ₀| := by gcongr; linarith
        _ = ε * |τ - τ₀| := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (τ - τ₀), inv_mul_lt_iff₀ hpos,
      mul_comm |τ - τ₀|]
    exact htot

section SecondMomentSystem
variable {G : S → S → ℝ} {B : ℝ} {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}

private lemma system_M2_props (hG : IsBoundedNonnegKernel G B) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t) :
    Nonempty S ∧ 0 ≤ B ∧ ContinuousOn M2 (preGelInterval T_gel) ∧
      MonotoneOn M2 (preGelInterval T_gel) ∧ (∀ t ∈ preGelInterval T_gel, 0 < M2 t) ∧
      (∀ t ∈ preGelInterval T_gel, IsProbProfile (normProfile m2 M2 t)) := by
  have hS := nonempty_of_hasSum_pos (hM2_hasSum 0 (zero_mem_preGelInterval hT_pos)) hM2_pos
  have hmono := monotoneOn_of_hasDerivWithinAt_preGel hM2_ode fun t ht ↦
    mul_nonneg (alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg t ht)) (sq_nonneg _)
  have hpos : ∀ t ∈ preGelInterval T_gel, 0 < M2 t := fun t ht ↦
    hM2_pos.trans_le (hmono (zero_mem_preGelInterval hT_pos) ht ht.1)
  exact ⟨hS, hG.nonneg_bound, continuousOn_of_hasDerivWithinAt hM2_ode, hmono, hpos,
    fun t ht ↦ isProbProfile_normProfile (hm2_nonneg t ht) (hM2_hasSum t ht) (hpos t ht)⟩

lemma tauRescale_surjOn_system (hG : IsBoundedNonnegKernel G B) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0) := by
  obtain ⟨_, hB0, _, _, _, hprob⟩ :=
    system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  exact tauRescale_surjOn_Ici hT_pos hM2_pos hB0 hM2_ode (fun t ht ↦
    ⟨mul_nonneg (alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg t ht)) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (kernelQuadForm_le hG (hprob t ht)) (sq_nonneg _)⟩) hM2_blowup

/-- Physical-time replicator ODE on $[0, T_{\mathrm{gel}})$. -/
theorem hasDerivWithinAt_normProfile (hG : IsBoundedNonnegKernel G B) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    {t : ℝ} (ht : t ∈ preGelInterval T_gel) (x : S) :
    HasDerivWithinAt (fun s ↦ normProfile m2 M2 s x) (M2 t * normProfile m2 M2 t x *
      (kernelMulVec G (normProfile m2 M2 t) x - alphaPayoff G m2 M2 t))
      (preGelInterval T_gel) t := by
  obtain ⟨_, _, _, _, hpos, _⟩ := system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hM2t := hpos t ht
  refine ((hm2_ode t ht x).div (hM2_ode t ht) hM2t.ne').congr_deriv ?_
  have hm2_abs : Summable fun y ↦ |m2 t y| :=
    (hM2_hasSum t ht).summable.congr fun y ↦ (abs_of_nonneg (hm2_nonneg t ht y)).symm
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  have hmul : kernelMulVec G (m2 t) x = M2 t * kernelMulVec G (normProfile m2 M2 t) x := by
    have hsum_x : Summable fun y ↦ G x y * m2 t y := summable_kernelMulVec_terms hM hm2_abs x
    have hdiv : kernelMulVec G (m2 t) x / M2 t = kernelMulVec G (normProfile m2 M2 t) x := by
      simp only [kernelMulVec_apply, normProfile_apply, div_eq_mul_inv]
      rw [← Summable.tsum_mul_right (M2 t)⁻¹ hsum_x]
      exact tsum_congr fun y ↦ by ring
    rw [← hdiv]; field_simp [hM2t.ne']
  rw [hmul]; simp only [normProfile_apply]; field_simp [hM2t.ne']

/-- **Replicator ODE in rescaled time $\tau$**: on $[0, \infty)$,
$\frac{d}{d\tau} p_\tau(x) = p_\tau(x)\,\bigl((G p_\tau)(x) - \alpha(\tau)\bigr)$. -/
theorem hasDerivWithinAt_normProfile_rescaled (hG : IsBoundedNonnegKernel G B) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop)
    {τ : ℝ} (hτ : τ ∈ Ici 0) (x : S) :
    HasDerivWithinAt (fun s ↦ normProfile m2 M2 (invTauRescale M2 T_gel s) x)
      (normProfile m2 M2 (invTauRescale M2 T_gel τ) x *
        (kernelMulVec G (normProfile m2 M2 (invTauRescale M2 T_gel τ)) x -
          alphaPayoff G m2 M2 (invTauRescale M2 T_gel τ))) (Ici 0) τ := by
  obtain ⟨_, _, hcont, _, hpos, _⟩ :=
    system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hsurj := tauRescale_surjOn_system hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode hM2_blowup
  have ht_mem := invTauRescale_mem_preGelInterval hsurj hτ
  refine ((hasDerivWithinAt_normProfile hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode
    ht_mem x).comp τ (hasDerivWithinAt_invTauRescale hT_pos hcont hpos hsurj hτ)
    fun s hs ↦ invTauRescale_mem_preGelInterval hsurj hs).congr_deriv ?_
  have hne := (hpos _ ht_mem).ne'; field_simp [hne]

/-- **Gr\"onwall domination**: $p_\tau(x) \le e^{B \tau} p_0(x)$ for all $\tau \ge 0$
and $x \in S$. -/
theorem normProfile_rescaled_le_exp_mul (hG : IsBoundedNonnegKernel G B) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : S) :
    normProfile m2 M2 (invTauRescale M2 T_gel τ) x ≤ normProfile m2 M2 0 x * Real.exp (B * τ) := by
  obtain ⟨_, _, hcont, _, hpos, hprob⟩ :=
    system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hsurj := tauRescale_surjOn_system hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode hM2_blowup
  have hf_deriv : ∀ s ∈ Ici 0, HasDerivWithinAt
      (fun u ↦ normProfile m2 M2 (invTauRescale M2 T_gel u) x)
      (normProfile m2 M2 (invTauRescale M2 T_gel s) x *
        (kernelMulVec G (normProfile m2 M2 (invTauRescale M2 T_gel s)) x -
          alphaPayoff G m2 M2 (invTauRescale M2 T_gel s))) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_normProfile_rescaled hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode
      hM2_blowup hs x
  have hle := TauCeti.le_mul_exp_integral_of_deriv_le_mul hτ
    ((continuousOn_of_hasDerivWithinAt hf_deriv).mono Icc_subset_Ici_self)
    continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hf_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    fun s hs ↦ by
      have hs_mem := invTauRescale_mem_preGelInterval hsurj hs.1.le
      nlinarith [kernelMulVec_le hG (hprob _ hs_mem) x,
        alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg _ hs_mem), (hprob _ hs_mem).nonneg x]
  simpa [invTauRescale_zero hT_pos hcont hpos, mul_comm τ B] using hle

private lemma rescaled_payoff_diff_le (hG : IsBoundedNonnegKernel G B)
    (hsurj : SurjOn (tauRescale M2) (preGelInterval T_gel) (Ici 0))
    (hprob : ∀ t ∈ preGelInterval T_gel, IsProbProfile (normProfile m2 M2 t))
    {s : ℝ} (hs : 0 ≤ s) (x : S) :
    |kernelMulVec G (normProfile m2 M2 (invTauRescale M2 T_gel s)) x -
      alphaPayoff G m2 M2 (invTauRescale M2 T_gel s)| ≤ B := by
  have hps := hprob _ (invTauRescale_mem_preGelInterval hsurj hs)
  have h1 := kernelQuadForm_nonneg hG.1 hps.nonneg; have h2 := kernelQuadForm_le hG hps
  rw [← alphaPayoff_def] at h1 h2
  exact abs_sub_le_iff.2 ⟨by linarith [kernelMulVec_le hG hps x],
    by linarith [kernelMulVec_nonneg hG.1 hps.nonneg x]⟩

/-- **Variance dissipation identity**: for any Mercer kernel $G$,
$\frac{d}{d\tau}\alpha(\tau) = 2 \sum_{x \in S} p_\tau(x)
\bigl((G p_\tau)(x) - \alpha(\tau)\bigr)^2 \ge 0$ for all $\tau \in [0, \infty)$. -/
theorem hasDerivWithinAt_alphaPayoff_rescaled (hG : IsBoundedNonnegKernel G B)
    (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) {τ : ℝ} (hτ : τ ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ alphaPayoff G m2 M2 (invTauRescale M2 T_gel s))
      (2 * ∑' x : S, normProfile m2 M2 (invTauRescale M2 T_gel τ) x *
        (kernelMulVec G (normProfile m2 M2 (invTauRescale M2 T_gel τ)) x -
          alphaPayoff G m2 M2 (invTauRescale M2 T_gel τ)) ^ 2) (Ici 0) τ := by
  obtain ⟨_, hB0, _, _, _, hprob⟩ :=
    system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hsurj := tauRescale_surjOn_system hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode hM2_blowup
  set T := τ + 1
  let pτ : ℝ → S → ℝ := fun s x ↦ normProfile m2 M2 (invTauRescale M2 T_gel s) x
  let ατ : ℝ → ℝ := fun s ↦ alphaPayoff G m2 M2 (invTauRescale M2 T_gel s)
  let p' : ℝ → S → ℝ := fun s x ↦ pτ s x * (kernelMulVec G (pτ s) x - ατ s)
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  have hp_deriv : ∀ s ∈ Ici 0, ∀ x, HasDerivWithinAt (fun u ↦ pτ u x) (p' s x) (Ici 0) s :=
    fun s hs x ↦ hasDerivWithinAt_normProfile_rescaled hG hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup hs x
  have hp'_bd (s : ℝ) (hs : 0 ≤ s) (x : S) : |p' s x| ≤ B * pτ s x := by
    have hnn := (hprob _ (invTauRescale_mem_preGelInterval hsurj hs)).nonneg x
    calc |p' s x| = pτ s x * |kernelMulVec G (pτ s) x - ατ s| := by
          dsimp [p']; rw [abs_mul, abs_of_nonneg hnn]
      _ ≤ pτ s x * B := mul_le_mul_of_nonneg_left (rescaled_payoff_diff_le hG hsurj hprob hs x) hnn
      _ = B * pτ s x := mul_comm _ _
  let F : S × S → ℝ → ℝ := fun z s ↦ (G z.1 z.2 * pτ s z.1) * pτ s z.2
  let F' : S × S → ℝ → ℝ := fun z s ↦ G z.1 z.2 * (p' s z.1 * pτ s z.2 + pτ s z.1 * p' s z.2)
  have hp0 := hprob 0 (zero_mem_preGelInterval hT_pos)
  let u : S × S → ℝ := fun z ↦
    (2 * B ^ 2 * Real.exp (2 * B * T)) * (normProfile m2 M2 0 z.1 * normProfile m2 M2 0 z.2)
  have hu : Summable u := (hp0.summable.mul_of_nonneg hp0.summable hp0.nonneg hp0.nonneg).mul_left _
  have hF_deriv : ∀ z, ∀ s ∈ Icc 0 T, HasDerivWithinAt (F z) (F' z s) (Icc 0 T) s := fun z s hs ↦
    (((hp_deriv s hs.1 z.1).mono Icc_subset_Ici_self).const_mul (G z.1 z.2) |>.mul
      ((hp_deriv s hs.1 z.2).mono Icc_subset_Ici_self)).congr_deriv (by dsimp [F']; ring)
  have hF_sum : ∀ s ∈ Icc 0 T, Summable fun z ↦ F z s := fun s hs ↦
    summable_kernelQuadForm_prod hM
      (hprob _ (invTauRescale_mem_preGelInterval hsurj hs.1)).summable_abs
  have hF'_bd : ∀ z, ∀ s ∈ Icc 0 T, |F' z s| ≤ u z := fun z s hs ↦ by
    have hps := hprob _ (invTauRescale_mem_preGelInterval hsurj hs.1)
    have hpb (y : S) := (normProfile_rescaled_le_exp_mul hG hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup hs.1 y).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hB0)) (hp0.nonneg y))
    have hexp2 : Real.exp (B * T) * Real.exp (B * T) = Real.exp (2 * B * T) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnn1 := hps.nonneg z.1; have hnn2 := hps.nonneg z.2
    have ha1 : |p' s z.1 * pτ s z.2| = |p' s z.1| * pτ s z.2 := by rw [abs_mul, abs_of_nonneg hnn2]
    have ha2 : |pτ s z.1 * p' s z.2| = pτ s z.1 * |p' s z.2| := by rw [abs_mul, abs_of_nonneg hnn1]
    calc |F' z s| = |G z.1 z.2| * |p' s z.1 * pτ s z.2 + pτ s z.1 * p' s z.2| := by
          dsimp [F']; rw [abs_mul]
      _ ≤ B * (|p' s z.1| * pτ s z.2 + pτ s z.1 * |p' s z.2|) :=
          mul_le_mul (hM z.1 z.2) ((abs_add_le _ _).trans_eq (by rw [ha1, ha2])) (abs_nonneg _) hB0
      _ ≤ B * (B * pτ s z.1 * pτ s z.2 + pτ s z.1 * (B * pτ s z.2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
            (hp'_bd s hs.1 z.1) hnn2) (mul_le_mul_of_nonneg_left (hp'_bd s hs.1 z.2) hnn1)) hB0
      _ = 2 * B ^ 2 * (pτ s z.1 * pτ s z.2) := by ring
      _ ≤ 2 * B ^ 2 * ((normProfile m2 M2 0 z.1 * Real.exp (B * T)) *
            (normProfile m2 M2 0 z.2 * Real.exp (B * T))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hpb z.1) (hpb z.2) hnn2
            (mul_nonneg (hp0.nonneg z.1) (Real.exp_pos _).le)) (by positivity)
      _ = u z := by dsimp [u]; rw [← hexp2]; ring
  have hIcc_nhds : Icc 0 T ∈ 𝓝[Ici 0] τ :=
    mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, lt_add_one τ, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
  have hα_eq : ∀ s ∈ Icc 0 T, (∑' z : S × S, F z s) = ατ s := fun s hs ↦
    (kernelQuadForm_eq_tsum_prod hM (hprob _
      (invTauRescale_mem_preGelInterval hsurj hs.1)).summable_abs).symm
  have hα_deriv : HasDerivWithinAt ατ (∑' z : S × S, F' z τ) (Ici 0) τ := by
    refine ((hasDerivWithinAt_tsum_of_uniform_bound ⟨hτ, (lt_add_one τ).le⟩ hu hF_deriv hF_sum
      hF'_bd).mono_of_mem_nhdsWithin hIcc_nhds).congr_of_eventuallyEq ?_
      (hα_eq τ ⟨hτ, (lt_add_one τ).le⟩).symm
    exact eventually_nhdsWithin_iff.2 (eventually_of_mem (Iio_mem_nhds (lt_add_one τ))
      fun s hs hnonneg ↦ (hα_eq s ⟨hnonneg, hs.le⟩).symm)
  refine hα_deriv.congr_deriv ?_
  have hpτ := hprob _ (invTauRescale_mem_preGelInterval hsurj hτ)
  have hpτ1 (x : S) : 0 ≤ pτ τ x := hpτ.nonneg x
  have hprod_sum : Summable fun z : S × S ↦ pτ τ z.1 * pτ τ z.2 :=
    hpτ.summable.mul_of_nonneg hpτ.summable hpτ.nonneg hpτ.nonneg
  have h1_sum : Summable fun z : S × S ↦ G z.1 z.2 * p' τ z.1 * pτ τ z.2 :=
    Summable.of_norm_bounded (hprod_sum.mul_left (B ^ 2)) fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hpτ1 z.2)]
      calc |G z.1 z.2| * |p' τ z.1| * pτ τ z.2 ≤ B * |p' τ z.1| * pτ τ z.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM z.1 z.2)
              (abs_nonneg _)) (hpτ1 z.2)
        _ ≤ B * (B * pτ τ z.1) * pτ τ z.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp'_bd τ hτ z.1) hB0)
              (hpτ1 z.2)
        _ = B ^ 2 * (pτ τ z.1 * pτ τ z.2) := by ring
  have h2_sum : Summable fun z : S × S ↦ G z.1 z.2 * pτ τ z.1 * p' τ z.2 :=
    Summable.of_norm_bounded (hprod_sum.mul_left (B ^ 2)) fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hpτ1 z.1)]
      calc |G z.1 z.2| * pτ τ z.1 * |p' τ z.2| ≤ B * pτ τ z.1 * |p' τ z.2| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM z.1 z.2) (hpτ1 z.1))
              (abs_nonneg _)
        _ ≤ B * pτ τ z.1 * (B * pτ τ z.2) :=
            mul_le_mul_of_nonneg_left (hp'_bd τ hτ z.2) (mul_nonneg hB0 (hpτ1 z.1))
        _ = B ^ 2 * (pτ τ z.1 * pτ τ z.2) := by ring
  have hsplit : ∑' z : S × S, F' z τ = (∑' z : S × S, G z.1 z.2 * p' τ z.1 * pτ τ z.2) +
      (∑' z : S × S, G z.1 z.2 * pτ τ z.1 * p' τ z.2) := by
    rw [← h1_sum.tsum_add h2_sum]; exact tsum_congr fun z ↦ by dsimp [F']; ring
  have hpart1 : ∑' z : S × S, G z.1 z.2 * p' τ z.1 * pτ τ z.2 =
      ∑' x : S, p' τ x * kernelMulVec G (pτ τ) x := by
    rw [h1_sum.tsum_prod]; refine tsum_congr fun x ↦ ?_
    have hsum_x : Summable fun y ↦ G x y * pτ τ y :=
      summable_kernelMulVec_terms hM hpτ.summable_abs x
    rw [kernelMulVec_apply, ← hsum_x.tsum_mul_left (p' τ x)]; exact tsum_congr fun y ↦ by ring
  have hpart2 : ∑' z : S × S, G z.1 z.2 * pτ τ z.1 * p' τ z.2 =
      ∑' x : S, p' τ x * kernelMulVec G (pτ τ) x := by
    rw [← (Equiv.prodComm S S).tsum_eq (fun z : S × S ↦ G z.1 z.2 * pτ τ z.1 * p' τ z.2)]
    have hswap : (fun z : S × S ↦ G z.2 z.1 * pτ τ z.2 * p' τ z.1) =
        fun z : S × S ↦ G z.1 z.2 * p' τ z.1 * pτ τ z.2 := by
      ext z; rw [hGm.symm z.2 z.1]; ring
    simpa [Equiv.prodComm, hswap] using hpart1
  have hp'_sum : Summable (p' τ) := Summable.of_norm_bounded (hpτ.summable.mul_left B) fun x ↦ by
    rw [Real.norm_eq_abs]; exact hp'_bd τ hτ x
  have hp'_mul_sum : Summable fun x : S ↦ p' τ x * kernelMulVec G (pτ τ) x :=
    Summable.of_norm_bounded (hpτ.summable.mul_left (B ^ 2)) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernelMulVec_nonneg hG.1 hpτ.nonneg x)]
      exact (mul_le_mul (hp'_bd τ hτ x) (kernelMulVec_le hG hpτ x)
        (kernelMulVec_nonneg hG.1 hpτ.nonneg x) (mul_nonneg hB0 (hpτ1 x))).trans_eq (by ring)
  have htsum_p' : ∑' x : S, p' τ x = 0 := by
    have h_a : Summable fun x ↦ pτ τ x * kernelMulVec G (pτ τ) x := Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (hpτ.nonneg x) (kernelMulVec_nonneg hG.1 hpτ.nonneg x))
      (fun x ↦ mul_le_mul_of_nonneg_left (kernelMulVec_le hG hpτ x) (hpτ.nonneg x))
      (hpτ.summable.mul_right B)
    rw [show (fun x ↦ p' τ x) = fun x ↦ pτ τ x * kernelMulVec G (pτ τ) x - pτ τ x * ατ τ by
        ext x; dsimp [p']; ring,
      h_a.tsum_sub (hpτ.summable.mul_right (ατ τ)),
      ← kernelQuadForm_eq_tsum_mul_kernelMulVec hM hpτ.summable_abs, hpτ.summable.tsum_mul_right,
      hpτ.tsum_eq_one, one_mul]
    exact sub_self (ατ τ)
  have hvar : ∑' x : S, p' τ x * kernelMulVec G (pτ τ) x =
      ∑' x : S, pτ τ x * (kernelMulVec G (pτ τ) x - ατ τ) ^ 2 := by
    have hsub : ∑' x : S, p' τ x * (kernelMulVec G (pτ τ) x - ατ τ) =
        ∑' x : S, p' τ x * kernelMulVec G (pτ τ) x - (∑' x : S, p' τ x) * ατ τ := by
      rw [show (fun x ↦ p' τ x * (kernelMulVec G (pτ τ) x - ατ τ)) =
          fun x ↦ p' τ x * kernelMulVec G (pτ τ) x - p' τ x * ατ τ by ext x; ring,
        hp'_mul_sum.tsum_sub (hp'_sum.mul_right _), hp'_sum.tsum_mul_right]
    rw [htsum_p', zero_mul, sub_zero] at hsub
    rw [← hsub]; exact tsum_congr fun x ↦ by dsimp [p']; ring
  rw [hsplit, hpart1, hpart2, hvar, two_mul]

/-- Monotonicity of $\alpha$ in rescaled time $\tau \in [0, \infty)$. -/
theorem alphaPayoff_rescaled_monotoneOn (hG : IsBoundedNonnegKernel G B)
    (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    MonotoneOn (fun τ ↦ alphaPayoff G m2 M2 (invTauRescale M2 T_gel τ)) (Ici 0) := by
  have hsurj := tauRescale_surjOn_system hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode hM2_blowup
  obtain ⟨_, _, _, _, hpos, _⟩ := system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hd : ∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ alphaPayoff G m2 M2 (invTauRescale M2 T_gel s))
      (2 * ∑' x : S, normProfile m2 M2 (invTauRescale M2 T_gel τ) x *
        (kernelMulVec G (normProfile m2 M2 (invTauRescale M2 T_gel τ)) x -
          alphaPayoff G m2 M2 (invTauRescale M2 T_gel τ)) ^ 2) (Ici 0) τ :=
    fun τ hτ ↦ hasDerivWithinAt_alphaPayoff_rescaled hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
      hm2_ode hM2_ode hM2_blowup hτ
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (continuousOn_of_hasDerivWithinAt hd)
    (fun τ hτ ↦ (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ ↦ ?_
  have hmem := invTauRescale_mem_preGelInterval hsurj (interior_subset hτ)
  exact mul_nonneg (by norm_num) (tsum_nonneg fun x ↦
    mul_nonneg (div_nonneg (hm2_nonneg _ hmem x) (hpos _ hmem).le) (sq_nonneg _))

/-- Monotonicity of $\alpha(t) = \langle p_t, G p_t \rangle$ on $[0, T_{\mathrm{gel}})$. -/
theorem alphaPayoff_monotoneOn (hG : IsBoundedNonnegKernel G B)
    (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    MonotoneOn (alphaPayoff G m2 M2) (preGelInterval T_gel) := by
  obtain ⟨_, _, hcont, _, hpos, _⟩ :=
    system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hατ := alphaPayoff_rescaled_monotoneOn hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
    hm2_ode hM2_ode hM2_blowup
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hs' := hατ (tauRescale_nonneg (fun u hu ↦ (hpos u hu).le) hs)
      (tauRescale_nonneg (fun u hu ↦ (hpos u hu).le) ht)
      (tauRescale_strictMonoOn hcont hpos hs ht hlt).le
    dsimp only at hs'
    rwa [invTauRescale_tauRescale hcont hpos hs, invTauRescale_tauRescale hcont hpos ht] at hs'

/-- Sharp two-sided bounds on $M_2(t)^{-1}$ for $t \in [0, T_{\mathrm{gel}})$. -/
theorem inv_M2_bounds (hG : IsBoundedNonnegKernel G B) (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop)
    {t : ℝ} (ht : t ∈ preGelInterval T_gel) :
    (M2 0)⁻¹ - mercerAlphaMax G * t ≤ (M2 t)⁻¹ ∧
      (M2 t)⁻¹ ≤ (M2 0)⁻¹ - alphaPayoff G m2 M2 0 * t := by
  obtain ⟨_, _, _, _, hpos, hprob⟩ :=
    system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hα_mono := alphaPayoff_monotoneOn hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode
    hM2_ode hM2_blowup
  have hinv_deriv : ∀ s ∈ preGelInterval T_gel,
      HasDerivWithinAt (fun r ↦ (M2 r)⁻¹) (-alphaPayoff G m2 M2 s) (preGelInterval T_gel) s :=
    fun s hs ↦ ((hM2_ode s hs).inv (hpos s hs).ne').congr_deriv (by
      have hne := (hpos s hs).ne'; field_simp [hne])
  have h1 := (monotoneOn_of_hasDerivWithinAt_preGel
    (fun s hs ↦ ((hinv_deriv s hs).add ((hasDerivWithinAt_id (x := s)
      (s := preGelInterval T_gel)).const_mul (mercerAlphaMax G))).congr (fun _ _ ↦ rfl) rfl)
    fun s hs ↦ by
      have hle := kernelQuadForm_le_mercerAlphaMax hG (hprob s hs)
      rw [← alphaPayoff_def] at hle; simp only [mul_one]; linarith)
    (zero_mem_preGelInterval hT_pos) ht ht.1
  have h2 := (monotoneOn_of_hasDerivWithinAt_preGel
    (fun s hs ↦ (((hasDerivWithinAt_const s _ (M2 0)⁻¹).sub
      ((hasDerivWithinAt_id (x := s) (s := preGelInterval T_gel)).const_mul
        (alphaPayoff G m2 M2 0))).sub (hinv_deriv s hs)).congr (fun _ _ ↦ rfl) rfl)
    fun s hs ↦ by
      have hle := hα_mono (zero_mem_preGelInterval hT_pos) hs hs.1
      simp only [zero_sub, mul_one, sub_neg_eq_add]; linarith)
    (zero_mem_preGelInterval hT_pos) ht ht.1
  simp only [Pi.add_apply, Pi.sub_apply, id_eq, mul_zero, add_zero, sub_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Sharp Mercer gelation lower bound**: $(\alpha_{\max} M_2(0))^{-1} \le T_{\mathrm{gel}}$. -/
theorem mercer_gelationTime_lower_bound (hG : IsBoundedNonnegKernel G B)
    (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    (ENNReal.ofReal (mercerAlphaMax G) * ENNReal.ofReal (M2 0))⁻¹ ≤ T_gel := by
  by_cases hT : T_gel = ⊤
  · subst hT; exact le_top
  · have hTpos : 0 < T_gel.toReal := ENNReal.toReal_pos hT_pos.ne' hT
    have hlim : (M2 0)⁻¹ - mercerAlphaMax G * T_gel.toReal ≤ 0 := le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).mono_left nhdsWithin_le_nhds)
      (tendsto_inv_atTop_zero.comp (hM2_blowup hT))
      (eventually_nhdsWithin_iff.2 (eventually_of_mem (Ici_mem_nhds hTpos) fun t ht hlt ↦
        (inv_M2_bounds hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode hM2_blowup
          (show t ∈ preGelInterval T_gel by rw [preGelInterval_of_ne_top hT]; exact ⟨ht, hlt⟩)).1))
    have hα_pos : 0 < mercerAlphaMax G := by
      rcases (mercerAlphaMax_nonneg hGm).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, sub_zero] at hlim; exact absurd hlim (not_le_of_gt (inv_pos.2 hM2_pos))
      · exact hpos
    have hprod_pos : 0 < mercerAlphaMax G * M2 0 := mul_pos hα_pos hM2_pos
    have hinv_le : (mercerAlphaMax G * M2 0)⁻¹ ≤ T_gel.toReal := by
      rw [inv_le_iff_one_le_mul₀ hprod_pos]
      have : (M2 0)⁻¹ ≤ mercerAlphaMax G * T_gel.toReal := by linarith
      calc 1 = M2 0 * (M2 0)⁻¹ := (mul_inv_cancel₀ hM2_pos.ne').symm
        _ ≤ M2 0 * (mercerAlphaMax G * T_gel.toReal) := mul_le_mul_of_nonneg_left this hM2_pos.le
        _ = T_gel.toReal * (mercerAlphaMax G * M2 0) := by ring
    rw [← ENNReal.ofReal_mul (mercerAlphaMax_nonneg hGm), ← ENNReal.ofReal_inv_of_pos hprod_pos,
      ← ENNReal.ofReal_toReal hT]
    exact ENNReal.ofReal_le_ofReal hinv_le

/-- **Sharp Mercer gelation upper bound**: $T_{\mathrm{gel}} \le (\alpha(0) M_2(0))^{-1}$. -/
theorem mercer_gelationTime_upper_bound (hG : IsBoundedNonnegKernel G B)
    (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    T_gel ≤ (ENNReal.ofReal (alphaPayoff G m2 M2 0) * ENNReal.ofReal (M2 0))⁻¹ := by
  have hα0_nn : 0 ≤ alphaPayoff G m2 M2 0 :=
    alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg 0 (zero_mem_preGelInterval hT_pos))
  rcases hα0_nn.eq_or_lt with hα0 | hαpos
  · simp [← hα0]
  · have hprod_pos : 0 < alphaPayoff G m2 M2 0 * M2 0 := mul_pos hαpos hM2_pos
    rw [← ENNReal.ofReal_mul hα0_nn, ← ENNReal.ofReal_inv_of_pos hprod_pos]
    refine le_of_forall_mem_preGelInterval_le fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨_, _, _, _, hpos, _⟩ := system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
    have hinv_pos := inv_pos.2 (hpos t ht)
    have hle := (inv_M2_bounds hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode
      hM2_blowup ht).2
    have hlt : alphaPayoff G m2 M2 0 * t < (M2 0)⁻¹ := by linarith
    have h1 : alphaPayoff G m2 M2 0 * M2 0 * t < 1 := by
      calc alphaPayoff G m2 M2 0 * M2 0 * t = (alphaPayoff G m2 M2 0 * t) * M2 0 := by ring
        _ < (M2 0)⁻¹ * M2 0 := mul_lt_mul_of_pos_right hlt hM2_pos
        _ = 1 := inv_mul_cancel₀ hM2_pos.ne'
    calc t = (alphaPayoff G m2 M2 0 * M2 0 * t) * (alphaPayoff G m2 M2 0 * M2 0)⁻¹ := by
          field_simp [hprod_pos.ne']
      _ ≤ 1 * (alphaPayoff G m2 M2 0 * M2 0)⁻¹ :=
          mul_le_mul_of_nonneg_right h1.le (inv_nonneg.2 hprod_pos.le)
      _ = (alphaPayoff G m2 M2 0 * M2 0)⁻¹ := one_mul _

/-- Comparison chain between Mercer gelation bounds and uniform kernel bounds. -/
theorem mercer_gelationTime_bounds_compare_kernelInf_kernelSup
    (hG : IsBoundedNonnegKernel G B) (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel,
      HasDerivWithinAt M2 (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    (ENNReal.ofReal (kernelSup G) * ENNReal.ofReal (M2 0))⁻¹ ≤
        (ENNReal.ofReal (mercerAlphaMax G) * ENNReal.ofReal (M2 0))⁻¹ ∧
      (ENNReal.ofReal (mercerAlphaMax G) * ENNReal.ofReal (M2 0))⁻¹ ≤ T_gel ∧
      T_gel ≤ (ENNReal.ofReal (alphaPayoff G m2 M2 0) * ENNReal.ofReal (M2 0))⁻¹ ∧
      (ENNReal.ofReal (alphaPayoff G m2 M2 0) * ENNReal.ofReal (M2 0))⁻¹ ≤
        (ENNReal.ofReal (kernelInf G) * ENNReal.ofReal (M2 0))⁻¹ := by
  have : Nonempty S :=
    nonempty_of_hasSum_pos (hM2_hasSum 0 (zero_mem_preGelInterval hT_pos)) hM2_pos
  have hp0 := isProbProfile_normProfile (hm2_nonneg 0 (zero_mem_preGelInterval hT_pos))
    (hM2_hasSum 0 (zero_mem_preGelInterval hT_pos)) hM2_pos
  refine ⟨ENNReal.inv_le_inv.2 (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mercerAlphaMax_le_kernelSup hG)) _),
    mercer_gelationTime_lower_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode
      hM2_blowup,
    mercer_gelationTime_upper_bound hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode
      hM2_blowup,
    ENNReal.inv_le_inv.2 (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (kernelInf_le_kernelQuadForm hG hp0)) _)⟩

end SecondMomentSystem
end ReplicatorDynamics

/-! ### Section 4: Stationary Profiles and Non-Gelation -/

section StationaryProfiles

variable {S : Type*}

/-- A profile $q : S \to \mathbb{R}$ is stationary for the replicator flow under $G$ if
$q(x)\,\bigl((G q)(x) - \langle q, G q \rangle\bigr) = 0$ for every $x \in S$. -/
def IsStationaryProfile (G : S → S → ℝ) (q : S → ℝ) : Prop :=
  ∀ x : S, q x * (kernelMulVec G q x - kernelQuadForm G q) = 0

theorem isStationaryProfile_def (G : S → S → ℝ) (q : S → ℝ) :
    IsStationaryProfile G q ↔ ∀ x : S, q x * (kernelMulVec G q x - kernelQuadForm G q) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isStationaryProfile_iff (G : S → S → ℝ) (q : S → ℝ) :
    IsStationaryProfile G q ↔ ∀ x : S, q x * (kernelMulVec G q x - kernelQuadForm G q) = 0 :=
  Iff.rfl

section FixedPointSystem

variable {G : S → S → ℝ} {B : ℝ} {m2 : ℝ → S → ℝ} {M2 : ℝ → ℝ} {T_gel : ℝ≥0∞}

private lemma summable_abs_sub {q₁ q₂ : S → ℝ} (hq₁ : Summable fun x ↦ |q₁ x|)
    (hq₂ : Summable fun x ↦ |q₂ x|) : Summable fun x ↦ |q₁ x - q₂ x| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun x ↦ (abs_sub_le (q₁ x) 0 (q₂ x)).trans_eq (by rw [sub_zero, zero_sub, abs_neg]))
    (hq₁.add hq₂)

private lemma continuousOn_normProfile_rescaled (hG : IsBoundedNonnegKernel G B)
    (hT_pos : 0 < T_gel) (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) {T : ℝ} (x : S) :
    ContinuousOn (fun u ↦ normProfile m2 M2 (invTauRescale M2 T_gel u) x) (Icc 0 T) :=
  (continuousOn_of_hasDerivWithinAt fun _ hu ↦ hasDerivWithinAt_normProfile_rescaled hG hT_pos
    hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode hM2_blowup hu x).mono Icc_subset_Ici_self

private lemma continuousOn_kernelMulVec_rescaled (hG : IsBoundedNonnegKernel G B)
    (hT_pos : 0 < T_gel) (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) {T : ℝ} (x : S) :
    ContinuousOn (fun s ↦ kernelMulVec G (normProfile m2 M2 (invTauRescale M2 T_gel s)) x)
      (Icc 0 T) := by
  obtain ⟨_, hB0, _, _, _, hprob⟩ :=
    system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hp0 := hprob 0 (zero_mem_preGelInterval hT_pos)
  have hsurj := tauRescale_surjOn_system hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode hM2_blowup
  have hM : ∀ a b, |G a b| ≤ B := fun a b ↦ (abs_of_nonneg (hG.nonneg a b)).symm ▸ hG.le a b
  have hbd (y : S) (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖G x y * normProfile m2 M2 (invTauRescale M2 T_gel s) y‖ ≤
        B * Real.exp (B * T) * normProfile m2 M2 0 y := by
    have hps := hprob _ (invTauRescale_mem_preGelInterval hsurj hs.1)
    have hp := (normProfile_rescaled_le_exp_mul hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode
      hM2_ode hM2_blowup hs.1 y).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hB0)) (hp0.nonneg y))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hps.nonneg y)]
    calc |G x y| * normProfile m2 M2 (invTauRescale M2 T_gel s) y
        ≤ B * (normProfile m2 M2 0 y * Real.exp (B * T)) :=
          mul_le_mul (hM x y) hp (hps.nonneg y) hB0
      _ = _ := by ring
  exact (tendstoUniformlyOn_tsum (hp0.summable.mul_left _) hbd).continuousOn
    (Filter.Eventually.frequently (Eventually.of_forall fun A : Finset S ↦
      continuousOn_finsetSum A fun y _ ↦ continuousOn_const.mul
        (continuousOn_normProfile_rescaled hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode
          hM2_blowup y)))

/-- **$\ell^1$ Gr\"onwall uniqueness for stationary profiles**: if $p_0$ is stationary, then
$p_t = p_0$ for all $t \in [0, T_{\mathrm{gel}})$, and conversely. -/
theorem isStationaryProfile_iff_normProfile_eq (hG : IsBoundedNonnegKernel G B)
    (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop) :
    IsStationaryProfile G (normProfile m2 M2 0) ↔
      ∀ t ∈ preGelInterval T_gel, ∀ x : S, normProfile m2 M2 t x = normProfile m2 M2 0 x := by
  obtain ⟨_, hB0, hcont, _, hpos, hprob⟩ :=
    system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
  have hsurj := tauRescale_surjOn_system hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode hM2_blowup
  constructor
  · intro hstat t ht x
    set τ₀ := tauRescale M2 t
    have hτ₀ : 0 ≤ τ₀ := tauRescale_nonneg (fun u hu ↦ (hpos u hu).le) ht
    let pτ : ℝ → S → ℝ := fun s y ↦ normProfile m2 M2 (invTauRescale M2 T_gel s) y
    let ατ : ℝ → ℝ := fun s ↦ alphaPayoff G m2 M2 (invTauRescale M2 T_gel s)
    let p₀ : S → ℝ := normProfile m2 M2 0
    have hp0 := hprob 0 (zero_mem_preGelInterval hT_pos)
    let D : ℝ → ℝ := fun s ↦ ∑' y : S, |pτ s y - p₀ y|
    have hD_cont : ContinuousOn D (Icc 0 τ₀) := by
      have hbd (y : S) (s : ℝ) (hs : s ∈ Icc 0 τ₀) :
          ‖|pτ s y - p₀ y|‖ ≤ (Real.exp (B * τ₀) + 1) * p₀ y := by
        have hps := hprob _ (invTauRescale_mem_preGelInterval hsurj hs.1)
        have hp := (normProfile_rescaled_le_exp_mul hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode
          hM2_ode hM2_blowup hs.1 y).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hB0)) (hp0.nonneg y))
        rw [Real.norm_eq_abs, abs_abs]
        calc |pτ s y - p₀ y| ≤ |pτ s y| + |p₀ y| := abs_sub _ _
          _ = pτ s y + p₀ y := by rw [abs_of_nonneg (hps.nonneg y), abs_of_nonneg (hp0.nonneg y)]
          _ ≤ (Real.exp (B * τ₀) + 1) * p₀ y := by linarith
      exact (tendstoUniformlyOn_tsum (hp0.summable.mul_left _) hbd).continuousOn
        (Filter.Eventually.frequently (Eventually.of_forall fun A : Finset S ↦
          continuousOn_finsetSum A fun y _ ↦ ((continuousOn_normProfile_rescaled hG hT_pos
            hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode hM2_blowup y).sub
            continuousOn_const).abs))
    have hα_cont : ContinuousOn ατ (Icc 0 τ₀) :=
      (continuousOn_of_hasDerivWithinAt fun u hu ↦ hasDerivWithinAt_alphaPayoff_rescaled hG hGm
        hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode hM2_blowup hu).mono Icc_subset_Ici_self
    have hD_gron : ∀ s ∈ Icc 0 τ₀, D s ≤ 0 + (4 * B) * ∫ u in 0..s, D u := by
      intro s hs
      have hcont_pτ (y : S) : ContinuousOn (fun u ↦ pτ u y) (Icc 0 s) :=
        (continuousOn_normProfile_rescaled hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode
          hM2_blowup y).mono (Icc_subset_Icc_right hs.2)
      have hcont_rhs (y : S) :
          ContinuousOn (fun u ↦ B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u) (Icc 0 s) :=
        (continuousOn_const.mul ((hcont_pτ y).sub continuousOn_const).abs).add
          (continuousOn_const.mul (hD_cont.mono (Icc_subset_Icc_right hs.2)))
      have hint_rhs (y : S) :
          IntervalIntegrable (fun u ↦ B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2 (hcont_rhs y).integrableOn_Icc
      have h_rhs_le (y : S) (u : ℝ) (hu : u ∈ Icc 0 s) :
          |pτ u y * (kernelMulVec G (pτ u) y - ατ u)| ≤
            B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u := by
        have hpu := hprob _ (invTauRescale_mem_preGelInterval hsurj hu.1)
        have hnn0 : 0 ≤ p₀ y := hp0.nonneg y
        have h1 : |kernelMulVec G (pτ u) y - ατ u| ≤ B :=
          rescaled_payoff_diff_le hG hsurj hprob hu.1 y
        have h2 : |kernelMulVec G (pτ u) y - kernelMulVec G p₀ y| ≤ B * D u :=
          abs_kernelMulVec_sub_le hG hpu.summable_abs hp0.summable_abs y
        have h3 : |ατ u - alphaPayoff G m2 M2 0| ≤ 2 * B * D u :=
          abs_kernelQuadForm_sub_le hG hpu hp0
        have hstat0 : p₀ y * (kernelMulVec G p₀ y - alphaPayoff G m2 M2 0) = 0 := by
          simpa [p₀, alphaPayoff_def] using hstat y
        calc |pτ u y * (kernelMulVec G (pτ u) y - ατ u)|
            = |pτ u y * (kernelMulVec G (pτ u) y - ατ u) -
                p₀ y * (kernelMulVec G p₀ y - alphaPayoff G m2 M2 0)| := by rw [hstat0, sub_zero]
          _ = |(pτ u y - p₀ y) * (kernelMulVec G (pτ u) y - ατ u) + p₀ y *
                ((kernelMulVec G (pτ u) y - kernelMulVec G p₀ y) -
                  (ατ u - alphaPayoff G m2 M2 0))| := by ring_nf
          _ ≤ |(pτ u y - p₀ y) * (kernelMulVec G (pτ u) y - ατ u)| + |p₀ y *
                ((kernelMulVec G (pτ u) y - kernelMulVec G p₀ y) -
                  (ατ u - alphaPayoff G m2 M2 0))| := abs_add_le _ _
          _ = |pτ u y - p₀ y| * |kernelMulVec G (pτ u) y - ατ u| + p₀ y *
                |(kernelMulVec G (pτ u) y - kernelMulVec G p₀ y) -
                  (ατ u - alphaPayoff G m2 M2 0)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hnn0]
          _ ≤ |pτ u y - p₀ y| * B + p₀ y * (B * D u + 2 * B * D u) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h2 h3)) hnn0)
          _ = B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u := by ring
      have h_int_y (y : S) : |pτ s y - p₀ y| ≤
          ∫ u in 0..s, (B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u) := by
        have hcont_f : ContinuousOn (fun u ↦ pτ u y * (kernelMulVec G (pτ u) y - ατ u))
            (Icc 0 s) :=
          (hcont_pτ y).mul (((continuousOn_kernelMulVec_rescaled hG hT_pos hm2_nonneg hM2_hasSum
            hM2_pos hm2_ode hM2_ode hM2_blowup y).mono (Icc_subset_Icc_right hs.2)).sub
            (hα_cont.mono (Icc_subset_Icc_right hs.2)))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hcont_pτ y)
          (fun u hu ↦ (hasDerivWithinAt_normProfile_rescaled hG hT_pos hm2_nonneg hM2_hasSum hM2_pos
            hm2_ode hM2_ode hM2_blowup hu.1.le y).hasDerivAt (Ici_mem_nhds hu.1))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2 hcont_f.integrableOn_Icc)
        have hp0eq : pτ 0 y = p₀ y := by
          dsimp [pτ, p₀]; rw [invTauRescale_zero hT_pos hcont hpos]
        conv_lhs => rw [← hp0eq, ← hftc]
        calc |∫ u in 0..s, pτ u y * (kernelMulVec G (pτ u) y - ατ u)|
            ≤ ∫ u in 0..s, |pτ u y * (kernelMulVec G (pτ u) y - ατ u)| :=
              intervalIntegral.abs_integral_le_integral_abs hs.1
          _ ≤ ∫ u in 0..s, (B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u) :=
              intervalIntegral.integral_mono_on hs.1
                ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2
                  hcont_f.abs.integrableOn_Icc)
                (hint_rhs y) (fun u hu ↦ h_rhs_le y u hu)
      have hD_sum := summable_abs_sub
        (hprob _ (invTauRescale_mem_preGelInterval hsurj hs.1)).summable_abs hp0.summable_abs
      have hfin_le (A : Finset S) : ∑ y ∈ A, |pτ s y - p₀ y| ≤ 4 * B * ∫ u in 0..s, D u := by
        have hint4D : IntervalIntegrable (fun u ↦ 4 * B * D u) volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2
            (continuousOn_const.mul (hD_cont.mono (Icc_subset_Icc_right hs.2))).integrableOn_Icc
        have hint_sumA : IntervalIntegrable
            (fun u ↦ ∑ y ∈ A, (B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u)) volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2
            (continuousOn_finsetSum A fun y _ ↦ hcont_rhs y).integrableOn_Icc
        calc ∑ y ∈ A, |pτ s y - p₀ y|
            ≤ ∑ y ∈ A, ∫ u in 0..s, (B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u) :=
              Finset.sum_le_sum fun y _ ↦ h_int_y y
          _ = ∫ u in 0..s, ∑ y ∈ A, (B * |pτ u y - p₀ y| + 3 * B * p₀ y * D u) :=
              (intervalIntegral.integral_finsetSum fun y _ ↦ hint_rhs y).symm
          _ ≤ ∫ u in 0..s, 4 * B * D u := intervalIntegral.integral_mono_on hs.1
              hint_sumA hint4D fun u hu ↦ by
                have hDu_sum := summable_abs_sub
                  (hprob _ (invTauRescale_mem_preGelInterval hsurj hu.1)).summable_abs
                  hp0.summable_abs
                have hDu_nn : 0 ≤ D u := tsum_nonneg fun _ ↦ abs_nonneg _
                have h1 : ∑ y ∈ A, B * |pτ u y - p₀ y| ≤ B * D u := by
                  rw [← Finset.mul_sum]
                  exact mul_le_mul_of_nonneg_left
                    (hDu_sum.sum_le_tsum A fun _ _ ↦ abs_nonneg _) hB0
                have h2 : ∑ y ∈ A, 3 * B * p₀ y * D u ≤ 3 * B * D u := by
                  rw [show ∑ y ∈ A, 3 * B * p₀ y * D u = (3 * B * D u) * ∑ y ∈ A, p₀ y by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring]
                  exact (mul_le_mul_of_nonneg_left ((hp0.summable.sum_le_tsum A fun y _ ↦
                    hp0.nonneg y).trans_eq hp0.tsum_eq_one) (by positivity)).trans_eq (mul_one _)
                rw [Finset.sum_add_distrib]; linarith
          _ = 4 * B * ∫ u in 0..s, D u := intervalIntegral.integral_const_mul _ _
      have hds := hD_sum.tsum_le_of_sum_le hfin_le
      change D s ≤ 4 * B * ∫ u in 0..s, D u at hds
      linarith
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hD_cont (by positivity) hD_gron τ₀
      ⟨hτ₀, le_rfl⟩
    rw [zero_mul] at hgron
    have hle_x := (summable_abs_sub
      (hprob _ (invTauRescale_mem_preGelInterval hsurj hτ₀)).summable_abs
      hp0.summable_abs).le_tsum x fun _ _ ↦ abs_nonneg _
    have heq : pτ τ₀ x = p₀ x :=
      sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (hle_x.trans hgron) (abs_nonneg _)))
    simpa [pτ, p₀, τ₀, invTauRescale_tauRescale hcont hpos ht] using heq
  · intro hconst x
    have hd := hasDerivWithinAt_normProfile hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hm2_ode hM2_ode
      (zero_mem_preGelInterval hT_pos) x
    have hsame : HasDerivWithinAt (fun s ↦ normProfile m2 M2 s x) 0 (preGelInterval T_gel) 0 :=
      (hasDerivWithinAt_const 0 _ (normProfile m2 M2 0 x)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ hconst s hs x) rfl
    have hud : UniqueDiffWithinAt ℝ (preGelInterval T_gel) 0 := by
      by_cases hT : T_gel = ⊤
      · subst hT; rw [preGelInterval_top]; exact uniqueDiffWithinAt_Ici 0
      · rw [preGelInterval_of_ne_top hT]
        exact uniqueDiffOn_Ico 0 T_gel.toReal 0 ⟨le_rfl, ENNReal.toReal_pos hT_pos.ne' hT⟩
    have h0 := hud.eq_deriv _ hd hsame
    rw [mul_assoc, mul_eq_zero] at h0
    exact h0.resolve_left hM2_pos.ne'

theorem gelationTime_eq_of_isStationaryProfile (hG : IsBoundedNonnegKernel G B)
    (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop)
    (hstat : IsStationaryProfile G (normProfile m2 M2 0)) :
    (∀ t ∈ preGelInterval T_gel, alphaPayoff G m2 M2 t = alphaPayoff G m2 M2 0) ∧
      T_gel = (ENNReal.ofReal (alphaPayoff G m2 M2 0) * ENNReal.ofReal (M2 0))⁻¹ := by
  have hp := (isStationaryProfile_iff_normProfile_eq hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
    hm2_ode hM2_ode hM2_blowup).1 hstat
  have hα_const : ∀ t ∈ preGelInterval T_gel, alphaPayoff G m2 M2 t = alphaPayoff G m2 M2 0 :=
    fun t ht ↦ by simp only [alphaPayoff_def]; congr 1; ext x; exact hp t ht x
  refine ⟨hα_const, le_antisymm (mercer_gelationTime_upper_bound hG hGm hT_pos hm2_nonneg
      hM2_hasSum hM2_pos hm2_ode hM2_ode hM2_blowup) ?_⟩
  by_cases hT : T_gel = ⊤
  · subst hT; exact le_top
  · have hTpos : 0 < T_gel.toReal := ENNReal.toReal_pos hT_pos.ne' hT
    obtain ⟨_, _, _, _, hpos, _⟩ :=
      system_M2_props hG hT_pos hm2_nonneg hM2_hasSum hM2_pos hM2_ode
    have hinv_deriv : ∀ s ∈ preGelInterval T_gel,
        HasDerivWithinAt (fun r ↦ (M2 r)⁻¹) (-alphaPayoff G m2 M2 0) (preGelInterval T_gel) s :=
      fun s hs ↦ ((hM2_ode s hs).inv (hpos s hs).ne').congr_deriv (by
        rw [hα_const s hs]; have hne := (hpos s hs).ne'; field_simp [hne])
    have hinv_eq : ∀ t ∈ preGelInterval T_gel,
        (M2 t)⁻¹ = (M2 0)⁻¹ - alphaPayoff G m2 M2 0 * t := fun t ht ↦ by
      have h0 : ∀ s ∈ preGelInterval T_gel,
          HasDerivWithinAt (fun r ↦ (M2 r)⁻¹ + alphaPayoff G m2 M2 0 * r) 0
            (preGelInterval T_gel) s := fun s hs ↦
        (((hinv_deriv s hs).add ((hasDerivWithinAt_id (x := s)
          (s := preGelInterval T_gel)).const_mul (alphaPayoff G m2 M2 0))).congr
            (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
      have hm := (monotoneOn_of_hasDerivWithinAt_preGel h0 fun _ _ ↦ le_rfl)
        (zero_mem_preGelInterval hT_pos) ht ht.1
      have ha := (antitoneOn_of_hasDerivWithinAt_preGel h0 fun _ _ ↦ le_rfl)
        (zero_mem_preGelInterval hT_pos) ht ht.1
      simp only [mul_zero, add_zero] at hm ha
      linarith [le_antisymm ha hm]
    have hlim_ev : ∀ᶠ t in 𝓝[<] T_gel.toReal,
        (M2 t)⁻¹ = (M2 0)⁻¹ - alphaPayoff G m2 M2 0 * t :=
      eventually_nhdsWithin_iff.2 (eventually_of_mem (Ici_mem_nhds hTpos) fun t ht hlt ↦
        hinv_eq t (by rw [preGelInterval_of_ne_top hT]; exact ⟨ht, hlt⟩))
    have hlim0 : Tendsto (fun t ↦ (M2 0)⁻¹ - alphaPayoff G m2 M2 0 * t) (𝓝[<] T_gel.toReal)
        (𝓝 ((M2 0)⁻¹ - alphaPayoff G m2 M2 0 * T_gel.toReal)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).mono_left nhdsWithin_le_nhds
    have h0eq : (M2 0)⁻¹ - alphaPayoff G m2 M2 0 * T_gel.toReal = 0 :=
      tendsto_nhds_unique (hlim0.congr' (hlim_ev.mono fun _ h ↦ h.symm))
        (tendsto_inv_atTop_zero.comp (hM2_blowup hT))
    have hα0_nn : 0 ≤ alphaPayoff G m2 M2 0 :=
      alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg 0 (zero_mem_preGelInterval hT_pos))
    have hα_pos : 0 < alphaPayoff G m2 M2 0 := by
      rcases hα0_nn.eq_or_lt with h0 | hpos'
      · rw [← h0, zero_mul, sub_zero] at h0eq; exact absurd h0eq (inv_pos.2 hM2_pos).ne'
      · exact hpos'
    have hprod_pos : 0 < alphaPayoff G m2 M2 0 * M2 0 := mul_pos hα_pos hM2_pos
    have hT_eq : (alphaPayoff G m2 M2 0 * M2 0)⁻¹ = T_gel.toReal := by
      have : alphaPayoff G m2 M2 0 * T_gel.toReal = (M2 0)⁻¹ := (sub_eq_zero.1 h0eq).symm
      calc (alphaPayoff G m2 M2 0 * M2 0)⁻¹ = (alphaPayoff G m2 M2 0)⁻¹ * (M2 0)⁻¹ := by ring
        _ = (alphaPayoff G m2 M2 0)⁻¹ * (alphaPayoff G m2 M2 0 * T_gel.toReal) := by rw [this]
        _ = T_gel.toReal := by field_simp [hα_pos.ne']
    rw [← ENNReal.ofReal_mul hα0_nn, ← ENNReal.ofReal_inv_of_pos hprod_pos, hT_eq,
      ENNReal.ofReal_toReal hT]

/-- When $\alpha(q) = 0$ for a Mercer kernel $G$, $(G q)(x) = 0$ identically. -/
theorem kernelMulVec_eq_zero_of_kernelQuadForm_eq_zero {G : S → S → ℝ} (hGm : IsMercerKernel G)
    {q : S → ℝ} (hq : IsProbProfile q) (h0 : kernelQuadForm G q = 0) (x : S) :
    kernelMulVec G q x = 0 := by
  rcases hGm with ⟨H, _, _, _, Φ, C, hC, hrep⟩
  have hb0 : ‖barycenter Φ q‖ ^ 2 = 0 :=
    (kernelQuadForm_eq_norm_barycenter_sq hC hrep hq.summable_abs).symm.trans h0
  have hb : barycenter Φ q = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hb0)
  rw [kernelMulVec_eq_inner_barycenter hC hrep hq.summable_abs x, hb, inner_zero_right]

/-- **Non-gelation when $\alpha(0) = 0$**: $(G p_0)(x) = 0$, $p_t \equiv p_0$, $M_2 \equiv M_2(0)$,
and $T_{\mathrm{gel}} = \infty$. -/
theorem nonGelation_of_alphaPayoff_zero (hG : IsBoundedNonnegKernel G B)
    (hGm : IsMercerKernel G) (hT_pos : 0 < T_gel)
    (hm2_nonneg : ∀ t ∈ preGelInterval T_gel, ∀ x, 0 ≤ m2 t x)
    (hM2_hasSum : ∀ t ∈ preGelInterval T_gel, HasSum (m2 t) (M2 t)) (hM2_pos : 0 < M2 0)
    (hm2_ode : ∀ t ∈ preGelInterval T_gel, ∀ x, HasDerivWithinAt (fun s ↦ m2 s x)
        (m2 t x * kernelMulVec G (m2 t) x) (preGelInterval T_gel) t)
    (hM2_ode : ∀ t ∈ preGelInterval T_gel, HasDerivWithinAt M2
        (alphaPayoff G m2 M2 t * M2 t ^ 2) (preGelInterval T_gel) t)
    (hM2_blowup : T_gel ≠ ⊤ → Tendsto M2 (𝓝[<] T_gel.toReal) atTop)
    (h0 : alphaPayoff G m2 M2 0 = 0) :
    (∀ x, kernelMulVec G (normProfile m2 M2 0) x = 0) ∧
      (∀ t ∈ preGelInterval T_gel, ∀ x, normProfile m2 M2 t x = normProfile m2 M2 0 x) ∧
      (∀ t ∈ preGelInterval T_gel, M2 t = M2 0) ∧ T_gel = ⊤ := by
  have hp0 := isProbProfile_normProfile (hm2_nonneg 0 (zero_mem_preGelInterval hT_pos))
    (hM2_hasSum 0 (zero_mem_preGelInterval hT_pos)) hM2_pos
  have hG0 : ∀ x, kernelMulVec G (normProfile m2 M2 0) x = 0 :=
    kernelMulVec_eq_zero_of_kernelQuadForm_eq_zero hGm hp0 h0
  have hstat : IsStationaryProfile G (normProfile m2 M2 0) := fun x ↦ by
    rw [hG0 x, ← alphaPayoff_def, h0, sub_zero, mul_zero]
  obtain ⟨hα, hT⟩ := gelationTime_eq_of_isStationaryProfile hG hGm hT_pos hm2_nonneg hM2_hasSum
    hM2_pos hm2_ode hM2_ode hM2_blowup hstat
  have hT_top : T_gel = ⊤ := by rw [hT, h0, ENNReal.ofReal_zero, zero_mul, ENNReal.inv_zero]
  have hM2_const : ∀ t ∈ preGelInterval T_gel, M2 t = M2 0 := fun t ht ↦ le_antisymm
    ((antitoneOn_of_hasDerivWithinAt_preGel hM2_ode fun s hs ↦ by rw [hα s hs, h0, zero_mul])
      (zero_mem_preGelInterval hT_pos) ht ht.1)
    ((monotoneOn_of_hasDerivWithinAt_preGel hM2_ode fun s hs ↦ mul_nonneg
      (alphaPayoff_nonneg (M2 := M2) hG.1 (hm2_nonneg s hs)) (sq_nonneg _))
      (zero_mem_preGelInterval hT_pos) ht ht.1)
  exact ⟨hG0, (isStationaryProfile_iff_normProfile_eq hG hGm hT_pos hm2_nonneg hM2_hasSum hM2_pos
    hm2_ode hM2_ode hM2_blowup).1 hstat, hM2_const, hT_top⟩

end FixedPointSystem

/-- **Uniform stationary profile characterization on finite spaces**. -/
theorem isStationaryProfile_uniform_iff_constant_row_sum [Fintype S] [Nonempty S]
    (G : S → S → ℝ) :
    IsStationaryProfile G (fun _ ↦ (Fintype.card S : ℝ)⁻¹) ↔
      ∀ x x' : S, ∑ y : S, G x y = ∑ y : S, G x' y := by
  let n : ℝ := Fintype.card S
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  have hmul (x : S) : kernelMulVec G (fun _ ↦ n⁻¹) x = n⁻¹ * ∑ y : S, G x y := by
    rw [kernelMulVec_apply, tsum_fintype, ← Finset.sum_mul, mul_comm]
  have hquad : kernelQuadForm G (fun _ ↦ n⁻¹) = n⁻¹ ^ 2 * ∑ x : S, ∑ y : S, G x y := by
    rw [kernelQuadForm_def, tsum_fintype]; simp_rw [tsum_fintype, ← Finset.sum_mul]; ring
  rw [isStationaryProfile_iff]
  constructor
  · intro h x x'
    have hx := h x; have hx' := h x'; rw [mul_eq_zero] at hx hx'
    rcases hx with h0 | hx; · exact absurd h0 (inv_ne_zero hn.ne')
    rcases hx' with h0 | hx'; · exact absurd h0 (inv_ne_zero hn.ne')
    · change kernelMulVec G (fun _ ↦ n⁻¹) x - kernelQuadForm G (fun _ ↦ n⁻¹) = 0 at hx
      change kernelMulVec G (fun _ ↦ n⁻¹) x' - kernelQuadForm G (fun _ ↦ n⁻¹) = 0 at hx'
      rw [hmul x] at hx; rw [hmul x'] at hx'
      exact mul_left_cancel₀ (inv_ne_zero hn.ne') (by linarith)
  · intro hconst x
    have hsum : ∑ x' : S, ∑ y : S, G x' y = n * ∑ y : S, G x y := by
      calc ∑ x' : S, ∑ y : S, G x' y = ∑ _x' : S, ∑ y : S, G x y :=
            Finset.sum_congr rfl fun x' _ ↦ hconst x' x
        _ = n * ∑ y : S, G x y := by simp [n]
    rw [hmul x, hquad, hsum, show n⁻¹ ^ 2 * (n * ∑ y : S, G x y) = n⁻¹ * ∑ y : S, G x y by
      field_simp [hn.ne'], sub_self, mul_zero]

lemma isStochasticMatrix_inv_mul_of_constant_row_sum [Fintype S] (G : S → S → ℝ)
    (hG_nn : ∀ x y, 0 ≤ G x y) {c : ℝ} (hc : 0 < c) (hrow : ∀ x : S, ∑ y : S, G x y = c) :
    ProbabilityTheory.IsStochasticMatrix (Matrix.of fun x y ↦ c⁻¹ * G x y) := by
  refine ⟨fun x y ↦ mul_nonneg (inv_nonneg.2 hc.le) (hG_nn x y), fun x ↦ ?_⟩
  simp only [Matrix.of_apply]; rw [← Finset.mul_sum, hrow x, inv_mul_cancel₀ hc.ne']

end StationaryProfiles
end Coagulation
