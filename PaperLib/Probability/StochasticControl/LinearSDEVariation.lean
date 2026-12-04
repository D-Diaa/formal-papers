module

public import PaperLib.Probability.StochasticControl.DetWienerIntegral

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Stochastic Variation of Constants and Linear Itô SDE Existence

This module establishes the finite-horizon existence and variation-of-constants identification for
linear Itô stochastic differential equations with Carathéodory matrix drift under standard Lean
axioms:

1. **Stochastic Duhamel existence**:
   `ProbabilityTheory.isLinearItoProcessOn_linearItoVariation`, proving via Carathéodory variation
   of constants and weighted stochastic Fubini (`weighted_stochastic_fubini_Ioc_ae_eq`) that
   `ProbabilityTheory.linearItoVariation` solves `IsLinearItoProcessOn`.
2. **Pathwise and fixed-time identification**:
   `ProbabilityTheory.IsLinearItoProcessOn.ae_eqOn_Icc_linearItoVariation` and
   `ProbabilityTheory.IsLinearItoProcessOn.ae_eq_linearItoVariation`, identifying every solution to
   `IsLinearItoProcessOn` with `linearItoVariation` almost surely on `[0, T]`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Private Measure, Measurability, and Fundamental-Matrix Helpers -/

section PrivateHelpers

private lemma ite_left {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_right {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma comap_Ioc_eq_timeMeasure (S : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) (volume.restrict (Set.Ioc 0 (S : ℝ))) = timeMeasure S := by
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]

private lemma timeMeasure_eq_nnvolume_restrict_local (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply, TauCeti.nnvolume_apply]

private lemma brownianIntegrable_of_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H)
    (hmem : ∀ S : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure S).prod P)) :
    BrownianIntegrable ℱ P H :=
  ⟨hpred, fun S ↦ by simpa only [comap_Ioc_eq_timeMeasure] using hmem S⟩

private lemma brownianIntegrable_memLp_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (S : ℝ≥0) :
    MemLp (Function.uncurry H) 2 ((timeMeasure S).prod P) := by
  rw [← comap_Ioc_eq_timeMeasure S]; exact hH.memLp S

private lemma continuousOn_stronglyMeasurable_indicator_Icc {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [Zero E] {a b : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Set.Icc a b)) :
    StronglyMeasurable ((Set.Icc a b).indicator g) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [stronglyMeasurable_iff_measurable]
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hg U hU
  by_cases h0 : (0 : E) ∈ U
  · have hpre : (Set.Icc a b).indicator g ⁻¹' U = (V ∩ Set.Icc a b) ∪ (Set.Icc a b)ᶜ := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · have hxeq := Set.ext_iff.mp hV_eq x
        simp only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] at hxeq
        simp [hx, hxeq]
      · simp [hx, h0]
    rw [hpre]
    exact (hV_open.measurableSet.inter measurableSet_Icc).union measurableSet_Icc.compl
  · have hpre : (Set.Icc a b).indicator g ⁻¹' U = V ∩ Set.Icc a b := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · have hxeq := Set.ext_iff.mp hV_eq x
        simp only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] at hxeq
        simpa [hx] using hxeq
      · simp [hx, h0]
    rw [hpre]
    exact hV_open.measurableSet.inter measurableSet_Icc

private lemma isStronglyPredictable_ite_le_of_indicator {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [Zero E] (ℱ : Filtration ℝ≥0 mΩ) {T : ℝ≥0} {g : ℝ → E}
    (hg : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator g)) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ T then g (s : ℝ) else 0) := by
  have hm : @Measurable (ℝ≥0 × Ω) ℝ ℱ.predictable _ (fun p ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (Filtration.measurable_fst_predictable ℱ)
  have heq : (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then g (p.1 : ℝ) else 0) =
      fun p ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator g (p.1 : ℝ) := by
    ext ⟨s, _⟩
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    by_cases hsT : s ≤ T
    · have hmem : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs0, NNReal.coe_le_coe.mpr hsT⟩
      rw [ite_left hsT, Set.indicator_of_mem hmem]
    · have hnmem : (s : ℝ) ∉ Set.Icc (0 : ℝ) (T : ℝ) := fun h ↦ hsT (NNReal.coe_le_coe.mp h.2)
      rw [ite_right hsT, Set.indicator_of_notMem hnmem]
  change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then g (p.1 : ℝ) else 0)
  rw [heq]; exact hg.comp_measurable hm

private lemma aestronglyMeasurable_of_indicator_Icc {E : Type*} [TopologicalSpace E] [Zero E]
    {a b : ℝ} {g : ℝ → E} (hg : StronglyMeasurable ((Set.Icc a b).indicator g)) :
    AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) := by
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact Set.indicator_of_mem hu g

private lemma nnvolume_map_coe_Ioc (a b : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
    Measure.restrict_apply hs]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' s ∩ Set.Ioc a b =
      ((↑) : ℝ≥0 → ℝ) ⁻¹' (s ∩ Set.Ioc (a : ℝ) (b : ℝ)) := by
    ext u; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [hpre, ← Measure.map_apply hemb.measurable (hs.inter measurableSet_Ioc),
    TauCeti.map_coe_nnvolume, Measure.restrict_apply (hs.inter measurableSet_Ioc)]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, a.coe_nonneg.trans h2.le⟩⟩

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ≥0 → E) :
    ∫ s in Set.Ioc a b, g s ∂nnvolume = ∫ s in (a : ℝ)..(b : ℝ), g (Real.toNNReal s) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
    ← nnvolume_map_coe_Ioc a b, hemb.integral_map]
  refine setIntegral_congr_fun (measurableSet_Ioc (a := a) (b := b)) fun s _ ↦ ?_
  rw [Real.toNNReal_coe]

private lemma intervalIntegral_toNNReal_eq_setIntegral_Ioc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → E) :
    ∫ s in (a : ℝ)..(b : ℝ), g s = ∫ s in Set.Ioc a b, g (s : ℝ) ∂nnvolume := by
  rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal hab (fun s : ℝ≥0 ↦ g (s : ℝ))]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hab)] at hu
  rw [Real.coe_toNNReal u (a.coe_nonneg.trans hu.1)]

private lemma integrableOn_nnvolume_Ioc_of_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ≥0} (hab : a ≤ b) {g : ℝ → E}
    (hg : IntervalIntegrable g volume (a : ℝ) (b : ℝ)) :
    IntegrableOn (fun s : ℝ≥0 ↦ g (s : ℝ)) (Set.Ioc a b) nnvolume := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  refine hemb.integrable_map_iff.mp ?_
  rw [nnvolume_map_coe_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hab)).mp hg

private lemma intervalIntegrable_toNNReal_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ≥0} (hab : a ≤ b) {g : ℝ≥0 → E} (hg : IntegrableOn g (Set.Ioc a b) nnvolume) :
    IntervalIntegrable (fun u : ℝ ↦ g (Real.toNNReal u)) volume (a : ℝ) (b : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hab)]
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [IntegrableOn, ← nnvolume_map_coe_Ioc a b, hemb.integrable_map_iff]
  refine hg.congr_fun (fun s _ ↦ ?_) (measurableSet_Ioc (a := a) (b := b))
  dsimp only [Function.comp_def]; rw [Real.toNNReal_coe]

private lemma ae_nnvolume_Ioc_of_ae_Icc {b : ℝ≥0} {p : ℝ → Prop}
    (hp : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) (b : ℝ)), p u) :
    ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (Set.Ioc 0 b)), p (s : ℝ) := by
  have hvol : volume ({u : ℝ | ¬p u} ∩ Set.Icc (0 : ℝ) (b : ℝ)) = 0 := by
    rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hp
  have hsub : (((↑) : ℝ≥0 → ℝ) '' ({s : ℝ≥0 | ¬p (s : ℝ)} ∩ Set.Ioc 0 b)) ⊆
      {u : ℝ | ¬p u} ∩ Set.Icc (0 : ℝ) (b : ℝ) := by
    rintro _ ⟨s, ⟨hs, hsab⟩, rfl⟩
    exact ⟨hs, s.coe_nonneg, NNReal.coe_le_coe.mpr hsab.2⟩
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := b)),
    TauCeti.nnvolume_apply]
  exact measure_mono_null hsub hvol

private lemma itoIntegral_finsetSum_indist {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ k : ι, BrownianIntegrable ℱ P (H k)) :
    hW.itoIntegral (∑ k : ι, H k) ≡ᵐ[P] fun t ω ↦ ∑ k : ι, hW.itoIntegral (H k) t ω := by
  classical
  have hsum : ∀ s : Finset ι,
      (∀ k ∈ s, BrownianIntegrable ℱ P (H k)) →
      hW.itoIntegral (∑ k ∈ s, H k) ≡ᵐ[P] fun t ω ↦ ∑ k ∈ s, hW.itoIntegral (H k) t ω := by
    refine Finset.induction (fun _ ↦ ?_) (fun k s hks ih hsub ↦ ?_)
    · simp only [Finset.sum_empty]
      exact hW.itoIntegral_zero_indist hc
    · rw [Finset.sum_insert hks]
      have hk : BrownianIntegrable ℱ P (H k) := hsub k (Finset.mem_insert_self k s)
      have hs_aux : ∀ s' : Finset ι,
          (∀ m ∈ s', BrownianIntegrable ℱ P (H m)) →
          BrownianIntegrable ℱ P (∑ j ∈ s', H j) :=
        Finset.induction (fun _ ↦ ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩)
          fun a s' ha ih' hsub' ↦ by
            rw [Finset.sum_insert ha]
            exact (hsub' a (Finset.mem_insert_self a s')).add
              (ih' fun m hm ↦ hsub' m (Finset.mem_insert_of_mem hm))
      have hs : BrownianIntegrable ℱ P (∑ j ∈ s, H j) :=
        hs_aux s fun m hm ↦ hsub m (Finset.mem_insert_of_mem hm)
      have hadd := hW.itoIntegral_add_indist hc hk hs
      have ih' := ih fun m hm ↦ hsub m (Finset.mem_insert_of_mem hm)
      filter_upwards [hadd, ih'] with ω h1 h2 t
      have h1t := h1 t; have h2t := h2 t
      simp only [Finset.sum_insert hks, Pi.add_apply] at h1t h2t ⊢; linarith
  exact hsum Finset.univ fun k _ ↦ hH k

private lemma sq_setIntegral_Ioc_abs_le_local {t : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : MemLp g 2 (nnvolume.restrict (Set.Ioc 0 t))) :
    (∫ s in Set.Ioc 0 t, |g s| ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ s in Set.Ioc 0 t, (g s) ^ 2 ∂nnvolume := by
  let μ := nnvolume.restrict (Set.Ioc 0 t)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have h2 : Integrable (fun s ↦ |g s|) μ := (hg.integrable one_le_two).abs
  have h3 : Integrable (fun s ↦ (g s) ^ 2) μ := hg.integrable_sq
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
  · simp
  · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
    let c : ℝ := (∫ s, |g s| ∂μ) / (t : ℝ)
    have hnonneg : 0 ≤ ∫ s, (|g s| - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∫ s, (|g s| - c) ^ 2 ∂μ =
        (∫ s, (g s) ^ 2 ∂μ) - 2 * c * (∫ s, |g s| ∂μ) + (t : ℝ) * c ^ 2 := by
      have heq : (fun s ↦ (|g s| - c) ^ 2) = fun s ↦ (g s) ^ 2 - 2 * c * |g s| + c ^ 2 := by
        ext s; rw [sub_sq, sq_abs]; ring
      have hmul_int : Integrable (fun s ↦ 2 * c * |g s|) μ := by
        simpa only [mul_assoc] using h2.const_mul (2 * c)
      have hsub_int : Integrable (fun s ↦ (g s) ^ 2 - 2 * c * |g s|) μ := h3.sub hmul_int
      rw [heq, integral_add hsub_int (integrable_const _), integral_sub h3 hmul_int,
        show (fun s ↦ 2 * c * |g s|) = fun s ↦ (2 * c) * |g s| from rfl, integral_const_mul,
        integral_const, Measure.real, Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc,
        tsub_zero, ENNReal.coe_toReal, smul_eq_mul]
    have hmul : 0 ≤ (t : ℝ) * ∫ s, (g s) ^ 2 ∂μ - (∫ s, |g s| ∂μ) ^ 2 := by
      have hcal : (t : ℝ) * ∫ s, (|g s| - c) ^ 2 ∂μ =
          (t : ℝ) * ∫ s, (g s) ^ 2 ∂μ - (∫ s, |g s| ∂μ) ^ 2 := by
        rw [hexpand]; dsimp only [c]; field_simp; ring
      nlinarith [mul_nonneg ht_pos.le hnonneg]
    exact sub_nonneg.mp hmul

private lemma brownianIntegrable_const_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {ξ : Ω → ℝ} (hξ_m : StronglyMeasurable[ℱ 0] ξ) (hξ_2 : MemLp ξ 2 P) :
    BrownianIntegrable ℱ P (fun _ ω ↦ ξ ω) := by
  have had : StronglyAdapted ℱ (fun _ ω ↦ ξ ω) := fun _ ↦ hξ_m.mono (ℱ.mono zero_le)
  have hpred : IsStronglyPredictable ℱ (fun _ ω ↦ ξ ω) :=
    had.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
  exact brownianIntegrable_of_timeMeasure hpred fun S ↦ by
    have : IsFiniteMeasure (timeMeasure S) := by
      rw [timeMeasure_eq_nnvolume_restrict_local]
      exact ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact hξ_2.comp_snd (timeMeasure S)

private lemma brownianIntegrable_mul_bounded_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {a : ℝ → ℝ} {Ca : ℝ} (ha_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator a))
    (ha_bdd : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), |a u| ≤ Ca)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun s ω ↦ (if s ≤ T then a (s : ℝ) else 0) * H s ω) := by
  have ha_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ T then a (s : ℝ) else 0) :=
    isStronglyPredictable_ite_le_of_indicator ℱ ha_meas
  have hpred := ha_pred.mul hH.isStronglyPredictable
  refine brownianIntegrable_of_timeMeasure hpred fun S ↦
    ((brownianIntegrable_memLp_timeMeasure hH S).const_mul (max Ca 0)).mono
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right Ca 0)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hs : s ≤ T
  · rw [ite_left hs, Real.norm_eq_abs]
    exact (ha_bdd (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩).trans (le_max_left _ _)
  · rw [ite_right hs, norm_zero]; exact le_max_right _ _

private lemma memLp_timeMeasure_integral_Ioc_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (S : ℝ≥0) :
    MemLp (Function.uncurry fun t ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2
      ((timeMeasure S).prod P) := by
  have hm : AEStronglyMeasurable
      (Function.uncurry fun t ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume)
      ((timeMeasure S).prod P) :=
    ((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm (fun a ↦ ‖Function.uncurry
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) a ^ 2‖ₑ) (hm.pow 2).eNorm]
  dsimp only [Function.uncurry]
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure S).prod P) :=
    (brownianIntegrable_memLp_timeMeasure hH S).integrable_sq
  have hsq_fin : ∫⁻ ω, ∫⁻ s in Set.Ioc 0 S, ‖H s ω‖ₑ ^ (2 : ℝ) ∂nnvolume ∂P < ∞ := by
    have hlt := hsq_prod.2
    rw [HasFiniteIntegral, lintegral_prod_symm _ hsq_prod.aestronglyMeasurable.eNorm] at hlt
    simpa only [timeMeasure_eq_nnvolume_restrict_local, Function.uncurry_apply_pair,
      eNorm_pow, ENNReal.rpow_two] using hlt
  have hae_ω : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 S) nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae] with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict_local] using hω
  have hle_ω : ∀ᵐ ω ∂P, ∫⁻ t, ‖(∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2‖ₑ ∂(timeMeasure S) ≤
      ENNReal.ofReal ((S : ℝ) ^ 2) * ∫⁻ s in Set.Ioc 0 S, ‖H s ω‖ₑ ^ (2 : ℝ) ∂nnvolume := by
    filter_upwards [hae_ω] with ω h2
    rw [timeMeasure_eq_nnvolume_restrict_local]
    have hconst : ∫⁻ _ in Set.Ioc 0 S,
        ENNReal.ofReal ((S : ℝ) * ∫ s in Set.Ioc 0 S, (H s ω) ^ 2 ∂nnvolume) ∂nnvolume =
        ENNReal.ofReal ((S : ℝ) ^ 2) * ∫⁻ s in Set.Ioc 0 S, ‖H s ω‖ₑ ^ (2 : ℝ) ∂nnvolume := by
      rw [setLIntegral_const, TauCeti.nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal]
      have hl : ∫⁻ s in Set.Ioc 0 S, ‖H s ω‖ₑ ^ (2 : ℝ) ∂nnvolume =
          ENNReal.ofReal (∫ s in Set.Ioc 0 S, (H s ω) ^ 2 ∂nnvolume) := by
        rw [ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ ↦ sq_nonneg _)]
        refine setLIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := S)) fun s _ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs]
      rw [hl, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg S.coe_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _))]
      congr 1; ring
    rw [← hconst]
    refine setLIntegral_mono measurable_const fun t ht ↦ ?_
    have hsm : StronglyMeasurable (fun s ↦ H s ω) :=
      ((hH.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have ht_sub : Set.Ioc 0 t ⊆ Set.Ioc 0 S := Set.Ioc_subset_Ioc_right ht.2
    have hmem_t : MemLp (fun s ↦ H s ω) 2 (nnvolume.restrict (Set.Ioc 0 t)) :=
      (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr (h2.mono_set ht_sub)
    have hcs := sq_setIntegral_Ioc_abs_le_local hmem_t
    have hnorm : |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ≤ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
    have hsq_le : (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2 ≤
        (S : ℝ) * ∫ s in Set.Ioc 0 S, (H s ω) ^ 2 ∂nnvolume := by
      calc (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2
          ≤ (∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
        _ ≤ (t : ℝ) * ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := hcs
        _ ≤ (S : ℝ) * ∫ s in Set.Ioc 0 S, (H s ω) ^ 2 ∂nnvolume :=
            mul_le_mul (NNReal.coe_le_coe.mpr ht.2)
              (setIntegral_mono_set h2 (.of_forall fun _ ↦ sq_nonneg _)
                (.of_forall fun _ hs ↦ ht_sub hs))
              (integral_nonneg fun _ ↦ sq_nonneg _) S.coe_nonneg
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq_le
  have hmeas_rhs : Measurable (fun ω ↦ ∫⁻ s in Set.Ioc 0 S, ‖H s ω‖ₑ ^ (2 : ℝ) ∂nnvolume) :=
    ((((hH.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.eNorm.pow_const
      (2 : ℝ)).comp measurable_swap).lintegral_prod_right')
  have hle_tot : ∫⁻ ω, ∫⁻ t, ‖(∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2‖ₑ ∂(timeMeasure S) ∂P ≤
      ENNReal.ofReal ((S : ℝ) ^ 2) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc 0 S, ‖H s ω‖ₑ ^ (2 : ℝ) ∂nnvolume ∂P := by
    rw [← lintegral_const_mul _ hmeas_rhs]
    exact lintegral_mono_ae hle_ω
  exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsq_fin)

private lemma brownianIntegrable_Ioc_setIntegral_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) P :=
    (((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (brownianIntegrable_memLp_timeMeasure hH t).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict_local] using hsq_prod.integral_prod_right
  have habs_int : Integrable (fun ω ↦ (t : ℝ) * ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P :=
    hsq_int.const_mul (t : ℝ)
  have hle : ∀ᵐ ω ∂P, ‖(∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2‖ ≤
      ‖(t : ℝ) * ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume‖ := by
    filter_upwards [hsq_prod.prod_left_ae] with ω hωsq
    have hsm : StronglyMeasurable (fun s ↦ H s ω) :=
      ((hH.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    have hmem2 : MemLp (fun s ↦ H s ω) 2 (nnvolume.restrict (Set.Ioc 0 t)) :=
      (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr
        (by simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict_local] using hωsq)
    have hcs := sq_setIntegral_Ioc_abs_le_local hmem2
    have hnorm : |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ≤ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg t.coe_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _)), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hnorm 2).trans hcs
  exact habs_int.hasFiniteIntegral.mono hle

private lemma isPredictableL2ProcessOn_integral_Ioc_vec {Ω n : Type*} [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {T : ℝ≥0} {U : ℝ≥0 → Ω → (n → ℝ)} (hU : IsPredictableL2ProcessOn ℱ P T U) :
    IsPredictableL2ProcessOn ℱ P T
        (fun t ω ↦ ∫ s in Set.Ioc 0 t, (if s ≤ T then U s ω else 0) ∂nnvolume) ∧
      ∀ t ≤ T, ∀ i : n,
        MemLp (fun ω ↦ (∫ s in Set.Ioc 0 t, (if s ≤ T then U s ω else 0) ∂nnvolume) i) 2 P := by
  classical
  let U_cut : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦ if s ≤ T then U s ω else 0
  have hUk_bi : ∀ k : n, BrownianIntegrable ℱ P (fun s ω ↦ U_cut s ω k) := fun k ↦ by
    have heq : (fun s ω ↦ U_cut s ω k) = fun s ω ↦ if s ≤ T then U s ω k else 0 := by
      ext s ω; dsimp only [U_cut]; by_cases hs : s ≤ T <;> simp [hs]
    rw [heq]; exact (isPredictableL2ProcessOn_iff.mp hU) k
  let Lpos : n → ℝ≥0 → Ω → ℝ≥0∞ := fun k t ω ↦
    ∫⁻ s in Set.Iic t, ENNReal.ofReal (U_cut s ω k) ∂nnvolume
  let Lneg : n → ℝ≥0 → Ω → ℝ≥0∞ := fun k t ω ↦
    ∫⁻ s in Set.Iic t, ENNReal.ofReal (-U_cut s ω k) ∂nnvolume
  let G : n → ℝ≥0 → Ω → ℝ := fun k t ω ↦ ∫ s in Set.Ioc 0 t, U_cut s ω k ∂nnvolume
  have hLpos : ∀ k : n, IsStronglyPredictable ℱ (Lpos k) := fun k ↦
    IsProgressive.isStronglyPredictable_setLIntegral_Iic
      (fun t ↦ by
        let : MeasurableSpace Ω := ℱ t
        exact ((hUk_bi k).isStronglyPredictable.isStronglyProgressive t).measurable.ennreal_ofReal)
      nnvolume
  have hLneg : ∀ k : n, IsStronglyPredictable ℱ (Lneg k) := fun k ↦
    IsProgressive.isStronglyPredictable_setLIntegral_Iic
      (fun t ↦ by
        let : MeasurableSpace Ω := ℱ t
        exact
          ((hUk_bi k).isStronglyPredictable.isStronglyProgressive t).neg.measurable.ennreal_ofReal)
      nnvolume
  have hG_sp : ∀ k : n, IsStronglyPredictable ℱ (G k) := fun k ↦
    isStronglyPredictable_integral_Ioc (hUk_bi k).isStronglyPredictable
  let E : Set (ℝ≥0 × Ω) := ⋂ k : n, {p | Lpos k p.1 p.2 < ∞ ∧ Lneg k p.1 p.2 < ∞}
  have hE_meas : @MeasurableSet (ℝ≥0 × Ω) ℱ.predictable E :=
    MeasurableSet.iInter fun k ↦
      (measurableSet_lt (hLpos k).measurable measurable_const).inter
        (measurableSet_lt (hLneg k).measurable measurable_const)
  have hE_iff : ∀ t ω, (t, ω) ∈ E ↔ IntegrableOn (fun s ↦ U_cut s ω) (Set.Ioc 0 t) nnvolume := by
    intro t ω
    rw [IntegrableOn, integrable_pi_iff]
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun k ↦ ?_
    have hIic : nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
    have hmeas : Measurable (fun s ↦ U_cut s ω k) :=
      ((hUk_bi k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)
    have henorm : ∫⁻ s in Set.Ioc 0 t, ‖U_cut s ω k‖ₑ ∂nnvolume = Lpos k t ω + Lneg k t ω := by
      dsimp only [Lpos, Lneg]; rw [hIic, ← lintegral_add_left hmeas.ennreal_ofReal]
      refine setLIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t)) fun s _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]; rcases le_total 0 (U_cut s ω k) with h0 | h0
      · rw [abs_of_nonneg h0, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h0), add_zero]
      · rw [abs_of_nonpos h0, ENNReal.ofReal_of_nonpos h0, zero_add]
    constructor
    · intro hfin
      exact ⟨hmeas.aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr (henorm ▸ ENNReal.add_lt_top.mpr hfin)⟩
    · intro hint
      exact ENNReal.add_lt_top.mp (henorm ▸ hasFiniteIntegral_iff_eNorm.mp hint.2)
  have hcoord_eq : ∀ i : n, (fun t ω ↦ (∫ s in Set.Ioc 0 t, U_cut s ω ∂nnvolume) i) =
      fun t ω ↦ if (t, ω) ∈ E then G i t ω else 0 := fun i ↦ by
    ext t ω; by_cases hp : (t, ω) ∈ E
    · rw [ite_left hp, eval_integral (integrable_pi_iff.mp ((hE_iff t ω).mp hp)) i]
    · rw [ite_right hp, integral_undef (mt (hE_iff t ω).mpr hp), Pi.zero_apply]
  have hsp_raw : ∀ i : n, IsStronglyPredictable ℱ
      (fun t ω ↦ (∫ s in Set.Ioc 0 t, U_cut s ω ∂nnvolume) i) := fun i ↦ by
    change StronglyMeasurable[ℱ.predictable] _
    have heq_fn : Function.uncurry (fun t ω ↦ (∫ s in Set.Ioc 0 t, U_cut s ω ∂nnvolume) i) =
        E.indicator (Function.uncurry (G i)) := by
      ext ⟨t, ω⟩; dsimp only [Function.uncurry]; rw [congr_fun (congr_fun (hcoord_eq i) t) ω]
      by_cases hp : (t, ω) ∈ E
      · rw [ite_left hp, Set.indicator_of_mem hp]; rfl
      · rw [ite_right hp, Set.indicator_of_notMem hp]
    rw [heq_fn]; exact (hG_sp i).indicator hE_meas
  refine ⟨isPredictableL2ProcessOn_iff.mpr fun i ↦ ?_, fun t _ i ↦ ?_⟩
  · have hsp_cut := (hsp_raw i).measurable.isStronglyPredictable_ite_zero
      (P := fun t ↦ t ≤ T) measurableSet_Iic
    refine brownianIntegrable_of_timeMeasure hsp_cut fun S ↦
      (memLp_timeMeasure_integral_Ioc_local (hUk_bi i) S).mono
        (hsp_cut.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨t, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry]; rw [congr_fun (congr_fun (hcoord_eq i) t) ω]
    by_cases ht : t ≤ T
    · rw [ite_left ht]; by_cases hp : (t, ω) ∈ E
      · rw [ite_left hp]
      · rw [ite_right hp, norm_zero]; exact norm_nonneg _
    · rw [ite_right ht, norm_zero]; exact norm_nonneg _
  · refine (brownianIntegrable_Ioc_setIntegral_memLp (hUk_bi i) t).mono
      (((hsp_raw i).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [congr_fun (congr_fun (hcoord_eq i) t) ω]
    by_cases hp : (t, ω) ∈ E
    · rw [ite_left hp]
    · rw [ite_right hp, norm_zero]; exact norm_nonneg _

private lemma continuousOn_fundamentalMatrix_left_indicator_Icc {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {T : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc 0 T).indicator A))
    {KA : ℝ} (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), ‖A u‖ ≤ KA) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc 0 T) :
    StronglyMeasurable ((Set.Icc 0 T).indicator (fun s ↦ Matrix.fundamentalMatrix A s t₀)) ∧
      ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ‖Matrix.fundamentalMatrix A s t₀‖ ≤ C := by
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  have hcont := Matrix.continuousOn_fundamentalMatrix_left hA_ae hA_bdd ht₀
  refine ⟨continuousOn_stronglyMeasurable_indicator_Icc hcont, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hcont.norm
  exact ⟨C, fun s hs ↦ le_trans (le_abs_self _) (hC s hs)⟩

private lemma continuousOn_fundamentalMatrix_right_indicator_Icc {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {T : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc 0 T).indicator A))
    {KA : ℝ} (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), ‖A u‖ ≤ KA) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 T) :
    StronglyMeasurable ((Set.Icc 0 T).indicator (fun s ↦ Matrix.fundamentalMatrix A t₁ s)) ∧
      ∃ C : ℝ, ∀ s ∈ Set.Icc 0 T, ‖Matrix.fundamentalMatrix A t₁ s‖ ≤ C := by
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  have hcont := Matrix.continuousOn_fundamentalMatrix_right hA_ae hA_bdd ht₁
  refine ⟨continuousOn_stronglyMeasurable_indicator_Icc hcont, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hcont.norm
  exact ⟨C, fun s hs ↦ le_trans (le_abs_self _) (hC s hs)⟩

private lemma continuous_mulVec_of_entries {α p q : Type*} [TopologicalSpace α] [Fintype q]
    {A : α → Matrix p q ℝ} {v : α → q → ℝ}
    (hA : ∀ i j, Continuous fun x ↦ A x i j) (hv : ∀ j, Continuous fun x ↦ v x j) :
    Continuous fun x ↦ A x *ᵥ v x :=
  continuous_pi fun i ↦ by
    change Continuous fun x ↦ ∑ j : q, A x i j * v x j
    exact continuous_finsetSum Finset.univ fun j _ ↦ (hA i j).mul (hv j)

private noncomputable def mulVec_fundamentalMatrix_equiv {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {T : ℝ}
    (hA_ae : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 T)))
    {KA : ℝ} (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), ‖A u‖ ≤ KA)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) :
    (n → ℝ) ≃L[ℝ] (n → ℝ) :=
  let Φ₁ := Matrix.fundamentalMatrix A t s
  let Φ₂ := Matrix.fundamentalMatrix A s t
  have h12 : Φ₁ * Φ₂ = 1 := by
    rw [Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd ht hs ht,
      Matrix.fundamentalMatrix_self]
  have h21 : Φ₂ * Φ₁ = 1 := by
    rw [Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd hs ht hs,
      Matrix.fundamentalMatrix_self]
  { toFun := fun v ↦ Φ₁ *ᵥ v
    invFun := fun v ↦ Φ₂ *ᵥ v
    left_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, h21, Matrix.one_mulVec]
    right_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, h12, Matrix.one_mulVec]
    map_add' := Matrix.mulVec_add Φ₁
    map_smul' := fun r v ↦ Matrix.mulVec_smul Φ₁ r v
    continuous_toFun := continuous_mulVec_of_entries (fun _ _ ↦ continuous_const) continuous_apply
    continuous_invFun :=
      continuous_mulVec_of_entries (fun _ _ ↦ continuous_const) continuous_apply }

private lemma integral_Ioc_fundamentalMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {T : ℝ≥0}
    (hA_ae : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 (T : ℝ))))
    {KA : ℝ} (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {t : ℝ≥0} (ht : t ≤ T) (h : ℝ≥0 → (n → ℝ)) :
    (∫ s in Set.Ioc 0 t, Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ h s ∂nnvolume) =
      Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ
        ∫ s in Set.Ioc 0 t,
          (if s ≤ T then Matrix.fundamentalMatrix A 0 (s : ℝ) *ᵥ h s else 0) ∂nnvolume := by
  let e := mulVec_fundamentalMatrix_equiv hA_ae hA_bdd
    ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ ⟨le_rfl, T.coe_nonneg⟩
  rw [show Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ ∫ s in Set.Ioc 0 t,
        (if s ≤ T then Matrix.fundamentalMatrix A 0 (s : ℝ) *ᵥ h s else 0) ∂nnvolume =
      e (∫ s in Set.Ioc 0 t,
        (if s ≤ T then Matrix.fundamentalMatrix A 0 (s : ℝ) *ᵥ h s else 0) ∂nnvolume) from rfl,
    ← e.integral_comp_comm]
  refine setIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t)) fun s hs ↦ ?_
  have hsT : s ≤ T := hs.2.trans ht
  change Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ h s =
    Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ
      (if s ≤ T then Matrix.fundamentalMatrix A 0 (s : ℝ) *ᵥ h s else 0)
  rw [ite_left hsT, Matrix.mulVec_mulVec,
    Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd
      ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hsT⟩ ⟨le_rfl, T.coe_nonneg⟩
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩]

private lemma brownianIntegrable_fundamentalMatrix_mul_sigma {n : Type*} [Fintype n] [DecidableEq n]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {t₁ : ℝ≥0} (ht₁ : t₁ ≤ T) (k : n) (j : ι) :
    BrownianIntegrable ℱ P
      (fun s _ ↦ if s ≤ T then (Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) * σ (s : ℝ)) k j
        else 0) := by
  obtain ⟨hΦ_meas, CΦ, hΦ_bdd⟩ := continuousOn_fundamentalMatrix_right_indicator_Icc
    hA_meas hA_bdd ⟨t₁.coe_nonneg, NNReal.coe_le_coe.mpr ht₁⟩
  have hterm : ∀ r : n, BrownianIntegrable ℱ P
      (fun s ω ↦ (if s ≤ T then Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) k r else 0) *
        (if s ≤ T then σ (s : ℝ) r j else 0)) := fun r ↦ by
    have hr_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator
        fun u ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) u k r) := by
      have heq : ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦
            Matrix.fundamentalMatrix A (t₁ : ℝ) u k r) =
          fun u ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator
            (fun v ↦ Matrix.fundamentalMatrix A (t₁ : ℝ) v) u k r := by
        ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hu]
      rw [heq]
      exact ((continuous_apply r).comp (continuous_apply k)).comp_stronglyMeasurable hΦ_meas
    refine brownianIntegrable_mul_bounded_indicator hr_meas (Ca := CΦ) (fun u hu ↦ ?_) (hσ_bi r j)
    simpa only [Real.norm_eq_abs] using
      (Matrix.norm_apply_le_l2_opNorm (Matrix.fundamentalMatrix A (t₁ : ℝ) u) k r).trans
        (hΦ_bdd u hu)
  have hsum : ∀ S : Finset n, BrownianIntegrable ℱ P
      (fun s ω ↦ ∑ r ∈ S, (if s ≤ T then Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) k r else 0) *
        (if s ≤ T then σ (s : ℝ) r j else 0)) := by
    classical
    refine Finset.induction ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩ fun r S hrS ih ↦ ?_
    simp_rw [Finset.sum_insert hrS]; exact (hterm r).add ih
  have heq :
      (fun s (_ : Ω) ↦
        if s ≤ T then (Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) * σ (s : ℝ)) k j else 0) =
      fun s ω ↦ ∑ r : n, (if s ≤ T then Matrix.fundamentalMatrix A (t₁ : ℝ) (s : ℝ) k r else 0) *
        (if s ≤ T then σ (s : ℝ) r j else 0) := by
    ext s _; by_cases hs : s ≤ T
    · rw [ite_left hs, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [ite_left hs, ite_left hs]
    · rw [ite_right hs]
      exact (Finset.sum_eq_zero fun r _ ↦ by rw [ite_right hs, zero_mul]).symm
  rw [heq]; exact hsum Finset.univ

private noncomputable def variationHom {Ω n : Type*} [Fintype n] [DecidableEq n]
    (T : ℝ≥0) (X₀ : Ω → (n → ℝ)) (A : ℝ → Matrix n n ℝ) : ℝ≥0 → Ω → (n → ℝ) :=
  fun t ω ↦ Matrix.fundamentalMatrix A ((min t T : ℝ≥0) : ℝ) 0 *ᵥ X₀ ω

private noncomputable def variationDrift {Ω n : Type*} [Fintype n] [DecidableEq n]
    (T : ℝ≥0) (A : ℝ → Matrix n n ℝ) (f : ℝ≥0 → Ω → (n → ℝ)) : ℝ≥0 → Ω → (n → ℝ) :=
  fun t ω ↦ ∫ s in Set.Ioc 0 (min t T),
    Matrix.fundamentalMatrix A ((min t T : ℝ≥0) : ℝ) (s : ℝ) *ᵥ f s ω ∂nnvolume

private noncomputable def variationNoiseKernel {Ω n ι : Type*} [Fintype n] [DecidableEq n]
    (T : ℝ≥0) (A : ℝ → Matrix n n ℝ) (σ : ℝ → Matrix n ι ℝ) (k : n) (j : ι) :
    ℝ≥0 → Ω → ℝ :=
  fun s _ ↦ if s ≤ T then (Matrix.fundamentalMatrix A 0 (s : ℝ) * σ (s : ℝ)) k j else 0

private noncomputable def variationNoise {Ω n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (T : ℝ≥0) (A : ℝ → Matrix n n ℝ) (σ : ℝ → Matrix n ι ℝ) : ℝ≥0 → Ω → (n → ℝ) :=
  fun t ω ↦ Matrix.fundamentalMatrix A ((min t T : ℝ≥0) : ℝ) 0 *ᵥ fun k ↦
    ∑ j : ι, (hW j).itoIntegral (variationNoiseKernel T A σ k j) (min t T) ω

private noncomputable def variationFubiniKernel {Ω n ι : Type*} [Fintype n] [DecidableEq n]
    (T t : ℝ≥0) (A : ℝ → Matrix n n ℝ) (σ : ℝ → Matrix n ι ℝ) (i k : n) (j : ι) :
    ℝ≥0 → Ω → ℝ :=
  fun u ω' ↦
    (if u ∈ Set.Ioc 0 t then
      Matrix.fundamentalMatrix A (t : ℝ) 0 i k - Matrix.fundamentalMatrix A (u : ℝ) 0 i k
    else 0) * variationNoiseKernel T A σ k j u ω'

private lemma linearItoVariation_eq_sum {Ω n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (T : ℝ≥0) (X₀ : Ω → (n → ℝ)) (A : ℝ → Matrix n n ℝ)
    (f : ℝ≥0 → Ω → (n → ℝ)) (σ : ℝ → Matrix n ι ℝ) :
    linearItoVariation hW T X₀ A f σ =
      fun t ω ↦ variationHom T X₀ A t ω + variationDrift T A f t ω +
        variationNoise hW T A σ t ω := by
  rw [linearItoVariation_def]; rfl

private lemma linearItoVariation_regularity {Ω n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [SFinite P] {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {f : ℝ≥0 → Ω → (n → ℝ)} (hf_pred : IsPredictableL2ProcessOn ℱ P T f)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) :
    IsPredictableL2ProcessOn ℱ P T (linearItoVariation hW T X₀ A f σ) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ linearItoVariation hW T X₀ A f σ t ω)
        (Set.Icc 0 T)) ∧
      ∀ t ≤ T, ∀ i : n, MemLp (fun ω ↦ linearItoVariation hW T X₀ A f σ t ω i) 2 P := by
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  obtain ⟨hΦ0_meas, CΦ0, hΦ0_bdd⟩ := continuousOn_fundamentalMatrix_left_indicator_Icc
    hA_meas hA_bdd (t₀ := 0) ⟨le_rfl, T.coe_nonneg⟩
  obtain ⟨hΦr_meas, CΦr, hΦr_bdd⟩ := continuousOn_fundamentalMatrix_right_indicator_Icc
    hA_meas hA_bdd (t₁ := 0) ⟨le_rfl, T.coe_nonneg⟩
  have hΦ0_ae_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖Matrix.fundamentalMatrix A u 0‖ ≤ CΦ0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ hΦ0_bdd u hu
  have hΦr_ae_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖Matrix.fundamentalMatrix A 0 u‖ ≤ CΦr :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ hΦr_bdd u hu
  let X₁ := variationHom T X₀ A
  let X₂ := variationDrift T A f
  let X₃ := variationNoise hW T A σ
  let g_f : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦
    if s ≤ T then Matrix.fundamentalMatrix A 0 (s : ℝ) *ᵥ f s ω else 0
  have hg_f_pred : IsPredictableL2ProcessOn ℱ P T g_f := by
    have hmul := hf_pred.mulVec_of_bounded hΦr_meas hΦr_ae_bdd
    refine isPredictableL2ProcessOn_iff.mpr fun i ↦ ?_
    have heq : (fun t ω ↦ if t ≤ T then g_f t ω i else 0) =
        fun t ω ↦ if t ≤ T then (Matrix.fundamentalMatrix A 0 (t : ℝ) *ᵥ f t ω) i else 0 := by
      ext t ω; dsimp only [g_f]; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]; exact (isPredictableL2ProcessOn_iff.mp hmul) i
  have hg_f_cut : ∀ s ω, (if s ≤ T then g_f s ω else 0) = g_f s ω := fun s ω ↦ by
    dsimp only [g_f]; by_cases hs : s ≤ T <;> simp [hs]
  have hG_props := isPredictableL2ProcessOn_integral_Ioc_vec hg_f_pred
  have hG_pred : IsPredictableL2ProcessOn ℱ P T
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, g_f s ω ∂nnvolume) := by
    simpa only [hg_f_cut] using hG_props.1
  have hG_lp : ∀ t ≤ T, ∀ i : n,
      MemLp (fun ω ↦ (∫ s in Set.Ioc 0 t, g_f s ω ∂nnvolume) i) 2 P := fun t ht i ↦ by
    simpa only [hg_f_cut] using hG_props.2 t ht i
  have hX₂_fac : ∀ t ≤ T, ∀ ω, X₂ t ω =
      Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ ∫ s in Set.Ioc 0 t, g_f s ω ∂nnvolume := by
    intro t ht ω; dsimp only [X₂, variationDrift, g_f]; rw [min_eq_left ht]
    exact integral_Ioc_fundamentalMatrix_mulVec hA_ae hA_bdd ht (fun s ↦ f s ω)
  have hH_σ_bi : ∀ k j, BrownianIntegrable ℱ P (variationNoiseKernel T A σ k j) := fun k j ↦
    brownianIntegrable_fundamentalMatrix_mul_sigma hA_meas hA_bdd hσ_bi zero_le k j
  let M : ℝ≥0 → Ω → (n → ℝ) := fun t ω k ↦
    ∑ j : ι, (hW j).itoIntegral (variationNoiseKernel T A σ k j) t ω
  have hX₁_pred : IsPredictableL2ProcessOn ℱ P T X₁ := by
    have h0_pred : IsPredictableL2ProcessOn ℱ P T (fun _ ω ↦ X₀ ω) :=
      isPredictableL2ProcessOn_iff.mpr fun i ↦
        (brownianIntegrable_const_init (hX₀ i).1 (hX₀ i).2).ite_le_const T
    have hmul := h0_pred.mulVec_of_bounded hΦ0_meas hΦ0_ae_bdd
    refine isPredictableL2ProcessOn_iff.mpr fun i ↦ ?_
    have heq : (fun t ω ↦ if t ≤ T then X₁ t ω i else 0) =
        fun t ω ↦ if t ≤ T then (Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ X₀ ω) i else 0 := by
      ext t ω; dsimp only [X₁, variationHom]; by_cases ht : t ≤ T
      · rw [ite_left ht, ite_left ht, min_eq_left ht]
      · rw [ite_right ht, ite_right ht]
    rw [heq]; exact (isPredictableL2ProcessOn_iff.mp hmul) i
  have hX₂_pred : IsPredictableL2ProcessOn ℱ P T X₂ := by
    have hmul := hG_pred.mulVec_of_bounded hΦ0_meas hΦ0_ae_bdd
    refine isPredictableL2ProcessOn_iff.mpr fun i ↦ ?_
    have heq : (fun t ω ↦ if t ≤ T then X₂ t ω i else 0) = fun t ω ↦ if t ≤ T then
        (Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ ∫ s in Set.Ioc 0 t, g_f s ω ∂nnvolume) i
        else 0 := by
      ext t ω; by_cases ht : t ≤ T
      · rw [ite_left ht, ite_left ht, hX₂_fac t ht ω]
      · rw [ite_right ht, ite_right ht]
    rw [heq]; exact (isPredictableL2ProcessOn_iff.mp hmul) i
  have hM_pred : IsPredictableL2ProcessOn ℱ P T M := by
    refine isPredictableL2ProcessOn_iff.mpr fun k ↦ ?_
    have hm_sp : IsStronglyPredictable ℱ (fun t ω ↦ M t ω k) := by
      change StronglyMeasurable[ℱ.predictable] _
      have hsum_fn : Function.uncurry (fun t ω ↦ M t ω k) = fun p : ℝ≥0 × Ω ↦
          ∑ j : ι, Function.uncurry ((hW j).itoIntegral (variationNoiseKernel T A σ k j)) p := by
        ext ⟨t, ω⟩; simp [M]
      rw [hsum_fn]
      exact Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset ι) fun j _ ↦
        (hW j).isStronglyPredictable_itoIntegral (hW_cont j) (hH_σ_bi k j)
    have hsp := hm_sp.measurable.isStronglyPredictable_ite_zero
      (P := fun t ↦ t ≤ T) measurableSet_Iic
    refine brownianIntegrable_of_timeMeasure hsp fun S ↦ ?_
    have hterm_lp : ∀ j : ι, MemLp
        (Function.uncurry ((hW j).itoIntegral (variationNoiseKernel T A σ k j))) 2
        ((timeMeasure S).prod P) := by
      intro j
      have : IsProbabilityMeasure P := ((hW j).hasLaw_eval 0).isProbabilityMeasure
      have hm_j : AEStronglyMeasurable
          (Function.uncurry ((hW j).itoIntegral (variationNoiseKernel T A σ k j)))
          ((timeMeasure S).prod P) :=
        (((hW j).isStronglyPredictable_itoIntegral (hW_cont j) (hH_σ_bi k j)).mono
          ℱ.predictable_le_prod).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hm_j).mpr ⟨hm_j.pow 2, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod (fun a ↦ ‖Function.uncurry
          ((hW j).itoIntegral (variationNoiseKernel T A σ k j)) a ^ 2‖ₑ) (hm_j.pow 2).eNorm]
      let Cj : ℝ := ∫ p, (variationNoiseKernel T A σ k j p.1 p.2) ^ 2 ∂((timeMeasure S).prod P)
      have hle_const : ∫⁻ t, ∫⁻ ω,
            ‖((hW j).itoIntegral (variationNoiseKernel T A σ k j) t ω) ^ 2‖ₑ ∂P
          ∂(timeMeasure S) ≤ ENNReal.ofReal Cj * (timeMeasure S) Set.univ := by
        rw [← lintegral_const]; refine lintegral_mono_ae ?_
        rw [timeMeasure_eq_nnvolume_restrict_local]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := S))] with t ht
        have hmem := (hW j).memLp_itoIntegral (hW_cont j) (hH_σ_bi k j) t
        have heq : ∫⁻ ω, ‖((hW j).itoIntegral (variationNoiseKernel T A σ k j) t ω) ^ 2‖ₑ ∂P =
            ENNReal.ofReal (∫ ω,
              ((hW j).itoIntegral (variationNoiseKernel T A σ k j) t ω) ^ 2 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)]
          exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
        rw [heq]; refine ENNReal.ofReal_le_ofReal ?_
        rw [(hW j).integral_sq_itoIntegral (hW_cont j) (hH_σ_bi k j) t]
        have hle_m : (timeMeasure t).prod P ≤ (timeMeasure S).prod P := by
          refine Measure.prod_mono ?_ le_rfl
          rw [timeMeasure_eq_nnvolume_restrict_local, timeMeasure_eq_nnvolume_restrict_local]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
        exact integral_mono_measure hle_m (.of_forall fun _ ↦ sq_nonneg _)
          (brownianIntegrable_memLp_timeMeasure (hH_σ_bi k j) S).integrable_sq
      have hfin_S : (timeMeasure S) Set.univ < ∞ := by
        rw [timeMeasure_eq_nnvolume_restrict_local, Measure.restrict_apply_univ,
          TauCeti.nnvolume_Ioc]
        exact ENNReal.coe_lt_top
      exact hle_const.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_S)
    have hsum_lp : MemLp (Function.uncurry (fun t ω ↦ M t ω k)) 2 ((timeMeasure S).prod P) := by
      have hsum_fn : Function.uncurry (fun t ω ↦ M t ω k) = fun p : ℝ≥0 × Ω ↦
          ∑ j : ι, Function.uncurry ((hW j).itoIntegral (variationNoiseKernel T A σ k j)) p := by
        ext ⟨t, ω⟩; simp [M]
      rw [hsum_fn]; exact memLp_finsetSum (Finset.univ : Finset ι) fun j _ ↦ hterm_lp j
    exact hsum_lp.mono (hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun ⟨t, ω⟩ ↦ by dsimp only [Function.uncurry]; by_cases ht : t ≤ T <;> simp [ht])
  have hX₃_pred : IsPredictableL2ProcessOn ℱ P T X₃ := by
    have hmul := hM_pred.mulVec_of_bounded hΦ0_meas hΦ0_ae_bdd
    refine isPredictableL2ProcessOn_iff.mpr fun i ↦ ?_
    have heq : (fun t ω ↦ if t ≤ T then X₃ t ω i else 0) =
        fun t ω ↦ if t ≤ T then (Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ M t ω) i else 0 := by
      ext t ω; dsimp only [X₃, variationNoise, M]; by_cases ht : t ≤ T
      · rw [ite_left ht, ite_left ht, min_eq_left ht]
      · rw [ite_right ht, ite_right ht]
    rw [heq]; exact (isPredictableL2ProcessOn_iff.mp hmul) i
  have hX_pred : IsPredictableL2ProcessOn ℱ P T (linearItoVariation hW T X₀ A f σ) := by
    rw [linearItoVariation_eq_sum]; exact (hX₁_pred.add hX₂_pred).add hX₃_pred
  have hg_f_ae_int : ∀ᵐ ω ∂P, ∀ k : n, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ g_f s ω k) (Set.Ioc 0 S) nnvolume :=
    ae_all_iff.mpr fun k ↦ by
      have heq : (fun s ω ↦ g_f s ω k) = fun s ω ↦ if s ≤ T then g_f s ω k else 0 := by
        ext s ω; dsimp only [g_f]; by_cases hs : s ≤ T <;> simp [hs]
      exact ((isPredictableL2ProcessOn_iff.mp hg_f_pred)
        k).locallyBrownianIntegrable.ae_integrableOn.mono fun ω hω S ↦
          (hω S).congr_fun (fun s _ ↦ (congrFun (congrFun heq s) ω).symm) measurableSet_Ioc
  have hM_ae_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) := by
    have hcoord_cont : ∀ k : n, ∀ j : ι,
        ∀ᵐ ω ∂P, Continuous (fun t ↦ (hW j).itoIntegral (variationNoiseKernel T A σ k j) t ω) :=
      fun k j ↦ (hW j).ae_continuous_itoIntegral (hW_cont j) (hH_σ_bi k j)
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hcoord_cont k j] with ω hω
    exact continuous_pi fun k ↦ continuous_finsetSum (Finset.univ : Finset ι) fun j _ ↦ hω k j
  have hΦ0_cont : ContinuousOn (fun t : ℝ≥0 ↦ Matrix.fundamentalMatrix A (t : ℝ) 0)
      (Set.Icc 0 T) :=
    (Matrix.continuousOn_fundamentalMatrix_left hA_ae hA_bdd ⟨le_rfl, T.coe_nonneg⟩).comp
      NNReal.continuous_coe.continuousOn fun _ ht ↦ ⟨ht.1, NNReal.coe_le_coe.mpr ht.2⟩
  have hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ linearItoVariation hW T X₀ A f σ t ω)
      (Set.Icc 0 T) := by
    filter_upwards [hg_f_ae_int, hM_ae_cont] with ω hgi hMc
    rw [linearItoVariation_eq_sum]
    have hc1 : ContinuousOn (fun t : ℝ≥0 ↦ X₁ t ω) (Set.Icc 0 T) := by
      refine continuousOn_pi.mpr fun i ↦ ?_
      change ContinuousOn (fun t : ℝ≥0 ↦ ∑ k : n,
        Matrix.fundamentalMatrix A ((min t T : ℝ≥0) : ℝ) 0 i k * X₀ ω k) (Set.Icc 0 T)
      refine continuousOn_finsetSum Finset.univ fun k _ ↦ ContinuousOn.mul ?_ continuousOn_const
      have hΦik : ContinuousOn (fun t : ℝ≥0 ↦ Matrix.fundamentalMatrix A (t : ℝ) 0 i k)
          (Set.Icc 0 T) :=
        (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hΦ0_cont)
      exact hΦik.congr fun t ht ↦ by dsimp only; rw [min_eq_left ht.2]
    have hG_cont : Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, g_f s ω ∂nnvolume) :=
      continuous_pi fun k ↦ (continuous_integral_Ioc_of_forall_integrable (hgi k)).congr fun t ↦
        (eval_integral (fun j ↦ hgi j t) k).symm
    have hc2 : ContinuousOn (fun t : ℝ≥0 ↦ X₂ t ω) (Set.Icc 0 T) := by
      have hc2' : ContinuousOn (fun t : ℝ≥0 ↦ Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ
          ∫ s in Set.Ioc 0 t, g_f s ω ∂nnvolume) (Set.Icc 0 T) := by
        refine continuousOn_pi.mpr fun i ↦ ?_
        change ContinuousOn (fun t : ℝ≥0 ↦ ∑ k : n, Matrix.fundamentalMatrix A (t : ℝ) 0 i k *
          (∫ s in Set.Ioc 0 t, g_f s ω ∂nnvolume) k) (Set.Icc 0 T)
        exact continuousOn_finsetSum Finset.univ fun k _ ↦
          (((continuous_apply k).comp (continuous_apply i)).comp_continuousOn hΦ0_cont).mul
            ((continuous_apply k).comp hG_cont).continuousOn
      exact hc2'.congr fun t ht ↦ hX₂_fac t ht.2 ω
    have hc3 : ContinuousOn (fun t : ℝ≥0 ↦ X₃ t ω) (Set.Icc 0 T) := by
      have hc3' : ContinuousOn (fun t : ℝ≥0 ↦
          Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ M t ω) (Set.Icc 0 T) := by
        refine continuousOn_pi.mpr fun i ↦ ?_
        change ContinuousOn (fun t : ℝ≥0 ↦ ∑ k : n,
          Matrix.fundamentalMatrix A (t : ℝ) 0 i k * M t ω k) (Set.Icc 0 T)
        exact continuousOn_finsetSum Finset.univ fun k _ ↦
          (((continuous_apply k).comp (continuous_apply i)).comp_continuousOn hΦ0_cont).mul
            ((continuous_apply k).comp hMc).continuousOn
      exact hc3'.congr fun t ht ↦ by dsimp only [X₃, variationNoise, M]; rw [min_eq_left ht.2]
    exact (hc1.add hc2).add hc3
  have hX_lp : ∀ t ≤ T, ∀ i : n,
      MemLp (fun ω ↦ linearItoVariation hW T X₀ A f σ t ω i) 2 P := fun t ht i ↦ by
    rw [linearItoVariation_eq_sum]
    have hlp1 : MemLp (fun ω ↦ X₁ t ω i) 2 P := by
      rw [show (fun ω ↦ X₁ t ω i) = fun ω ↦ ∑ k : n, Matrix.fundamentalMatrix A (t : ℝ) 0 i k *
        X₀ ω k from by ext ω; dsimp only [X₁, variationHom]; rw [min_eq_left ht, Matrix.mulVec,
        dotProduct]]
      exact memLp_finsetSum Finset.univ fun k _ ↦ (hX₀ k).2.const_mul _
    have hlp2 : MemLp (fun ω ↦ X₂ t ω i) 2 P := by
      rw [show (fun ω ↦ X₂ t ω i) = fun ω ↦ ∑ k : n, Matrix.fundamentalMatrix A (t : ℝ) 0 i k *
        (∫ s in Set.Ioc 0 t, g_f s ω ∂nnvolume) k from by
          ext ω; rw [hX₂_fac t ht ω, Matrix.mulVec, dotProduct]]
      exact memLp_finsetSum Finset.univ fun k _ ↦ (hG_lp t ht k).const_mul _
    have hlp3 : MemLp (fun ω ↦ X₃ t ω i) 2 P := by
      rw [show (fun ω ↦ X₃ t ω i) = fun ω ↦ ∑ k : n, Matrix.fundamentalMatrix A (t : ℝ) 0 i k *
        M t ω k from by
          ext ω; dsimp only [X₃, variationNoise, M]; rw [min_eq_left ht, Matrix.mulVec, dotProduct]]
      exact memLp_finsetSum Finset.univ fun k _ ↦ (memLp_finsetSum Finset.univ fun j _ ↦
        (hW j).memLp_itoIntegral (hW_cont j) (hH_σ_bi k j) t).const_mul _
    exact (hlp1.add hlp2).add hlp3
  exact ⟨hX_pred, hX_cont, hX_lp⟩

private lemma linearItoVariation_det_ae {Ω n : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {T : ℝ≥0} {X₀ : Ω → (n → ℝ)} {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_ae : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 (T : ℝ))))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {f : ℝ≥0 → Ω → (n → ℝ)} (hf_pred : IsPredictableL2ProcessOn ℱ P T f)
    {t : ℝ≥0} (ht : t ≤ T) (i : n) :
    ∀ᵐ ω ∂P,
      (variationHom T X₀ A t ω i + variationDrift T A f t ω i) =
        X₀ ω i + ∫ s in Set.Ioc 0 t,
          (A (s : ℝ) *ᵥ (variationHom T X₀ A s ω + variationDrift T A f s ω) + f s ω) i
            ∂nnvolume ∧
      IntegrableOn (fun s : ℝ≥0 ↦ A (s : ℝ) *ᵥ
        (variationHom T X₀ A s ω + variationDrift T A f s ω) + f s ω) (Set.Ioc 0 t) nnvolume := by
  have hf_ae_int : ∀ᵐ ω ∂P, ∀ k : n, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ if s ≤ T then f s ω k else 0) (Set.Ioc 0 S) nnvolume :=
    ae_all_iff.mpr fun k ↦
      ((isPredictableL2ProcessOn_iff.mp hf_pred) k).locallyBrownianIntegrable.ae_integrableOn
  filter_upwards [hf_ae_int] with ω hfi
  let f_ω : ℝ → (n → ℝ) := fun u ↦ if Real.toNNReal u ≤ T then f (Real.toNNReal u) ω else 0
  have hf_ω_int : IntervalIntegrable f_ω volume (0 : ℝ) (T : ℝ) := by
    have hi_nn : IntegrableOn (fun s ↦ if s ≤ T then f s ω else 0) (Set.Ioc 0 T) nnvolume :=
      integrable_pi_iff.mpr fun k ↦ (hfi k T).congr_fun
        (fun s _ ↦ by by_cases hs : s ≤ T <;> simp [hs]) measurableSet_Ioc
    simpa only [NNReal.coe_zero] using intervalIntegrable_toNNReal_of_integrableOn zero_le hi_nn
  obtain ⟨hy_cont, hy_eq⟩ := Matrix.variationOfConstants_eq_integral hA_ae hA_bdd hf_ω_int
    (X₀ ω) ⟨le_rfl, T.coe_nonneg⟩
  let y : ℝ → n → ℝ := fun r ↦ Matrix.fundamentalMatrix A r 0 *ᵥ X₀ ω +
    ∫ u in (0 : ℝ)..r, Matrix.fundamentalMatrix A r u *ᵥ f_ω u
  have hy_det : ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
      y (s : ℝ) = variationHom T X₀ A s ω + variationDrift T A f s ω := fun s hs ↦ by
    dsimp only [y, variationHom, variationDrift]; rw [min_eq_left hs.2]; congr 1
    rw [← NNReal.coe_zero, intervalIntegral_toNNReal_eq_setIntegral_Ioc hs.1]
    refine setIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := s)) fun u hu ↦ ?_
    dsimp only [f_ω]; rw [Real.toNNReal_coe, ite_left (hu.2.trans hs.2)]
  have hy_t := hy_eq (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hy_mul_int : IntervalIntegrable (fun u ↦ A u *ᵥ y u) volume (0 : ℝ) (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg, IntegrableOn, integrable_pi_iff]
    intro r
    have hsub_t : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.Icc (0 : ℝ) (T : ℝ) :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
    have hres := Measure.restrict_mono hsub_t (le_rfl : volume ≤ volume)
    have hy_c : ContinuousOn y (Set.Icc (0 : ℝ) (t : ℝ)) :=
      hy_cont.mono (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
    obtain ⟨Cy, hCy⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).exists_bound_of_continuousOn
      hy_c
    have hsum_int : ∀ k : n, IntegrableOn (fun u ↦ A u r k * y u k)
        (Set.Ioc (0 : ℝ) (t : ℝ)) volume := fun k ↦ by
      have hAm : AEStronglyMeasurable (fun u ↦ A u r k) (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
        (continuous_apply k).comp_aestronglyMeasurable
          ((continuous_apply r).comp_aestronglyMeasurable (hA_ae.mono_measure hres))
      have hym : AEStronglyMeasurable (fun u ↦ y u k) (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
        (continuous_apply k).comp_aestronglyMeasurable
          ((hy_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      refine Integrable.mono' (integrableOn_const (C := max KA 0 * max Cy 0)
        (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) (hAm.mul hym) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono hres hA_bdd] with u hu hka
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((Matrix.norm_apply_le_l2_opNorm (A u) r k).trans
        (hka.trans (le_max_left _ _)))
        ((norm_le_pi_norm (y u) k).trans ((hCy u (Set.Ioc_subset_Icc_self hu)).trans
          (le_max_left Cy 0))) (abs_nonneg _) (le_max_right _ _)
    have heq_r : (fun u ↦ (A u *ᵥ y u) r) = fun u ↦ ∑ k : n, A u r k * y u k := by
      ext u; simp [Matrix.mulVec, dotProduct]
    rw [heq_r]; exact integrable_finsetSum Finset.univ fun k _ ↦ hsum_int k
  have hf_t_int : IntervalIntegrable f_ω volume (0 : ℝ) (t : ℝ) := hf_ω_int.mono_set (by
    rw [Set.uIcc_of_le T.coe_nonneg, Set.uIcc_of_le t.coe_nonneg]
    exact Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  have hsum_int := hy_mul_int.add hf_t_int
  have hproj := (ContinuousLinearMap.proj (R := ℝ) i :
    (n → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hsum_int
  have hy_i : y (t : ℝ) i = X₀ ω i +
      (ContinuousLinearMap.proj (R := ℝ) i) (∫ u in (0 : ℝ)..(t : ℝ), A u *ᵥ y u + f_ω u) :=
    congrFun hy_t i
  rw [← hproj, ← NNReal.coe_zero, intervalIntegral_toNNReal_eq_setIntegral_Ioc zero_le] at hy_i
  have heq_y : y (t : ℝ) i = variationHom T X₀ A t ω i + variationDrift T A f t ω i :=
    congrFun (hy_det t ⟨zero_le, ht⟩) i
  have hint_nn : IntegrableOn (fun s : ℝ≥0 ↦ A (s : ℝ) *ᵥ
      (variationHom T X₀ A s ω + variationDrift T A f s ω) + f s ω) (Set.Ioc 0 t) nnvolume :=
    (integrableOn_nnvolume_Ioc_of_intervalIntegrable zero_le hsum_int).congr_fun
      (fun s hs ↦ by
        dsimp only [Pi.add_apply, f_ω]
        rw [Real.toNNReal_coe, ite_left (hs.2.trans ht), hy_det s ⟨zero_le, hs.2.trans ht⟩])
      measurableSet_Ioc
  refine ⟨?_, hint_nn⟩
  rw [← heq_y, hy_i]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  dsimp only [f_ω]; rw [Real.toNNReal_coe, ite_left (hs.2.trans ht),
    hy_det s ⟨zero_le, hs.2.trans ht⟩]; rfl

private lemma brownianIntegrable_ite_Ioc_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T t : ℝ≥0} (ht : t ≤ T)
    {a : ℝ → ℝ} {Ca : ℝ} (ha_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator a))
    (ha_bdd : ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), |a u| ≤ Ca)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun s ω ↦ (if s ∈ Set.Ioc 0 t then a (s : ℝ) else 0) * H s ω) := by
  have haT : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ T then a (s : ℝ) else 0) :=
    isStronglyPredictable_ite_le_of_indicator ℱ ha_meas
  have ha_Ioc0 : IsStronglyPredictable ℱ
      (fun s (_ : Ω) ↦ if s ∈ Set.Ioc 0 t then (if s ≤ T then a (s : ℝ) else 0) else 0) :=
    haT.measurable.isStronglyPredictable_ite_zero (P := fun s ↦ s ∈ Set.Ioc 0 t) measurableSet_Ioc
  have ha_Ioc : IsStronglyPredictable ℱ
      (fun s (_ : Ω) ↦ if s ∈ Set.Ioc 0 t then a (s : ℝ) else 0) := by
    have heq : (fun s (_ : Ω) ↦ if s ∈ Set.Ioc 0 t then a (s : ℝ) else 0) =
        fun s (_ : Ω) ↦ if s ∈ Set.Ioc 0 t then (if s ≤ T then a (s : ℝ) else 0) else 0 := by
      ext s _; by_cases hs : s ∈ Set.Ioc 0 t
      · rw [ite_left hs, ite_left hs, ite_left (hs.2.trans ht)]
      · rw [ite_right hs, ite_right hs]
    rw [heq]; exact ha_Ioc0
  have hpred := ha_Ioc.mul hH.isStronglyPredictable
  refine brownianIntegrable_of_timeMeasure hpred fun S ↦
    ((brownianIntegrable_memLp_timeMeasure hH S).const_mul (max Ca 0)).mono
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right Ca 0)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hs : s ∈ Set.Ioc 0 t
  · rw [ite_left hs, Real.norm_eq_abs]
    exact (ha_bdd (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr (hs.2.trans ht)⟩).trans
      (le_max_left _ _)
  · rw [ite_right hs, norm_zero]; exact le_max_right _ _

private lemma itoIntegral_ite_Ioc_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    hW.itoIntegral (fun s ω ↦ if s ∈ Set.Ioc 0 t then H s ω else 0) ≡ᵐ[P]
      hW.itoIntegral (fun s ω ↦ if s ≤ t then H s ω else 0) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h_le : BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then H s ω else 0) := hH.ite_le_const t
  have h_ioc : IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Set.Ioc 0 t then H s ω else 0) :=
    hH.isStronglyPredictable.measurable.isStronglyPredictable_ite_zero
      (P := fun s ↦ s ∈ Set.Ioc 0 t) measurableSet_Ioc
  refine (hW.itoIntegral_congr_indist hc h_le h_ioc fun S ↦ ?_).symm
  have hnull : ((timeMeasure S).prod P) ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hp
  have hs0 : 0 < s := pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, Set.mem_univ _⟩
  dsimp only [Function.uncurry]
  by_cases hst : s ≤ t
  · rw [ite_left hst, ite_left ⟨hs0, hst⟩]
  · rw [ite_right hst, ite_right fun h ↦ hst h.2]

private lemma linearItoVariation_stoc_fubini_ae {Ω n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {t : ℝ≥0} (ht : t ≤ T) (i : n) :
    ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 t, (A (s : ℝ) *ᵥ variationNoise hW T A σ s ω) i ∂nnvolume) =
        ∑ k : n, ∑ j : ι, (hW j).itoIntegral (variationFubiniKernel T t A σ i k j) t ω ∧
      IntegrableOn (fun s : ℝ≥0 ↦ A (s : ℝ) *ᵥ variationNoise hW T A σ s ω)
        (Set.Ioc 0 t) nnvolume := by
  let A_ind := (Set.Icc (0 : ℝ) (T : ℝ)).indicator A
  let A₀ : ℝ → Matrix n n ℝ := fun u ↦ if ‖A u‖ ≤ max KA 0 then A u else 0
  have hA₀_ind_eq : (Set.Icc (0 : ℝ) (T : ℝ)).indicator A₀ =
      ({u | ‖A_ind u‖ ≤ max KA 0}).indicator A_ind := by
    ext u r c; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ)
    · have ha : A_ind u = A u := Set.indicator_of_mem hu A
      by_cases hnorm : ‖A u‖ ≤ max KA 0
      · have hnorm' : u ∈ {u | ‖A_ind u‖ ≤ max KA 0} := by simpa only [Set.mem_ofPred_eq, ha]
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hnorm', ha]
        dsimp only [A₀]; rw [ite_left hnorm]
      · have hnorm' : u ∉ {u | ‖A_ind u‖ ≤ max KA 0} := by simpa only [Set.mem_ofPred_eq, ha]
        rw [Set.indicator_of_mem hu, Set.indicator_of_notMem hnorm']
        dsimp only [A₀]; rw [ite_right hnorm]
    · have ha : A_ind u = 0 := Set.indicator_of_notMem hu A
      have h0 : u ∈ {u | ‖A_ind u‖ ≤ max KA 0} := by
        rw [Set.mem_ofPred_eq, ha, norm_zero]; exact le_max_right _ _
      rw [Set.indicator_of_notMem hu, Set.indicator_of_mem h0, ha]
  have hA₀_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A₀) := by
    rw [hA₀_ind_eq]
    exact hA_meas.indicator (measurableSet_le hA_meas.norm.measurable measurable_const)
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  have hA₀_ae := aestronglyMeasurable_of_indicator_Icc hA₀_meas
  have hA₀_bdd : ∀ u, ‖A₀ u‖ ≤ max KA 0 := fun u ↦ by
    dsimp only [A₀]; split_ifs with h
    · exact h
    · rw [norm_zero]; exact le_max_right _ _
  have hAA₀_ae : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), A u = A₀ u :=
    hA_bdd.mono fun u hu ↦ by dsimp only [A₀]; rw [ite_left (hu.trans (le_max_left _ _))]
  have hAA₀_nn : ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (Set.Ioc 0 t)), A (s : ℝ) = A₀ (s : ℝ) :=
    ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
      (ae_nnvolume_Ioc_of_ae_Icc hAA₀_ae)
  obtain ⟨_, CΦ0, hΦ0_bdd⟩ := continuousOn_fundamentalMatrix_left_indicator_Icc
    hA_meas hA_bdd (t₀ := 0) ⟨le_rfl, T.coe_nonneg⟩
  have hΦ0_cont : ContinuousOn (fun s : ℝ≥0 ↦ Matrix.fundamentalMatrix A (s : ℝ) 0)
      (Set.Icc 0 T) :=
    (Matrix.continuousOn_fundamentalMatrix_left hA_ae hA_bdd ⟨le_rfl, T.coe_nonneg⟩).comp
      NNReal.continuous_coe.continuousOn fun _ hs ↦ ⟨hs.1, NNReal.coe_le_coe.mpr hs.2⟩
  have hΦ_eq_A₀ : ∀ v ∈ Set.Icc (0 : ℝ) (T : ℝ),
      Matrix.fundamentalMatrix A v 0 = Matrix.fundamentalMatrix A₀ v 0 := fun v hv ↦
    Matrix.fundamentalMatrix_congr_Icc hA_ae hA_bdd hAA₀_ae ⟨le_rfl, T.coe_nonneg⟩ hv
  have hA_entry_aesm : ∀ r c : n,
      AEStronglyMeasurable (fun s : ℝ≥0 ↦ A (s : ℝ) r c) (nnvolume.restrict (Set.Ioc 0 t)) :=
    fun r c ↦ (((continuous_apply c).comp (continuous_apply r)).comp_stronglyMeasurable
      (hA_meas.comp_measurable NNReal.continuous_coe.measurable)).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        have hsT : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
          ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr (hs.2.trans ht)⟩
        dsimp only [Function.comp_def]; rw [Set.indicator_of_mem hsT]; rfl)
  have hA₀_entry_aesm : ∀ r c : n,
      AEStronglyMeasurable (fun s : ℝ≥0 ↦ A₀ (s : ℝ) r c) (nnvolume.restrict (Set.Ioc 0 t)) :=
    fun r c ↦ (((continuous_apply c).comp (continuous_apply r)).comp_stronglyMeasurable
      (hA₀_meas.comp_measurable NNReal.continuous_coe.measurable)).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        have hsT : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
          ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr (hs.2.trans ht)⟩
        dsimp only [Function.comp_def]; rw [Set.indicator_of_mem hsT]; rfl)
  have hΦ_entry_aesm : ∀ r c : n,
      AEStronglyMeasurable (fun s : ℝ≥0 ↦ Matrix.fundamentalMatrix A (s : ℝ) 0 r c)
        (nnvolume.restrict (Set.Ioc 0 t)) := fun r c ↦
    (((continuous_apply c).comp_continuousOn ((continuous_apply r).comp_continuousOn hΦ0_cont)).mono
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht))).aestronglyMeasurable
      measurableSet_Ioc
  let w : n → ℝ≥0 → ℝ := fun k s ↦ (A₀ (s : ℝ) * Matrix.fundamentalMatrix A (s : ℝ) 0) i k
  have hw_meas : ∀ k : n, AEStronglyMeasurable (w k) (nnvolume.restrict (Set.Ioc 0 t)) := fun k ↦ by
    have hsum : w k = fun s : ℝ≥0 ↦ ∑ r : n,
        A₀ (s : ℝ) i r * Matrix.fundamentalMatrix A (s : ℝ) 0 r k := by
      ext s; dsimp only [w]; rw [Matrix.mul_apply]
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦
      (hA₀_entry_aesm i r).mul (hΦ_entry_aesm r k)
  have hw_bdd : ∀ k : n, ∃ C, ∀ s ∈ Set.Ioc 0 t, |w k s| ≤ C := fun k ↦
    ⟨max KA 0 * max CΦ0 0, fun s hs ↦ by
      have hsT : (s : ℝ) ∈ Set.Icc 0 (T : ℝ) :=
        ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr (hs.2.trans ht)⟩
      dsimp only [w]; rw [← Real.norm_eq_abs]
      exact ((Matrix.norm_apply_le_l2_opNorm _ i k).trans (Matrix.l2_opNorm_mul _ _)).trans
        (mul_le_mul (hA₀_bdd _) ((hΦ0_bdd _ hsT).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _))⟩
  have hΦA₀_int : IntervalIntegrable
      (fun v ↦ A₀ v * Matrix.fundamentalMatrix A₀ v 0) volume 0 (T : ℝ) := by
    have hΦA₀_cont : ContinuousOn (fun v ↦ Matrix.fundamentalMatrix A₀ v 0) (Set.Icc 0 (T : ℝ)) :=
      Matrix.continuousOn_fundamentalMatrix_left hA₀_ae
        (.of_forall fun v ↦ hA₀_bdd v) ⟨le_rfl, T.coe_nonneg⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (T : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound
      ((hA₀_ae.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).mul
        ((hΦA₀_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
      (max KA 0 * max CΦ0 0) ((ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ ?_)
    have hv_icc : v ∈ Set.Icc 0 (T : ℝ) := Set.Ioc_subset_Icc_self hv
    rw [← hΦ_eq_A₀ v hv_icc]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hA₀_bdd v)
      ((hΦ0_bdd v hv_icc).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
  have hw_tail : ∀ u ∈ Set.Ioc 0 t, ∀ k : n,
      (∫ s in Set.Ioc u t, w k s ∂nnvolume) =
        Matrix.fundamentalMatrix A (t : ℝ) 0 i k - Matrix.fundamentalMatrix A (u : ℝ) 0 i k := by
    intro u hu k
    have hu_le : u ≤ t := hu.2
    have hu_icc : (u : ℝ) ∈ Set.Icc 0 (T : ℝ) :=
      ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr (hu_le.trans ht)⟩
    have ht_icc : (t : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have h0_icc : (0 : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
    have h1 : IntervalIntegrable (fun v ↦ A₀ v * Matrix.fundamentalMatrix A₀ v 0) volume 0
        (u : ℝ) := hΦA₀_int.mono_set (by
      rw [Set.uIcc_of_le T.coe_nonneg, Set.uIcc_of_le u.coe_nonneg]
      exact Set.Icc_subset_Icc_right hu_icc.2)
    have h2 : IntervalIntegrable (fun v ↦ A₀ v * Matrix.fundamentalMatrix A₀ v 0) volume (u : ℝ)
        (t : ℝ) := hΦA₀_int.mono_set (by
      rw [Set.uIcc_of_le T.coe_nonneg, Set.uIcc_of_le (NNReal.coe_le_coe.mpr hu_le)]
      exact Set.Icc_subset_Icc hu_icc.1 ht_icc.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hΦ_t := Matrix.fundamentalMatrix_eq_integral hA₀_ae (.of_forall fun v ↦ hA₀_bdd v)
      h0_icc ht_icc
    have hΦ_u := Matrix.fundamentalMatrix_eq_integral hA₀_ae (.of_forall fun v ↦ hA₀_bdd v)
      h0_icc hu_icc
    have hdiff_mat : Matrix.fundamentalMatrix A (t : ℝ) 0 - Matrix.fundamentalMatrix A (u : ℝ) 0 =
        ∫ v in (u : ℝ)..(t : ℝ), A₀ v * Matrix.fundamentalMatrix A₀ v 0 := by
      rw [hΦ_eq_A₀ _ ht_icc, hΦ_eq_A₀ _ hu_icc, hΦ_t, hΦ_u, ← hadd]; abel
    let L_ik : Matrix n n ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := (continuous_apply k).comp (continuous_apply i) }
    have hcomm := L_ik.intervalIntegral_comp_comm h2
    have hcongr_v : ∫ v in (u : ℝ)..(t : ℝ), (A₀ v * Matrix.fundamentalMatrix A₀ v 0) i k =
        ∫ v in (u : ℝ)..(t : ℝ), (A₀ v * Matrix.fundamentalMatrix A v 0) i k := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hu_le)] at hv
      rw [hΦ_eq_A₀ v ⟨hu_icc.1.trans hv.1, hv.2.trans ht_icc.2⟩]
    rw [show (∫ s in Set.Ioc u t, w k s ∂nnvolume) =
        ∫ v in (u : ℝ)..(t : ℝ), (A₀ v * Matrix.fundamentalMatrix A v 0) i k from
      (intervalIntegral_toNNReal_eq_setIntegral_Ioc hu_le
        (fun v ↦ (A₀ v * Matrix.fundamentalMatrix A v 0) i k)).symm,
      ← hcongr_v]
    change _ = L_ik (Matrix.fundamentalMatrix A (t : ℝ) 0 - Matrix.fundamentalMatrix A (u : ℝ) 0)
    rw [hdiff_mat]; exact hcomm
  have hH_σ_bi : ∀ k j, BrownianIntegrable ℱ P (variationNoiseKernel T A σ k j) := fun k j ↦
    brownianIntegrable_fundamentalMatrix_mul_sigma hA_meas hA_bdd hσ_bi zero_le k j
  have hM_cont : ∀ᵐ ω ∂P, ∀ k j,
      Continuous (fun s ↦ (hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦
      (hW j).ae_continuous_itoIntegral (hW_cont j) (hH_σ_bi k j)
  have hM_zero : ∀ᵐ ω ∂P, ∀ k j,
      (hW j).itoIntegral (variationNoiseKernel T A σ k j) 0 ω = 0 :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦
      (hW j).itoIntegral_zero_ae_eq (hW_cont j) (hH_σ_bi k j)
  have hfub : ∀ᵐ ω ∂P, ∀ k j,
      (∫ s in Set.Ioc 0 t, w k s *
        ((hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω -
         (hW j).itoIntegral (variationNoiseKernel T A σ k j) 0 ω) ∂nnvolume) =
      (hW j).itoIntegral (variationFubiniKernel T t A σ i k j) t ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ by
      have hfub0 := (hW j).weighted_stochastic_fubini_Ioc_ae_eq (hW_cont j) (hH_σ_bi k j) zero_le
        (hw_meas k) (hw_bdd k)
      refine hfub0.mono fun ω hω ↦ ?_
      dsimp only at hω; rw [hω]; congr 1; ext u ω'; dsimp only [variationFubiniKernel]
      by_cases hu : u ∈ Set.Ioc 0 t
      · rw [ite_left hu, ite_left hu, hw_tail u hu k]
      · rw [ite_right hu, ite_right hu]
  have hAnn_bdd : ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (Set.Ioc 0 t)), ‖A (s : ℝ)‖ ≤ KA :=
    ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
      (ae_nnvolume_Ioc_of_ae_Icc hA_bdd)
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  filter_upwards [hM_cont, hM_zero, hfub] with ω hMc hMz hfb
  have hX₃_cont : ContinuousOn (fun s : ℝ≥0 ↦ variationNoise hW T A σ s ω) (Set.Icc 0 T) := by
    have hX₃' : ContinuousOn (fun s : ℝ≥0 ↦ Matrix.fundamentalMatrix A (s : ℝ) 0 *ᵥ
        fun k ↦ ∑ j : ι, (hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω)
        (Set.Icc 0 T) := by
      refine continuousOn_pi.mpr fun r ↦ ?_
      change ContinuousOn (fun s : ℝ≥0 ↦ ∑ k : n, Matrix.fundamentalMatrix A (s : ℝ) 0 r k *
        ∑ j : ι, (hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω) (Set.Icc 0 T)
      exact continuousOn_finsetSum Finset.univ fun k _ ↦
        (((continuous_apply k).comp (continuous_apply r)).comp_continuousOn hΦ0_cont).mul
          (continuousOn_finsetSum Finset.univ fun j _ ↦ (hMc k j).continuousOn)
    exact hX₃'.congr fun s hs ↦ by dsimp only [variationNoise]; rw [min_eq_left hs.2]
  have hint_X₃ : IntegrableOn (fun s : ℝ≥0 ↦ A (s : ℝ) *ᵥ variationNoise hW T A σ s ω)
      (Set.Ioc 0 t) nnvolume := by
    rw [IntegrableOn, integrable_pi_iff]; intro r
    obtain ⟨Cv, hCv⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (hX₃_cont.mono (Set.Icc_subset_Icc_right ht))
    have hsum_int : ∀ k : n, IntegrableOn
        (fun s : ℝ≥0 ↦ A (s : ℝ) r k * variationNoise hW T A σ s ω k)
        (Set.Ioc 0 t) nnvolume := fun k ↦ by
      have hvm : AEStronglyMeasurable (fun s ↦ variationNoise hW T A σ s ω k)
          (nnvolume.restrict (Set.Ioc 0 t)) :=
        (((continuous_apply k).comp_continuousOn
          (hX₃_cont.mono (Set.Icc_subset_Icc_right ht))).mono
            Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      refine Integrable.mono' (integrableOn_const (C := max KA 0 * max Cv 0)
        (hs := by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
        ((hA_entry_aesm r k).mul hvm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hAnn_bdd] with s hs hka
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((Matrix.norm_apply_le_l2_opNorm (A (s : ℝ)) r k).trans
        (hka.trans (le_max_left _ _)))
        ((norm_le_pi_norm _ k).trans ((hCv s (Set.Ioc_subset_Icc_self hs)).trans
          (le_max_left Cv 0))) (abs_nonneg _) (le_max_right _ _)
    have heq_r : (fun s : ℝ≥0 ↦ (A (s : ℝ) *ᵥ variationNoise hW T A σ s ω) r) =
        fun s : ℝ≥0 ↦ ∑ k : n, A (s : ℝ) r k * variationNoise hW T A σ s ω k := by
      ext s; simp [Matrix.mulVec, dotProduct]
    rw [heq_r]; exact integrable_finsetSum Finset.univ fun k _ ↦ hsum_int k
  refine ⟨?_, hint_X₃⟩
  have hterm_int : ∀ k : n, ∀ j : ι, IntegrableOn (fun s : ℝ≥0 ↦ w k s *
      ((hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω -
       (hW j).itoIntegral (variationNoiseKernel T A σ k j) 0 ω)) (Set.Ioc 0 t) nnvolume :=
    fun k j ↦ by
      obtain ⟨Cw, hCw⟩ := hw_bdd k
      have hcI : ContinuousOn (fun s : ℝ≥0 ↦ (hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω
          - (hW j).itoIntegral (variationNoiseKernel T A σ k j) 0 ω) (Set.Icc 0 t) :=
        ((hMc k j).sub continuous_const).continuousOn
      obtain ⟨CI, hCI⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hcI
      refine Integrable.of_bound ((hw_meas k).mul
        ((hcI.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
        (max Cw 0 * max CI 0) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul ((hCw s hs).trans (le_max_left _ _))
        ((hCI s (Set.Ioc_subset_Icc_self hs)).trans (le_max_left CI 0))
        (norm_nonneg _) (le_max_right _ _)
  have hae_eq : (fun s : ℝ≥0 ↦ (A (s : ℝ) *ᵥ variationNoise hW T A σ s ω) i) =ᵐ[
      nnvolume.restrict (Set.Ioc 0 t)] fun s : ℝ≥0 ↦ ∑ k : n, ∑ j : ι, w k s *
        ((hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω -
         (hW j).itoIntegral (variationNoiseKernel T A σ k j) 0 ω) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hAA₀_nn] with s hs hAeq
    rw [hAeq]
    have hV : variationNoise hW T A σ s ω =
        Matrix.fundamentalMatrix A (s : ℝ) 0 *ᵥ fun k ↦
          ∑ j : ι, (hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω := by
      dsimp only [variationNoise]; rw [min_eq_left (hs.2.trans ht)]
    rw [hV, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change w k s * ∑ j : ι, (hW j).itoIntegral (variationNoiseKernel T A σ k j) s ω = _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hMz k j, sub_zero]
  rw [integral_congr_ae hae_eq, integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int k j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int k j]
  exact Finset.sum_congr rfl fun j _ ↦ hfb k j

private lemma linearItoVariation_stoc_ae {Ω n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {t : ℝ≥0} (ht : t ≤ T) (i : n) :
    ∀ᵐ ω ∂P,
      variationNoise hW T A σ t ω i =
        (∫ s in Set.Ioc 0 t, (A (s : ℝ) *ᵥ variationNoise hW T A σ s ω) i ∂nnvolume) +
          ∑ j : ι, (hW j).itoIntegral
            (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω ∧
      IntegrableOn (fun s : ℝ≥0 ↦ A (s : ℝ) *ᵥ variationNoise hW T A σ s ω)
        (Set.Ioc 0 t) nnvolume := by
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  obtain ⟨hΦ_meas, CΦ, hΦ_bdd⟩ := continuousOn_fundamentalMatrix_left_indicator_Icc
    hA_meas hA_bdd (t₀ := 0) ⟨le_rfl, T.coe_nonneg⟩
  have hH_σ_bi : ∀ k j, BrownianIntegrable ℱ P (variationNoiseKernel T A σ k j) := fun k j ↦
    brownianIntegrable_fundamentalMatrix_mul_sigma hA_meas hA_bdd hσ_bi zero_le k j
  let c : n → ℝ := fun k ↦ Matrix.fundamentalMatrix A (t : ℝ) 0 i k
  let G : n → ι → ℝ≥0 → Ω → ℝ := fun k j s ω ↦
    if s ∈ Set.Ioc 0 t then c k * variationNoiseKernel T A σ k j s ω else 0
  let D : n → ι → ℝ≥0 → Ω → ℝ := fun k j s ω ↦
    (if s ∈ Set.Ioc 0 t then Matrix.fundamentalMatrix A (s : ℝ) 0 i k else 0) *
      variationNoiseKernel T A σ k j s ω
  let F : n → ι → ℝ≥0 → Ω → ℝ := fun k j ↦ variationFubiniKernel T t A σ i k j
  have hG_bi : ∀ k j, BrownianIntegrable ℱ P (G k j) := fun k j ↦ by
    have hsp := ((hH_σ_bi k j).const_mul
      (c k)).isStronglyPredictable.measurable.isStronglyPredictable_ite_zero
      (P := fun s ↦ s ∈ Set.Ioc 0 t) measurableSet_Ioc
    refine brownianIntegrable_of_timeMeasure hsp fun S ↦
      (brownianIntegrable_memLp_timeMeasure ((hH_σ_bi k j).const_mul (c k)) S).mono
        (hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry, G]
    by_cases hs : s ∈ Set.Ioc 0 t
    · rw [ite_left hs]
    · rw [ite_right hs, norm_zero]; exact norm_nonneg _
  have hD_bi : ∀ k j, BrownianIntegrable ℱ P (D k j) := fun k j ↦ by
    have hΦ_ik_meas : StronglyMeasurable
        ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ Matrix.fundamentalMatrix A u 0 i k) := by
      rw [show ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ Matrix.fundamentalMatrix A u 0 i k) =
          fun u ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator
            (fun v ↦ Matrix.fundamentalMatrix A v 0) u i k from by
          ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hu]]
      exact ((continuous_apply k).comp (continuous_apply i)).comp_stronglyMeasurable hΦ_meas
    refine brownianIntegrable_ite_Ioc_mul ht hΦ_ik_meas (Ca := CΦ) (fun u hu ↦ ?_) (hH_σ_bi k j)
    simpa only [Real.norm_eq_abs] using (Matrix.norm_apply_le_l2_opNorm _ i k).trans (hΦ_bdd u hu)
  have hGFD : ∀ k j, G k j = F k j + D k j := fun k j ↦ by
    ext s ω; dsimp only [Pi.add_apply, G, F, D, c, variationFubiniKernel]
    by_cases hs : s ∈ Set.Ioc 0 t
    · rw [ite_left hs, ite_left hs, ite_left hs]; ring
    · rw [ite_right hs, ite_right hs, ite_right hs, zero_mul, add_zero]
  have hF_bi : ∀ k j, BrownianIntegrable ℱ P (F k j) := fun k j ↦ by
    rw [show F k j = G k j - D k j from by ext s ω; simp [hGFD k j]]
    exact (hG_bi k j).sub (hD_bi k j)
  have hG_eval : ∀ k j,
      (fun ω ↦ c k * (hW j).itoIntegral (variationNoiseKernel T A σ k j) t ω) =ᵐ[P]
        (hW j).itoIntegral (G k j) t := fun k j ↦ by
    have h1 := ((hW j).itoIntegral_const_mul_indist (hW_cont j) (hH_σ_bi k j) (c k)).ae_eq_eval t
    have h2 := ((hW j).itoIntegral_indicator_Iic_indist (hW_cont j)
      ((hH_σ_bi k j).const_mul (c k)) t).ae_eq_eval t
    have h3 := (itoIntegral_ite_Ioc_indist (hW j) (hW_cont j)
      ((hH_σ_bi k j).const_mul (c k)) t).ae_eq_eval t
    simp only [min_self] at h2; exact (h1.symm.trans h2.symm).trans h3.symm
  have hsplit_eval : ∀ k j, (hW j).itoIntegral (G k j) t =ᵐ[P]
      fun ω ↦ (hW j).itoIntegral (F k j) t ω + (hW j).itoIntegral (D k j) t ω := fun k j ↦ by
    have hadd := ((hW j).itoIntegral_add_indist (hW_cont j) (hF_bi k j) (hD_bi k j)).ae_eq_eval t
    rw [← hGFD k j] at hadd; exact hadd
  have hD_sum_eval : ∀ j : ι, (fun ω ↦ ∑ k : n, (hW j).itoIntegral (D k j) t ω) =ᵐ[P]
      (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t := fun j ↦ by
    have hsum1 := (itoIntegral_finsetSum_indist (hW j) (hW_cont j) fun k ↦ hD_bi k j).ae_eq_eval t
    have hsum_eq : (∑ k : n, fun s ω ↦ D k j s ω) = fun s (_ : Ω) ↦
        if s ∈ Set.Ioc 0 t then (if s ≤ T then σ (s : ℝ) i j else 0) else 0 := by
      ext s ω; simp only [Finset.sum_apply, D, variationNoiseKernel]
      by_cases hs : s ∈ Set.Ioc 0 t
      · have hsT : s ≤ T := hs.2.trans ht; simp only [ite_left hs, ite_left hsT]
        have heq_mul : (∑ k : n, Matrix.fundamentalMatrix A (s : ℝ) 0 i k *
            (Matrix.fundamentalMatrix A 0 (s : ℝ) * σ (s : ℝ)) k j) =
            ((Matrix.fundamentalMatrix A (s : ℝ) 0 *
              Matrix.fundamentalMatrix A 0 (s : ℝ)) * σ (s : ℝ)) i j := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
        rw [heq_mul, Matrix.fundamentalMatrix_mul_fundamentalMatrix hA_ae hA_bdd
          ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hsT⟩ ⟨le_rfl, T.coe_nonneg⟩
          ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hsT⟩,
          Matrix.fundamentalMatrix_self, Matrix.one_mul]
      · simp only [ite_right hs, zero_mul, Finset.sum_const_zero]
    have h2 := (itoIntegral_ite_Ioc_indist (hW j) (hW_cont j) (hσ_bi i j) t).ae_eq_eval t
    have h3 := ((hW j).itoIntegral_indicator_Iic_indist (hW_cont j) (hσ_bi i j) t).ae_eq_eval t
    simp only [min_self] at h3
    rw [show (∑ k : n, D k j) = ∑ k : n, fun s ω ↦ D k j s ω from rfl, hsum_eq] at hsum1
    exact ((hsum1.symm).trans h2).trans h3
  have hfub := linearItoVariation_stoc_fubini_ae (hW := hW) hW_cont hA_meas hA_bdd hσ_bi ht i
  filter_upwards [hfub, ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hG_eval k j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hsplit_eval k j,
    ae_all_iff.mpr hD_sum_eval] with ω ⟨hf_eq, hint⟩ hG_ω hsp_ω hD_ω
  refine ⟨?_, hint⟩
  have hX₃_exp : variationNoise hW T A σ t ω i =
      ∑ k : n, ∑ j : ι, c k * (hW j).itoIntegral (variationNoiseKernel T A σ k j) t ω := by
    dsimp only [variationNoise, c]; rw [min_eq_left ht, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  calc variationNoise hW T A σ t ω i
      = ∑ k : n, ∑ j : ι,
          ((hW j).itoIntegral (F k j) t ω + (hW j).itoIntegral (D k j) t ω) := by
        rw [hX₃_exp]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
          (hG_ω k j).trans (hsp_ω k j)
    _ = (∑ k : n, ∑ j : ι, (hW j).itoIntegral (F k j) t ω) +
          (∑ j : ι, ∑ k : n, (hW j).itoIntegral (D k j) t ω) := by
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun k j ↦ (hW j).itoIntegral (D k j) t ω)]
    _ = (∫ s in Set.Ioc 0 t, (A (s : ℝ) *ᵥ variationNoise hW T A σ s ω) i ∂nnvolume) +
          ∑ j : ι, (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω := by
        rw [hf_eq]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hD_ω j

end PrivateHelpers

/-! ### 1. Existence and Uniqueness Equivalence via Stochastic Variation of Constants -/

section VariationExistence

variable {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Existence of finite-horizon linear Itô SDE solutions**: under Carathéodory bounds on `A`,
`linearItoVariation hW T X₀ A f σ` is a genuine solution to
`IsLinearItoProcessOn ℱ W P hW T · X₀ A f σ`. -/
theorem isLinearItoProcessOn_linearItoVariation [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {f : ℝ≥0 → Ω → (n → ℝ)} (hf_pred : IsPredictableL2ProcessOn ℱ P T f)
    {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) :
    IsLinearItoProcessOn ℱ W P hW T (linearItoVariation hW T X₀ A f σ) X₀ A f σ := by
  have hA_ae := aestronglyMeasurable_of_indicator_Icc hA_meas
  obtain ⟨hpred, hcont, hlp⟩ :=
    linearItoVariation_regularity hW_cont hX₀ hA_meas hA_bdd hf_pred hσ_bi
  refine isLinearItoProcessOn_iff.mpr ⟨hX₀, hpred, hcont, hlp, hf_pred, hσ_bi, fun t ht i ↦ ?_⟩
  have hdet := linearItoVariation_det_ae (X₀ := X₀) hA_ae hA_bdd hf_pred ht i
  have hstoc := linearItoVariation_stoc_ae (hW := hW) hW_cont hA_meas hA_bdd hσ_bi ht i
  filter_upwards [hdet, hstoc] with ω ⟨hdet_eq, hdet_int⟩ ⟨hstoc_eq, hstoc_int⟩
  have heq_sum : (fun s : ℝ≥0 ↦ (A (s : ℝ) *ᵥ linearItoVariation hW T X₀ A f σ s ω + f s ω) i) =
      fun s : ℝ≥0 ↦
        (A (s : ℝ) *ᵥ (variationHom T X₀ A s ω + variationDrift T A f s ω) + f s ω) i +
          (A (s : ℝ) *ᵥ variationNoise hW T A σ s ω) i := by
    ext s; rw [linearItoVariation_eq_sum]; dsimp only [Pi.add_apply]
    rw [Matrix.mulVec_add]; dsimp only [Pi.add_apply]; ring
  rw [heq_sum,
    integral_add ((integrable_pi_iff.mp hdet_int) i) ((integrable_pi_iff.mp hstoc_int) i)]
  dsimp only [Pi.add_apply] at hdet_eq
  rw [linearItoVariation_eq_sum]; dsimp only [Pi.add_apply]; linarith [hdet_eq, hstoc_eq]

/-- **Pathwise uniqueness identification with `linearItoVariation`**: any finite-horizon linear
Itô process `X` solving `IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ` agrees `P`-almost surely
with `linearItoVariation hW T X₀ A f σ` simultaneously for all `t ≤ T`. -/
theorem IsLinearItoProcessOn.ae_eqOn_Icc_linearItoVariation [Fintype n] [DecidableEq n]
    [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = linearItoVariation hW T X₀ A f σ t ω := by
  rcases isLinearItoProcessOn_iff.mp hX with ⟨hX₀, _, _, _, hf_pred, hσ_bi, _⟩
  exact hX.ae_eqOn_Icc_of_isLinearItoProcessOn
    (isLinearItoProcessOn_linearItoVariation hW_cont hX₀ hA_meas hA_bdd hf_pred hσ_bi)
    hA_meas hA_bdd

/-- **Fixed-time uniqueness identification with `linearItoVariation`**: for `t ≤ T`, any solution
`X` to `IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ` satisfies
`X t =ᵐ[P] linearItoVariation hW T X₀ A f σ t`. -/
theorem IsLinearItoProcessOn.ae_eq_linearItoVariation [Fintype n] [DecidableEq n]
    [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)}
    {A : ℝ → Matrix n n ℝ} {f : ℝ≥0 → Ω → (n → ℝ)} {σ : ℝ → Matrix n ι ℝ}
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A f σ) {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hA_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {t : ℝ≥0} (ht : t ≤ T) :
    X t =ᵐ[P] linearItoVariation hW T X₀ A f σ t :=
  (hX.ae_eqOn_Icc_linearItoVariation hW_cont hA_meas hA_bdd).mono fun _ hω ↦ hω t ht

end VariationExistence

end ProbabilityTheory

end
