/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Decision.QuantileEnvelope.Envelope
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional Quantile-Envelope Risk Measures

This module develops conditional quantile-envelope risk measures via regular conditional
distributions (`ProbabilityTheory.condDistrib`), proving $\mathcal{G}$-measurability,
support-boundedness, almost-everywhere monotonicity, subadditivity, $\mathcal{G}$-translation
invariance, $\mathcal{G}$-positive homogeneity, trivial-$\sigma$-algebra reduction, and
independent-factor evaluation. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.condLaw`: regular conditional law of a real random variable given a
  sub-$\sigma$-algebra, realized as a Markov kernel via `ProbabilityTheory.condDistrib`.
* `ProbabilityTheory.condQuantileEnvelopeRisk`: conditional quantile-envelope risk measure
  `ω ↦ quantileEnvelopeRisk M (condLaw m P X ω)`.

## Main results

* `ProbabilityTheory.measurable_spectralRiskMeasure_kernel`,
  `ProbabilityTheory.measurable_condQuantileEnvelopeRisk_of_finite`,
  `ProbabilityTheory.aestronglyMeasurable_condQuantileEnvelopeRisk`,
  `ProbabilityTheory.memLp_condQuantileEnvelopeRisk`: kernel measurability, finite-envelope
  measurability, almost-everywhere $\mathcal{G}$-measurability on $L^2$, and $L^2$ integrability.
* `ProbabilityTheory.condQuantileEnvelopeRisk_congr_ae`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_ae_bounds`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_mono_ae_of_ae_bound`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_mono_ae`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_add_le_ae_of_ae_bound`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_add_le_ae`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_add_const_ae_of_ae_bound`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_add_const_ae`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_mul_nonneg_ae_of_ae_bound`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_mul_nonneg_ae`: almost-sure support bounds and
  conditional coherence properties (monotonicity, subadditivity, $\mathcal{G}$-translation
  invariance, and $\mathcal{G}$-positive homogeneity).
* `ProbabilityTheory.condLaw_comp_indep_ae`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_indep_ae`,
  `ProbabilityTheory.condQuantileEnvelopeRisk_trivial_ae`: independent-factor disintegration and
  trivial-$\sigma$-algebra reduction to unconditional quantile-envelope risk.

## References

* H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, 2nd ed.,
  Walter de Gruyter, Berlin, 2004, Ch. 4 and Ch. 11, ISBN 3-11-018346-3.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021, Ch. 8,
  doi:10.1007/978-3-030-61871-1.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Regular Conditional Law and Kernel Measurability -/

section ConditionalDefs

/-- Regular conditional law of `X : Ω → ℝ` given a sub-σ-algebra `m` on `Ω`, realized as a
Markov kernel `(Ω, m) ⇝ ℝ` via `ProbabilityTheory.condDistrib`. -/
@[expose] noncomputable def condLaw {Ω : Type*} (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) : @Kernel Ω ℝ m _ :=
  @condDistrib Ω Ω ℝ _ _ _ m0 m X id P _

/-- Definitional equality for `ProbabilityTheory.condLaw`. -/
lemma condLaw_def {Ω : Type*} (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) :
    condLaw m P X = @condDistrib Ω Ω ℝ _ _ _ m0 m X id P _ := rfl

instance instIsMarkovKernelCondLaw {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) :
    @IsMarkovKernel Ω ℝ m _ (condLaw m P X) := by
  rw [condLaw_def]; infer_instance

/-- **Kernel measurability of `spectralRiskMeasure`**: for any risk spectrum `σ` and any Markov
kernel `κ : Kernel Ω ℝ`, `ω ↦ spectralRiskMeasure σ (κ ω)` is measurable. -/
@[fun_prop]
theorem measurable_spectralRiskMeasure_kernel {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω ℝ) [IsMarkovKernel κ] {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    Measurable (fun ω ↦ spectralRiskMeasure σ (κ ω)) := by
  let ν : Measure (Set.Ioo (0 : ℝ) 1) := volume.comap Subtype.val
  have _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image' hs)
      volume MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Ioo]
    simp⟩
  have hσ_mono : Monotone fun t : Set.Ioo (0 : ℝ) 1 ↦ σ t.1 :=
    fun ⟨_, ht₁⟩ ⟨_, ht₂⟩ h ↦ hσ.monotoneOn ⟨ht₁.1.le, ht₁.2⟩ ⟨ht₂.1.le, ht₂.2⟩ h
  have hσ_meas : Measurable fun t : Set.Ioo (0 : ℝ) 1 ↦ σ t.1 := hσ_mono.measurable
  have hq_meas : Measurable fun q : Ω × Set.Ioo (0 : ℝ) 1 ↦ (κ q.1).quantile q.2 :=
    Measure.measurable_quantile_cdf_family κ κ.measurable inferInstance
  have hprod : StronglyMeasurable fun q : Ω × Set.Ioo (0 : ℝ) 1 ↦ σ q.2.1 * (κ q.1).quantile q.2 :=
    ((hσ_meas.comp measurable_snd).mul hq_meas).stronglyMeasurable
  have hint_eq : ∀ ω : Ω, spectralRiskMeasure σ (κ ω) =
      ∫ t : Set.Ioo (0 : ℝ) 1, σ t.1 * (κ ω).quantile t.1 ∂ν := fun ω ↦ by
    rw [spectralRiskMeasure_apply, ← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integral_map]
  simp_rw [hint_eq]
  exact hprod.integral_prod_right'.measurable

/-- **Conditional quantile-envelope risk measure** of `X : Ω → ℝ` given a sub-σ-algebra `m`:
$\sigma_M(X \mid m)(\omega) = \Sigma_M(\mathcal{L}(X \mid m)(\omega))$. -/
@[expose] noncomputable def condQuantileEnvelopeRisk {Ω : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (M : Set (ℝ → ℝ)) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  quantileEnvelopeRisk M (condLaw m P X ω)

/-- Definitional equality for `ProbabilityTheory.condQuantileEnvelopeRisk`. -/
lemma condQuantileEnvelopeRisk_def {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (M : Set (ℝ → ℝ)) (X : Ω → ℝ) :
    condQuantileEnvelopeRisk m P M X = fun ω ↦ quantileEnvelopeRisk M (condLaw m P X ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.condQuantileEnvelopeRisk`. -/
@[simp, grind =] lemma condQuantileEnvelopeRisk_apply {Ω : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (M : Set (ℝ → ℝ)) (X : Ω → ℝ) (ω : Ω) :
    condQuantileEnvelopeRisk m P M X ω = quantileEnvelopeRisk M (condLaw m P X ω) := rfl

end ConditionalDefs

/-! ### 2. Disintegration Helpers and Conditional Coherence -/

section CondProperties

private noncomputable def kernelOfMs {Ω α : Type*} (m : MeasurableSpace Ω) [MeasurableSpace α]
    (toFun : Ω → Measure α)
    (h : ∀ s, MeasurableSet s → @Measurable Ω ℝ≥0∞ m _ (fun ω ↦ toFun ω s)) :
    @Kernel Ω α m _ :=
  @Kernel.mk Ω α m _ toFun (@Measure.measurable_of_measurable_coe α Ω _ m toFun h)

private lemma kernelOfMs_apply {Ω α : Type*} (m : MeasurableSpace Ω) [MeasurableSpace α]
    (toFun : Ω → Measure α)
    (h : ∀ s, MeasurableSet s → @Measurable Ω ℝ≥0∞ m _ (fun ω ↦ toFun ω s)) (ω : Ω) :
    kernelOfMs m toFun h ω = toFun ω := rfl

private lemma measurable_lintegral_kernel_prod_right_of_ms {Ω β : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace β] (κ : @Kernel Ω β m _) [@IsSFiniteKernel Ω β m _ κ] {f : Ω → β → ℝ≥0∞}
    (hf : @Measurable (Ω × β) ℝ≥0∞ (m.prod inferInstance) _ (Function.uncurry f)) :
    @Measurable Ω ℝ≥0∞ m _ (fun ω ↦ ∫⁻ b, f ω b ∂(κ ω)) :=
  Measurable.lintegral_kernel_prod_right hf

private lemma measurable_lintegral_prod_right'_of_ms {Ω β : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace β] (μ : Measure β) [SFinite μ] {f : Ω × β → ℝ≥0∞}
    (hf : @Measurable (Ω × β) ℝ≥0∞ (m.prod inferInstance) _ f) :
    @Measurable Ω ℝ≥0∞ m _ (fun ω ↦ ∫⁻ b, f (ω, b) ∂μ) :=
  Measurable.lintegral_prod_right' hf

private lemma map_apply_prod_trim {Ω α : Type*} (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) {f : Ω → Ω × α}
    (hf : @AEMeasurable Ω (Ω × α) (m.prod inferInstance) m0 f P)
    {s : Set (Ω × α)} (hs : @MeasurableSet (Ω × α) (m.prod inferInstance) s) :
    (@Measure.map Ω (Ω × α) m0 (m.prod inferInstance) f P) s = P (f ⁻¹' s) :=
  Measure.map_apply_of_aemeasurable hf hs

private lemma aemeasurable_id_prodMk {Ω α : Type*} (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    [MeasurableSpace α] (hm : m ≤ m0) (P : Measure Ω) {g : Ω → α} (hg : AEMeasurable g P) :
    @AEMeasurable Ω (Ω × α) (m.prod inferInstance) m0 (fun ω ↦ (ω, g ω)) P :=
  @AEMeasurable.prodMk Ω Ω α m0 m _ P id g (aemeasurable_id'' P hm) hg

private lemma lintegral_map_prod_trim {Ω α : Type*} (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) {φ : Ω → Ω × α}
    (hφ : @AEMeasurable Ω (Ω × α) (m.prod inferInstance) m0 φ P) {g : Ω × α → ℝ≥0∞}
    (hg : @Measurable (Ω × α) ℝ≥0∞ (m.prod inferInstance) _ g) :
    ∫⁻ z, g z ∂(@Measure.map Ω (Ω × α) m0 (m.prod inferInstance) φ P) = ∫⁻ ω, g (φ ω) ∂P :=
  @MeasureTheory.lintegral_map' Ω (Ω × α) m0 (m.prod inferInstance) P g φ
    (@Measurable.aemeasurable (Ω × α) ℝ≥0∞ (m.prod inferInstance) _ g _ hg) hφ

private lemma condLaw_eq_map_pair_ae {Ω E : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsFiniteMeasure P]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {Z : Ω → E} (hZ : AEMeasurable Z P) {f : E → ℝ} (hf : Measurable f) :
    ∀ᵐ ω ∂P, condLaw m P (f ∘ Z) ω =
      (@condDistrib Ω Ω E _ _ _ m0 m Z id P _ ω).map f := by
  have hid := aemeasurable_id'' P hm
  have hcd := condDistrib_comp (mα := m0) (mβ := m) (μ := P) hid hZ hf
  rw [← trim_eq_map hm] at hcd
  filter_upwards [ae_of_ae_trim hm hcd] with ω hω
  rw [condLaw_def, hω, Kernel.map_apply _ hf]

private lemma condDistrib_pair_comp_eq {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    @condDistrib Ω Ω (ℝ × ℝ) _ _ _ m0 m (fun ω ↦ (X ω, Y ω)) id P _ ∘ₘ P.trim hm =
      P.map (fun ω ↦ (X ω, Y ω)) := by
  have hid := aemeasurable_id'' P hm
  rw [trim_eq_map hm]
  exact condDistrib_comp_map (mα := m0) (mβ := m) hid (hX.prodMk hY)

private lemma condDistrib_pair_ae_mem {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hs_ae : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ s) :
    ∀ᵐ ω ∂P,
      ∀ᵐ p ∂(@condDistrib Ω Ω (ℝ × ℝ) _ _ _ m0 m (fun ω ↦ (X ω, Y ω)) id P _ ω),
        p ∈ s := by
  have hmap : ∀ᵐ p ∂(@condDistrib Ω Ω (ℝ × ℝ) _ _ _ m0 m (fun ω ↦ (X ω, Y ω)) id P _ ∘ₘ
      P.trim hm), p ∈ s := by
    rw [condDistrib_pair_comp_eq hm P hX hY]
    exact (ae_map_iff (p := (· ∈ s)) (hX.prodMk hY) hs).mpr hs_ae
  exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp hmap)

private lemma condDistrib_pair_memLp_ae {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {proj : ℝ × ℝ → ℝ} (hproj : Measurable proj) (hZ : MemLp (proj ∘ fun ω ↦ (X ω, Y ω)) 2 P) :
    ∀ᵐ ω ∂P, MemLp proj 2
      (@condDistrib Ω Ω (ℝ × ℝ) _ _ _ m0 m (fun ω ↦ (X ω, Y ω)) id P _ ω) := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ proj p ^ 2)
      (@condDistrib Ω Ω (ℝ × ℝ) _ _ _ m0 m (fun ω ↦ (X ω, Y ω)) id P _ ∘ₘ P.trim hm) := by
    rw [condDistrib_pair_comp_eq hm P hX hY]
    exact (integrable_map_measure (hproj.pow_const 2).aestronglyMeasurable
      (hX.prodMk hY)).mpr hZ.integrable_sq
  exact (ae_of_ae_trim hm (Measure.ae_integrable_of_integrable_comp hint)).mono fun ω h ↦
    (memLp_two_iff_integrable_sq hproj.aestronglyMeasurable).mpr h

private lemma condLaw_pair_ae {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {C X : Ω → ℝ} (hC : @Measurable Ω ℝ m _ C) (hX : AEMeasurable X P) :
    ∀ᵐ ω ∂P, @condDistrib Ω Ω (ℝ × ℝ) _ _ _ m0 m (fun ω ↦ (C ω, X ω)) id P _ ω =
      (condLaw m P X ω).map (fun x ↦ (C ω, x)) := by
  let κ : @Kernel Ω (ℝ × ℝ) m _ :=
    kernelOfMs m (fun ω ↦ (condLaw m P X ω).map (fun x ↦ (C ω, x))) fun s hs ↦ by
      have hcomp : ∀ ω : Ω, ((condLaw m P X ω).map (fun x ↦ (C ω, x))) s =
          ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (C ω, x) ∂(condLaw m P X ω) := fun ω ↦ by
        have hm1 : Measurable (fun x : ℝ ↦ (C ω, x)) := measurable_const.prodMk measurable_id
        rw [Measure.map_apply hm1 hs, ← lintegral_indicator_one (hm1 hs)]
        rfl
      simp_rw [hcomp]
      refine measurable_lintegral_kernel_prod_right_of_ms m (condLaw m P X) ?_
      have hprod_m : @Measurable (Ω × ℝ) (ℝ × ℝ) (m.prod inferInstance) _
          (fun p ↦ (C p.1, p.2)) :=
        (hC.comp (@measurable_fst Ω ℝ m _)).prodMk measurable_snd
      exact (measurable_const.indicator hs).comp hprod_m
  have _ : @IsMarkovKernel Ω (ℝ × ℝ) m _ κ := ⟨fun ω ↦ by
    rw [kernelOfMs_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_const.prodMk measurable_id).aemeasurable).mpr inferInstance⟩
  have hid := aemeasurable_id'' P hm
  have hCm0 : Measurable C := hC.mono hm le_rfl
  have hdis := condDistrib_ae_eq_of_measure_eq_compProd (mα := m0) (mβ := m) (μ := P)
    hid (hCm0.aemeasurable.prodMk hX) (κ := κ) ?_
  · rw [← trim_eq_map hm] at hdis
    filter_upwards [ae_of_ae_trim hm hdis] with ω hω
    rw [hω, kernelOfMs_apply]
  · rw [← trim_eq_map hm]
    refine @Measure.ext (Ω × (ℝ × ℝ)) (m.prod inferInstance) _ _ fun s hs ↦ ?_
    dsimp only [id_eq]
    rw [@Measure.compProd_apply Ω (ℝ × ℝ) m _ (P.trim hm) κ _ _ s hs,
      map_apply_prod_trim m P (aemeasurable_id_prodMk m hm P (hCm0.aemeasurable.prodMk hX)) hs]
    have hdisX : (P.trim hm) ⊗ₘ condLaw m P X =
        @Measure.map Ω (Ω × ℝ) m0 (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P := by
      rw [trim_eq_map hm]
      exact compProd_map_condDistrib (mα := m0) (mβ := m) (μ := P) hid hX
    have hmeas_pre : @MeasurableSet (Ω × ℝ) (m.prod inferInstance)
        {p : Ω × ℝ | (p.1, (C p.1, p.2)) ∈ s} := by
      have hmap_m : @Measurable (Ω × ℝ) (Ω × (ℝ × ℝ)) (m.prod inferInstance)
          (m.prod inferInstance) (fun p ↦ (p.1, (C p.1, p.2))) :=
        measurable_fst.prodMk ((hC.comp (@measurable_fst Ω ℝ m _)).prodMk measurable_snd)
      exact hmap_m hs
    have hlint1 : ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' s) ∂(P.trim hm) =
        ∫⁻ ω, (condLaw m P X ω) (Prod.mk ω ⁻¹' {p : Ω × ℝ | (p.1, (C p.1, p.2)) ∈ s})
          ∂(P.trim hm) :=
      lintegral_congr fun ω ↦ by
        rw [kernelOfMs_apply, Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ (C ω, x))
          (measurable_prodMk_left hs)]
        rfl
    rw [hlint1, ← @Measure.compProd_apply Ω ℝ m _ (P.trim hm) (condLaw m P X) _ _ _ hmeas_pre,
      hdisX, map_apply_prod_trim m P (aemeasurable_id_prodMk m hm P hX) hmeas_pre]
    rfl

private lemma condLaw_ae_mem_Icc_of_ae_bounds {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {a b : ℝ}
    (ha : ∀ᵐ ω ∂P, a ≤ X ω) (hb : ∀ᵐ ω ∂P, X ω ≤ b) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂condLaw m P X ω, x ∈ Set.Icc a b := by
  have hid := aemeasurable_id'' P hm
  have hcomp : condLaw m P X ∘ₘ P.trim hm = P.map X := by
    rw [trim_eq_map hm]
    exact condDistrib_comp_map (mα := m0) (mβ := m) (μ := P) hid hX
  have hae_map : ∀ᵐ x ∂(condLaw m P X ∘ₘ P.trim hm), x ∈ Set.Icc a b := by
    rw [hcomp]
    exact (ae_map_iff (p := (· ∈ Set.Icc a b)) hX measurableSet_Icc).mpr (ha.and hb)
  exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp hae_map)

private lemma condLaw_memLp_two_ae {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∀ᵐ ω ∂P, MemLp id 2 (condLaw m P X ω) := by
  have hid := aemeasurable_id'' P hm
  have hcomp : condLaw m P X ∘ₘ P.trim hm = P.map X := by
    rw [trim_eq_map hm]
    exact condDistrib_comp_map (mα := m0) (mβ := m) (μ := P) hid hX.aemeasurable
  have hX2_map : Integrable (fun x : ℝ ↦ x ^ 2) (P.map X) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX).integrable_sq
  rw [← hcomp] at hX2_map
  filter_upwards [ae_of_ae_trim hm (Measure.ae_integrable_of_integrable_comp hX2_map)] with ω hω
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hω

/-- Congruence of `condQuantileEnvelopeRisk` under `P`-almost-everywhere equality. -/
theorem condQuantileEnvelopeRisk_congr_ae {Ω : Type*} (m : MeasurableSpace Ω)
    [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (M : Set (ℝ → ℝ)) {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    condQuantileEnvelopeRisk m P M X = condQuantileEnvelopeRisk m P M Y := by
  ext ω
  simp only [condQuantileEnvelopeRisk_apply, condLaw_def]
  rw [condDistrib_congr_left (mα := m0) (mβ := m) hXY]

/-- **Support-boundedness of `condQuantileEnvelopeRisk`**: if `a ≤ X ≤ b` `P`-a.e., then
`a ≤ condQuantileEnvelopeRisk m P M X ≤ b` `P`-a.e. -/
theorem condQuantileEnvelopeRisk_ae_bounds {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X : Ω → ℝ} (hX : AEMeasurable X P) {a b : ℝ}
    (ha : ∀ᵐ ω ∂P, a ≤ X ω) (hb : ∀ᵐ ω ∂P, X ω ≤ b) :
    ∀ᵐ ω ∂P, a ≤ condQuantileEnvelopeRisk m P M X ω ∧
      condQuantileEnvelopeRisk m P M X ω ≤ b := by
  filter_upwards [condLaw_ae_mem_Icc_of_ae_bounds hm P hX ha hb] with ω hω
  have hbd := quantileEnvelopeRisk_ae_bounds (P := condLaw m P X ω) hM_ne hM
    aemeasurable_id (hω.mono fun _ hx ↦ hx.1) (hω.mono fun _ hx ↦ hx.2)
  simpa only [Measure.map_id, condQuantileEnvelopeRisk_apply] using hbd

private lemma measurable_iSup_of_ms {Ω ι : Type*} (m : MeasurableSpace Ω) [Countable ι]
    (f : ι → Ω → EReal) (hf : ∀ i, @Measurable Ω EReal m _ (f i)) :
    @Measurable Ω EReal m _ (fun ω ↦ ⨆ i, f i ω) :=
  Measurable.iSup hf

private lemma measurable_finset_sup'_of_ms {Ω ι : Type*} (m : MeasurableSpace Ω)
    {s : Finset ι} (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, @Measurable Ω ℝ m _ (f i)) :
    @Measurable Ω ℝ m _ (s.sup' hs f) :=
  Finset.measurable_sup' hs hf

/-- **`m`-measurability of `condQuantileEnvelopeRisk`** for finite envelopes `M`. -/
theorem measurable_condQuantileEnvelopeRisk_of_finite {Ω : Type*}
    (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {M : Set (ℝ → ℝ)} (hM_fin : M.Finite) (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (X : Ω → ℝ) :
    @Measurable Ω ℝ m _ (condQuantileEnvelopeRisk m P M X) := by
  have hne : hM_fin.toFinset.Nonempty := by simpa [Set.Finite.toFinset_nonempty] using hM_ne
  have heq : condQuantileEnvelopeRisk m P M X =
      hM_fin.toFinset.sup' hne (fun σ ω ↦ spectralRiskMeasure σ (condLaw m P X ω)) := by
    ext ω
    rw [condQuantileEnvelopeRisk_apply, quantileEnvelopeRisk_apply, Finset.sup'_apply]
    refine le_antisymm (csSup_le (hM_ne.image _) ?_) (Finset.sup'_le _ _ fun σ hσ ↦ ?_)
    · rintro _ ⟨σ, hσM, rfl⟩
      exact Finset.le_sup' (fun τ ↦ spectralRiskMeasure τ (condLaw m P X ω))
        (hM_fin.mem_toFinset.mpr hσM)
    · exact le_csSup (Set.Finite.bddAbove (hM_fin.image _))
        ⟨σ, hM_fin.mem_toFinset.mp hσ, rfl⟩
  rw [heq]
  exact measurable_finset_sup'_of_ms m hne _ fun σ hσ ↦
    @measurable_spectralRiskMeasure_kernel Ω m (condLaw m P X) _ σ
      (hM σ (hM_fin.mem_toFinset.mp hσ))

/-- **$m$-measurability up to null sets of `condQuantileEnvelopeRisk`**: for any nonempty
`M ⊆ L²(0, 1)` of risk spectra and `X ∈ L²(P)`, `condQuantileEnvelopeRisk m P M X` is
`AEStronglyMeasurable[m]` with respect to `P`. -/
theorem aestronglyMeasurable_condQuantileEnvelopeRisk {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    AEStronglyMeasurable[m] (condQuantileEnvelopeRisk m P M X) P := by
  obtain ⟨D, hD_sub, hD_ne, hD_cnt, hD_eq⟩ :=
    exists_countable_subset_quantileEnvelopeRisk_eq hM_ne hM2
  have _ : Countable D := hD_cnt.to_subtype
  let g : Ω → ℝ := fun ω ↦
    (⨆ σ : D, (spectralRiskMeasure σ.1 (condLaw m P X ω) : EReal)).toReal
  have hg_meas : @Measurable Ω ℝ m _ g := by
    refine measurable_ereal_toReal.comp (measurable_iSup_of_ms m _ fun σ ↦ ?_)
    exact measurable_coe_real_ereal.comp
      (@measurable_spectralRiskMeasure_kernel Ω m (condLaw m P X) _ σ.1 (hM σ.1 (hD_sub σ.2)))
  refine ⟨g, hg_meas.stronglyMeasurable, ?_⟩
  filter_upwards [condLaw_memLp_two_ae hm P hX] with ω hω
  rw [condQuantileEnvelopeRisk_apply, hD_eq (condLaw m P X ω) inferInstance hω,
    quantileEnvelopeRisk_apply]
  have hne_im : ((fun σ ↦ spectralRiskMeasure σ (condLaw m P X ω)) '' D).Nonempty := hD_ne.image _
  by_cases hbdd : BddAbove ((fun σ ↦ spectralRiskMeasure σ (condLaw m P X ω)) '' D)
  · obtain ⟨B, hB⟩ := hbdd
    have hiSup_eq : (⨆ σ : D, (spectralRiskMeasure σ.1 (condLaw m P X ω) : EReal)) =
        ((sSup ((fun σ ↦ spectralRiskMeasure σ (condLaw m P X ω)) '' D) : ℝ) : EReal) := by
      refine le_antisymm (iSup_le fun σ ↦ EReal.coe_le_coe_iff.mpr
          (le_csSup ⟨B, hB⟩ ⟨σ.1, σ.2, rfl⟩)) ?_
      by_contra! hlt
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨_, ⟨σ, hσD, rfl⟩, hltσ⟩ := (lt_csSup_iff ⟨B, hB⟩ hne_im).mp
        (EReal.coe_lt_coe_iff.mp hr2)
      exact ((le_iSup (fun τ : D ↦ (spectralRiskMeasure τ.1 (condLaw m P X ω) : EReal))
        ⟨σ, hσD⟩).trans_lt hr1).not_ge (EReal.coe_le_coe_iff.mpr hltσ.le)
    dsimp only [g]
    rw [hiSup_eq, EReal.toReal_coe]
  · have htop : (⨆ σ : D, (spectralRiskMeasure σ.1 (condLaw m P X ω) : EReal)) = ⊤ := by
      rw [iSup_eq_top]
      intro b hb
      induction b using EReal.rec with
      | bot => obtain ⟨σ₀, hσ₀⟩ := hD_ne; exact ⟨⟨σ₀, hσ₀⟩, EReal.bot_lt_coe _⟩
      | top => exact absurd rfl hb.ne
      | coe r =>
        obtain ⟨y, ⟨σ, hσD, rfl⟩, hy⟩ := not_bddAbove_iff.mp hbdd r
        exact ⟨⟨σ, hσD⟩, EReal.coe_lt_coe_iff.mpr hy⟩
    rw [Real.sSup_of_not_bddAbove hbdd]
    dsimp only [g]
    rw [htop, EReal.toReal_top]

private lemma eLpNorm_quantile_sq_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (eLpNorm μ.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal ^ 2 =
      ∫ x : ℝ, x ^ 2 ∂μ := by
  have hmap_q := Measure.map_quantile_volume_Ioo μ
  have heLp_eq : eLpNorm μ.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) = eLpNorm id 2 μ := by
    conv_rhs =>
      rw [← hmap_q,
        eLpNorm_map_measure aestronglyMeasurable_id (Measure.measurable_quantile _).aemeasurable]
    rfl
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μ = ∫⁻ x : ℝ, ‖id x‖ₑ ^ (2 : ℝ) ∂μ :=
    lintegral_congr fun x ↦ by
      rw [id_eq, ← sq_abs x, ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ← ENNReal.rpow_natCast]
      norm_cast
  rw [heLp_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    aestronglyMeasurable_id, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
    ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (by norm_num),
    Real.rpow_one, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable, hlint]

/-- Square-integrability of `condQuantileEnvelopeRisk` on $L^2$-bounded envelopes. -/
theorem memLp_condQuantileEnvelopeRisk {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    MemLp (condQuantileEnvelopeRisk m P M X) 2 P := by
  -- Step 1: reduce to domination of `(condQuantileEnvelopeRisk m P M X) ^ 2`
  -- by an integrable majorant.
  have haesm : AEStronglyMeasurable (condQuantileEnvelopeRisk m P M X) P :=
    (aestronglyMeasurable_condQuantileEnvelopeRisk hm P hM_ne hM hM2 hX).mono hm
  rw [memLp_two_iff_integrable_sq haesm]
  rcases id hM_bdd with ⟨B, hB⟩
  have hid := aemeasurable_id'' P hm
  have hcomp : condLaw m P X ∘ₘ P.trim hm = P.map X := by
    rw [trim_eq_map hm]
    exact condDistrib_comp_map (mα := m0) (mβ := m) (μ := P) hid hX.aemeasurable
  have hX2_map : Integrable (fun x : ℝ ↦ x ^ 2) (P.map X) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX).integrable_sq
  rw [← hcomp] at hX2_map
  have hint_cond : Integrable (fun ω ↦ ∫ x : ℝ, x ^ 2 ∂(condLaw m P X ω)) (P.trim hm) :=
    (Measure.integrable_integral_norm_of_integrable_comp hX2_map).congr
      (Eventually.of_forall fun ω ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]))
  have hint_P : Integrable (fun ω ↦ max B 0 ^ 2 * ∫ x : ℝ, x ^ 2 ∂(condLaw m P X ω)) P :=
    integrable_of_integrable_trim hm (hint_cond.const_mul (max B 0 ^ 2))
  -- Step 2: bound `|condQuantileEnvelopeRisk m P M X ω|` fiberwise via Cauchy–Schwarz.
  refine hint_P.mono' (haesm.pow 2) ?_
  filter_upwards [condLaw_memLp_two_ae hm P hX] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hq : MemLp (condLaw m P X ω).quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_quantile_of_memLp_id (by norm_num) hω
  have hbdd := bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd hω
  have h_abs : |condQuantileEnvelopeRisk m P M X ω| ≤ max B 0 *
      (eLpNorm (condLaw m P X ω).quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal := by
    rw [abs_le, condQuantileEnvelopeRisk_apply, quantileEnvelopeRisk_apply]
    refine ⟨?_, csSup_le (hM_ne.image _) ?_⟩
    · obtain ⟨σ₀, hσ₀⟩ := hM_ne
      have hbd0 := (abs_integral_mul_le_eLpNorm_two (hM2 σ₀ hσ₀) hq).trans
        (mul_le_mul_of_nonneg_right ((hB ⟨σ₀, hσ₀, rfl⟩).trans (le_max_left B 0))
          ENNReal.toReal_nonneg)
      rw [← spectralRiskMeasure_apply] at hbd0
      linarith [(abs_le.mp hbd0).1, le_csSup hbdd ⟨σ₀, hσ₀, rfl⟩]
    · rintro _ ⟨σ, hσM, rfl⟩
      dsimp only
      rw [spectralRiskMeasure_apply]
      exact (le_abs_self _).trans ((abs_integral_mul_le_eLpNorm_two (hM2 σ hσM) hq).trans
        (mul_le_mul_of_nonneg_right ((hB ⟨σ, hσM, rfl⟩).trans (le_max_left B 0))
          ENNReal.toReal_nonneg))
  calc (condQuantileEnvelopeRisk m P M X ω) ^ 2
      = |condQuantileEnvelopeRisk m P M X ω| ^ 2 := (sq_abs _).symm
    _ ≤ (max B 0 * (eLpNorm (condLaw m P X ω).quantile 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (condQuantileEnvelopeRisk m P M X ω)]) h_abs
    _ = max B 0 ^ 2 * ∫ x : ℝ, x ^ 2 ∂(condLaw m P X ω) := by
        rw [mul_pow, eLpNorm_quantile_sq_eq_integral]

/-- **Almost-everywhere monotonicity of `condQuantileEnvelopeRisk`** on bounded random variables. -/
theorem condQuantileEnvelopeRisk_mono_ae_of_ae_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {MX MY : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) (hMY : ∀ᵐ ω ∂P, |Y ω| ≤ MY)
    (hXY : X ≤ᵐ[P] Y) :
    condQuantileEnvelopeRisk m P M X ≤ᵐ[P] condQuantileEnvelopeRisk m P M Y := by
  have hle_ae := condDistrib_pair_ae_mem hm P hX hY
    (measurableSet_le measurable_fst measurable_snd) hXY
  have hMX_ae := condDistrib_pair_ae_mem hm P hX hY
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const) hMX
  have hMY_ae := condDistrib_pair_ae_mem hm P hX hY
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const) hMY
  have hfst := condLaw_eq_map_pair_ae hm P (hX.prodMk hY) measurable_fst
  have hsnd := condLaw_eq_map_pair_ae hm P (hX.prodMk hY) measurable_snd
  filter_upwards [hfst, hsnd, hle_ae, hMX_ae, hMY_ae] with ω h1 h2 hle hmx hmy
  simp only [condQuantileEnvelopeRisk_apply]
  change quantileEnvelopeRisk M (condLaw m P (Prod.fst ∘ fun ω ↦ (X ω, Y ω)) ω) ≤
    quantileEnvelopeRisk M (condLaw m P (Prod.snd ∘ fun ω ↦ (X ω, Y ω)) ω)
  rw [h1, h2]
  exact quantileEnvelopeRisk_mono_ae_of_ae_bound hM_ne hM measurable_fst.aemeasurable
    measurable_snd.aemeasurable hmx hmy hle

/-- **Almost-everywhere monotonicity of `condQuantileEnvelopeRisk`** on $L^2(P)$. -/
theorem condQuantileEnvelopeRisk_mono_ae {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : X ≤ᵐ[P] Y) :
    condQuantileEnvelopeRisk m P M X ≤ᵐ[P] condQuantileEnvelopeRisk m P M Y := by
  have hle_ae := condDistrib_pair_ae_mem hm P hX.aemeasurable hY.aemeasurable
    (measurableSet_le measurable_fst measurable_snd) hXY
  have hmem1 := condDistrib_pair_memLp_ae hm P hX.aemeasurable hY.aemeasurable measurable_fst hX
  have hmem2 := condDistrib_pair_memLp_ae hm P hX.aemeasurable hY.aemeasurable measurable_snd hY
  have hfst := condLaw_eq_map_pair_ae hm P (hX.aemeasurable.prodMk hY.aemeasurable) measurable_fst
  have hsnd := condLaw_eq_map_pair_ae hm P (hX.aemeasurable.prodMk hY.aemeasurable) measurable_snd
  filter_upwards [hfst, hsnd, hle_ae, hmem1, hmem2] with ω h1 h2 hle hm1 hm2
  simp only [condQuantileEnvelopeRisk_apply]
  change quantileEnvelopeRisk M (condLaw m P (Prod.fst ∘ fun ω ↦ (X ω, Y ω)) ω) ≤
    quantileEnvelopeRisk M (condLaw m P (Prod.snd ∘ fun ω ↦ (X ω, Y ω)) ω)
  rw [h1, h2]
  exact quantileEnvelopeRisk_mono_ae hM_ne hM hM2 hM_bdd hm1 hm2 hle

/-- **Conditional subadditivity of `condQuantileEnvelopeRisk`** on bounded random variables. -/
theorem condQuantileEnvelopeRisk_add_le_ae_of_ae_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {MX MY : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) (hMY : ∀ᵐ ω ∂P, |Y ω| ≤ MY) :
    condQuantileEnvelopeRisk m P M (X + Y) ≤ᵐ[P]
      condQuantileEnvelopeRisk m P M X + condQuantileEnvelopeRisk m P M Y := by
  have hMX_ae := condDistrib_pair_ae_mem hm P hX hY
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const) hMX
  have hMY_ae := condDistrib_pair_ae_mem hm P hX hY
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const) hMY
  have hfst := condLaw_eq_map_pair_ae hm P (hX.prodMk hY) measurable_fst
  have hsnd := condLaw_eq_map_pair_ae hm P (hX.prodMk hY) measurable_snd
  have hadd := condLaw_eq_map_pair_ae hm P (hX.prodMk hY) (measurable_fst.add measurable_snd)
  filter_upwards [hfst, hsnd, hadd, hMX_ae, hMY_ae] with ω h1 h2 h3 hmx hmy
  simp only [condQuantileEnvelopeRisk_apply, Pi.add_apply]
  change quantileEnvelopeRisk M (condLaw m P ((Prod.fst + Prod.snd) ∘ fun ω ↦ (X ω, Y ω)) ω) ≤
    quantileEnvelopeRisk M (condLaw m P (Prod.fst ∘ fun ω ↦ (X ω, Y ω)) ω) +
      quantileEnvelopeRisk M (condLaw m P (Prod.snd ∘ fun ω ↦ (X ω, Y ω)) ω)
  rw [h1, h2, h3]
  exact quantileEnvelopeRisk_add_le_of_ae_bound hM_ne hM measurable_fst.aemeasurable
    measurable_snd.aemeasurable hmx hmy

/-- **Conditional subadditivity of `condQuantileEnvelopeRisk`** on $L^2(P)$. -/
theorem condQuantileEnvelopeRisk_add_le_ae {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    condQuantileEnvelopeRisk m P M (X + Y) ≤ᵐ[P]
      condQuantileEnvelopeRisk m P M X + condQuantileEnvelopeRisk m P M Y := by
  have hmem1 := condDistrib_pair_memLp_ae hm P hX.aemeasurable hY.aemeasurable measurable_fst hX
  have hmem2 := condDistrib_pair_memLp_ae hm P hX.aemeasurable hY.aemeasurable measurable_snd hY
  have hfst := condLaw_eq_map_pair_ae hm P (hX.aemeasurable.prodMk hY.aemeasurable) measurable_fst
  have hsnd := condLaw_eq_map_pair_ae hm P (hX.aemeasurable.prodMk hY.aemeasurable) measurable_snd
  have hadd := condLaw_eq_map_pair_ae hm P (hX.aemeasurable.prodMk hY.aemeasurable)
    (measurable_fst.add measurable_snd)
  filter_upwards [hfst, hsnd, hadd, hmem1, hmem2] with ω h1 h2 h3 hm1 hm2
  simp only [condQuantileEnvelopeRisk_apply, Pi.add_apply]
  change quantileEnvelopeRisk M (condLaw m P ((Prod.fst + Prod.snd) ∘ fun ω ↦ (X ω, Y ω)) ω) ≤
    quantileEnvelopeRisk M (condLaw m P (Prod.fst ∘ fun ω ↦ (X ω, Y ω)) ω) +
      quantileEnvelopeRisk M (condLaw m P (Prod.snd ∘ fun ω ↦ (X ω, Y ω)) ω)
  rw [h1, h2, h3]
  exact quantileEnvelopeRisk_add_le hM_ne hM hM2 hM_bdd hm1 hm2

private lemma condLaw_comp_aemeasurable_ae {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {F X : Ω → ℝ} (hF : AEStronglyMeasurable[m] F P) (hX : AEMeasurable X P)
    {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    ∀ᵐ ω ∂P, condLaw m P (fun ω ↦ g (F ω) (X ω)) ω = (condLaw m P X ω).map (g (F ω)) := by
  let F' := hF.mk F
  have hF'_meas : @Measurable Ω ℝ m _ F' := hF.stronglyMeasurable_mk.measurable
  have hF_eq : F =ᵐ[P] F' := hF.ae_eq_mk
  have hcongr : condLaw m P (fun ω ↦ g (F ω) (X ω)) =
      condLaw m P (fun ω ↦ g (F' ω) (X ω)) := by
    simp only [condLaw_def]
    exact condDistrib_congr_left (mα := m0) (mβ := m) (hF_eq.mono fun ω h ↦ by dsimp only; rw [h])
  have hF'm0 : AEMeasurable F' P := (hF'_meas.mono hm le_rfl).aemeasurable (μ := P)
  have hpair := condLaw_pair_ae hm P hF'_meas hX
  have hcomp := condLaw_eq_map_pair_ae hm P (hF'm0.prodMk hX) hg
  rw [hcongr]
  filter_upwards [hpair, hcomp, hF_eq] with ω hp hc hfw
  change condLaw m P (Function.uncurry g ∘ fun ω ↦ (F' ω, X ω)) ω = _
  rw [hc, hp, Measure.map_map hg (by fun_prop : Measurable fun x : ℝ ↦ (F' ω, x)), hfw]
  rfl

/-- **Conditional translation invariance of `condQuantileEnvelopeRisk`** on $L^2(P)$ for any
`AEStronglyMeasurable[m]` shift `C`. -/
theorem condQuantileEnvelopeRisk_add_const_ae {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {X C : Ω → ℝ} (hX : MemLp X 2 P) (hC : AEStronglyMeasurable[m] C P) :
    condQuantileEnvelopeRisk m P M (fun ω ↦ X ω + C ω) =ᵐ[P]
      fun ω ↦ condQuantileEnvelopeRisk m P M X ω + C ω := by
  have hmap := condLaw_comp_aemeasurable_ae hm P hC hX.aemeasurable
    (g := fun c x ↦ x + c) (measurable_snd.add measurable_fst)
  have hmem := condLaw_memLp_two_ae hm P hX
  filter_upwards [hmap, hmem] with ω hω hmω
  rw [condQuantileEnvelopeRisk_apply, condQuantileEnvelopeRisk_apply, hω,
    ← Measure.map_id (μ := condLaw m P X ω)]
  have hres := quantileEnvelopeRisk_add_const (P := condLaw m P X ω) hM_ne hM hM2 hM_bdd hmω (C ω)
  simpa only [Measure.map_id, id_def] using hres

/-- **Conditional translation invariance of `condQuantileEnvelopeRisk`** on bounded random
variables. -/
theorem condQuantileEnvelopeRisk_add_const_ae_of_ae_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X C : Ω → ℝ} (hX : AEMeasurable X P) (hC : AEStronglyMeasurable[m] C P)
    {MX : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) :
    condQuantileEnvelopeRisk m P M (fun ω ↦ X ω + C ω) =ᵐ[P]
      fun ω ↦ condQuantileEnvelopeRisk m P M X ω + C ω := by
  have hmap := condLaw_comp_aemeasurable_ae hm P hC hX
    (g := fun c x ↦ x + c) (measurable_snd.add measurable_fst)
  have hbd := condLaw_ae_mem_Icc_of_ae_bounds hm P hX
    (hMX.mono fun _ h ↦ (abs_le.mp h).1) (hMX.mono fun _ h ↦ (abs_le.mp h).2)
  filter_upwards [hmap, hbd] with ω hω hbdω
  rw [condQuantileEnvelopeRisk_apply, condQuantileEnvelopeRisk_apply, hω,
    ← Measure.map_id (μ := condLaw m P X ω)]
  have hres := quantileEnvelopeRisk_add_const_of_ae_bound (P := condLaw m P X ω) hM_ne hM
    aemeasurable_id (hbdω.mono fun _ hx ↦ abs_le.mpr hx) (C ω)
  simpa only [Measure.map_id, id_def] using hres

/-- **Conditional positive homogeneity of `condQuantileEnvelopeRisk`** on $L^2(P)$ for any
`AEStronglyMeasurable[m]` nonnegative multiplier `Λ ≥ 0`. -/
theorem condQuantileEnvelopeRisk_mul_nonneg_ae {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {X Λ : Ω → ℝ} (hX : MemLp X 2 P) (hΛ : AEStronglyMeasurable[m] Λ P)
    (hΛ_nonneg : 0 ≤ᵐ[P] Λ) :
    condQuantileEnvelopeRisk m P M (fun ω ↦ Λ ω * X ω) =ᵐ[P]
      fun ω ↦ Λ ω * condQuantileEnvelopeRisk m P M X ω := by
  have hmap := condLaw_comp_aemeasurable_ae hm P hΛ hX.aemeasurable
    (g := fun l x ↦ l * x) (measurable_fst.mul measurable_snd)
  have hmem := condLaw_memLp_two_ae hm P hX
  filter_upwards [hmap, hmem, hΛ_nonneg] with ω hω hmω hl0
  rw [condQuantileEnvelopeRisk_apply, condQuantileEnvelopeRisk_apply, hω,
    ← Measure.map_id (μ := condLaw m P X ω)]
  have hres := quantileEnvelopeRisk_const_mul_of_nonneg (P := condLaw m P X ω) hM_ne hM
    aemeasurable_id (by simpa only [Measure.map_id] using
      bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd hmω) hl0
  simpa only [Measure.map_id, id_eq] using hres

/-- **Conditional positive homogeneity of `condQuantileEnvelopeRisk`** on bounded random
variables. -/
theorem condQuantileEnvelopeRisk_mul_nonneg_ae_of_ae_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X Λ : Ω → ℝ} (hX : AEMeasurable X P) (hΛ : AEStronglyMeasurable[m] Λ P)
    (hΛ_nonneg : 0 ≤ᵐ[P] Λ) {MX : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) :
    condQuantileEnvelopeRisk m P M (fun ω ↦ Λ ω * X ω) =ᵐ[P]
      fun ω ↦ Λ ω * condQuantileEnvelopeRisk m P M X ω := by
  have hmap := condLaw_comp_aemeasurable_ae hm P hΛ hX
    (g := fun l x ↦ l * x) (measurable_fst.mul measurable_snd)
  have hbd := condLaw_ae_mem_Icc_of_ae_bounds hm P hX
    (hMX.mono fun _ h ↦ (abs_le.mp h).1) (hMX.mono fun _ h ↦ (abs_le.mp h).2)
  filter_upwards [hmap, hbd, hΛ_nonneg] with ω hω hbdω hl0
  rw [condQuantileEnvelopeRisk_apply, condQuantileEnvelopeRisk_apply, hω,
    ← Measure.map_id (μ := condLaw m P X ω)]
  have hbdd := bddAbove_spectralRiskMeasure_of_ae_bound (P := condLaw m P X ω) hM
    aemeasurable_id (hbdω.mono fun _ hx ↦ hx.1) (hbdω.mono fun _ hx ↦ hx.2)
  have hres := quantileEnvelopeRisk_const_mul_of_nonneg (P := condLaw m P X ω) hM_ne hM
    aemeasurable_id (by simpa only [Measure.map_id] using hbdd) hl0
  simpa only [Measure.map_id, id_eq] using hres

end CondProperties

/-! ### 3. Independent-Factor and Trivial-$\sigma$-Algebra Reductions -/

section CondIndep

/-- **Independent-factor evaluation of `condLaw`**: if `Y : Ω → α` is `m`-measurable,
`W : Ω → β` is independent of `m` under `P`, and `f : α → β → ℝ` is jointly measurable, then
`condLaw m P (fun ω ↦ f (Y ω) (W ω)) ω = (P.map W).map (f (Y ω))` for `P`-almost every `ω`. -/
theorem condLaw_comp_indep_ae {Ω α β : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → α} (hY : @Measurable Ω α m _ Y)
    {W : Ω → β} (hW : AEMeasurable W P) (hind : Indep m (MeasurableSpace.comap W ‹_›) P)
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) :
    ∀ᵐ ω ∂P, condLaw m P (fun ω ↦ f (Y ω) (W ω)) ω = (P.map W).map (f (Y ω)) := by
  let κ : @Kernel Ω ℝ m _ :=
    kernelOfMs m (fun ω ↦ (P.map W).map (f (Y ω))) fun s hs ↦ by
      have hcomp : ∀ ω : Ω, ((P.map W).map (f (Y ω))) s =
          ∫⁻ w, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f (Y ω) w) ∂(P.map W) := fun ω ↦ by
        have hfY : Measurable (f (Y ω)) := hf.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hfY hs, ← lintegral_indicator_one (hfY hs)]
        rfl
      simp_rw [hcomp]
      have hprod_m : @Measurable (Ω × β) ℝ (m.prod inferInstance) _
          (fun p ↦ f (Y p.1) p.2) :=
        hf.comp ((hY.comp (@measurable_fst Ω β m _)).prodMk measurable_snd)
      exact measurable_lintegral_prod_right'_of_ms m (P.map W)
        ((measurable_const.indicator hs).comp hprod_m)
  have _ : @IsMarkovKernel Ω ℝ m _ κ := ⟨fun ω ↦ by
    rw [kernelOfMs_apply]
    have _ : IsProbabilityMeasure (P.map W) :=
      (Measure.isProbabilityMeasure_map_iff hW).mpr ‹_›
    exact (Measure.isProbabilityMeasure_map_iff
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance⟩
  have hid := aemeasurable_id'' P hm
  have hYm0 : Measurable Y := hY.mono hm le_rfl
  have hfYW : AEMeasurable (fun ω ↦ f (Y ω) (W ω)) P :=
    hf.comp_aemeasurable (hYm0.aemeasurable.prodMk hW)
  have hind_fun := (IndepFun_iff_Indep (mβ := m) id W P).mpr
    (by simpa only [MeasurableSpace.comap_id] using hind)
  have hmap_prod : @Measure.map Ω (Ω × β) m0 (m.prod inferInstance) (fun ω ↦ (ω, W ω)) P =
      @Measure.prod Ω β m _ (P.trim hm) (P.map W) := by
    have h := hind_fun.map_prod_eq_prod_map_map hid hW
    rwa [← trim_eq_map hm] at h
  have hdis := condDistrib_ae_eq_of_measure_eq_compProd (mα := m0) (mβ := m) (μ := P)
    hid hfYW (κ := κ) ?_
  · rw [← trim_eq_map hm] at hdis
    filter_upwards [ae_of_ae_trim hm hdis] with ω hω
    rw [condLaw_def, hω, kernelOfMs_apply]
  · rw [← trim_eq_map hm]
    refine @Measure.ext (Ω × ℝ) (m.prod inferInstance) _ _ fun s hs ↦ ?_
    dsimp only [id_eq]
    rw [@Measure.compProd_apply Ω ℝ m _ (P.trim hm) κ _ _ s hs,
      map_apply_prod_trim m P (aemeasurable_id_prodMk m hm P hfYW) hs]
    have hlint1 : ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' s) ∂(P.trim hm) =
        ∫⁻ ω, ∫⁻ w, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, f (Y ω) w) ∂(P.map W) ∂(P.trim hm) :=
      lintegral_congr fun ω ↦ by
        have hfY : Measurable (f (Y ω)) := hf.comp (measurable_const.prodMk measurable_id)
        rw [kernelOfMs_apply, Measure.map_apply hfY (measurable_prodMk_left hs),
          ← lintegral_indicator_one (hfY (measurable_prodMk_left hs))]
        rfl
    have hmeas_ind : @Measurable (Ω × β) ℝ≥0∞ (m.prod inferInstance) _
        (fun p ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, f (Y p.1) p.2)) :=
      (measurable_const.indicator hs).comp (measurable_fst.prodMk
        (hf.comp ((hY.comp (@measurable_fst Ω β m _)).prodMk measurable_snd)))
    rw [hlint1, ← @lintegral_prod Ω β m _ (P.trim hm) (P.map W) _ _ hmeas_ind.aemeasurable,
      ← hmap_prod, lintegral_map_prod_trim m P (aemeasurable_id_prodMk m hm P hW) hmeas_ind]
    have hmeas_ind0 : @Measurable (Ω × ℝ) ℝ≥0∞ (m.prod inferInstance) _
        (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator hs
    rw [← lintegral_map_prod_trim m P (aemeasurable_id_prodMk m hm P hfYW) hmeas_ind0,
      lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, one_mul,
      map_apply_prod_trim m P (aemeasurable_id_prodMk m hm P hfYW) hs]

/-- **Independent-factor evaluation of `condQuantileEnvelopeRisk`**: if `Y` is `m`-measurable,
`W` is independent of `m`, and `f` is jointly measurable, then
`condQuantileEnvelopeRisk m P M (fun ω ↦ f (Y ω) (W ω))` agrees `P`-a.e. with
`ω ↦ quantileEnvelopeRisk M ((P.map W).map (f (Y ω)))`. -/
theorem condQuantileEnvelopeRisk_indep_ae {Ω α β : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P] (M : Set (ℝ → ℝ))
    {Y : Ω → α} (hY : @Measurable Ω α m _ Y)
    {W : Ω → β} (hW : AEMeasurable W P) (hind : Indep m (MeasurableSpace.comap W ‹_›) P)
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) :
    condQuantileEnvelopeRisk m P M (fun ω ↦ f (Y ω) (W ω)) =ᵐ[P]
      fun ω ↦ quantileEnvelopeRisk M ((P.map W).map (f (Y ω))) :=
  (condLaw_comp_indep_ae hm P hY hW hind hf).mono fun ω hω ↦ by
    simp only [condQuantileEnvelopeRisk_apply, hω]

/-- **Trivial-$\sigma$-algebra reduction**: whenever every `m`-measurable set has `P`-measure `0` or
`1` (in particular when `m = ⊥`), `condQuantileEnvelopeRisk m P M X` is `P`-almost surely equal to
the unconditional risk `quantileEnvelopeRisk M (P.map X)`. -/
theorem condQuantileEnvelopeRisk_trivial_ae {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    (htriv : ∀ s, @MeasurableSet Ω m s → P s = 0 ∨ P s = 1)
    (M : Set (ℝ → ℝ)) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    condQuantileEnvelopeRisk m P M X =ᵐ[P] fun _ ↦ quantileEnvelopeRisk M (P.map X) := by
  have hind : Indep m (MeasurableSpace.comap X inferInstance) P := by
    rw [Indep_iff]
    rintro s t hs ⟨B, _, rfl⟩
    rcases htriv s hs with hs0 | hs1
    · rw [measure_mono_null Set.inter_subset_left hs0, hs0, zero_mul]
    · have hs_univ : P sᶜ = 0 := by
        have hcompl := MeasureTheory.measure_compl (μ := P) (hm s hs) (measure_ne_top P s)
        rw [hcompl, hs1]; simp
      have hsub : X ⁻¹' B ⊆ (s ∩ X ⁻¹' B) ∪ sᶜ := fun ω hω ↦ by
        by_cases hωs : ω ∈ s
        · exact Or.inl ⟨hωs, hω⟩
        · exact Or.inr hωs
      have hle1 : P (X ⁻¹' B) ≤ P (s ∩ X ⁻¹' B) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hs_univ, add_zero]))
      have hle2 : P (s ∩ X ⁻¹' B) ≤ P (X ⁻¹' B) := measure_mono Set.inter_subset_right
      rw [le_antisymm hle2 hle1, hs1, one_mul]
  have hres := condQuantileEnvelopeRisk_indep_ae hm P M (Y := fun _ : Ω ↦ ())
    (f := fun (_ : Unit) (x : ℝ) ↦ x) measurable_const hX hind measurable_snd
  simpa only [Measure.map_id'] using hres

end CondIndep

end ProbabilityTheory
