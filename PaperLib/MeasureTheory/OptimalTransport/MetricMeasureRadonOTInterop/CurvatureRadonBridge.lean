/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.RadonKantorovich
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Finite

import PaperLib.MeasureTheory.OptimalTransport.MetricMeasureRadonOTInterop.DistortionComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.McCannCondition
import TauCeti.Analysis.Convex.MongeAmpere.Interpolation
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

/-!
# Interoperability Bridge: Curvature-Dimension Spaces and Radon Kantorovich Optimal Transport

Connects synthetic Ricci curvature-dimension geometry (`TauCeti.MetricMeasureSpace`,
`CurvatureDimension`, `ReducedCurvatureDimension`, `CurvatureDimensionInfinity`,
`DistortedCurvatureDimension`) with general-metric Radon Kantorovich optimal transport
(`MeasureTheory.RadonProbMeasure`, `kantorovichEDist`, `kantorovichDist`, `mapNonExpansive`,
`diracNonExpansive`). Proved under standard Lean axioms.

## Main definitions

Inside `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureRadonOTInterop`:

- `scaleReference`: rescaling of the reference measure of a metric-measure space by a finite
  scalar.
- `toRadonProbMeasure`: conversion of Borel probability measures on Polish spaces into Radon
  probability measures.
- `normalizedRadonOfMetricMeasure`, `normalizedRadonOfSupportMeasure`: normalized Radon
  probability measures associated with finite metric-measure spaces.
- `realVolumeMetricMeasure`: the Euclidean line equipped with Lebesgue measure as a
  metric-measure space.

## Main results

- `curvatureDimension_monotone_in_K_and_N`, `reducedCurvatureDimension_monotone_in_K_and_N`,
  `curvatureDimensionInfinity_monotone_in_K`, `distortedCurvatureDimension_mono_params`:
  parameter monotonicity of curvature-dimension conditions.
- `curvatureDimension_implies_reducedCD`, `curvatureDimension_supportSpace_of_curvatureDimension`,
  `reducedCurvatureDimension_diam_support_le`: `CD(K, N) → CD*(K, N)` transfer, support reduction,
  and Bonnet–Myers diameter bound.
- `curvatureDimensionInfinity_scaleInvariant_reference`,
  `curvatureDimension_scaleInvariant_reference`,
  `reducedCurvatureDimension_scaleInvariant_reference`: reference-measure scaling invariance.
- `kantorovichEDist_toRadonProbMeasure_eq_wassersteinEDist`,
  `radonKantorovich_geodesic_bound_of_curvatureDimension`,
  `radonKantorovich_geodesic_bonnetMyers_bound_of_curvatureDimension`,
  `radonKantorovich_diracIsometry_eq_dist`,
  `radonKantorovich_lipschitzPushforward_bound`: Radon Kantorovich–Wasserstein bridges, geodesic
  bounds, Dirac isometry, and Lipschitz pushforward contraction.

## References

* K.-T. Sturm, *On the geometry of metric measure spaces*, Acta Math. **196** (2006), 65–131,
  doi:10.1007/s11511-006-0002-8.
* K.-T. Sturm, *On the geometry of metric measure spaces. II*, Acta Math. **196** (2006),
  133–177, doi:10.1007/s11511-006-0003-7.
* J. Lott and C. Villani, *Ricci curvature for metric-measure spaces via optimal transport*,
  Ann. of Math. **169** (2009), 903–991, doi:10.4007/annals.2009.169.903.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin–Heidelberg, 2009, doi:10.1007/978-3-540-71050-9.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory.OptimalTransport.MetricMeasureRadonOTInterop

/-! ### Parameter Monotonicity and `CD(K, N) → CD*(K, N)` Transfer -/

section CurvatureDimensionBridge

private theorem renyiEntropy_eq_neg_lintegral_mul {α : Type*} [MeasurableSpace α] (N' : ℝ)
    (m μ : Measure α) [IsFiniteMeasure μ] [SigmaFinite m] (h : μ ≪ m) :
    TauCeti.renyiEntropy N' m μ = -((∫⁻ x, μ.rnDeriv m x ^ (-N'⁻¹) ∂μ : ℝ≥0∞) : EReal) := by
  rw [TauCeti.renyiEntropy_def, TauCeti.internalEnergy_of_absolutelyContinuous h]
  have hz : ∫⁻ x, ENNReal.ofReal (-((μ.rnDeriv m x).toReal *
      (μ.rnDeriv m x).toReal ^ (-N'⁻¹))) ∂m = 0 := by
    simp only [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr
      (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))),
      lintegral_zero]
  rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hz ▸ ENNReal.zero_ne_top), hz,
    EReal.coe_ennreal_zero, zero_sub,
    ← lintegral_rnDeriv_mul h ((Measure.measurable_rnDeriv μ m).pow_const _).aemeasurable]
  congr 2; refine lintegral_congr_ae ((μ.rnDeriv_lt_top m).mono fun x hx ↦ ?_)
  by_cases hx0 : μ.rnDeriv m x = 0
  · simp [hx0]
  · simp only [neg_neg, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne,
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hx0 hx.ne)]

private theorem measure_prodMap_range_compl_eq_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (hf : MeasurableEmbedding f) {q : Measure (β × β)}
    {μ ν : Measure α} (hfst : Measure.map Prod.fst q = μ.map f)
    (hsnd : Measure.map Prod.snd q = ν.map f) : q (Set.range (Prod.map f f))ᶜ = 0 := by
  have hsub : (Set.range (Prod.map f f))ᶜ ⊆
      (Prod.fst ⁻¹' (Set.range f)ᶜ) ∪ (Prod.snd ⁻¹' (Set.range f)ᶜ) := fun ⟨a, _⟩ h ↦ by
    by_cases ha : a ∈ Set.range f
    · exact Or.inr fun hb ↦ h ⟨(ha.choose, hb.choose), Prod.ext ha.choose_spec hb.choose_spec⟩
    · exact Or.inl ha
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [← Measure.map_apply measurable_fst hf.measurableSet_range.compl, hfst,
      Measure.map_apply hf.measurable hf.measurableSet_range.compl,
      show f ⁻¹' (Set.range f)ᶜ = ∅ by ext; simp, measure_empty]
  · rw [← Measure.map_apply measurable_snd hf.measurableSet_range.compl, hsnd,
      Measure.map_apply hf.measurable hf.measurableSet_range.compl,
      show f ⁻¹' (Set.range f)ᶜ = ∅ by ext; simp, measure_empty]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Monotonicity of `CD(K, N)` in both curvature `K' ≤ K` and dimension `N ≤ N'`. -/
theorem curvatureDimension_monotone_in_K_and_N {M : TauCeti.MetricMeasureSpace X}
    {K K' N N' : ℝ} (h : M.CurvatureDimension K N) (hK : K' ≤ K) (hN : N ≤ N') :
    M.CurvatureDimension K' N' := (h.mono hK).mono_dimension hN

/-- Monotonicity of `CD*(K, N)` in both curvature `K' ≤ K` and dimension `0 ≤ N ≤ N'`. -/
theorem reducedCurvatureDimension_monotone_in_K_and_N {M : TauCeti.MetricMeasureSpace X}
    {K K' N N' : ℝ} (h : M.ReducedCurvatureDimension K N) (hK : K' ≤ K) (hN : N ≤ N')
    (hN0 : 0 ≤ N) : M.ReducedCurvatureDimension K' N' := h.mono hK hN hN0

/-- Monotonicity of `CD(K, ∞)` in curvature `K' ≤ K`. -/
theorem curvatureDimensionInfinity_monotone_in_K {M : TauCeti.MetricMeasureSpace X} {K K' : ℝ}
    (h : M.CurvatureDimensionInfinity K) (hK : K' ≤ K) : M.CurvatureDimensionInfinity K' :=
  h.mono hK

/-- Parameter monotonicity for general distorted curvature-dimension conditions. -/
theorem distortedCurvatureDimension_mono_params {M : TauCeti.MetricMeasureSpace X}
    {β β' : ℝ → ℝ → ℝ → ℝ≥0∞} {N N' : ℝ} (h : M.DistortedCurvatureDimension β N)
    (hN : N ≤ N') (hβ : ∀ N'' ≥ N', ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, β' N'' s θ ≤ β N'' s θ) :
    M.DistortedCurvatureDimension β' N' := h.mono hN hβ

/-- **`CD(K, N)` implies `CD*(K, N)` on spaces of full support.** -/
theorem curvatureDimension_implies_reducedCD {M : TauCeti.MetricMeasureSpace X} {K N : ℝ}
    (hCD : M.CurvatureDimension K N) (hsupp : M.support = Set.univ) (hN : 1 ≤ N) :
    M.ReducedCurvatureDimension K N := by
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff] at hCD
  rw [TauCeti.MetricMeasureSpace.reducedCurvatureDimension_iff]
  refine ⟨hsupp, fun μ₀ μ₁ hb₀ hac₀ hb₁ hac₁ ↦ ?_⟩
  obtain ⟨q, hq, γ, hγ, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  refine ⟨q, by simpa only [ENNReal.toReal_ofNat] using hq, γ, hγ, fun t ht ↦ ?_⟩
  obtain ⟨hac, hb, hS⟩ := hall t ht; refine ⟨hb, hac, fun N' hN' ↦ (hS N' hN').trans ?_⟩
  rw [TauCeti.distortedRenyiEntropy_def, hq.toIsCoupling.fst_eq, hq.toIsCoupling.snd_eq,
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine lintegral_mono fun z ↦ add_le_add ?_ ?_ <;> gcongr
  · exact distortionSigma_le_distortionTau (hN.trans hN') (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1)
  · exact distortionSigma_le_distortionTau (hN.trans hN') ht.1 ht.2

private theorem isCoupling_map_subtypeVal {M : TauCeti.MetricMeasureSpace X}
    {q : Measure (M.support × M.support)} {μ ν : Measure M.support}
    (hq : TauCeti.IsCoupling q μ ν) :
    TauCeti.IsCoupling (q.map (Prod.map (Subtype.val : M.support → X) Subtype.val))
      (μ.map Subtype.val) (ν.map Subtype.val) :=
  have hι : Measurable (Subtype.val : M.support → X) := measurable_subtype_coe
  ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hι.prodMap hι),
      show Prod.fst ∘ Prod.map Subtype.val Subtype.val = Subtype.val ∘ Prod.fst from rfl,
      ← Measure.map_map hι measurable_fst, ← Measure.fst, hq.fst_eq],
   by rw [Measure.snd, Measure.map_map measurable_snd (hι.prodMap hι),
      show Prod.snd ∘ Prod.map Subtype.val Subtype.val = Subtype.val ∘ Prod.snd from rfl,
      ← Measure.map_map hι measurable_snd, ← Measure.snd, hq.snd_eq]⟩

private theorem comap_prod_subtypeVal {M : TauCeti.MetricMeasureSpace X} {Q : Measure (X × X)}
    {μ ν : Measure M.support} (hQ : TauCeti.IsCoupling Q (μ.map Subtype.val) (ν.map Subtype.val)) :
    let ι₂ : M.support × M.support → X × X := Prod.map Subtype.val Subtype.val
    (Q.comap ι₂).map ι₂ = Q ∧ TauCeti.IsCoupling (Q.comap ι₂) μ ν := by
  let ι : M.support → X := Subtype.val; let ι₂ := Prod.map ι ι
  have hι := MeasurableEmbedding.subtype_coe M.isClosed_support.measurableSet
  have hι₂ := hι.prodMap hι
  have hmap : (Q.comap ι₂).map ι₂ = Q := by
    rw [hι₂.map_comap, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr
      (measure_prodMap_range_compl_eq_zero hι (by rw [← Measure.fst, hQ.fst_eq])
        (by rw [← Measure.snd, hQ.snd_eq])))]
  exact ⟨hmap, ⟨hι.map_injective (by rw [Measure.fst, Measure.map_map hι.measurable measurable_fst,
      show ι ∘ Prod.fst = Prod.fst ∘ ι₂ from rfl, ← Measure.map_map measurable_fst hι₂.measurable,
      hmap, ← Measure.fst, hQ.fst_eq]),
    hι.map_injective (by rw [Measure.snd, Measure.map_map hι.measurable measurable_snd,
      show ι ∘ Prod.snd = Prod.snd ∘ ι₂ from rfl, ← Measure.map_map measurable_snd hι₂.measurable,
      hmap, ← Measure.snd, hQ.snd_eq])⟩⟩

private theorem wassersteinEDist_map_subtypeVal (M : TauCeti.MetricMeasureSpace X)
    (μ ν : Measure M.support) : TauCeti.wassersteinEDist 2 (μ.map (Subtype.val : M.support → X))
      (ν.map (Subtype.val : M.support → X)) = TauCeti.wassersteinEDist 2 μ ν := by
  have hι₂ := (MeasurableEmbedding.subtype_coe M.isClosed_support.measurableSet).prodMap
    (MeasurableEmbedding.subtype_coe M.isClosed_support.measurableSet)
  refine le_antisymm (TauCeti.le_wassersteinEDist fun c hc ↦ ?_)
    (TauCeti.le_wassersteinEDist fun Q hQ ↦ ?_)
  · have hle := TauCeti.wassersteinEDist_le (isCoupling_map_subtypeVal hc) 2
    rwa [eLpNorm_map_measure continuous_edist.aestronglyMeasurable hι₂.measurable.aemeasurable]
      at hle
  · obtain ⟨hc_map, hc⟩ := comap_prod_subtypeVal hQ; have hle := TauCeti.wassersteinEDist_le hc 2
    rwa [← hc_map, eLpNorm_map_measure continuous_edist.aestronglyMeasurable
      hι₂.measurable.aemeasurable]

private theorem renyiEntropy_map_subtypeVal (M : TauCeti.MetricMeasureSpace X) (N' : ℝ)
    (μ : Measure M.support) [IsFiniteMeasure μ] (hμ : μ ≪ M.supportMeasure) :
    TauCeti.renyiEntropy N' M.reference (μ.map (Subtype.val : M.support → X)) =
      TauCeti.renyiEntropy N' M.supportMeasure μ := by
  have hι := MeasurableEmbedding.subtype_coe M.isClosed_support.measurableSet
  have : IsLocallyFiniteMeasure M.supportMeasure :=
    M.reference_supportSpace ▸ M.supportSpace.instIsLocallyFiniteMeasureReference
  rw [renyiEntropy_eq_neg_lintegral_mul N' M.reference (μ.map Subtype.val)
      (M.map_supportMeasure ▸ hμ.map hι.measurable),
    renyiEntropy_eq_neg_lintegral_mul N' M.supportMeasure μ hμ,
    lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) hι.measurable]
  congr 2; refine lintegral_congr_ae ?_
  filter_upwards [hμ.ae_le (hι.rnDeriv_map μ M.supportMeasure)] with _ hx
  rw [← M.map_supportMeasure, hx]

private theorem pullback_subtypeVal_measure (M : TauCeti.MetricMeasureSpace X) [Nonempty M.support]
    {σ : Measure X} [IsProbabilityMeasure σ] (ht_ac : σ ≪ M.reference)
    (ht_bd : Bornology.IsBounded σ.support) : ∃ ξ : TauCeti.WassersteinSpace 2 M.support,
      ((ξ : ProbabilityMeasure M.support) : Measure M.support) ≪ M.supportMeasure ∧
      Bornology.IsBounded ((ξ : ProbabilityMeasure M.support) : Measure M.support).support ∧
      ((ξ : ProbabilityMeasure M.support) : Measure M.support).map Subtype.val = σ := by
  let ι : M.support → X := Subtype.val
  have hι := MeasurableEmbedding.subtype_coe M.isClosed_support.measurableSet
  let ρ : Measure M.support := σ.comap ι
  have hσ_null : σ M.supportᶜ = 0 := ht_ac M.measure_compl_support
  have hρ_map : ρ.map ι = σ := by
    rw [hι.map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hσ_null)]
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    rw [hι.comap_apply, Set.image_univ, Subtype.range_coe, ← measure_univ (μ := σ)]
    exact measure_congr (eventuallyEqSet_iff.mpr ((ae_iff.mpr hσ_null).mono fun x h ↦ by simp [h]))⟩
  have hρ_ac : ρ ≪ M.supportMeasure := fun s _ ↦ measure_mono_null
    (subset_toMeasurable M.supportMeasure s) (by
      rw [hι.comap_apply]; refine ht_ac ?_
      rwa [← hι.comap_apply, ← TauCeti.MetricMeasureSpace.supportMeasure_def, measure_toMeasurable])
  have hρ_bd : Bornology.IsBounded ρ.support := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp ht_bd
    have hpre_null : ρ (ι ⁻¹' σ.support)ᶜ = 0 := by
      rw [← Set.preimage_compl, ← Measure.map_apply hι.measurable
        (Measure.isClosed_support (μ := σ)).measurableSet.compl, hρ_map,
        Measure.measure_compl_support]
    exact (Metric.isBounded_iff.mpr ⟨C, fun (a : M.support) (ha : a ∈ ι ⁻¹' σ.support)
        (b : M.support) (hb : b ∈ ι ⁻¹' σ.support) ↦ hC ha hb⟩).subset
      (Measure.support_subset_of_isClosed ((Measure.isClosed_support (μ := σ)).preimage
        continuous_subtype_val) hpre_null)
  let ρp : ProbabilityMeasure M.support := ⟨ρ, hρ_prob⟩
  have hm : TauCeti.HasFiniteMoment 2 (ρp : Measure M.support) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (Classical.arbitrary M.support) hρ_bd
      (mem_ae_iff.mpr (Measure.measure_compl_support (μ := ρ)))
  have hcoe : ((TauCeti.WassersteinSpace.mk ρp hm : ProbabilityMeasure M.support) :
      Measure M.support) = ρ :=
    (congrArg (fun p : ProbabilityMeasure M.support ↦ (p : Measure M.support))
      (TauCeti.WassersteinSpace.coe_mk ρp hm)).trans (ProbabilityMeasure.coe_mk ρ hρ_prob)
  exact ⟨TauCeti.WassersteinSpace.mk ρp hm, hcoe ▸ hρ_ac, hcoe ▸ hρ_bd, hcoe ▸ hρ_map⟩

private theorem pushforward_support_wasserstein (M : TauCeti.MetricMeasureSpace X) [Nonempty X]
    (μ : TauCeti.WassersteinSpace 2 M.support) (hac : (μ : Measure M.support) ≪ M.supportMeasure)
    (hb : Bornology.IsBounded (μ : Measure M.support).support) :
    ∃ ν : TauCeti.WassersteinSpace 2 X,
      ((ν : ProbabilityMeasure X) : Measure X) = (μ : Measure M.support).map Subtype.val ∧
      ((ν : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
      Bornology.IsBounded ((ν : ProbabilityMeasure X) : Measure X).support := by
  let ι : M.support → X := Subtype.val
  have hι := MeasurableEmbedding.subtype_coe M.isClosed_support.measurableSet
  have hprob : IsProbabilityMeasure ((μ : Measure M.support).map ι) :=
    (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).mpr inferInstance
  let S := closure (ι '' (μ : Measure M.support).support)
  have hSb := (isometry_subtype_coe.lipschitzWith.isBounded_image hb).closure
  have hSn : ((μ : Measure M.support).map ι) Sᶜ = 0 := by
    rw [Measure.map_apply hι.measurable isClosed_closure.measurableSet.compl, Set.preimage_compl]
    exact measure_mono_null (show (ι ⁻¹' S)ᶜ ⊆ (μ : Measure M.support).supportᶜ from
      fun x hx hmem ↦ hx (subset_closure ⟨x, hmem, rfl⟩))
      (Measure.measure_compl_support (μ :=
        ((μ : ProbabilityMeasure M.support) : Measure M.support)))
  let νp : ProbabilityMeasure X := ⟨(μ : Measure M.support).map ι, hprob⟩
  have hm : TauCeti.HasFiniteMoment 2 (νp : Measure X) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (Classical.arbitrary X) hSb (mem_ae_iff.mpr hSn)
  have hcoe : ((TauCeti.WassersteinSpace.mk νp hm : ProbabilityMeasure X) : Measure X) =
      (μ : Measure M.support).map ι :=
    (congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X))
      (TauCeti.WassersteinSpace.coe_mk νp hm)).trans (ProbabilityMeasure.coe_mk _ hprob)
  exact ⟨TauCeti.WassersteinSpace.mk νp hm, hcoe,
    hcoe ▸ M.map_supportMeasure ▸ hac.map hι.measurable,
    hcoe ▸ hSb.subset (Measure.support_subset_of_isClosed isClosed_closure hSn)⟩

/-- **`CD(K, N)` transfers to the support reduction `M.supportSpace`.** -/
theorem curvatureDimension_supportSpace_of_curvatureDimension {M : TauCeti.MetricMeasureSpace X}
    {K N : ℝ} (hCD : M.CurvatureDimension K N) : M.supportSpace.CurvatureDimension K N := by
  let ι : M.support → X := Subtype.val; let ι₂ := Prod.map ι ι
  have hι := MeasurableEmbedding.subtype_coe M.isClosed_support.measurableSet
  have hι₂ := hι.prodMap hι
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff] at hCD ⊢; intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  have : Nonempty M.support := (μ₀ : ProbabilityMeasure M.support).nonempty
  have : Nonempty X := ⟨ι (Classical.arbitrary M.support)⟩
  rw [M.reference_supportSpace] at hac₀ hac₁
  obtain ⟨ν₀, hν₀_eq, hν₀_ac, hν₀_bd⟩ := pushforward_support_wasserstein M μ₀ hac₀ hb₀
  obtain ⟨ν₁, hν₁_eq, hν₁_ac, hν₁_bd⟩ := pushforward_support_wasserstein M μ₁ hac₁ hb₁
  obtain ⟨Q, hQ, γX, hγX, hall⟩ := hCD hν₀_ac hν₁_ac hν₀_bd hν₁_bd
  obtain ⟨hq_map, hq_coup⟩ := comap_prod_subtypeVal (hν₀_eq ▸ hν₁_eq ▸ hQ.toIsCoupling)
  let q := Q.comap ι₂
  have hq_opt : TauCeti.IsOptimalCoupling (fun z : M.support × M.support ↦ edist z.1 z.2 ^ (2 : ℝ))
      q (μ₀ : Measure M.support) (μ₁ : Measure M.support) := by
    refine TauCeti.isOptimalCoupling_iff.mpr ⟨hq_coup, fun q' hq' ↦ ?_⟩
    rw [show (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂q) = ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂Q by
        rw [← hq_map, hι₂.lintegral_map]; rfl, show (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂q') =
        ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(q'.map ι₂) by rw [hι₂.lintegral_map]; rfl]
    exact (TauCeti.isOptimalCoupling_iff.mp hQ).2 (q'.map ι₂)
      (hν₀_eq ▸ hν₁_eq ▸ isCoupling_map_subtypeVal hq')
  choose ξ hξ_ac hξ_bd hξ_map using fun t (ht : t ∈ Icc (0 : ℝ) 1) ↦
    pullback_subtypeVal_measure M (hall t ht).1 (hall t ht).2.1
  let γS : ℝ → TauCeti.WassersteinSpace 2 M.support := fun t ↦
    if t = 0 then μ₀ else if t = 1 then μ₁ else if htI : t ∈ Icc (0 : ℝ) 1 then ξ t htI else μ₀
  have hγS_prop : ∀ t ∈ Icc (0 : ℝ) 1, ((γS t : ProbabilityMeasure M.support) :
      Measure M.support).map ι = ((γX t : ProbabilityMeasure X) : Measure X) ∧
      ((γS t : ProbabilityMeasure M.support) : Measure M.support) ≪ M.supportMeasure ∧
      Bornology.IsBounded ((γS t : ProbabilityMeasure M.support) : Measure M.support).support := by
    intro t ht; by_cases ht0 : t = 0
    · subst ht0; exact ⟨by rw [hγX.source, hν₀_eq]; simp [γS, ι], by simpa [γS] using hac₀,
        by simpa [γS] using hb₀⟩
    · by_cases ht1 : t = 1
      · subst ht1; exact ⟨by rw [hγX.target, hν₁_eq]; simp [γS, ι], by simpa [γS] using hac₁,
          by simpa [γS] using hb₁⟩
      · dsimp only [γS]; split_ifs; exact ⟨hξ_map t ht, hξ_ac t ht, hξ_bd t ht⟩
  have hd_eq (a b : TauCeti.WassersteinSpace 2 M.support) (c d : TauCeti.WassersteinSpace 2 X)
      (ha : (a : Measure M.support).map ι = (c : Measure X))
      (hb : (b : Measure M.support).map ι = (d : Measure X)) : dist a b = dist c d := by
    rw [← ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist,
      TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.edist_def, ← ha, ← hb,
      wassersteinEDist_map_subtypeVal]
  have hγS_geo : TauCeti.IsGeodesicSegment γS μ₀ μ₁ :=
    ⟨by simp [γS], by simp [γS], fun s hs t ht ↦ by
      rw [hd_eq _ _ _ _ (hγS_prop s hs).1 (hγS_prop t ht).1,
        hd_eq _ _ _ _ hν₀_eq.symm hν₁_eq.symm, hγX.dist_eq s hs t ht]⟩
  refine ⟨q, hq_opt, γS, hγS_geo, fun t ht ↦
    ⟨M.reference_supportSpace ▸ (hγS_prop t ht).2.1, (hγS_prop t ht).2.2, fun N' hN' ↦ ?_⟩⟩
  have hX_ent := (hall t ht).2.2 N' hN'
  rw [← (hγS_prop t ht).1, renyiEntropy_map_subtypeVal M N' _ (hγS_prop t ht).2.1,
    ← M.reference_supportSpace] at hX_ent
  refine hX_ent.trans_eq ?_
  have : IsLocallyFiniteMeasure M.supportMeasure :=
    M.reference_supportSpace ▸ M.supportSpace.instIsLocallyFiniteMeasureReference
  have hrn (μ : Measure M.support) [SigmaFinite μ] (ν : Measure X) (hν : ν = μ.map ι)
      (hac : μ ≪ M.supportMeasure) :
      (fun x ↦ ν.rnDeriv M.reference (ι x)) =ᵐ[μ] μ.rnDeriv M.supportMeasure :=
    hac.ae_le (by
      have h := hι.rnDeriv_map μ M.supportMeasure; rwa [M.map_supportMeasure, ← hν] at h)
  rw [M.reference_supportSpace, ← hq_map, hι₂.lintegral_map]; congr 2; refine lintegral_congr_ae ?_
  filter_upwards [hq_coup.measurePreserving_fst.quasiMeasurePreserving.ae (hrn _ _ hν₀_eq hac₀),
    hq_coup.measurePreserving_snd.quasiMeasurePreserving.ae (hrn _ _ hν₁_eq hac₁)] with w hw₀ hw₁
  simp only [Prod.map_fst, Prod.map_snd, Subtype.dist_eq]; rw [hw₀, hw₁]

/-- Combining support transfer and `σ ≤ τ` comparison yields
`M.supportSpace.ReducedCurvatureDimension K N` from `M.CurvatureDimension K N` (`1 ≤ N`). -/
theorem curvatureDimension_supportSpace_implies_reducedCD {M : TauCeti.MetricMeasureSpace X}
    {K N : ℝ} (hCD : M.CurvatureDimension K N) (hN : 1 ≤ N) :
    M.supportSpace.ReducedCurvatureDimension K N :=
  curvatureDimension_implies_reducedCD (curvatureDimension_supportSpace_of_curvatureDimension hCD)
    (by rw [TauCeti.MetricMeasureSpace.support_def (M := M.supportSpace)]
        exact M.support_supportSpace) hN

/-- Generalized Bonnet–Myers diameter bound on the support under `CD*(K, N)` (`K > 0`, `N > 0`). -/
theorem reducedCurvatureDimension_diam_support_le {M : TauCeti.MetricMeasureSpace X} {K N : ℝ}
    (h : M.ReducedCurvatureDimension K N) (hK : 0 < K) (hN : 0 < N) :
    Metric.diam M.support ≤ Real.pi * √(N / K) := by
  rw [(TauCeti.MetricMeasureSpace.reducedCurvatureDimension_iff.mp h).support_eq_univ]
  exact h.diam_univ_le hK hN

end CurvatureDimensionBridge

/-! ### Scaling Invariance of the Reference Measure -/

section ReferenceScaling

private theorem smul_ac_self {α : Type*} [MeasurableSpace α] (m : Measure α) (c : ℝ≥0∞) :
    (c • m) ≪ m := fun _ hs ↦ by simp [hs]

private theorem self_ac_smul {α : Type*} [MeasurableSpace α] (m : Measure α) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) : m ≪ c • m := fun _ hs ↦
  (mul_eq_zero.mp (by simpa [smul_apply, smul_eq_mul] using hs)).resolve_left hc0

private theorem rpow_ne_zero' {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (p : ℝ) : c ^ p ≠ 0 :=
  (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hctop).ne'

private theorem rpow_ne_top' {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (p : ℝ) : c ^ p ≠ ⊤ :=
  ENNReal.rpow_eq_top_iff.not.mpr (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Rescale the reference measure of a metric-measure space by a finite scalar `c ≠ ⊤`. -/
noncomputable def scaleReference (M : TauCeti.MetricMeasureSpace X) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    TauCeti.MetricMeasureSpace X where
  reference := c • M.reference
  finite_bounded s hs := by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (M.finite_bounded s hs)

theorem scaleReference_def (M : TauCeti.MetricMeasureSpace X) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    scaleReference M c hc = ⟨c • M.reference, fun s hs ↦ by
      rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (M.finite_bounded s hs)⟩ :=
  by rfl

@[simp, grind =]
theorem reference_scaleReference (M : TauCeti.MetricMeasureSpace X) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    (scaleReference M c hc).reference = c • M.reference := by rfl

@[simp]
theorem scaleReference_one (M : TauCeti.MetricMeasureSpace X) :
    scaleReference M 1 ENNReal.one_ne_top = M := by cases M; simp [scaleReference]

private theorem scaleReference_inv_scaleReference (M : TauCeti.MetricMeasureSpace X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    scaleReference (scaleReference M c hctop) c⁻¹ (ENNReal.inv_ne_top.mpr hc0) = M := by
  cases M; simp [scaleReference, smul_smul, ENNReal.inv_mul_cancel hc0 hctop]

private theorem scaleInvariant_of_mono {P : TauCeti.MetricMeasureSpace X → Prop}
    (hmono : ∀ M {c : ℝ≥0∞}, c ≠ 0 → ∀ (hctop : c ≠ ⊤), P M → P (scaleReference M c hctop))
    (M : TauCeti.MetricMeasureSpace X) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    P M ↔ P (scaleReference M c hctop) :=
  ⟨hmono M hc0 hctop, fun h ↦ by
    have := hmono (scaleReference M c hctop) (ENNReal.inv_ne_zero.mpr hctop)
      (ENNReal.inv_ne_top.mpr hc0) h
    rwa [scaleReference_inv_scaleReference M hc0 hctop] at this⟩

/-- Scaling the reference measure by `0 < c < ⊤` preserves its topological support. -/
theorem support_scaleReference (M : TauCeti.MetricMeasureSpace X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) : (scaleReference M c hctop).support = M.support := by
  ext x; simp only [TauCeti.MetricMeasureSpace.support_def, reference_scaleReference,
    Measure.mem_support_iff_forall, smul_apply, smul_eq_mul]
  exact ⟨fun h U hU ↦ pos_iff_ne_zero.mpr (right_ne_zero_of_mul (h U hU).ne'),
    fun h U hU ↦ ENNReal.mul_pos hc0 (h U hU).ne'⟩

/-- Compatibility of `supportMeasure` under positive finite scaling of the reference measure. -/
theorem supportMeasure_scaleReference (M : TauCeti.MetricMeasureSpace X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    Measure.map (fun x : (scaleReference M c hctop).support ↦
        (⟨x.1, (support_scaleReference M hc0 hctop) ▸ x.2⟩ : M.support))
        (scaleReference M c hctop).supportMeasure = c • M.supportMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe.subtype_mk hs, smul_apply, smul_eq_mul,
    TauCeti.MetricMeasureSpace.supportMeasure_apply,
    TauCeti.MetricMeasureSpace.supportMeasure_apply,
    reference_scaleReference, smul_apply, smul_eq_mul]
  congr 2; ext x; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨⟨y, h⟩, hy, e⟩ ↦ ⟨⟨y, (support_scaleReference M hc0 hctop) ▸ h⟩, hy, e⟩,
    fun ⟨⟨y, h⟩, hy, e⟩ ↦ ⟨⟨y, (support_scaleReference M hc0 hctop).symm ▸ h⟩, hy, e⟩⟩

private theorem boltzmannEntropy_smul_reference (M : TauCeti.MetricMeasureSpace X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (μ : ProbabilityMeasure X) :
    TauCeti.boltzmannEntropy (c • M.reference) (μ : Measure X) =
      TauCeti.boltzmannEntropy M.reference (μ : Measure X) +
        ((-Real.log c.toReal : ℝ) : EReal) := by
  have : IsLocallyFiniteMeasure (c • M.reference) :=
    (scaleReference M c hctop).instIsLocallyFiniteMeasureReference
  by_cases hac : (μ : Measure X) ≪ M.reference
  · have hrn_pos : ∀ᵐ x ∂(μ : Measure X), (μ : Measure X).rnDeriv M.reference x ≠ 0 := by
      rw [ae_iff]; simpa using (by
        rw [← Measure.setLIntegral_rnDeriv hac]
        exact (setLIntegral_eq_zero_iff (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _)
          measurable_const) (Measure.measurable_rnDeriv _ _)).mpr (ae_of_all _ fun _ h ↦ h) :
          (μ : Measure X) {x | (μ : Measure X).rnDeriv M.reference x = 0} = 0)
    have hllr : llr (μ : Measure X) (c • M.reference) =ᵐ[(μ : Measure X)]
        fun x ↦ llr (μ : Measure X) M.reference x + (-Real.log c.toReal) := by
      filter_upwards [hac.ae_le (Measure.rnDeriv_smul_right_of_ne_top' (μ : Measure X) M.reference
          hc0 hctop), hrn_pos, hac.ae_le ((Measure.rnDeriv_lt_top (μ : Measure X)
          M.reference).mono fun _ h ↦ h.ne)] with x hx hx0 hxtop
      rw [llr_def, llr_def]; dsimp only
      rw [hx, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, Real.log_mul
        (inv_ne_zero (ENNReal.toReal_pos hc0 hctop).ne') (ENNReal.toReal_pos hx0 hxtop).ne',
        Real.log_inv]; ring
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr (hac.trans (self_ac_smul M.reference hc0)),
      TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac, TauCeti.potentialEnergy_congr_ae hllr,
      TauCeti.potentialEnergy_add_of_integrable (measurable_llr (μ : Measure X)
        M.reference).aestronglyMeasurable (integrable_const (-Real.log c.toReal))]
    simp [probReal_univ]
  · rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous
        (fun h ↦ hac (h.trans (smul_ac_self M.reference c))),
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac, EReal.top_add_coe]

private theorem convexAlong_add_const {Y : Type*} [PseudoMetricSpace Y] {K : ℝ} {φ : Y → EReal}
    {γ : ℝ → Y} (a : ℝ) :
    TauCeti.ConvexAlong K (fun y ↦ φ y + (a : EReal)) γ ↔ TauCeti.ConvexAlong K φ γ := by
  have hmul {c : ℝ} (hc : 0 < c) (x : EReal) :
      (c : EReal) * (x + (a : EReal)) = (c : EReal) * x + ((c * a : ℝ) : EReal) := by
    induction x using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hc, EReal.bot_add]
    | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc, EReal.top_add_coe]
    | coe => norm_cast; ring
  have hsub (x : EReal) (r : ℝ) : (x + (a : EReal)) - (r : EReal) = (x - (r : EReal)) + a := by
    induction x using EReal.rec with | bot => simp | top => simp | coe => norm_cast; ring
  have hle (x y : EReal) : x + (a : EReal) ≤ y + (a : EReal) ↔ x ≤ y := by
    induction x using EReal.rec <;> induction y using EReal.rec <;> simp [← EReal.coe_add]
  simp only [TauCeti.convexAlong_def]; refine forall₂_congr fun t ht ↦ ?_
  rcases ht.1.eq_or_lt with rfl | ht0; · simp
  rcases ht.2.eq_or_lt with rfl | ht1; · simp
  rw [hmul (sub_pos.mpr ht1), hmul ht0, show ((1 - t : ℝ) : EReal) * φ (γ 0) +
      (((1 - t) * a : ℝ) : EReal) + ((t : EReal) * φ (γ 1) + ((t * a : ℝ) : EReal)) =
      ((1 - t : ℝ) : EReal) * φ (γ 0) + (t : EReal) * φ (γ 1) + (a : EReal) by
    rw [add_add_add_comm, ← EReal.coe_add, show (1 - t) * a + t * a = a by ring], hsub, hle]

private theorem curvatureDimensionInfinity_scale_of (M : TauCeti.MetricMeasureSpace X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {K : ℝ} (h : M.CurvatureDimensionInfinity K) :
    (scaleReference M c hctop).CurvatureDimensionInfinity K := by
  refine ⟨(support_scaleReference M hc0 hctop).symm ▸ h.support_eq_univ, fun μ₀ μ₁ h₀ h₁ ↦ ?_⟩
  simp only [reference_scaleReference, boltzmannEntropy_smul_reference M hc0 hctop] at h₀ h₁ ⊢
  obtain ⟨γ, hγ, hconv⟩ := h.exists_isGeodesicSegment_convexAlong
    (fun he ↦ h₀ (by rw [he, EReal.top_add_coe])) (fun he ↦ h₁ (by rw [he, EReal.top_add_coe]))
  exact ⟨γ, hγ, (convexAlong_add_const (-Real.log c.toReal)).mpr hconv⟩

/-- **Scaling invariance of `CD(K, ∞)`.** Multiplying the reference measure by `0 < c < ∞` leaves
`CurvatureDimensionInfinity` invariant. -/
theorem curvatureDimensionInfinity_scaleInvariant_reference (M : TauCeti.MetricMeasureSpace X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (K : ℝ) :
    M.CurvatureDimensionInfinity K ↔ (scaleReference M c hctop).CurvatureDimensionInfinity K :=
  scaleInvariant_of_mono (fun N' {_} hc0' hctop' h ↦
    curvatureDimensionInfinity_scale_of N' hc0' hctop' h) M hc0 hctop

private theorem ennreal_smul_rpow_neg_inv {c ρ : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (hρ : ρ ≠ ⊤) (N' : ℝ) : (c⁻¹ * ρ) ^ (-N'⁻¹) = c ^ N'⁻¹ * ρ ^ (-N'⁻¹) := by
  by_cases hρ0 : ρ = 0
  · subst hρ0; rw [mul_zero]
    rcases lt_trichotomy (-N'⁻¹) 0 with h | h | h
    · rw [ENNReal.zero_rpow_of_neg h, ENNReal.mul_top (rpow_ne_zero' hc0 hctop _)]
    · rw [h, ENNReal.rpow_zero, mul_one, show N'⁻¹ = 0 by linarith, ENNReal.rpow_zero]
    · rw [ENNReal.zero_rpow_of_pos h, mul_zero]
  · rw [ENNReal.mul_rpow_of_ne_top (ENNReal.inv_ne_top.mpr hc0) hρ, ENNReal.inv_rpow,
      ENNReal.rpow_neg, inv_inv]

private theorem rnDeriv_smul_rpow_ae (M : TauCeti.MetricMeasureSpace X) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hctop : c ≠ ⊤) (N' : ℝ) {μ : Measure X} [IsFiniteMeasure μ] (hac : μ ≪ M.reference) :
    ∀ᵐ x ∂μ, μ.rnDeriv (c • M.reference) x ^ (-N'⁻¹) =
      c ^ N'⁻¹ * μ.rnDeriv M.reference x ^ (-N'⁻¹) := by
  have : IsLocallyFiniteMeasure (c • M.reference) :=
    (scaleReference M c hctop).instIsLocallyFiniteMeasureReference
  filter_upwards [hac.ae_le (Measure.rnDeriv_smul_right_of_ne_top' μ M.reference hc0 hctop),
    hac.ae_le ((Measure.rnDeriv_lt_top μ M.reference).mono fun _ h ↦ h.ne)] with x hx hn
  rw [hx, Pi.smul_apply, smul_eq_mul, ennreal_smul_rpow_neg_inv hc0 hctop hn N']

private theorem renyiEntropy_smul_reference (M : TauCeti.MetricMeasureSpace X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (N' : ℝ) (μ : Measure X) [IsFiniteMeasure μ]
    (hac : μ ≪ M.reference) : TauCeti.renyiEntropy N' (c • M.reference) μ =
      ((c ^ N'⁻¹ : ℝ≥0∞) : EReal) * TauCeti.renyiEntropy N' M.reference μ := by
  have : IsLocallyFiniteMeasure (c • M.reference) :=
    (scaleReference M c hctop).instIsLocallyFiniteMeasureReference
  rw [renyiEntropy_eq_neg_lintegral_mul N' (c • M.reference) μ (hac.trans (self_ac_smul _ hc0)),
    renyiEntropy_eq_neg_lintegral_mul N' M.reference μ hac,
    lintegral_congr_ae (rnDeriv_smul_rpow_ae M hc0 hctop N' hac),
    lintegral_const_mul' (c ^ N'⁻¹) _ (rpow_ne_top' hc0 hctop N'⁻¹), EReal.coe_ennreal_mul, mul_neg]

private theorem distortedRenyiEntropy_smul_reference (M : TauCeti.MetricMeasureSpace X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (β : ℝ → ℝ → ℝ → ℝ≥0∞) (N' t : ℝ)
    {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] (hac₀ : μ₀ ≪ M.reference)
    (hac₁ : μ₁ ≪ M.reference) {q : Measure (X × X)} (hq : TauCeti.IsCoupling q μ₀ μ₁) :
    TauCeti.distortedRenyiEntropy (β N') N' (c • M.reference) q t =
      ((c ^ N'⁻¹ : ℝ≥0∞) : EReal) * TauCeti.distortedRenyiEntropy (β N') N' M.reference q t := by
  have : IsLocallyFiniteMeasure (c • M.reference) :=
    (scaleReference M c hctop).instIsLocallyFiniteMeasureReference
  rw [TauCeti.distortedRenyiEntropy_def, TauCeti.distortedRenyiEntropy_def]
  have hint : ∫⁻ z, (β N' (1 - t) (dist z.1 z.2) * q.fst.rnDeriv (c • M.reference) z.1 ^ (-N'⁻¹) +
        β N' t (dist z.1 z.2) * q.snd.rnDeriv (c • M.reference) z.2 ^ (-N'⁻¹)) ∂q = c ^ N'⁻¹ *
      ∫⁻ z, (β N' (1 - t) (dist z.1 z.2) * q.fst.rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        β N' t (dist z.1 z.2) * q.snd.rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q := by
    rw [← lintegral_const_mul' (c ^ N'⁻¹) _ (rpow_ne_top' hc0 hctop N'⁻¹)]
    refine lintegral_congr_ae ?_
    filter_upwards [hq.fst_eq ▸ hq.measurePreserving_fst.quasiMeasurePreserving.ae
        (rnDeriv_smul_rpow_ae M hc0 hctop N' hac₀),
      hq.snd_eq ▸ hq.measurePreserving_snd.quasiMeasurePreserving.ae
        (rnDeriv_smul_rpow_ae M hc0 hctop N' hac₁)] with z hz0 hz1; rw [hz0, hz1]; ring
  rw [hint, EReal.coe_ennreal_mul, mul_neg]

private theorem renyi_le_distorted_smul_iff (M : TauCeti.MetricMeasureSpace X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (β : ℝ → ℝ → ℝ → ℝ≥0∞) (N' t : ℝ)
    {μ₀ μ₁ μt : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure μt]
    (hac₀ : μ₀ ≪ M.reference) (hac₁ : μ₁ ≪ M.reference) (hac_t : μt ≪ M.reference)
    {q : Measure (X × X)} (hq : TauCeti.IsCoupling q μ₀ μ₁) :
    TauCeti.renyiEntropy N' (c • M.reference) μt ≤
        TauCeti.distortedRenyiEntropy (β N') N' (c • M.reference) q t ↔
      TauCeti.renyiEntropy N' M.reference μt ≤
        TauCeti.distortedRenyiEntropy (β N') N' M.reference q t := by
  rw [renyiEntropy_smul_reference M hc0 hctop N' μt hac_t,
    distortedRenyiEntropy_smul_reference M hc0 hctop β N' t hac₀ hac₁ hq,
    ← EReal.coe_ennreal_toReal (rpow_ne_top' hc0 hctop N'⁻¹), EReal.coe_mul_le_coe_mul_iff
      (ENNReal.toReal_pos (rpow_ne_zero' hc0 hctop N'⁻¹) (rpow_ne_top' hc0 hctop N'⁻¹))]

private theorem distortedCurvatureDimension_scale_of (M : TauCeti.MetricMeasureSpace X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (β : ℝ → ℝ → ℝ → ℝ≥0∞) {N : ℝ}
    (hCD : M.DistortedCurvatureDimension β N) :
    (scaleReference M c hctop).DistortedCurvatureDimension β N := by
  refine ⟨(support_scaleReference M hc0 hctop).symm ▸ hCD.support_eq_univ,
    fun μ₀ μ₁ hb₀ hac₀ hb₁ hac₁ ↦ ?_⟩
  obtain ⟨q, hq, γ, hγ, hall⟩ := hCD.exists_isOptimalCoupling_isGeodesicSegment hb₀
    (hac₀.trans (smul_ac_self M.reference c)) hb₁ (hac₁.trans (smul_ac_self M.reference c))
  refine ⟨q, hq, γ, hγ, fun t ht ↦ ?_⟩; obtain ⟨hb_t, hac_t, hS⟩ := hall t ht
  exact ⟨hb_t, hac_t.trans (self_ac_smul M.reference hc0), fun N' hN' ↦
    (renyi_le_distorted_smul_iff M hc0 hctop β N' t (hac₀.trans (smul_ac_self M.reference c))
      (hac₁.trans (smul_ac_self M.reference c)) hac_t hq.toIsCoupling).mpr (hS N' hN')⟩

private theorem curvatureDimension_scale_of (M : TauCeti.MetricMeasureSpace X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {K N : ℝ} (hCD : M.CurvatureDimension K N) :
    (scaleReference M c hctop).CurvatureDimension K N := by
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff] at hCD ⊢; intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  obtain ⟨q, hq, γ, hγ, hall⟩ := hCD (hac₀.trans (smul_ac_self M.reference c))
    (hac₁.trans (smul_ac_self M.reference c)) hb₀ hb₁
  refine ⟨q, hq, γ, hγ, fun t ht ↦ ?_⟩; obtain ⟨hac_t, hb_t, hS⟩ := hall t ht
  refine ⟨hac_t.trans (self_ac_smul M.reference hc0), hb_t, fun N' hN' ↦ ?_⟩
  have hle := (renyi_le_distorted_smul_iff M hc0 hctop (TauCeti.distortionTau K) N' t
    (hac₀.trans (smul_ac_self M.reference c)) (hac₁.trans (smul_ac_self M.reference c))
    hac_t hq.toIsCoupling).mpr (by simpa only [TauCeti.distortedRenyiEntropy_def,
      hq.toIsCoupling.fst_eq, hq.toIsCoupling.snd_eq] using hS N' hN')
  simpa only [TauCeti.distortedRenyiEntropy_def, hq.toIsCoupling.fst_eq, hq.toIsCoupling.snd_eq,
    reference_scaleReference] using hle

/-- **Scaling invariance of `CD(K, N)`.** Multiplying the reference measure by `0 < c < ∞` leaves
`CurvatureDimension K N` invariant for every `K, N : ℝ`. -/
theorem curvatureDimension_scaleInvariant_reference (M : TauCeti.MetricMeasureSpace X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (K N : ℝ) :
    M.CurvatureDimension K N ↔ (scaleReference M c hctop).CurvatureDimension K N :=
  scaleInvariant_of_mono (fun N' {_} hc0' hctop' h ↦ curvatureDimension_scale_of N' hc0' hctop' h)
    M hc0 hctop

/-- **Scaling invariance of `CD*(K, N)`.** Multiplying the reference measure by `0 < c < ∞` leaves
`ReducedCurvatureDimension K N` invariant for every `K, N : ℝ`. -/
theorem reducedCurvatureDimension_scaleInvariant_reference (M : TauCeti.MetricMeasureSpace X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (K N : ℝ) : M.ReducedCurvatureDimension K N ↔
      (scaleReference M c hctop).ReducedCurvatureDimension K N := by
  simp only [TauCeti.MetricMeasureSpace.reducedCurvatureDimension_iff]
  exact scaleInvariant_of_mono (fun N' {_} hc0' hctop' h ↦
    distortedCurvatureDimension_scale_of N' hc0' hctop' _ h) M hc0 hctop

end ReferenceScaling

/-! ### Radon Kantorovich and Metric-Measure Bridge -/

section RadonKantorovichBridge

private theorem cast_ms_isProb {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (q : @Measure α m₁) [@IsProbabilityMeasure α m₁ q] :
    @IsProbabilityMeasure α m₂ (h ▸ q) := by cases h; infer_instance

private theorem cast_ms_innerReg {α : Type*} [TopologicalSpace α] {m₁ m₂ : MeasurableSpace α}
    (h : m₁ = m₂) (q : @Measure α m₁) [@Measure.InnerRegularCompactLTTop α m₁ _ q] :
    @Measure.InnerRegularCompactLTTop α m₂ _ (h ▸ q) := by cases h; infer_instance

private theorem cast_ms_lintegral {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (q : @Measure α m₁) (f : α → ℝ≥0∞) :
    @lintegral α m₂ (h ▸ q) f = @lintegral α m₁ q f := by cases h; rfl

private theorem cast_ms_map {α β γ : Type*} {mγ : MeasurableSpace γ} {p : α × β → γ}
    {m₁ m₂ : MeasurableSpace (α × β)} (h : m₁ = m₂) (q : @Measure (α × β) m₁) :
    @Measure.map _ _ m₂ mγ p (h ▸ q) = @Measure.map _ _ m₁ mγ p q := by cases h; rfl

private theorem cast_ms_isCoupling {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {m₁ m₂ : MeasurableSpace (α × β)} (hm₂ : m₂ = @Prod.instMeasurableSpace α β mα mβ)
    (h : m₁ = m₂) (q : @Measure (α × β) m₁) {μ : @Measure α mα} {ν : @Measure β mβ}
    (hfst : @Measure.map (α × β) α m₁ mα Prod.fst q = μ)
    (hsnd : @Measure.map (α × β) β m₁ mβ Prod.snd q = ν) :
    @TauCeti.IsCoupling α β mα mβ (hm₂ ▸ (h ▸ q)) μ ν := by cases hm₂; cases h; exact ⟨hfst, hsnd⟩

private theorem cast_ms_measurable_edist {α : Type*} [MetricSpace α] [SecondCountableTopology α]
    {m : MeasurableSpace α} (hm : m = borel α) :
    @Measurable (α × α) ℝ≥0∞ (@Prod.instMeasurableSpace α α m m) _ (fun p ↦ edist p.1 p.2) := by
  cases hm; let _ : MeasurableSpace α := borel α; have : BorelSpace α := ⟨rfl⟩
  have : BorelSpace (α × α) := ⟨(Prod.borelSpace (α := α) (β := α)).measurable_eq⟩
  exact continuous_edist.measurable

section PolishConversion

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- Convert a `ProbabilityMeasure X` on a Polish Borel space into `RadonProbMeasure X`. -/
noncomputable def toRadonProbMeasure (μ : ProbabilityMeasure X) : RadonProbMeasure X where
  toMeasure := (BorelSpace.measurable_eq (α := X)) ▸ (μ : Measure X)
  isProbabilityMeasure := cast_ms_isProb (BorelSpace.measurable_eq (α := X)) (μ : Measure X)
  innerRegular := have : PolishSpace X := inferInstance
    cast_ms_innerReg (BorelSpace.measurable_eq (α := X)) (μ : Measure X)

theorem toRadonProbMeasure_def (μ : ProbabilityMeasure X) :
    (toRadonProbMeasure μ).toMeasure =
      (BorelSpace.measurable_eq (α := X)) ▸ (μ : Measure X) := by rfl

@[simp, grind =]
theorem toMeasure_toRadonProbMeasure (μ : ProbabilityMeasure X) (s : Set X) :
    (toRadonProbMeasure μ).toMeasure s = (μ : Measure X) s := by
  have h := BorelSpace.measurable_eq (α := X); rw [toRadonProbMeasure_def]; cases h; rfl

@[simp]
theorem toRadonProbMeasure_dirac (x : X) :
    toRadonProbMeasure (diracProba x) = RadonProbMeasure.dirac x := by
  apply RadonProbMeasure.ext; have h := BorelSpace.measurable_eq (α := X)
  rw [toRadonProbMeasure_def, RadonProbMeasure.toMeasure_dirac]
  have heq : (diracProba x : Measure X) = Measure.dirac x := rfl; rw [heq]; cases h; rfl

theorem toRadonProbMeasure_injective :
    Function.Injective (toRadonProbMeasure : ProbabilityMeasure X → RadonProbMeasure X) := by
  intro μ ν h; apply ProbabilityMeasure.toMeasure_injective; ext s _
  rw [← toMeasure_toRadonProbMeasure μ s, ← toMeasure_toRadonProbMeasure ν s, h]

/-- Normalize a finite nonzero reference measure into a `MeasureTheory.RadonProbMeasure X`. -/
noncomputable def normalizedRadonOfMetricMeasure (M : TauCeti.MetricMeasureSpace X)
    [IsFiniteMeasure M.reference] [NeZero M.reference] : RadonProbMeasure X :=
  toRadonProbMeasure ⟨(M.reference Set.univ)⁻¹ • M.reference, ⟨by rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (NeZero.ne (M.reference Set.univ)) (measure_ne_top M.reference _)]⟩⟩

@[simp, grind =]
theorem normalizedRadonOfMetricMeasure_apply (M : TauCeti.MetricMeasureSpace X)
    [IsFiniteMeasure M.reference] [NeZero M.reference] (s : Set X) :
    (normalizedRadonOfMetricMeasure M).toMeasure s = (M.reference Set.univ)⁻¹ * M.reference s :=
  (toMeasure_toRadonProbMeasure ⟨(M.reference Set.univ)⁻¹ • M.reference, _⟩ s).trans
    (by rw [ProbabilityMeasure.coe_mk, smul_apply, smul_eq_mul])

private theorem supportMeasure_univ (M : TauCeti.MetricMeasureSpace X) :
    M.supportMeasure Set.univ = M.reference Set.univ := by
  rw [← M.map_supportMeasure, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ]

/-- Normalize `M.supportMeasure` into a `MeasureTheory.RadonProbMeasure M.support`. -/
noncomputable def normalizedRadonOfSupportMeasure (M : TauCeti.MetricMeasureSpace X)
    [IsFiniteMeasure M.reference] [NeZero M.reference] : RadonProbMeasure M.support :=
  toRadonProbMeasure ⟨(M.supportMeasure Set.univ)⁻¹ • M.supportMeasure, ⟨by rw [smul_apply,
    smul_eq_mul, supportMeasure_univ, ENNReal.inv_mul_cancel (NeZero.ne (M.reference Set.univ))
    (measure_ne_top M.reference _)]⟩⟩

@[simp, grind =]
theorem normalizedRadonOfSupportMeasure_apply (M : TauCeti.MetricMeasureSpace X)
    [IsFiniteMeasure M.reference] [NeZero M.reference] (s : Set M.support) :
    (normalizedRadonOfSupportMeasure M).toMeasure s =
      (M.reference Set.univ)⁻¹ * M.supportMeasure s :=
  (toMeasure_toRadonProbMeasure ⟨(M.supportMeasure Set.univ)⁻¹ • M.supportMeasure, _⟩ s).trans
    (by rw [ProbabilityMeasure.coe_mk, smul_apply, smul_eq_mul, supportMeasure_univ])

private theorem borel_map_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (μ : @Measure α (borel α)) {f : α → β} (hf : Continuous f) {s : Set β}
    (hs : @MeasurableSet β (borel β) s) :
    (@Measure.map α β (borel α) (borel β) f μ) s = μ (f ⁻¹' s) := by
  let _ : MeasurableSpace α := borel α; let _ : MeasurableSpace β := borel β
  have : BorelSpace α := ⟨rfl⟩; have : BorelSpace β := ⟨rfl⟩
  exact Measure.map_apply hf.measurable hs

/-- Pushing `normalizedRadonOfSupportMeasure M` along `Subtype.val` recovers
`normalizedRadonOfMetricMeasure M`. -/
theorem map_val_normalizedRadonOfSupportMeasure (M : TauCeti.MetricMeasureSpace X)
    [IsFiniteMeasure M.reference] [NeZero M.reference] :
    (normalizedRadonOfSupportMeasure M).map Subtype.val continuous_subtype_val =
      normalizedRadonOfMetricMeasure M := by
  apply RadonProbMeasure.ext; rw [RadonProbMeasure.toMeasure_map]
  refine @Measure.ext X (borel X) _ _ fun s hs ↦ ?_
  have hs' : MeasurableSet (s : Set X) := (BorelSpace.measurable_eq (α := X)) ▸ hs
  rw [borel_map_apply (normalizedRadonOfSupportMeasure M).toMeasure continuous_subtype_val hs,
    normalizedRadonOfSupportMeasure_apply, normalizedRadonOfMetricMeasure_apply,
    ← M.map_supportMeasure, Measure.map_apply measurable_subtype_coe hs']

end PolishConversion

private theorem kantorovichEDist_eq_wassersteinEDist_aux {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] (m : MeasurableSpace X) (hm : m = borel X)
    (hm_eq : @Prod.instMeasurableSpace X X (borel X) (borel X) = borel (X × X))
    (μ ν : @ProbabilityMeasure X m) :
    RadonProbMeasure.kantorovichEDist (@toRadonProbMeasure X _ m _ _ ⟨hm⟩ μ)
        (@toRadonProbMeasure X _ m _ _ ⟨hm⟩ ν) =
      @TauCeti.wassersteinEDist X m _ 1 (μ : @Measure X m) (ν : @Measure X m) := by
  cases hm; let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  have : PolishSpace X := inferInstance; have : PolishSpace (X × X) := inferInstance
  rw [TauCeti.wassersteinEDist_one_eq_transportCost (cast_ms_measurable_edist (α := X) rfl),
    TauCeti.transportCost_def]
  refine le_antisymm (le_iInf₂ fun q hq ↦ ?_) (RadonProbMeasure.le_kantorovichEDist fun ω ↦ ?_)
  · have : IsProbabilityMeasure q := hq.isProbabilityMeasure
    exact (RadonProbMeasure.kantorovichEDist_le_lintegral
      { toRadon := ⟨hm_eq ▸ q, cast_ms_isProb hm_eq q, cast_ms_innerReg hm_eq q⟩
        fst_eq := (cast_ms_map hm_eq q).trans hq.fst_eq
        snd_eq := (cast_ms_map hm_eq q).trans hq.snd_eq }).trans_eq (cast_ms_lintegral hm_eq q _)
  · exact iInf₂_le_of_le (hm_eq.symm ▸ ω.toRadon.toMeasure)
      (cast_ms_isCoupling rfl hm_eq.symm ω.toRadon.toMeasure ω.fst_eq ω.snd_eq)
      (cast_ms_lintegral hm_eq.symm ω.toRadon.toMeasure _).le

section PolishBounds

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- On a Polish Borel metric space, `kantorovichEDist` of converted `ProbabilityMeasure`s agrees
with `TauCeti.wassersteinEDist 1`. -/
theorem kantorovichEDist_toRadonProbMeasure_eq_wassersteinEDist (μ ν : ProbabilityMeasure X) :
    RadonProbMeasure.kantorovichEDist (toRadonProbMeasure μ) (toRadonProbMeasure ν) =
      TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X) :=
  kantorovichEDist_eq_wassersteinEDist_aux _ (BorelSpace.measurable_eq (α := X))
    (let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
     (Prod.borelSpace (α := X) (β := X)).measurable_eq) μ ν

/-- `kantorovichEDist` is bounded above by `TauCeti.wassersteinEDist 2`. -/
theorem kantorovichEDist_toRadonProbMeasure_le_wassersteinEDist_two (μ ν : ProbabilityMeasure X) :
    RadonProbMeasure.kantorovichEDist (toRadonProbMeasure μ) (toRadonProbMeasure ν) ≤
      TauCeti.wassersteinEDist 2 (μ : Measure X) (ν : Measure X) :=
  (kantorovichEDist_toRadonProbMeasure_eq_wassersteinEDist μ ν).trans_le
    (TauCeti.wassersteinEDist_mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _)

/-- Along any `W₂`-geodesic segment `γ` in `TauCeti.WassersteinSpace 2 X`, `kantorovichEDist`
between `γ s` and `γ t` is bounded by `|s - t| * W₂(μ₀, μ₁)`. -/
theorem kantorovichEDist_isGeodesicSegment_le {γ : ℝ → TauCeti.WassersteinSpace 2 X}
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 X} (hγ : TauCeti.IsGeodesicSegment γ μ₀ μ₁)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    RadonProbMeasure.kantorovichEDist (toRadonProbMeasure (γ s : ProbabilityMeasure X))
        (toRadonProbMeasure (γ t : ProbabilityMeasure X)) ≤ ENNReal.ofReal |s - t| *
      TauCeti.wassersteinEDist 2 ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) := by
  refine (kantorovichEDist_toRadonProbMeasure_le_wassersteinEDist_two _ _).trans ?_
  rw [← TauCeti.WassersteinSpace.edist_def (γ s) (γ t), edist_dist, hγ.dist_eq s hs t ht,
    ENNReal.ofReal_mul (abs_nonneg _), ← edist_dist, TauCeti.WassersteinSpace.edist_def]

/-- **Radon Kantorovich geodesic bound under `CD(K, N)`.** For any `μ₀, μ₁ ∈ P_∞(M)`, `CD(K, N)`
yields an optimal coupling `q` and a `W₂`-geodesic `γ` satisfying both the Rényi distortion bound
and the Kantorovich transport bound along `γ`. -/
theorem radonKantorovich_geodesic_bound_of_curvatureDimension {M : TauCeti.MetricMeasureSpace X}
    {K N : ℝ} (hCD : M.CurvatureDimension K N) {μ₀ μ₁ : TauCeti.WassersteinSpace 2 X}
    (hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hb₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support)
    (hb₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support) :
    ∃ q : Measure (X × X),
      TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) q
        ((μ₀ : ProbabilityMeasure X) : Measure X) ((μ₁ : ProbabilityMeasure X) : Measure X) ∧
      ∃ γ : ℝ → TauCeti.WassersteinSpace 2 X, TauCeti.IsGeodesicSegment γ μ₀ μ₁ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ((γ t : ProbabilityMeasure X) : Measure X) ≪ M.reference ∧
          Bornology.IsBounded ((γ t : ProbabilityMeasure X) : Measure X).support ∧
          ∀ N' ≥ N, TauCeti.renyiEntropy N' M.reference ((γ t : ProbabilityMeasure X) :
            Measure X) ≤ -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (dist z.1 z.2) *
                ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
              TauCeti.distortionTau K N' t (dist z.1 z.2) *
                ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q :
                  ℝ≥0∞) : EReal)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          RadonProbMeasure.kantorovichEDist (toRadonProbMeasure (γ s : ProbabilityMeasure X))
              (toRadonProbMeasure (γ t : ProbabilityMeasure X)) ≤ ENNReal.ofReal |s - t| *
            TauCeti.wassersteinEDist 2 ((μ₀ : ProbabilityMeasure X) : Measure X)
              ((μ₁ : ProbabilityMeasure X) : Measure X)) := by
  obtain ⟨q, hq, γ, hγ, hall⟩ :=
    (TauCeti.MetricMeasureSpace.curvatureDimension_iff.mp hCD) hac₀ hac₁ hb₀ hb₁
  exact ⟨q, hq, γ, hγ, hall, fun s hs t ht ↦ kantorovichEDist_isGeodesicSegment_le hγ hs ht⟩

open scoped Real in
/-- **Bonnet–Myers Kantorovich bound along `CD(K, N)` geodesics** (`K > 0`, `N ≥ 1`). -/
theorem radonKantorovich_geodesic_bonnetMyers_bound_of_curvatureDimension
    {M : TauCeti.MetricMeasureSpace X} {K N : ℝ} (hCD : M.CurvatureDimension K N)
    (hK : 0 < K) (hN : 1 ≤ N) {μ₀ μ₁ : TauCeti.WassersteinSpace 2 X}
    (hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference)
    (hb₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support)
    (hb₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support) :
    ∃ γ : ℝ → TauCeti.WassersteinSpace 2 X, TauCeti.IsGeodesicSegment γ μ₀ μ₁ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        RadonProbMeasure.kantorovichEDist (toRadonProbMeasure (γ s : ProbabilityMeasure X))
            (toRadonProbMeasure (γ t : ProbabilityMeasure X)) ≤
          ENNReal.ofReal (|s - t| * (Real.pi * √((N - 1) / K))) := by
  obtain ⟨_, _, γ, hγ, _, hgeo⟩ :=
    radonKantorovich_geodesic_bound_of_curvatureDimension hCD hac₀ hac₁ hb₀ hb₁
  refine ⟨γ, hγ, fun s hs t ht ↦ (hgeo s hs t ht).trans ?_⟩
  rw [ENNReal.ofReal_mul (abs_nonneg _)]; gcongr
  let coup :=
    ((μ₀ : ProbabilityMeasure X) : Measure X).prod ((μ₁ : ProbabilityMeasure X) : Measure X)
  have hcoup : TauCeti.IsCoupling coup ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) := ⟨Measure.fst_prod, Measure.snd_prod⟩
  refine (TauCeti.wassersteinEDist_le hcoup 2).trans ?_
  simpa [Measure.prod_apply MeasurableSet.univ] using eLpNorm_le_of_ae_eNorm_bound (μ := coup)
    (p := 2) continuous_edist.aestronglyMeasurable <| by
      filter_upwards [hcoup.measurePreserving_fst.quasiMeasurePreserving.ae (mem_ae_iff.mpr
          (hac₀ M.measure_compl_support)), hcoup.measurePreserving_snd.quasiMeasurePreserving.ae
          (mem_ae_iff.mpr (hac₁ M.measure_compl_support))] with z hz0 hz1
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hCD.dist_le hK hN hz0 hz1)

end PolishBounds

section GeneralMetricTransport

/-- **Dirac isometry on arbitrary metric spaces:**
`kantorovichDist (dirac x) (dirac y) = dist x y`. -/
theorem radonKantorovich_diracIsometry_eq_dist {X : Type*} [MetricSpace X] (x y : X) :
    RadonProbMeasure.kantorovichDist (RadonProbMeasure.dirac x) (RadonProbMeasure.dirac y) =
      dist x y := by
  rw [RadonProbMeasure.kantorovichDist_def, RadonProbMeasure.kantorovichEDist_dirac_dirac,
    edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- On a 1-bounded metric space, `diracNonExpansive` preserves `dist` identically. -/
theorem radonKantorovich_diracNonExpansive_dist_eq {X : Type*} [MetricSpace X]
    [Metric.IsOneBoundedMetric X] (x y : X) :
    dist (RadonProbMeasure.diracNonExpansive x) (RadonProbMeasure.diracNonExpansive y) =
      dist x y := by
  rw [RadonProbMeasure.diracNonExpansive_apply, RadonProbMeasure.diracNonExpansive_apply,
    RadonProbMeasure.dist_dirac_dirac]

/-- On a 1-bounded metric space, `diracNonExpansive` is an `Isometry`. -/
theorem radonKantorovich_isometry_diracNonExpansive {X : Type*} [MetricSpace X]
    [Metric.IsOneBoundedMetric X] : Isometry
      (RadonProbMeasure.diracNonExpansive : Metric.NonExpansiveMap X (RadonProbMeasure X)) :=
  Isometry.of_dist_eq radonKantorovich_diracNonExpansive_dist_eq

/-- **Lipschitz pushforward contraction** for `kantorovichEDist` on arbitrary metric spaces. -/
theorem radonKantorovich_lipschitzPushforward_bound {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {L : ℝ≥0} (f : X → Y) (hf : LipschitzWith L f) (μ ν : RadonProbMeasure X) :
    RadonProbMeasure.kantorovichEDist (μ.map f hf.continuous) (ν.map f hf.continuous) ≤
      (L : ℝ≥0∞) * RadonProbMeasure.kantorovichEDist μ ν := by
  let _ : MeasurableSpace (X × X) := borel (X × X); have : BorelSpace (X × X) := ⟨rfl⟩
  let _ : MeasurableSpace (Y × Y) := borel (Y × Y); have : BorelSpace (Y × Y) := ⟨rfl⟩
  have hω (ω : RadonCoupling μ ν) :
      RadonProbMeasure.kantorovichEDist (μ.map f hf.continuous) (ν.map f hf.continuous) ≤
        (L : ℝ≥0∞) * ∫⁻ p : X × X, edist p.1 p.2 ∂ω.toRadon.toMeasure := by
    refine (RadonProbMeasure.kantorovichEDist_le_lintegral (ω.map f hf.continuous)).trans ?_
    rw [RadonCoupling.toRadon_map, RadonProbMeasure.toMeasure_map]
    change ∫⁻ p : Y × Y, edist p.1 p.2 ∂(Measure.map (Prod.map f f) ω.toRadon.toMeasure) ≤ _
    rw [MeasureTheory.lintegral_map continuous_edist.measurable
        (hf.continuous.prodMap hf.continuous).measurable,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_mono fun p ↦ hf.edist_le_mul p.1 p.2
  by_cases hL0 : L = 0
  · subst hL0; simpa using hω (RadonCoupling.prod μ ν)
  · have hLne : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hL0
    have hinv := RadonProbMeasure.le_kantorovichEDist fun ω ↦
      (ENNReal.inv_mul_le_iff hLne ENNReal.coe_ne_top).mpr (hω ω)
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel hLne ENNReal.coe_ne_top, one_mul] using
      mul_le_mul_right hinv (L : ℝ≥0∞)

/-- Finite-distance Lipschitz pushforward bound for `kantorovichDist`. -/
theorem radonKantorovich_kantorovichDist_lipschitzPushforward_le {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {L : ℝ≥0} (f : X → Y) (hf : LipschitzWith L f) {μ ν : RadonProbMeasure X}
    (hfin : RadonProbMeasure.kantorovichEDist μ ν ≠ ⊤) :
    RadonProbMeasure.kantorovichDist (μ.map f hf.continuous) (ν.map f hf.continuous) ≤
      (L : ℝ) * RadonProbMeasure.kantorovichDist μ ν := by
  rw [RadonProbMeasure.kantorovichDist_def, RadonProbMeasure.kantorovichDist_def,
    ← ENNReal.coe_toReal L, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)
    (radonKantorovich_lipschitzPushforward_bound f hf μ ν)

/-- Functoriality of `RadonProbMeasure.mapNonExpansive` on identity maps. -/
theorem radonKantorovich_mapNonExpansive_id {X : Type*} [MetricSpace X]
    [Metric.IsOneBoundedMetric X] :
    RadonProbMeasure.mapNonExpansive (Metric.NonExpansiveMap.id X) =
      Metric.NonExpansiveMap.id (RadonProbMeasure X) :=
  Metric.NonExpansiveMap.ext fun μ ↦
    (RadonProbMeasure.mapNonExpansive_apply _ μ).trans (RadonProbMeasure.map_id μ)

/-- Functoriality of `RadonProbMeasure.mapNonExpansive` under composition. -/
theorem radonKantorovich_mapNonExpansive_comp {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
    [MetricSpace Z] [Metric.IsOneBoundedMetric X] [Metric.IsOneBoundedMetric Y]
    [Metric.IsOneBoundedMetric Z] (g : Metric.NonExpansiveMap Y Z)
    (f : Metric.NonExpansiveMap X Y) :
    RadonProbMeasure.mapNonExpansive (g.comp f) =
      (RadonProbMeasure.mapNonExpansive g).comp (RadonProbMeasure.mapNonExpansive f) :=
  Metric.NonExpansiveMap.ext fun μ ↦ by
    simp only [RadonProbMeasure.mapNonExpansive_apply, Metric.NonExpansiveMap.comp_apply]
    rw [RadonProbMeasure.map_comp]; rfl

private theorem measurePreservingIsometry_pushforward_aux {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [SecondCountableTopology Y]
    (f : X → Y) (hf_iso : Isometry f) (μ ν : RadonProbMeasure X) :
    RadonProbMeasure.kantorovichEDist (μ.map f hf_iso.continuous) (ν.map f hf_iso.continuous) =
      RadonProbMeasure.kantorovichEDist μ ν := by
  refine le_antisymm
    (by simpa using radonKantorovich_lipschitzPushforward_bound f hf_iso.lipschitzWith μ ν) ?_
  let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩
  have : PolishSpace X := inferInstance; have : PolishSpace (X × X) := inferInstance
  have hf_emb := hf_iso.isClosedEmbedding.measurableEmbedding
  let mX2 := @Prod.instMeasurableSpace X X (borel X) (borel X)
  let mY2 := @Prod.instMeasurableSpace Y Y (borel Y) (borel Y)
  have hf2_emb : @MeasurableEmbedding (X × X) (Y × Y) mX2 mY2 (Prod.map f f) :=
    hf_emb.prodMap hf_emb
  have hprodX : mX2 = borel (X × X) := (Prod.borelSpace (α := X) (β := X)).measurable_eq
  have hprodY : mY2 = borel (Y × Y) := (Prod.borelSpace (α := Y) (β := Y)).measurable_eq
  refine RadonProbMeasure.le_kantorovichEDist fun ω ↦ ?_
  have hωp : IsProbabilityMeasure ω.toRadon.toMeasure := ω.toRadon.isProbabilityMeasure
  have hfst_ω : @Measure.map (Y × Y) Y mY2 (borel Y) Prod.fst
      (hprodY.symm ▸ ω.toRadon.toMeasure) = Measure.map f μ.toMeasure := by
    rw [cast_ms_map hprodY.symm ω.toRadon.toMeasure, ω.fst_eq, RadonProbMeasure.toMeasure_map]
  have hsnd_ω : @Measure.map (Y × Y) Y mY2 (borel Y) Prod.snd
      (hprodY.symm ▸ ω.toRadon.toMeasure) = Measure.map f ν.toMeasure := by
    rw [cast_ms_map hprodY.symm ω.toRadon.toMeasure, ω.snd_eq, RadonProbMeasure.toMeasure_map]
  let π := @Measure.comap (X × X) (Y × Y) mX2 mY2 (Prod.map f f)
    (hprodY.symm ▸ ω.toRadon.toMeasure)
  have hπ_map : @Measure.map (X × X) (Y × Y) mX2 mY2 (Prod.map f f) π =
      (hprodY.symm ▸ ω.toRadon.toMeasure) := by
    rw [hf2_emb.map_comap, Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr (measure_prodMap_range_compl_eq_zero hf_emb hfst_ω hsnd_ω))]
  have : @IsProbabilityMeasure (X × X) mX2 π :=
    (Measure.isProbabilityMeasure_map_iff hf2_emb.measurable.aemeasurable).mp
      (hπ_map.symm ▸ cast_ms_isProb hprodY.symm ω.toRadon.toMeasure)
  have hmarg {pX : X × X → X} {pY : Y × Y → Y} (hpX : Measurable pX) (hpY : Measurable pY)
      (hcomm : f ∘ pX = pY ∘ Prod.map f f) {ξ : Measure X}
      (hω : @Measure.map (Y × Y) Y mY2 (borel Y) pY (hprodY.symm ▸ ω.toRadon.toMeasure) =
        Measure.map f ξ) : Measure.map pX π = ξ := hf_emb.map_injective <| by
    rw [Measure.map_map hf_emb.measurable hpX, hcomm, ← Measure.map_map hpY hf2_emb.measurable,
      hπ_map, hω]
  refine (RadonProbMeasure.kantorovichEDist_le_lintegral
    { toRadon := ⟨hprodX ▸ π, cast_ms_isProb hprodX π, cast_ms_innerReg hprodX π⟩
      fst_eq := (cast_ms_map hprodX π).trans (hmarg measurable_fst measurable_fst rfl hfst_ω)
      snd_eq := (cast_ms_map hprodX π).trans
        (hmarg measurable_snd measurable_snd rfl hsnd_ω) }).trans_eq ?_
  rw [cast_ms_lintegral hprodX π _, ← cast_ms_lintegral hprodY.symm ω.toRadon.toMeasure _,
    ← hπ_map, @MeasureTheory.lintegral_map (X × X) (Y × Y) mX2 mY2 π
      (fun p : Y × Y ↦ edist p.1 p.2) (Prod.map f f)
      (cast_ms_measurable_edist (α := Y) rfl) hf2_emb.measurable]
  exact lintegral_congr fun p ↦ by simp [hf_iso.edist_eq]

/-- Pushing forward Radon measures along a `MeasurePreservingIsometry` preserves
`kantorovichEDist`. -/
theorem radonKantorovich_measurePreservingIsometry_pushforward {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {M : TauCeti.MetricMeasureSpace X} {N : TauCeti.MetricMeasureSpace Y}
    (f : TauCeti.MeasurePreservingIsometry M N) (μ ν : RadonProbMeasure X) :
    RadonProbMeasure.kantorovichEDist (μ.map f f.isometry.continuous)
        (ν.map f f.isometry.continuous) = RadonProbMeasure.kantorovichEDist μ ν :=
  measurePreservingIsometry_pushforward_aux f f.isometry μ ν

end GeneralMetricTransport

end RadonKantorovichBridge

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Euclidean real line `ℝ` equipped with Lebesgue measure `MeasureTheory.volume` as a
`TauCeti.MetricMeasureSpace`. -/
noncomputable def realVolumeMetricMeasure : TauCeti.MetricMeasureSpace ℝ where
  reference := MeasureTheory.volume
  finite_bounded _ hs := let ⟨r, hr⟩ := hs.subset_closedBall 0
    (measure_mono hr).trans_lt (isCompact_closedBall 0 r).measure_lt_top

@[simp, grind =]
theorem reference_realVolumeMetricMeasure :
    realVolumeMetricMeasure.reference = (MeasureTheory.volume : Measure ℝ) := by rfl

/-- Lebesgue measure on `ℝ` has full support. -/
theorem realVolumeMetricMeasure_support : realVolumeMetricMeasure.support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, reference_realVolumeMetricMeasure,
    Measure.support_eq_univ]

/-- **Non-vacuity witness for `CD(0, ∞)`:** `(ℝ, volume)` satisfies `CD(0, ∞)`. -/
theorem realVolumeMetricMeasure_curvatureDimensionInfinity_zero :
    realVolumeMetricMeasure.CurvatureDimensionInfinity 0 := by
  refine ⟨realVolumeMetricMeasure_support, fun μ₀ μ₁ h₀ _ ↦ ?_⟩
  have hphi {s : ℝ} (hs : 0 < s) : s ^ Module.finrank ℝ ℝ *
      ((s ^ Module.finrank ℝ ℝ)⁻¹ * Real.log (s ^ Module.finrank ℝ ℝ)⁻¹) = -Real.log s := by
    simp [Module.finrank_self, Real.log_inv]; field_simp [hs.ne']
  have hm : Integrable (fun x : ℝ ↦ Real.exp (-(1 * dist x 0 ^ (2 : ℝ≥0∞).toReal))) volume := by
    simpa [Real.dist_eq, sq_abs] using integrable_exp_neg_mul_sq zero_lt_one
  have hb₀ := TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot hm μ₀
  have hb₁ := TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot hm μ₁
  rw [TauCeti.boltzmannEntropy_def] at hb₀ hb₁
  exact (TauCeti.WassersteinSpace.exists_isGeodesicSegment_convexAlong_internalEnergy volume
    (U := fun r : ℝ ↦ r * Real.log r) (by simp)
    ((strictConcaveOn_log_Ioi.concaveOn.neg).congr fun s hs ↦ (hphi hs).symm)
    (fun _ hx _ _ hxy ↦ by simp only; rw [hphi hx, hphi (hx.trans_le hxy)]; gcongr)
    (by_contra fun hn ↦ h₀ (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hn)) hb₀ hb₁).imp
    fun γ ⟨hγ, hc⟩ ↦ ⟨hγ, by
      simpa only [TauCeti.boltzmannEntropy_def, reference_realVolumeMetricMeasure] using hc⟩

/-- **Non-vacuity witness for `CD(0, 1)`:** `(ℝ, volume)` satisfies `CurvatureDimension 0 1`. -/
theorem realVolumeMetricMeasure_curvatureDimension_zero_one :
    realVolumeMetricMeasure.CurvatureDimension 0 1 := by
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]; intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  rw [reference_realVolumeMetricMeasure] at hac₀ hac₁
  let m₀ : Measure ℝ := (μ₀ : ProbabilityMeasure ℝ); let m₁ : Measure ℝ := μ₁
  obtain ⟨u, hconv, -, hbot, hdiff, hT, hiff, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient hac₀
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ₀ μ₁)
  let G := gradient fun x : ℝ ↦ (u x).toReal; let q := TauCeti.graphPlan G m₀
  have hopt := TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two ((hiff q).2 rfl)
  obtain ⟨hq_coup, hq_eLp⟩ := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top).1 hopt
  obtain ⟨γ, hγ, hγ_law⟩ :=
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul hq_coup hq_eLp
  have hμD := hdiff.mono fun _ hx ↦ mem_interior_iff_mem_nhds.2 hx.1
  have hν : m₁ = m₀.map G := hT.toHasLaw.map_eq.symm
  have hγ_map t (ht : t ∈ Icc (0 : ℝ) 1) : ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) =
      m₀.map fun x ↦ (1 - t) • x + t • G x := by
    rw [hγ_law t ht]; dsimp only [q]; rw [TauCeti.graphPlan_def, Measure.map_map (by fun_prop)
      (measurable_id'.prodMk (TauCeti.measurable_gradient _))]; rfl
  obtain ⟨R₀, hR₀⟩ := hb₀.subset_closedBall 0; obtain ⟨R₁, hR₁⟩ := hb₁.subset_closedBall 0
  refine ⟨q, hopt, γ, hγ, fun t ht ↦ ⟨?_, ?_, fun N' hN' ↦ ?_⟩⟩
  · rcases ht.2.eq_or_lt with rfl | ht1
    · exact hγ.target ▸ hac₁
    · exact (hγ_map t ht).symm ▸ TauCeti.map_smul_add_smul_gradient_absolutelyContinuous
        volume hconv hbot hac₀ hμD ht.1 ht1
  · refine Metric.isBounded_closedBall.subset (Measure.support_subset_of_isClosed
        (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := max R₀ R₁)) ?_)
    rw [hγ_law t ht, mem_ae_iff, Measure.map_apply (by fun_prop)
      (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := max R₀ R₁)).measurableSet.compl,
      Set.preimage_compl]; refine mem_ae_iff.mp ?_
    filter_upwards [hq_coup.measurePreserving_fst.quasiMeasurePreserving.ae (Eventually.mono
        Measure.support_mem_ae fun _ hx ↦ Metric.closedBall_subset_closedBall (le_max_left _ _)
          (hR₀ hx)), hq_coup.measurePreserving_snd.quasiMeasurePreserving.ae (Eventually.mono
        Measure.support_mem_ae fun _ hx ↦ Metric.closedBall_subset_closedBall (le_max_right _ _)
          (hR₁ hx))] with z hz0 hz1
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hz0 hz1 ⊢
    nlinarith [(norm_add_le ((1 - t) • z.1) (t • z.2)).trans (add_le_add (by rw [norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]) (by rw [norm_smul, Real.norm_of_nonneg ht.1])),
      mul_le_mul_of_nonneg_left hz0 (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left hz1 ht.1]
  · have hbot' (μ : ProbabilityMeasure ℝ) (hb : Bornology.IsBounded (μ : Measure ℝ).support) :
        TauCeti.renyiEntropy N' volume (μ : Measure ℝ) ≠ ⊥ :=
      TauCeti.renyiEntropy_ne_bot_of_measure_compl_eq_zero hN' Measure.measure_compl_support
        (realVolumeMetricMeasure.finite_bounded _ hb).ne
    have hcr := TauCeti.internalEnergy_map_smul_add_smul_gradient_le volume
      (U := fun r ↦ -(r * r ^ (-N'⁻¹))) (by simp)
      (TauCeti.convexOn_pow_mul_neg_mul_rpow_neg (by simpa [Module.finrank_self] using hN'))
      (TauCeti.antitoneOn_pow_mul_neg_mul_rpow_neg (zero_le_one.trans hN')) hconv hbot hac₀ hμD
      (by rw [← TauCeti.renyiEntropy_def]; exact hbot' μ₀ hb₀)
      (by rw [← TauCeti.renyiEntropy_def, ← hν]; exact hbot' μ₁ hb₁) ht
    rw [← hγ_map t ht, ← TauCeti.renyiEntropy_def, ← TauCeti.renyiEntropy_def, ← hν,
      ← TauCeti.renyiEntropy_def] at hcr; refine hcr.trans_eq ?_
    have hf (μ : Measure ℝ) : Measurable fun x ↦ μ.rnDeriv volume x ^ (-N'⁻¹) :=
      (Measure.measurable_rnDeriv _ _).pow_const _
    have hm₀ : Measurable fun z : ℝ × ℝ ↦
        ENNReal.ofReal (1 - t) * m₀.rnDeriv volume z.1 ^ (-N'⁻¹) :=
      ((hf m₀).comp measurable_fst).const_mul _
    have hf₀ : Measurable fun z : ℝ × ℝ ↦ m₀.rnDeriv volume z.1 ^ (-N'⁻¹) :=
      (hf m₀).comp measurable_fst
    have hf₁ : Measurable fun z : ℝ × ℝ ↦ m₁.rnDeriv volume z.2 ^ (-N'⁻¹) :=
      (hf m₁).comp measurable_snd
    have hev (μ : Measure ℝ) (p : ℝ × ℝ → ℝ) (hp : Measure.map p q = μ) (hmp : Measurable p) :
        ∫⁻ z, μ.rnDeriv volume (p z) ^ (-N'⁻¹) ∂q = ∫⁻ x, μ.rnDeriv volume x ^ (-N'⁻¹) ∂μ :=
      (hp ▸ lintegral_map (hf μ) hmp).symm
    have hint : ∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
          m₀.rnDeriv volume z.1 ^ (-N'⁻¹) + TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
          m₁.rnDeriv volume z.2 ^ (-N'⁻¹)) ∂q = ENNReal.ofReal (1 - t) *
        ∫⁻ x, m₀.rnDeriv volume x ^ (-N'⁻¹) ∂m₀ +
          ENNReal.ofReal t * ∫⁻ x, m₁.rnDeriv volume x ^ (-N'⁻¹) ∂m₁ := by
      simp only [TauCeti.distortionTau_zero_left]
      rw [lintegral_add_left hm₀ _, lintegral_const_mul _ hf₀, lintegral_const_mul _ hf₁,
        hev m₀ Prod.fst hq_coup.measurePreserving_fst.map_eq measurable_fst,
        hev m₁ Prod.snd hq_coup.measurePreserving_snd.map_eq measurable_snd]
    rw [reference_realVolumeMetricMeasure, hint,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg (zero_lt_one.trans_le hN') hac₀,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg (zero_lt_one.trans_le hN') hac₁]
    exact (EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1 _ _).symm

/-- **Non-vacuity witness for `CD*(0, 1)`:** `(ℝ, volume)` satisfies `CD*(0, 1)`. -/
theorem realVolumeMetricMeasure_reducedCurvatureDimension_zero_one :
    realVolumeMetricMeasure.ReducedCurvatureDimension 0 1 :=
  curvatureDimension_implies_reducedCD realVolumeMetricMeasure_curvatureDimension_zero_one
    realVolumeMetricMeasure_support le_rfl

/- Scaled non-vacuity witness: `(ℝ, 2 • volume)` satisfies `CD(0, 1)` and `CD*(0, 1)`. -/
private theorem realVolumeMetricMeasure_scaleReference_two_witness :
    (scaleReference realVolumeMetricMeasure 2 (by norm_num)).CurvatureDimension 0 1 ∧
      (scaleReference realVolumeMetricMeasure 2 (by norm_num)).ReducedCurvatureDimension 0 1 :=
  ⟨(curvatureDimension_scaleInvariant_reference realVolumeMetricMeasure (by norm_num) (by norm_num)
      0 1).mp realVolumeMetricMeasure_curvatureDimension_zero_one,
    (reducedCurvatureDimension_scaleInvariant_reference realVolumeMetricMeasure (by norm_num)
      (by norm_num) 0 1).mp realVolumeMetricMeasure_reducedCurvatureDimension_zero_one⟩

/-- **Sharpness witness:** `ofFinite (0 : Measure ℝ)` satisfies `CD(0, 1)` vacuously yet fails
`CD*(0, 1)`, showing `M.support = Set.univ` is essential. -/
theorem not_curvatureDimension_implies_reducedCD_without_support :
    ∃ M : TauCeti.MetricMeasureSpace ℝ,
      M.CurvatureDimension 0 1 ∧ ¬ M.ReducedCurvatureDimension 0 1 := by
  refine ⟨TauCeti.MetricMeasureSpace.ofFinite (0 : Measure ℝ), ?_, fun h ↦ ?_⟩
  · rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]; intro μ₀ _ h0
    exact absurd (Measure.absolutelyContinuous_zero_iff.mp
      (TauCeti.MetricMeasureSpace.reference_ofFinite (0 : Measure ℝ) ▸ h0))
      (IsProbabilityMeasure.ne_zero _)
  · have hs := (TauCeti.MetricMeasureSpace.reducedCurvatureDimension_iff.mp h).support_eq_univ
    rw [TauCeti.MetricMeasureSpace.support_def, TauCeti.MetricMeasureSpace.reference_ofFinite,
      Measure.support_zero] at hs; exact (hs ▸ Set.mem_univ (0 : ℝ) : (0 : ℝ) ∈ (∅ : Set ℝ))

/- Non-degenerate Radon witness: distinct Diracs on `BoundedDiscrete Bool` are at distance `1`,
preserved by `diracNonExpansive` and `Bool.not`. -/
private theorem boundedDiscreteBool_radon_witness :
    RadonProbMeasure.kantorovichDist (RadonProbMeasure.dirac (⟨true⟩ : Metric.BoundedDiscrete Bool))
        (RadonProbMeasure.dirac ⟨false⟩) = 1 ∧
      dist (RadonProbMeasure.diracNonExpansive (⟨true⟩ : Metric.BoundedDiscrete Bool))
        (RadonProbMeasure.diracNonExpansive ⟨false⟩) = 1 ∧
      dist (RadonProbMeasure.mapNonExpansive (Metric.BoundedDiscrete.nonExpansiveMap fun b : Bool ↦
          (⟨!b⟩ : Metric.BoundedDiscrete Bool)) (RadonProbMeasure.dirac ⟨true⟩))
        (RadonProbMeasure.mapNonExpansive (Metric.BoundedDiscrete.nonExpansiveMap fun b : Bool ↦
          (⟨!b⟩ : Metric.BoundedDiscrete Bool)) (RadonProbMeasure.dirac ⟨false⟩)) = 1 := by
  have hne : (⟨true⟩ : Metric.BoundedDiscrete Bool) ≠ ⟨false⟩ := by rintro ⟨⟩
  exact ⟨by rw [radonKantorovich_diracIsometry_eq_dist, Metric.BoundedDiscrete.dist_of_ne hne],
    by rw [radonKantorovich_diracNonExpansive_dist_eq, Metric.BoundedDiscrete.dist_of_ne hne],
    by simp [RadonProbMeasure.dist_dirac_dirac, Metric.BoundedDiscrete.dist_of_ne]⟩

end Witnesses

end PaperLib.MeasureTheory.OptimalTransport.MetricMeasureRadonOTInterop
