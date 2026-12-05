/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.MeasureConvolutionAlgebra
public import PaperLib.Analysis.Fourier.WienerAlgebra
public import PaperLib.MeasureTheory.Measure.RadonDecomposition
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.IntegralConvolution
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Three-Part Lebesgue Decomposition, Subalgebras, and Singularity Preservation

Develops the three-part Lebesgue decomposition (`discretePart`, `acPart`,
`singularContinuousPart`) on finite complex Borel measures with exact variation additivity under
mutual singularity (`VectorMeasure.variation_add_of_mutuallySingular_variation`), characterizes
purely atomic, diffuse, absolutely continuous, and singular continuous complex measures on `ℝ`,
constructs the isometric discrete `AddLpOneAlgebra` embedding and the closed `L¹(ℝ)` ideal
`ConvMeasureAlgebra.absContIdeal` with the Riemann–Lebesgue lemma on `acPart`, and proves
preservation of singular continuity under convolution with purely atomic measures.

## Main declarations

* `MeasureTheory.VectorMeasure.variation_add_of_mutuallySingular_variation`,
  `MeasureTheory.VectorMeasure.variation_real_univ_add_of_mutuallySingular_variation`.
* `MeasureTheory.ComplexMeasure.discretePart`, `MeasureTheory.ComplexMeasure.acPart`,
  `MeasureTheory.ComplexMeasure.singularContinuousPart`,
  `MeasureTheory.ComplexMeasure.discretePart_add_acPart_add_singularContinuousPart`,
  `MeasureTheory.ComplexMeasure.variation_add_three_parts`.
* `MeasureTheory.IsPurelyAtomicComplexMeasure`, `MeasureTheory.IsDiffuseComplexMeasure`,
  `MeasureTheory.IsAbsContComplexMeasure`, `MeasureTheory.IsSingularContinuousComplexMeasure`,
  `MeasureTheory.isDiffuseComplexMeasure_iff_nullSingletonClass_variation`,
  `MeasureTheory.absolutelyContinuous_ennreal_iff_variation_ac`,
  `MeasureTheory.isAbsContComplexMeasure_iff_variation_ac`,
  `MeasureTheory.mutuallySingular_ennreal_iff_variation_mutuallySingular`,
  `MeasureTheory.discretePart_isPurelyAtomic`, `MeasureTheory.acPart_isAbsCont`,
  `MeasureTheory.singularContinuousPart_isSingularContinuous`.
* `MeasureTheory.ConvMeasureAlgebra.discreteToConvMeasureAlgebra`,
  `MeasureTheory.ConvMeasureAlgebra.lpToConvMeasureAlgebra`,
  `MeasureTheory.ConvMeasureAlgebra.ofIntegrable`,
  `MeasureTheory.ConvMeasureAlgebra.absContIdeal`,
  `MeasureTheory.ConvMeasureAlgebra.isClosed_absContIdeal`,
  `MeasureTheory.tendsto_fourierStieltjesReal_withDensityᵥ_cocompact`,
  `MeasureTheory.tendsto_fourierStieltjesReal_acPart_cocompact`,
  `MeasureTheory.isDiffuseComplexMeasure_conv_left`,
  `MeasureTheory.isSingularContinuousComplexMeasure_conv_purelyAtomic`.
-/

public section

noncomputable section

open Complex Filter Set TopologicalSpace Topology DiscreteConvolution
open scoped MeasureTheory ENNReal NNReal Topology ComplexConjugate

namespace MeasureTheory

private lemma complexMeasure_eq_iff {X : Type*} [MeasurableSpace X]
    {μ ν : ComplexMeasure X} : μ = ν ↔ μ.re = ν.re ∧ μ.im = ν.im :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by
    rw [← μ.toComplexMeasure_to_signedMeasure, ← ν.toComplexMeasure_to_signedMeasure, h1, h2]⟩

/-! ### 1. Variation additivity under mutual singularity -/

section VariationAdditivity
namespace VectorMeasure
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- **Exact variation additivity under mutually singular variations**: if `μ.variation ⟂ₘ
σ.variation`, then `(μ + σ).variation = μ.variation + σ.variation`. -/
theorem variation_add_of_mutuallySingular_variation {μ σ : VectorMeasure X E}
    (h : μ.variation ⟂ₘ σ.variation) : (μ + σ).variation = μ.variation + σ.variation := by
  obtain ⟨S, hSm, hμS, hσSc⟩ := h
  have hrest {ν : VectorMeasure X E} {T : Set X} (hTm : MeasurableSet T)
      (h0 : ν.variation T = 0) : ν.restrict T = 0 := VectorMeasure.ext fun A hA ↦ by
    rw [VectorMeasure.restrict_apply ν hTm hA, zero_apply, ← eNorm_eq_zero]
    exact le_antisymm ((VectorMeasure.eNorm_measure_le_variation ν _).trans
      ((measure_mono Set.inter_subset_right).trans h0.le)) bot_le
  have hadd_rest (T : Set X) (hTm : MeasurableSet T) :
      (μ + σ).restrict T = μ.restrict T + σ.restrict T :=
    VectorMeasure.ext fun A hA ↦ by simp [VectorMeasure.restrict_apply, hTm, hA]
  ext A hA
  have hpart (ρ : Measure X) : ρ A = ρ.restrict S A + ρ.restrict Sᶜ A := by
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, ← measure_union
      (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
      (hA.inter hSm.compl), Set.inter_union_compl A S]
  rw [hpart (μ + σ).variation, ← variation_restrict hSm, ← variation_restrict hSm.compl,
    hadd_rest S hSm, hadd_rest Sᶜ hSm.compl, hrest hSm hμS, hrest hSm.compl hσSc,
    zero_add, add_zero, variation_restrict hSm, variation_restrict hSm.compl, add_apply]
  have hσ_var : σ.variation.restrict S A = σ.variation A := by
    conv_rhs => rw [hpart σ.variation]
    simp only [Measure.restrict_apply hA, measure_mono_null Set.inter_subset_right hσSc, add_zero]
  have hμ_var : μ.variation.restrict Sᶜ A = μ.variation A := by
    conv_rhs => rw [hpart μ.variation]
    simp only [Measure.restrict_apply hA, measure_mono_null Set.inter_subset_right hμS, zero_add]
  rw [hσ_var, hμ_var, add_comm]

/-- Total variation on `Set.univ` adds over mutually singular finite vector measures. -/
theorem variation_real_univ_add_of_mutuallySingular_variation {μ σ : VectorMeasure X E}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure σ.variation] (h : μ.variation ⟂ₘ σ.variation) :
    (μ + σ).variation.real Set.univ = μ.variation.real Set.univ + σ.variation.real Set.univ := by
  rw [variation_add_of_mutuallySingular_variation h, measureReal_add_apply]
end VectorMeasure
end VariationAdditivity

/-! ### 2. Three-part Lebesgue decomposition on `ComplexMeasure` -/

section ThreePartDecomposition
namespace ComplexMeasure
variable {X : Type*} [MeasurableSpace X]

/-- Purely atomic part of a complex measure from `SignedMeasure.atomicPart` on `.re` and `.im`. -/
def discretePart (μ : ComplexMeasure X) : ComplexMeasure X :=
  SignedMeasure.toComplexMeasure μ.re.atomicPart μ.im.atomicPart

/-- Absolutely continuous part of a complex measure relative to `ν`. -/
def acPart (μ : ComplexMeasure X) (ν : Measure X) : ComplexMeasure X :=
  SignedMeasure.toComplexMeasure (μ.re.acPart ν) (μ.im.acPart ν)

/-- Singular continuous part of a complex measure relative to `ν`. -/
def singularContinuousPart (μ : ComplexMeasure X) (ν : Measure X) : ComplexMeasure X :=
  SignedMeasure.toComplexMeasure (μ.re.singularContinuousPart ν) (μ.im.singularContinuousPart ν)

theorem discretePart_def (μ : ComplexMeasure X) :
    μ.discretePart = SignedMeasure.toComplexMeasure μ.re.atomicPart μ.im.atomicPart := by
  rw [discretePart]

theorem acPart_def (μ : ComplexMeasure X) (ν : Measure X) :
    μ.acPart ν = SignedMeasure.toComplexMeasure (μ.re.acPart ν) (μ.im.acPart ν) := by
  rw [acPart]

theorem singularContinuousPart_def (μ : ComplexMeasure X) (ν : Measure X) :
    μ.singularContinuousPart ν = SignedMeasure.toComplexMeasure (μ.re.singularContinuousPart ν)
      (μ.im.singularContinuousPart ν) := by
  rw [singularContinuousPart]

lemma variation_toComplexMeasure_le (s t : SignedMeasure X) :
    (SignedMeasure.toComplexMeasure s t).variation ≤ s.totalVariation + t.totalVariation := by
  have hrec : SignedMeasure.toComplexMeasure s t =
      VectorMeasure.scalarMeasureOfReal s + Complex.I • VectorMeasure.scalarMeasureOfReal t :=
    VectorMeasure.ext fun u _ ↦ by simp [SignedMeasure.toComplexMeasure_apply, Complex.ext_iff]
  rw [hrec]; refine VectorMeasure.variation_add_le.trans ?_
  simp [VectorMeasure.variation_scalarMeasureOfReal, VectorMeasure.variation_smul,
    SignedMeasure.totalVariation_eq_variation]

/-- **Canonical three-part Lebesgue decomposition** of a complex measure. -/
theorem discretePart_add_acPart_add_singularContinuousPart [MeasurableSingletonClass X]
    (μ : ComplexMeasure X) (ν : Measure X) [SigmaFinite ν] [NullSingletonClass ν] :
    μ.discretePart + μ.acPart ν + μ.singularContinuousPart ν = μ := by
  refine complexMeasure_eq_iff.mpr ⟨?_, ?_⟩
  · simp only [map_add, discretePart_def, acPart_def, singularContinuousPart_def,
      SignedMeasure.re_toComplexMeasure]
    conv_rhs => rw [← SignedMeasure.acPart_add_singularContinuousPart_add_atomicPart μ.re ν]
    abel
  · simp only [map_add, discretePart_def, acPart_def, singularContinuousPart_def,
      SignedMeasure.im_toComplexMeasure]
    conv_rhs => rw [← SignedMeasure.acPart_add_singularContinuousPart_add_atomicPart μ.im ν]
    abel

lemma discretePart_variation_concentrates [MeasurableSingletonClass X] (μ : ComplexMeasure X) :
    ∃ S : Set X, S.Countable ∧ μ.discretePart.variation Sᶜ = 0 := by
  obtain ⟨S1, hS1c, hS1⟩ := SignedMeasure.isPurelyAtomicSignedMeasure_atomicPart μ.re
  obtain ⟨S2, hS2c, hS2⟩ := SignedMeasure.isPurelyAtomicSignedMeasure_atomicPart μ.im
  refine ⟨S1 ∪ S2, hS1c.union hS2c, nonpos_iff_eq_zero.mp ?_⟩
  have h1 : μ.re.atomicPart.totalVariation (S1 ∪ S2)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr Set.subset_union_left) hS1
  have h2 : μ.im.atomicPart.totalVariation (S1 ∪ S2)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr Set.subset_union_right) hS2
  exact ((variation_toComplexMeasure_le _ _) _).trans_eq (by rw [add_apply, h1, h2, add_zero])

lemma signed_ac_variation {σ : SignedMeasure X} {ν : Measure X}
    (h : σ ≪ᵥ ν.toENNRealVectorMeasure) : σ.variation ≪ ν := by
  rwa [SignedMeasure.absolutelyContinuous_ennreal_iff,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure,
    SignedMeasure.totalVariation_eq_variation] at h

lemma acPart_variation_ac (μ : ComplexMeasure X) (ν : Measure X) :
    (μ.acPart ν).variation ≪ ν :=
  (Measure.absolutelyContinuous_of_le (variation_toComplexMeasure_le _ _)).trans <| by
    simp only [SignedMeasure.totalVariation_eq_variation]
    exact (signed_ac_variation (SignedMeasure.acPart_absolutelyContinuous μ.re ν)).add_left
      (signed_ac_variation (SignedMeasure.acPart_absolutelyContinuous μ.im ν))

lemma singularContinuousPart_variation_ms (μ : ComplexMeasure X) (ν : Measure X) :
    (μ.singularContinuousPart ν).variation ⟂ₘ ν := by
  have hms (σ : SignedMeasure X) : (σ.singularContinuousPart ν).totalVariation ⟂ₘ ν := by
    have h := SignedMeasure.singularContinuousPart_mutuallySingular_nu σ ν
    rwa [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at h
  exact ((hms μ.re).add_left (hms μ.im)).mono (variation_toComplexMeasure_le _ _) le_rfl

lemma singularContinuousPart_variation_nullSingleton [MeasurableSingletonClass X]
    (μ : ComplexMeasure X) (ν : Measure X) :
    NullSingletonClass (μ.singularContinuousPart ν).variation := by
  refine ⟨fun x ↦ nonpos_iff_eq_zero.mp ?_⟩
  have hd (σ : SignedMeasure X) : (σ.singularContinuousPart ν).totalVariation {x} = 0 :=
    ((isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation _).mp
      (SignedMeasure.isDiffuseSignedMeasure_diffusePart (σ.singularPart ν))).measure_singleton x
  exact ((variation_toComplexMeasure_le (μ.re.singularContinuousPart ν)
    (μ.im.singularContinuousPart ν)) {x}).trans_eq (by rw [add_apply, hd μ.re, hd μ.im, add_zero])

/-- Variation of `discretePart` is mutually singular with variation of `acPart`. -/
theorem discretePart_variation_mutuallySingular_acPart [MeasurableSingletonClass X]
    (μ : ComplexMeasure X) (ν : Measure X) [NullSingletonClass ν] :
    μ.discretePart.variation ⟂ₘ (μ.acPart ν).variation := by
  obtain ⟨S, hSc, hS⟩ := discretePart_variation_concentrates μ
  exact ⟨Sᶜ, hSc.measurableSet.compl, hS,
    acPart_variation_ac μ ν (by simpa using hSc.measure_zero ν)⟩

/-- Variation of `discretePart` is mutually singular with variation of `singularContinuousPart`. -/
theorem discretePart_variation_mutuallySingular_singularContinuousPart
    [MeasurableSingletonClass X] (μ : ComplexMeasure X) (ν : Measure X) :
    μ.discretePart.variation ⟂ₘ (μ.singularContinuousPart ν).variation := by
  obtain ⟨S, hSc, hS⟩ := discretePart_variation_concentrates μ
  have := singularContinuousPart_variation_nullSingleton μ ν
  exact ⟨Sᶜ, hSc.measurableSet.compl, hS, by simpa using hSc.measure_zero _⟩

/-- Variation of `acPart` is mutually singular with variation of `singularContinuousPart`. -/
theorem acPart_variation_mutuallySingular_singularContinuousPart
    (μ : ComplexMeasure X) (ν : Measure X) :
    (μ.acPart ν).variation ⟂ₘ (μ.singularContinuousPart ν).variation :=
  (singularContinuousPart_variation_ms μ ν).symm.mono_ac (acPart_variation_ac μ ν)
    Measure.AbsolutelyContinuous.rfl

/-- Exact variation decomposition across the three canonical Lebesgue parts on `Set.univ`. -/
theorem variation_add_three_parts [MeasurableSingletonClass X] (μ : ComplexMeasure X)
    (ν : Measure X) [SigmaFinite ν] [NullSingletonClass ν] :
    μ.variation.real Set.univ =
      μ.discretePart.variation.real Set.univ + (μ.acPart ν).variation.real Set.univ +
        (μ.singularContinuousPart ν).variation.real Set.univ := by
  have hms12 := discretePart_variation_mutuallySingular_acPart μ ν
  have hms12_3 :
      (μ.discretePart + μ.acPart ν).variation ⟂ₘ (μ.singularContinuousPart ν).variation := by
    rw [VectorMeasure.variation_add_of_mutuallySingular_variation hms12]
    exact (discretePart_variation_mutuallySingular_singularContinuousPart μ ν).add_left
      (acPart_variation_mutuallySingular_singularContinuousPart μ ν)
  conv_lhs => rw [← discretePart_add_acPart_add_singularContinuousPart μ ν]
  rw [VectorMeasure.variation_real_univ_add_of_mutuallySingular_variation hms12_3,
    VectorMeasure.variation_real_univ_add_of_mutuallySingular_variation hms12]
end ComplexMeasure
end ThreePartDecomposition

/-! ### 3. Complex measure classes and equivalences -/

section ComplexMeasureClasses
variable {X : Type*} [MeasurableSpace X]

/-- A complex measure is purely atomic if its total variation concentrates on a countable set. -/
def IsPurelyAtomicComplexMeasure (μ : ComplexMeasure X) : Prop :=
  ∃ S : Set X, S.Countable ∧ μ.variation Sᶜ = 0

theorem isPurelyAtomicComplexMeasure_iff (μ : ComplexMeasure X) :
    IsPurelyAtomicComplexMeasure μ ↔ ∃ S : Set X, S.Countable ∧ μ.variation Sᶜ = 0 := Iff.rfl

/-- A complex measure is diffuse if it vanishes on every singleton `{x}`. -/
def IsDiffuseComplexMeasure (μ : ComplexMeasure X) : Prop := ∀ x : X, μ {x} = 0

theorem isDiffuseComplexMeasure_iff (μ : ComplexMeasure X) :
    IsDiffuseComplexMeasure μ ↔ ∀ x : X, μ {x} = 0 := Iff.rfl

/-- A complex Borel measure on `ℝ` is absolutely continuous if
`μ ≪ᵥ volume.toENNRealVectorMeasure`. -/
def IsAbsContComplexMeasure (μ : ComplexMeasure ℝ) : Prop :=
  μ ≪ᵥ (volume : Measure ℝ).toENNRealVectorMeasure

theorem isAbsContComplexMeasure_iff (μ : ComplexMeasure ℝ) :
    IsAbsContComplexMeasure μ ↔ μ ≪ᵥ (volume : Measure ℝ).toENNRealVectorMeasure := Iff.rfl

/-- A complex Borel measure on `ℝ` is singular continuous if `μ ⟂ᵥ volume.toENNRealVectorMeasure`
and `μ` is diffuse. -/
def IsSingularContinuousComplexMeasure (μ : ComplexMeasure ℝ) : Prop :=
  μ ⟂ᵥ (volume : Measure ℝ).toENNRealVectorMeasure ∧ IsDiffuseComplexMeasure μ

theorem isSingularContinuousComplexMeasure_iff (μ : ComplexMeasure ℝ) :
    IsSingularContinuousComplexMeasure μ ↔
      μ ⟂ᵥ (volume : Measure ℝ).toENNRealVectorMeasure ∧ IsDiffuseComplexMeasure μ := Iff.rfl

/-- Diffuseness of `μ` is equivalent to `NullSingletonClass μ.variation`. -/
theorem isDiffuseComplexMeasure_iff_nullSingletonClass_variation [MeasurableSingletonClass X]
    (μ : ComplexMeasure X) : IsDiffuseComplexMeasure μ ↔ NullSingletonClass μ.variation :=
  ⟨fun h ↦ ⟨fun x ↦ by rw [VectorMeasure.variation_apply_singleton, h x, eNorm_zero]⟩,
   fun h x ↦ eNorm_eq_zero.mp <| by
     rw [← VectorMeasure.variation_apply_singleton]; exact h.measure_singleton x⟩

/-- Absolute continuity of `μ : ComplexMeasure ℝ` with respect to `volume` equals `μ.variation ≪
volume`. -/
theorem isAbsContComplexMeasure_iff_variation_ac (μ : ComplexMeasure ℝ) :
    IsAbsContComplexMeasure μ ↔ μ.variation ≪ volume := by
  refine ⟨fun h ↦ ?_, fun h ↦ VectorMeasure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  · have hp := (ComplexMeasure.absolutelyContinuous_ennreal_iff μ _).mp h
    exact (Measure.absolutelyContinuous_of_le
      (ComplexMeasure.variation_toComplexMeasure_le μ.re μ.im)).trans <| by
      simp only [SignedMeasure.totalVariation_eq_variation]
      exact (ComplexMeasure.signed_ac_variation hp.1).add_left
        (ComplexMeasure.signed_ac_variation hp.2)
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hvol
    exact eNorm_eq_zero.mp <| le_antisymm
      ((VectorMeasure.eNorm_measure_le_variation μ s).trans (h hvol).le) bot_le

/-- Mutual singularity of `μ` and `ν.toENNRealVectorMeasure` equals `μ.variation ⟂ₘ ν`. -/
theorem mutuallySingular_ennreal_iff_variation_mutuallySingular (μ : ComplexMeasure X)
    (ν : Measure X) : μ ⟂ᵥ ν.toENNRealVectorMeasure ↔ μ.variation ⟂ₘ ν := by
  refine ⟨fun ⟨S, hSm, h1, h2⟩ ↦ ⟨S, hSm, ?_, ?_⟩, fun ⟨S, hSm, h1, h2⟩ ↦ ?_⟩
  · exact (VectorMeasure.variation_apply_eq_zero hSm).mpr fun t hts _ ↦ h1 t hts
  · have hc : ν.toENNRealVectorMeasure Sᶜ = 0 := h2 Sᶜ le_rfl
    rwa [Measure.toENNRealVectorMeasure_apply_measurable hSm.compl] at hc
  · refine VectorMeasure.MutuallySingular.mk S hSm (fun t hts _ ↦ ?_) (fun t hts ht ↦ ?_)
    · exact eNorm_eq_zero.mp <| le_antisymm
        ((VectorMeasure.eNorm_measure_le_variation μ t).trans ((measure_mono hts).trans h1.le))
        bot_le
    · rw [Measure.toENNRealVectorMeasure_apply_measurable ht]; exact measure_mono_null hts h2

/-- `μ.discretePart` is always purely atomic. -/
theorem discretePart_isPurelyAtomic [MeasurableSingletonClass X] (μ : ComplexMeasure X) :
    IsPurelyAtomicComplexMeasure μ.discretePart :=
  ComplexMeasure.discretePart_variation_concentrates μ

/-- `μ.acPart volume` is always absolutely continuous relative to `volume`. -/
theorem acPart_isAbsCont (μ : ComplexMeasure ℝ) : IsAbsContComplexMeasure (μ.acPart volume) :=
  (isAbsContComplexMeasure_iff_variation_ac _).mpr (ComplexMeasure.acPart_variation_ac μ volume)

/-- `μ.singularContinuousPart volume` is always singular continuous relative to `volume`. -/
theorem singularContinuousPart_isSingularContinuous (μ : ComplexMeasure ℝ) :
    IsSingularContinuousComplexMeasure (μ.singularContinuousPart volume) :=
  ⟨(mutuallySingular_ennreal_iff_variation_mutuallySingular _ _).mpr
      (ComplexMeasure.singularContinuousPart_variation_ms μ volume),
    (isDiffuseComplexMeasure_iff_nullSingletonClass_variation _).mpr
      (ComplexMeasure.singularContinuousPart_variation_nullSingleton μ volume)⟩
end ComplexMeasureClasses

/-! ### 4. Discrete `ℓ¹` embedding, `L¹` closed ideal, Riemann–Lebesgue, and SC preservation -/

section SubalgebrasAndSingularPreservation
namespace ConvMeasureAlgebra

section DiscreteEmbedding
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

omit [AddCommGroup G] in
private lemma sum_singleton_norm_le_variation (μ : ComplexMeasure G) (F : Finset G) :
    ∑ x ∈ F, ‖μ {x}‖ ≤ μ.variation.real Set.univ := by
  have hfin : ∑ x ∈ F, ‖μ {x}‖ₑ ≤ μ.variation Set.univ := by
    rw [← Finset.sum_image (f := fun s : Set G ↦ ‖μ s‖ₑ)
      (fun _ _ _ _ h ↦ Set.singleton_eq_singleton_iff.mp h)]
    refine VectorMeasure.le_variation _ MeasurableSet.univ (fun _ _ ↦ Set.subset_univ _) ?_
    rintro s hs t ht hst
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    exact Set.disjoint_singleton.mpr fun hxy ↦ hst (by rw [hxy])
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) hfin
  rw [ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top)] at hr
  simpa only [toReal_eNorm, ← measureReal_def] using hr

private lemma summable_dirac_ofConv (a : AddLpOneAlgebra G) :
    Summable fun g : G ↦ dirac g (a.ofConv g) :=
  Summable.of_norm <| by simpa only [norm_dirac] using a.summable_norm_ofConv

private lemma discreteToLinear_toMeasure_apply (a : AddLpOneAlgebra G) {s : Set G}
    (hs : MeasurableSet s) :
    (∑' g : G, dirac g (a.ofConv g)).toMeasure s =
      ∑' g : G, s.indicator (fun x ↦ a.ofConv x) g := by
  classical
  let E : ConvMeasureAlgebra G →L[ℂ] ℂ :=
    ({ toFun := fun b ↦ b.toMeasure s, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : ConvMeasureAlgebra G →ₗ[ℂ] ℂ).mkContinuous 1 fun b ↦ by
      rw [one_mul]; exact (VectorMeasure.norm_measure_le_variation (μ := b.toMeasure)).trans
        (measureReal_mono (Set.subset_univ s) (measure_ne_top _ _))
  have hsum := ((summable_dirac_ofConv a).hasSum.mapL E).tsum_eq
  change E (∑' g : G, dirac g (a.ofConv g)) = _
  rw [← hsum]; refine tsum_congr fun g ↦ ?_
  change (VectorMeasure.dirac g (a.ofConv g)) s = _; by_cases hg : g ∈ s <;> simp [hs, hg]

private lemma discreteToLinear_single (g : G) (c : ℂ) :
    (∑' h : G, dirac h ((AddLpOneAlgebra.single g c).ofConv h)) = dirac g c := by
  rw [tsum_eq_single g]; · simp
  · intro h hh; rw [AddLpOneAlgebra.ofConv_single_of_ne c hh]
    exact toMeasure_injective (VectorMeasure.ext fun s _ ↦ by simp)

private lemma discreteToLinear_add (a b : AddLpOneAlgebra G) :
    (∑' g : G, dirac g ((a + b).ofConv g)) =
      (∑' g : G, dirac g (a.ofConv g)) + (∑' g : G, dirac g (b.ofConv g)) := by
  simpa [AddLpOneAlgebra.ofConv_add_apply] using
    (summable_dirac_ofConv a).tsum_add (summable_dirac_ofConv b)

variable [MeasurableSingletonClass G]
private lemma discreteToLinear_toMeasure_singleton (a : AddLpOneAlgebra G) (x : G) :
    (∑' g : G, dirac g (a.ofConv g)).toMeasure {x} = a.ofConv x := by
  rw [discreteToLinear_toMeasure_apply a (measurableSet_singleton x),
    tsum_eq_single x (fun g hg ↦ Set.indicator_of_notMem (by simpa using hg) _)]; simp

private lemma norm_discreteToLinear (a : AddLpOneAlgebra G) :
    ‖∑' g : G, dirac g (a.ofConv g)‖ = ‖a‖ := by
  refine le_antisymm
    ((norm_tsum_le_tsum_norm (by simpa only [norm_dirac] using a.summable_norm_ofConv)).trans_eq
      (by simp only [norm_dirac, AddLpOneAlgebra.tsum_norm_ofConv])) ?_
  rw [← AddLpOneAlgebra.tsum_norm_ofConv a]
  refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun F ↦ ?_
  simpa only [norm_def, discreteToLinear_toMeasure_singleton] using
    sum_singleton_norm_le_variation (∑' g : G, dirac g (a.ofConv g)).toMeasure F

private def discreteToCLM : AddLpOneAlgebra G →L[ℂ] ConvMeasureAlgebra G :=
  ({ toFun := fun a ↦ ∑' g : G, dirac g (a.ofConv g), map_add' := discreteToLinear_add,
     map_smul' := fun c a ↦ by
       simp_rw [AddLpOneAlgebra.ofConv_smul_apply, dirac_smul]
       exact (summable_dirac_ofConv a).tsum_const_smul c } :
     AddLpOneAlgebra G →ₗ[ℂ] ConvMeasureAlgebra G).mkContinuous 1
    fun a ↦ by rw [one_mul]; exact (norm_discreteToLinear a).le

private lemma discreteToLinear_variation_compl_eq_zero (b : AddLpOneAlgebra G) {S : Set G}
    (hSc : S.Countable) (hb : ∀ g ∈ Sᶜ, b.ofConv g = 0) :
    (∑' g : G, dirac g (b.ofConv g)).toMeasure.variation Sᶜ = 0 := by
  rw [VectorMeasure.variation_apply_eq_zero hSc.measurableSet.compl]
  intro t htc ht; rw [discreteToLinear_toMeasure_apply b ht]
  have hz : (fun g : G ↦ t.indicator (fun x ↦ b.ofConv x) g) = fun _ ↦ 0 := by
    ext g; by_cases hg : g ∈ t
    · simp [hg, hb g (htc hg)]
    · simp [hg]
  rw [hz, tsum_zero]

variable [MeasurableAdd₂ G]
private lemma discreteToLinear_mul (a b : AddLpOneAlgebra G) :
    (∑' g : G, dirac g ((a * b).ofConv g)) =
      (∑' g : G, dirac g (a.ofConv g)) * (∑' g : G, dirac g (b.ofConv g)) := by
  have step1 (h : G) (d : ℂ) (x : AddLpOneAlgebra G) :
      discreteToCLM (x * AddLpOneAlgebra.single h d) =
        discreteToCLM x * discreteToCLM (AddLpOneAlgebra.single h d) := by
    have hL := (AddLpOneAlgebra.hasSum_single x).mapL
      (discreteToCLM.comp ((ContinuousLinearMap.mul ℂ (AddLpOneAlgebra G)).flip
        (AddLpOneAlgebra.single h d)))
    have hR := (AddLpOneAlgebra.hasSum_single x).mapL
      (((ContinuousLinearMap.mul ℂ (ConvMeasureAlgebra G)).flip
        (discreteToCLM (AddLpOneAlgebra.single h d))).comp discreteToCLM)
    exact hL.unique (hR.congr_fun fun g ↦ by
      change (∑' k : G, dirac k ((AddLpOneAlgebra.single g (x.ofConv g) *
          AddLpOneAlgebra.single h d).ofConv k)) =
        (∑' k : G, dirac k ((AddLpOneAlgebra.single g (x.ofConv g)).ofConv k)) *
          (∑' k : G, dirac k ((AddLpOneAlgebra.single h d).ofConv k))
      simp only [AddLpOneAlgebra.single_mul_single, discreteToLinear_single, dirac_mul_dirac])
  have hL2 := (AddLpOneAlgebra.hasSum_single b).mapL
    (discreteToCLM.comp (ContinuousLinearMap.mul ℂ (AddLpOneAlgebra G) a))
  have hR2 := (AddLpOneAlgebra.hasSum_single b).mapL
    ((ContinuousLinearMap.mul ℂ (ConvMeasureAlgebra G) (discreteToCLM a)).comp discreteToCLM)
  exact hL2.unique (hR2.congr_fun fun h ↦ step1 h (b.ofConv h) a)

/-- Isometric unital `ℂ`-algebra embedding `AddLpOneAlgebra G →ₐ[ℂ] ConvMeasureAlgebra G`. -/
def discreteToConvMeasureAlgebra : AddLpOneAlgebra G →ₐ[ℂ] ConvMeasureAlgebra G where
  toFun a := ∑' g : G, dirac g (a.ofConv g)
  map_one' := by rw [AddLpOneAlgebra.one_def, discreteToLinear_single, one_def]
  map_mul' a b := by exact discreteToLinear_mul a b
  map_zero' := by
    change (∑' g : G, dirac g ((0 : AddLpOneAlgebra G).ofConv g)) = 0
    exact discreteToCLM.map_zero
  map_add' a b := by exact discreteToLinear_add a b
  commutes' c := by
    rw [AddLpOneAlgebra.algebraMap_eq_single, algebraMap_eq_dirac]
    exact discreteToLinear_single 0 c

theorem discreteToConvMeasureAlgebra_apply (a : AddLpOneAlgebra G) :
    discreteToConvMeasureAlgebra a = ∑' g : G, dirac g (a.ofConv g) := by
  rw [discreteToConvMeasureAlgebra]; rfl

@[simp] theorem toMeasure_discreteToConvMeasureAlgebra_singleton (a : AddLpOneAlgebra G)
    (x : G) : (discreteToConvMeasureAlgebra a).toMeasure {x} = a.ofConv x :=
  discreteToLinear_toMeasure_singleton a x

@[simp] theorem discreteToConvMeasureAlgebra_single (g : G) (c : ℂ) :
    discreteToConvMeasureAlgebra (AddLpOneAlgebra.single g c) = dirac g c :=
  discreteToLinear_single g c

@[simp] theorem norm_discreteToConvMeasureAlgebra (a : AddLpOneAlgebra G) :
    ‖discreteToConvMeasureAlgebra a‖ = ‖a‖ := norm_discreteToLinear a

/-- The range of `discreteToConvMeasureAlgebra` consists precisely of purely atomic elements. -/
theorem mem_range_discreteToConvMeasureAlgebra_iff (a : ConvMeasureAlgebra G) :
    (∃ b : AddLpOneAlgebra G, discreteToConvMeasureAlgebra b = a) ↔
      IsPurelyAtomicComplexMeasure a.toMeasure := by
  refine ⟨fun ⟨b, hb⟩ ↦ hb ▸ ?_, ?_⟩
  · have hSc : (Function.support b.ofConv).Countable :=
      b.summable_norm_ofConv.countable_support.mono (fun g hg ↦ by simpa using hg)
    exact ⟨_, hSc, discreteToLinear_variation_compl_eq_zero b hSc
      (fun g hg ↦ Function.notMem_support.mp hg)⟩
  · rintro ⟨S, hSc, hS⟩
    have hmem : Memℓp (fun x : G ↦ a.toMeasure {x}) 1 := by
      refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
      exact summable_of_sum_le (fun _ ↦ norm_nonneg _)
        (sum_singleton_norm_le_variation a.toMeasure)
    let b : AddLpOneAlgebra G := AddLpOneAlgebra.toConv ⟨fun x ↦ a.toMeasure {x}, hmem⟩
    let η : ComplexMeasure G := (discreteToConvMeasureAlgebra b).toMeasure - a.toMeasure
    refine ⟨b, eq_of_sub_eq_zero <| norm_eq_zero.mp ?_⟩
    have hη_sing (x : G) : η.variation {x} = 0 := by
      rw [VectorMeasure.variation_apply_singleton, sub_apply, eNorm_eq_zero]
      change (∑' g : G, dirac g (b.ofConv g)).toMeasure {x} - a.toMeasure {x} = 0
      rw [discreteToLinear_toMeasure_singleton]; simp [b]
    have hηS : η.variation S = 0 := by
      have : Countable S := hSc.to_subtype
      exact nonpos_iff_eq_zero.mp <| ((measure_mono
        (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩ : S ⊆ ⋃ x : S, {(x : G)})).trans
          (measure_iUnion_le _)).trans_eq (by simp [hη_sing])
    have hbSc : (discreteToConvMeasureAlgebra b).toMeasure.variation Sᶜ = 0 :=
      discreteToLinear_variation_compl_eq_zero b hSc fun g hgSc ↦ by
        simpa [b, eNorm_eq_zero] using le_antisymm
          ((VectorMeasure.eNorm_measure_le_variation a.toMeasure {g}).trans
            ((measure_mono (Set.singleton_subset_iff.mpr hgSc)).trans hS.le)) bot_le
    have hηSc : η.variation Sᶜ = 0 := nonpos_iff_eq_zero.mp <|
      (VectorMeasure.variation_sub_le Sᶜ).trans_eq (by rw [add_apply, hbSc, hS, add_zero])
    rw [norm_def, measureReal_def, toMeasure_sub, ← Set.union_compl_self S,
      nonpos_iff_eq_zero.mp ((measure_union_le S Sᶜ).trans_eq (by rw [hηS, hηSc, add_zero])),
      ENNReal.toReal_zero]
end DiscreteEmbedding

/-- Series formula for the Fourier–Stieltjes transform of `discreteToConvMeasureAlgebra a`. -/
@[simp]
theorem fourierStieltjesReal_discreteToConvMeasureAlgebra (a : AddLpOneAlgebra ℝ) (t : ℝ) :
    fourierStieltjesReal (discreteToConvMeasureAlgebra a).toMeasure t =
      ∑' x : ℝ, a.ofConv x * Complex.exp ((t * x : ℝ) * Complex.I) := by
  let L : ConvMeasureAlgebra ℝ →L[ℂ] ℂ := LinearMap.mkContinuous
    (fourierStieltjesAlgHom t).toLinearMap 1
    (fun b ↦ (norm_fourierStieltjesAlgHom_le t b).trans_eq (one_mul _).symm)
  have hsum : HasSum (fun x : ℝ ↦ dirac x (a.ofConv x)) (discreteToConvMeasureAlgebra a) :=
    ((AddLpOneAlgebra.hasSum_single a).mapL (discreteToCLM (G := ℝ))).congr_fun fun x ↦
      (discreteToLinear_single x (a.ofConv x)).symm
  exact (hsum.mapL L).tsum_eq.symm.trans (tsum_congr fun x ↦ fourierStieltjesReal_dirac x _ t)

section LpOneIdeal
/-- Canonical embedding of `f : ℝ → ℂ` into `ConvMeasureAlgebra ℝ` as `volume.withDensityᵥ f`. -/
def ofIntegrable (f : ℝ → ℂ) : ConvMeasureAlgebra ℝ := toConv (volume.withDensityᵥ f)

theorem ofIntegrable_def (f : ℝ → ℂ) :
    ofIntegrable f = toConv (volume.withDensityᵥ f) := by
  rw [ofIntegrable]

@[simp] theorem toMeasure_ofIntegrable (f : ℝ → ℂ) :
    (ofIntegrable f).toMeasure = volume.withDensityᵥ f := by
  rw [ofIntegrable_def]

/-- Fourier–Stieltjes transform of an integrable density measure `ofIntegrable f`. -/
theorem fourierStieltjesReal_ofIntegrable {f : ℝ → ℂ} (hf : Integrable f volume) (t : ℝ) :
    fourierStieltjesReal (ofIntegrable f).toMeasure t =
      ∫ x : ℝ, f x * Complex.exp ((t * x : ℝ) * Complex.I) := by
  rw [toMeasure_ofIntegrable, fourierStieltjesReal_apply,
    VectorMeasure.integral_mul_withDensityᵥ hf]
  refine integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

/-- Isometric `ℂ`-linear embedding `Lp ℂ 1 (volume : Measure ℝ) →ₗ[ℂ] ConvMeasureAlgebra ℝ`. -/
def lpToConvMeasureAlgebra : Lp ℂ 1 (volume : Measure ℝ) →ₗ[ℂ] ConvMeasureAlgebra ℝ where
  toFun f := ofIntegrable f
  map_add' f g := toMeasure_injective <| by
    rw [toMeasure_add, toMeasure_ofIntegrable, toMeasure_ofIntegrable, toMeasure_ofIntegrable,
      WithDensityᵥEq.congr_ae (Lp.coeFn_add f g),
      withDensityᵥ_add (L1.integrable_coeFn f) (L1.integrable_coeFn g)]
  map_smul' c f := toMeasure_injective <| by
    rw [RingHom.id_apply, toMeasure_smul, toMeasure_ofIntegrable, toMeasure_ofIntegrable,
      WithDensityᵥEq.congr_ae (Lp.coeFn_smul c f), withDensityᵥ_smul]

@[grind =] theorem lpToConvMeasureAlgebra_apply (f : Lp ℂ 1 (volume : Measure ℝ)) :
    lpToConvMeasureAlgebra f = ofIntegrable f := by
  rw [lpToConvMeasureAlgebra]; rfl

@[simp] theorem norm_lpToConvMeasureAlgebra (f : Lp ℂ 1 (volume : Measure ℝ)) :
    ‖lpToConvMeasureAlgebra f‖ = ‖f‖ := by
  rw [norm_def, lpToConvMeasureAlgebra_apply, toMeasure_ofIntegrable, measureReal_def,
    VectorMeasure.variation_withDensityᵥ_univ (L1.integrable_coeFn f),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), L1.norm_eq_integral_norm]

/-- The range of `lpToConvMeasureAlgebra` consists precisely of Lebesgue-absolutely-continuous
measures. -/
theorem mem_range_lpToConvMeasureAlgebra_iff (a : ConvMeasureAlgebra ℝ) :
    (∃ f : Lp ℂ 1 (volume : Measure ℝ), lpToConvMeasureAlgebra f = a) ↔
      IsAbsContComplexMeasure a.toMeasure := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ (isAbsContComplexMeasure_iff_variation_ac _).mpr
      (Measure.variation_withDensityᵥ_absolutelyContinuous volume _), fun ha ↦ ?_⟩
  have hac := (isAbsContComplexMeasure_iff_variation_ac a.toMeasure).mp ha
  have hi := VectorMeasure.integrable_scalarRNDeriv a.toMeasure volume
  refine ⟨hi.toL1 _, toMeasure_injective ?_⟩
  rw [lpToConvMeasureAlgebra_apply, toMeasure_ofIntegrable, WithDensityᵥEq.congr_ae hi.coeFn_toL1,
    VectorMeasure.withDensityᵥ_scalarRNDeriv a.toMeasure volume hac]
end LpOneIdeal
end ConvMeasureAlgebra

/-- Convolution on the left with `volume.withDensityᵥ f` yields an `IsAbsContComplexMeasure`. -/
theorem complexMeasureConv_withDensityᵥ_left_ac (f : ℝ → ℂ) (ν : ComplexMeasure ℝ) :
    IsAbsContComplexMeasure (complexMeasureConv (volume.withDensityᵥ f) ν) := by
  rw [isAbsContComplexMeasure_iff_variation_ac]
  refine (Measure.absolutelyContinuous_of_le (variation_complexMeasureConv_le_conv _ _)).trans ?_
  rw [Measure.conv_comm]
  exact Measure.conv_absolutelyContinuous
    (Measure.variation_withDensityᵥ_absolutelyContinuous volume f)

/-- Convolution on the right with `volume.withDensityᵥ f` yields an `IsAbsContComplexMeasure`. -/
theorem complexMeasureConv_withDensityᵥ_right_ac (μ : ComplexMeasure ℝ) (f : ℝ → ℂ) :
    IsAbsContComplexMeasure (complexMeasureConv μ (volume.withDensityᵥ f)) := by
  rw [complexMeasureConv_comm]; exact complexMeasureConv_withDensityᵥ_left_ac f μ

namespace ConvMeasureAlgebra
/-- The closed ideal of Lebesgue-absolutely-continuous measures in `ConvMeasureAlgebra ℝ`. -/
def absContIdeal : Ideal (ConvMeasureAlgebra ℝ) where
  carrier := {a | IsAbsContComplexMeasure a.toMeasure}
  add_mem' ha hb := VectorMeasure.AbsolutelyContinuous.add ha hb
  zero_mem' := VectorMeasure.AbsolutelyContinuous.zero _
  smul_mem' c {a} ha := by
    obtain ⟨f, rfl⟩ := (mem_range_lpToConvMeasureAlgebra_iff a).mpr ha
    exact complexMeasureConv_withDensityᵥ_right_ac c.toMeasure f

@[simp] theorem mem_absContIdeal_iff (a : ConvMeasureAlgebra ℝ) :
    a ∈ absContIdeal ↔ IsAbsContComplexMeasure a.toMeasure := Iff.rfl

/-- `absContIdeal` is closed in `ConvMeasureAlgebra ℝ`. -/
theorem isClosed_absContIdeal : IsClosed (absContIdeal : Set (ConvMeasureAlgebra ℝ)) := by
  have hrange : (absContIdeal : Set (ConvMeasureAlgebra ℝ)) = Set.range lpToConvMeasureAlgebra :=
    Set.ext fun a ↦ (mem_range_lpToConvMeasureAlgebra_iff a).symm
  rw [hrange]; exact (Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub lpToConvMeasureAlgebra,
      norm_lpToConvMeasureAlgebra]).isUniformInducing.isComplete_range.isClosed

/-- Every product `ofIntegrable f * ν` belongs to `absContIdeal`. -/
theorem ofIntegrable_mul_mem_absContIdeal (f : ℝ → ℂ) (ν : ConvMeasureAlgebra ℝ) :
    ofIntegrable f * ν ∈ absContIdeal := complexMeasureConv_withDensityᵥ_left_ac f ν.toMeasure
end ConvMeasureAlgebra

/-- **Riemann–Lebesgue lemma** for density measures `volume.withDensityᵥ g` on `ℝ`. -/
theorem tendsto_fourierStieltjesReal_withDensityᵥ_cocompact (g : ℝ → ℂ) :
    Tendsto (fourierStieltjesReal (volume.withDensityᵥ g)) (cocompact ℝ) (𝓝 0) := by
  by_cases hg : Integrable g volume
  · have hpi : -(2 * Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
    have hcomp : Tendsto (fun t : ℝ ↦ -(2 * Real.pi)⁻¹ * t) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹) hpi).toCocompactMap.cocompact_tendsto'
    refine ((Real.tendsto_integral_exp_smul_cocompact g).comp hcomp).congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [fourierStieltjesReal_apply, VectorMeasure.integral_mul_withDensityᵥ hg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
    congr 2; push_cast; field_simp [Real.pi_ne_zero]
  · rw [show volume.withDensityᵥ g = 0 by rw [Measure.withDensityᵥ, dite_eq_right hg],
      show fourierStieltjesReal 0 = fun _ ↦ 0 from funext fourierStieltjesReal_zero]
    exact tendsto_const_nhds

/-- **Riemann–Lebesgue lemma on the absolutely continuous part** of `μ : ComplexMeasure ℝ`. -/
theorem tendsto_fourierStieltjesReal_acPart_cocompact (μ : ComplexMeasure ℝ) :
    Tendsto (fourierStieltjesReal (μ.acPart volume)) (cocompact ℝ) (𝓝 0) := by
  rw [← VectorMeasure.withDensityᵥ_scalarRNDeriv (μ.acPart volume) volume
    (ComplexMeasure.acPart_variation_ac μ volume)]
  exact tendsto_fourierStieltjesReal_withDensityᵥ_cocompact _

/-- Convolution on the left with a diffuse complex measure produces a diffuse complex measure. -/
theorem isDiffuseComplexMeasure_conv_left {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] {μ ν : ComplexMeasure G}
    (hμ : IsDiffuseComplexMeasure μ) : IsDiffuseComplexMeasure (complexMeasureConv μ ν) := by
  rw [isDiffuseComplexMeasure_iff_nullSingletonClass_variation] at hμ ⊢
  refine ⟨fun z ↦ nonpos_iff_eq_zero.mp <|
    (variation_complexMeasureConv_le_conv μ ν {z}).trans_eq ?_⟩
  rw [← lintegral_indicator_one (measurableSet_singleton z), Measure.conv,
    lintegral_map (measurable_one.indicator (measurableSet_singleton z)) measurable_add,
    lintegral_prod_symm (f := fun p : G × G ↦ ({z} : Set G).indicator (1 : G → ℝ≥0∞)
      (p.1 + p.2)) ((measurable_one.indicator (measurableSet_singleton z)).comp
        measurable_add).aemeasurable]
  refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
  have h_eq : (fun x : G ↦ ({z} : Set G).indicator (1 : G → ℝ≥0∞) (x + y)) =
      ({z - y} : Set G).indicator (1 : G → ℝ≥0∞) := by
    ext x; by_cases hx : x + y = z <;> simp [hx, eq_sub_iff_add_eq]
  rw [h_eq, lintegral_indicator_one (measurableSet_singleton (z - y)),
    hμ.measure_singleton (z - y)]

/-- **Preservation of singular continuity under convolution with purely atomic measures**. -/
theorem isSingularContinuousComplexMeasure_conv_purelyAtomic {μ ν : ComplexMeasure ℝ}
    (hμ : IsSingularContinuousComplexMeasure μ) (hν : IsPurelyAtomicComplexMeasure ν) :
    IsSingularContinuousComplexMeasure (complexMeasureConv μ ν) := by
  refine ⟨?_, isDiffuseComplexMeasure_conv_left hμ.2⟩
  rw [mutuallySingular_ennreal_iff_variation_mutuallySingular]
  obtain ⟨A, hAm, hμA, hvolAc⟩ :=
    (mutuallySingular_ennreal_iff_variation_mutuallySingular μ volume).mp hμ.1
  obtain ⟨S, hSc, hνSc⟩ := hν
  let T : Set ℝ := ⋃ s ∈ S, (fun x : ℝ ↦ x + s) '' Aᶜ
  have hTm : MeasurableSet T := MeasurableSet.biUnion hSc fun s _ ↦
    (MeasurableEquiv.addRight s).measurableSet_image.mpr hAm.compl
  have hvolT : volume T = 0 := (measure_biUnion_null_iff hSc).mpr fun s _ ↦ by
    rw [show (fun x : ℝ ↦ x + s) '' Aᶜ = (· + (-s)) ⁻¹' Aᶜ by ext y; simp [← sub_eq_add_neg],
      (measurePreserving_add_right (volume : Measure ℝ) (-s)).measure_preimage
        hAm.compl.nullMeasurableSet]; exact hvolAc
  have hconvTc : (μ.variation.conv ν.variation) Tᶜ = 0 := by
    rw [← lintegral_indicator_one hTm.compl,
      Measure.lintegral_conv (measurable_one.indicator hTm.compl)]
    refine lintegral_eq_zero_iff' ((measurable_one.indicator hTm.compl).comp
      measurable_add).lintegral_prod_right'.aemeasurable |>.mpr ?_
    filter_upwards [ae_iff.mpr (by simpa using hμA : μ.variation Aᶜᶜ = 0)] with x hxB
    refine lintegral_eq_zero_iff' ((measurable_one.indicator hTm.compl).comp
      (measurable_const.add measurable_id)).aemeasurable |>.mpr ?_
    filter_upwards [ae_iff.mpr hνSc] with y hyS
    have hxT : x + y ∈ T := Set.mem_iUnion₂.mpr ⟨y, hyS, x, hxB, rfl⟩; simp [hxT]
  exact ⟨Tᶜ, hTm.compl, nonpos_iff_eq_zero.mp
    ((variation_complexMeasureConv_le_conv μ ν Tᶜ).trans hconvTc.le), by simpa using hvolT⟩
end SubalgebrasAndSingularPreservation

section Witnesses
/-- Non-vacuity witness: `dirac 1 1` has norm `1`, is purely atomic, and is not diffuse. -/
theorem exists_isPurelyAtomic_not_isDiffuse_witness :
    ∃ a : ConvMeasureAlgebra ℝ, ‖a‖ = 1 ∧
      IsPurelyAtomicComplexMeasure a.toMeasure ∧ ¬IsDiffuseComplexMeasure a.toMeasure := by
  refine ⟨ConvMeasureAlgebra.dirac 1 1, by simp,
    (ConvMeasureAlgebra.mem_range_discreteToConvMeasureAlgebra_iff _).mp
      ⟨AddLpOneAlgebra.single 1 1, ConvMeasureAlgebra.discreteToConvMeasureAlgebra_single 1 1⟩,
    fun hd ↦ ?_⟩
  have h0 := hd 1
  rw [ConvMeasureAlgebra.toMeasure_dirac,
    VectorMeasure.dirac_apply_of_mem (measurableSet_singleton 1) (Set.mem_singleton 1)] at h0
  exact one_ne_zero h0

/-- Non-vacuity witness: `ofIntegrable (Set.indicator (Ioo 0 1) 1)` has norm `1`, is
absolutely continuous, is diffuse, and is not purely atomic. -/
theorem exists_isAbsCont_not_isPurelyAtomic_witness :
    ∃ a : ConvMeasureAlgebra ℝ, ‖a‖ = 1 ∧ IsAbsContComplexMeasure a.toMeasure ∧
      IsDiffuseComplexMeasure a.toMeasure ∧ ¬IsPurelyAtomicComplexMeasure a.toMeasure := by
  let f : ℝ → ℂ := Set.indicator (Set.Ioo (0 : ℝ) 1) 1
  have hfm : Integrable f volume :=
    (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ∞)).integrable_indicator
      measurableSet_Ioo
  let a : ConvMeasureAlgebra ℝ := ConvMeasureAlgebra.ofIntegrable f
  have hnorm : ‖a‖ = 1 := by
    rw [ConvMeasureAlgebra.norm_def, ConvMeasureAlgebra.toMeasure_ofIntegrable, measureReal_def,
      VectorMeasure.variation_withDensityᵥ_univ hfm,
      ← integral_norm_eq_lintegral_eNorm hfm.aestronglyMeasurable,
      show (fun x : ℝ ↦ ‖f x‖) = Set.indicator (Set.Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) from
        funext fun x ↦ by by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [f, hx],
      integral_indicator_one measurableSet_Ioo, Real.volume_real_Ioo]; norm_num
  have hac : IsAbsContComplexMeasure a.toMeasure :=
    (ConvMeasureAlgebra.mem_range_lpToConvMeasureAlgebra_iff a).mp
      ⟨hfm.toL1 f, ConvMeasureAlgebra.toMeasure_injective
        (WithDensityᵥEq.congr_ae hfm.coeFn_toL1)⟩
  have hdiff : IsDiffuseComplexMeasure a.toMeasure :=
    (isDiffuseComplexMeasure_iff_nullSingletonClass_variation _).mpr ⟨fun _ ↦
      (isAbsContComplexMeasure_iff_variation_ac a.toMeasure).mp hac Real.volume_singleton⟩
  refine ⟨a, hnorm, hac, hdiff, fun ⟨S, hSc, hS⟩ ↦ ?_⟩
  have huniv : a.toMeasure.variation Set.univ = 0 := nonpos_iff_eq_zero.mp <| by
    rw [← Set.union_compl_self S]
    exact (measure_union_le S Sᶜ).trans_eq (by
      rw [(isAbsContComplexMeasure_iff_variation_ac a.toMeasure).mp hac (hSc.measure_zero volume),
        hS, add_zero])
  have h0 : ‖a‖ = 0 := by
    rw [ConvMeasureAlgebra.norm_def, measureReal_def, huniv, ENNReal.toReal_zero]
  linarith
end Witnesses

end MeasureTheory
