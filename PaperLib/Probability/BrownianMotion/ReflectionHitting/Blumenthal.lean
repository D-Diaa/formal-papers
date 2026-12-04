module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.Process.Filtration.Natural

import TauCeti.Probability.BrownianMotion.RightContinuity
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Blumenthal's Zero-One Law for the Brownian Germ Filtration

This module proves Blumenthal's zero-one law and almost-sure constancy at time zero for real
Brownian motion:

1. **Null-augmented time-zero natural σ-algebra**: every event in
   `(Filtration.natural W hmeas).nullAugment P 0` has probability `0` or `1`, and every real random
   variable measurable with respect to this σ-algebra is almost surely constant.
2. **Raw right-continuous germ σ-algebra**: via right-continuity of the augmented Brownian
   filtration, every event in `(Filtration.natural W hmeas).rightCont 0` has probability `0` or
   `1`, and every germ-measurable real random variable is almost surely constant.
3. **Domain-authentic witness**: `exists_gluedWiener_blumenthal_witness` confirms both the germ
   zero-one law and strict non-triviality at positive time `t = 1` on `stdWienerInfinitePi`.

## Main declarations

* `IsPreBrownianReal.measure_eq_zero_or_one_of_measurableSet_nullAugment_natural_zero`,
  `IsBrownianReal.measure_eq_zero_or_one_of_measurableSet_rightCont_natural_zero`,
  `IsPreBrownianReal.exists_ae_eq_const_of_measurable_nullAugment_natural_zero`,
  `IsBrownianReal.exists_ae_eq_const_of_measurable_rightCont_natural_zero`.
* `ProbabilityTheory.exists_gluedWiener_blumenthal_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace ProbabilityTheory

section BlumenthalZeroOne

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Blumenthal's zero-one law on the null-augmented time-zero natural σ-algebra**: if `W` is a
pre-Brownian motion under `P` with strongly measurable coordinates, every event in
`(Filtration.natural W hmeas).nullAugment P 0` has probability `0` or `1`. -/
theorem IsPreBrownianReal.measure_eq_zero_or_one_of_measurableSet_nullAugment_natural_zero
    (hW : IsPreBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t))
    {A : Set Ω} (hA : MeasurableSet[(Filtration.natural W hmeas).nullAugment P 0] A) :
    P A = 0 ∨ P A = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [Filtration.measurableSet_nullAugment_iff] at hA
  obtain ⟨B, hB, hAB⟩ := hA
  rw [measure_congr hAB]
  have hnat0 : Filtration.natural W hmeas 0 = MeasurableSpace.comap (W 0) inferInstance :=
    le_antisymm (iSup₂_le fun j hj ↦ nonpos_iff_eq_zero.mp hj ▸ le_rfl)
      (le_iSup₂_of_le 0 le_rfl le_rfl)
  rw [hnat0] at hB
  obtain ⟨S, _, rfl⟩ := hB
  have h0_null : P {ω | ¬W 0 ω = 0} = 0 := hW.eval_zero_ae_eq_zero
  by_cases h0S : (0 : ℝ) ∈ S
  · right
    have hcompl_null : P (W 0 ⁻¹' S)ᶜ = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) h0_null
      intro (h0_eq : W 0 ω = 0)
      exact hω (show W 0 ω ∈ S by rwa [h0_eq])
    exact (measure_of_measure_compl_eq_zero hcompl_null).trans measure_univ
  · left
    refine measure_mono_null (fun ω (hω : W 0 ω ∈ S) ↦ ?_) h0_null
    intro (h0_eq : W 0 ω = 0)
    exact h0S (h0_eq ▸ hω)

/-- **Blumenthal's zero-one law for the raw right-continuous germ σ-algebra**: if `W` is a Brownian
motion under `P` with strongly measurable coordinates, every event in
`(Filtration.natural W hmeas).rightCont 0` has probability `0` or `1`. -/
theorem IsBrownianReal.measure_eq_zero_or_one_of_measurableSet_rightCont_natural_zero
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t))
    {A : Set Ω} (hA : MeasurableSet[(Filtration.natural W hmeas).rightCont 0] A) :
    P A = 0 ∨ P A = 1 :=
  hW.toIsPreBrownianReal.measure_eq_zero_or_one_of_measurableSet_nullAugment_natural_zero hmeas
    (hW.rightCont_natural_le_nullAugment hmeas 0 A hA)

/-- **Almost-sure constancy on the null-augmented time-zero natural σ-algebra**: every real random
variable measurable with respect to `(Filtration.natural W hmeas).nullAugment P 0` is `P`-almost
surely constant. -/
theorem IsPreBrownianReal.exists_ae_eq_const_of_measurable_nullAugment_natural_zero
    (hW : IsPreBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t))
    {ξ : Ω → ℝ} (hξ : Measurable[(Filtration.natural W hmeas).nullAugment P 0] ξ) :
    ∃ c : ℝ, ∀ᵐ ω ∂P, ξ ω = c := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hξ_ae : AEMeasurable ξ P :=
    NullMeasurable.aemeasurable fun s hs ↦ by
      obtain ⟨B, hB, hAB⟩ := (Filtration.measurableSet_nullAugment_iff _ P 0 _).mp (hξ hs)
      exact ⟨B, (Filtration.natural W hmeas).le 0 B hB, hAB⟩
  have : IsZeroOneMeasure (P.map ξ) := ⟨fun s hs ↦ by
    rw [Measure.map_apply_of_aemeasurable hξ_ae hs]
    exact hW.measure_eq_zero_or_one_of_measurableSet_nullAugment_natural_zero hmeas (hξ hs)⟩
  obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := P.map ξ)
  exact ⟨c, (HasLaw.mk hξ_ae hc).ae_eq_of_dirac⟩

/-- **Blumenthal's almost-sure constancy for the raw right-continuous germ σ-algebra**: every real
random variable measurable with respect to `(Filtration.natural W hmeas).rightCont 0` is `P`-almost
surely constant. -/
theorem IsBrownianReal.exists_ae_eq_const_of_measurable_rightCont_natural_zero
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t))
    {ξ : Ω → ℝ} (hξ : Measurable[(Filtration.natural W hmeas).rightCont 0] ξ) :
    ∃ c : ℝ, ∀ᵐ ω ∂P, ξ ω = c :=
  hW.toIsPreBrownianReal.exists_ae_eq_const_of_measurable_nullAugment_natural_zero hmeas
    (hξ.mono (hW.rightCont_natural_le_nullAugment hmeas 0) le_rfl)

end BlumenthalZeroOne

section Witnesses

/-- **Domain-authentic non-vacuity and non-tautology witness for Blumenthal's zero-one law** on
`stdWienerInfinitePi`: every event in the right-continuous germ
`(Filtration.natural gluedWienerProcess _).rightCont 0` has probability `0` or `1`, whereas at
positive horizon `t = 1` the adapted event `{ω | 0 < gluedWienerProcess 1 ω}` in
`Filtration.natural gluedWienerProcess _ 1` has probability strictly between `0` and `1`
(`P(A) ≠ 0` and `P(A) ≠ 1`). -/
theorem exists_gluedWiener_blumenthal_witness :
    let hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ A, MeasurableSet[(Filtration.natural gluedWienerProcess hmeas).rightCont 0] A →
        stdWienerInfinitePi A = 0 ∨ stdWienerInfinitePi A = 1) ∧
      ∃ A, MeasurableSet[Filtration.natural gluedWienerProcess hmeas 1] A ∧
        stdWienerInfinitePi A ≠ 0 ∧ stdWienerInfinitePi A ≠ 1 := by
  intro hmeas
  have hmap : stdWienerInfinitePi {ω | 0 < gluedWienerProcess 1 ω} = (gaussianReal 0 1) (Ioi 0) :=
    (isPreBrownianReal_gluedWienerProcess.hasLaw_eval 1).measure_eq measurableSet_Ioi
  have hhalf : (gaussianReal 0 1).real (Ioi 0) = 1 / 2 := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 0, sub_zero,
      zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  refine ⟨inferInstance,
    fun A hA ↦ IsBrownianReal.measure_eq_zero_or_one_of_measurableSet_rightCont_natural_zero
      isBrownianReal_gluedWienerProcess hmeas hA,
    {ω | 0 < gluedWienerProcess 1 ω},
    (Filtration.stronglyAdapted_natural hmeas 1).measurable measurableSet_Ioi, ?_, ?_⟩
  · intro h0
    rw [hmap] at h0
    simp [Measure.real, h0] at hhalf
  · intro h1
    rw [hmap] at h1
    norm_num [Measure.real, h1] at hhalf

end Witnesses

end ProbabilityTheory
