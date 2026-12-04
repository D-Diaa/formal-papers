/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.Variance

/-!
# Zero-Variance Characterizations and Constancy on Dirac Masses

This module develops probability-space characterizations of vanishing variance for square-integrable
real random variables together with almost-everywhere constancy and zero-variance results for Dirac
point masses without assuming `[MeasurableSingletonClass Ω]` on the sample space. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProbabilityTheory.variance_eq_zero_iff_ae_eq_integral`: for `X ∈ L²(P)` on a
  probability space `P`, `variance X P = 0` if and only if `X =ᵐ[P] fun _ ↦ ∫ ω, X ω ∂P`.
* `PaperLib.ProbabilityTheory.variance_eq_zero_iff_ae_eq_const`: for `X ∈ L²(P)` on a probability
  space `P`, `variance X P = 0` if and only if `∃ c : ℝ, X =ᵐ[P] fun _ ↦ c`.
* `PaperLib.ProbabilityTheory.ae_eq_dirac_of_aemeasurable`: without `[MeasurableSingletonClass Ω]`,
  every `Measure.dirac ω₀`-almost everywhere measurable map `X : Ω → β` into a measurable space
  `β` with measurable singletons satisfies `X =ᵐ[Measure.dirac ω₀] fun _ ↦ X ω₀`.
* `PaperLib.ProbabilityTheory.variance_dirac_of_aemeasurable`: without
  `[MeasurableSingletonClass Ω]`, every `Measure.dirac ω₀`-almost everywhere measurable real random
  variable `X : Ω → ℝ` satisfies `variance X (Measure.dirac ω₀) = 0`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, Cham, 2021, DOI: `10.1007/978-3-030-61871-1`.
* V. I. Bogachev, *Measure Theory*, Vol. I, Springer, Berlin, 2007,
  DOI: `10.1007/978-3-540-34514-5`.
-/

public section

noncomputable section

namespace PaperLib.ProbabilityTheory

open MeasureTheory
open scoped ENNReal
open _root_.ProbabilityTheory

/-- On a probability space `P`, a square-integrable real random variable `X` has zero variance if
and only if it agrees `P`-almost everywhere with its expectation `∫ ω, X ω ∂P`. -/
theorem variance_eq_zero_iff_ae_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    variance X P = 0 ↔ X =ᵐ[P] fun _ ↦ ∫ ω, X ω ∂P := by
  have h0 : ENNReal.ofReal (variance X P) = 0 ↔ variance X P = 0 := by
    rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ le_antisymm h (variance_nonneg X P), fun h ↦ h.le⟩
  rw [← h0, ofReal_variance hX, evariance_eq_zero_iff hX.aemeasurable]

/-- On a probability space `P`, a square-integrable real random variable `X` has zero variance if
and only if it is `P`-almost everywhere equal to some real constant. -/
theorem variance_eq_zero_iff_ae_eq_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    variance X P = 0 ↔ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c := by
  constructor
  · intro hvar
    exact ⟨∫ ω, X ω ∂P, (variance_eq_zero_iff_ae_eq_integral hX).mp hvar⟩
  · rintro ⟨c, hc⟩
    rw [variance_congr hc, variance_eq_integral aemeasurable_const]
    simp

/-- Without assuming `[MeasurableSingletonClass Ω]`, any `Measure.dirac ω₀`-almost everywhere
measurable map `X : Ω → β` into a measurable space with measurable singletons agrees
`Measure.dirac ω₀`-almost everywhere with the constant `X ω₀`. -/
theorem ae_eq_dirac_of_aemeasurable
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSingletonClass β]
    {ω₀ : Ω} {X : Ω → β} (hX : AEMeasurable X (Measure.dirac ω₀)) :
    X =ᵐ[Measure.dirac ω₀] fun _ ↦ X ω₀ := by
  have hnull : Measure.dirac ω₀ {ω | X ω ≠ hX.mk X ω} = 0 := ae_iff.mp hX.ae_eq_mk
  obtain ⟨N, hsub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hnull
  have hω₀_notMem_N : ω₀ ∉ N := (dirac_eq_zero_iff_notMem hN_meas).mp hN_null
  have hω₀_eq : X ω₀ = hX.mk X ω₀ := by
    by_contra hne
    exact hω₀_notMem_N (hsub hne)
  exact hX.ae_eq_mk.trans
    ((ae_eq_dirac' hX.measurable_mk).mono fun _ hω ↦ hω.trans hω₀_eq.symm)

/-- Without assuming `[MeasurableSingletonClass Ω]`, any `Measure.dirac ω₀`-almost everywhere
measurable real random variable `X : Ω → ℝ` has zero variance with respect to `Measure.dirac ω₀`. -/
theorem variance_dirac_of_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] {ω₀ : Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X (Measure.dirac ω₀)) :
    variance X (Measure.dirac ω₀) = 0 := by
  have hae : X =ᵐ[Measure.dirac ω₀] fun _ ↦ X ω₀ := ae_eq_dirac_of_aemeasurable hX
  have hmem : MemLp X 2 (Measure.dirac ω₀) := (memLp_const (X ω₀)).ae_eq hae.symm
  exact (variance_eq_zero_iff_ae_eq_const hmem).mpr ⟨X ω₀, hae⟩

/-! ### Boundary examples -/

example (ω₀ : Bool) (c : ℝ) :
    let m : MeasurableSpace Bool := ⊥
    ¬ @MeasurableSingletonClass Bool m ∧
      ((fun _ : Bool ↦ c) =ᵐ[@Measure.dirac Bool m ω₀] fun _ ↦ c) ∧
        @variance Bool m (fun _ : Bool ↦ c) (@Measure.dirac Bool m ω₀) = 0 := by
  intro m
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have hm : @MeasurableSet Bool m {true} :=
      @MeasurableSingletonClass.measurableSet_singleton Bool m h true
    rw [MeasurableSpace.measurableSet_bot_iff] at hm
    rcases hm with h1 | h2
    · exact Set.singleton_ne_empty true h1
    · have hf : false ∈ ({true} : Set Bool) := h2.symm ▸ Set.mem_univ false
      simp at hf
  · exact @ae_eq_dirac_of_aemeasurable Bool ℝ m _ _ ω₀ (fun _ ↦ c)
      (@aemeasurable_const Bool ℝ m _ _ c)
  · exact @variance_dirac_of_aemeasurable Bool m ω₀ (fun _ ↦ c)
      (@aemeasurable_const Bool ℝ m _ _ c)

example :
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let X : Bool → ℝ := fun b ↦ if b then 1 else 0
    variance X P ≠ 0 ∧ ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c := by
  intro P X
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hmem : MemLp X 2 P :=
    MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [X])
  have hnot : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have hnull : P {b | X b ≠ c} = 0 := ae_iff.mp hc
    have htrue : X true = c := by
      by_contra hne
      have hpos : P {true} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hne) hnull
      simp [P] at hpos
    have hfalse : X false = c := by
      by_contra hne
      have hpos : P {false} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hne) hnull
      simp [P] at hpos
    have h01 : (1 : ℝ) = 0 := by simpa [X] using htrue.trans hfalse.symm
    norm_num at h01
  exact ⟨(variance_eq_zero_iff_ae_eq_const hmem).not.mpr hnot, hnot⟩

end PaperLib.ProbabilityTheory

end
