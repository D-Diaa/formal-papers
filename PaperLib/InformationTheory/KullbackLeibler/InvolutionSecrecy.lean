module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Data.ZMod.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Involution Independence and Mutual-Information Secrecy Criteria

Involution-based statistical independence and mutual-information secrecy criteria for binary
observables on finite probability spaces, together with a deterministic leakage lower bound and a
concrete product witness.

Specifically:
* If a bijection `Φ : Ω ≃ Ω` preserves a finite probability mass function `μ : PMF Ω` and flips
  a binary observable `f : Ω → ZMod 2` via `f (Φ ω) = f ω + 1`, then `f` takes each value with
  probability `2⁻¹`, and `f` is statistically independent of (hence has zero mutual information
  with) any `Φ`-invariant observation `view : Ω → β`.
* Conversely, if an equiprobable binary random variable `f : Ω → ZMod 2` factors deterministically
  through a measurable observation `view : Ω → γ` into a finite space `γ`, then its conditional
  entropy vanishes and `mutualInfoRV f view P ≠ 0`.

All proofs rely solely on standard Lean axioms.

## Main declarations

* `ProbabilityTheory.measure_eq_half_of_involution`: equiprobability `μ.toMeasure (f ⁻¹' {0}) = 2⁻¹`
  under a `μ`-preserving involution flipping `f : Ω → ZMod 2`.
* `ProbabilityTheory.indepFun_of_involution`: statistical independence `IndepFun f view μ.toMeasure`
  of `f` and any `Φ`-invariant observation `view`.
* `InformationTheory.mutualInfoRV_eq_zero_of_involution`: vanishing mutual information
  `mutualInfoRV f view μ.toMeasure = 0` under a `μ`-preserving, `view`-preserving, `f`-flipping
  bijection.
* `InformationTheory.mutualInfoRV_ne_zero_of_factor_through`: non-vanishing mutual information
  `mutualInfoRV f view P ≠ 0` when an equiprobable binary random variable factors through `view`.
* `InformationTheory.exists_involution_mutualInfoRV_zero_and_ne_zero`: non-vacuity witness on
  `ZMod 2 × ZMod 2` exhibiting both zero and non-zero mutual information.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

private lemma zmod2_add_one_eq_one_iff (a : ZMod 2) : a + 1 = 1 ↔ a = 0 := by
  revert a; decide

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma measure_preimage_equiv_eq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : PMF Ω) (Φ : Ω ≃ Ω) (hμ : ∀ ω, μ (Φ ω) = μ ω)
    (A : Set Ω) :
    μ.toMeasure (Φ ⁻¹' A) = μ.toMeasure A := by
  classical
  let _ := Fintype.ofFinite Ω
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  have hsum : (∑ ω : Ω, (Φ ⁻¹' A).indicator μ ω) = ∑ ω : Ω, A.indicator μ (Φ ω) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_preimage, hμ ω]
  rw [hsum]
  exact Φ.sum_comp (A.indicator μ)

private lemma measure_inter_half_of_involution {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : PMF Ω) (Φ : Ω ≃ Ω) (hμ : ∀ ω, μ (Φ ω) = μ ω)
    (f : Ω → ZMod 2) (hf : ∀ ω, f (Φ ω) = f ω + 1)
    (u : Set Ω) (hu : MeasurableSet u) (hu_inv : ∀ ω, ω ∈ Φ ⁻¹' u ↔ ω ∈ u) :
    μ.toMeasure (f ⁻¹' {0} ∩ u) = μ.toMeasure (f ⁻¹' {1} ∩ u) ∧
      μ.toMeasure (f ⁻¹' {0} ∩ u) * 2 = μ.toMeasure u := by
  classical
  have hpre : Φ ⁻¹' (f ⁻¹' {1} ∩ u) = f ⁻¹' {0} ∩ u := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, hf ω,
      zmod2_add_one_eq_one_iff]
    exact and_congr_right fun _ ↦ hu_inv ω
  have heq : μ.toMeasure (f ⁻¹' {0} ∩ u) = μ.toMeasure (f ⁻¹' {1} ∩ u) := by
    rw [← hpre, measure_preimage_equiv_eq μ Φ hμ]
  have hdisj : Disjoint (f ⁻¹' {0} ∩ u) (f ⁻¹' {1} ∩ u) :=
    Set.disjoint_left.mpr fun ω h0 h1 ↦ zero_ne_one (h0.1.symm.trans h1.1)
  have hunion : (f ⁻¹' {0} ∩ u) ∪ (f ⁻¹' {1} ∩ u) = u := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff]
    rcases zmod2_cases (f ω) with h | h <;> simp [h]
  have hadd : μ.toMeasure (f ⁻¹' {0} ∩ u) + μ.toMeasure (f ⁻¹' {1} ∩ u) = μ.toMeasure u := by
    rw [← measure_union hdisj ((Measurable.of_discrete (measurableSet_singleton 1)).inter hu),
      hunion]
  exact ⟨heq, by rw [mul_two, ← hadd, heq]⟩

namespace ProbabilityTheory

/-- If a bijection `Φ : Ω ≃ Ω` preserves `μ : PMF Ω` and flips `f : Ω → ZMod 2` via
`f (Φ ω) = f ω + 1`, then `μ.toMeasure (f ⁻¹' {0}) = 2⁻¹`. -/
theorem measure_eq_half_of_involution {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : PMF Ω) (Φ : Ω ≃ Ω) (hμ : ∀ ω, μ (Φ ω) = μ ω)
    (f : Ω → ZMod 2) (hf : ∀ ω, f (Φ ω) = f ω + 1) :
    μ.toMeasure (f ⁻¹' {0}) = 2⁻¹ := by
  have h2 := (measure_inter_half_of_involution μ Φ hμ f hf Set.univ MeasurableSet.univ
    (fun _ ↦ Iff.rfl)).2
  simp only [Set.inter_univ, measure_univ] at h2
  calc μ.toMeasure (f ⁻¹' {0}) = (μ.toMeasure (f ⁻¹' {0}) * 2) * 2⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    _ = 2⁻¹ := by rw [h2, one_mul]

/-- If a bijection `Φ : Ω ≃ Ω` preserves `μ : PMF Ω`, preserves an observation `view : Ω → β`, and
flips a binary random variable `f : Ω → ZMod 2` via `f (Φ ω) = f ω + 1`, then `f` and `view` are
statistically independent under `μ.toMeasure`. -/
theorem indepFun_of_involution {Ω β : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace β]
    (μ : PMF Ω) (Φ : Ω ≃ Ω) (hμ : ∀ ω, μ (Φ ω) = μ ω)
    (f : Ω → ZMod 2) (view : Ω → β)
    (hf : ∀ ω, f (Φ ω) = f ω + 1) (hview : ∀ ω, view (Φ ω) = view ω) :
    IndepFun f view μ.toMeasure := by
  classical
  rw [IndepFun_iff]
  rintro s t ⟨s', _, rfl⟩ ⟨t', ht', rfl⟩
  have hmeas_V : MeasurableSet (view ⁻¹' t') := ht'.preimage Measurable.of_discrete
  obtain ⟨h01_V, h2_V⟩ := measure_inter_half_of_involution μ Φ hμ f hf
    (view ⁻¹' t') hmeas_V fun ω ↦ by simp [hview ω]
  obtain ⟨h01_U, _⟩ := measure_inter_half_of_involution μ Φ hμ f hf
    Set.univ MeasurableSet.univ fun _ ↦ Iff.rfl
  have h0_U : μ.toMeasure (f ⁻¹' {0}) = 2⁻¹ := measure_eq_half_of_involution μ Φ hμ f hf
  have h1_U : μ.toMeasure (f ⁻¹' {1}) = 2⁻¹ := Eq.trans (by simpa using h01_U.symm) h0_U
  have h0_V : μ.toMeasure (f ⁻¹' {0} ∩ view ⁻¹' t') =
      μ.toMeasure (f ⁻¹' {0}) * μ.toMeasure (view ⁻¹' t') := by
    rw [h0_U]
    calc μ.toMeasure (f ⁻¹' {0} ∩ view ⁻¹' t')
        = (μ.toMeasure (f ⁻¹' {0} ∩ view ⁻¹' t') * 2) * 2⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ = 2⁻¹ * μ.toMeasure (view ⁻¹' t') := by rw [h2_V, mul_comm]
  have h1_V : μ.toMeasure (f ⁻¹' {1} ∩ view ⁻¹' t') =
      μ.toMeasure (f ⁻¹' {1}) * μ.toMeasure (view ⁻¹' t') := by
    rw [h1_U, ← h0_U, ← h01_V, h0_V]
  by_cases h0 : (0 : ZMod 2) ∈ s' <;> by_cases h1 : (1 : ZMod 2) ∈ s'
  · have hsU : s' = Set.univ := by ext x; rcases zmod2_cases x with rfl | rfl <;> simp [h0, h1]
    simp [hsU]
  · have hs0 : s' = {0} := by ext x; rcases zmod2_cases x with rfl | rfl <;> simp [h0, h1]
    rw [hs0]; exact h0_V
  · have hs1 : s' = {1} := by ext x; rcases zmod2_cases x with rfl | rfl <;> simp [h0, h1]
    rw [hs1]; exact h1_V
  · have hsE : s' = ∅ := by ext x; rcases zmod2_cases x with rfl | rfl <;> simp [h0, h1]
    simp [hsE]

end ProbabilityTheory

namespace InformationTheory

/-- If a bijection `Φ : Ω ≃ Ω` preserves `μ : PMF Ω`, preserves `view : Ω → β`, and flips
`f : Ω → ZMod 2` via `f (Φ ω) = f ω + 1`, then `mutualInfoRV f view μ.toMeasure = 0`. -/
theorem mutualInfoRV_eq_zero_of_involution {Ω β : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace β]
    (μ : PMF Ω) (Φ : Ω ≃ Ω) (hμ : ∀ ω, μ (Φ ω) = μ ω)
    (f : Ω → ZMod 2) (view : Ω → β) (hview_meas : AEMeasurable view μ.toMeasure)
    (hf : ∀ ω, f (Φ ω) = f ω + 1) (hview : ∀ ω, view (Φ ω) = view ω) :
    mutualInfoRV f view μ.toMeasure = 0 :=
  (mutualInfoRV_eq_zero_iff_indepFun
    Measurable.of_discrete.aemeasurable hview_meas).mpr
    (ProbabilityTheory.indepFun_of_involution μ Φ hμ f view hf hview)

/-- If an equiprobable binary random variable `f : Ω → ZMod 2` (`P (f ⁻¹' {0}) = 2⁻¹`) factors
deterministically through a measurable observation `view : Ω → γ` (`f = g ∘ view`), then
`mutualInfoRV f view P ≠ 0`. -/
theorem mutualInfoRV_ne_zero_of_factor_through {Ω γ : Type*} [MeasurableSpace Ω]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ZMod 2) (view : Ω → γ) (hv : Measurable view) (g : γ → ZMod 2)
    (hfac : f = g ∘ view) (h0 : P (f ⁻¹' {0}) = 2⁻¹) :
    mutualInfoRV f view P ≠ 0 := by
  let _ := Fintype.ofFinite γ
  have hf_meas : Measurable f := by rw [hfac]; exact Measurable.of_discrete.comp hv
  have hv_meas : AEMeasurable view P := hv.aemeasurable
  have hcond : condEntropyRVReal f view P = 0 := by
    rw [hfac]; exact condEntropyRVReal_comp_self Measurable.of_discrete hv_meas
  have h1 : P (f ⁻¹' {1}) = 2⁻¹ := by
    have hunion : (f ⁻¹' {0}) ∪ (f ⁻¹' {1}) = Set.univ := by
      ext ω; rcases zmod2_cases (f ω) with h | h <;> simp [h]
    have hdisj : Disjoint (f ⁻¹' {0}) (f ⁻¹' {1}) :=
      Set.disjoint_left.mpr fun ω ha hb ↦ zero_ne_one (ha.symm.trans hb)
    have hadd : P (f ⁻¹' {0}) + P (f ⁻¹' {1}) = 1 := by
      rw [← measure_union hdisj (hf_meas (measurableSet_singleton 1)), hunion, measure_univ]
    rw [h0] at hadd
    exact (ENNReal.add_right_inj (ENNReal.inv_ne_top.mpr (by norm_num : (2 : ℝ≥0∞) ≠ 0))).mp
      (hadd.trans (ENNReal.inv_two_add_inv_two : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1).symm)
  have hent : shannonEntropyRVReal f P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hr0 : (P.map f).real {0} = 1 / 2 := by
      rw [Measure.real, Measure.map_apply hf_meas (measurableSet_singleton 0), h0]; simp [one_div]
    have hr1 : (P.map f).real {1} = 1 / 2 := by
      rw [Measure.real, Measure.map_apply hf_meas (measurableSet_singleton 1), h1]; simp [one_div]
    rw [hr0, hr1]
    simp only [Real.negMulLog_def, one_div, Real.log_inv]
    ring
  have htoReal : (mutualInfoRV f view P).toReal = Real.log 2 := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hf_meas.aemeasurable hv_meas, hent, hcond,
      sub_zero]
  intro hzero
  rw [hzero, ENNReal.toReal_zero] at htoReal
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Non-vacuity witness on `ZMod 2 × ZMod 2`: under the uniform distribution, flipping the first
coordinate preserves the second coordinate (giving zero mutual information), whereas observing the
first coordinate directly yields non-zero mutual information. -/
theorem exists_involution_mutualInfoRV_zero_and_ne_zero :
    ∃ (μ : PMF (ZMod 2 × ZMod 2)) (Φ : (ZMod 2 × ZMod 2) ≃ (ZMod 2 × ZMod 2))
      (f view view' : ZMod 2 × ZMod 2 → ZMod 2),
      (∀ ω, μ (Φ ω) = μ ω) ∧ (∀ ω, f (Φ ω) = f ω + 1) ∧ (∀ ω, view (Φ ω) = view ω) ∧
      (∃ g : ZMod 2 → ZMod 2, f = g ∘ view') ∧
      μ.toMeasure (f ⁻¹' {0}) = 2⁻¹ ∧
      mutualInfoRV f view μ.toMeasure = 0 ∧
      mutualInfoRV f view' μ.toMeasure ≠ 0 := by
  classical
  let μ : PMF (ZMod 2 × ZMod 2) := PMF.uniformFintype (ZMod 2 × ZMod 2)
  have hinv : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
  let Φ : (ZMod 2 × ZMod 2) ≃ (ZMod 2 × ZMod 2) :=
    { toFun := fun p ↦ (p.1 + 1, p.2)
      invFun := fun p ↦ (p.1 + 1, p.2)
      left_inv := fun p ↦ Prod.ext (hinv p.1) rfl
      right_inv := fun p ↦ Prod.ext (hinv p.1) rfl }
  let f : ZMod 2 × ZMod 2 → ZMod 2 := Prod.fst
  let view : ZMod 2 × ZMod 2 → ZMod 2 := Prod.snd
  let view' : ZMod 2 × ZMod 2 → ZMod 2 := Prod.fst
  have hμ : ∀ ω, μ (Φ ω) = μ ω := fun ω ↦ by
    simp only [μ, PMF.uniformFintype_apply]
  have hf : ∀ ω, f (Φ ω) = f ω + 1 := fun _ ↦ rfl
  have hview : ∀ ω, view (Φ ω) = view ω := fun _ ↦ rfl
  have h0 : μ.toMeasure (f ⁻¹' {0}) = 2⁻¹ :=
    ProbabilityTheory.measure_eq_half_of_involution μ Φ hμ f hf
  refine ⟨μ, Φ, f, view, view', hμ, hf, hview, ⟨id, rfl⟩, h0, ?_, ?_⟩
  · exact mutualInfoRV_eq_zero_of_involution μ Φ hμ f view
      Measurable.of_discrete.aemeasurable hf hview
  · exact mutualInfoRV_ne_zero_of_factor_through μ.toMeasure f view'
      Measurable.of_discrete id rfl h0

end InformationTheory

end
