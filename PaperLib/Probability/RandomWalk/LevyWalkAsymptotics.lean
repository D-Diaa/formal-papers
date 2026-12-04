module

public import PaperLib.Probability.RandomWalk.IntermittentSearch
public import PaperLib.Probability.RandomWalk.LevyWalk
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Wald Identities, Moments, Asymptotics, and Cauchy Laws for Truncated Lévy Walks

This module develops three reusable components for intermittent additive walks and continuous
truncated Lévy step-length distributions under standard Lean axioms:

1. **Wald's identity for intermittent additive walks** (`meanDetectionTime_additivePath_eq_mul`,
   `meanExitBallTime_additivePath_eq_mul`): for i.i.d. increments independent of the initial
   position and a measurable step cost, the mean total cost up to target detection or ball exit
   equals the mean step count times the mean single-step cost.
2. **Exact moments, variance, asymptotic scaling, and Cauchy CDF / tail laws** for
   `levyStepLenMeasure μ lmax`: closed-form first and second moments, variance identity, two-sided
   asymptotic scaling bounds as `L → ∞`, exact Cauchy (`μ = 2`) CDF and tail probabilities, and
   general power-law tail bounds.
3. **Concrete witnesses** (`levyMoment_cauchy_two_witness`, `wald_additivePath_dirac_witness`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Wald's Identity for Intermittent Additive Walks -/

section WaldAdditiveWalk

private lemma indepFun_pair_prefix_step {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x₀ : Ω → β} {V : ℕ → Ω → α}
    (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s)) (hindepV : iIndepFun V P)
    (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P) (s : ℕ) :
    IndepFun (fun ω ↦ (x₀ ω, fun j : Fin s ↦ V j.1 ω)) (V s) P := by
  let Y : Ω → Fin s → α := fun ω j ↦ V j.1 ω
  let Z : Ω → α := V s
  have hY : Measurable Y := measurable_pi_iff.mpr fun j ↦ hV j.1
  have hZ : Measurable Z := hV s
  have hYZ : IndepFun Y Z P := by
    have hfin := hindepV.indepFun_finset (Finset.range s) {s}
      (by simp [Finset.disjoint_singleton_right]) hV
    let φ : (↥(Finset.range s) → α) → Fin s → α := fun g j ↦ g ⟨j.1, Finset.mem_range.mpr j.2⟩
    let ψ : (↥({s} : Finset ℕ) → α) → α := fun g ↦ g ⟨s, Finset.mem_singleton_self s⟩
    exact hfin.comp (φ := φ) (ψ := ψ) (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
      (measurable_pi_apply _)
  have hxYZ : IndepFun x₀ (fun ω ↦ (Y ω, Z ω)) P :=
    hindep₀.comp measurable_id
      ((measurable_pi_iff.mpr fun j : Fin s ↦ measurable_pi_apply j.1).prodMk
        (measurable_pi_apply s))
  have hxY : IndepFun x₀ Y P := hxYZ.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (hx₀.prodMk hY).aemeasurable hZ.aemeasurable]
  have hmap_xYZ : P.map (fun ω ↦ (x₀ ω, (Y ω, Z ω))) =
      (P.map x₀).prod ((P.map Y).prod (P.map Z)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx₀.aemeasurable
          (hY.prodMk hZ).aemeasurable).mp hxYZ,
      (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hYZ]
  have hmap_xY : P.map (fun ω ↦ (x₀ ω, Y ω)) = (P.map x₀).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hx₀.aemeasurable hY.aemeasurable).mp hxY
  have h_assoc : P.map (fun ω ↦ ((x₀ ω, Y ω), Z ω)) =
      (P.map (fun ω ↦ (x₀ ω, (Y ω, Z ω)))).map MeasurableEquiv.prodAssoc.symm := by
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hx₀.prodMk (hY.prodMk hZ))]; rfl
  have : IsProbabilityMeasure (P.map x₀) :=
    (Measure.isProbabilityMeasure_map_iff hx₀.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [h_assoc, hmap_xYZ, hmap_xY,
    (measurePreserving_prodAssoc (P.map x₀) (P.map Y) (P.map Z)).symm.map_eq]

private lemma wald_of_prefix_events_of_ae_ne_top {α β Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → β} {V : ℕ → Ω → α} {ν : Measure α} (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s))
    (hindepV : iIndepFun V P) (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P)
    (hlaw : ∀ s, HasLaw (V s) ν P) {c : α → ℝ≥0∞} (hc : Measurable c)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hpre : ∀ s : ℕ, ∃ E : Set (β × (Fin s → α)), MeasurableSet E ∧
      {ω | (s : WithTop ℕ) < τ ω} = (fun ω ↦ (x₀ ω, fun j : Fin s ↦ V j.1 ω)) ⁻¹' E) :
    meanDetectionTime P (fun s ω ↦ c (V s ω)) τ =
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P) * ∫⁻ v, c v ∂ν := by
  have hcost : ∀ s, Measurable (fun ω ↦ c (V s ω)) := fun s ↦ hc.comp (hV s)
  rw [meanDetectionTime_eq_tsum_setLIntegral_of_ae_ne_top P hcost hτ hfin,
    MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt P hτ, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun s ↦ ?_
  obtain ⟨E, hE, hEs⟩ := hpre s
  have hind := indepFun_pair_prefix_step hx₀ hV hindepV hindep₀ s
  have hE_ind : Measurable (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hE
  have hind_ind := hind.comp hE_ind hc
  have hmeas_ind : Measurable (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (x₀ ω, fun j : Fin s ↦ V j.1 ω)) :=
    hE_ind.comp (hx₀.prodMk (measurable_pi_iff.mpr fun j ↦ hV j.1))
  have hset_meas : MeasurableSet {ω | (s : WithTop ℕ) < τ ω} :=
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (s : WithTop ℕ))).preimage hτ
  have hind_eq : ∀ ω, {ω' | (s : WithTop ℕ) < τ ω'}.indicator (fun ω' ↦ c (V s ω')) ω =
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ ω, fun j : Fin s ↦ V j.1 ω) * c (V s ω) := by
    intro ω
    have hmem : ω ∈ {ω' | (s : WithTop ℕ) < τ ω'} ↔ (x₀ ω, fun j : Fin s ↦ V j.1 ω) ∈ E := by
      rw [hEs]; rfl
    by_cases h : ω ∈ {ω' | (s : WithTop ℕ) < τ ω'}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h), one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h), zero_mul]
  rw [← lintegral_indicator hset_meas]
  simp_rw [hind_eq]
  rw [show (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ ω, fun j : Fin s ↦ V j.1 ω) * c (V s ω)) =
      (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ ω, fun j : Fin s ↦ V j.1 ω)) *
        (fun ω ↦ c (V s ω)) from rfl,
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hmeas_ind (hcost s) hind_ind]
  have h1 : (∫⁻ ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ ω, fun j : Fin s ↦ V j.1 ω) ∂P) =
      P {ω | (s : WithTop ℕ) < τ ω} := by
    have hfun : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x₀ ω, fun j : Fin s ↦ V j.1 ω)) =
        {ω | (s : WithTop ℕ) < τ ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by ext ω; rw [hEs]; rfl
    rw [hfun, lintegral_indicator hset_meas, setLIntegral_one]
  rw [h1, ← (hlaw s).map_eq, lintegral_map hc (hV s)]

private lemma lintegral_eq_top_of_eq_top_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} {f : Ω → ℝ≥0∞} (hs : MeasurableSet s) (hP : P s ≠ 0) (hf : ∀ ω ∈ s, f ω = ⊤) :
    ∫⁻ ω, f ω ∂P = ⊤ :=
  top_unique <| calc (⊤ : ℝ≥0∞) = ⊤ * P s := (ENNReal.top_mul hP).symm
    _ = ∫⁻ _ in s, (⊤ : ℝ≥0∞) ∂P := (setLIntegral_const _ ⊤).symm
    _ = ∫⁻ ω in s, f ω ∂P := setLIntegral_congr_fun hs fun ω hω ↦ (hf ω hω).symm
    _ ≤ ∫⁻ ω, f ω ∂P := setLIntegral_le_lintegral _ _

private lemma wald_of_prefix_events {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x₀ : Ω → β} {V : ℕ → Ω → α}
    {ν : Measure α} (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s)) (hindepV : iIndepFun V P)
    (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P) (hlaw : ∀ s, HasLaw (V s) ν P)
    {c : α → ℝ≥0∞} (hc : Measurable c) (hc_pos : 0 < ∫⁻ v, c v ∂ν)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    (hpre : ∀ s : ℕ, ∃ E : Set (β × (Fin s → α)), MeasurableSet E ∧
      {ω | (s : WithTop ℕ) < τ ω} = (fun ω ↦ (x₀ ω, fun j : Fin s ↦ V j.1 ω)) ⁻¹' E) :
    meanDetectionTime P (fun s ω ↦ c (V s ω)) τ =
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P) * ∫⁻ v, c v ∂ν := by
  by_cases htop : P {ω | τ ω = ⊤} = 0
  · exact wald_of_prefix_events_of_ae_ne_top hx₀ hV hindepV hindep₀ hlaw hc hτ
      (by rw [ae_iff]; simpa using htop) hpre
  · have hset : MeasurableSet {ω | τ ω = ⊤} := hτ (measurableSet_singleton ⊤)
    have htop_eq : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top
    rw [meanDetectionTime_def,
      lintegral_eq_top_of_eq_top_on hset htop fun ω hω ↦ detectionTime_top _ hω,
      lintegral_eq_top_of_eq_top_on hset htop fun ω hω ↦ by rw [hω, htop_eq],
      ENNReal.top_mul hc_pos.ne']

private lemma additivePath_zero_eq_fin_sum {α : Type*} [AddCommMonoid α] (v : ℕ → α) {j s : ℕ}
    (hj : j ≤ s) :
    additivePath (0 : α) v j = ∑ k : Fin s, if k.1 < j then v k.1 else 0 := by
  rw [additivePath_def, zero_add]
  have hsub : (Finset.univ.filter fun k : Fin s ↦ k.1 < j).image Fin.val = Finset.range j := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ hk, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hj⟩, hm, rfl⟩⟩
  rw [← Finset.sum_filter, ← Finset.sum_image (f := v) (g := Fin.val)
    (fun _ _ _ _ h ↦ Fin.ext h), hsub]

private lemma measurable_prefix_sum {α β : Type*} [AddCommMonoid α] [MeasurableSpace α]
    [MeasurableAdd₂ α] [MeasurableSpace β] (s : ℕ) (j : Fin (s + 1)) :
    Measurable (fun p : β × (Fin s → α) ↦ ∑ k : Fin s, if k.1 < j.1 then p.2 k else 0) := by
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  by_cases hk : k.1 < j.1
  · simp only [hk, ↓reduceIte]; exact (measurable_pi_apply k).comp measurable_snd
  · simp only [hk, ↓reduceIte]; exact measurable_const

private lemma measurable_additivePath_proj {α β Ω : Type*} [AddCommMonoid α] [MeasurableSpace α]
    [MeasurableAdd₂ α] [AddCommMonoid β] [MeasurableSpace β] [MeasurableAdd₂ β]
    [MeasurableSpace Ω] {x₀ : Ω → β} {V : ℕ → Ω → α} {f : α → β} (hx₀ : Measurable x₀)
    (hV : ∀ s, Measurable (V s)) (hf : Measurable f) (n : ℕ) :
    Measurable (fun ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) n)) := by
  have hsum : Measurable (fun ω ↦ additivePath (0 : α) (fun s ↦ V s ω) n) := by
    simp_rw [additivePath_def, zero_add]
    exact Finset.measurable_sum (Finset.range n) fun s _ ↦ hV s
  exact hx₀.add (hf.comp hsum)

private lemma prefix_event_detectionStep {α β Ω : Type*} [AddCommMonoid α] [MeasurableSpace α]
    [MeasurableAdd₂ α] [AddCommMonoid β] [MeasurableSpace β] [MeasurableAdd₂ β]
    {x₀ : Ω → β} {V : ℕ → Ω → α} {f : α → β} {A : Set β} (hf : Measurable f)
    (hA : MeasurableSet A) (s : ℕ) :
    ∃ E : Set (β × (Fin s → α)), MeasurableSet E ∧
      {ω | (s : WithTop ℕ) < detectionStep
        (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun k ↦ V k ω) m)) A ω} =
        (fun ω ↦ (x₀ ω, fun j : Fin s ↦ V j.1 ω)) ⁻¹' E := by
  refine ⟨⋂ j : Fin (s + 1), (fun p : β × (Fin s → α) ↦
        p.1 + f (∑ k : Fin s, if k.1 < j.1 then p.2 k else 0)) ⁻¹' Aᶜ,
    MeasurableSet.iInter fun j ↦
      (measurable_fst.add (hf.comp (measurable_prefix_sum s j))) hA.compl, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff]
  rw [← not_le, detectionStep_le_iff, not_exists]
  constructor
  · intro h j
    have hj : j.1 ≤ s := Nat.lt_succ_iff.mp j.2
    have hnot := h j.1; rw [not_and] at hnot
    simpa [additivePath_zero_eq_fin_sum (fun k ↦ V k ω) hj] using hnot hj
  · intro h j ⟨hj, hmem⟩
    exact h ⟨j, Nat.lt_succ_of_le hj⟩
      (by simpa [additivePath_zero_eq_fin_sum (fun k ↦ V k ω) hj] using hmem)

private lemma prefix_event_exitBallStep {α β Ω : Type*} [AddCommMonoid α] [MeasurableSpace α]
    [MeasurableAdd₂ α] [AddCommMonoid β] [PseudoMetricSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] [SecondCountableTopology β] [MeasurableAdd₂ β]
    {x₀ : Ω → β} {V : ℕ → Ω → α} {f : α → β} (hf : Measurable f) (r : ℝ) (s : ℕ) :
    ∃ E : Set (β × (Fin s → α)), MeasurableSet E ∧
      {ω | (s : WithTop ℕ) < exitBallStep
        (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun k ↦ V k ω) m)) r ω} =
        (fun ω ↦ (x₀ ω, fun j : Fin s ↦ V j.1 ω)) ⁻¹' E := by
  refine ⟨⋂ j : Fin (s + 1), (fun p : β × (Fin s → α) ↦
        dist (p.1 + f (∑ k : Fin s, if k.1 < j.1 then p.2 k else 0)) (p.1 + f 0)) ⁻¹' Set.Iio r,
    MeasurableSet.iInter fun j ↦ ((measurable_fst.add (hf.comp (measurable_prefix_sum s j))).dist
      (measurable_fst.add measurable_const)) measurableSet_Iio, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter, Set.mem_Iio]
  rw [← not_le, exitBallStep_le_iff, not_exists]
  constructor
  · intro h j
    have hj : j.1 ≤ s := Nat.lt_succ_iff.mp j.2
    have hnot := h j.1; rw [not_and, not_le] at hnot
    simpa [additivePath_zero_eq_fin_sum (fun k ↦ V k ω) hj] using hnot hj
  · intro h j ⟨hj, hge⟩
    have hj' := h ⟨j, Nat.lt_succ_of_le hj⟩
    exact not_lt.mpr hge (by simpa [additivePath_zero_eq_fin_sum (fun k ↦ V k ω) hj] using hj')

/-- **Wald's identity for intermittent additive walks (a.s. finite detection step).** -/
theorem meanDetectionTime_additivePath_eq_mul_of_ae_ne_top {α β Ω : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α] [AddCommMonoid β] [MeasurableSpace β]
    [MeasurableAdd₂ β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → β} {V : ℕ → Ω → α} {ν : Measure α} {f : α → β} {c : α → ℝ≥0∞} {A : Set β}
    (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s)) (hf : Measurable f)
    (hindepV : iIndepFun V P) (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P)
    (hlaw : ∀ s, HasLaw (V s) ν P) (hc : Measurable c) (hA : MeasurableSet A)
    (hfin : ∀ᵐ ω ∂P, detectionStep
      (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) A ω ≠ ⊤) :
    meanDetectionTime P (fun s ω ↦ c (V s ω))
      (detectionStep (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) A) =
    meanDetectionStep P (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) A *
      ∫⁻ v, c v ∂ν := by
  rw [meanDetectionStep_def]
  exact wald_of_prefix_events_of_ae_ne_top hx₀ hV hindepV hindep₀ hlaw hc
    (measurable_detectionStep (measurable_additivePath_proj hx₀ hV hf) hA) hfin
    (prefix_event_detectionStep hf hA)

/-- **Wald's identity for intermittent additive walks.**
Under a strictly positive mean step cost `0 < ∫⁻ v, c v ∂ν`, the expected detection time equals
the mean detection step times `∫⁻ v, c v ∂ν`. -/
theorem meanDetectionTime_additivePath_eq_mul {α β Ω : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α] [AddCommMonoid β] [MeasurableSpace β]
    [MeasurableAdd₂ β] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → β} {V : ℕ → Ω → α} {ν : Measure α} {f : α → β} {c : α → ℝ≥0∞} {A : Set β}
    (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s)) (hf : Measurable f)
    (hindepV : iIndepFun V P) (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P)
    (hlaw : ∀ s, HasLaw (V s) ν P) (hc : Measurable c) (hc_pos : 0 < ∫⁻ v, c v ∂ν)
    (hA : MeasurableSet A) :
    meanDetectionTime P (fun s ω ↦ c (V s ω))
      (detectionStep (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) A) =
    meanDetectionStep P (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) A *
      ∫⁻ v, c v ∂ν := by
  rw [meanDetectionStep_def]
  exact wald_of_prefix_events hx₀ hV hindepV hindep₀ hlaw hc hc_pos
    (measurable_detectionStep (measurable_additivePath_proj hx₀ hV hf) hA)
    (prefix_event_detectionStep hf hA)

/-- **Wald's identity for ball exit times of additive walks (a.s. finite exit step).** -/
theorem meanExitBallTime_additivePath_eq_mul_of_ae_ne_top {α β Ω : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α] [AddCommMonoid β] [PseudoMetricSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] [MeasurableAdd₂ β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x₀ : Ω → β} {V : ℕ → Ω → α}
    {ν : Measure α} {f : α → β} {c : α → ℝ≥0∞} (r : ℝ)
    (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s)) (hf : Measurable f)
    (hindepV : iIndepFun V P) (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P)
    (hlaw : ∀ s, HasLaw (V s) ν P) (hc : Measurable c)
    (hfin : ∀ᵐ ω ∂P, exitBallStep
      (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) r ω ≠ ⊤) :
    meanDetectionTime P (fun s ω ↦ c (V s ω))
      (exitBallStep (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) r) =
    meanExitBallTime P (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) r *
      ∫⁻ v, c v ∂ν := by
  rw [meanExitBallTime_def]
  exact wald_of_prefix_events_of_ae_ne_top hx₀ hV hindepV hindep₀ hlaw hc
    (measurable_exitBallStep (measurable_additivePath_proj hx₀ hV hf) r) hfin
    (prefix_event_exitBallStep hf r)

/-- **Wald's identity for ball exit times of additive walks.** -/
theorem meanExitBallTime_additivePath_eq_mul {α β Ω : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α] [AddCommMonoid β] [PseudoMetricSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] [MeasurableAdd₂ β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x₀ : Ω → β} {V : ℕ → Ω → α}
    {ν : Measure α} {f : α → β} {c : α → ℝ≥0∞} (r : ℝ)
    (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s)) (hf : Measurable f)
    (hindepV : iIndepFun V P) (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P)
    (hlaw : ∀ s, HasLaw (V s) ν P) (hc : Measurable c) (hc_pos : 0 < ∫⁻ v, c v ∂ν) :
    meanDetectionTime P (fun s ω ↦ c (V s ω))
      (exitBallStep (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) r) =
    meanExitBallTime P (fun m ω ↦ x₀ ω + f (additivePath (0 : α) (fun s ↦ V s ω) m)) r *
      ∫⁻ v, c v ∂ν := by
  rw [meanExitBallTime_def]
  exact wald_of_prefix_events hx₀ hV hindepV hindep₀ hlaw hc hc_pos
    (measurable_exitBallStep (measurable_additivePath_proj hx₀ hV hf) r)
    (prefix_event_exitBallStep hf r)

end WaldAdditiveWalk

/-! ### 2. Exact Moments, Variance, Asymptotics, and Cauchy CDF for Truncated Lévy Steps -/

section MomentsAndAsymptotics

/-- The `k`-th raw moment of `levyStepLenMeasure μ lmax`. -/
def levyMoment (μ : ℝ) (lmax : ℝ≥0∞) (k : ℕ) : ℝ := ∫ ℓ, ℓ ^ k ∂(levyStepLenMeasure μ lmax)

/-- Definitional unfolding of `ProbabilityTheory.levyMoment`. -/
theorem levyMoment_def (μ : ℝ) (lmax : ℝ≥0∞) (k : ℕ) :
    levyMoment μ lmax k = ∫ ℓ, ℓ ^ k ∂(levyStepLenMeasure μ lmax) := (rfl)

/-- The variance of `levyStepLenMeasure μ lmax`. -/
def levyVariance (μ : ℝ) (lmax : ℝ≥0∞) : ℝ := variance id (levyStepLenMeasure μ lmax)

/-- Definitional unfolding of `ProbabilityTheory.levyVariance`. -/
theorem levyVariance_def (μ : ℝ) (lmax : ℝ≥0∞) :
    levyVariance μ lmax = variance id (levyStepLenMeasure μ lmax) := (rfl)

/-- Uniform bounds `(μ - 1) / μ ≤ levyNormConst μ lmax ≤ 1` for every `1 < μ` and `lmax`. -/
theorem levyNormConst_bounds {μ : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞) :
    (μ - 1) / μ ≤ levyNormConst μ lmax ∧ levyNormConst μ lmax ≤ 1 := by
  refine ⟨?_, levyNormConst_le_one hμ lmax⟩
  have hle : (levyTotalMass μ lmax).toReal ≤ (levyTotalMass μ ⊤).toReal :=
    (ENNReal.toReal_le_toReal (levyTotalMass_lt_top hμ lmax).ne
      (levyTotalMass_lt_top hμ ⊤).ne).mpr (levyTotalMass_le_top μ lmax)
  have hpos : 0 < (levyTotalMass μ lmax).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_levyTotalMass μ lmax)).ne'
      (levyTotalMass_lt_top hμ lmax).ne
  have htop_nn : 0 ≤ 1 + 1 / (μ - 1) := by
    have : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (by linarith); linarith
  have htop : (levyTotalMass μ ⊤).toReal = μ / (μ - 1) := by
    rw [levyTotalMass_top_eq hμ, ENNReal.toReal_ofReal htop_nn]
    field_simp [sub_ne_zero.mpr hμ.ne']; ring
  rw [levyNormConst_def, show (μ - 1) / μ = (μ / (μ - 1))⁻¹ by rw [inv_div], ← htop]
  exact inv_anti₀ hpos hle

/-- Variance identity `levyVariance μ (ofReal L) = M₂ - M₁ ^ 2` for `1 < μ` and `1 < L`. -/
theorem levyVariance_eq_sub_sq {μ L : ℝ} (hμ : 1 < μ) (hL : 1 < L) :
    levyVariance μ (ENNReal.ofReal L) =
      levyMoment μ (ENNReal.ofReal L) 2 - (levyMoment μ (ENNReal.ofReal L) 1) ^ 2 := by
  have : IsProbabilityMeasure (levyStepLenMeasure μ (ENNReal.ofReal L)) :=
    isProbabilityMeasure_levyStepLenMeasure hμ (ENNReal.ofReal L)
  have h1L : (1 : ℝ≥0∞) < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hL
  have hmem : MemLp (id : ℝ → ℝ) 2 (levyStepLenMeasure μ (ENNReal.ofReal L)) := by
    refine MemLp.of_bound aestronglyMeasurable_id L ?_
    filter_upwards [ae_pos_levyStepLenMeasure μ (ENNReal.ofReal L),
      ae_ofReal_lt_levyStepLenMeasure μ h1L] with ℓ h0 hlt
    rw [id_eq, Real.norm_of_nonneg h0.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt).le
  rw [levyVariance_def, variance_eq_sub hmem, levyMoment_def, levyMoment_def]; simp

private lemma levyMoment_ofReal_eq_mul_add {μ L : ℝ} (hL : 1 < L) (k : ℕ) :
    levyMoment μ (ENNReal.ofReal L) k =
      levyNormConst μ (ENNReal.ofReal L) *
        (1 / ((k : ℝ) + 1) + ∫ ℓ in (1 : ℝ)..L, ℓ ^ ((k : ℝ) - μ)) := by
  have hmeas : Measurable (fun ℓ ↦ ENNReal.ofReal (levyNormConst μ (ENNReal.ofReal L)) *
      levyStepRawDensity μ (ENNReal.ofReal L) ℓ) :=
    measurable_const.mul (measurable_levyStepRawDensity μ (ENNReal.ofReal L))
  have hlt_top : ∀ᵐ ℓ ∂volume, ENNReal.ofReal (levyNormConst μ (ENNReal.ofReal L)) *
      levyStepRawDensity μ (ENNReal.ofReal L) ℓ < ⊤ := Filter.Eventually.of_forall fun ℓ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (levyStepRawDensity_ne_top _ _ ℓ).lt_top
  rw [levyMoment_def, levyStepLenMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt_top]
  let g : ℝ → ℝ := fun ℓ ↦ (ENNReal.ofReal (levyNormConst μ (ENNReal.ofReal L)) *
    levyStepRawDensity μ (ENNReal.ofReal L) ℓ).toReal * ℓ ^ k
  change ∫ ℓ, g ℓ = _
  have hg_zero : ∀ ℓ ∉ Set.Ioc (0 : ℝ) L, g ℓ = 0 := by
    intro ℓ hℓ; simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hℓ; dsimp only [g]
    rcases hℓ with h0 | hgt
    · rw [levyStepRawDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h h0), mul_zero]; simp
    · have hle : ENNReal.ofReal L ≤ ENNReal.ofReal ℓ := ENNReal.ofReal_le_ofReal hgt.le
      rw [levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
        ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hle h), mul_zero]; simp
  have hg_Ioc01 : Set.EqOn g (fun ℓ ↦ levyNormConst μ (ENNReal.ofReal L) * ℓ ^ k)
      (Set.Ioc (0 : ℝ) 1) := fun ℓ hℓ ↦ by
    dsimp only [g]
    rw [levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.1 h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hℓ.2), mul_one,
      ENNReal.toReal_ofReal (levyNormConst_nonneg _ _)]
  have hg_Ioo1L : Set.EqOn g (fun ℓ ↦ levyNormConst μ (ENNReal.ofReal L) * ℓ ^ ((k : ℝ) - μ))
      (Set.Ioo (1 : ℝ) L) := fun ℓ hℓ ↦ by
    have hof : ENNReal.ofReal ℓ < ENNReal.ofReal L :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hℓ.2
    have hℓ0 : 0 < ℓ := by linarith [hℓ.1]
    dsimp only [g]
    rw [levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [hℓ.1]),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.1 h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hof), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (levyNormConst_nonneg _ _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hℓ0.le (-μ)), mul_assoc]
    congr 1; rw [← Real.rpow_natCast ℓ k, ← Real.rpow_add hℓ0, sub_eq_neg_add]
  have hint01 : IntegrableOn g (Set.Ioc (0 : ℝ) 1) :=
    ((ContinuousOn.integrableOn_Icc (f := fun ℓ ↦ levyNormConst μ (ENNReal.ofReal L) * ℓ ^ k)
      (by fun_prop)).mono_set Set.Ioc_subset_Icc_self).congr_fun hg_Ioc01.symm measurableSet_Ioc
  have hint1L : IntegrableOn g (Set.Ioc (1 : ℝ) L) := by
    have hcont : ContinuousOn (fun ℓ : ℝ ↦ levyNormConst μ (ENNReal.ofReal L) * ℓ ^ ((k : ℝ) - μ))
        (Set.Icc 1 L) := continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun ℓ hℓ ↦ Or.inl (by linarith [hℓ.1]))
    exact ((hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      hg_Ioo1L.symm measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hIoc1L : ∫ ℓ in Set.Ioc (1 : ℝ) L, g ℓ =
      ∫ ℓ in Set.Ioc (1 : ℝ) L, levyNormConst μ (ENNReal.ofReal L) * ℓ ^ ((k : ℝ) - μ) := by
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hg_Ioo1L,
      ← integral_Ioc_eq_integral_Ioo]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero,
    ← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hL.le,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint01 hint1L,
    setIntegral_congr_fun measurableSet_Ioc hg_Ioc01, hIoc1L,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add,
    integral_pow]
  norm_num

/-- Exact first moment of `levyStepLenMeasure μ (ENNReal.ofReal L)` for `1 < L` and `μ ≠ 2`. -/
theorem levyFirstMoment_eq_of_ne_two {μ L : ℝ} (hL : 1 < L) (hμ2 : μ ≠ 2) :
    levyMoment μ (ENNReal.ofReal L) 1 =
      levyNormConst μ (ENNReal.ofReal L) * (1 / 2 + (L ^ (2 - μ) - 1) / (2 - μ)) := by
  rw [levyMoment_ofReal_eq_mul_add hL 1]
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 L := by rw [Set.uIcc_of_le hL.le]; intro h; linarith [h.1]
  rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num,
    integral_rpow (Or.inr ⟨fun h ↦ hμ2 (by linarith), h0⟩), Real.one_rpow,
    show (1 : ℝ) - μ + 1 = 2 - μ by ring]

/-- Exact first moment of the truncated Cauchy step-length law (`μ = 2`) for `1 < L`. -/
theorem levyFirstMoment_two_eq {L : ℝ} (hL : 1 < L) : levyMoment 2 (ENNReal.ofReal L) 1 =
    levyNormConst 2 (ENNReal.ofReal L) * (1 / 2 + Real.log L) := by
  rw [levyMoment_ofReal_eq_mul_add hL 1]
  have hfun : (fun ℓ : ℝ ↦ ℓ ^ ((1 : ℝ) - 2)) = fun ℓ ↦ ℓ⁻¹ := by
    ext ℓ; rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, hfun, integral_inv_of_pos zero_lt_one
    (by linarith), div_one]

/-- Exact second moment of `levyStepLenMeasure μ (ENNReal.ofReal L)` for `1 < L` and `μ ≠ 3`. -/
theorem levySecondMoment_eq_of_ne_three {μ L : ℝ} (hL : 1 < L) (hμ3 : μ ≠ 3) :
    levyMoment μ (ENNReal.ofReal L) 2 =
      levyNormConst μ (ENNReal.ofReal L) * (1 / 3 + (L ^ (3 - μ) - 1) / (3 - μ)) := by
  rw [levyMoment_ofReal_eq_mul_add hL 2]
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 L := by rw [Set.uIcc_of_le hL.le]; intro h; linarith [h.1]
  rw [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num,
    integral_rpow (Or.inr ⟨fun h ↦ hμ3 (by linarith), h0⟩), Real.one_rpow,
    show (2 : ℝ) - μ + 1 = 3 - μ by ring]

/-- Exact second moment of `levyStepLenMeasure 3 (ENNReal.ofReal L)` for `1 < L`. -/
theorem levySecondMoment_three_eq {L : ℝ} (hL : 1 < L) : levyMoment 3 (ENNReal.ofReal L) 2 =
    levyNormConst 3 (ENNReal.ofReal L) * (1 / 3 + Real.log L) := by
  rw [levyMoment_ofReal_eq_mul_add hL 2]
  have hfun : (fun ℓ : ℝ ↦ ℓ ^ ((2 : ℝ) - 3)) = fun ℓ ↦ ℓ⁻¹ := by
    ext ℓ; rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one]
  rw [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num, hfun, integral_inv_of_pos zero_lt_one
    (by linarith), div_one]

private lemma rpow_moment_asymptotic_core {μ α a : ℝ} (hμ1 : 1 < μ) (hα : 0 < α) (ha : 0 ≤ a) :
    ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧ ∀ L ≥ L₀,
      c₁ * L ^ α ≤ levyNormConst μ (ENNReal.ofReal L) * (a + (L ^ α - 1) / α) ∧
      levyNormConst μ (ENNReal.ofReal L) * (a + (L ^ α - 1) / α) ≤ c₂ * L ^ α := by
  refine ⟨(μ - 1) / (2 * μ * α), a + 1 / α, max 2 ((2 : ℝ) ^ α⁻¹),
    by positivity, by positivity, lt_of_lt_of_le one_lt_two (le_max_left _ _), fun L hL ↦ ?_⟩
  have hLpow : 2 ≤ L ^ α := by
    calc (2 : ℝ) = ((2 : ℝ) ^ α⁻¹) ^ α := by
          rw [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ L ^ α := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL) hα.le
  obtain ⟨hClo, hChi⟩ := levyNormConst_bounds hμ1 (ENNReal.ofReal L)
  have hbr_lo : (1 / (2 * α)) * L ^ α ≤ a + (L ^ α - 1) / α := by
    have h2 : (L ^ α / 2) / α ≤ (L ^ α - 1) / α := div_le_div_of_nonneg_right (by linarith) hα.le
    have heq : (1 / (2 * α)) * L ^ α = (L ^ α / 2) / α := by field_simp [hα.ne']
    linarith
  have hbr_hi : a + (L ^ α - 1) / α ≤ (a + 1 / α) * L ^ α := by
    have h1 : (L ^ α - 1) / α ≤ (1 / α) * L ^ α := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) hα.le
    nlinarith
  have hlo_eq : (μ - 1) / (2 * μ * α) * L ^ α = ((μ - 1) / μ) * ((1 / (2 * α)) * L ^ α) := by
    field_simp [(by linarith : μ ≠ 0), hα.ne']
  have hhi := mul_le_mul hChi hbr_hi (le_trans (by positivity) hbr_lo) zero_le_one
  exact ⟨hlo_eq ▸ mul_le_mul hClo hbr_lo (by positivity) (levyNormConst_nonneg _ _), by linarith⟩

/-- Two-sided asymptotic scaling `Θ(L ^ (2 - μ))` of the first moment for `1 < μ < 2`. -/
theorem levyFirstMoment_asymptotic_of_lt_two {μ : ℝ} (hμ1 : 1 < μ) (hμ2 : μ < 2) :
    ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, c₁ * L ^ (2 - μ) ≤ levyMoment μ (ENNReal.ofReal L) 1 ∧
        levyMoment μ (ENNReal.ofReal L) 1 ≤ c₂ * L ^ (2 - μ) := by
  obtain ⟨c₁, c₂, L₀, hc₁, hc₂, hL₀, h⟩ :=
    rpow_moment_asymptotic_core hμ1 (sub_pos.mpr hμ2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ⟨c₁, c₂, L₀, hc₁, hc₂, hL₀, fun L hL ↦ by
    rw [levyFirstMoment_eq_of_ne_two (lt_of_lt_of_le hL₀ hL) hμ2.ne]; exact h L hL⟩

/-- Two-sided asymptotic scaling `Θ(Real.log L)` of the first moment for `μ = 2`. -/
theorem levyFirstMoment_two_asymptotic : ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
    ∀ L ≥ L₀, c₁ * Real.log L ≤ levyMoment 2 (ENNReal.ofReal L) 1 ∧
      levyMoment 2 (ENNReal.ofReal L) 1 ≤ c₂ * Real.log L := by
  refine ⟨1 / 2, 3 / 2, Real.exp 1, by norm_num, by norm_num, Real.one_lt_exp_iff.mpr zero_lt_one,
    fun L hL ↦ ?_⟩
  have hL1 : 1 < L := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hL
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hL
  obtain ⟨hClo, hChi⟩ := levyNormConst_bounds (one_lt_two (α := ℝ)) (ENNReal.ofReal L)
  rw [levyFirstMoment_two_eq hL1]
  have hhi : levyNormConst 2 (ENNReal.ofReal L) * (1 / 2 + Real.log L) ≤ 1 * (3 / 2 * Real.log L) :=
    mul_le_mul hChi (by linarith) (by linarith) zero_le_one
  exact ⟨mul_le_mul (by linarith) (by linarith) (by linarith) (levyNormConst_nonneg _ _),
    by linarith⟩

/-- Uniform explicit two-sided bounds on the first moment for all `2 < μ` and `1 < L`. -/
theorem levyFirstMoment_bounds_of_two_lt {μ L : ℝ} (hμ2 : 2 < μ) (hL : 1 < L) :
    (μ - 1) / (2 * μ) ≤ levyMoment μ (ENNReal.ofReal L) 1 ∧
      levyMoment μ (ENNReal.ofReal L) 1 ≤ 1 / 2 + 1 / (μ - 2) := by
  have hμ2_pos : 0 < μ - 2 := sub_pos.mpr hμ2
  have hpow_pos : 0 < L ^ (2 - μ) := Real.rpow_pos_of_pos (by linarith) _
  have hpow_lt : L ^ (2 - μ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
  have hterm_eq : (L ^ (2 - μ) - 1) / (2 - μ) = (1 - L ^ (2 - μ)) / (μ - 2) := by
    field_simp [hμ2_pos.ne', (by linarith : 2 - μ ≠ 0)]; ring
  obtain ⟨hClo, hChi⟩ := levyNormConst_bounds (by linarith : 1 < μ) (ENNReal.ofReal L)
  rw [levyFirstMoment_eq_of_ne_two hL hμ2.ne', hterm_eq]
  have hterm_nn : 0 ≤ (1 - L ^ (2 - μ)) / (μ - 2) := div_nonneg (by linarith) hμ2_pos.le
  have hterm_le : (1 - L ^ (2 - μ)) / (μ - 2) ≤ 1 / (μ - 2) :=
    div_le_div_of_nonneg_right (by linarith) hμ2_pos.le
  have hlo_eq : (μ - 1) / (2 * μ) = ((μ - 1) / μ) * (1 / 2) := by ring
  have hhi : levyNormConst μ (ENNReal.ofReal L) * (1 / 2 + (1 - L ^ (2 - μ)) / (μ - 2)) ≤
      1 * (1 / 2 + 1 / (μ - 2)) := mul_le_mul hChi (by linarith) (by linarith) zero_le_one
  exact ⟨hlo_eq ▸ mul_le_mul hClo (by linarith) (by norm_num) (levyNormConst_nonneg _ _),
    by linarith⟩

/-- Two-sided constant asymptotic scaling `Θ(1)` of the first moment for `2 < μ`. -/
theorem levyFirstMoment_asymptotic_of_two_lt {μ : ℝ} (hμ2 : 2 < μ) :
    ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, c₁ ≤ levyMoment μ (ENNReal.ofReal L) 1 ∧
        levyMoment μ (ENNReal.ofReal L) 1 ≤ c₂ := by
  have hμ1 : 1 < μ := by linarith
  have hμ2_pos : 0 < μ - 2 := sub_pos.mpr hμ2
  refine ⟨(μ - 1) / (2 * μ), 1 / 2 + 1 / (μ - 2), 2, by positivity, by positivity, one_lt_two,
    fun L hL ↦ levyFirstMoment_bounds_of_two_lt hμ2 (lt_of_lt_of_le one_lt_two hL)⟩

/-- Two-sided asymptotic scaling `Θ(L ^ (3 - μ))` of the second moment for `1 < μ < 3`. -/
theorem levySecondMoment_asymptotic_of_lt_three {μ : ℝ} (hμ1 : 1 < μ) (hμ3 : μ < 3) :
    ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, c₁ * L ^ (3 - μ) ≤ levyMoment μ (ENNReal.ofReal L) 2 ∧
        levyMoment μ (ENNReal.ofReal L) 2 ≤ c₂ * L ^ (3 - μ) := by
  obtain ⟨c₁, c₂, L₀, hc₁, hc₂, hL₀, h⟩ :=
    rpow_moment_asymptotic_core hμ1 (sub_pos.mpr hμ3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨c₁, c₂, L₀, hc₁, hc₂, hL₀, fun L hL ↦ by
    rw [levySecondMoment_eq_of_ne_three (lt_of_lt_of_le hL₀ hL) hμ3.ne]; exact h L hL⟩

/-- Two-sided asymptotic scaling `Θ(Real.log L)` of the second moment for `μ = 3`. -/
theorem levySecondMoment_three_asymptotic : ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
    ∀ L ≥ L₀, c₁ * Real.log L ≤ levyMoment 3 (ENNReal.ofReal L) 2 ∧
      levyMoment 3 (ENNReal.ofReal L) 2 ≤ c₂ * Real.log L := by
  refine ⟨2 / 3, 4 / 3, Real.exp 1, by norm_num, by norm_num, Real.one_lt_exp_iff.mpr zero_lt_one,
    fun L hL ↦ ?_⟩
  have hL1 : 1 < L := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hL
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hL
  obtain ⟨hClo, hChi⟩ := levyNormConst_bounds (by norm_num : (1 : ℝ) < 3) (ENNReal.ofReal L)
  rw [levySecondMoment_three_eq hL1]
  have hhi : levyNormConst 3 (ENNReal.ofReal L) * (1 / 3 + Real.log L) ≤ 1 * (4 / 3 * Real.log L) :=
    mul_le_mul hChi (by linarith) (by linarith) zero_le_one
  exact ⟨mul_le_mul (by linarith) (by linarith) (by linarith) (levyNormConst_nonneg _ _),
    by linarith⟩

private lemma rpow_ge_of_max_inv {M α L : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hL : M ^ α⁻¹ ≤ L) :
    M ≤ L ^ α := by
  calc M = (M ^ α⁻¹) ^ α := by rw [← Real.rpow_mul hM, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    _ ≤ L ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hM _) hL hα.le

private lemma sq_firstMoment_le_half_secondMoment_eventually {μ c₁ : ℝ} (hμ1 : 1 < μ) (hμ3 : μ < 3)
    (hc₁ : 0 < c₁) :
    ∃ L₁ : ℝ, 1 < L₁ ∧ ∀ L ≥ L₁,
      (levyMoment μ (ENNReal.ofReal L) 1) ^ 2 ≤ (c₁ / 2) * L ^ (3 - μ) := by
  rcases lt_trichotomy μ 2 with hμ2 | rfl | hμ2
  · obtain ⟨_, d₂, L₀, _, hd₂, hL₀, hM₁⟩ := levyFirstMoment_asymptotic_of_lt_two hμ1 hμ2
    let M : ℝ := max 1 (2 * d₂ ^ 2 / c₁)
    refine ⟨max L₀ (M ^ (μ - 1)⁻¹), lt_of_lt_of_le hL₀ (le_max_left _ _), fun L hL ↦ ?_⟩
    have hL₀' : L₀ ≤ L := (le_max_left _ _).trans hL
    have hL1 : 1 < L := lt_of_lt_of_le hL₀ hL₀'
    have hM_le : M ≤ L ^ (μ - 1) :=
      rpow_ge_of_max_inv (le_trans zero_le_one (le_max_left _ _)) (sub_pos.mpr hμ1)
        ((le_max_right _ _).trans hL)
    have hmul : d₂ ^ 2 ≤ (c₁ / 2) * L ^ (μ - 1) := by
      have := (div_le_iff₀ hc₁).mp ((le_max_right _ _).trans hM_le); linarith
    calc (levyMoment μ (ENNReal.ofReal L) 1) ^ 2 ≤ (d₂ * L ^ (2 - μ)) ^ 2 :=
          pow_le_pow_left₀ (le_trans (by positivity) (hM₁ L hL₀').1) (hM₁ L hL₀').2 2
      _ = d₂ ^ 2 * L ^ (2 * (2 - μ)) := by
          rw [mul_pow, ← Real.rpow_natCast (L ^ (2 - μ)) 2, ← Real.rpow_mul (by linarith)]; ring_nf
      _ ≤ ((c₁ / 2) * L ^ (μ - 1)) * L ^ (2 * (2 - μ)) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (by linarith) _)
      _ = (c₁ / 2) * L ^ (3 - μ) := by
          rw [mul_assoc, ← Real.rpow_add (by linarith)]; congr 2; ring
  · obtain ⟨_, d₂, L₀, _, hd₂, hL₀, hM₁⟩ := levyFirstMoment_two_asymptotic
    let K : ℝ := 4 * d₂
    refine ⟨max L₀ ((2 * K ^ 2 / c₁) ^ 2), lt_of_lt_of_le hL₀ (le_max_left _ _), fun L hL ↦ ?_⟩
    have hL₀' : L₀ ≤ L := (le_max_left _ _).trans hL
    have hL1 : 1 < L := lt_of_lt_of_le hL₀ hL₀'
    have hlog_le : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
      have h1 := Real.log_le_sub_one_of_pos
        (Real.rpow_pos_of_pos (by linarith : 0 < L) ((1 : ℝ) / 4))
      rw [Real.log_rpow (by linarith)] at h1; linarith
    have hM1_le : levyMoment 2 (ENNReal.ofReal L) 1 ≤ K * L ^ ((1 : ℝ) / 4) :=
      calc levyMoment 2 (ENNReal.ofReal L) 1 ≤ d₂ * Real.log L := (hM₁ L hL₀').2
        _ ≤ d₂ * (4 * L ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hlog_le hd₂.le
        _ = K * L ^ ((1 : ℝ) / 4) := by ring
    have hK_le : 2 * K ^ 2 / c₁ ≤ L ^ ((1 : ℝ) / 2) := by
      have hnn : 0 ≤ 2 * K ^ 2 / c₁ := by positivity
      calc 2 * K ^ 2 / c₁ = ((2 * K ^ 2 / c₁) ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (2 * K ^ 2 / c₁) 2, ← Real.rpow_mul hnn]; norm_num
        _ ≤ L ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL) (by norm_num)
    have hmul : K ^ 2 ≤ (c₁ / 2) * L ^ ((1 : ℝ) / 2) := by
      have := (div_le_iff₀ hc₁).mp hK_le; linarith
    have hM1_nn : 0 ≤ levyMoment 2 (ENNReal.ofReal L) 1 :=
      le_trans (by have := Real.log_nonneg hL1.le; positivity) (hM₁ L hL₀').1
    calc (levyMoment 2 (ENNReal.ofReal L) 1) ^ 2
        ≤ (K * L ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ hM1_nn hM1_le 2
      _ = K ^ 2 * L ^ ((1 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul (by linarith)]
          norm_num
      _ ≤ ((c₁ / 2) * L ^ ((1 : ℝ) / 2)) * L ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (by linarith) _)
      _ = (c₁ / 2) * L ^ ((3 : ℝ) - 2) := by
          rw [mul_assoc, ← Real.rpow_add (by linarith)]; norm_num
  · let B : ℝ := 1 / 2 + 1 / (μ - 2)
    let M : ℝ := max 1 (2 * B ^ 2 / c₁)
    refine ⟨max 2 (M ^ (3 - μ)⁻¹), lt_of_lt_of_le one_lt_two (le_max_left _ _), fun L hL ↦ ?_⟩
    have hM_le : M ≤ L ^ (3 - μ) :=
      rpow_ge_of_max_inv (le_trans zero_le_one (le_max_left _ _)) (sub_pos.mpr hμ3)
        ((le_max_right _ _).trans hL)
    obtain ⟨hM1_lo, hM1_hi⟩ :=
      levyFirstMoment_bounds_of_two_lt hμ2 (lt_of_lt_of_le one_lt_two ((le_max_left _ _).trans hL))
    calc (levyMoment μ (ENNReal.ofReal L) 1) ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (le_trans (by positivity) hM1_lo) hM1_hi 2
      _ ≤ (c₁ / 2) * L ^ (3 - μ) := by
          have := (div_le_iff₀ hc₁).mp ((le_max_right _ _).trans hM_le); linarith

/-- Two-sided asymptotic scaling `Θ(L ^ (3 - μ))` of the step-length variance for `1 < μ < 3`. -/
theorem levyVariance_asymptotic_of_lt_three {μ : ℝ} (hμ1 : 1 < μ) (hμ3 : μ < 3) :
    ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, c₁ * L ^ (3 - μ) ≤ levyVariance μ (ENNReal.ofReal L) ∧
        levyVariance μ (ENNReal.ofReal L) ≤ c₂ * L ^ (3 - μ) := by
  obtain ⟨a₁, a₂, L₀, ha₁, ha₂, hL₀, hM₂⟩ := levySecondMoment_asymptotic_of_lt_three hμ1 hμ3
  obtain ⟨L₁, _, hM₁⟩ := sq_firstMoment_le_half_secondMoment_eventually hμ1 hμ3 ha₁
  refine ⟨a₁ / 2, a₂, max L₀ L₁, by positivity, ha₂, lt_of_lt_of_le hL₀ (le_max_left _ _),
    fun L hL ↦ ?_⟩
  have hL₀' : L₀ ≤ L := (le_max_left _ _).trans hL
  rw [levyVariance_eq_sub_sq hμ1 (lt_of_lt_of_le hL₀ hL₀')]
  obtain ⟨h2lo, h2hi⟩ := hM₂ L hL₀'
  have h1sq := hM₁ L ((le_max_right _ _).trans hL)
  exact ⟨by linarith, by nlinarith [sq_nonneg (levyMoment μ (ENNReal.ofReal L) 1)]⟩

/-- Two-sided asymptotic scaling `Θ(Real.log L)` of the step-length variance for `μ = 3`. -/
theorem levyVariance_three_asymptotic : ∃ c₁ c₂ L₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 < L₀ ∧
    ∀ L ≥ L₀, c₁ * Real.log L ≤ levyVariance 3 (ENNReal.ofReal L) ∧
      levyVariance 3 (ENNReal.ofReal L) ≤ c₂ * Real.log L := by
  refine ⟨1 / 3, 4 / 3, Real.exp 7, by norm_num, by norm_num,
    Real.one_lt_exp_iff.mpr (by norm_num), fun L hL ↦ ?_⟩
  have hL1 : 1 < L := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hL
  have hlog : 7 ≤ Real.log L := by
    rw [← Real.log_exp 7]; exact Real.log_le_log (Real.exp_pos 7) hL
  rw [levyVariance_eq_sub_sq (by norm_num : (1 : ℝ) < 3) hL1]
  obtain ⟨h1lo, h1hi⟩ := levyFirstMoment_bounds_of_two_lt (by norm_num : (2 : ℝ) < 3) hL1
  have h1sq : (levyMoment 3 (ENNReal.ofReal L) 1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_trans (by norm_num) h1lo) (by linarith) 2
  obtain ⟨hClo, hChi⟩ := levyNormConst_bounds (by norm_num : (1 : ℝ) < 3) (ENNReal.ofReal L)
  rw [levySecondMoment_three_eq hL1]
  have h2lo : (2 / 3 : ℝ) * Real.log L ≤
      levyNormConst 3 (ENNReal.ofReal L) * (1 / 3 + Real.log L) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (levyNormConst_nonneg _ _)
  have h2hi : levyNormConst 3 (ENNReal.ofReal L) * (1 / 3 + Real.log L) ≤
    1 * (4 / 3 * Real.log L) :=
    mul_le_mul hChi (by linarith) (by linarith) zero_le_one
  exact ⟨by linarith, by nlinarith [sq_nonneg (levyMoment 3 (ENNReal.ofReal L) 1)]⟩

/-- Exact Cauchy (`μ = 2`) cumulative distribution function on `[0, 1]`. -/
theorem cauchyStepLenMeasure_Iic_of_le_one {L r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (levyStepLenMeasure 2 (ENNReal.ofReal L)).real (Set.Iic r) =
      levyNormConst 2 (ENNReal.ofReal L) * r := by
  rw [Measure.real, levyStepLenMeasure_apply,
    lintegral_const_mul _ (measurable_levyStepRawDensity 2 (ENNReal.ofReal L))]
  have hsplit : Set.Iic r = Set.Iic 0 ∪ Set.Ioc 0 r := by
    ext ℓ; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt ℓ 0).imp id fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0.trans hr0) And.right⟩
  have hIic0 : ∫⁻ ℓ in Set.Iic (0 : ℝ), levyStepRawDensity 2 (ENNReal.ofReal L) ℓ = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Iic fun ℓ hℓ ↦ ?_).trans lintegral_zero
    have hℓ' : ℓ ≤ 0 := hℓ
    rw [levyStepRawDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hℓ')]
  have hIoc : ∫⁻ ℓ in Set.Ioc (0 : ℝ) r, levyStepRawDensity 2 (ENNReal.ofReal L) ℓ =
      ENNReal.ofReal r := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun ℓ hℓ ↦ by
      rw [levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.1 h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (hℓ.2.trans hr1))]),
      setLIntegral_one, Real.volume_Ioc, sub_zero]
  rw [hsplit, lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl), hIic0, zero_add,
    hIoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (levyNormConst_nonneg _ _),
    ENNReal.toReal_ofReal hr0]

private lemma setLIntegral_Ioo_cauchy_raw {L a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    ∫⁻ ℓ in Set.Ioo a b, levyStepRawDensity 2 (ENNReal.ofReal L) ℓ =
      ENNReal.ofReal (1 / a - 1 / b) := by
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun ℓ hℓ ↦ by
    have h1 : 1 < ℓ := lt_of_le_of_lt ha hℓ.1
    have hof : ENNReal.ofReal ℓ < ENNReal.ofReal L :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_of_lt_of_le hℓ.2 hb)
    rw [levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr h1 h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hof)])]
  have hint : IntegrableOn (fun ℓ : ℝ ↦ ℓ ^ (-2 : ℝ)) (Set.Ioo a b) :=
    (ContinuousOn.rpow_const continuousOn_id
      fun ℓ hℓ ↦ Or.inl (show ℓ ≠ 0 by linarith [hℓ.1])).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)] fun ℓ : ℝ ↦ ℓ ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ℓ hℓ
    exact Real.rpow_nonneg (by linarith [hℓ.1]) (-2 : ℝ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inr ⟨by norm_num, fun hmem ↦ by
      rw [Set.uIcc_of_le hab] at hmem; linarith [hmem.1]⟩)]
  congr 1; rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]; ring

/-- Exact Cauchy (`μ = 2`) cumulative distribution function on `[1, L]`. -/
theorem cauchyStepLenMeasure_Iic_of_ge_one {L r : ℝ} (hr1 : 1 ≤ r) (hrL : r ≤ L) :
    (levyStepLenMeasure 2 (ENNReal.ofReal L)).real (Set.Iic r) =
      levyNormConst 2 (ENNReal.ofReal L) * (2 - 1 / r) := by
  have hsplit : Set.Iic r = Set.Iic 1 ∪ Set.Ioc 1 r := by
    ext ℓ; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt ℓ 1).imp id fun h1 ↦ ⟨h1, h⟩,
      fun h ↦ h.elim (fun h1 ↦ h1.trans hr1) And.right⟩
  have hIic1 : (levyStepLenMeasure 2 (ENNReal.ofReal L)) (Set.Iic 1) =
      ENNReal.ofReal (levyNormConst 2 (ENNReal.ofReal L)) := by
    have hreal := cauchyStepLenMeasure_Iic_of_le_one (L := L) zero_le_one le_rfl
    rw [mul_one, Measure.real] at hreal
    have : IsProbabilityMeasure (levyStepLenMeasure 2 (ENNReal.ofReal L)) :=
      isProbabilityMeasure_levyStepLenMeasure (one_lt_two (α := ℝ)) (ENNReal.ofReal L)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hreal]
  have hIoc : (levyStepLenMeasure 2 (ENNReal.ofReal L)) (Set.Ioc 1 r) =
      ENNReal.ofReal (levyNormConst 2 (ENNReal.ofReal L)) * ENNReal.ofReal (1 - 1 / r) := by
    rw [levyStepLenMeasure_apply,
      lintegral_const_mul _ (measurable_levyStepRawDensity 2 (ENNReal.ofReal L)),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, setLIntegral_Ioo_cauchy_raw le_rfl hr1 hrL,
      div_one]
  have hr_le : 1 / r ≤ 1 := div_le_one_of_le₀ hr1 (by linarith)
  rw [Measure.real, hsplit, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    hIic1, hIoc, ← ENNReal.ofReal_mul (levyNormConst_nonneg _ _),
    ← ENNReal.ofReal_add (levyNormConst_nonneg _ _)
      (mul_nonneg (levyNormConst_nonneg _ _) (by linarith)),
    ENNReal.toReal_ofReal (by nlinarith [levyNormConst_nonneg 2 (ENNReal.ofReal L)])]
  ring

/-- Exact Cauchy (`μ = 2`) cumulative distribution function above the cutoff (`L ≤ r`). -/
theorem cauchyStepLenMeasure_Iic_of_ge_lmax {L r : ℝ} (hL : 1 < L) (hr : L ≤ r) :
    (levyStepLenMeasure 2 (ENNReal.ofReal L)).real (Set.Iic r) = 1 := by
  have : IsProbabilityMeasure (levyStepLenMeasure 2 (ENNReal.ofReal L)) :=
    isProbabilityMeasure_levyStepLenMeasure (one_lt_two (α := ℝ)) (ENNReal.ofReal L)
  have h1L : (1 : ℝ≥0∞) < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hL
  have hcompl : levyStepLenMeasure 2 (ENNReal.ofReal L) (Set.Iic r)ᶜ = 0 := by
    refine measure_mono_null (fun ℓ hℓ ↦ ?_) (ae_iff.mp (ae_ofReal_lt_levyStepLenMeasure 2 h1L))
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hℓ
    simp only [Set.mem_ofPred_eq, not_lt]
    exact ENNReal.ofReal_le_ofReal (hr.trans hℓ.le)
  have hu := measure_add_measure_compl (μ := levyStepLenMeasure 2 (ENNReal.ofReal L))
    (s := Set.Iic r) measurableSet_Iic
  rw [hcompl, add_zero, measure_univ] at hu
  rw [Measure.real, hu, ENNReal.toReal_one]

/-- Exact Cauchy (`μ = 2`) probability of a closed interval `[l₁, l₂] ⊆ [1, L]`. -/
theorem cauchyStepLenMeasure_Icc {L l₁ l₂ : ℝ} (hl₁ : 1 ≤ l₁) (h12 : l₁ ≤ l₂) (hl₂ : l₂ ≤ L) :
    (levyStepLenMeasure 2 (ENNReal.ofReal L)).real (Set.Icc l₁ l₂) =
      levyNormConst 2 (ENNReal.ofReal L) * (1 / l₁ - 1 / l₂) := by
  rw [Measure.real, levyStepLenMeasure_apply,
    lintegral_const_mul _ (measurable_levyStepRawDensity 2 (ENNReal.ofReal L)),
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc, setLIntegral_Ioo_cauchy_raw hl₁ h12 hl₂,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (levyNormConst_nonneg _ _),
    ENNReal.toReal_ofReal (by
      have : 1 / l₂ ≤ 1 / l₁ := one_div_le_one_div_of_le (by linarith) h12; linarith)]

/-- Exact Cauchy (`μ = 2`) upper tail probability on `[r, ∞)` for `1 ≤ r ≤ L`. -/
theorem cauchyStepLenMeasure_Ici {L r : ℝ} (hr1 : 1 ≤ r) (hrL : r ≤ L) :
    (levyStepLenMeasure 2 (ENNReal.ofReal L)).real (Set.Ici r) =
      levyNormConst 2 (ENNReal.ofReal L) * (1 / r - 1 / L) := by
  have hsplit : Set.Ici r = Set.Icc r L ∪ Set.Ioi L := by
    ext ℓ; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
    exact ⟨fun h ↦ (le_or_gt ℓ L).imp (fun hle ↦ ⟨h, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ hrL.trans hgt.le⟩
  have hIoi : levyStepLenMeasure 2 (ENNReal.ofReal L) (Set.Ioi L) = 0 := by
    rw [levyStepLenMeasure_apply]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun ℓ hℓ ↦ ?_).trans lintegral_zero
    have hgt : L < ℓ := hℓ
    have hle : ENNReal.ofReal L ≤ ENNReal.ofReal ℓ := ENNReal.ofReal_le_ofReal hgt.le
    rw [levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
      ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
      ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hle h), mul_zero]
  have hdisj : Disjoint (Set.Icc r L) (Set.Ioi L) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  rw [Measure.real, hsplit, measure_union hdisj measurableSet_Ioi, hIoi, add_zero, ← Measure.real]
  exact cauchyStepLenMeasure_Icc hr1 hrL le_rfl

/-- General upper-tail bound for `levyStepLenMeasure μ lmax` at any radius `r ≥ 1` and `1 < μ`. -/
theorem levyStepLenMeasure_Ioi_le {μ r : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞) (hr : 1 ≤ r) :
    (levyStepLenMeasure μ lmax).real (Set.Ioi r) ≤
      levyNormConst μ lmax / (μ - 1) * r ^ (1 - μ) := by
  have hr0 : 0 < r := by linarith
  have hmono : ∫⁻ ℓ in Set.Ioi r, levyStepRawDensity μ lmax ℓ ≤
      ENNReal.ofReal (r ^ (1 - μ) / (μ - 1)) := by
    calc ∫⁻ ℓ in Set.Ioi r, levyStepRawDensity μ lmax ℓ
        ≤ ∫⁻ ℓ in Set.Ioi r, ENNReal.ofReal (ℓ ^ (-μ)) :=
          setLIntegral_mono' measurableSet_Ioi fun ℓ hℓ ↦ by
            have h1 : 1 < ℓ := lt_of_le_of_lt hr hℓ
            rw [levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
              ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr h1 h)]
            split_ifs
            · exact le_rfl
            · exact bot_le
      _ = ENNReal.ofReal (r ^ (1 - μ) / (μ - 1)) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith : -μ < -1) hr0]
          congr 1; have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ.ne'
          rw [show -μ + 1 = -(μ - 1) by ring, show (1 - μ : ℝ) = -(μ - 1) by ring]
          field_simp [hμ1]
  have hbound : levyStepLenMeasure μ lmax (Set.Ioi r) ≤
      ENNReal.ofReal (levyNormConst μ lmax) * ENNReal.ofReal (r ^ (1 - μ) / (μ - 1)) := by
    rw [levyStepLenMeasure_apply, lintegral_const_mul _ (measurable_levyStepRawDensity μ lmax)]
    gcongr
  have hrhs_nn : 0 ≤ levyNormConst μ lmax * (r ^ (1 - μ) / (μ - 1)) :=
    mul_nonneg (levyNormConst_nonneg _ _) (div_nonneg (Real.rpow_nonneg hr0.le _) (by linarith))
  have hreal := (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hbound)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mpr hbound
  rw [← ENNReal.ofReal_mul (levyNormConst_nonneg _ _), ENNReal.toReal_ofReal hrhs_nn] at hreal
  rw [Measure.real]
  calc (levyStepLenMeasure μ lmax (Set.Ioi r)).toReal
      ≤ levyNormConst μ lmax * (r ^ (1 - μ) / (μ - 1)) := hreal
    _ = levyNormConst μ lmax / (μ - 1) * r ^ (1 - μ) := by ring

end MomentsAndAsymptotics

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Concrete closed-form witness at `μ = 2`, `L = 2`: verifies normalization constant `2 / 3`,
first moment `(2 / 3) * (1 / 2 + Real.log 2)`, second moment `8 / 9`, and Cauchy tail probability
`1 / 3` on `[1, ∞)`. -/
theorem levyMoment_cauchy_two_witness : levyNormConst 2 (ENNReal.ofReal 2) = 2 / 3 ∧
    levyMoment 2 (ENNReal.ofReal 2) 1 = (2 / 3) * (1 / 2 + Real.log 2) ∧
    levyMoment 2 (ENNReal.ofReal 2) 2 = 8 / 9 ∧
    (levyStepLenMeasure 2 (ENNReal.ofReal 2)).real (Set.Ici 1) = 1 / 3 := by
  have hC : levyNormConst 2 (ENNReal.ofReal 2) = 2 / 3 := by
    rw [levyNormConst_ofReal_eq one_lt_two one_lt_two,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hM1 : levyMoment 2 (ENNReal.ofReal 2) 1 = (2 / 3) * (1 / 2 + Real.log 2) := by
    rw [levyFirstMoment_two_eq one_lt_two, hC]
  have hM2 : levyMoment 2 (ENNReal.ofReal 2) 2 = 8 / 9 := by
    rw [levySecondMoment_eq_of_ne_three one_lt_two (by norm_num), hC,
      show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]; norm_num
  have htail : (levyStepLenMeasure 2 (ENNReal.ofReal 2)).real (Set.Ici 1) = 1 / 3 := by
    rw [cauchyStepLenMeasure_Ici le_rfl one_le_two, hC]; norm_num
  exact ⟨hC, hM1, hM2, htail⟩

/-- Concrete non-vacuity witness for Wald's identity (`meanDetectionTime_additivePath_eq_mul`) on
the unit-step deterministic walk on `ℤ` with step cost `2` and target `Set.Ici 3`. -/
theorem wald_additivePath_dirac_witness :
    meanDetectionTime (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) ↦ (2 : ℝ≥0∞))
      (detectionStep (fun m (_ : Unit) ↦ (0 : ℤ) + additivePath (0 : ℤ) (fun _ ↦ (1 : ℤ)) m)
        (Set.Ici (3 : ℤ))) =
    meanDetectionStep (Measure.dirac ())
      (fun m (_ : Unit) ↦ (0 : ℤ) + additivePath (0 : ℤ) (fun _ ↦ (1 : ℤ)) m) (Set.Ici (3 : ℤ)) *
      ∫⁻ _v, (2 : ℝ≥0∞) ∂(Measure.dirac (1 : ℤ)) := by
  have hindV : iIndepFun (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℤ)) (Measure.dirac ()) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hall : ∀ i ∈ S, (1 : ℤ) ∈ sets i
    · have hmem : () ∈ ⋂ i ∈ S, (fun _ : Unit ↦ (1 : ℤ)) ⁻¹' sets i :=
        Set.mem_iInter₂.mpr fun i hi ↦ hall i hi
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem hmem, Pi.one_apply]
      exact (Finset.prod_eq_one fun i hi ↦ by
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_mem (show () ∈ (fun _ : Unit ↦ (1 : ℤ)) ⁻¹' sets i from hall i hi),
          Pi.one_apply]).symm
    · push Not at hall
      obtain ⟨i₀, hi₀, hnot⟩ := hall
      have hmem : () ∉ ⋂ i ∈ S, (fun _ : Unit ↦ (1 : ℤ)) ⁻¹' sets i :=
        fun h ↦ hnot (Set.mem_iInter₂.mp h i₀ hi₀)
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hmem]
      exact (Finset.prod_eq_zero hi₀ (by
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (show () ∉ (fun _ : Unit ↦ (1 : ℤ)) ⁻¹' sets i₀ from hnot)])).symm
  have hind0 : IndepFun (fun (_ : Unit) ↦ (0 : ℤ))
      (fun (_ : Unit) (_ : ℕ) ↦ (1 : ℤ)) (Measure.dirac ()) := indepFun_const_left (0 : ℤ) _
  have hlaw : ∀ _s : ℕ, HasLaw (fun (_ : Unit) ↦ (1 : ℤ)) (Measure.dirac (1 : ℤ))
      (Measure.dirac ()) := fun _ ↦ ⟨measurable_const.aemeasurable, by simp⟩
  have hpos : 0 < ∫⁻ _v, (2 : ℝ≥0∞) ∂(Measure.dirac (1 : ℤ)) := by simp
  exact meanDetectionTime_additivePath_eq_mul (f := id) (c := fun _ ↦ (2 : ℝ≥0∞))
    measurable_const (fun _ ↦ measurable_const) measurable_id hindV hind0 hlaw measurable_const
    hpos measurableSet_Ici

end Witnesses

end ProbabilityTheory

end
