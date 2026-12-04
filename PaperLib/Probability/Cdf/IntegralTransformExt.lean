module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

import PaperLib.Statistics.InferentialModel.Possibility
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# General and Partition-Conditional Probability Integral Transforms

This module develops probability integral transform (PIT) super-uniformity for arbitrary (possibly
atomic) real probability measures and countable measurable partitions:

1. **General and positive-mass conditional PIT**: `MeasureTheory.Measure.measure_cdf_le_le`
   (building on `MeasureTheory.Measure.measureReal_cdf_le_le` from
   `PaperLib.Statistics.InferentialModel.Possibility`), atomless equality
   (`MeasureTheory.Measure.measureReal_cdf_le_eq_of_noAtoms`), random-variable and positive-mass
   conditional PIT (`ProbabilityTheory.measureReal_cdf_map_le_le`,
   `ProbabilityTheory.measureReal_cond_cdf_map_le_le`), plus `gaussianReal 0 1` equality and
   `Measure.dirac 0` strict-inequality witnesses.
2. **Countable-partition CDF p-values**: `ProbabilityTheory.partitionCdfPValue` with cellwise
   evaluation, bounds in `[0, 1]`, measurability (`ProbabilityTheory.measurable_partitionCdfPValue`,
   `ProbabilityTheory.aemeasurable_partitionCdfPValue`), per-cell super-uniformity, conditional
   expectation formula and super-uniformity given `MeasurableSpace.generateFrom (Set.range R)`, and
   marginal super-uniformity.

## Main declarations

* `MeasureTheory.Measure.measure_cdf_le_le`,
  `MeasureTheory.Measure.measureReal_cdf_le_eq_of_noAtoms`,
  `MeasureTheory.Measure.measureReal_cdf_gaussianReal_zero_one_le_eq`,
  `MeasureTheory.Measure.measureReal_cdf_dirac_zero_le_one_half`,
  `MeasureTheory.Measure.measureReal_cdf_dirac_zero_le_lt_one_half`.
* `ProbabilityTheory.measure_cdf_map_le_le`, `ProbabilityTheory.measureReal_cdf_map_le_le`,
  `ProbabilityTheory.measureReal_cond_cdf_map_le_le`, `ProbabilityTheory.partitionCdfPValue`,
  `ProbabilityTheory.measurable_partitionCdfPValue`,
  `ProbabilityTheory.aemeasurable_partitionCdfPValue`,
  `ProbabilityTheory.measureReal_cond_partitionCdfPValue_le`,
  `ProbabilityTheory.condExp_partitionCdfPValue_ae_eq`,
  `ProbabilityTheory.condExp_partitionCdfPValue_le`,
  `ProbabilityTheory.measureReal_partitionCdfPValue_le`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### General Probability Integral Transform Super-Uniformity -/

namespace MeasureTheory.Measure

/-- **General probability integral transform (measure form).** For any Borel probability measure
`ν` on `ℝ` (possibly with atoms) and any `α ≥ 0`, `ν {t : ℝ | cdf ν t ≤ α} ≤ ENNReal.ofReal α`. -/
theorem measure_cdf_le_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α) :
    ν {t : ℝ | cdf ν t ≤ α} ≤ ENNReal.ofReal α := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal (measureReal_cdf_le_le ν hα)

/-- For an atomless Borel probability measure `ν` on `ℝ` and `α ∈ [0, 1]`, the sublevel set
`{t : ℝ | cdf ν t ≤ α}` has exact mass `α`. -/
theorem measureReal_cdf_le_eq_of_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ν.real {t : ℝ | cdf ν t ≤ α} = α := by
  rcases hα1.lt_or_eq with hlt | rfl
  · rw [measureReal_def, cdf_sublevel_measure ν α hlt, ENNReal.toReal_ofReal hα0]
  · rw [show {t : ℝ | cdf ν t ≤ 1} = univ from eq_univ_of_forall fun t ↦ cdf_le_one ν t,
      probReal_univ]

/-- Sharpness witness for PIT: `gaussianReal 0 1` attains equality for every `α ∈ [0, 1]`. -/
theorem measureReal_cdf_gaussianReal_zero_one_le_eq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (gaussianReal 0 1).real {t : ℝ | cdf (gaussianReal 0 1) t ≤ α} = α := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact measureReal_cdf_le_eq_of_noAtoms (gaussianReal 0 1) hα0 hα1

/-- Strict-inequality witness for the general PIT: at `α = 1 / 2`, `Measure.dirac 0` has sublevel
mass `0`. -/
theorem measureReal_cdf_dirac_zero_le_one_half :
    (Measure.dirac (0 : ℝ)).real {t : ℝ | cdf (Measure.dirac 0) t ≤ 1 / 2} = 0 := by
  have hset : {t : ℝ | cdf (Measure.dirac (0 : ℝ)) t ≤ 1 / 2} = Iio 0 := by
    ext t; simp only [mem_ofPred_eq, TauCeti.Probability.cdf_dirac, mem_Iio]
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, not_lt_of_ge ht]; norm_num
    · simpa [ht] using not_le.mp ht
  rw [hset, measureReal_def, dirac_apply' _ measurableSet_Iio, indicator_of_notMem (by simp),
    ENNReal.toReal_zero]

/-- Strict inequality witness for the general PIT: `Measure.dirac 0` gives strict inequality
`< 1 / 2` at `α = 1 / 2`. -/
theorem measureReal_cdf_dirac_zero_le_lt_one_half :
    (Measure.dirac (0 : ℝ)).real {t : ℝ | cdf (Measure.dirac 0) t ≤ 1 / 2} < 1 / 2 := by
  rw [measureReal_cdf_dirac_zero_le_one_half]; norm_num

end MeasureTheory.Measure

namespace ProbabilityTheory

section RandomVariableAndConditionalPIT

private lemma measurableSet_cdf_le (ν : Measure ℝ) (α : ℝ) :
    MeasurableSet {t : ℝ | cdf ν t ≤ α} :=
  (monotone_cdf ν).measurable measurableSet_Iic

/-- Random-variable PIT in `ℝ≥0∞`: for any probability measure `μ` and `AEMeasurable T μ`,
`μ {ω | cdf (μ.map T) (T ω) ≤ α} ≤ ENNReal.ofReal α` for `α ≥ 0`. -/
theorem measure_cdf_map_le_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : 0 ≤ α) :
    μ {ω | cdf (μ.map T) (T ω) ≤ α} ≤ ENNReal.ofReal α := by
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT).mpr ‹_›
  have hpre : {ω | cdf (μ.map T) (T ω) ≤ α} = T ⁻¹' {t : ℝ | cdf (μ.map T) t ≤ α} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hT (measurableSet_cdf_le (μ.map T) α)]
  exact Measure.measure_cdf_le_le (μ.map T) hα

/-- **Random-variable probability integral transform.** For any probability measure `μ`, any
`AEMeasurable T μ`, and any `α ≥ 0`, `μ.real {ω | cdf (μ.map T) (T ω) ≤ α} ≤ α`. -/
theorem measureReal_cdf_map_le_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | cdf (μ.map T) (T ω) ≤ α} ≤ α := by
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hα (measure_cdf_map_le_le hT hα)

/-- **Conditional PIT on a positive-mass event.** For a finite measure `μ`, an event `E` with
`μ E ≠ 0`, and `T : Ω → ℝ` a.e. measurable for `μ[|E]`,
`(μ[|E]).real {ω | cdf ((μ[|E]).map T) (T ω) ≤ α} ≤ α` for all `α ≥ 0`. -/
theorem measureReal_cond_cdf_map_le_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Set Ω} (hE : μ E ≠ 0) {T : Ω → ℝ}
    (hT : AEMeasurable T (μ[|E])) {α : ℝ} (hα : 0 ≤ α) :
    (μ[|E]).real {ω | cdf ((μ[|E]).map T) (T ω) ≤ α} ≤ α := by
  have : IsProbabilityMeasure (μ[|E]) := cond_isProbabilityMeasure hE
  exact measureReal_cdf_map_le_le hT hα

/-- Partition-conditional CDF p-value associated to `R : ι → Set Ω` and `T : Ω → ℝ`, evaluated
cellwise via `cdf ((μ[|R i]).map T) (T ω)`. -/
noncomputable def partitionCdfPValue {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : ι → Set Ω) (T : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑' i, (R i).indicator (fun ω' ↦ cdf ((μ[|R i]).map T) (T ω')) ω

/-- Function-level unfolding of `ProbabilityTheory.partitionCdfPValue`. -/
theorem partitionCdfPValue_def {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : ι → Set Ω) (T : Ω → ℝ) :
    partitionCdfPValue μ R T =
      fun ω ↦ ∑' i, (R i).indicator (fun ω' ↦ cdf ((μ[|R i]).map T) (T ω')) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.partitionCdfPValue`. -/
@[simp, grind =]
theorem partitionCdfPValue_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : ι → Set Ω) (T : Ω → ℝ) (ω : Ω) :
    partitionCdfPValue μ R T ω =
      ∑' i, (R i).indicator (fun ω' ↦ cdf ((μ[|R i]).map T) (T ω')) ω := rfl

/-- On a pairwise-disjoint family `R`, `partitionCdfPValue μ R T ω` equals
`cdf ((μ[|R i]).map T) (T ω)` whenever `ω ∈ R i`. -/
theorem partitionCdfPValue_eq_of_mem {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R : ι → Set Ω} (hdisj : Pairwise (Disjoint on R)) (T : Ω → ℝ)
    {i : ι} {ω : Ω} (hω : ω ∈ R i) :
    partitionCdfPValue μ R T ω = cdf ((μ[|R i]).map T) (T ω) := by
  rw [partitionCdfPValue_apply, tsum_eq_single i (fun j hji ↦
    indicator_of_notMem (fun hj ↦ (hdisj hji).notMem_of_mem_left hj hω) _),
    indicator_of_mem hω]

/-- Under pairwise disjointness of `R`, `partitionCdfPValue μ R T` is everywhere nonnegative. -/
theorem partitionCdfPValue_nonneg {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R : ι → Set Ω} (hdisj : Pairwise (Disjoint on R)) (T : Ω → ℝ) (ω : Ω) :
    0 ≤ partitionCdfPValue μ R T ω := by
  by_cases h : ∃ i, ω ∈ R i
  · obtain ⟨i, hi⟩ := h; rw [partitionCdfPValue_eq_of_mem hdisj T hi]; exact cdf_nonneg _ _
  · have hz : ∀ i, (R i).indicator (fun ω' ↦ cdf ((μ[|R i]).map T) (T ω')) ω = 0 :=
      fun i ↦ indicator_of_notMem (fun hi ↦ h ⟨i, hi⟩) _
    simp [hz]

/-- Under pairwise disjointness of `R`, `partitionCdfPValue μ R T` is bounded above by `1`. -/
theorem partitionCdfPValue_le_one {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R : ι → Set Ω} (hdisj : Pairwise (Disjoint on R)) (T : Ω → ℝ) (ω : Ω) :
    partitionCdfPValue μ R T ω ≤ 1 := by
  by_cases h : ∃ i, ω ∈ R i
  · obtain ⟨i, hi⟩ := h; rw [partitionCdfPValue_eq_of_mem hdisj T hi]; exact cdf_le_one _ _
  · have hz : ∀ i, (R i).indicator (fun ω' ↦ cdf ((μ[|R i]).map T) (T ω')) ω = 0 :=
      fun i ↦ indicator_of_notMem (fun hi ↦ h ⟨i, hi⟩) _
    simp [hz]

/-- On a countable measurable partition `R` covering `Set.univ`, `partitionCdfPValue μ R T` is
measurable whenever `T` is measurable. -/
theorem measurable_partitionCdfPValue {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) {R : ι → Set Ω} (hRm : ∀ i, MeasurableSet (R i))
    (hdisj : Pairwise (Disjoint on R)) (hcov : ⋃ i, R i = Set.univ)
    {T : Ω → ℝ} (hT : Measurable T) :
    Measurable (partitionCdfPValue μ R T) := by
  intro s hs
  have hpre : partitionCdfPValue μ R T ⁻¹' s =
      ⋃ i, R i ∩ (fun ω ↦ cdf ((μ[|R i]).map T) (T ω)) ⁻¹' s := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    refine ⟨fun hω ↦ ?_, fun ⟨i, hi, hω⟩ ↦ by rwa [partitionCdfPValue_eq_of_mem hdisj T hi]⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ ω)
    exact ⟨i, hi, by rwa [← partitionCdfPValue_eq_of_mem hdisj T hi]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hRm i).inter (((monotone_cdf _).measurable.comp hT) hs)

/-- On a countable measurable partition `R` covering `Set.univ`, `partitionCdfPValue μ R T` is
`μ`-almost everywhere measurable whenever `T` is `AEMeasurable T μ`. -/
theorem aemeasurable_partitionCdfPValue {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) {R : ι → Set Ω} (hRm : ∀ i, MeasurableSet (R i))
    (hdisj : Pairwise (Disjoint on R)) (hcov : ⋃ i, R i = Set.univ)
    {T : Ω → ℝ} (hT : AEMeasurable T μ) :
    AEMeasurable (partitionCdfPValue μ R T) μ := by
  have h_ae : partitionCdfPValue μ R T =ᵐ[μ] partitionCdfPValue μ R (hT.mk T) := by
    filter_upwards [hT.ae_eq_mk] with ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ ω)
    rw [partitionCdfPValue_eq_of_mem hdisj T hi, partitionCdfPValue_eq_of_mem hdisj (hT.mk T) hi,
      Measure.map_congr (cond_absolutelyContinuous.ae_eq hT.ae_eq_mk), hω]
  exact (measurable_partitionCdfPValue μ hRm hdisj hcov hT.measurable_mk).aemeasurable.congr
    h_ae.symm

/-- Per-cell super-uniformity: on each measurable cell `R i` of a pairwise-disjoint family `R`,
`partitionCdfPValue μ R T` is super-uniform under `μ[|R i]`. -/
theorem measureReal_cond_partitionCdfPValue_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {R : ι → Set Ω} (hRm : ∀ i, MeasurableSet (R i))
    (hdisj : Pairwise (Disjoint on R)) {T : Ω → ℝ} (hT : AEMeasurable T μ)
    {α : ℝ} (hα : 0 ≤ α) (i : ι) :
    (μ[|R i]).real {ω | partitionCdfPValue μ R T ω ≤ α} ≤ α := by
  by_cases hRi : μ (R i) = 0
  · simp [cond_eq_zero_of_meas_eq_zero hRi, hα]
  have hae : {ω | partitionCdfPValue μ R T ω ≤ α} =ᵐ[μ[|R i]]
      {ω | cdf ((μ[|R i]).map T) (T ω) ≤ α} := by
    filter_upwards [ae_cond_mem (hRm i)] with ω hω
    simp only [partitionCdfPValue_eq_of_mem hdisj T hω]
  rw [measureReal_congr hae]
  exact measureReal_cond_cdf_map_le_le hRi (hT.mono_ac cond_absolutelyContinuous) hα

private lemma integrable_ite_le_one {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Preorder β] [DecidableLE β] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → β}
    (hf : AEMeasurable f μ) (c : β) (hc : MeasurableSet (Set.Iic c)) :
    Integrable (fun ω ↦ if f ω ≤ c then (1 : ℝ) else 0) μ := by
  have hm : Measurable fun ω ↦ if hf.mk f ω ≤ c then (1 : ℝ) else 0 :=
    Measurable.ite (hf.measurable_mk hc) measurable_const measurable_const
  refine (integrable_const (1 : ℝ)).mono' (hm.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [hf.ae_eq_mk] with ω hω; simp [hω]
  · exact ae_of_all _ fun ω ↦ by split_ifs <;> norm_num

private lemma integral_ite_le_real_of_ae {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Preorder β] [DecidableLE β] {μ : Measure Ω} (f g : Ω → β)
    (hgm : Measurable g) (hae : f =ᵐ[μ] g) (c : β) (hc : MeasurableSet (Set.Iic c)) :
    ∫ ω, (if f ω ≤ c then (1 : ℝ) else 0) ∂μ = μ.real {ω | f ω ≤ c} := by
  have hmk : MeasurableSet (g ⁻¹' Set.Iic c) := hgm hc
  have h_ae : (fun ω ↦ if f ω ≤ c then (1 : ℝ) else 0) =ᵐ[μ]
      (g ⁻¹' Set.Iic c).indicator (1 : Ω → ℝ) :=
    hae.mono fun ω hω ↦ by simp [hω, Set.indicator]
  have hs_ae : (g ⁻¹' Set.Iic c : Set Ω) =ᵐ[μ] {ω | f ω ≤ c} :=
    hae.mono fun ω hω ↦ by simp [hω]
  rw [integral_congr_ae h_ae, integral_indicator_one hmk, measureReal_congr hs_ae]

private lemma integral_ite_le_real {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Preorder β] [DecidableLE β] {μ : Measure Ω} {f : Ω → β}
    (hf : AEMeasurable f μ) (c : β) (hc : MeasurableSet (Set.Iic c)) :
    ∫ ω, (if f ω ≤ c then (1 : ℝ) else 0) ∂μ = μ.real {ω | f ω ≤ c} :=
  integral_ite_le_real_of_ae f (hf.mk f) hf.measurable_mk hf.ae_eq_mk c hc

private lemma measurableSpace_generateFrom_partition_le {Ω ι : Type*} (R : ι → Set Ω)
    (hdisj : Pairwise (Disjoint on R)) (hcov : ⋃ i, R i = Set.univ) :
    MeasurableSpace.generateFrom (Set.range R) ≤
      { MeasurableSet' := fun A ↦ ∃ J : Set ι, A = ⋃ i ∈ J, R i
        measurableSet_empty := ⟨∅, by simp⟩
        measurableSet_compl := fun A ⟨J, hJ⟩ ↦ ⟨Jᶜ, by
          subst hJ; ext ω
          simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
          refine ⟨fun hω ↦ ?_, fun ⟨i, hiJc, hi⟩ j hjJ hj ↦
            hiJc (by rwa [(hdisj.eq fun h ↦ h.notMem_of_mem_left hj hi).symm])⟩
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ ω)
          exact ⟨i, fun hiJ ↦ hω i hiJ hi, hi⟩⟩
        measurableSet_iUnion := fun f hf ↦ by
          choose J hJ using hf
          refine ⟨⋃ n, J n, by
            ext ω; simp only [mem_iUnion, exists_prop]
            refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨i, ⟨n, hiJ⟩, hi⟩ ↦ ?_⟩
            · rw [hJ n] at hn; obtain ⟨i, hiJ, hi⟩ := mem_iUnion₂.mp hn; exact ⟨i, ⟨n, hiJ⟩, hi⟩
            · exact ⟨n, hJ n ▸ mem_iUnion₂.mpr ⟨i, hiJ, hi⟩⟩⟩ } :=
  MeasurableSpace.generateFrom_le (by rintro _ ⟨i, rfl⟩; exact ⟨{i}, by simp⟩)

/-- Exact cellwise formula for the conditional expectation of the rejection indicator
`if partitionCdfPValue μ R T ω ≤ α then 1 else 0` given
`MeasurableSpace.generateFrom (Set.range R)`. -/
theorem condExp_partitionCdfPValue_ae_eq {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ι → Set Ω} (hRm : ∀ i, MeasurableSet (R i))
    (hdisj : Pairwise (Disjoint on R)) (hcov : ⋃ i, R i = Set.univ)
    {T : Ω → ℝ} (hT : AEMeasurable T μ) (α : ℝ) :
    μ[(fun ω ↦ if partitionCdfPValue μ R T ω ≤ α then (1 : ℝ) else 0) |
        MeasurableSpace.generateFrom (Set.range R)] =ᵐ[μ]
      fun ω ↦ ∑' i, (R i).indicator
        (fun _ ↦ (μ[|R i]).real {ω' | partitionCdfPValue μ R T ω' ≤ α}) ω := by
  have hmR : MeasurableSpace.generateFrom (Set.range R) ≤ _ :=
    MeasurableSpace.generateFrom_le <| by rintro _ ⟨i, rfl⟩; exact hRm i
  let P := partitionCdfPValue μ R T
  let f : Ω → ℝ := fun ω ↦ if P ω ≤ α then 1 else 0
  let g : Ω → ℝ := fun ω ↦ ∑' i, (R i).indicator (fun _ ↦ (μ[|R i]).real {ω' | P ω' ≤ α}) ω
  have hPae : AEMeasurable P μ := aemeasurable_partitionCdfPValue μ hRm hdisj hcov hT
  have hf_int : Integrable f μ := integrable_ite_le_one hPae α measurableSet_Iic
  have hg_eq (i : ι) {ω : Ω} (hω : ω ∈ R i) : g ω = (μ[|R i]).real {ω' | P ω' ≤ α} := by
    dsimp [g]; rw [tsum_eq_single i (fun j hji ↦
      indicator_of_notMem (fun hj ↦ (hdisj hji).notMem_of_mem_left hj hω) _),
      indicator_of_mem hω]
  have hg_meas : Measurable[MeasurableSpace.generateFrom (Set.range R)] g := fun s _ ↦ by
    have hpre : g ⁻¹' s = ⋃ (i : ι) (_ : (μ[|R i]).real {ω' | P ω' ≤ α} ∈ s), R i := by
      ext ω; simp only [mem_preimage, mem_iUnion, exists_prop]
      refine ⟨fun hω ↦ ?_, fun ⟨i, hiS, hi⟩ ↦ by rwa [hg_eq i hi]⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ ω); exact ⟨i, hg_eq i hi ▸ hω, hi⟩
    rw [hpre]; exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self i)
  have hg_int : Integrable g μ :=
    (integrable_const (1 : ℝ)).mono'
      (hg_meas.mono hmR le_rfl).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ ω)
        rw [hg_eq i hi, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmR hf_int (fun _ _ _ ↦ hg_int.integrableOn)
    (fun A hA _ ↦ ?_) hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨J, rfl⟩ := measurableSpace_generateFrom_partition_le R hdisj hcov A hA
  have hUnion : (⋃ i ∈ J, R i) = ⋃ i : J, R i.1 := by ext ω; simp
  rw [hUnion, integral_iUnion (fun i : J ↦ hRm i.1) (hdisj.comp_of_injective Subtype.val_injective)
      hg_int.integrableOn,
    integral_iUnion (fun i : J ↦ hRm i.1) (hdisj.comp_of_injective Subtype.val_injective)
      hf_int.integrableOn]
  refine tsum_congr fun i ↦ ?_
  rw [setIntegral_congr_fun (hRm i.1) (fun ω hω ↦ hg_eq i.1 hω), setIntegral_const, smul_eq_mul]
  let S_mk : Set Ω := hPae.mk P ⁻¹' Set.Iic α
  have hm_mk : MeasurableSet S_mk := hPae.measurable_mk measurableSet_Iic
  have hPm_ae : S_mk =ᵐ[μ] {ω' | P ω' ≤ α} := hPae.ae_eq_mk.mono fun ω h ↦ by simp [S_mk, h]
  have hf_eq_mk : ∫ ω in R i.1, f ω ∂μ = μ.real (R i.1 ∩ {ω' | P ω' ≤ α}) := by
    have h_ae_ind : f =ᵐ[μ] S_mk.indicator (1 : Ω → ℝ) :=
      hPae.ae_eq_mk.mono fun ω h ↦ by simp [f, S_mk, h, Set.indicator]
    rw [setIntegral_congr_ae (hRm i.1) (h_ae_ind.mono fun _ h _ ↦ h),
      ← integral_indicator (hRm i.1), Set.indicator_indicator,
      integral_indicator_one ((hRm i.1).inter hm_mk)]
    exact measureReal_congr (EventuallyEqSet.rfl.inter hPm_ae)
  rw [hf_eq_mk]
  by_cases hRi : μ (R i.1) = 0
  · simp [measureReal_def, hRi, measure_mono_null Set.inter_subset_left hRi]
  · simp only [measureReal_def, cond_apply (hRm i.1), ENNReal.toReal_mul, ENNReal.toReal_inv,
      Set.inter_comm (R i.1)]
    rw [← mul_assoc, mul_inv_cancel₀, one_mul]
    simp [ENNReal.toReal_eq_zero_iff, hRi, measure_ne_top]

/-- **Partition-conditional PIT super-uniformity.** On a probability space with a countable
measurable partition `R : ι → Set Ω` and `AEMeasurable T μ`, the conditional probability that
`partitionCdfPValue μ R T ≤ α` given `MeasurableSpace.generateFrom (Set.range R)` is
almost surely at most `α` for every `α ≥ 0`. -/
theorem condExp_partitionCdfPValue_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ι → Set Ω} (hRm : ∀ i, MeasurableSet (R i))
    (hdisj : Pairwise (Disjoint on R)) (hcov : ⋃ i, R i = Set.univ)
    {T : Ω → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : 0 ≤ α) :
    μ[(fun ω ↦ if partitionCdfPValue μ R T ω ≤ α then (1 : ℝ) else 0) |
        MeasurableSpace.generateFrom (Set.range R)] ≤ᵐ[μ] fun _ ↦ α := by
  filter_upwards [condExp_partitionCdfPValue_ae_eq hRm hdisj hcov hT α] with ω hω
  rw [hω]
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ mem_univ ω)
  rw [tsum_eq_single i (fun j hji ↦
      indicator_of_notMem (fun hj ↦ (hdisj hji).notMem_of_mem_left hj hi) _),
    indicator_of_mem hi]
  exact measureReal_cond_partitionCdfPValue_le hRm hdisj hT hα i

/-- Marginal super-uniformity of `partitionCdfPValue μ R T` on a countable measurable partition. -/
theorem measureReal_partitionCdfPValue_le {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ι → Set Ω} (hRm : ∀ i, MeasurableSet (R i))
    (hdisj : Pairwise (Disjoint on R)) (hcov : ⋃ i, R i = Set.univ)
    {T : Ω → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | partitionCdfPValue μ R T ω ≤ α} ≤ α := by
  have hmR : MeasurableSpace.generateFrom (Set.range R) ≤ _ :=
    MeasurableSpace.generateFrom_le <| by rintro _ ⟨i, rfl⟩; exact hRm i
  let P := partitionCdfPValue μ R T
  have hPae : AEMeasurable P μ := aemeasurable_partitionCdfPValue μ hRm hdisj hcov hT
  calc μ.real {ω | P ω ≤ α}
      = ∫ ω, (if P ω ≤ α then (1 : ℝ) else 0) ∂μ :=
        (integral_ite_le_real hPae α measurableSet_Iic).symm
    _ = ∫ ω, μ[(fun ω ↦ if P ω ≤ α then (1 : ℝ) else 0) |
          MeasurableSpace.generateFrom (Set.range R)] ω ∂μ := (integral_condExp hmR).symm
    _ ≤ ∫ _ω : Ω, α ∂μ := integral_mono_ae integrable_condExp (integrable_const α)
        (condExp_partitionCdfPValue_le hRm hdisj hcov hT hα)
    _ = α := by simp

end RandomVariableAndConditionalPIT

end ProbabilityTheory
