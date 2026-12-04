module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Quantization Error, Optimal Quantizers, and Quantization Dimension

This module develops the Graf--Luschgy quantization error, optimal `n`-point quantizers,
lower and upper quantization dimensions, sub-convexity and similarity scaling estimates,
the threshold characterization of quantization dimension, and the reversed Hölder inequality
on finite sums, built canonically on `TauCeti.wassersteinQuantizationError` and
`TauCeti.HasFiniteMoment` under standard Lean axioms.

## Main declarations

- Core definitions and basic API:
  `MeasureTheory.quantizationRadError`, `MeasureTheory.quantizationRadError_def`,
  `MeasureTheory.quantizationError`, `MeasureTheory.quantizationError_def`,
  `MeasureTheory.optimalQuantizers`, `MeasureTheory.optimalQuantizers_def`,
  `MeasureTheory.mem_optimalQuantizers`, `MeasureTheory.lowerQuantizationDim`,
  `MeasureTheory.lowerQuantizationDim_def`, `MeasureTheory.upperQuantizationDim`,
  `MeasureTheory.upperQuantizationDim_def`, `MeasureTheory.HasQuantizationDim`,
  `MeasureTheory.hasQuantizationDim_iff`, `MeasureTheory.quantizationRadError_nonneg`,
  `MeasureTheory.quantizationError_nonneg`,
  `MeasureTheory.quantizationRadError_rpow_eq_quantizationError`,
  `MeasureTheory.quantizationError_rpow_inv_eq_quantizationRadError`,
  `MeasureTheory.lowerQuantizationDim_le_upperQuantizationDim`.
- Integral representation, existence of optimal quantizers, and compact support:
  `MeasureTheory.integrable_infDist_rpow_of_hasFiniteMoment`,
  `MeasureTheory.ofReal_integral_infDist_rpow_eq_lintegral`,
  `MeasureTheory.wassersteinQuantizationError_ne_top_of_hasFiniteMoment`,
  `MeasureTheory.quantizationRadError_antitone`, `MeasureTheory.quantizationError_antitone`,
  `MeasureTheory.quantizationError_le_integral`,
  `MeasureTheory.quantizationError_eq_sInf_integral`,
  `MeasureTheory.optimalQuantizers_nonempty`,
  `MeasureTheory.hasFiniteMoment_of_compact_support`,
  `MeasureTheory.tendsto_quantizationRadError_zero_of_compact_support`.
- Sub-convexity under measure domination and scaling under similarities:
  `MeasureTheory.quantizationError_le_sum_of_le_sum`,
  `MeasureTheory.quantizationError_map_similarity_le`,
  `MeasureTheory.quantizationError_map_similarity_eq`.
- Quantization dimension threshold criteria (Graf--Luschgy Proposition 11.3):
  `MeasureTheory.hasQuantizationDim_iff_tendsto`,
  `MeasureTheory.upperQuantizationDim_le_of_eventually_mul_rpow_le`,
  `MeasureTheory.le_lowerQuantizationDim_of_eventually_le_mul_rpow`,
  `MeasureTheory.tendsto_mul_rpow_atTop_of_lt_lowerQuantizationDim`,
  `MeasureTheory.liminf_mul_rpow_eq_zero_of_lowerQuantizationDim_lt`,
  `MeasureTheory.limsup_mul_rpow_eq_top_of_lt_upperQuantizationDim`,
  `MeasureTheory.tendsto_mul_rpow_zero_of_upperQuantizationDim_lt`.
- Reversed Hölder inequality and concrete uniform-interval example:
  `MeasureTheory.reversed_holder_sum`,
  `MeasureTheory.hasQuantizationDim_volume_Icc_zero_one`.

-
  (`\label{qd:sec}`):
  - `\label{qd:def-errors}`: `quantizationRadError`, `quantizationError`, `optimalQuantizers`,
    `lowerQuantizationDim`, `upperQuantizationDim`, `HasQuantizationDim`.
  - `\label{qd:prop-integral}`: `integrable_infDist_rpow_of_hasFiniteMoment`,
    `ofReal_integral_infDist_rpow_eq_lintegral`,
    `wassersteinQuantizationError_ne_top_of_hasFiniteMoment`, `quantizationRadError_antitone`,
    `quantizationError_antitone`, `quantizationError_le_integral`,
    `quantizationError_eq_sInf_integral`.
  - `\label{qd:thm-existence}`: `optimalQuantizers_nonempty` (Graf--Luschgy,
    *Foundations of Quantization for Probability Distributions*, LNM 1730, Springer 2000,
    Theorem 4.12).
  - `\label{qd:prop-compact}`: `hasFiniteMoment_of_compact_support`,
    `tendsto_quantizationRadError_zero_of_compact_support`.
  - `\label{qd:lem-subconvex}`: `quantizationError_le_sum_of_le_sum` (Graf--Luschgy,
    Lemma 4.14).
  - `\label{qd:lem-similarity}`: `quantizationError_map_similarity_le`,
    `quantizationError_map_similarity_eq` (Graf--Luschgy, Lemma 4.13).
  - `\label{qd:prop-dim-threshold}`: `hasQuantizationDim_iff_tendsto`,
    `upperQuantizationDim_le_of_eventually_mul_rpow_le`,
    `le_lowerQuantizationDim_of_eventually_le_mul_rpow`,
    `tendsto_mul_rpow_atTop_of_lt_lowerQuantizationDim`,
    `liminf_mul_rpow_eq_zero_of_lowerQuantizationDim_lt`,
    `limsup_mul_rpow_eq_top_of_lt_upperQuantizationDim`,
    `tendsto_mul_rpow_zero_of_upperQuantizationDim_lt` (Graf--Luschgy, Proposition 11.3).
  - `\label{qd:lem-reversed-holder}`: `reversed_holder_sum`.
  - `\label{qd:ex-uniform}`: `hasQuantizationDim_volume_Icc_zero_one`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Core definitions and basic properties -/

section CoreDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The `n`-th quantization error radius `e_{n,r}(μ)` of order `r`, defined as the real value
of `TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ`. -/
def quantizationRadError (r : ℝ) (n : ℕ) (μ : Measure X) : ℝ :=
  (TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ).toReal

/-- Definitional equation for `MeasureTheory.quantizationRadError`. -/
theorem quantizationRadError_def (r : ℝ) (n : ℕ) (μ : Measure X) :
    quantizationRadError r n μ =
      (TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ).toReal := by
  rfl

/-- The `n`-th quantization error `V_{n,r}(μ) = e_{n,r}(μ)^r` of order `r`. -/
def quantizationError (r : ℝ) (n : ℕ) (μ : Measure X) : ℝ :=
  quantizationRadError r n μ ^ r

/-- Definitional equation for `MeasureTheory.quantizationError`. -/
theorem quantizationError_def (r : ℝ) (n : ℕ) (μ : Measure X) :
    quantizationError r n μ = quantizationRadError r n μ ^ r := by
  rfl

/-- The set `C_{n,r}(μ)` of `n`-optimal quantizers for `μ` of order `r`: nonempty finite
codebooks of cardinality at most `n` attaining `quantizationError r n μ`. -/
def optimalQuantizers (r : ℝ) (n : ℕ) (μ : Measure X) : Set (Finset X) :=
  {α : Finset X | α.Nonempty ∧ α.card ≤ n ∧
    ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ = quantizationError r n μ}

/-- Definitional equation for `MeasureTheory.optimalQuantizers`. -/
theorem optimalQuantizers_def (r : ℝ) (n : ℕ) (μ : Measure X) :
    optimalQuantizers r n μ =
      {α : Finset X | α.Nonempty ∧ α.card ≤ n ∧
        ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ = quantizationError r n μ} := by
  rfl

@[simp, grind =]
theorem mem_optimalQuantizers {r : ℝ} {n : ℕ} {μ : Measure X} {α : Finset X} :
    α ∈ optimalQuantizers r n μ ↔
      α.Nonempty ∧ α.card ≤ n ∧
        ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ = quantizationError r n μ := by
  rfl

/-- The lower quantization dimension of `μ` of order `r`, valued in `EReal`. -/
def lowerQuantizationDim (r : ℝ) (μ : Measure X) : EReal :=
  Filter.liminf
    (fun n : ℕ ↦ ((Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal))
    Filter.atTop

/-- Definitional equation for `MeasureTheory.lowerQuantizationDim`. -/
theorem lowerQuantizationDim_def (r : ℝ) (μ : Measure X) :
    lowerQuantizationDim r μ =
      Filter.liminf
        (fun n : ℕ ↦
          ((Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal))
        Filter.atTop := by
  rfl

/-- The upper quantization dimension of `μ` of order `r`, valued in `EReal`. -/
def upperQuantizationDim (r : ℝ) (μ : Measure X) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦ ((Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal))
    Filter.atTop

/-- Definitional equation for `MeasureTheory.upperQuantizationDim`. -/
theorem upperQuantizationDim_def (r : ℝ) (μ : Measure X) :
    upperQuantizationDim r μ =
      Filter.limsup
        (fun n : ℕ ↦
          ((Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal))
        Filter.atTop := by
  rfl

/-- `HasQuantizationDim r μ d` holds when the lower and upper quantization dimensions of `μ`
of order `r` both equal the finite real value `d`. -/
def HasQuantizationDim (r : ℝ) (μ : Measure X) (d : ℝ) : Prop :=
  lowerQuantizationDim r μ = (d : EReal) ∧ upperQuantizationDim r μ = (d : EReal)

@[simp, grind =]
theorem hasQuantizationDim_iff {r : ℝ} {μ : Measure X} {d : ℝ} :
    HasQuantizationDim r μ d ↔
      lowerQuantizationDim r μ = (d : EReal) ∧ upperQuantizationDim r μ = (d : EReal) := by
  rfl

/-- The quantization error radius is always nonnegative. -/
theorem quantizationRadError_nonneg (r : ℝ) (n : ℕ) (μ : Measure X) :
    0 ≤ quantizationRadError r n μ :=
  ENNReal.toReal_nonneg

/-- The quantization error is always nonnegative. -/
theorem quantizationError_nonneg (r : ℝ) (n : ℕ) (μ : Measure X) :
    0 ≤ quantizationError r n μ :=
  Real.rpow_nonneg (quantizationRadError_nonneg r n μ) r

/-- Raising `quantizationRadError` to the `r`-th power yields `quantizationError`. -/
theorem quantizationRadError_rpow_eq_quantizationError (r : ℝ) (n : ℕ) (μ : Measure X) :
    quantizationRadError r n μ ^ r = quantizationError r n μ := by
  rfl

/-- For `0 < r`, taking the `r⁻¹`-th power of `quantizationError` recovers
`quantizationRadError`. -/
theorem quantizationError_rpow_inv_eq_quantizationRadError {r : ℝ} (hr : 0 < r) (n : ℕ)
    (μ : Measure X) :
    quantizationError r n μ ^ r⁻¹ = quantizationRadError r n μ := by
  rw [quantizationError_def]
  exact Real.rpow_rpow_inv (quantizationRadError_nonneg r n μ) hr.ne'

/-- The lower quantization dimension never exceeds the upper quantization dimension. -/
theorem lowerQuantizationDim_le_upperQuantizationDim (r : ℝ) (μ : Measure X) :
    lowerQuantizationDim r μ ≤ upperQuantizationDim r μ :=
  Filter.liminf_le_limsup

end CoreDefs

/-! ### 2. Integral representation, existence of optimal quantizers, and compact support -/

section IntegralAndExistence

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
private theorem ofReal_infDist_rpow_eq_infEDist_rpow {α : Finset X} (hα : α.Nonempty)
    (x : X) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (Metric.infDist x (α : Set X) ^ r) =
      Metric.infEDist x (α : Set X) ^ r := by
  obtain ⟨x₀, hx₀⟩ := hα
  have hne : Metric.infEDist x (α : Set X) ≠ ⊤ :=
    ne_top_of_le_ne_top (edist_ne_top x x₀) (Metric.infEDist_le_edist_of_mem hx₀)
  rw [← ENNReal.ofReal_rpow_of_nonneg Metric.infDist_nonneg hr.le]
  change ENNReal.ofReal (Metric.infEDist x (α : Set X)).toReal ^ r = _
  rw [ENNReal.ofReal_toReal hne]

/-- For a finite measure with finite `r`-th moment (`0 < r`), the `r`-th power of the distance
to any nonempty finite codebook is integrable. -/
theorem integrable_infDist_rpow_of_hasFiniteMoment [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {α : Finset X} (hα : α.Nonempty) :
    Integrable (fun x ↦ Metric.infDist x (α : Set X) ^ r) μ := by
  obtain ⟨x₀, hx₀⟩ := hα
  have hcont : Continuous fun x : X ↦ Metric.infDist x (α : Set X) ^ r :=
    (Metric.continuous_infDist_pt (α : Set X)).rpow_const fun _ ↦ Or.inr hr.le
  refine ⟨hcont.measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hmom : ∫⁻ y, edist x₀ y ^ r ∂μ ≠ ∞ := by
    have h := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0
      ENNReal.ofReal_ne_top x₀ μ).mp hfin
    rwa [ENNReal.toReal_ofReal hr.le] at h
  have hle : ∫⁻ x, ‖Metric.infDist x (α : Set X) ^ r‖ₑ ∂μ ≤ ∫⁻ y, edist x₀ y ^ r ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg Metric.infDist_nonneg r),
      ofReal_infDist_rpow_eq_infEDist_rpow ⟨x₀, hx₀⟩ x hr]
    exact ENNReal.rpow_le_rpow
      (by simpa [edist_comm] using Metric.infEDist_le_edist_of_mem (x := x) hx₀) hr.le
  exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hmom)

/-- Under a finite `r`-th moment (`0 < r`), the `ENNReal.ofReal` of the Bochner quantization
integral equals the Lebesgue integral of `Metric.infEDist x α ^ r`. -/
theorem ofReal_integral_infDist_rpow_eq_lintegral [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {α : Finset X} (hα : α.Nonempty) :
    ENNReal.ofReal (∫ x, Metric.infDist x (α : Set X) ^ r ∂μ) =
      ∫⁻ x, Metric.infEDist x (α : Set X) ^ r ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_infDist_rpow_of_hasFiniteMoment hr hfin hα)
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r)]
  exact lintegral_congr fun x ↦ ofReal_infDist_rpow_eq_infEDist_rpow hα x hr

private theorem eLpNorm_infEDist_rpow_eq_ofReal_integral [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {α : Finset X} (hα : α.Nonempty) :
    eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) (ENNReal.ofReal r) μ ^ r =
      ENNReal.ofReal (∫ x, Metric.infDist x (α : Set X) ^ r ∂μ) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have h := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) hp0 ENNReal.ofReal_ne_top
    (Metric.continuous_infEDist (s := (α : Set X))).measurable.aemeasurable
  rw [ENNReal.toReal_ofReal hr.le] at h
  rw [h, ofReal_integral_infDist_rpow_eq_lintegral hr hfin hα]

private theorem wassersteinEDist_map_le_eLpNorm_of_mem_finset [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} {α : Finset X} {T : X → X}
    (hT : Measurable T) (hTα : ∀ x, T x ∈ α) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p μ (μ.map T) ≤ eLpNorm (fun x ↦ edist x (T x)) p μ := by
  classical
  let f : X → X × X := fun x ↦ (x, T x)
  have hf : Measurable f := measurable_id.prodMk hT
  have hcoup : TauCeti.IsCoupling (μ.map f) μ (μ.map T) := by
    simpa only [f, ← TauCeti.graphPlan_def] using TauCeti.isCoupling_graphPlan_map hT.aemeasurable
  refine (TauCeti.wassersteinEDist_le hcoup p).trans ?_
  let g : X × X → ℝ≥0∞ :=
    fun z ↦ ∑ c ∈ α, (Prod.snd ⁻¹' ({c} : Set X)).indicator (fun w : X × X ↦ edist w.1 c) z
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum α fun c _ ↦ ?_
    have hEd : Measurable (fun x : X ↦ edist x c) :=
      (continuous_id.edist continuous_const).measurable
    exact (hEd.comp measurable_fst).indicator (measurable_snd (measurableSet_singleton c))
  have h_ae : (fun z : X × X ↦ edist z.1 z.2) =ᵐ[μ.map f] g := by
    have hmem : ∀ᵐ z ∂μ.map f, z.2 ∈ (α : Set X) :=
      (ae_map_iff hf.aemeasurable (measurable_snd α.measurableSet)).mpr
        (Filter.Eventually.of_forall hTα)
    filter_upwards [hmem] with z hz
    simp only [g, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single z.2]
    · simp
    · intro c _ hcz
      simp [Ne.symm hcz]
    · intro hnot
      exact absurd hz hnot
  have h_aesm : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) (μ.map f) :=
    hg_meas.aestronglyMeasurable.congr h_ae.symm
  rw [eLpNorm_map_measure h_aesm hf.aemeasurable]
  rfl

private theorem wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist_aux
    [OpensMeasurableSpace X] [MeasurableSingletonClass X] {μ : Measure X}
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) (n : ℕ) :
    TauCeti.wassersteinQuantizationError p n μ =
      ⨅ (α : Finset X) (_ : α.Nonempty) (_ : α.card ≤ n),
        eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) p μ := by
  refine le_antisymm (le_iInf₂ fun α hα ↦ le_iInf fun hcard ↦ ?_)
    (TauCeti.le_wassersteinQuantizationError fun ν hν hcarrier ↦ ?_)
  · obtain ⟨T, hT, hTα, hTd⟩ := TauCeti.exists_measurable_edist_eq_infEDist hα
    have hnull : (μ.map T) ((α : Set X)ᶜ) = 0 :=
      mem_ae_iff.mp ((ae_map_iff hT.aemeasurable α.measurableSet).mpr
        (Filter.Eventually.of_forall hTα))
    have hprob : IsProbabilityMeasure (μ.map T) :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr ‹_›
    refine (TauCeti.wassersteinQuantizationError_le hprob ⟨α, hcard, hnull⟩).trans ?_
    simpa only [hTd] using wassersteinEDist_map_le_eLpNorm_of_mem_finset hT hTα p
  · obtain ⟨α, hcard, hνs⟩ := hcarrier
    have hα : α.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hνs
    exact (iInf₂_le α hα).trans ((iInf_le _ hcard).trans
      (TauCeti.eLpNorm_infEDist_le_wassersteinEDist (mem_ae_iff.mpr hνs) p))

/-- Under a finite `r`-th moment (`0 < r`) and `1 ≤ n`, the extended quantization error is
finite. -/
theorem wassersteinQuantizationError_ne_top_of_hasFiniteMoment [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ≠ ∞ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hcard : ({x₀} : Finset X).card ≤ n := by simpa using hn
  rw [wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist_aux]
  have hle :
      (⨅ (α : Finset X) (_ : α.Nonempty) (_ : α.card ≤ n),
        eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) (ENNReal.ofReal r) μ) ≤
      eLpNorm (fun x ↦ Metric.infEDist x (({x₀} : Finset X) : Set X)) (ENNReal.ofReal r) μ :=
    iInf₂_le_of_le {x₀} (Finset.singleton_nonempty x₀) (iInf_le _ hcard)
  refine ne_top_of_le_ne_top ?_ hle
  intro htop
  have hpow := eLpNorm_infEDist_rpow_eq_ofReal_integral hr hfin (Finset.singleton_nonempty x₀)
  rw [htop, ENNReal.top_rpow_of_pos hr] at hpow
  exact ENNReal.top_ne_ofReal hpow

/-- On `1 ≤ m ≤ n` under a finite `r`-th moment (`0 < r`), `quantizationRadError` is
antitone in the codebook size. -/
theorem quantizationRadError_antitone [OpensMeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    quantizationRadError r n μ ≤ quantizationRadError r m μ := by
  rw [quantizationRadError_def, quantizationRadError_def]
  exact ENNReal.toReal_mono
    (wassersteinQuantizationError_ne_top_of_hasFiniteMoment hr hfin hm)
    (TauCeti.wassersteinQuantizationError_antitone hmn)

/-- On `1 ≤ m ≤ n` under a finite `r`-th moment (`0 < r`), `quantizationError` is antitone in
the codebook size. -/
theorem quantizationError_antitone [OpensMeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    quantizationError r n μ ≤ quantizationError r m μ := by
  rw [quantizationError_def, quantizationError_def]
  exact Real.rpow_le_rpow (quantizationRadError_nonneg r n μ)
    (quantizationRadError_antitone hr hfin hm hmn) hr.le

/-- Any nonempty finite codebook of cardinality at most `n` gives an upper bound on the `n`-th
quantization error via its distance-power integral. -/
theorem quantizationError_le_integral [OpensMeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {n : ℕ} {α : Finset X}
    (hα : α.Nonempty) (hcard : α.card ≤ n) :
    quantizationError r n μ ≤ ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ := by
  have hle :
      TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ≤
        eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) (ENNReal.ofReal r) μ := by
    rw [wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist_aux]
    exact iInf₂_le_of_le α hα (iInf_le _ hcard)
  have hpow :
      TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ^ r ≤
        ENNReal.ofReal (∫ x, Metric.infDist x (α : Set X) ^ r ∂μ) := by
    rw [← eLpNorm_infEDist_rpow_eq_ofReal_integral hr hfin hα]
    exact ENNReal.rpow_le_rpow hle hr.le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (integral_nonneg fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r)] at hreal
  rw [quantizationError_def, quantizationRadError_def]
  exact hreal

/-- The `n`-th quantization error equals the infimum of the distance-power integrals over all
nonempty finite codebooks of cardinality at most `n`. -/
theorem quantizationError_eq_sInf_integral [OpensMeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {n : ℕ} (hn : 1 ≤ n) :
    quantizationError r n μ =
      sInf {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ n ∧
        v = ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ} := by
  let S : Set ℝ :=
    {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ n ∧
      v = ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ}
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hS_ne : S.Nonempty :=
    ⟨∫ x, Metric.infDist x (({x₀} : Finset X) : Set X) ^ r ∂μ, {x₀},
      Finset.singleton_nonempty x₀, by simpa using hn, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨quantizationError r n μ, ?_⟩
    rintro v ⟨α, hα, hcard, rfl⟩
    exact quantizationError_le_integral hr hfin hα hcard
  refine le_antisymm (le_csInf hS_ne ?_) ?_
  · rintro v ⟨α, hα, hcard, rfl⟩
    exact quantizationError_le_integral hr hfin hα hcard
  · by_cases hpos : 0 < sInf S
    · have hle_en :
          ENNReal.ofReal (sInf S) ^ r⁻¹ ≤
            TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ := by
        rw [wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist_aux]
        refine le_iInf₂ fun α hα ↦ le_iInf fun hcard ↦ ?_
        have hv : sInf S ≤ ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ :=
          csInf_le hS_bdd ⟨α, hα, hcard, rfl⟩
        have hof :
            ENNReal.ofReal (sInf S) ≤
              eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) (ENNReal.ofReal r) μ ^ r := by
          rw [eLpNorm_infEDist_rpow_eq_ofReal_integral hr hfin hα]
          exact ENNReal.ofReal_le_ofReal hv
        calc ENNReal.ofReal (sInf S) ^ r⁻¹
            ≤ (eLpNorm (fun x ↦ Metric.infEDist x (α : Set X))
                (ENNReal.ofReal r) μ ^ r) ^ r⁻¹ :=
              ENNReal.rpow_le_rpow hof (inv_nonneg.mpr hr.le)
          _ = eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) (ENNReal.ofReal r) μ := by
              rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
      have hpow :
          ENNReal.ofReal (sInf S) ≤
            TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ^ r := by
        calc ENNReal.ofReal (sInf S)
            = (ENNReal.ofReal (sInf S) ^ r⁻¹) ^ r := by
              rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
          _ ≤ TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ^ r :=
              ENNReal.rpow_le_rpow hle_en hr.le
      have hne_top :
          TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ^ r ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg hr.le
          (wassersteinQuantizationError_ne_top_of_hasFiniteMoment hr hfin hn)
      have hreal := ENNReal.toReal_mono hne_top hpow
      rw [ENNReal.toReal_ofReal hpos.le, ← ENNReal.toReal_rpow] at hreal
      rw [quantizationError_def, quantizationRadError_def]
      exact hreal
    · exact (not_lt.mp hpos).trans (quantizationError_nonneg r n μ)

/-- **Existence of optimal quantizers**: on a proper pseudometric space with measurable singletons,
for any `0 < r`, `1 ≤ n`, and probability measure `μ` with finite `r`-th moment, there exists an
`n`-optimal quantizer for `μ`. -/
theorem optimalQuantizers_nonempty [ProperSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) :
    (optimalQuantizers r n μ).Nonempty := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨α, hα, hcard, hmin⟩ :=
    TauCeti.exists_forall_eLpNorm_infEDist_le (p := ENNReal.ofReal r)
      ENNReal.ofReal_ne_top (Nat.one_le_iff_ne_zero.mp hn) μ
  refine ⟨α, hα, hcard, ?_⟩
  have heq :
      eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) (ENNReal.ofReal r) μ =
        TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ := by
    rw [wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist_aux]
    exact le_antisymm (le_iInf₂ fun β hβ ↦ le_iInf fun hβn ↦ hmin β hβ hβn)
      (iInf₂_le_of_le α hα (iInf_le _ hcard))
  have hpow := eLpNorm_infEDist_rpow_eq_ofReal_integral hr hfin hα
  rw [heq] at hpow
  have hreal := congrArg ENNReal.toReal hpow
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (integral_nonneg fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r)] at hreal
  rw [quantizationError_def, quantizationRadError_def]
  exact hreal.symm

/-- Any finite measure supported on a compact set in a nonempty pseudometric space has finite
moment of every extended order `p`. -/
theorem hasFiniteMoment_of_compact_support [OpensMeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hK.isBounded (mem_ae_iff.mpr hμK)

/-- For any compactly supported probability measure on a pseudometric space with measurable
singletons and any order `0 < r`, the quantization error radius tends to `0`. -/
theorem tendsto_quantizationRadError_zero_of_compact_support [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsProbabilityMeasure μ] {K : Set X}
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun n ↦ quantizationRadError r n μ) Filter.atTop (𝓝 0) := by
  have hKne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.compl_empty, measure_univ] at hμK
    exact one_ne_zero hμK
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨t, ht_fin, hK_sub⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ
  let α : Finset X := ht_fin.toFinset
  have hα_ne : α.Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hK_sub hx)
    exact ⟨y, ht_fin.mem_toFinset.mpr hy⟩
  refine ⟨α.card, fun n hn ↦ ?_⟩
  have hae : ∀ᵐ x ∂μ, Metric.infEDist x (α : Set X) ≤ ENNReal.ofReal δ := by
    filter_upwards [mem_ae_iff.mpr hμK] with x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hK_sub hx)
    have hyα : y ∈ (α : Set X) := by simpa [α] using hy
    calc Metric.infEDist x (α : Set X)
        ≤ edist x y := Metric.infEDist_le_edist_of_mem hyα
      _ = ENNReal.ofReal (dist x y) := edist_dist x y
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hxy).le
  have hpow :
      eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) (ENNReal.ofReal r) μ ^ r ≤
        ENNReal.ofReal δ ^ r := by
    have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
    have heq := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) hp0 ENNReal.ofReal_ne_top
      (Metric.continuous_infEDist (s := (α : Set X))).measurable.aemeasurable
    rw [ENNReal.toReal_ofReal hr.le] at heq
    rw [heq]
    calc ∫⁻ x, Metric.infEDist x (α : Set X) ^ r ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal δ ^ r ∂μ :=
          lintegral_mono_ae (hae.mono fun x hx ↦ ENNReal.rpow_le_rpow hx hr.le)
      _ = ENNReal.ofReal δ ^ r := by simp
  have heLp :
      eLpNorm (fun x ↦ Metric.infEDist x (α : Set X)) (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal δ :=
    (ENNReal.rpow_le_rpow_iff hr).mp hpow
  have hq :
      TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ≤ ENNReal.ofReal δ := by
    rw [wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist_aux]
    exact (iInf₂_le_of_le α hα_ne (iInf_le _ hn)).trans heLp
  have hrad : quantizationRadError r n μ ≤ δ := by
    rw [quantizationRadError_def]
    simpa [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (quantizationRadError_nonneg r n μ)]
  dsimp only [δ] at hrad
  linarith

end IntegralAndExistence

/-! ### 3. Sub-convexity under measure domination and similarity scaling -/

section SubconvexAndScaling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private theorem lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

/-- **Sub-convexity under measure domination**: if a probability measure `μ` is dominated by a
finite nonnegative linear combination `∑ i ∈ s, q i • μs i` of probability measures with finite
`r`-th moments (`0 < r`), and positive codebook sizes satisfy `∑ i ∈ s, ns i ≤ n`, then
`quantizationError r n μ ≤ ∑ i ∈ s, q i * quantizationError r (ns i) (μs i)`. -/
theorem quantizationError_le_sum_of_le_sum [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] {r : ℝ} (hr : 0 < r) {ι : Type*} (s : Finset ι)
    {μ : Measure X} {μs : ι → Measure X} [IsProbabilityMeasure μ]
    (hprob : ∀ i ∈ s, IsProbabilityMeasure (μs i))
    (hfin : ∀ i ∈ s, TauCeti.HasFiniteMoment (ENNReal.ofReal r) (μs i))
    (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hdom : μ ≤ ∑ i ∈ s, ENNReal.ofReal (q i) • μs i)
    {n : ℕ} (ns : ι → ℕ) (hns : ∀ i ∈ s, 1 ≤ ns i) (hsum : ∑ i ∈ s, ns i ≤ n)
    (hs : s.Nonempty) :
    quantizationError r n μ ≤ ∑ i ∈ s, q i * quantizationError r (ns i) (μs i) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set W : ℝ := ∑ i ∈ s, (q i + 1)
  have hW_pos : 0 < W := by
    obtain ⟨i₀, hi₀⟩ := hs
    calc 0 < q i₀ + 1 := by linarith [hq i₀ hi₀]
      _ ≤ ∑ i ∈ s, (q i + 1) :=
        Finset.single_le_sum (f := fun i ↦ q i + 1) (fun i hi ↦ by linarith [hq i hi]) hi₀
  set δ : ℝ := ε / W
  have hδ : 0 < δ := div_pos hε hW_pos
  have hex : ∀ i ∈ s, ∃ α : Finset X, α.Nonempty ∧ α.card ≤ ns i ∧
      ∫ x, Metric.infDist x (α : Set X) ^ r ∂μs i < quantizationError r (ns i) (μs i) + δ := by
    intro i hi
    have := hprob i hi
    let S : Set ℝ :=
      {v : ℝ | ∃ α : Finset X, α.Nonempty ∧ α.card ≤ ns i ∧
        v = ∫ x, Metric.infDist x (α : Set X) ^ r ∂μs i}
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (μs i)
    have hS_ne : S.Nonempty :=
      ⟨∫ x, Metric.infDist x (({x₀} : Finset X) : Set X) ^ r ∂μs i, {x₀},
        Finset.singleton_nonempty x₀, by simpa using hns i hi, rfl⟩
    have hlt : sInf S < quantizationError r (ns i) (μs i) + δ := by
      rw [← quantizationError_eq_sInf_integral hr (hfin i hi) (hns i hi)]
      linarith
    obtain ⟨v, ⟨α, hα, hcard, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨α, hα, hcard, hv⟩
  choose α hα_ne hα_card hα_int using hex
  let β : Finset X := s.attach.biUnion fun i ↦ α i.1 i.2
  have hβ_ne : β.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨x, hx⟩ := hα_ne i₀ hi₀
    exact ⟨x, Finset.mem_biUnion.mpr ⟨⟨i₀, hi₀⟩, Finset.mem_attach _ _, hx⟩⟩
  have hβ_card : β.card ≤ n := by
    calc β.card ≤ ∑ i ∈ s.attach, (α i.1 i.2).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ s.attach, ns i.1 := Finset.sum_le_sum fun i _ ↦ hα_card i.1 i.2
      _ = ∑ i ∈ s, ns i := Finset.sum_attach s ns
      _ ≤ n := hsum
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hpow :
      TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ^ r ≤
        ENNReal.ofReal (∑ i ∈ s.attach,
          q i.1 * ∫ x, Metric.infDist x (α i.1 i.2 : Set X) ^ r ∂μs i.1) := by
    have hle :
        TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ≤
          eLpNorm (fun x ↦ Metric.infEDist x (β : Set X)) (ENNReal.ofReal r) μ := by
      rw [wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist_aux]
      exact iInf₂_le_of_le β hβ_ne (iInf_le _ hβ_card)
    calc TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n μ ^ r
        ≤ eLpNorm (fun x ↦ Metric.infEDist x (β : Set X)) (ENNReal.ofReal r) μ ^ r :=
          ENNReal.rpow_le_rpow hle hr.le
      _ = ∫⁻ x, Metric.infEDist x (β : Set X) ^ r ∂μ := by
          have heq := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) hp0 ENNReal.ofReal_ne_top
            (Metric.continuous_infEDist (s := (β : Set X))).measurable.aemeasurable
          rw [ENNReal.toReal_ofReal hr.le] at heq
          exact heq
      _ ≤ ∫⁻ x, Metric.infEDist x (β : Set X) ^ r ∂(∑ i ∈ s, ENNReal.ofReal (q i) • μs i) :=
          lintegral_mono' hdom le_rfl
      _ = ∑ i ∈ s, ENNReal.ofReal (q i) *
            ∫⁻ x, Metric.infEDist x (β : Set X) ^ r ∂μs i := by
          rw [lintegral_finset_sum_measure]
          refine Finset.sum_congr rfl fun i _ ↦ lintegral_smul_measure _ _
      _ ≤ ∑ i ∈ s.attach, ENNReal.ofReal (q i.1) *
            ∫⁻ x, Metric.infEDist x (α i.1 i.2 : Set X) ^ r ∂μs i.1 := by
          rw [← Finset.sum_attach s
            (fun i ↦ ENNReal.ofReal (q i) * ∫⁻ x, Metric.infEDist x (β : Set X) ^ r ∂μs i)]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_right (lintegral_mono fun x ↦ ?_) _
          have hsub : (α i.1 i.2 : Set X) ⊆ (β : Set X) := by
            intro y hy
            exact Finset.mem_coe.mpr
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, Finset.mem_coe.mp hy⟩)
          exact ENNReal.rpow_le_rpow (Metric.infEDist_anti hsub) hr.le
      _ = ∑ i ∈ s.attach, ENNReal.ofReal (q i.1) *
            ENNReal.ofReal (∫ x, Metric.infDist x (α i.1 i.2 : Set X) ^ r ∂μs i.1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have := hprob i.1 i.2
          rw [ofReal_integral_infDist_rpow_eq_lintegral hr (hfin i.1 i.2) (hα_ne i.1 i.2)]
      _ = ENNReal.ofReal (∑ i ∈ s.attach,
            q i.1 * ∫ x, Metric.infDist x (α i.1 i.2 : Set X) ^ r ∂μs i.1) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          · refine Finset.sum_congr rfl fun i _ ↦
              (ENNReal.ofReal_mul (hq i.1 i.2)).symm
          · intro i _
            exact mul_nonneg (hq i.1 i.2)
              (integral_nonneg fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hq i.1 i.2)
      (integral_nonneg fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r)),
    ← quantizationRadError_def, ← quantizationError_def] at hreal
  calc quantizationError r n μ
      ≤ ∑ i ∈ s.attach, q i.1 * ∫ x, Metric.infDist x (α i.1 i.2 : Set X) ^ r ∂μs i.1 := hreal
    _ ≤ ∑ i ∈ s.attach, q i.1 * (quantizationError r (ns i.1) (μs i.1) + δ) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hα_int i.1 i.2).le (hq i.1 i.2)
    _ = (∑ i ∈ s, q i * quantizationError r (ns i) (μs i)) + (∑ i ∈ s, q i) * δ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [Finset.sum_attach s (fun i ↦ q i * quantizationError r (ns i) (μs i)),
          Finset.sum_attach s (fun i ↦ q i)]
    _ ≤ (∑ i ∈ s, q i * quantizationError r (ns i) (μs i)) + W * δ := by
        have hqW : ∑ i ∈ s, q i ≤ W :=
          Finset.sum_le_sum fun i _ ↦ by linarith
        linarith [mul_le_mul_of_nonneg_right hqW hδ.le]
    _ = (∑ i ∈ s, q i * quantizationError r (ns i) (μs i)) + ε := by
        rw [mul_div_cancel₀ _ hW_pos.ne']

/-- **Scaling under similarities** (upper bound): pushing a probability measure forward along a
similarity with scale factor `0 < c` scales the `n`-th quantization error of order `r > 0` by at
most `c ^ r`. -/
theorem quantizationError_map_similarity_le [BorelSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {S : X → X} {c : ℝ} (hc : 0 < c)
    (hS : ∀ x y, dist (S x) (S y) = c * dist x y) :
    quantizationError r n (μ.map S) ≤ c ^ r * quantizationError r n μ := by
  classical
  have hS_lip : LipschitzWith ⟨c, hc.le⟩ S :=
    LipschitzWith.of_dist_le_mul fun x y ↦ (hS x y).le
  have hS_meas : Measurable S := hS_lip.continuous.measurable
  have : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr ‹_›
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hS_edist : ∀ x y, edist (S x) (S y) = ENNReal.ofReal c * edist x y := fun x y ↦ by
    rw [edist_dist, edist_dist, hS x y, ENNReal.ofReal_mul hc.le]
  have hstep : ∀ α : Finset X, α.Nonempty → α.card ≤ n →
      quantizationError r n (μ.map S) ≤ c ^ r * ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ := by
    intro α hα hcard
    let β : Finset X := α.image S
    have hβ_ne : β.Nonempty := hα.image S
    have hβ_card : β.card ≤ n := Finset.card_image_le.trans hcard
    have hle :
        TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n (μ.map S) ≤
          eLpNorm (fun y ↦ Metric.infEDist y (β : Set X)) (ENNReal.ofReal r) (μ.map S) := by
      rw [wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist_aux]
      exact iInf₂_le_of_le β hβ_ne (iInf_le _ hβ_card)
    have hinf : ∀ x : X,
        Metric.infEDist (S x) (β : Set X) ≤ ENNReal.ofReal c * Metric.infEDist x (α : Set X) := by
      intro x
      have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
      rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, Metric.le_infEDist]
      intro a ha
      rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm, ← hS_edist x a]
      exact Metric.infEDist_le_edist_of_mem
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem S (Finset.mem_coe.mp ha)))
    have hpow :
        TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n (μ.map S) ^ r ≤
          ENNReal.ofReal (c ^ r * ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ) := by
      calc TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n (μ.map S) ^ r
          ≤ eLpNorm (fun y ↦ Metric.infEDist y (β : Set X))
              (ENNReal.ofReal r) (μ.map S) ^ r :=
            ENNReal.rpow_le_rpow hle hr.le
        _ = ∫⁻ y, Metric.infEDist y (β : Set X) ^ r ∂(μ.map S) := by
            have heq := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ.map S) hp0 ENNReal.ofReal_ne_top
              (Metric.continuous_infEDist (s := (β : Set X))).measurable.aemeasurable
            rw [ENNReal.toReal_ofReal hr.le] at heq
            exact heq
        _ = ∫⁻ x, Metric.infEDist (S x) (β : Set X) ^ r ∂μ :=
            lintegral_map
              ((ENNReal.continuous_rpow_const.comp
                (Metric.continuous_infEDist (s := (β : Set X)))).measurable) hS_meas
        _ ≤ ∫⁻ x, (ENNReal.ofReal c * Metric.infEDist x (α : Set X)) ^ r ∂μ :=
            lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hinf x) hr.le
        _ = ENNReal.ofReal c ^ r * ∫⁻ x, Metric.infEDist x (α : Set X) ^ r ∂μ := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
            exact lintegral_const_mul _
              (ENNReal.continuous_rpow_const.comp
                (Metric.continuous_infEDist (s := (α : Set X)))).measurable
        _ = ENNReal.ofReal (c ^ r * ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ) := by
            rw [ENNReal.ofReal_rpow_of_pos hc,
              ← ofReal_integral_infDist_rpow_eq_lintegral hr hfin hα,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le r)]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hc.le r)
      (integral_nonneg fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r))] at hreal
    rw [quantizationError_def, quantizationRadError_def]
    exact hreal
  have hcr : 0 < c ^ r := Real.rpow_pos_of_pos hc r
  rw [← div_le_iff₀' hcr, quantizationError_eq_sInf_integral hr hfin hn]
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  refine le_csInf ⟨∫ x, Metric.infDist x (({x₀} : Finset X) : Set X) ^ r ∂μ,
    {x₀}, Finset.singleton_nonempty x₀, by simpa using hn, rfl⟩ ?_
  rintro v ⟨α, hα, hcard, rfl⟩
  exact (div_le_iff₀' hcr).mpr (hstep α hα hcard)

/-- **Exact scaling under surjective similarities**: if `S` is a surjective similarity with scale
factor `0 < c`, then `quantizationError r n (μ.map S) = c ^ r * quantizationError r n μ`. -/
theorem quantizationError_map_similarity_eq [BorelSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ) {S : X → X} {c : ℝ} (hc : 0 < c)
    (hS : ∀ x y, dist (S x) (S y) = c * dist x y) (hsurj : Function.Surjective S) :
    quantizationError r n (μ.map S) = c ^ r * quantizationError r n μ := by
  classical
  refine le_antisymm (quantizationError_map_similarity_le hr hn hfin hc hS) ?_
  have hS_lip : LipschitzWith ⟨c, hc.le⟩ S :=
    LipschitzWith.of_dist_le_mul fun x y ↦ (hS x y).le
  have hS_meas : Measurable S := hS_lip.continuous.measurable
  have : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr ‹_›
  let g : X → X := Function.surjInv hsurj
  have hSg : ∀ y, S (g y) = y := Function.surjInv_eq hsurj
  have hS_edist : ∀ x y, edist (S x) (S y) = ENNReal.ofReal c * edist x y := fun x y ↦ by
    rw [edist_dist, edist_dist, hS x y, ENNReal.ofReal_mul hc.le]
  have hfin_map : TauCeti.HasFiniteMoment (ENNReal.ofReal r) (μ.map S) := by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 ENNReal.ofReal_ne_top (S x₀),
      ENNReal.toReal_ofReal hr.le]
    have hmeas1 : Measurable (fun y : X ↦ edist (S x₀) y ^ r) :=
      (ENNReal.continuous_rpow_const.comp (continuous_const.edist continuous_id)).measurable
    have hmeas2 : Measurable (fun y : X ↦ edist x₀ y ^ r) :=
      (ENNReal.continuous_rpow_const.comp (continuous_const.edist continuous_id)).measurable
    rw [lintegral_map hmeas1 hS_meas]
    simp_rw [hS_edist, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    rw [lintegral_const_mul _ hmeas2]
    have hmom := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0
      ENNReal.ofReal_ne_top x₀ μ).mp hfin
    rw [ENNReal.toReal_ofReal hr.le] at hmom
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top) hmom
  have hcr : 0 < c ^ r := Real.rpow_pos_of_pos hc r
  rw [quantizationError_eq_sInf_integral hr hfin_map hn]
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  refine le_csInf ⟨∫ y, Metric.infDist y (({S x₀} : Finset X) : Set X) ^ r ∂(μ.map S),
    {S x₀}, Finset.singleton_nonempty (S x₀), by simpa using hn, rfl⟩ ?_
  rintro v ⟨β, hβ, hcard, rfl⟩
  let α : Finset X := β.image g
  have hα_ne : α.Nonempty := hβ.image g
  have hα_card : α.card ≤ n := Finset.card_image_le.trans hcard
  have hdist_eq : ∀ x : X, Metric.infDist (S x) (β : Set X) = c * Metric.infDist x (α : Set X) := by
    intro x
    have hinf_e : Metric.infEDist (S x) (β : Set X) =
        ENNReal.ofReal c * Metric.infEDist x (α : Set X) := by
      refine le_antisymm ?_ ?_
      · have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
        rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, Metric.le_infEDist]
        intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm, ← hS_edist x (g b), hSg b]
        exact Metric.infEDist_le_edist_of_mem hb
      · rw [Metric.le_infEDist]
        intro b hb
        rw [← hSg b, hS_edist x (g b)]
        exact mul_le_mul_right (Metric.infEDist_le_edist_of_mem
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem g hb))) _
    change (Metric.infEDist (S x) (β : Set X)).toReal = c * (Metric.infEDist x (α : Set X)).toReal
    rw [hinf_e, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  have hint_eq :
      ∫ y, Metric.infDist y (β : Set X) ^ r ∂(μ.map S) =
        c ^ r * ∫ x, Metric.infDist x (α : Set X) ^ r ∂μ := by
    have hcont : Continuous (fun y : X ↦ Metric.infDist y (β : Set X) ^ r) :=
      (Metric.continuous_infDist_pt (β : Set X)).rpow_const fun _ ↦ Or.inr hr.le
    rw [integral_map hS_meas.aemeasurable hcont.aestronglyMeasurable]
    simp_rw [hdist_eq, Real.mul_rpow hc.le Metric.infDist_nonneg]
    exact integral_const_mul (c ^ r) _
  rw [hint_eq]
  exact mul_le_mul_of_nonneg_left (quantizationError_le_integral hr hfin hα_ne hα_card) hcr.le

end SubconvexAndScaling

/-! ### 4. Quantization dimension threshold criteria (Graf--Luschgy Proposition 11.3) -/

section QuantizationDimCriteria

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private theorem exists_real_between_coe_lt {s : ℝ} {x : EReal} (h : (s : EReal) < x) :
    ∃ s' : ℝ, s < s' ∧ (s' : EReal) < x := by
  induction x using EReal.rec with
  | bot => exact absurd h (not_lt_of_ge bot_le)
  | coe d =>
    have hsd : s < d := EReal.coe_lt_coe_iff.mp h
    exact ⟨(s + d) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top =>
    exact ⟨s + 1, by linarith, EReal.coe_lt_top (s + 1)⟩

private theorem exists_real_between_lt_coe {x : EReal} {s : ℝ} (h : x < (s : EReal)) :
    ∃ s' : ℝ, s' < s ∧ x < (s' : EReal) := by
  induction x using EReal.rec with
  | bot =>
    exact ⟨s - 1, by linarith, EReal.bot_lt_coe (s - 1)⟩
  | coe d =>
    have hds : d < s := EReal.coe_lt_coe_iff.mp h
    exact ⟨(d + s) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact absurd h (not_lt_of_ge le_top)

private theorem tendsto_neg_log_atTop {e : ℕ → ℝ} (hpos : ∀ᶠ n in Filter.atTop, 0 < e n)
    (htend : Filter.Tendsto e Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ -Real.log (e n)) Filter.atTop Filter.atTop := by
  have hgt : Filter.Tendsto e Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within e htend hpos
  exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hgt)

private theorem eventually_log_mul_rpow_eq {e : ℕ → ℝ} (hpos : ∀ᶠ n in Filter.atTop, 0 < e n)
    (htend : Filter.Tendsto e Filter.atTop (𝓝 0)) (s : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < -Real.log (e n) ∧ 0 < (n : ℝ) * e n ^ s ∧
        Real.log ((n : ℝ) * e n ^ s) =
          (-Real.log (e n)) * (Real.log (n : ℝ) / (-Real.log (e n)) - s) := by
  have hneg : ∀ᶠ n in Filter.atTop, 0 < -Real.log (e n) :=
    (tendsto_neg_log_atTop hpos htend).eventually (Filter.eventually_gt_atTop 0)
  filter_upwards [hpos, hneg, Filter.eventually_ge_atTop 1] with n hn_pos hnl hn1
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hprod : 0 < (n : ℝ) * e n ^ s := mul_pos hn_real (Real.rpow_pos_of_pos hn_pos s)
  refine ⟨hnl, hprod, ?_⟩
  rw [Real.log_mul hn_real.ne' (Real.rpow_pos_of_pos hn_pos s).ne',
    Real.log_rpow hn_pos]
  have hne : Real.log (e n) ≠ 0 := by linarith
  field_simp [hnl.ne', hne]
  ring

/-- `HasQuantizationDim r μ d` holds if and only if the dimension quotients
`log n / (-log e_{n,r}(μ))` converge to `d`. -/
theorem hasQuantizationDim_iff_tendsto (r : ℝ) (μ : Measure X) (d : ℝ) :
    HasQuantizationDim r μ d ↔
      Filter.Tendsto
        (fun n : ℕ ↦ Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)))
        Filter.atTop (𝓝 d) := by
  rw [hasQuantizationDim_iff, ← EReal.tendsto_coe]
  constructor
  · rintro ⟨hinf, hsup⟩
    exact tendsto_of_le_liminf_of_limsup_le hinf.ge hsup.le
  · intro ht
    exact ⟨ht.liminf_eq, ht.limsup_eq⟩

/-- **Upper quantization dimension bound from asymptotic `n * e_{n,r}(μ)^s ≤ M`**: if
`e_{n,r}(μ) > 0` eventually, `e_{n,r}(μ) → 0`, and `n * e_{n,r}(μ)^s` is eventually bounded above,
then `upperQuantizationDim r μ ≤ s`. -/
theorem upperQuantizationDim_le_of_eventually_mul_rpow_le {r : ℝ} {μ : Measure X}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < quantizationRadError r n μ)
    (htend : Filter.Tendsto (fun n ↦ quantizationRadError r n μ) Filter.atTop (𝓝 0))
    {s : ℝ} (hbd : ∃ M : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * quantizationRadError r n μ ^ s ≤ M) :
    upperQuantizationDim r μ ≤ (s : EReal) := by
  obtain ⟨M, hM⟩ := hbd
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal) ≤
        ((s + Real.log M' / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal) := by
    filter_upwards [eventually_log_mul_rpow_eq hpos htend s, hM] with n ⟨hnl, hprod, hlog⟩ hnM
    have hlog_le : Real.log ((n : ℝ) * quantizationRadError r n μ ^ s) ≤ Real.log M' :=
      Real.log_le_log hprod (hnM.trans (le_max_left M 1))
    rw [hlog] at hlog_le
    have hdiv :
        Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) - s ≤
          Real.log M' / (-Real.log (quantizationRadError r n μ)) := by
      rw [le_div_iff₀' hnl]
      linarith
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have ht_rhs :
      Filter.Tendsto
        (fun n : ℕ ↦ ((s + Real.log M' / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal))
        Filter.atTop (𝓝 (s : EReal)) := by
    rw [EReal.tendsto_coe]
    have h0 : Filter.Tendsto
        (fun n : ℕ ↦ Real.log M' / (-Real.log (quantizationRadError r n μ)))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_neg_log_atTop hpos htend)
    simpa using tendsto_const_nhds.add h0
  rw [upperQuantizationDim_def, ← ht_rhs.limsup_eq]
  exact Filter.limsup_le_limsup hev

/-- **Lower quantization dimension bound from asymptotic `c ≤ n * e_{n,r}(μ)^t`**: if
`e_{n,r}(μ) > 0` eventually, `e_{n,r}(μ) → 0`, and `n * e_{n,r}(μ)^t` is eventually bounded below
by a positive constant `c`, then `t ≤ lowerQuantizationDim r μ`. -/
theorem le_lowerQuantizationDim_of_eventually_le_mul_rpow {r : ℝ} {μ : Measure X}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < quantizationRadError r n μ)
    (htend : Filter.Tendsto (fun n ↦ quantizationRadError r n μ) Filter.atTop (𝓝 0))
    {t : ℝ} (hbd : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c ≤ (n : ℝ) * quantizationRadError r n μ ^ t) :
    (t : EReal) ≤ lowerQuantizationDim r μ := by
  obtain ⟨c, hc, hM⟩ := hbd
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((t + Real.log c / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal) ≤
        ((Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal) := by
    filter_upwards [eventually_log_mul_rpow_eq hpos htend t, hM] with n ⟨hnl, _, hlog⟩ hnc
    have hlog_ge : Real.log c ≤ Real.log ((n : ℝ) * quantizationRadError r n μ ^ t) :=
      Real.log_le_log hc hnc
    rw [hlog] at hlog_ge
    have hdiv :
        Real.log c / (-Real.log (quantizationRadError r n μ)) ≤
          Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) - t := by
      rw [div_le_iff₀' hnl]
      linarith
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have ht_lhs :
      Filter.Tendsto
        (fun n : ℕ ↦ ((t + Real.log c / (-Real.log (quantizationRadError r n μ)) : ℝ) : EReal))
        Filter.atTop (𝓝 (t : EReal)) := by
    rw [EReal.tendsto_coe]
    have h0 : Filter.Tendsto
        (fun n : ℕ ↦ Real.log c / (-Real.log (quantizationRadError r n μ)))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_neg_log_atTop hpos htend)
    simpa using tendsto_const_nhds.add h0
  rw [lowerQuantizationDim_def, ← ht_lhs.liminf_eq]
  exact Filter.liminf_le_liminf hev

/-- For any exponent `s` strictly below `lowerQuantizationDim r μ`, the sequence
`n * e_{n,r}(μ)^s` diverges to `+∞`. -/
theorem tendsto_mul_rpow_atTop_of_lt_lowerQuantizationDim {r : ℝ} {μ : Measure X}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < quantizationRadError r n μ)
    (htend : Filter.Tendsto (fun n ↦ quantizationRadError r n μ) Filter.atTop (𝓝 0))
    {s : ℝ} (hs : (s : EReal) < lowerQuantizationDim r μ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * quantizationRadError r n μ ^ s)
      Filter.atTop Filter.atTop := by
  obtain ⟨s', hss', hs'lt⟩ := exists_real_between_coe_lt hs
  have hev_lt : ∀ᶠ n : ℕ in Filter.atTop,
      s' < Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) := by
    have h := Filter.eventually_lt_of_lt_liminf hs'lt
    exact h.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hlog_top :
      Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * quantizationRadError r n μ ^ s))
        Filter.atTop Filter.atTop := by
    have hmul :
        Filter.Tendsto (fun n : ℕ ↦ (-Real.log (quantizationRadError r n μ)) * (s' - s))
          Filter.atTop Filter.atTop :=
      (tendsto_neg_log_atTop hpos htend).atTop_mul_const (sub_pos.mpr hss')
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hmul
    filter_upwards [eventually_log_mul_rpow_eq hpos htend s, hev_lt] with n ⟨hnl, _, hlog⟩ hlt
    rw [hlog]
    exact mul_le_mul_of_nonneg_left (by linarith) hnl.le
  refine (Real.tendsto_exp_atTop.comp hlog_top).congr' ?_
  filter_upwards [eventually_log_mul_rpow_eq hpos htend s] with n ⟨_, hprod, _⟩
  exact Real.exp_log hprod

/-- For any exponent `s` strictly above `lowerQuantizationDim r μ`, the `EReal`-valued `liminf`
of `n * e_{n,r}(μ)^s` equals `0`. -/
theorem liminf_mul_rpow_eq_zero_of_lowerQuantizationDim_lt {r : ℝ} {μ : Measure X}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < quantizationRadError r n μ)
    (htend : Filter.Tendsto (fun n ↦ quantizationRadError r n μ) Filter.atTop (𝓝 0))
    {s : ℝ} (hs : lowerQuantizationDim r μ < (s : EReal)) :
    Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal))
      Filter.atTop = 0 := by
  obtain ⟨s', hs's, hlt_s'⟩ := exists_real_between_lt_coe hs
  have hfreq_lt : ∃ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) < s' := by
    have h := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_s'
    exact h.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hge0 : (0 : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal))
        Filter.atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    exact Filter.Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr
      (mul_nonneg (Nat.cast_nonneg n)
        (Real.rpow_nonneg (quantizationRadError_nonneg r n μ) s))
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal))
        Filter.atTop ≤ (ε : EReal) := by
    intro ε hε
    have hbot :
        Filter.Tendsto (fun n : ℕ ↦ (-Real.log (quantizationRadError r n μ)) * (s' - s))
          Filter.atTop Filter.atBot :=
      (tendsto_neg_log_atTop hpos htend).atTop_mul_const_of_neg (sub_neg.mpr hs's)
    have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
        (-Real.log (quantizationRadError r n μ)) * (s' - s) < Real.log ε :=
      hbot.eventually (Filter.eventually_lt_atBot (Real.log ε))
    have hfreq_le : ∃ᶠ n : ℕ in Filter.atTop,
        (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal) ≤ (ε : EReal) := by
      refine (hfreq_lt.and_eventually
        ((eventually_log_mul_rpow_eq hpos htend s).and hev_log)).mono ?_
      rintro n ⟨hlt, ⟨hnl, hprod, hlog⟩, hbl⟩
      have hlog_lt : Real.log ((n : ℝ) * quantizationRadError r n μ ^ s) < Real.log ε := by
        rw [hlog]
        exact (mul_lt_mul_of_pos_left (by linarith) hnl).trans hbl
      exact EReal.coe_le_coe_iff.mpr ((Real.log_lt_log_iff hprod hε).mp hlog_lt).le
    exact Filter.liminf_le_of_frequently_le' hfreq_le
  refine le_antisymm ?_ hge0
  generalize
    Filter.liminf (fun n : ℕ ↦ (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal))
      Filter.atTop = L at hle_eps ⊢
  cases L using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa using EReal.coe_le_coe_iff.mp (hle_eps ε hε))
  | top =>
    exact absurd (hle_eps 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top 1))

/-- For any exponent `s` strictly below `upperQuantizationDim r μ`, the `EReal`-valued `limsup`
of `n * e_{n,r}(μ)^s` equals `⊤`. -/
theorem limsup_mul_rpow_eq_top_of_lt_upperQuantizationDim {r : ℝ} {μ : Measure X}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < quantizationRadError r n μ)
    (htend : Filter.Tendsto (fun n ↦ quantizationRadError r n μ) Filter.atTop (𝓝 0))
    {s : ℝ} (hs : (s : EReal) < upperQuantizationDim r μ) :
    Filter.limsup (fun n : ℕ ↦ (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal))
      Filter.atTop = ⊤ := by
  obtain ⟨s', hss', hs'lt⟩ := exists_real_between_coe_lt hs
  have hfreq_gt : ∃ᶠ n : ℕ in Filter.atTop,
      s' < Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) := by
    have h := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hs'lt
    exact h.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hge_all : ∀ M : ℝ, (M : EReal) ≤
      Filter.limsup (fun n : ℕ ↦ (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal))
        Filter.atTop := by
    intro M
    set M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have htop :
        Filter.Tendsto (fun n : ℕ ↦ (-Real.log (quantizationRadError r n μ)) * (s' - s))
          Filter.atTop Filter.atTop :=
      (tendsto_neg_log_atTop hpos htend).atTop_mul_const (sub_pos.mpr hss')
    have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log M' < (-Real.log (quantizationRadError r n μ)) * (s' - s) :=
      htop.eventually (Filter.eventually_gt_atTop (Real.log M'))
    have hfreq_ge : ∃ᶠ n : ℕ in Filter.atTop,
        (M : EReal) ≤ (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal) := by
      refine (hfreq_gt.and_eventually
        ((eventually_log_mul_rpow_eq hpos htend s).and hev_log)).mono ?_
      rintro n ⟨hlt, ⟨hnl, hprod, hlog⟩, hbl⟩
      have hlog_gt : Real.log M' < Real.log ((n : ℝ) * quantizationRadError r n μ ^ s) := by
        rw [hlog]
        exact hbl.trans (mul_lt_mul_of_pos_left (by linarith) hnl)
      have hgt : M' < (n : ℝ) * quantizationRadError r n μ ^ s :=
        (Real.log_lt_log_iff hM'_pos hprod).mp hlog_gt
      exact EReal.coe_le_coe_iff.mpr ((le_max_left M 1).trans hgt.le)
    exact Filter.le_limsup_of_frequently_le hfreq_ge (by isBoundedDefault)
  generalize
    Filter.limsup (fun n : ℕ ↦ (((n : ℝ) * quantizationRadError r n μ ^ s : ℝ) : EReal))
      Filter.atTop = L at hge_all ⊢
  cases L using EReal.rec with
  | bot => exact absurd (hge_all 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe a =>
    have h := EReal.coe_le_coe_iff.mp (hge_all (a + 1))
    linarith
  | top => rfl

/-- For any exponent `s` strictly above `upperQuantizationDim r μ`, the sequence
`n * e_{n,r}(μ)^s` converges to `0`. -/
theorem tendsto_mul_rpow_zero_of_upperQuantizationDim_lt {r : ℝ} {μ : Measure X}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < quantizationRadError r n μ)
    (htend : Filter.Tendsto (fun n ↦ quantizationRadError r n μ) Filter.atTop (𝓝 0))
    {s : ℝ} (hs : upperQuantizationDim r μ < (s : EReal)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * quantizationRadError r n μ ^ s)
      Filter.atTop (𝓝 0) := by
  obtain ⟨s', hs's, hlt_s'⟩ := exists_real_between_lt_coe hs
  have hev_lt : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (-Real.log (quantizationRadError r n μ)) < s' := by
    have h := Filter.eventually_lt_of_limsup_lt hlt_s'
    exact h.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  have hlog_bot :
      Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) * quantizationRadError r n μ ^ s))
        Filter.atTop Filter.atBot := by
    have hmul :
        Filter.Tendsto (fun n : ℕ ↦ (-Real.log (quantizationRadError r n μ)) * (s' - s))
          Filter.atTop Filter.atBot :=
      (tendsto_neg_log_atTop hpos htend).atTop_mul_const_of_neg (sub_neg.mpr hs's)
    refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hmul
    filter_upwards [eventually_log_mul_rpow_eq hpos htend s, hev_lt] with n ⟨hnl, _, hlog⟩ hlt
    rw [hlog]
    exact mul_le_mul_of_nonneg_left (by linarith) hnl.le
  refine (Real.tendsto_exp_atBot.comp hlog_bot).congr' ?_
  filter_upwards [eventually_log_mul_rpow_eq hpos htend s] with n ⟨_, hprod, _⟩
  exact Real.exp_log hprod

end QuantizationDimCriteria

/-! ### 5. Reversed Hölder inequality on finite sums -/

section ReversedHolder

/-- **Reversed Hölder inequality on finite sums**: for strictly positive `x, y` on a finite
index set `s` and exponent `p > 1`,
`(∑ i ∈ s, (x i)^(1/p))^p * (∑ i ∈ s, (y i)^(-1/(p-1)))^(-(p-1)) ≤ ∑ i ∈ s, x i * y i`. -/
theorem reversed_holder_sum {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hy : ∀ i ∈ s, 0 < y i) {p : ℝ} (hp : 1 < p) :
    ((∑ i ∈ s, x i ^ (1 / p)) ^ p) *
      ((∑ i ∈ s, y i ^ (-(1 / (p - 1)))) ^ (-(p - 1))) ≤
    ∑ i ∈ s, x i * y i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    simp [Real.zero_rpow hp0]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp only [q]
    field_simp [hp0.ne', hp1.ne']
    ring
  let f : ι → ℝ := fun i ↦ (x i * y i) ^ (1 / p)
  let g : ι → ℝ := fun i ↦ y i ^ (-(1 / p))
  have hf_nn : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦
    Real.rpow_nonneg (mul_pos (hx i hi) (hy i hi)).le _
  have hg_nn : ∀ i ∈ s, 0 ≤ g i := fun i hi ↦
    Real.rpow_nonneg (hy i hi).le _
  have hfg : ∑ i ∈ s, f i * g i = ∑ i ∈ s, x i ^ (1 / p) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [f, g]
    rw [Real.mul_rpow (hx i hi).le (hy i hi).le, mul_assoc, ← Real.rpow_add (hy i hi),
      add_neg_cancel, Real.rpow_zero, mul_one]
  have hf_pow : ∑ i ∈ s, f i ^ p = ∑ i ∈ s, x i * y i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [f]
    rw [← Real.rpow_mul (mul_pos (hx i hi) (hy i hi)).le, one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hg_pow : ∑ i ∈ s, g i ^ q = ∑ i ∈ s, y i ^ (-(1 / (p - 1))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [g, q]
    rw [← Real.rpow_mul (hy i hi).le]
    congr 1
    field_simp [hp0.ne', hp1.ne']
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hf_nn hg_nn
  rw [hfg, hf_pow, hg_pow] at hholder
  set A : ℝ := ∑ i ∈ s, x i * y i
  set B : ℝ := ∑ i ∈ s, y i ^ (-(1 / (p - 1)))
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i hi ↦ (mul_pos (hx i hi) (hy i hi)).le
  have hB_pos : 0 < B :=
    Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hy i hi) _) hs
  have hsum_nn : 0 ≤ ∑ i ∈ s, x i ^ (1 / p) :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi).le _
  have hrpow :
      (∑ i ∈ s, x i ^ (1 / p)) ^ p ≤ (A ^ (1 / p) * B ^ (1 / q)) ^ p :=
    Real.rpow_le_rpow hsum_nn hholder hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_pos.le _),
    ← Real.rpow_mul hA_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hB_pos.le] at hrpow
  have hqp : 1 / q * p = p - 1 := by
    dsimp only [q]
    field_simp [hp0.ne', hp1.ne']
  rw [hqp] at hrpow
  have hBp_pos : 0 < B ^ (-(p - 1)) := Real.rpow_pos_of_pos hB_pos _
  calc (∑ i ∈ s, x i ^ (1 / p)) ^ p * B ^ (-(p - 1))
      ≤ (A * B ^ (p - 1)) * B ^ (-(p - 1)) := mul_le_mul_of_nonneg_right hrpow hBp_pos.le
    _ = A * (B ^ (p - 1) * B ^ (-(p - 1))) := mul_assoc _ _ _
    _ = A := by rw [← Real.rpow_add hB_pos, add_neg_cancel, Real.rpow_zero, mul_one]

end ReversedHolder

/-! ### 6. Concrete non-degenerate example: uniform measure on `[0, 1]` -/

section UniformExample

/-- The uniform probability measure on `[0, 1]` (realized as
`volume.restrict (Set.Icc (0 : ℝ) 1)`) has quantization dimension `1` for every order `0 < r`. -/
theorem hasQuantizationDim_volume_Icc_zero_one {r : ℝ} (hr : 0 < r) :
    HasQuantizationDim r (volume.restrict (Set.Icc (0 : ℝ) 1)) 1 := by
  classical
  set I : Set ℝ := Set.Icc (0 : ℝ) 1
  set μ : Measure ℝ := volume.restrict I
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, I, Real.volume_Icc]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμI : μ Iᶜ = 0 := by
    rw [Measure.restrict_apply hI_meas.compl, Set.compl_inter_self, measure_empty]
  have hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal r) μ :=
    hasFiniteMoment_of_compact_support isCompact_Icc hμI (ENNReal.ofReal r)
  have htend : Filter.Tendsto (fun n ↦ quantizationRadError r n μ) Filter.atTop (𝓝 0) :=
    tendsto_quantizationRadError_zero_of_compact_support isCompact_Icc hμI hr
  have hupper : ∀ n : ℕ, 1 ≤ n → quantizationRadError r n μ ≤ 1 / (2 * (n : ℝ)) := by
    intro n hn
    have hn_pos_nat : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    let c : ℕ → ℝ := fun k ↦ ((2 * k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))
    let α : Finset ℝ := (Finset.range n).image c
    have hα_ne : α.Nonempty :=
      ⟨c 0, Finset.mem_image_of_mem c (Finset.mem_range.mpr hn_pos_nat)⟩
    have hα_card : α.card ≤ n := Finset.card_image_le.trans (by simp)
    have hpt : ∀ x ∈ I, Metric.infDist x (α : Set ℝ) ≤ 1 / (2 * (n : ℝ)) := by
      intro x hx
      let k : ℕ := min (Nat.floor ((n : ℝ) * x)) (n - 1)
      have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn_pos_nat zero_lt_one)
      have hck : c k ∈ (α : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_range.mpr hk_lt))
      refine (Metric.infDist_le_dist_of_mem hck).trans ?_
      rw [Real.dist_eq, abs_le]
      have hkx : (k : ℝ) ≤ (n : ℝ) * x ∧ (n : ℝ) * x ≤ (k : ℝ) + 1 := by
        by_cases hfl : Nat.floor ((n : ℝ) * x) ≤ n - 1
        · have hkeq : k = Nat.floor ((n : ℝ) * x) := min_eq_left hfl
          rw [hkeq]
          exact ⟨Nat.floor_le (mul_nonneg hn_pos.le hx.1), (Nat.lt_floor_add_one _).le⟩
        · have hkeq : k = n - 1 := min_eq_right (le_of_not_ge hfl)
          have hnx_ge : (n : ℝ) ≤ (n : ℝ) * x := by
            have hge : n ≤ Nat.floor ((n : ℝ) * x) := by omega
            exact (Nat.cast_le.mpr hge).trans (Nat.floor_le (mul_nonneg hn_pos.le hx.1))
          have hnx_le : (n : ℝ) * x ≤ (n : ℝ) := by nlinarith [hx.2]
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
          rw [hkeq, hcast]
          constructor <;> linarith
      have hck_val : c k = (2 * (k : ℝ) + 1) / (2 * (n : ℝ)) := by
        dsimp only [c]
        push_cast
        rfl
      rw [hck_val]
      constructor
      · rw [le_sub_iff_add_le]
        have hsum : -(1 / (2 * (n : ℝ))) + (2 * (k : ℝ) + 1) / (2 * (n : ℝ)) =
            (k : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne']
          ring
        rw [hsum, div_le_iff₀ hn_pos]
        linarith [hkx.1]
      · rw [sub_le_iff_le_add]
        have hsum : 1 / (2 * (n : ℝ)) + (2 * (k : ℝ) + 1) / (2 * (n : ℝ)) =
            ((k : ℝ) + 1) / (n : ℝ) := by
          field_simp [hn_pos.ne']
          ring
        rw [hsum, le_div_iff₀ hn_pos]
        linarith [hkx.2]
    have hint_le :
        ∫ x, Metric.infDist x (α : Set ℝ) ^ r ∂μ ≤ (1 / (2 * (n : ℝ))) ^ r := by
      have hconst : ∫ _, (1 / (2 * (n : ℝ))) ^ r ∂μ = (1 / (2 * (n : ℝ))) ^ r := by
        simp [integral_const]
      rw [← hconst]
      refine integral_mono_ae (integrable_infDist_rpow_of_hasFiniteMoment hr hfin hα_ne)
        (integrable_const _) ?_
      filter_upwards [mem_ae_iff.mpr hμI] with x hx
      exact Real.rpow_le_rpow Metric.infDist_nonneg (hpt x hx) hr.le
    have hV := (quantizationError_le_integral hr hfin hα_ne hα_card).trans hint_le
    have he := Real.rpow_le_rpow (quantizationError_nonneg r n μ) hV (inv_nonneg.mpr hr.le)
    rw [quantizationError_rpow_inv_eq_quantizationRadError hr,
      Real.rpow_rpow_inv (by positivity) hr.ne'] at he
    exact he
  have hlower : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) ^ r⁻¹ * (1 / (4 * (n : ℝ))) ≤ quantizationRadError r n μ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    set δ : ℝ := 1 / (4 * (n : ℝ))
    have hδ : 0 < δ := by positivity
    have hV_ge : (1 / 2 : ℝ) * δ ^ r ≤ quantizationError r n μ := by
      rw [quantizationError_eq_sInf_integral hr hfin hn]
      refine le_csInf ⟨∫ x, Metric.infDist x (({0} : Finset ℝ) : Set ℝ) ^ r ∂μ,
        {0}, Finset.singleton_nonempty 0, by simpa using hn, rfl⟩ ?_
      rintro v ⟨α, hα_ne, hα_card, rfl⟩
      let U : Set ℝ := ⋃ a ∈ α, Metric.ball a δ
      let S : Set ℝ := I \ U
      have hU_meas : MeasurableSet U :=
        Finset.measurableSet_biUnion α fun a _ ↦ measurableSet_ball
      have hS_meas : MeasurableSet S := hI_meas.diff hU_meas
      have hvolU : volume U ≤ ENNReal.ofReal (1 / 2) := by
        calc volume U
            ≤ ∑ a ∈ α, volume (Metric.ball a δ) := measure_biUnion_finset_le α _
          _ = (α.card : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
              simp [Real.volume_ball]
          _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * δ) :=
              mul_le_mul_left (Nat.cast_le.mpr hα_card) _
          _ = ENNReal.ofReal ((n : ℝ) * (2 * δ)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          _ = ENNReal.ofReal (1 / 2) := by
              congr 1
              dsimp only [δ]
              field_simp [hn_pos.ne']
              ring
      have hμS : ENNReal.ofReal (1 / 2) ≤ μ S := by
        have hsub : I ⊆ S ∪ U := fun x hx ↦ by
          by_cases hU : x ∈ U
          · exact Or.inr hU
          · exact Or.inl ⟨hx, hU⟩
        have h1 : (1 : ℝ≥0∞) ≤ volume S + volume U := by
          calc (1 : ℝ≥0∞) = volume I := by simp [I, Real.volume_Icc]
            _ ≤ volume (S ∪ U) := measure_mono hsub
            _ ≤ volume S + volume U := measure_union_le S U
        have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        have hvolS : ENNReal.ofReal (1 / 2) ≤ volume S := by
          have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
              volume S + ENNReal.ofReal (1 / 2) :=
            hhalf.symm ▸ h1.trans (add_le_add_right hvolU _)
          exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2
        have hSI : S ∩ I = S := Set.inter_eq_left.mpr Set.sdiff_subset
        rw [Measure.restrict_apply hS_meas, hSI]
        exact hvolS
      have hdist_S : ∀ x ∈ S, δ ≤ Metric.infDist x (α : Set ℝ) := by
        intro x hx
        rw [Metric.le_infDist hα_ne]
        intro a ha
        have hnot : x ∉ Metric.ball a δ := fun hmem ↦
          hx.2 (Set.mem_biUnion (Finset.mem_coe.mp ha) hmem)
        exact not_lt.mp (Metric.mem_ball.not.mp hnot)
      have hlint :
          ENNReal.ofReal ((1 / 2 : ℝ) * δ ^ r) ≤
            ∫⁻ x, Metric.infEDist x (α : Set ℝ) ^ r ∂μ := by
        calc ENNReal.ofReal ((1 / 2 : ℝ) * δ ^ r)
            = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (δ ^ r) :=
              ENNReal.ofReal_mul (by norm_num)
          _ ≤ μ S * ENNReal.ofReal (δ ^ r) := mul_le_mul_left hμS _
          _ = ∫⁻ _ in S, ENNReal.ofReal (δ ^ r) ∂μ := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ x in S, Metric.infEDist x (α : Set ℝ) ^ r ∂μ := by
              refine setLIntegral_mono' hS_meas fun x hx ↦ ?_
              rw [← ofReal_infDist_rpow_eq_infEDist_rpow hα_ne x hr]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ.le (hdist_S x hx) hr.le)
          _ ≤ ∫⁻ x, Metric.infEDist x (α : Set ℝ) ^ r ∂μ :=
              setLIntegral_le_lintegral S _
      rw [← ofReal_integral_infDist_rpow_eq_lintegral hr hfin hα_ne] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff
        (integral_nonneg fun x ↦ Real.rpow_nonneg Metric.infDist_nonneg r)).mp hlint
    have he := Real.rpow_le_rpow (by positivity) hV_ge (inv_nonneg.mpr hr.le)
    rw [quantizationError_rpow_inv_eq_quantizationRadError hr,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le r),
      Real.rpow_rpow_inv hδ.le hr.ne'] at he
    exact he
  have hpos : ∀ᶠ n in Filter.atTop, 0 < quantizationRadError r n μ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    exact lt_of_lt_of_le (by positivity) (hlower n hn)
  have hup_le : upperQuantizationDim r μ ≤ (1 : EReal) := by
    refine upperQuantizationDim_le_of_eventually_mul_rpow_le hpos htend ⟨1 / 2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [Real.rpow_one]
    calc (n : ℝ) * quantizationRadError r n μ
        ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_left (hupper n hn) hn_pos.le
      _ = 1 / 2 := by field_simp [hn_pos.ne']
  have hlo_ge : (1 : EReal) ≤ lowerQuantizationDim r μ := by
    refine le_lowerQuantizationDim_of_eventually_le_mul_rpow hpos htend
      ⟨(1 / 2 : ℝ) ^ r⁻¹ / 4, by positivity, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [Real.rpow_one]
    calc (1 / 2 : ℝ) ^ r⁻¹ / 4
        = (n : ℝ) * ((1 / 2 : ℝ) ^ r⁻¹ * (1 / (4 * (n : ℝ)))) := by
          field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) * quantizationRadError r n μ :=
          mul_le_mul_of_nonneg_left (hlower n hn) hn_pos.le
  have hle := lowerQuantizationDim_le_upperQuantizationDim r μ
  exact ⟨le_antisymm (hle.trans hup_le) hlo_ge, le_antisymm hup_le (hlo_ge.trans hle)⟩

end UniformExample

end MeasureTheory
