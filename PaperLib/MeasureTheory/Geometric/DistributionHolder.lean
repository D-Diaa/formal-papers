module

public import PaperLib.Analysis.Holder.Pointwise
public import PaperLib.Analysis.Real.PointwiseHolder
public import PaperLib.MeasureTheory.Geometric.PointwiseDimension
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import TauCeti.MeasureTheory.Measure.Stieltjes

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Cdf

/-!
# Distribution Functions, Pointwise Hölder Exponents, and Local Dimensions

This module bridges local pointwise Hölder regularity (`PaperLib.Analysis.Real.PointwiseHolder`)
and pointwise (local) measure dimension (`PaperLib.MeasureTheory.Geometric.PointwiseDimension`)
for cumulative distribution functions on `ℝ`, together with monotone parity-reduction, support
localization, and secant-slope tools for higher-order polynomial reduction.

For any Stieltjes function `f : StieltjesFunction ℝ` and basepoint `t₀ : ℝ`, we prove the
Jaerisch–Sumi identity
`Real.simplePointwiseHolderExponent f t₀ = MeasureTheory.lowerPointwiseDim f.measure t₀`
without finiteness or atomlessness hypotheses, and specialize it both to arbitrary real measures
satisfying local left-ray finiteness `∃ r₀ > 0, μ (Set.Iic (t₀ + r₀)) < ⊤` (as well as
open-ray variants `Set.Iio` and `MeasureTheory.Measure.cumulativeStieltjes`) and to
`ProbabilityTheory.cdf μ` of Borel probability measures.

We also define the pointwise-dimension level sets `MeasureTheory.lowerPointwiseDimLevelSet`,
`MeasureTheory.upperPointwiseDimLevelSet`, and `MeasureTheory.exactPointwiseDimLevelSet`, prove
localization off closed full-measure sets and outside `μ.support`, show that monotone difference
quotients vanish whenever they converge along even powers (reducing polynomial Hölder equality to
odd positive-limit exclusion), establish algebraic secant-slope and symmetric binomial estimates,
and verify exact formulas on the uniform measure on `[0, 1]`, Dirac masses, and the
Cantor–Lebesgue function (`TauCeti.cantorFunction`).

## Main declarations

* Pointwise-dimension level sets & localization: `MeasureTheory.lowerPointwiseDimLevelSet`,
  `MeasureTheory.upperPointwiseDimLevelSet`, `MeasureTheory.exactPointwiseDimLevelSet`,
  `MeasureTheory.lowerPointwiseDim_restrict_of_mem_nhds`,
  `MeasureTheory.lowerPointwiseDim_eq_top_of_notMem_support`,
  `MeasureTheory.lowerPointwiseDimLevelSet_subset_of_isClosed`,
  `MeasureTheory.lowerPointwiseDim_eq_zero_of_measure_singleton_ne_zero`.
* Simple pointwise Hölder exponent = lower pointwise dimension:
  `StieltjesFunction.simplePointwiseHolderExponent_eq_lowerPointwiseDim`,
  `MeasureTheory.Measure.simpleHolderExponent_measureReal_Iic_eq_of_local`,
  `MeasureTheory.Measure.simplePointwiseHolderExponent_measureReal_Iic_eq`,
  `MeasureTheory.Measure.simplePointwiseHolderExponent_measureReal_Iio_eq`,
  `MeasureTheory.Measure.simplePointwiseHolderExponent_cumulativeStieltjes_eq`,
  `ProbabilityTheory.simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim`,
  `ProbabilityTheory.simplePointwiseHolderLevelSet_cdf_eq`,
  `ProbabilityTheory.pointwiseHolderLevelSet_cdf_eq_of_lt_one`.
* Monotone parity reduction, support plateaus, and secant-slope estimates:
  `Real.tendsto_div_pow_sub_nonneg_of_monotone`,
  `Real.tendsto_div_pow_sub_eq_zero_of_monotone_of_even`,
  `Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_monotone`,
  `MeasureTheory.Measure.measureReal_Iic_eventuallyEq_const_of_notMem`,
  `ProbabilityTheory.pointwiseHolderExponent_cdf_eq_lowerPointwiseDim_of_odd_no_pos_limit`,
  `Real.sub_div_pow_eq_convex_combo`, `Real.two_mul_half_pow_le_add_one_sub_pow`,
  `Real.add_one_sub_pow_le_one`, `Real.tendsto_add_one_sub_pow_div_pow_sub_one`,
  `Real.exists_bounds_add_one_sub_pow_div_pow_sub_one`.
* Concrete distribution witnesses:
  `MeasureTheory.pointwiseHolderExponent_volume_restrict_Icc_mem_Ioo`,
  `MeasureTheory.pointwiseHolderExponent_volume_restrict_Icc_zero`,
  `ProbabilityTheory.pointwiseHolderExponent_cdf_dirac_self`,
  `ProbabilityTheory.pointwiseHolderExponent_cdf_dirac_ne`,
  `MeasureTheory.lowerPointwiseDim_cantorStieltjesFunction_of_mem`,
  `MeasureTheory.pointwiseHolderExponent_cantorFunction_of_mem`,
  `MeasureTheory.pointwiseHolderLevelSet_cantorFunction_log_two_div_log_three`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### 1. Pointwise Dimension Level Sets and Localization -/

section LevelSetsAndLocalization

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The lower pointwise dimension `α`-level set
`{x : X | (lowerPointwiseDim μ x : EReal) = (α : EReal)}`. -/
def lowerPointwiseDimLevelSet (μ : Measure X) (α : ℝ) : Set X :=
  {x : X | (lowerPointwiseDim μ x : EReal) = (α : EReal)}

/-- Definitional unfolding of `MeasureTheory.lowerPointwiseDimLevelSet`. -/
theorem lowerPointwiseDimLevelSet_def (μ : Measure X) (α : ℝ) :
    lowerPointwiseDimLevelSet μ α =
      {x : X | (lowerPointwiseDim μ x : EReal) = (α : EReal)} := rfl

/-- Membership characterization for `MeasureTheory.lowerPointwiseDimLevelSet`. -/
@[simp, grind =]
theorem mem_lowerPointwiseDimLevelSet {μ : Measure X} {α : ℝ} {x : X} :
    x ∈ lowerPointwiseDimLevelSet μ α ↔ (lowerPointwiseDim μ x : EReal) = (α : EReal) := Iff.rfl

/-- The upper pointwise dimension `α`-level set
`{x : X | (upperPointwiseDim μ x : EReal) = (α : EReal)}`. -/
def upperPointwiseDimLevelSet (μ : Measure X) (α : ℝ) : Set X :=
  {x : X | (upperPointwiseDim μ x : EReal) = (α : EReal)}

/-- Definitional unfolding of `MeasureTheory.upperPointwiseDimLevelSet`. -/
theorem upperPointwiseDimLevelSet_def (μ : Measure X) (α : ℝ) :
    upperPointwiseDimLevelSet μ α =
      {x : X | (upperPointwiseDim μ x : EReal) = (α : EReal)} := rfl

/-- Membership characterization for `MeasureTheory.upperPointwiseDimLevelSet`. -/
@[simp, grind =]
theorem mem_upperPointwiseDimLevelSet {μ : Measure X} {α : ℝ} {x : X} :
    x ∈ upperPointwiseDimLevelSet μ α ↔ (upperPointwiseDim μ x : EReal) = (α : EReal) := Iff.rfl

/-- The exact pointwise dimension `α`-level set where both lower and upper pointwise dimensions
equal `α`. -/
def exactPointwiseDimLevelSet (μ : Measure X) (α : ℝ) : Set X :=
  {x : X | (lowerPointwiseDim μ x : EReal) = (α : EReal) ∧
    (upperPointwiseDim μ x : EReal) = (α : EReal)}

/-- Definitional unfolding of `MeasureTheory.exactPointwiseDimLevelSet`. -/
theorem exactPointwiseDimLevelSet_def (μ : Measure X) (α : ℝ) :
    exactPointwiseDimLevelSet μ α =
      {x : X | (lowerPointwiseDim μ x : EReal) = (α : EReal) ∧
        (upperPointwiseDim μ x : EReal) = (α : EReal)} := rfl

/-- Membership characterization for `MeasureTheory.exactPointwiseDimLevelSet`. -/
@[simp, grind =]
theorem mem_exactPointwiseDimLevelSet {μ : Measure X} {α : ℝ} {x : X} :
    x ∈ exactPointwiseDimLevelSet μ α ↔
      (lowerPointwiseDim μ x : EReal) = (α : EReal) ∧
        (upperPointwiseDim μ x : EReal) = (α : EReal) := Iff.rfl

/-- `exactPointwiseDimLevelSet μ α` is the intersection of the lower and upper level sets. -/
theorem exactPointwiseDimLevelSet_eq_inter (μ : Measure X) (α : ℝ) :
    exactPointwiseDimLevelSet μ α =
      lowerPointwiseDimLevelSet μ α ∩ upperPointwiseDimLevelSet μ α := rfl

/-- `exactPointwiseDimLevelSet μ α` is contained in `lowerPointwiseDimLevelSet μ α`. -/
theorem exactPointwiseDimLevelSet_subset_lowerPointwiseDimLevelSet (μ : Measure X) (α : ℝ) :
    exactPointwiseDimLevelSet μ α ⊆ lowerPointwiseDimLevelSet μ α := fun _ hx ↦ hx.1

/-- `exactPointwiseDimLevelSet μ α` is contained in `upperPointwiseDimLevelSet μ α`. -/
theorem exactPointwiseDimLevelSet_subset_upperPointwiseDimLevelSet (μ : Measure X) (α : ℝ) :
    exactPointwiseDimLevelSet μ α ⊆ upperPointwiseDimLevelSet μ α := fun _ hx ↦ hx.2

/-- For negative `α`, `lowerPointwiseDimLevelSet μ α` is empty. -/
theorem lowerPointwiseDimLevelSet_eq_empty_of_neg (μ : Measure X) {α : ℝ} (hα : α < 0) :
    lowerPointwiseDimLevelSet μ α = ∅ := by
  ext x
  simp only [mem_lowerPointwiseDimLevelSet, mem_empty_iff_false, iff_false]
  intro heq
  exact not_lt_of_ge (heq ▸ EReal.coe_ennreal_nonneg _) (EReal.coe_lt_coe_iff.mpr hα)

/-- For negative `α`, `upperPointwiseDimLevelSet μ α` is empty. -/
theorem upperPointwiseDimLevelSet_eq_empty_of_neg (μ : Measure X) {α : ℝ} (hα : α < 0) :
    upperPointwiseDimLevelSet μ α = ∅ := by
  ext x
  simp only [mem_upperPointwiseDimLevelSet, mem_empty_iff_false, iff_false]
  intro heq
  exact not_lt_of_ge (heq ▸ EReal.coe_ennreal_nonneg _) (EReal.coe_lt_coe_iff.mpr hα)

/-- For negative `α`, `exactPointwiseDimLevelSet μ α` is empty. -/
theorem exactPointwiseDimLevelSet_eq_empty_of_neg (μ : Measure X) {α : ℝ} (hα : α < 0) :
    exactPointwiseDimLevelSet μ α = ∅ := by
  rw [exactPointwiseDimLevelSet_eq_inter, lowerPointwiseDimLevelSet_eq_empty_of_neg μ hα,
    empty_inter]

/-- For `0 ≤ α`, `x ∈ lowerPointwiseDimLevelSet μ α ↔ lowerPointwiseDim μ x = ENNReal.ofReal α`. -/
theorem mem_lowerPointwiseDimLevelSet_iff_of_nonneg {μ : Measure X} {α : ℝ} {x : X} (hα : 0 ≤ α) :
    x ∈ lowerPointwiseDimLevelSet μ α ↔ lowerPointwiseDim μ x = ENNReal.ofReal α := by
  rw [mem_lowerPointwiseDimLevelSet, ← EReal.coe_ennreal_eq_coe_ennreal_iff,
    EReal.coe_ennreal_ofReal, max_eq_left hα]

/-- For `0 ≤ α`, `x ∈ upperPointwiseDimLevelSet μ α ↔ upperPointwiseDim μ x = ENNReal.ofReal α`. -/
theorem mem_upperPointwiseDimLevelSet_iff_of_nonneg {μ : Measure X} {α : ℝ} {x : X} (hα : 0 ≤ α) :
    x ∈ upperPointwiseDimLevelSet μ α ↔ upperPointwiseDim μ x = ENNReal.ofReal α := by
  rw [mem_upperPointwiseDimLevelSet, ← EReal.coe_ennreal_eq_coe_ennreal_iff,
    EReal.coe_ennreal_ofReal, max_eq_left hα]

/-- For `0 ≤ α`, `x ∈ exactPointwiseDimLevelSet μ α` iff both pointwise dimensions equal
`ENNReal.ofReal α`. -/
theorem mem_exactPointwiseDimLevelSet_iff_of_nonneg {μ : Measure X} {α : ℝ} {x : X} (hα : 0 ≤ α) :
    x ∈ exactPointwiseDimLevelSet μ α ↔
      lowerPointwiseDim μ x = ENNReal.ofReal α ∧ upperPointwiseDim μ x = ENNReal.ofReal α := by
  rw [exactPointwiseDimLevelSet_eq_inter, mem_inter_iff,
    mem_lowerPointwiseDimLevelSet_iff_of_nonneg hα,
    mem_upperPointwiseDimLevelSet_iff_of_nonneg hα]

/-- Measurability of `lowerPointwiseDimLevelSet μ α` when open sets are measurable. -/
theorem measurableSet_lowerPointwiseDimLevelSet [OpensMeasurableSpace X] (μ : Measure X)
    (α : ℝ) : MeasurableSet (lowerPointwiseDimLevelSet μ α) :=
  measurableSet_eq_fun (continuous_coe_ennreal_ereal.measurable.comp
    (measurable_lowerPointwiseDim μ)) measurable_const

/-- Measurability of `upperPointwiseDimLevelSet μ α` when open sets are measurable. -/
theorem measurableSet_upperPointwiseDimLevelSet [OpensMeasurableSpace X] (μ : Measure X)
    (α : ℝ) : MeasurableSet (upperPointwiseDimLevelSet μ α) :=
  measurableSet_eq_fun (continuous_coe_ennreal_ereal.measurable.comp
    (measurable_upperPointwiseDim μ)) measurable_const

/-- Measurability of `exactPointwiseDimLevelSet μ α` when open sets are measurable. -/
theorem measurableSet_exactPointwiseDimLevelSet [OpensMeasurableSpace X] (μ : Measure X)
    (α : ℝ) : MeasurableSet (exactPointwiseDimLevelSet μ α) :=
  (measurableSet_lowerPointwiseDimLevelSet μ α).inter
    (measurableSet_upperPointwiseDimLevelSet μ α)

private lemma eventually_pointwiseDimRatio_restrict_eq [OpensMeasurableSpace X]
    {μ : Measure X} {x : X} {S : Set X} (hS : S ∈ 𝓝 x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, pointwiseDimRatio (μ.restrict S) x r = pointwiseDimRatio μ x r := by
  obtain ⟨r₀, hr₀, hr₀S⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hball : Metric.ball x r ⊆ Metric.ball x r₀ := Metric.ball_subset_ball hr.2.le
  have hU_eq : (μ.restrict (Metric.ball x r₀)) (Metric.ball x r) = μ (Metric.ball x r) := by
    rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hball]
  have hm_eq : (μ.restrict S) (Metric.ball x r) = μ (Metric.ball x r) := by
    refine le_antisymm (Measure.restrict_le_self _) ?_
    rw [← hU_eq]
    exact Measure.restrict_mono hr₀S le_rfl (Metric.ball x r)
  simp only [pointwiseDimRatio_def, hm_eq, Measure.real]

/-- Pointwise lower dimension is purely local: restricting `μ` to any neighborhood of `x` leaves
`lowerPointwiseDim μ x` unchanged. -/
theorem lowerPointwiseDim_restrict_of_mem_nhds [OpensMeasurableSpace X]
    (μ : Measure X) {x : X} {S : Set X} (hS : S ∈ 𝓝 x) :
    lowerPointwiseDim (μ.restrict S) x = lowerPointwiseDim μ x := by
  simp only [lowerPointwiseDim_def]
  exact liminf_congr (eventually_pointwiseDimRatio_restrict_eq hS)

/-- Pointwise upper dimension is purely local: restricting `μ` to any neighborhood of `x` leaves
`upperPointwiseDim μ x` unchanged. -/
theorem upperPointwiseDim_restrict_of_mem_nhds [OpensMeasurableSpace X]
    (μ : Measure X) {x : X} {S : Set X} (hS : S ∈ 𝓝 x) :
    upperPointwiseDim (μ.restrict S) x = upperPointwiseDim μ x := by
  simp only [upperPointwiseDim_def]
  exact limsup_congr (eventually_pointwiseDimRatio_restrict_eq hS)

private lemma eventually_pointwiseDimRatio_eq_top {μ : Measure X} {x : X}
    (h : ∃ r₀ > 0, μ (Metric.ball x r₀) = 0) :
    (fun r ↦ pointwiseDimRatio μ x r) =ᶠ[𝓝[>] 0] fun _ ↦ (⊤ : ℝ≥0∞) := by
  obtain ⟨r₀, hr₀, hr₀_zero⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact pointwiseDimRatio_of_measure_eq_zero
    (measure_mono_null (Metric.ball_subset_ball hr.2.le) hr₀_zero)

/-- If some positive-radius open ball around `x` is `μ`-null, then
`lowerPointwiseDim μ x = ⊤`. -/
theorem lowerPointwiseDim_eq_top_of_eventually_ball_eq_zero {μ : Measure X} {x : X}
    (h : ∃ r₀ > 0, μ (Metric.ball x r₀) = 0) : lowerPointwiseDim μ x = ⊤ := by
  rw [lowerPointwiseDim_def, liminf_congr (eventually_pointwiseDimRatio_eq_top h), liminf_const]

/-- If some positive-radius open ball around `x` is `μ`-null, then
`upperPointwiseDim μ x = ⊤`. -/
theorem upperPointwiseDim_eq_top_of_eventually_ball_eq_zero {μ : Measure X} {x : X}
    (h : ∃ r₀ > 0, μ (Metric.ball x r₀) = 0) : upperPointwiseDim μ x = ⊤ := by
  rw [upperPointwiseDim_def, limsup_congr (eventually_pointwiseDimRatio_eq_top h), limsup_const]

/-- Outside `μ.support`, the lower pointwise dimension equals `⊤`. -/
theorem lowerPointwiseDim_eq_top_of_notMem_support {μ : Measure X} {x : X}
    (hx : x ∉ μ.support) : lowerPointwiseDim μ x = ⊤ :=
  lowerPointwiseDim_eq_top_of_eventually_ball_eq_zero
    ((Metric.nhds_basis_ball.notMem_measureSupport).mp hx)

/-- Outside `μ.support`, the upper pointwise dimension equals `⊤`. -/
theorem upperPointwiseDim_eq_top_of_notMem_support {μ : Measure X} {x : X}
    (hx : x ∉ μ.support) : upperPointwiseDim μ x = ⊤ :=
  upperPointwiseDim_eq_top_of_eventually_ball_eq_zero
    ((Metric.nhds_basis_ball.notMem_measureSupport).mp hx)

/-- Every finite lower pointwise dimension level set is contained in any closed set carrying full
`μ`-measure. -/
theorem lowerPointwiseDimLevelSet_subset_of_isClosed {μ : Measure X} {K : Set X}
    (hK : IsClosed K) (hKc : μ Kᶜ = 0) (α : ℝ) :
    lowerPointwiseDimLevelSet μ α ⊆ K := fun x hx ↦ by_contra fun hxK ↦ by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hxK
  have htop := lowerPointwiseDim_eq_top_of_eventually_ball_eq_zero
    ⟨r₀, hr₀, measure_mono_null hr₀_sub hKc⟩
  simp [mem_lowerPointwiseDimLevelSet, htop] at hx

/-- Every finite upper pointwise dimension level set is contained in any closed set carrying full
`μ`-measure. -/
theorem upperPointwiseDimLevelSet_subset_of_isClosed {μ : Measure X} {K : Set X}
    (hK : IsClosed K) (hKc : μ Kᶜ = 0) (α : ℝ) :
    upperPointwiseDimLevelSet μ α ⊆ K := fun x hx ↦ by_contra fun hxK ↦ by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hxK
  have htop := upperPointwiseDim_eq_top_of_eventually_ball_eq_zero
    ⟨r₀, hr₀, measure_mono_null hr₀_sub hKc⟩
  simp [mem_upperPointwiseDimLevelSet, htop] at hx

/-- Every finite exact pointwise dimension level set is contained in any closed set carrying full
`μ`-measure. -/
theorem exactPointwiseDimLevelSet_subset_of_isClosed {μ : Measure X} {K : Set X}
    (hK : IsClosed K) (hKc : μ Kᶜ = 0) (α : ℝ) :
    exactPointwiseDimLevelSet μ α ⊆ K :=
  (exactPointwiseDimLevelSet_subset_lowerPointwiseDimLevelSet μ α).trans
    (lowerPointwiseDimLevelSet_subset_of_isClosed hK hKc α)

/-- Every finite lower pointwise dimension level set is contained in `μ.support`. -/
theorem lowerPointwiseDimLevelSet_subset_support (μ : Measure X) (α : ℝ) :
    lowerPointwiseDimLevelSet μ α ⊆ μ.support := fun x hx ↦ by_contra fun hxs ↦ by
  simp [mem_lowerPointwiseDimLevelSet, lowerPointwiseDim_eq_top_of_notMem_support hxs] at hx

/-- At any atom `x` (`μ {x} ≠ 0`) around which `μ` is locally finite, the upper (and hence lower)
pointwise dimension equals `0`. -/
theorem upperPointwiseDim_eq_zero_of_measure_singleton_ne_zero {μ : Measure X} {x : X}
    (hx : μ {x} ≠ 0) (hfin : ∃ r₀ > 0, μ (Metric.ball x r₀) < ⊤) :
    upperPointwiseDim μ x = 0 := by
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := hfin
  have hx_lt : μ {x} < ⊤ :=
    (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr₀))).trans_lt hr₀_lt
  have hc_pos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hx hx_lt.ne
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero, upperPointwiseDim_le_ofReal_iff le_rfl]
  intro t ht
  have hlim : Tendsto (fun r : ℝ ↦ r ^ t) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ t) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr ht.le).continuousAt
    simpa [Real.zero_rpow ht.ne'] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iic_mem_nhds hc_pos)] with
    r (hr : 0 < r) hrt
  calc ENNReal.ofReal (r ^ t) ≤ ENNReal.ofReal (μ {x}).toReal := ENNReal.ofReal_le_ofReal hrt
    _ = μ {x} := ENNReal.ofReal_toReal hx_lt.ne
    _ ≤ μ (Metric.ball x r) :=
      measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))

/-- At any atom `x` (`μ {x} ≠ 0`) around which `μ` is locally finite, the lower pointwise dimension
equals `0`. -/
theorem lowerPointwiseDim_eq_zero_of_measure_singleton_ne_zero {μ : Measure X} {x : X}
    (hx : μ {x} ≠ 0) (hfin : ∃ r₀ > 0, μ (Metric.ball x r₀) < ⊤) :
    lowerPointwiseDim μ x = 0 :=
  nonpos_iff_eq_zero.mp <| (lowerPointwiseDim_le_upperPointwiseDim μ x).trans_eq
    (upperPointwiseDim_eq_zero_of_measure_singleton_ne_zero hx hfin)

end LevelSetsAndLocalization

/-! ### 2. Simple Pointwise Hölder Exponent and Lower Pointwise Dimension on `ℝ` -/

section JaerischSumiRealBridge

private lemma Icc_subset_ball_two_mul_left {t₀ t : ℝ} (htt₀ : t < t₀) :
    Set.Icc t t₀ ⊆ Metric.ball t₀ (2 * |t - t₀|) := fun _ hy ↦ by
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
  rw [abs_of_neg (sub_neg.mpr htt₀), neg_sub]
  linarith [hy.1]

private lemma Icc_subset_ball_two_mul_right {t₀ t : ℝ} (ht₀t : t₀ < t) :
    Set.Icc t₀ t ⊆ Metric.ball t₀ (2 * |t - t₀|) := fun _ hy ↦ by
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  rw [abs_of_pos (sub_pos.mpr ht₀t)]
  linarith [hy.2]

private lemma exists_ofReal_between {a b : ℝ≥0∞} (hab : a < b) :
    ∃ α : ℝ, 0 < α ∧ a < ENNReal.ofReal α ∧ ENNReal.ofReal α < b := by
  by_cases hb : b = ⊤
  · subst hb
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hab)
    refine ⟨max (n : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_, ENNReal.ofReal_lt_top⟩
    calc a < (n : ℝ≥0∞) := hn
      _ = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
      _ ≤ ENNReal.ofReal (max (n : ℝ) 1) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos (zero_le.trans_lt hab).ne' hb
    have ha_lt : a.toReal < b.toReal := ENNReal.toReal_lt_toReal (ne_top_of_lt hab) hb |>.mpr hab
    obtain ⟨α, hα_lo, hα_hi⟩ := exists_between (max_lt ha_lt hb_pos)
    have hα_pos : 0 < α := (le_max_right a.toReal 0).trans_lt hα_lo
    refine ⟨α, hα_pos, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal (ne_top_of_lt hab)]
      exact (ENNReal.ofReal_lt_ofReal_iff hα_pos).mpr ((le_max_left a.toReal 0).trans_lt hα_lo)
    · rw [← ENNReal.ofReal_toReal hb]
      exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hα_hi

private lemma simplePointwiseHolderExponent_eq_lowerPointwiseDim_of_local_bounds
    {F : ℝ → ℝ} {μ : Measure ℝ} {t₀ r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfin : μ (Metric.ball t₀ r₀) < ⊤)
    (hmono : MonotoneOn F (Set.Ioo (t₀ - r₀) (t₀ + r₀)))
    (hlower : ∀ a b : ℝ, t₀ - r₀ < a → a ≤ b → b < t₀ + r₀ →
      μ (Set.Ioo a b) ≤ ENNReal.ofReal (F b - F a))
    (hupper : ∀ a b : ℝ, t₀ - r₀ < a → a ≤ b → b < t₀ + r₀ →
      ENNReal.ofReal (F b - F a) ≤ μ (Set.Icc a b)) :
    Real.simplePointwiseHolderExponent F t₀ = lowerPointwiseDim μ t₀ := by
  refine le_antisymm ?_ (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  · rw [Real.simplePointwiseHolderExponent_le_iff]
    intro α _ ⟨hα, C, hC, h, hh, hbound⟩
    refine ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow (C := 2 * C) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hh hr₀)] with r hr
    have hr_pos : 0 < r := hr.1
    have hrh : r < h := hr.2.trans_le (min_le_left _ _)
    have hrr₀ : r < r₀ := hr.2.trans_le (min_le_right _ _)
    have hball : μ (Metric.ball t₀ r) ≤ ENNReal.ofReal (F (t₀ + r) - F (t₀ - r)) := by
      rw [Real.ball_eq_Ioo]
      exact hlower (t₀ - r) (t₀ + r) (by linarith) (by linarith) (by linarith)
    have hdiff : F (t₀ + r) - F (t₀ - r) ≤ (2 * C) * r ^ α := by
      have hplus := hbound (t₀ + r) ⟨by linarith, by linarith⟩
      have hminus := hbound (t₀ - r) ⟨by linarith, by linarith⟩
      rw [add_sub_cancel_left, abs_of_pos hr_pos] at hplus
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos] at hminus
      have h1 : F (t₀ + r) - F t₀ ≤ C * r ^ α := (le_abs_self _).trans hplus
      have h2 : F t₀ - F (t₀ - r) ≤ C * r ^ α :=
        (le_abs_self _).trans (by rw [abs_sub_comm]; exact hminus)
      linarith
    exact hball.trans (ENNReal.ofReal_le_ofReal hdiff)
  · obtain ⟨α, hα_pos, haα, hα_lt⟩ := exists_ofReal_between ha
    refine haα.le.trans ?_
    obtain ⟨s, hαs, hs_le⟩ : ∃ s : ℝ, α < s ∧ ENNReal.ofReal s ≤ lowerPointwiseDim μ t₀ := by
      by_cases htop : lowerPointwiseDim μ t₀ = ⊤
      · exact ⟨α + 1, lt_add_one α, htop ▸ le_top⟩
      · refine ⟨(lowerPointwiseDim μ t₀).toReal, ?_, (ENNReal.ofReal_toReal htop).le⟩
        rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (zero_le.trans_lt hα_lt).ne' htop),
          ENNReal.ofReal_toReal htop]
        exact hα_lt
    have hev := (ofReal_le_lowerPointwiseDim_iff ⟨r₀, hr₀, hfin⟩ s).mp hs_le α hαs
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
    let h' : ℝ := min (δ / 2) (r₀ / 2)
    have hh' : 0 < h' := lt_min (half_pos hδ_pos) (half_pos hr₀)
    have hholder : Real.IsSimplePointwiseHolderAt F α t₀ := by
      refine ⟨hα_pos, (2 : ℝ) ^ α, by positivity, h', hh', fun t ht ↦ ?_⟩
      have ht_Ioo : t ∈ Set.Ioo (t₀ - r₀) (t₀ + r₀) :=
        ⟨by linarith [ht.1, min_le_right (δ / 2) (r₀ / 2)],
         by linarith [ht.2, min_le_right (δ / 2) (r₀ / 2)]⟩
      have ht₀_Ioo : t₀ ∈ Set.Ioo (t₀ - r₀) (t₀ + r₀) := ⟨by linarith, by linarith⟩
      rcases lt_trichotomy t t₀ with htt₀ | rfl | ht₀t
      · have hdist_pos : 0 < 2 * |t - t₀| :=
          mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr htt₀.ne))
        have hdist_lt : 2 * |t - t₀| < δ := by
          rw [abs_of_neg (sub_neg.mpr htt₀)]
          linarith [ht.1, min_le_left (δ / 2) (r₀ / 2)]
        have hnonneg : 0 ≤ F t₀ - F t := sub_nonneg.mpr (hmono ht_Ioo ht₀_Ioo htt₀.le)
        have hm := hδ ⟨hdist_pos, hdist_lt⟩
        have hle_ball : ENNReal.ofReal (F t₀ - F t) ≤ μ (Metric.ball t₀ (2 * |t - t₀|)) :=
          (hupper t t₀ ht_Ioo.1 htt₀.le ht₀_Ioo.2).trans
            (measure_mono (Icc_subset_ball_two_mul_left htt₀))
        have hreal : F t₀ - F t ≤ (2 * |t - t₀|) ^ α := by
          have hof := hle_ball.trans hm
          rwa [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hdist_pos.le α)] at hof
        rw [abs_sub_comm, abs_of_nonneg hnonneg]
        simpa [Real.mul_rpow zero_le_two (abs_nonneg _)] using hreal
      · simp [Real.zero_rpow hα_pos.ne']
      · have hdist_pos : 0 < 2 * |t - t₀| :=
          mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr ht₀t.ne'))
        have hdist_lt : 2 * |t - t₀| < δ := by
          rw [abs_of_pos (sub_pos.mpr ht₀t)]
          linarith [ht.2, min_le_left (δ / 2) (r₀ / 2)]
        have hnonneg : 0 ≤ F t - F t₀ := sub_nonneg.mpr (hmono ht₀_Ioo ht_Ioo ht₀t.le)
        have hm := hδ ⟨hdist_pos, hdist_lt⟩
        have hle_ball : ENNReal.ofReal (F t - F t₀) ≤ μ (Metric.ball t₀ (2 * |t - t₀|)) :=
          (hupper t₀ t ht₀_Ioo.1 ht₀t.le ht_Ioo.2).trans
            (measure_mono (Icc_subset_ball_two_mul_right ht₀t))
        have hreal : F t - F t₀ ≤ (2 * |t - t₀|) ^ α := by
          have hof := hle_ball.trans hm
          rwa [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hdist_pos.le α)] at hof
        rw [abs_of_nonneg hnonneg]
        simpa [Real.mul_rpow zero_le_two (abs_nonneg _)] using hreal
    exact hholder.le_simplePointwiseHolderExponent

namespace Measure

private lemma Iio_sdiff_Iio_eq_Ico {a b : ℝ} : Set.Iio b \ Set.Iio a = Set.Ico a b := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_Ico, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

/-- **Local Jaerisch–Sumi equality for `x ↦ μ.real (Set.Iic x)`**: holds whenever `μ` is finite
on some left ray `(-∞, t₀ + r₀]` with `r₀ > 0` (no atomlessness hypothesis required). -/
theorem simpleHolderExponent_measureReal_Iic_eq_of_local (μ : Measure ℝ) {t₀ : ℝ}
    (hfin : ∃ r₀ > 0, μ (Set.Iic (t₀ + r₀)) < ⊤) :
    Real.simplePointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) t₀ =
      lowerPointwiseDim μ t₀ := by
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := hfin
  have hball : μ (Metric.ball t₀ r₀) < ⊤ := by
    refine (measure_mono ?_).trans_lt hr₀_lt
    rw [Real.ball_eq_Ioo]
    exact fun x hx ↦ hx.2.le
  have hIic_lt : ∀ {c : ℝ}, c < t₀ + r₀ → μ (Set.Iic c) ≠ ⊤ := fun hc ↦
    (measure_mono (Set.Iic_subset_Iic.2 hc.le)).trans_lt hr₀_lt |>.ne
  have hIoc : ∀ {a b : ℝ}, a ≤ b → b < t₀ + r₀ →
      ENNReal.ofReal (μ.real (Set.Iic b) - μ.real (Set.Iic a)) = μ (Set.Ioc a b) := by
    intro a b hab hb
    have hdiff : μ.real (Set.Iic b) - μ.real (Set.Iic a) = μ.real (Set.Ioc a b) := by
      rw [← Set.Iic_sdiff_Iic,
        measureReal_sdiff (Set.Iic_subset_Iic.2 hab) measurableSet_Iic (hIic_lt hb)]
    have hfin_ioc : μ (Set.Ioc a b) ≠ ⊤ :=
      (measure_mono Set.Ioc_subset_Iic_self).trans_lt (lt_top_iff_ne_top.mpr (hIic_lt hb)) |>.ne
    rw [hdiff, ofReal_measureReal hfin_ioc]
  refine simplePointwiseHolderExponent_eq_lowerPointwiseDim_of_local_bounds hr₀ hball
    (fun a _ b hb hab ↦ measureReal_mono (Set.Iic_subset_Iic.2 hab) (hIic_lt hb.2))
    (fun a b _ hab hb ↦ (measure_mono Set.Ioo_subset_Ioc_self).trans_eq (hIoc hab hb).symm)
    (fun a b _ hab hb ↦ (hIoc hab hb).trans_le (measure_mono Set.Ioc_subset_Icc_self))

/-- **Jaerisch–Sumi equality for `x ↦ μ.real (Set.Iic x)`** of any finite real measure `μ`. -/
theorem simplePointwiseHolderExponent_measureReal_Iic_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t₀ : ℝ) :
    Real.simplePointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) t₀ =
      lowerPointwiseDim μ t₀ :=
  simpleHolderExponent_measureReal_Iic_eq_of_local μ ⟨1, one_pos, measure_lt_top μ _⟩

/-- **Local Jaerisch–Sumi equality for `x ↦ μ.real (Set.Iio x)`** whenever `μ` is finite on some
open left ray `(-∞, t₀ + r₀)` with `r₀ > 0`. -/
theorem simpleHolderExponent_measureReal_Iio_eq_of_local (μ : Measure ℝ) {t₀ : ℝ}
    (hfin : ∃ r₀ > 0, μ (Set.Iio (t₀ + r₀)) < ⊤) :
    Real.simplePointwiseHolderExponent (fun x ↦ μ.real (Set.Iio x)) t₀ =
      lowerPointwiseDim μ t₀ := by
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := hfin
  have hball : μ (Metric.ball t₀ r₀) < ⊤ := by
    refine (measure_mono ?_).trans_lt hr₀_lt
    rw [Real.ball_eq_Ioo]
    exact fun x hx ↦ hx.2
  have hIio_lt : ∀ {c : ℝ}, c < t₀ + r₀ → μ (Set.Iio c) ≠ ⊤ := fun hc ↦
    (measure_mono (Set.Iio_subset_Iio hc.le)).trans_lt hr₀_lt |>.ne
  have hIco : ∀ {a b : ℝ}, a ≤ b → b < t₀ + r₀ →
      ENNReal.ofReal (μ.real (Set.Iio b) - μ.real (Set.Iio a)) = μ (Set.Ico a b) := by
    intro a b hab hb
    have hdiff : μ.real (Set.Iio b) - μ.real (Set.Iio a) = μ.real (Set.Ico a b) := by
      rw [← Iio_sdiff_Iio_eq_Ico,
        measureReal_sdiff (Set.Iio_subset_Iio hab) measurableSet_Iio (hIio_lt hb)]
    have hfin_ico : μ (Set.Ico a b) ≠ ⊤ :=
      (measure_mono Set.Ico_subset_Iio_self).trans_lt (lt_top_iff_ne_top.mpr (hIio_lt hb)) |>.ne
    rw [hdiff, ofReal_measureReal hfin_ico]
  refine simplePointwiseHolderExponent_eq_lowerPointwiseDim_of_local_bounds hr₀ hball
    (fun a _ b hb hab ↦ measureReal_mono (Set.Iio_subset_Iio hab) (hIio_lt hb.2))
    (fun a b _ hab hb ↦ (measure_mono Set.Ioo_subset_Ico_self).trans_eq (hIco hab hb).symm)
    (fun a b _ hab hb ↦ (hIco hab hb).trans_le (measure_mono Set.Ico_subset_Icc_self))

/-- **Jaerisch–Sumi equality for `x ↦ μ.real (Set.Iio x)`** of any finite real measure `μ`. -/
theorem simplePointwiseHolderExponent_measureReal_Iio_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t₀ : ℝ) :
    Real.simplePointwiseHolderExponent (fun x ↦ μ.real (Set.Iio x)) t₀ =
      lowerPointwiseDim μ t₀ :=
  simpleHolderExponent_measureReal_Iio_eq_of_local μ ⟨1, one_pos, measure_lt_top μ _⟩

/-- Level-set equality between the simple pointwise Hölder exponent of `x ↦ μ.real (Set.Iic x)`
and the lower pointwise dimension of `μ`. -/
theorem simplePointwiseHolderLevelSet_measureReal_Iic_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (α : ℝ) :
    Real.simplePointwiseHolderLevelSet (fun x ↦ μ.real (Set.Iic x)) α =
      lowerPointwiseDimLevelSet μ α := by
  ext t
  simp only [Real.mem_simplePointwiseHolderLevelSet, mem_lowerPointwiseDimLevelSet,
    simplePointwiseHolderExponent_measureReal_Iic_eq μ t]

/-- Below exponent `1`, the polynomial pointwise Hölder level set of `x ↦ μ.real (Set.Iic x)`
equals the lower pointwise dimension level set of `μ`. -/
theorem pointwiseHolderLevelSet_measureReal_Iic_eq_of_lt_one (μ : Measure ℝ) [IsFiniteMeasure μ]
    {α : ℝ} (hα : α < 1) :
    Real.pointwiseHolderLevelSet (fun x ↦ μ.real (Set.Iic x)) α =
      lowerPointwiseDimLevelSet μ α := by
  rw [Real.pointwiseHolderLevelSet_eq_simplePointwiseHolderLevelSet_of_lt_one hα,
    simplePointwiseHolderLevelSet_measureReal_Iic_eq μ α]

end Measure

end JaerischSumiRealBridge

end MeasureTheory

namespace StieltjesFunction

open MeasureTheory

/-- **Jaerisch–Sumi equality for Stieltjes functions**: for every `f : StieltjesFunction ℝ` and
every `t₀ : ℝ`, the simple pointwise Hölder exponent of `f` at `t₀` equals the lower pointwise
dimension of its Lebesgue–Stieltjes measure `f.measure` at `t₀`. -/
theorem simplePointwiseHolderExponent_eq_lowerPointwiseDim
    (f : StieltjesFunction ℝ) (t₀ : ℝ) :
    Real.simplePointwiseHolderExponent f t₀ = lowerPointwiseDim f.measure t₀ := by
  have hfin : f.measure (Metric.ball t₀ 1) < ⊤ := by
    have hsub : Metric.ball t₀ 1 ⊆ Set.Ioc (t₀ - 1) (t₀ + 1) := by
      rw [Real.ball_eq_Ioo]
      exact Set.Ioo_subset_Ioc_self
    calc f.measure (Metric.ball t₀ 1)
        ≤ f.measure (Set.Ioc (t₀ - 1) (t₀ + 1)) := measure_mono hsub
      _ = ENNReal.ofReal (f (t₀ + 1) - f (t₀ - 1)) := f.measure_Ioc _ _
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact MeasureTheory.simplePointwiseHolderExponent_eq_lowerPointwiseDim_of_local_bounds one_pos
    hfin (f.mono.monotoneOn _)
    (fun a b _ _ _ ↦ (measure_mono Set.Ioo_subset_Ioc_self).trans_eq (f.measure_Ioc a b))
    (fun a b _ _ _ ↦ (f.measure_Ioc a b).symm.trans_le (measure_mono Set.Ioc_subset_Icc_self))

/-- When `lowerPointwiseDim f.measure t₀ < 1`, the polynomial pointwise Hölder exponent of `f`
coincides with `lowerPointwiseDim f.measure t₀`. -/
theorem pointwiseHolderExponent_eq_lowerPointwiseDim_of_lt_one
    (f : StieltjesFunction ℝ) {t₀ : ℝ} (h : lowerPointwiseDim f.measure t₀ < 1) :
    MeasureTheory.pointwiseHolderExponent f t₀ = lowerPointwiseDim f.measure t₀ := by
  rw [← f.simplePointwiseHolderExponent_eq_lowerPointwiseDim t₀] at h ⊢
  exact Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_lt_one h

/-- When `MeasureTheory.pointwiseHolderExponent f t₀ ≤ 1`, it coincides with
`lowerPointwiseDim f.measure t₀`. -/
theorem pointwiseHolderExponent_eq_lowerPointwiseDim_of_le_one
    (f : StieltjesFunction ℝ) {t₀ : ℝ} (h : MeasureTheory.pointwiseHolderExponent f t₀ ≤ 1) :
    MeasureTheory.pointwiseHolderExponent f t₀ = lowerPointwiseDim f.measure t₀ := by
  rw [← f.simplePointwiseHolderExponent_eq_lowerPointwiseDim t₀]
  exact Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_le_one h

/-- When no punctured difference quotient of `f : StieltjesFunction ℝ` at `t₀` converges to a
nonzero finite limit, `MeasureTheory.pointwiseHolderExponent f t₀ =
  lowerPointwiseDim f.measure t₀`. -/
theorem pointwiseHolderExponent_eq_lowerPointwiseDim_of_no_nonzero_limit
    (f : StieltjesFunction ℝ) {t₀ : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → ∀ L : ℝ, L ≠ 0 →
      ¬ Tendsto (fun t ↦ (f t - f t₀) / (t - t₀) ^ k) (𝓝[≠] t₀) (𝓝 L)) :
    MeasureTheory.pointwiseHolderExponent f t₀ = lowerPointwiseDim f.measure t₀ := by
  rw [← f.simplePointwiseHolderExponent_eq_lowerPointwiseDim t₀]
  exact Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_no_nonzero_limit h

/-- Exact equality between simple pointwise Hölder level sets of a Stieltjes function `f` and
lower pointwise dimension level sets of `f.measure`. -/
theorem simplePointwiseHolderLevelSet_eq_lowerPointwiseDimLevelSet
    (f : StieltjesFunction ℝ) (α : ℝ) :
    Real.simplePointwiseHolderLevelSet f α = lowerPointwiseDimLevelSet f.measure α := by
  ext t
  simp only [Real.mem_simplePointwiseHolderLevelSet, mem_lowerPointwiseDimLevelSet,
    f.simplePointwiseHolderExponent_eq_lowerPointwiseDim t]

/-- Below exponent `1`, the polynomial pointwise Hölder level set of a Stieltjes function `f`
equals the lower pointwise dimension level set of `f.measure`. -/
theorem pointwiseHolderLevelSet_eq_lowerPointwiseDimLevelSet_of_lt_one
    (f : StieltjesFunction ℝ) {α : ℝ} (hα : α < 1) :
    Real.pointwiseHolderLevelSet f α = lowerPointwiseDimLevelSet f.measure α := by
  rw [Real.pointwiseHolderLevelSet_eq_simplePointwiseHolderLevelSet_of_lt_one hα,
    f.simplePointwiseHolderLevelSet_eq_lowerPointwiseDimLevelSet α]

end StieltjesFunction

namespace MeasureTheory.Measure

/-- **Jaerisch–Sumi equality for `Measure.cumulativeStieltjes`**: applies to any measure on `ℝ`
with finite left tails. -/
theorem simplePointwiseHolderExponent_cumulativeStieltjes_eq (μ : Measure ℝ)
    (hμ : ∀ t, μ (Set.Iic t) ≠ ∞) (t₀ : ℝ) :
    Real.simplePointwiseHolderExponent (μ.cumulativeStieltjes hμ) t₀ = lowerPointwiseDim μ t₀ := by
  have heq := (μ.cumulativeStieltjes hμ).simplePointwiseHolderExponent_eq_lowerPointwiseDim t₀
  simpa [measure_cumulativeStieltjes] using heq

end MeasureTheory.Measure

namespace ProbabilityTheory

open MeasureTheory

/-- **Jaerisch–Sumi equality for `ProbabilityTheory.cdf`**: for every Borel probability measure
`μ` on `ℝ` and every `t₀ : ℝ`, the simple pointwise Hölder exponent of `cdf μ` at `t₀` equals the
lower pointwise dimension of `μ` at `t₀`. -/
theorem simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t₀ : ℝ) :
    Real.simplePointwiseHolderExponent (cdf μ) t₀ = lowerPointwiseDim μ t₀ := by
  simpa [measure_cdf] using (cdf μ).simplePointwiseHolderExponent_eq_lowerPointwiseDim t₀

/-- When `lowerPointwiseDim μ t₀ < 1`,
`MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = lowerPointwiseDim μ t₀`. -/
theorem pointwiseHolderExponent_cdf_eq_lowerPointwiseDim_of_lt_one (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t₀ : ℝ} (h : lowerPointwiseDim μ t₀ < 1) :
    MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = lowerPointwiseDim μ t₀ := by
  rw [← simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim μ t₀] at h ⊢
  exact Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_lt_one h

/-- When `MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ ≤ 1`, it equals
`lowerPointwiseDim μ t₀`. -/
theorem pointwiseHolderExponent_cdf_eq_lowerPointwiseDim_of_le_one (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t₀ : ℝ} (h : MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ ≤ 1) :
    MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = lowerPointwiseDim μ t₀ := by
  rw [← simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim μ t₀]
  exact Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_le_one h

/-- When no punctured difference quotient of `cdf μ` at `t₀` converges to a nonzero finite limit,
`MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = lowerPointwiseDim μ t₀`. -/
theorem pointwiseHolderExponent_cdf_eq_lowerPointwiseDim_of_no_nonzero_limit (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t₀ : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → ∀ L : ℝ, L ≠ 0 →
      ¬ Tendsto (fun t ↦ (cdf μ t - cdf μ t₀) / (t - t₀) ^ k) (𝓝[≠] t₀) (𝓝 L)) :
    MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = lowerPointwiseDim μ t₀ := by
  rw [← simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim μ t₀]
  exact Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_no_nonzero_limit h

/-- Exact equality between simple pointwise Hölder level sets of `cdf μ` and lower pointwise
dimension level sets of `μ`. -/
theorem simplePointwiseHolderLevelSet_cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α : ℝ) :
    Real.simplePointwiseHolderLevelSet (cdf μ) α = lowerPointwiseDimLevelSet μ α := by
  ext t
  simp only [Real.mem_simplePointwiseHolderLevelSet, mem_lowerPointwiseDimLevelSet,
    simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim μ t]

/-- Below exponent `1`, the polynomial pointwise Hölder level set of `cdf μ` equals the lower
pointwise dimension level set of `μ`. -/
theorem pointwiseHolderLevelSet_cdf_eq_of_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α < 1) :
    Real.pointwiseHolderLevelSet (cdf μ) α = lowerPointwiseDimLevelSet μ α := by
  rw [Real.pointwiseHolderLevelSet_eq_simplePointwiseHolderLevelSet_of_lt_one hα,
    simplePointwiseHolderLevelSet_cdf_eq μ α]

end ProbabilityTheory

/-! ### 3. Monotone Difference Quotients, Support Plateaus, and Secant Slopes -/

namespace Real

section MonotoneQuotientsAndSecants

/-- Any finite punctured difference-quotient limit of a monotone function `f : ℝ → ℝ` at `x` is
nonnegative. -/
theorem tendsto_div_pow_sub_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {x L : ℝ}
    (k : ℕ) (hT : Tendsto (fun y ↦ (f y - f x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 L)) :
    0 ≤ L := by
  have hgt : Tendsto (fun y ↦ (f y - f x) / (y - x) ^ k) (𝓝[>] x) (𝓝 L) :=
    hT.mono_left (nhdsWithin_mono x fun _ hy ↦ ne_of_gt hy)
  refine ge_of_tendsto hgt ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  exact div_nonneg (sub_nonneg.mpr (hf hy.le)) (pow_nonneg (sub_nonneg.mpr hy.le) k)

/-- For a monotone function `f : ℝ → ℝ` and any even integer `k`, the only possible finite
punctured limit of `(f y - f x) / (y - x) ^ k` as `y → x` (`y ≠ x`) is `0`. -/
theorem tendsto_div_pow_sub_eq_zero_of_monotone_of_even {f : ℝ → ℝ} (hf : Monotone f)
    {x L : ℝ} {k : ℕ} (hk : Even k)
    (hT : Tendsto (fun y ↦ (f y - f x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 L)) :
    L = 0 := by
  have hnonneg : 0 ≤ L := tendsto_div_pow_sub_nonneg_of_monotone hf k hT
  have hlt : Tendsto (fun y ↦ (f y - f x) / (y - x) ^ k) (𝓝[<] x) (𝓝 L) :=
    hT.mono_left (nhdsWithin_mono x fun _ hy ↦ ne_of_lt hy)
  have hnonpos : L ≤ 0 := by
    refine le_of_tendsto hlt ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    have hpow : 0 ≤ (y - x) ^ k := by
      rw [← neg_sub x y, hk.neg_pow]
      exact pow_nonneg (sub_nonneg.mpr hy.le) k
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hy.le)) hpow
  exact le_antisymm hnonpos hnonneg

/-- **Monotone parity reduction for pointwise Hölder exponents**: for any monotone function
`f : ℝ → ℝ`, if for every odd integer `k` the punctured difference quotient
`(f y - f x) / (y - x) ^ k` never converges to a strictly positive finite limit `L > 0`, then
`MeasureTheory.pointwiseHolderExponent f x = simplePointwiseHolderExponent f x`. -/
theorem pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_monotone
    {f : ℝ → ℝ} (hf : Monotone f) {x : ℝ}
    (hodd : ∀ k : ℕ, Odd k → ∀ L : ℝ, 0 < L →
      ¬ Tendsto (fun y ↦ (f y - f x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 L)) :
    MeasureTheory.pointwiseHolderExponent f x = simplePointwiseHolderExponent f x := by
  refine pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_no_nonzero_limit ?_
  intro k _ L hL hT
  have hL_pos : 0 < L := lt_of_le_of_ne (tendsto_div_pow_sub_nonneg_of_monotone hf k hT) hL.symm
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · exact hL (tendsto_div_pow_sub_eq_zero_of_monotone_of_even hf hk_even hT)
  · exact hodd k hk_odd L hL_pos hT

/-- Under the odd positive-limit exclusion of
`Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_monotone`, all level sets of
`pointwiseHolderExponent f` and `simplePointwiseHolderExponent f` coincide. -/
theorem pointwiseHolderLevelSet_eq_simplePointwiseHolderLevelSet_of_monotone
    {f : ℝ → ℝ} (hf : Monotone f)
    (hodd : ∀ x : ℝ, ∀ k : ℕ, Odd k → ∀ L : ℝ, 0 < L →
      ¬ Tendsto (fun y ↦ (f y - f x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 L)) (α : ℝ) :
    pointwiseHolderLevelSet f α = simplePointwiseHolderLevelSet f α := by
  ext x
  simp only [mem_pointwiseHolderLevelSet, mem_simplePointwiseHolderLevelSet,
    pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_monotone hf (hodd x)]

/-- **Secant-slope decomposition** for odd powers `k`: for any `f : ℝ → ℝ`, any `s ≠ t`, and
every `x : ℝ`,
`(f t - f s) / (t - s) ^ k` decomposes into the `k`-th powers of `(t - x) / (t - s)` and
`(x - s) / (t - s)` against the two one-sided difference quotients at `x`. -/
theorem sub_div_pow_eq_convex_combo (f : ℝ → ℝ) {k : ℕ} (hk : Odd k) {s t : ℝ} (hst : s ≠ t)
    (x : ℝ) :
    (f t - f s) / (t - s) ^ k =
      ((t - x) / (t - s)) ^ k * ((f t - f x) / (t - x) ^ k) +
        ((x - s) / (t - s)) ^ k * ((f s - f x) / (s - x) ^ k) := by
  have hkne : k ≠ 0 := hk.pos.ne'
  have hts : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  by_cases hxs : x = s
  · subst hxs
    simp [hkne, div_self hts]
  by_cases hxt : x = t
  · subst hxt
    have hpow : (s - x) ^ k = -((x - s) ^ k) := by rw [← neg_sub x s, hk.neg_pow]
    simp only [sub_self, zero_div, zero_pow hkne, zero_mul, zero_add]
    rw [div_self hts, one_pow, one_mul, hpow, div_neg, ← neg_div, neg_sub]
  have htx : t - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxt)
  have hxs' : x - s ≠ 0 := sub_ne_zero.mpr hxs
  have hpow : (s - x) ^ k = -((x - s) ^ k) := by rw [← neg_sub x s, hk.neg_pow]
  rw [div_pow, div_pow, hpow]
  field_simp [hts, htx, hxs']
  ring

/-- **Symmetric binomial lower bound**: for every `k : ℕ` and every real `q : ℝ`,
`2 * (1 / 2) ^ k ≤ q ^ k + (1 - q) ^ k`. -/
theorem two_mul_half_pow_le_add_one_sub_pow (k : ℕ) (q : ℝ) :
    2 * ((1 / 2 : ℝ) ^ k) ≤ q ^ k + (1 - q) ^ k := by
  let u : ℝ := q - 1 / 2
  have hq : q = u + 1 / 2 := by dsimp [u]; ring
  have h1q : 1 - (u + 1 / 2) = -u + 1 / 2 := by ring
  rw [hq, h1q, add_pow, add_pow, ← Finset.sum_add_distrib]
  let term : ℕ → ℝ := fun m ↦
    u ^ m * (1 / 2 : ℝ) ^ (k - m) * (k.choose m : ℝ) +
      (-u) ^ m * (1 / 2 : ℝ) ^ (k - m) * (k.choose m : ℝ)
  have h0 : 2 * ((1 / 2 : ℝ) ^ k) = term 0 := by
    simp only [term, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    ring
  rw [h0]
  refine le_trans (Finset.single_le_sum (f := term) (fun m _ ↦ ?_)
    (Finset.mem_range.mpr (Nat.succ_pos k))) le_rfl
  have hterm : term m =
      (u ^ m + (-u) ^ m) * ((1 / 2 : ℝ) ^ (k - m) * (k.choose m : ℝ)) := by
    dsimp [term]
    ring
  rw [hterm]
  refine mul_nonneg ?_ (by positivity)
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_pow, ← two_mul]
    exact mul_nonneg zero_le_two (hm.pow_nonneg u)
  · rw [hm.neg_pow, add_neg_cancel]

/-- On `[0, 1]`, `q ^ k + (1 - q) ^ k ≤ 1` for every positive integer `k ≥ 1`. -/
theorem add_one_sub_pow_le_one {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ k + (1 - q) ^ k ≤ 1 := by
  have h1 : q ^ k ≤ q := pow_le_of_le_one hq0 hq1 (by omega)
  have h2 : (1 - q) ^ k ≤ 1 - q := pow_le_of_le_one (sub_nonneg.mpr hq1) (by linarith) (by omega)
  linarith

/-- For every odd integer `k ≥ 1`, `(q ^ k + (1 - q) ^ k) / q ^ (k - 1) → k` as `q → +∞`. -/
theorem tendsto_add_one_sub_pow_div_pow_sub_one {k : ℕ} (hk : Odd k) :
    Tendsto (fun q : ℝ ↦ (q ^ k + (1 - q) ^ k) / q ^ (k - 1)) atTop (𝓝 (k : ℝ)) := by
  have hk1 : 1 ≤ k := hk.pos
  let g : ℝ → ℝ := fun u ↦ -(1 - u) ^ k
  have hg : HasDerivAt g (k : ℝ) 0 := by
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    refine ((hinner.pow k).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hslope := hg.tendsto_slope_zero
  have hinv : Tendsto (fun q : ℝ ↦ q⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  refine (hslope.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  dsimp only [Function.comp_def, g]
  have hq0 : q ≠ 0 := hq.ne'
  have h1q : (1 - q⁻¹) ^ k = -((1 - q) ^ k) / q ^ k := by
    have hsub : 1 - q⁻¹ = -(1 - q) / q := by field_simp [hq0]; ring
    rw [hsub, div_pow, hk.neg_pow, neg_div]
  simp only [smul_eq_mul, zero_add, inv_inv, sub_zero, one_pow]
  rw [h1q]
  have hq_pow : q ^ (k - 1) * q = q ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk1]
  field_simp [hq0]; rw [← hq_pow]; ring

/-- Uniform two-sided polynomial asymptotic on `[1, ∞)` for odd `k`: there exist `c₁, c₂ > 0`
such that `c₁ * q ^ (k - 1) ≤ q ^ k + (1 - q) ^ k ≤ c₂ * q ^ (k - 1)` for all `q ≥ 1`. -/
theorem exists_bounds_add_one_sub_pow_div_pow_sub_one {k : ℕ} (hk : Odd k) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ q : ℝ, 1 ≤ q →
      c₁ * q ^ (k - 1) ≤ q ^ k + (1 - q) ^ k ∧ q ^ k + (1 - q) ^ k ≤ c₂ * q ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.pos
  let f : ℝ → ℝ := fun q ↦ (q ^ k + (1 - q) ^ k) / q ^ (k - 1)
  have hlim : Tendsto f atTop (𝓝 (k : ℝ)) := tendsto_add_one_sub_pow_div_pow_sub_one hk
  have hev := hlim.eventually (Icc_mem_nhds (by linarith : (k : ℝ) / 2 < k)
    (by linarith : (k : ℝ) < 3 * k / 2))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  let M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right M₀ 1
  have hf_cont : ContinuousOn f (Set.Icc 1 M) := by
    refine ((continuousOn_pow k).add ((continuousOn_const.sub continuousOn_id).pow k)).div
      (continuousOn_pow (k - 1)) fun q hq ↦ pow_ne_zero _ (by linarith [hq.1])
  obtain ⟨q₁, hq₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, le_rfl, hM1⟩ hf_cont
  obtain ⟨q₂, hq₂, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, hM1⟩ hf_cont
  have hf_pos : ∀ q : ℝ, 1 ≤ q → 0 < f q := fun q hq ↦
    div_pos (lt_of_lt_of_le (by positivity) (two_mul_half_pow_le_add_one_sub_pow k q))
      (pow_pos (by linarith) _)
  let c₁ : ℝ := min (f q₁) ((k : ℝ) / 2)
  let c₂ : ℝ := max (f q₂) (3 * (k : ℝ) / 2)
  have hc₁ : 0 < c₁ := lt_min (hf_pos q₁ hq₁.1) (by positivity)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c₁, hc₁, c₂, hc₂, fun q hq ↦ ?_⟩
  have hq_pow_pos : 0 < q ^ (k - 1) := pow_pos (by linarith) _
  have hbounds : c₁ ≤ f q ∧ f q ≤ c₂ := by
    rcases le_total q M with hle | hge
    · exact ⟨(min_le_left _ _).trans (hmin ⟨hq, hle⟩),
        (hmax ⟨hq, hle⟩).trans (le_max_left _ _)⟩
    · have hM' := hM₀ q ((le_max_left M₀ 1).trans hge)
      exact ⟨(min_le_right _ _).trans hM'.1, hM'.2.trans (le_max_right _ _)⟩
  exact ⟨(le_div_iff₀ hq_pow_pos).mp hbounds.1, (div_le_iff₀ hq_pow_pos).mp hbounds.2⟩

end MonotoneQuotientsAndSecants

end Real

namespace StieltjesFunction

open MeasureTheory

private lemma Ioc_subset_ball_of_mem_ball_left {t₀ r t : ℝ} (ht : t ∈ Metric.ball t₀ r) :
    Set.Ioc t t₀ ⊆ Metric.ball t₀ r := fun _ hy ↦ by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht ⊢
  constructor <;> linarith [hy.1, hy.2, ht.1, ht.2]

private lemma Ioc_subset_ball_of_mem_ball_right {t₀ r t : ℝ} (ht : t ∈ Metric.ball t₀ r) :
    Set.Ioc t₀ t ⊆ Metric.ball t₀ r := fun _ hy ↦ by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht ⊢
  constructor <;> linarith [hy.1, hy.2, ht.1, ht.2]

/-- If `S : Set ℝ` is closed and `f.measure Sᶜ = 0`, then `f : StieltjesFunction ℝ` is locally
constant around every point `t₀ ∉ S`. -/
theorem eventuallyEq_const_of_notMem (f : StieltjesFunction ℝ) {S : Set ℝ}
    (hS : IsClosed S) (hSc : f.measure Sᶜ = 0) {t₀ : ℝ} (ht₀ : t₀ ∉ S) :
    (f : ℝ → ℝ) =ᶠ[𝓝 t₀] fun _ ↦ f t₀ := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hS.isOpen_compl t₀ ht₀
  filter_upwards [Metric.ball_mem_nhds t₀ hr₀] with t ht
  rcases le_total t t₀ with htt₀ | ht₀t
  · have hm : f.measure (Set.Ioc t t₀) = 0 :=
      measure_mono_null ((Ioc_subset_ball_of_mem_ball_left ht).trans hr₀_sub) hSc
    rw [f.measure_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hm
    exact le_antisymm (f.mono htt₀) hm
  · have hm : f.measure (Set.Ioc t₀ t) = 0 :=
      measure_mono_null ((Ioc_subset_ball_of_mem_ball_right ht).trans hr₀_sub) hSc
    rw [f.measure_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hm
    exact le_antisymm hm (f.mono ht₀t)

/-- If `S : Set ℝ` is closed and `f.measure Sᶜ = 0`, then
`MeasureTheory.pointwiseHolderExponent f t₀ = ⊤` for every `t₀ ∉ S`. -/
theorem pointwiseHolderExponent_eq_top_of_notMem (f : StieltjesFunction ℝ)
    {S : Set ℝ} (hS : IsClosed S) (hSc : f.measure Sᶜ = 0) {t₀ : ℝ} (ht₀ : t₀ ∉ S) :
    MeasureTheory.pointwiseHolderExponent f t₀ = ⊤ :=
  MeasureTheory.pointwiseHolderExponent_eq_top_of_eventually_const
    (f.eventuallyEq_const_of_notMem hS hSc ht₀)

/-- Monotone parity reduction for Stieltjes functions: excluding strictly positive finite limits
along odd punctured difference quotients suffices for
`MeasureTheory.pointwiseHolderExponent f t₀ = lowerPointwiseDim f.measure t₀`. -/
theorem pointwiseHolderExponent_eq_lowerPointwiseDim_of_odd_no_pos_limit
    (f : StieltjesFunction ℝ) {t₀ : ℝ}
    (hodd : ∀ k : ℕ, Odd k → ∀ L : ℝ, 0 < L →
      ¬ Tendsto (fun t ↦ (f t - f t₀) / (t - t₀) ^ k) (𝓝[≠] t₀) (𝓝 L)) :
    MeasureTheory.pointwiseHolderExponent f t₀ = lowerPointwiseDim f.measure t₀ := by
  rw [← f.simplePointwiseHolderExponent_eq_lowerPointwiseDim t₀]
  exact Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_monotone f.mono hodd

end StieltjesFunction

namespace MeasureTheory.Measure

/-- Outside any closed set `S` carrying full `μ`-measure, `x ↦ μ.real (Set.Iic x)` is locally
constant near `t₀ ∉ S` (provided `μ (Set.Iic (t₀ + r₀)) < ⊤` for some `r₀ > 0`). -/
theorem measureReal_Iic_eventuallyEq_const_of_notMem (μ : Measure ℝ) {S : Set ℝ}
    (hS : IsClosed S) (hSc : μ Sᶜ = 0) {t₀ : ℝ}
    (hfin : ∃ r₀ > 0, μ (Set.Iic (t₀ + r₀)) < ⊤) (ht₀ : t₀ ∉ S) :
    (fun x ↦ μ.real (Set.Iic x)) =ᶠ[𝓝 t₀] fun _ ↦ μ.real (Set.Iic t₀) := by
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := hfin
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hS.isOpen_compl t₀ ht₀
  let r : ℝ := min r₀ r₁
  filter_upwards [Metric.ball_mem_nhds t₀ (lt_min hr₀ hr₁)] with t ht
  have htr₀ : t < t₀ + r₀ := by
    have hmem := Metric.mem_ball.mp ht
    rw [Real.dist_eq, abs_lt] at hmem
    linarith [min_le_left r₀ r₁]
  have hball_sub : Metric.ball t₀ r ⊆ Sᶜ :=
    (Metric.ball_subset_ball (min_le_right r₀ r₁)).trans hr₁_sub
  rcases le_total t t₀ with htt₀ | ht₀t
  · have hm : μ.real (Set.Ioc t t₀) = 0 := by
      simp [Measure.real, measure_mono_null
        ((StieltjesFunction.Ioc_subset_ball_of_mem_ball_left ht).trans hball_sub) hSc]
    have hfin_t₀ : μ (Set.Iic t₀) ≠ ⊤ :=
      (measure_mono (Set.Iic_subset_Iic.2 (by linarith))).trans_lt hr₀_lt |>.ne
    have hdiff : μ.real (Set.Iic t₀) - μ.real (Set.Iic t) = μ.real (Set.Ioc t t₀) := by
      rw [← Set.Iic_sdiff_Iic,
        measureReal_sdiff (Set.Iic_subset_Iic.2 htt₀) measurableSet_Iic hfin_t₀]
    linarith
  · have hm : μ.real (Set.Ioc t₀ t) = 0 := by
      simp [Measure.real, measure_mono_null
        ((StieltjesFunction.Ioc_subset_ball_of_mem_ball_right ht).trans hball_sub) hSc]
    have hfin_t : μ (Set.Iic t) ≠ ⊤ :=
      (measure_mono (Set.Iic_subset_Iic.2 htr₀.le)).trans_lt hr₀_lt |>.ne
    have hdiff : μ.real (Set.Iic t) - μ.real (Set.Iic t₀) = μ.real (Set.Ioc t₀ t) := by
      rw [← Set.Iic_sdiff_Iic,
        measureReal_sdiff (Set.Iic_subset_Iic.2 ht₀t) measurableSet_Iic hfin_t]
    linarith

/-- Outside any closed set `S` carrying full `μ`-measure,
`MeasureTheory.pointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) t₀ = ⊤`. -/
theorem pointwiseHolderExponent_measureReal_Iic_eq_top_of_notMem (μ : Measure ℝ) {S : Set ℝ}
    (hS : IsClosed S) (hSc : μ Sᶜ = 0) {t₀ : ℝ}
    (hfin : ∃ r₀ > 0, μ (Set.Iic (t₀ + r₀)) < ⊤) (ht₀ : t₀ ∉ S) :
    MeasureTheory.pointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) t₀ = ⊤ :=
  MeasureTheory.pointwiseHolderExponent_eq_top_of_eventually_const
    (measureReal_Iic_eventuallyEq_const_of_notMem μ hS hSc hfin ht₀)

end MeasureTheory.Measure

namespace ProbabilityTheory

open MeasureTheory

/-- Outside any closed set `S` carrying full `μ`-measure, `cdf μ` is locally constant around
`t₀ ∉ S`. -/
theorem cdf_eventuallyEq_const_of_notMem (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {S : Set ℝ} (hS : IsClosed S) (hSc : μ Sᶜ = 0) {t₀ : ℝ} (ht₀ : t₀ ∉ S) :
    (cdf μ : ℝ → ℝ) =ᶠ[𝓝 t₀] fun _ ↦ cdf μ t₀ :=
  (cdf μ).eventuallyEq_const_of_notMem hS (by simpa [measure_cdf] using hSc) ht₀

/-- Outside any closed set `S` carrying full `μ`-measure,
`MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = ⊤`. -/
theorem pointwiseHolderExponent_cdf_eq_top_of_notMem (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {S : Set ℝ} (hS : IsClosed S) (hSc : μ Sᶜ = 0) {t₀ : ℝ} (ht₀ : t₀ ∉ S) :
    MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = ⊤ :=
  MeasureTheory.pointwiseHolderExponent_eq_top_of_eventually_const
    (cdf_eventuallyEq_const_of_notMem μ hS hSc ht₀)

/-- Monotone parity reduction for `ProbabilityTheory.cdf`: excluding strictly positive finite
limits along odd punctured difference quotients suffices for
`MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = lowerPointwiseDim μ t₀`. -/
theorem pointwiseHolderExponent_cdf_eq_lowerPointwiseDim_of_odd_no_pos_limit (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t₀ : ℝ}
    (hodd : ∀ k : ℕ, Odd k → ∀ L : ℝ, 0 < L →
      ¬ Tendsto (fun t ↦ (cdf μ t - cdf μ t₀) / (t - t₀) ^ k) (𝓝[≠] t₀) (𝓝 L)) :
    MeasureTheory.pointwiseHolderExponent (cdf μ) t₀ = lowerPointwiseDim μ t₀ := by
  simpa [measure_cdf] using
    (cdf μ).pointwiseHolderExponent_eq_lowerPointwiseDim_of_odd_no_pos_limit hodd

end ProbabilityTheory

/-! ### 4. Concrete Distribution Witnesses -/

namespace MeasureTheory

section Witnesses

/-- The Lebesgue measure restricted to `[0, 1]` is a Borel probability measure. -/
private lemma isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private lemma measureReal_volume_restrict_Icc_eq {t : ℝ} :
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic t) =
      max (min t 1) 0 := by
  rw [Measure.real, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal']

/-- Inside `(0, 1)`, the distribution function of `volume.restrict [0, 1]` has simple pointwise
Hölder exponent `1` (matching `lowerPointwiseDim`), while its polynomial pointwise Hölder exponent
is `⊤` (showing why smooth densities can violate `α_F = α̃_F`). -/
theorem pointwiseHolderExponent_volume_restrict_Icc_mem_Ioo {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    Real.simplePointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) t₀ = 1 ∧
      lowerPointwiseDim μ t₀ = 1 ∧
      pointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) t₀ = ⊤ := by
  intro μ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hev : (fun x ↦ μ.real (Set.Iic x)) =ᶠ[𝓝 t₀] fun t ↦ Polynomial.X.eval t := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
    simp only [Polynomial.eval_X]
    exact measureReal_volume_restrict_Icc_eq.trans
      (by rw [min_eq_left ht.2.le, max_eq_left ht.1.le])
  have hsimple : Real.simplePointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) t₀ = 1 := by
    rw [Real.simplePointwiseHolderExponent_congr hev]
    simpa [Function.id_def] using Real.simplePointwiseHolderExponent_eq_one_of_hasDerivAt
      (hasDerivAt_id t₀) one_ne_zero
  have hdim : lowerPointwiseDim μ t₀ = 1 :=
    (Measure.simplePointwiseHolderExponent_measureReal_Iic_eq μ t₀).symm.trans hsimple
  have hpoly : pointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) t₀ = ⊤ := by
    rw [pointwiseHolderExponent_congr hev]
    exact pointwiseHolderExponent_polynomial Polynomial.X t₀
  exact ⟨hsimple, hdim, hpoly⟩

/-- At the boundary endpoint `t₀ = 0`, the distribution function of `volume.restrict [0, 1]` has
both simple and polynomial pointwise Hölder exponents equal to `1 = lowerPointwiseDim μ 0`. -/
theorem pointwiseHolderExponent_volume_restrict_Icc_zero :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    pointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) 0 = 1 ∧
      Real.simplePointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) 0 = 1 ∧
      lowerPointwiseDim μ 0 = 1 := by
  intro μ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hev : (fun x ↦ μ.real (Set.Iic x)) =ᶠ[𝓝 (0 : ℝ)] fun x ↦ max x 0 := by
    filter_upwards [Iio_mem_nhds zero_lt_one] with t ht
    exact measureReal_volume_restrict_Icc_eq.trans (by rw [min_eq_left (le_of_lt ht)])
  have hs1 : Real.IsSimplePointwiseHolderAt (fun x ↦ μ.real (Set.Iic x)) 1 0 := by
    rw [Real.isSimplePointwiseHolderAt_congr hev]
    refine ⟨one_pos, 1, one_pos, 1, one_pos, fun t _ ↦ ?_⟩
    simp only [max_self, sub_zero, Real.rpow_one, one_mul]
    rcases le_total t 0 with ht0 | ht0 <;> simp [ht0, abs_of_nonneg]
  have hpoly_le : pointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) 0 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    rw [pointwiseHolderExponent_congr hev] at hgt
    let d := deriv (fun x : ℝ ↦ max x 0) 0
    have hd : HasDerivAt (fun x : ℝ ↦ max x 0) d 0 :=
      (differentiableAt_of_one_lt_pointwiseHolderExponent hgt).hasDerivAt
    have hd1 : HasDerivWithinAt (fun x : ℝ ↦ max x 0) 1 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun _ hx ↦ max_eq_left hx) (by simp)
    have hd0 : HasDerivWithinAt (fun x : ℝ ↦ max x 0) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun _ hx ↦ max_eq_right hx) (by simp)
    have h1L : ContinuousLinearMap.toSpanSingleton ℝ d = ContinuousLinearMap.toSpanSingleton ℝ 1 :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hd.hasDerivWithinAt hd1
    have h0L : ContinuousLinearMap.toSpanSingleton ℝ d = ContinuousLinearMap.toSpanSingleton ℝ 0 :=
      (uniqueDiffWithinAt_Iic (0 : ℝ)).eq hd.hasDerivWithinAt hd0
    have h1 : d = 1 := by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h1L
    have h0 : d = 0 := by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h0L
    linarith
  have hsimple1 : Real.simplePointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) 0 = 1 :=
    le_antisymm
      ((Real.simplePointwiseHolderExponent_le_pointwiseHolderExponent _ _).trans hpoly_le)
      (by simpa using hs1.le_simplePointwiseHolderExponent)
  have hpoly1 : pointwiseHolderExponent (fun x ↦ μ.real (Set.Iic x)) 0 = 1 :=
    le_antisymm hpoly_le
      (hsimple1 ▸ Real.simplePointwiseHolderExponent_le_pointwiseHolderExponent _ _)
  exact ⟨hpoly1, hsimple1,
    (Measure.simplePointwiseHolderExponent_measureReal_Iic_eq μ 0).symm.trans hsimple1⟩

end Witnesses

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- For a Dirac mass `Measure.dirac a`, both the simple and polynomial pointwise Hölder exponents
of `cdf (Measure.dirac a)` at `a` equal `0 = lowerPointwiseDim (Measure.dirac a) a`. -/
theorem pointwiseHolderExponent_cdf_dirac_self (a : ℝ) :
    MeasureTheory.pointwiseHolderExponent (cdf (Measure.dirac a)) a = 0 ∧
      Real.simplePointwiseHolderExponent (cdf (Measure.dirac a)) a = 0 := by
  have hsimple : Real.simplePointwiseHolderExponent (cdf (Measure.dirac a)) a = 0 := by
    rw [simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim, lowerPointwiseDim_dirac_self]
  exact ⟨by rw [Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_lt_one
    (hsimple ▸ zero_lt_one), hsimple], hsimple⟩

/-- Away from `a` (`t₀ ≠ a`), both pointwise Hölder exponents of `cdf (Measure.dirac a)` equal
`⊤ = lowerPointwiseDim (Measure.dirac a) t₀`. -/
theorem pointwiseHolderExponent_cdf_dirac_ne {a t₀ : ℝ} (hne : t₀ ≠ a) :
    MeasureTheory.pointwiseHolderExponent (cdf (Measure.dirac a)) t₀ = ⊤ ∧
      Real.simplePointwiseHolderExponent (cdf (Measure.dirac a)) t₀ = ⊤ := by
  have hsimple : Real.simplePointwiseHolderExponent (cdf (Measure.dirac a)) t₀ = ⊤ := by
    rw [simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim, lowerPointwiseDim_dirac_of_ne hne]
  exact ⟨top_unique (hsimple ▸ Real.simplePointwiseHolderExponent_le_pointwiseHolderExponent _ _),
    hsimple⟩

end ProbabilityTheory

namespace MeasureTheory

section CantorWitness

private noncomputable def cantorTernaryDigits (s : ℕ → Bool) (i : ℕ) : Fin 3 :=
  cond (s i) (2 : Fin 3) 0

private noncomputable def cantorDyadicDigits (s : ℕ → Bool) (i : ℕ) : Fin 2 :=
  cond (s i) (1 : Fin 2) 0

private lemma ofDigits_cantorDyadic_pad_sub {s : ℕ → Bool} {n : ℕ} :
    Real.ofDigits (cantorDyadicDigits fun i ↦ if i < n then s i else true) -
      Real.ofDigits (cantorDyadicDigits fun i ↦ if i < n then s i else false) =
        ((2 : ℝ) ^ n)⁻¹ := by
  rw [Real.ofDigits_eq_sum_add_ofDigits (cantorDyadicDigits fun i ↦ if i < n then s i else true) n,
    Real.ofDigits_eq_sum_add_ofDigits (cantorDyadicDigits fun i ↦ if i < n then s i else false) n]
  have hsum : ∑ i ∈ Finset.range n, Real.ofDigitsTerm
        (cantorDyadicDigits fun i ↦ if i < n then s i else true) i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm
        (cantorDyadicDigits fun i ↦ if i < n then s i else false) i :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [Real.ofDigitsTerm, cantorDyadicDigits, Finset.mem_range.mp hi]
  have htail1 : Real.ofDigits
      (fun i ↦ cantorDyadicDigits (fun j ↦ if j < n then s j else true) (i + n)) = 1 := by
    have hfun : (fun i ↦ cantorDyadicDigits (fun j ↦ if j < n then s j else true) (i + n)) =
        fun _ ↦ Fin.last 1 := by ext i; simp [cantorDyadicDigits, show ¬ (i + n < n) by omega]
    rw [hfun, Real.ofDigits_const_last_eq_one]
  have htail0 : Real.ofDigits
      (fun i ↦ cantorDyadicDigits (fun j ↦ if j < n then s j else false) (i + n)) = 0 := by
    have hfun : (fun i ↦ cantorDyadicDigits (fun j ↦ if j < n then s j else false) (i + n)) =
        fun _ ↦ (0 : Fin 2) := by ext i; simp [cantorDyadicDigits, show ¬ (i + n < n) by omega]
    rw [hfun, Real.ofDigits_const_zero]
  rw [hsum, htail1, htail0]; ring

private lemma cantor_mem_Icc_of_agree {s t : ℕ → Bool} {n : ℕ} (hagree : ∀ i < n, t i = s i) :
    Real.ofDigits (cantorTernaryDigits t) ∈
      Set.Icc (Real.ofDigits (cantorTernaryDigits fun i ↦ if i < n then s i else false))
        (Real.ofDigits (cantorTernaryDigits fun i ↦ if i < n then s i else true)) := by
  let p₀ : ℕ → Bool := fun i ↦ if i < n then s i else false
  let p₁ : ℕ → Bool := fun i ↦ if i < n then s i else true
  have hsum₀ : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (cantorTernaryDigits p₀) i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (cantorTernaryDigits t) i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hin := Finset.mem_range.mp hi
      simp [Real.ofDigitsTerm, cantorTernaryDigits, p₀, hin, hagree i hin]
  have hsum₁ : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (cantorTernaryDigits t) i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (cantorTernaryDigits p₁) i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hin := Finset.mem_range.mp hi
      simp [Real.ofDigitsTerm, cantorTernaryDigits, p₁, hin, hagree i hin]
  have htail0 : Real.ofDigits (fun i ↦ cantorTernaryDigits p₀ (i + n)) = 0 := by
    have hfun : (fun i ↦ cantorTernaryDigits p₀ (i + n)) = fun _ ↦ (0 : Fin 3) := by
      ext i; simp [cantorTernaryDigits, p₀, show ¬ (i + n < n) by omega]
    rw [hfun, Real.ofDigits_const_zero]
  have htail1 : Real.ofDigits (fun i ↦ cantorTernaryDigits p₁ (i + n)) = 1 := by
    have hfun : (fun i ↦ cantorTernaryDigits p₁ (i + n)) = fun _ ↦ Fin.last 2 := by
      ext i; simp [cantorTernaryDigits, p₁, show ¬ (i + n < n) by omega]
    rw [hfun, Real.ofDigits_const_last_eq_one]
  have h3inv : (0 : ℝ) ≤ (((3 : ℕ) : ℝ) ^ n)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · rw [Real.ofDigits_eq_sum_add_ofDigits (cantorTernaryDigits p₀) n,
      Real.ofDigits_eq_sum_add_ofDigits (cantorTernaryDigits t) n, hsum₀, htail0, mul_zero,
      add_zero]
    exact le_add_of_nonneg_right (mul_nonneg h3inv (Real.ofDigits_nonneg _))
  · rw [Real.ofDigits_eq_sum_add_ofDigits (cantorTernaryDigits t) n,
      Real.ofDigits_eq_sum_add_ofDigits (cantorTernaryDigits p₁) n, hsum₁, htail1, mul_one]
    gcongr; exact mul_le_of_le_one_right h3inv (Real.ofDigits_le_one _)

private lemma cantor_coe_symm_eq {x : ℝ} (hx : x ∈ cantorSet) :
    x = Real.ofDigits (cantorTernaryDigits (cantorSetEquivNatToBool ⟨x, hx⟩)) :=
  (congrArg (fun z : cantorSet ↦ (z : ℝ))
    (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩)).symm

private lemma cantor_block_bounds {x : ℝ} (hx : x ∈ cantorSet) (n : ℕ) :
    let μ := TauCeti.cantorStieltjesFunction.measure
    μ (Metric.ball x ((3 : ℝ) ^ n)⁻¹) ≤ ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ ∧
      ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ ≤ μ (Metric.ball x (2 * ((3 : ℝ) ^ n)⁻¹)) := by
  intro μ
  let s : ℕ → Bool := cantorSetEquivNatToBool ⟨x, hx⟩
  let p₀ : ℕ → Bool := fun i ↦ if i < n then s i else false
  let p₁ : ℕ → Bool := fun i ↦ if i < n then s i else true
  let a : ℝ := (cantorSetEquivNatToBool.symm p₀ : ℝ)
  let b : ℝ := (cantorSetEquivNatToBool.symm p₁ : ℝ)
  have hx_eq : x = Real.ofDigits (cantorTernaryDigits s) := cantor_coe_symm_eq hx
  have hx_Icc : x ∈ Set.Icc a b := hx_eq ▸ cantor_mem_Icc_of_agree (fun _ _ ↦ rfl)
  have hba_le : b - a ≤ ((3 : ℝ) ^ n)⁻¹ :=
    (le_abs_self _).trans (Real.abs_ofDigits_sub_ofDigits_le fun i hi ↦ by simp [p₀, p₁, hi])
  have hmeas_Ioc : μ (Set.Ioc a b) = ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
    dsimp only [μ]
    rw [StieltjesFunction.measure_Ioc, TauCeti.coe_cantorStieltjesFunction,
      TauCeti.cantorFunction_cantorSetEquivNatToBool_symm p₁,
      TauCeti.cantorFunction_cantorSetEquivNatToBool_symm p₀]
    exact congrArg ENNReal.ofReal ofDigits_cantorDyadic_pad_sub
  have hmeas_Icc : μ (Set.Icc a b) = ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
    have hsub : Set.Icc a b ⊆ Set.Ioc a b ∪ {a} := fun z hz ↦
      (eq_or_lt_of_le hz.1).elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl ⟨h, hz.2⟩)
    refine le_antisymm ?_ (hmeas_Ioc ▸ measure_mono Set.Ioc_subset_Icc_self)
    calc μ (Set.Icc a b) ≤ μ (Set.Ioc a b ∪ {a}) := measure_mono hsub
      _ ≤ μ (Set.Ioc a b) + μ {a} := measure_union_le _ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by simp [hmeas_Ioc]
  have hsub_ball : Metric.ball x ((3 : ℝ) ^ n)⁻¹ ∩ cantorSet ⊆ Set.Icc a b := by
    rintro y ⟨hy_ball, hy_c⟩
    let t : ℕ → Bool := cantorSetEquivNatToBool ⟨y, hy_c⟩
    have hy_eq : y = Real.ofDigits (cantorTernaryDigits t) := cantor_coe_symm_eq hy_c
    have hagree : ∀ i < n, t i = s i := by
      classical
      by_contra hne
      push Not at hne
      have hex : ∃ i, t i ≠ s i := let ⟨i, _, hi⟩ := hne; ⟨i, hi⟩
      let k := Nat.find hex
      have hk_lt : k < n := let ⟨_, hi_lt, hi_ne⟩ := hne; (Nat.find_min' hex hi_ne).trans_lt hi_lt
      have hk_ne : t k ≠ s k := Nat.find_spec hex
      have hmin : ∀ i < k, cantorTernaryDigits t i = cantorTernaryDigits s i := fun i hi ↦ by
        simp [cantorTernaryDigits, not_not.mp (Nat.find_min hex hi)]
      have hgap : ((3 : ℝ) ^ n)⁻¹ ≤ |y - x| := by
        refine (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk_lt)).trans ?_
        rw [hy_eq, hx_eq]
        cases htk : t k <;> cases hsk : s k
        · exact absurd (htk.trans hsk.symm) hk_ne
        · have hdiff := Real.ofDigits_add_le_ofDigits (a := cantorTernaryDigits t)
            (a' := cantorTernaryDigits s) hmin
          simp only [cantorTernaryDigits, htk, hsk, Bool.cond_false, Bool.cond_true,
            Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.zero_mod, CharP.cast_eq_zero,
            Nat.cast_ofNat] at hdiff
          norm_num at hdiff; rw [Nat.succ_eq_add_one, abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        · have hdiff := Real.ofDigits_add_le_ofDigits (a := cantorTernaryDigits s)
            (a' := cantorTernaryDigits t) (fun i hi ↦ (hmin i hi).symm)
          simp only [cantorTernaryDigits, htk, hsk, Bool.cond_false, Bool.cond_true,
            Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.zero_mod, CharP.cast_eq_zero,
            Nat.cast_ofNat] at hdiff
          norm_num at hdiff; rw [Nat.succ_eq_add_one]
          exact le_trans (by linarith) (le_abs_self _)
        · exact absurd (htk.trans hsk.symm) hk_ne
      rw [Metric.mem_ball, Real.dist_eq] at hy_ball; linarith
    exact hy_eq ▸ cantor_mem_Icc_of_agree hagree
  constructor
  · have hcomp : μ (Metric.ball x ((3 : ℝ) ^ n)⁻¹) =
        μ (Metric.ball x ((3 : ℝ) ^ n)⁻¹ ∩ cantorSet) := by
      have hsplit := measure_inter_add_sdiff (μ := μ) (Metric.ball x ((3 : ℝ) ^ n)⁻¹)
        isClosed_cantorSet.measurableSet
      have hnull : μ (Metric.ball x ((3 : ℝ) ^ n)⁻¹ \ cantorSet) = 0 :=
        measure_mono_null (fun _ hz ↦ hz.2) TauCeti.cantorStieltjesFunction_measure_compl_cantorSet
      rw [hnull, add_zero] at hsplit; exact hsplit.symm
    rw [hcomp, ← hmeas_Icc]; exact measure_mono hsub_ball
  · rw [← hmeas_Ioc]
    refine measure_mono fun y hy ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, hx_Icc.1, hx_Icc.2, hba_le,
      show (0 : ℝ) < ((3 : ℝ) ^ n)⁻¹ by positivity]

private lemma upperPointwiseDim_cantorStieltjesFunction_le {x : ℝ} (hx : x ∈ cantorSet) :
    upperPointwiseDim TauCeti.cantorStieltjesFunction.measure x ≤
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  let μ := TauCeti.cantorStieltjesFunction.measure
  let d : ℝ := Real.log 2 / Real.log 3
  let r : ℕ → ℝ := fun n ↦ 2 * ((3 : ℝ) ^ n)⁻¹
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun n ↦ mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))) zero_le_two
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have hreq : r = fun n ↦ 2 * (1 / 3 : ℝ) ^ n := by ext n; simp [r, one_div]
    rw [hreq]; simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num))
  have hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1) := by
    refine tendsto_log_succ_div_log_of_ratio_bound (by norm_num : (0 : ℝ) < 1 / 3) hr_pos
      hr_zero fun n ↦ ?_
    dsimp [r]; rw [pow_succ']; field_simp; norm_num
  rw [upperPointwiseDim_eq_limsup_of_seq μ x hr_pos hr_anti hr_zero hr_log]
  have hseq_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log ((2 : ℝ) ^ n)⁻¹ /
      Real.log (r n))) atTop (𝓝 (ENNReal.ofReal d)) := by
    refine (ENNReal.continuous_ofReal.tendsto d).comp ?_
    have hrew : (fun n : ℕ ↦ Real.log ((2 : ℝ) ^ n)⁻¹ / Real.log (r n)) =ᶠ[atTop]
        fun n : ℕ ↦ d / (1 + Real.log 2 / (-((n : ℝ) * Real.log 3))) := by
      filter_upwards [eventually_ge_atTop 1, hr_zero.eventually (gt_mem_nhds one_pos)] with
        n hn hr1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hrn : Real.log (r n) = Real.log 2 - (n : ℝ) * Real.log 3 := by
        dsimp [r]; rw [Real.log_mul two_ne_zero (by positivity), Real.log_inv, Real.log_pow]; ring
      have hneg : (n : ℝ) * Real.log 3 - Real.log 2 ≠ 0 := by
        linarith [hrn ▸ Real.log_neg (hr_pos n) hr1]
      have hden_ne : (n : ℝ) * Real.log 3 - Real.log 2 =
          (n : ℝ) * Real.log 3 * (1 + Real.log 2 / (-((n : ℝ) * Real.log 3))) := by
        field_simp [hlog3, hn_pos.ne']; ring
      rw [Real.log_inv, Real.log_pow, hrn, ← neg_sub ((n : ℝ) * Real.log 3) (Real.log 2),
        neg_div_neg_eq, hden_ne]
      dsimp only [d]; field_simp [hlog3, hn_pos.ne', hneg]
    refine Tendsto.congr' hrew.symm ?_
    have hden : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / (-((n : ℝ) * Real.log 3))) atTop
        (𝓝 (1 + 0)) := tendsto_const_nhds.add <| Tendsto.const_div_atBot
      (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num)))) (Real.log 2)
    have hdiv : Tendsto (fun n : ℕ ↦ d / (1 + Real.log 2 / (-((n : ℝ) * Real.log 3)))) atTop
        (𝓝 (d / (1 + 0))) := (tendsto_const_nhds (x := d)).div hden (by norm_num)
    simpa using hdiv
  refine le_of_le_of_eq (limsup_le_limsup ?_) hseq_lim.limsup_eq
  filter_upwards [hr_zero.eventually (gt_mem_nhds one_pos)] with n hn1
  have hbm := (cantor_block_bounds hx n).2
  have hlogr : Real.log (r n) < 0 := Real.log_neg (hr_pos n) hn1
  rw [pointwiseDimRatio_def]
  split_ifs with h0 htop
  · exfalso; have hpos := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hbm
    rw [h0] at hpos; exact lt_irrefl 0 hpos
  · exact zero_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have hmr_ge : ((2 : ℝ) ^ n)⁻¹ ≤ μ.real (Metric.ball x (r n)) := by
      have := ENNReal.toReal_mono (measure_ne_top μ _) hbm
      simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2 : ℝ) ^ n)⁻¹)] using this
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right
      (Real.log_le_log (by positivity) hmr_ge) (inv_nonpos.mpr hlogr.le)

/-- At every point `x ∈ cantorSet`, the lower pointwise dimension of the Cantor measure equals
`ENNReal.ofReal (Real.log 2 / Real.log 3)`. -/
theorem lowerPointwiseDim_cantorStieltjesFunction_of_mem {x : ℝ} (hx : x ∈ cantorSet) :
    lowerPointwiseDim TauCeti.cantorStieltjesFunction.measure x =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  let μ := TauCeti.cantorStieltjesFunction.measure
  let d : ℝ := Real.log 2 / Real.log 3
  have hlow : ENNReal.ofReal d ≤ lowerPointwiseDim μ x := by
    rw [lowerPointwiseDim_eq_liminf_pow μ x (ρ := (1 / 3 : ℝ)) (by norm_num) (by norm_num)]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbm := (cantor_block_bounds hx n).1
    have hlogr : Real.log ((1 / 3 : ℝ) ^ n) < 0 :=
      Real.log_neg (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    rw [pointwiseDimRatio_def]
    split_ifs with h0 htop
    · exact le_top
    · exact absurd htop (measure_ne_top μ _)
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_pow] at hlogr h0 ⊢
      have hmr_pos : 0 < μ.real (Metric.ball x ((3 : ℝ) ^ n)⁻¹) :=
        ENNReal.toReal_pos h0 (measure_ne_top μ _)
      have hmr_le : μ.real (Metric.ball x ((3 : ℝ) ^ n)⁻¹) ≤ ((2 : ℝ) ^ n)⁻¹ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbm
        simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2 : ℝ) ^ n)⁻¹)] using
          this
      rw [le_div_iff_of_neg hlogr]
      calc d * Real.log ((3 : ℝ) ^ n)⁻¹ = Real.log ((2 : ℝ) ^ n)⁻¹ := by
            rw [Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
            have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            dsimp only [d]; field_simp [hlog3]
        _ ≥ Real.log (μ.real (Metric.ball x ((3 : ℝ) ^ n)⁻¹)) :=
            Real.log_le_log hmr_pos hmr_le
  exact le_antisymm ((lowerPointwiseDim_le_upperPointwiseDim μ x).trans
    (upperPointwiseDim_cantorStieltjesFunction_le hx)) hlow

/-- At every point `x ∈ cantorSet`, the upper pointwise dimension of the Cantor measure equals
`ENNReal.ofReal (Real.log 2 / Real.log 3)`. -/
theorem upperPointwiseDim_cantorStieltjesFunction_of_mem {x : ℝ} (hx : x ∈ cantorSet) :
    upperPointwiseDim TauCeti.cantorStieltjesFunction.measure x =
      ENNReal.ofReal (Real.log 2 / Real.log 3) :=
  le_antisymm (upperPointwiseDim_cantorStieltjesFunction_le hx)
    (lowerPointwiseDim_cantorStieltjesFunction_of_mem hx ▸
      lowerPointwiseDim_le_upperPointwiseDim _ _)

/-- At every point `x ∈ cantorSet`, both simple and polynomial pointwise Hölder exponents of
`TauCeti.cantorFunction` equal `ENNReal.ofReal (Real.log 2 / Real.log 3)`. -/
theorem pointwiseHolderExponent_cantorFunction_of_mem {x : ℝ} (hx : x ∈ cantorSet) :
    pointwiseHolderExponent TauCeti.cantorFunction x =
        ENNReal.ofReal (Real.log 2 / Real.log 3) ∧
      Real.simplePointwiseHolderExponent TauCeti.cantorFunction x =
        ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hsimple : Real.simplePointwiseHolderExponent TauCeti.cantorFunction x =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
    simpa [TauCeti.coe_cantorStieltjesFunction] using
      (TauCeti.cantorStieltjesFunction.simplePointwiseHolderExponent_eq_lowerPointwiseDim x).trans
        (lowerPointwiseDim_cantorStieltjesFunction_of_mem hx)
  have hlt1 : ENNReal.ofReal (Real.log 2 / Real.log 3) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact (div_lt_one (Real.log_pos (by norm_num))).mpr
      (Real.log_lt_log (by norm_num) (by norm_num))
  exact ⟨by rw [Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_lt_one
    (hsimple ▸ hlt1), hsimple], hsimple⟩

/-- Outside `cantorSet`, both simple and polynomial pointwise Hölder exponents of
`TauCeti.cantorFunction` equal `⊤`. -/
theorem pointwiseHolderExponent_cantorFunction_of_notMem {x : ℝ} (hx : x ∉ cantorSet) :
    pointwiseHolderExponent TauCeti.cantorFunction x = ⊤ ∧
      Real.simplePointwiseHolderExponent TauCeti.cantorFunction x = ⊤ :=
  ⟨pointwiseHolderExponent_eq_top_of_eventually_const
    (TauCeti.cantorFunction_eventuallyEq_of_notMem hx),
   Real.simplePointwiseHolderExponent_eq_top_of_eventually_const
    (TauCeti.cantorFunction_eventuallyEq_of_notMem hx)⟩

/-- Exact level-set characterization for `TauCeti.cantorFunction` at exponent
`Real.log 2 / Real.log 3`: its pointwise Hölder level set is precisely `cantorSet`. -/
theorem pointwiseHolderLevelSet_cantorFunction_log_two_div_log_three :
    Real.pointwiseHolderLevelSet TauCeti.cantorFunction (Real.log 2 / Real.log 3) =
      cantorSet := by
  have hd : 0 ≤ Real.log 2 / Real.log 3 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  ext x
  rw [Real.mem_pointwiseHolderLevelSet_iff_of_nonneg hd]
  by_cases hx : x ∈ cantorSet
  · simp [(pointwiseHolderExponent_cantorFunction_of_mem hx).1, hx]
  · simp [(pointwiseHolderExponent_cantorFunction_of_notMem hx).1, hx]

/-- For every `α ≠ Real.log 2 / Real.log 3`,
`Real.pointwiseHolderLevelSet TauCeti.cantorFunction α` is empty. -/
theorem pointwiseHolderLevelSet_cantorFunction_eq_empty_of_ne {α : ℝ}
    (hα : α ≠ Real.log 2 / Real.log 3) :
    Real.pointwiseHolderLevelSet TauCeti.cantorFunction α = ∅ := by
  by_cases hneg : α < 0
  · exact Real.pointwiseHolderLevelSet_eq_empty_of_neg hneg
  have hnonneg : 0 ≤ α := le_of_not_gt hneg
  have hd : 0 ≤ Real.log 2 / Real.log 3 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  ext x
  simp only [Real.mem_pointwiseHolderLevelSet_iff_of_nonneg hnonneg, Set.mem_empty_iff_false,
    iff_false]
  by_cases hx : x ∈ cantorSet
  · rw [(pointwiseHolderExponent_cantorFunction_of_mem hx).1]
    intro heq
    rw [ENNReal.ofReal_eq_ofReal_iff hd hnonneg] at heq
    exact hα heq.symm
  · rw [(pointwiseHolderExponent_cantorFunction_of_notMem hx).1]
    exact ENNReal.top_ne_ofReal

end CantorWitness

end MeasureTheory
