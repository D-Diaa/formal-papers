module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Cdf
import TauCeti.Probability.Moments.Bernstein

/-!
# Local Quantile Regularity, Sample Quantiles, and Concentration Preliminaries

This module defines local `C²` quantile regularity (`ProbabilityTheory.IsSmoothAtQuantile`),
sample quantiles via `TauCeti.orderStatistic` (`ProbabilityTheory.sampleQuantile`), upper
exceedance counts (`ProbabilityTheory.upperExceedCount`), and proves the Step 1 Hoeffding rate
and Step 2 grid empirical-oscillation prerequisites for Bahadur's (1966) strong representation
theorem (`PaperLib.Statistics.Asymptotic.BahadurQuantile.Representation`).

## Main declarations

* `ProbabilityTheory.IsSmoothAtQuantile` — local `C²` regularity of `cdf μ` with positive
  derivative in an open neighborhood of `μ.quantile p` (`p ∈ Set.Ioo 0 1`).
* `ProbabilityTheory.IsSmoothAtQuantile.cdf_quantile`,
  `ProbabilityTheory.IsSmoothAtQuantile.hasDerivAt_cdf_quantile`,
  `ProbabilityTheory.IsSmoothAtQuantile.deriv_cdf_quantile_pos`,
  `ProbabilityTheory.IsSmoothAtQuantile.strictMonoOn_cdf`,
  `ProbabilityTheory.IsSmoothAtQuantile.continuousOn_cdf`,
  `ProbabilityTheory.IsSmoothAtQuantile.measure_singleton_eq_zero`,
  `ProbabilityTheory.isSmoothAtQuantile_uniformMeasure` — local regularity API and uniform witness.
* `ProbabilityTheory.sampleQuantileIdx`, `ProbabilityTheory.sampleQuantile`,
  `ProbabilityTheory.upperExceedCount` — `p`-th sample quantile via `TauCeti.orderStatistic` and
  upper exceedance count, with measurability and exact odd-sample median identification
  (`ProbabilityTheory.sampleQuantileIdx_half_odd`,
  `ProbabilityTheory.sampleQuantile_eq_orderStatistic`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Local Quantile Regularity -/

/-- Local `C²` regularity of `cdf μ` around `μ.quantile p`: `p ∈ (0, 1)` and on some open
interval `(a, b)` containing `μ.quantile p`, `cdf μ` admits a strictly positive continuous
derivative `f` which is itself differentiable with bounded `f` and `f'`. -/
def IsSmoothAtQuantile (μ : Measure ℝ) (p : ℝ) : Prop :=
  p ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ a b : ℝ, a < μ.quantile p ∧ μ.quantile p < b ∧
      ∃ f f' : ℝ → ℝ,
        (∀ x ∈ Set.Ioo a b, HasDerivAt (cdf μ) (f x) x) ∧
        ContinuousOn f (Set.Ioo a b) ∧
        (∀ x ∈ Set.Ioo a b, 0 < f x) ∧
        (∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) ∧
        (∃ M₁, ∀ x ∈ Set.Ioo a b, |f x| ≤ M₁) ∧
        (∃ M₂, ∀ x ∈ Set.Ioo a b, |f' x| ≤ M₂)

/-- Definitional unfolding of `IsSmoothAtQuantile`. -/
theorem isSmoothAtQuantile_def (μ : Measure ℝ) (p : ℝ) :
    IsSmoothAtQuantile μ p ↔
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ a b : ℝ, a < μ.quantile p ∧ μ.quantile p < b ∧
          ∃ f f' : ℝ → ℝ,
            (∀ x ∈ Set.Ioo a b, HasDerivAt (cdf μ) (f x) x) ∧
            ContinuousOn f (Set.Ioo a b) ∧
            (∀ x ∈ Set.Ioo a b, 0 < f x) ∧
            (∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) ∧
            (∃ M₁, ∀ x ∈ Set.Ioo a b, |f x| ≤ M₁) ∧
            (∃ M₂, ∀ x ∈ Set.Ioo a b, |f' x| ≤ M₂) := by rfl

namespace IsSmoothAtQuantile

/-- Local differentiability of `cdf μ` on `(a, b)` implies `cdf μ` is continuous on `(a, b)`. -/
theorem continuousOn_cdf {μ : Measure ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (cdf μ) (f x) x) :
    ContinuousOn (cdf μ) (Set.Ioo a b) :=
  fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt

/-- Local positivity of the derivative implies `cdf μ` is strictly increasing on `(a, b)`. -/
theorem strictMonoOn_cdf {μ : Measure ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (cdf μ) (f x) x)
    (hfpos : ∀ x ∈ Set.Ioo a b, 0 < f x) :
    StrictMonoOn (cdf μ) (Set.Ioo a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b) (continuousOn_cdf hderiv) ?_
  rw [interior_Ioo]
  intro x hx
  rw [(hderiv x hx).deriv]
  exact hfpos x hx

/-- Every point in an open interval where `cdf μ` is differentiable has zero singleton mass. -/
theorem measure_singleton_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b x : ℝ}
    {f : ℝ → ℝ} (hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt (cdf μ) (f y) y)
    (hx : x ∈ Set.Ioo a b) :
    μ {x} = 0 :=
  (Measure.continuousAt_cdf_iff μ x).mp (hderiv x hx).continuousAt

/-- Under `IsSmoothAtQuantile μ p`, the cdf at the quantile equals `p` exactly. -/
theorem cdf_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (h : IsSmoothAtQuantile μ p) :
    cdf μ (μ.quantile p) = p := by
  rcases h with ⟨hp, a, b, ha, hb, f, _, hderiv, _⟩
  exact Measure.cdf_quantile' μ hp.1 hp.2 (measure_singleton_eq_zero hderiv ⟨ha, hb⟩)

/-- Under `IsSmoothAtQuantile μ p`, `cdf μ` is differentiable at `μ.quantile p` with derivative
`deriv (cdf μ) (μ.quantile p)`. -/
theorem hasDerivAt_cdf_quantile {μ : Measure ℝ} {p : ℝ} (h : IsSmoothAtQuantile μ p) :
    HasDerivAt (cdf μ) (deriv (cdf μ) (μ.quantile p)) (μ.quantile p) := by
  rcases h with ⟨_, a, b, ha, hb, f, _, hderiv, _⟩
  have hd := hderiv (μ.quantile p) ⟨ha, hb⟩
  rwa [hd.deriv]

/-- Under `IsSmoothAtQuantile μ p`, `deriv (cdf μ) (μ.quantile p)` is strictly positive. -/
theorem deriv_cdf_quantile_pos {μ : Measure ℝ} {p : ℝ} (h : IsSmoothAtQuantile μ p) :
    0 < deriv (cdf μ) (μ.quantile p) := by
  rcases h with ⟨_, a, b, ha, hb, f, _, hderiv, _, hfpos, _⟩
  rw [(hderiv (μ.quantile p) ⟨ha, hb⟩).deriv]
  exact hfpos (μ.quantile p) ⟨ha, hb⟩

end IsSmoothAtQuantile

/-- For any `p ∈ Set.Ioo 0 1`, the standard uniform measure `uniformMeasure 0 1` satisfies
`IsSmoothAtQuantile (uniformMeasure 0 1) p`. -/
theorem isSmoothAtQuantile_uniformMeasure {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsSmoothAtQuantile (TauCeti.Probability.uniformMeasure 0 1) p := by
  have hcdf_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      cdf (TauCeti.Probability.uniformMeasure 0 1) x = x := fun x hx ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
      ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]
    ring
  have hq : (TauCeti.Probability.uniformMeasure 0 1).quantile p = p := by
    apply le_antisymm
    · rw [Measure.quantile_le_iff _ hp.1 hp.2, hcdf_eq p hp]
    · rw [Measure.quantile_def]
      refine le_csInf (Measure.nonempty_setOf_le_cdf _ hp.2) fun x hx ↦ ?_
      change p ≤ cdf (TauCeti.Probability.uniformMeasure 0 1) x at hx
      by_contra hlt
      push Not at hlt
      have hle : cdf (TauCeti.Probability.uniformMeasure 0 1) x < p := by
        rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
        split_ifs with h0 h1
        · exact hp.1
        · linarith [hp.2]
        · linarith
      linarith
  refine ⟨hp, 0, 1, by rw [hq]; exact hp.1, by rw [hq]; exact hp.2, fun _ ↦ 1, fun _ ↦ 0, ?_,
    continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ ↦ hasDerivAt_const _ _,
    ⟨1, fun _ _ ↦ by norm_num⟩, ⟨0, fun _ _ ↦ by norm_num⟩⟩
  intro x hx
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  exact (hasDerivAt_id x).congr_of_eventuallyEq
    (Filter.eventually_of_mem hmem fun y hy ↦ hcdf_eq y hy)

/-! ### 2. Sample Quantiles and Upper Exceedance Counts -/

/-- Zero-based order-statistic index `⌊((n : ℝ) - 1) * p⌋₊` for the `p`-th sample quantile of `n`
observations. -/
def sampleQuantileIdx (n : ℕ) (p : ℝ) : ℕ :=
  ⌊((n : ℝ) - 1) * p⌋₊

/-- For `0 < n` and `p ∈ Set.Ioo 0 1`, `sampleQuantileIdx n p < n`. -/
theorem sampleQuantileIdx_lt {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    sampleQuantileIdx n p < n := by
  unfold sampleQuantileIdx
  rw [Nat.floor_lt (mul_nonneg (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith) hp.1.le)]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  nlinarith [hp.1, hp.2]

/-- For `n = 1`, the sample quantile index is `0` for every `p`. -/
@[simp]
theorem sampleQuantileIdx_one (p : ℝ) : sampleQuantileIdx 1 p = 0 := by
  simp [sampleQuantileIdx]

/-- For an odd sample size `2 * m + 1`, the median index `sampleQuantileIdx (2 * m + 1) 2⁻¹` is
exactly `m`. -/
@[simp]
theorem sampleQuantileIdx_half_odd (m : ℕ) :
    sampleQuantileIdx (2 * m + 1) 2⁻¹ = m := by
  unfold sampleQuantileIdx
  have heq : (((2 * m + 1 : ℕ) : ℝ) - 1) * (2⁻¹ : ℝ) = (m : ℝ) := by
    push_cast
    ring
  rw [heq, Nat.floor_natCast]

/-- The `p`-th sample quantile of the first `n` observations `X 0 ω, …, X (n - 1) ω`, defined via
`TauCeti.orderStatistic` at index `sampleQuantileIdx n p` when `0 < n` and `p ∈ Set.Ioo 0 1`,
and `0` otherwise. -/
def sampleQuantile {Ω : Type*} (X : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : 0 < n ∧ p ∈ Set.Ioo (0 : ℝ) 1 then
    TauCeti.orderStatistic ⟨sampleQuantileIdx n p, sampleQuantileIdx_lt h.1 h.2⟩
      (fun i : Fin n ↦ X i ω)
  else
    0

/-- For `n = 0`, `sampleQuantile X p 0 ω = 0`. -/
@[simp]
theorem sampleQuantile_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) :
    sampleQuantile X p 0 ω = 0 := by
  simp [sampleQuantile]

/-- For `0 < n` and `p ∈ Set.Ioo 0 1`, `sampleQuantile X p n ω` equals
`TauCeti.orderStatistic ⟨sampleQuantileIdx n p, _⟩ (fun i : Fin n ↦ X i ω)`. -/
theorem sampleQuantile_eq_orderStatistic {Ω : Type*} (X : ℕ → Ω → ℝ) {p : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) :
    sampleQuantile X p n ω =
      TauCeti.orderStatistic ⟨sampleQuantileIdx n p, sampleQuantileIdx_lt hn hp⟩
        (fun i : Fin n ↦ X i ω) := by
  simp [sampleQuantile, hn, hp]

/-- Number of observations among `X 0 ω, …, X (n - 1) ω` strictly exceeding `t`. -/
def upperExceedCount {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω)

/-- Definitional unfolding of `upperExceedCount`. -/
theorem upperExceedCount_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    upperExceedCount X t n ω =
      ∑ i ∈ Finset.range n, (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω) := by rfl

/-- For `n = 0`, `upperExceedCount X t 0 ω = 0`. -/
@[simp]
theorem upperExceedCount_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    upperExceedCount X t 0 ω = 0 := by
  simp [upperExceedCount]

/-- `sampleQuantile X p n` is measurable whenever every `X i` is measurable. -/
theorem measurable_sampleQuantile {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (p : ℝ) (n : ℕ) :
    Measurable (sampleQuantile X p n) := by
  by_cases h : 0 < n ∧ p ∈ Set.Ioo (0 : ℝ) 1
  · have heq : sampleQuantile X p n =
        TauCeti.orderStatistic ⟨sampleQuantileIdx n p, sampleQuantileIdx_lt h.1 h.2⟩ ∘
          (fun ω (i : Fin n) ↦ X i ω) := by
      ext ω
      exact sampleQuantile_eq_orderStatistic X h.1 h.2 ω
    rw [heq]
    exact (TauCeti.measurable_orderStatistic _).comp (Measurable.of_eval fun i ↦ hX i)
  · have heq : sampleQuantile X p n = fun _ ↦ 0 := by
      ext ω
      exact dite_eq_right h
    rw [heq]
    exact measurable_const

/-- `sampleQuantile X p n` is `P`-a.e. measurable whenever every `X i` is `P`-a.e. measurable. -/
theorem aemeasurable_sampleQuantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (p : ℝ) (n : ℕ) :
    AEMeasurable (sampleQuantile X p n) P := by
  by_cases h : 0 < n ∧ p ∈ Set.Ioo (0 : ℝ) 1
  · have heq : sampleQuantile X p n =
        TauCeti.orderStatistic ⟨sampleQuantileIdx n p, sampleQuantileIdx_lt h.1 h.2⟩ ∘
          (fun ω (i : Fin n) ↦ X i ω) := by
      ext ω
      exact sampleQuantile_eq_orderStatistic X h.1 h.2 ω
    rw [heq]
    exact (TauCeti.measurable_orderStatistic _).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hX i)
  · have heq : sampleQuantile X p n = fun _ ↦ 0 := by
      ext ω
      exact dite_eq_right h
    rw [heq]
    exact aemeasurable_const

/-- `upperExceedCount X t n` is measurable whenever every `X i` is measurable. -/
theorem measurable_upperExceedCount {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (t : ℝ) (n : ℕ) :
    Measurable (upperExceedCount X t n) :=
  Finset.measurable_sum (Finset.range n) fun i _ ↦
    (measurable_const.indicator measurableSet_Ioi).comp (hX i)

/-- `upperExceedCount X t n` is `P`-a.e. measurable whenever every `X i` is `P`-a.e.
measurable. -/
theorem aemeasurable_upperExceedCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (t : ℝ) (n : ℕ) :
    AEMeasurable (upperExceedCount X t n) P :=
  Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦
    (measurable_const.indicator measurableSet_Ioi).comp_aemeasurable (hX i)

/-! ### 3. Internal Helpers for Bahadur's Proof -/

private lemma upperExceedCount_eq_card_sub {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    upperExceedCount X t n ω =
      (n : ℝ) - ((Finset.univ.filter fun i : Fin n ↦ X i ω ≤ t).card : ℝ) := by
  have h1 : upperExceedCount X t n ω =
      ∑ i : Fin n, (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω) := by
    unfold upperExceedCount
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω)) n).symm
  rw [h1]
  have h2 : ∑ i : Fin n, ((Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω) +
      (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)) = (n : ℝ) := by
    have hpt (i : Fin n) : (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω) +
        (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) = 1 := by
      by_cases hle : X i ω ≤ t
      · rw [Set.indicator_of_notMem (show X i ω ∉ Set.Ioi t from not_lt.mpr hle),
          Set.indicator_of_mem (show X i ω ∈ Set.Iic t from hle), Pi.one_apply, zero_add]
      · have hgt : t < X i ω := lt_of_not_ge hle
        rw [Set.indicator_of_mem (show X i ω ∈ Set.Ioi t from hgt),
          Set.indicator_of_notMem (show X i ω ∉ Set.Iic t from hle), Pi.one_apply, add_zero]
    simp [hpt]
  have h3 : ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) =
      ((Finset.univ.filter fun i : Fin n ↦ X i ω ≤ t).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : X i ω ≤ t
    · rw [Set.indicator_of_mem (show X i ω ∈ Set.Iic t from hle), Pi.one_apply, ite_eq_left hle,
        Nat.cast_one]
    · rw [Set.indicator_of_notMem (show X i ω ∉ Set.Iic t from hle), ite_eq_right hle,
        Nat.cast_zero]
  rw [Finset.sum_add_distrib, h3] at h2
  linarith

/-- `upperExceedCount X t n ω` is antitone in the threshold `t`. -/
theorem upperExceedCount_antitone {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {s t : ℝ}
    (hst : s ≤ t) :
    upperExceedCount X t n ω ≤ upperExceedCount X s n ω := by
  unfold upperExceedCount
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases ht : t < X i ω
  · have hs : s < X i ω := hst.trans_lt ht
    rw [Set.indicator_of_mem (show X i ω ∈ Set.Ioi t from ht),
      Set.indicator_of_mem (show X i ω ∈ Set.Ioi s from hs)]
  · rw [Set.indicator_of_notMem (show X i ω ∉ Set.Ioi t from ht)]
    by_cases hs : s < X i ω
    · rw [Set.indicator_of_mem (show X i ω ∈ Set.Ioi s from hs), Pi.one_apply]
      exact zero_le_one
    · rw [Set.indicator_of_notMem (show X i ω ∉ Set.Ioi s from hs)]

private lemma sampleQuantile_le_iff_upperExceedCount {Ω : Type*} (X : ℕ → Ω → ℝ) {p : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) (ω : Ω) :
    sampleQuantile X p n ω ≤ t ↔
      upperExceedCount X t n ω ≤ (n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1) := by
  rw [sampleQuantile_eq_orderStatistic X hn hp, TauCeti.orderStatistic_le_iff,
    upperExceedCount_eq_card_sub]
  have hiff : sampleQuantileIdx n p < (Finset.univ.filter fun i : Fin n ↦ X i ω ≤ t).card ↔
      ((sampleQuantileIdx n p : ℝ) + 1) ≤
        ((Finset.univ.filter fun i : Fin n ↦ X i ω ≤ t).card : ℝ) := by
    rw [Nat.lt_iff_add_one_le]
    exact_mod_cast Iff.rfl
  change sampleQuantileIdx n p < (Finset.univ.filter fun i : Fin n ↦ X i ω ≤ t).card ↔ _
  rw [hiff]
  constructor <;> intro h <;> linarith

/-- The number of observations strictly exceeding `sampleQuantile X p n ω` is at most
`n - (sampleQuantileIdx n p + 1)`. -/
theorem upperExceedCount_at_sampleQuantile_le {Ω : Type*} (X : ℕ → Ω → ℝ) {p : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) :
    upperExceedCount X (sampleQuantile X p n ω) n ω ≤
      (n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1) :=
  (sampleQuantile_le_iff_upperExceedCount X hn hp _ ω).mp le_rfl

/-- When no two distinct indices share the value `sampleQuantile X p n ω`, the number of
observations strictly exceeding it is at least `n - (sampleQuantileIdx n p + 1)`. -/
theorem upperExceedCount_at_sampleQuantile_ge {Ω : Type*} (X : ℕ → Ω → ℝ) {p : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω)
    (hinj : ∀ i j : Fin n, i ≠ j → X i ω = sampleQuantile X p n ω → X i ω ≠ X j ω) :
    (n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1) ≤
      upperExceedCount X (sampleQuantile X p n ω) n ω := by
  rw [upperExceedCount_eq_card_sub]
  set k : Fin n := ⟨sampleQuantileIdx n p, sampleQuantileIdx_lt hn hp⟩
  set x : Fin n → ℝ := fun i ↦ X i ω
  have hle_y : sampleQuantile X p n ω = x (Tuple.sort x k) := by
    rw [sampleQuantile_eq_orderStatistic X hn hp, TauCeti.orderStatistic_def]
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ x i ≤ x (Tuple.sort x k)).card = (k : ℕ) + 1 := by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ x i ≤ x (Tuple.sort x k)).card =
        (Finset.univ.filter fun i : Fin n ↦ x (Tuple.sort x i) ≤ x (Tuple.sort x k)).card :=
      (Finset.card_equiv (Tuple.sort x) (by simp)).symm
    rw [hbij]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x (Tuple.sort x i) ≤ x (Tuple.sort x k)) =
        Finset.Iic k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      constructor
      · intro hle
        by_contra hgt
        push Not at hgt
        have hge : x (Tuple.sort x k) ≤ x (Tuple.sort x i) := Tuple.monotone_sort x hgt.le
        have heq : x (Tuple.sort x k) = x (Tuple.sort x i) := le_antisymm hge hle
        have hne : Tuple.sort x k ≠ Tuple.sort x i :=
          fun h ↦ hgt.ne ((Tuple.sort x).injective h)
        exact hinj (Tuple.sort x k) (Tuple.sort x i) hne hle_y.symm heq
      · intro hik
        exact Tuple.monotone_sort x hik
    rw [hfilt, Fin.card_Iic]
  have hcard' : (Finset.univ.filter fun i : Fin n ↦ X i ω ≤ sampleQuantile X p n ω).card =
      sampleQuantileIdx n p + 1 := by
    rw [hle_y]
    exact hcard
  rw [hcard']
  push_cast
  linarith

/-- The count `n - (sampleQuantileIdx n p + 1)` approximates `n * (1 - p)` within `1`. -/
theorem sampleQuantileIdx_approx {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    |((n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1)) - (n : ℝ) * (1 - p)| ≤ 1 := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hfl_le : (sampleQuantileIdx n p : ℝ) ≤ ((n : ℝ) - 1) * p :=
    Nat.floor_le (mul_nonneg hn1 hp.1.le)
  have hlt_fl : ((n : ℝ) - 1) * p < (sampleQuantileIdx n p : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2]

/-- Independent draws from a real law with no atoms in `(a, b)` take pairwise distinct values
whenever one of them lies in `(a, b)`, almost surely. -/
theorem ae_distinct_on_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {a b : ℝ} (hnoatom : ∀ x ∈ Set.Ioo a b, μ {x} = 0) :
    ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → X i ω ∈ Set.Ioo a b → X i ω ≠ X j ω := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · subst hij
    exact Eventually.of_forall fun _ h ↦ (h rfl).elim
  · have hpair : IndepFun (X i) (X j) P := hindep.indepFun hij
    have hprod : HasLaw (fun ω ↦ (X i ω, X j ω)) (μ.prod μ) P :=
      (indepFun_iff_hasLaw_prodMk_prod (hlaw i) (hlaw j)).mp hpair
    let S : Set (ℝ × ℝ) := {z | z.1 ∈ Set.Ioo a b ∧ z.1 = z.2}
    have hSmeas : MeasurableSet S :=
      (measurableSet_Ioo.preimage measurable_fst).inter isClosed_diagonal.measurableSet
    have hSzero : (μ.prod μ) S = 0 := by
      rw [Measure.prod_apply hSmeas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hSmeas)).mpr ?_
      refine Eventually.of_forall fun x ↦ ?_
      change μ (Prod.mk x ⁻¹' S) = 0
      by_cases hx : x ∈ Set.Ioo a b
      · have hsec : Prod.mk x ⁻¹' S = {x} := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, S]
          exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hx, h.symm⟩⟩
        rw [hsec, hnoatom x hx]
      · have hsec : Prod.mk x ⁻¹' S = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
          exact fun h ↦ hx h.1
        rw [hsec, measure_empty]
    have hnull : P {ω | X i ω ∈ Set.Ioo a b ∧ X i ω = X j ω} = 0 := by
      have hpre : {ω | X i ω ∈ Set.Ioo a b ∧ X i ω = X j ω} =
          (fun ω ↦ (X i ω, X j ω)) ⁻¹' S := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hprod.aemeasurable hSmeas, hprod.map_eq, hSzero]
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    push Not at hω
    exact ⟨hω.2.1, hω.2.2⟩

/-- The indicator of a measurable set composed with an a.e. measurable real random variable is
integrable on a probability space. -/
theorem integrable_indicator_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (fun ω ↦ s.indicator (1 : ℝ → ℝ) (X ω)) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ s.indicator (1 : ℝ → ℝ) (X ω)) P :=
    ((measurable_const.indicator hs).comp_aemeasurable hX).aestronglyMeasurable
  refine Integrable.of_bound hm 1 (Eventually.of_forall fun ω ↦ ?_)
  by_cases hx : X ω ∈ s
  · rw [Set.indicator_of_mem hx, Pi.one_apply, Real.norm_eq_abs, abs_one]
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact zero_le_one

/-- The expectation of an indicator composed with a random variable of law `μ` equals `μ.real s`. -/
theorem integral_indicator_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {X : Ω → ℝ} (hlaw : HasLaw X μ P) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (1 : ℝ → ℝ) (X ω) ∂P = μ.real s := by
  have h := integral_map hlaw.aemeasurable
    (f := s.indicator (1 : ℝ → ℝ)) (measurable_const.indicator hs).aestronglyMeasurable
  rw [hlaw.map_eq, integral_indicator_one hs] at h
  exact h.symm

/-- Two-sided Bernstein tail bound for sums of centered i.i.d. Bernoulli indicators. -/
theorem bernoulli_bernstein_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ i ∈ Finset.range n,
        (s.indicator (1 : ℝ → ℝ) (X i ω) - μ.real s)|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((n : ℝ) * μ.real s + ε / 3))) := by
  let g : ℝ → ℝ := fun x ↦ s.indicator (1 : ℝ → ℝ) x - μ.real s
  have hg_meas : Measurable g := (measurable_const.indicator hs).sub measurable_const
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hY_meas : ∀ i, AEMeasurable (Y i) P :=
    fun i ↦ hg_meas.comp_aemeasurable (hlaw i).aemeasurable
  have hmean : ∀ i ∈ Finset.range n, P[Y i] = 0 := fun i _ ↦ by
    dsimp only [Y, g]
    rw [integral_sub (integrable_indicator_comp (hlaw i).aemeasurable hs) (integrable_const _),
      integral_indicator_comp (hlaw i) hs, integral_const, probReal_univ, smul_eq_mul, one_mul,
      sub_self]
  have hbdd_all (i : ℕ) : ∀ᵐ ω ∂P, |Y i ω| ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      dsimp only [Y, g]
      have h0 : 0 ≤ μ.real s := measureReal_nonneg
      have h1 : μ.real s ≤ 1 := measureReal_le_one
      by_cases hx : X i ω ∈ s
      · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_of_nonneg (by linarith)]
        linarith
      · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg h0]
        exact h1
  have hvar (i : ℕ) : ∫ ω, Y i ω ^ 2 ∂P ≤ μ.real s := by
    have hY2_eq (ω : Ω) :
        Y i ω ^ 2 = (1 - 2 * μ.real s) * s.indicator (1 : ℝ → ℝ) (X i ω) + (μ.real s) ^ 2 := by
      dsimp only [Y, g]
      by_cases hx : X i ω ∈ s
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; ring
      · rw [Set.indicator_of_notMem hx]; ring
    have hint_ind := integrable_indicator_comp (hlaw i).aemeasurable hs
    have hY2_int : ∫ ω, Y i ω ^ 2 ∂P = μ.real s * (1 - μ.real s) := by
      simp_rw [hY2_eq]
      rw [integral_add (hint_ind.const_mul _) (integrable_const _), integral_const_mul,
        integral_indicator_comp (hlaw i) hs, integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    rw [hY2_int]
    nlinarith [measureReal_nonneg (μ := μ) (s := s)]
  have hbern := hY_indep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.range n) (b := 1)
    (fun i _ ↦ hY_meas i) hmean (fun i _ ↦ hbdd_all i) hε
  refine hbern.trans ?_
  have hv_le : ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂P ≤ (n : ℝ) * μ.real s := by
    calc ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂P
        ≤ ∑ _i ∈ Finset.range n, μ.real s := Finset.sum_le_sum fun i _ ↦ hvar i
      _ = (n : ℝ) * μ.real s := by simp
  have hv_nn : 0 ≤ ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  · have hden1 : 0 < 2 * ((∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂P) + 1 * ε / 3) := by positivity
    have hden2 : 0 < 2 * ((n : ℝ) * μ.real s + ε / 3) := by
      have : 0 ≤ (n : ℝ) * μ.real s := mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg
      positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg ε) hden1 (by linarith)

private lemma bernoulli_hoeffding_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {s : Set ℝ} (hs : MeasurableSet s) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ i ∈ Finset.range n,
        (s.indicator (1 : ℝ → ℝ) (X i ω) - μ.real s)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (n : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ s.indicator (1 : ℝ → ℝ) x - μ.real s
  have hg_meas : Measurable g := (measurable_const.indicator hs).sub measurable_const
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hY_meas (i : ℕ) : AEMeasurable (Y i) P :=
    hg_meas.comp_aemeasurable (hlaw i).aemeasurable
  have hmean (i : ℕ) : P[Y i] = 0 := by
    dsimp only [Y, g]
    rw [integral_sub (integrable_indicator_comp (hlaw i).aemeasurable hs) (integrable_const _),
      integral_indicator_comp (hlaw i) hs, integral_const, probReal_univ, smul_eq_mul, one_mul,
      sub_self]
  have hIcc (i : ℕ) : ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (-μ.real s) (1 - μ.real s) :=
    Eventually.of_forall fun ω ↦ by
      dsimp only [Y, g]
      by_cases hx : X i ω ∈ s
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact ⟨by linarith, le_rfl⟩
      · rw [Set.indicator_of_notMem hx, zero_sub]
        exact ⟨le_rfl, by linarith⟩
  have hsubg (i : ℕ) :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas i) (hIcc i) (hmean i)
  have hc_val : (‖1 - μ.real s - -μ.real s‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_injective
    have h1 : (1 - μ.real s - -μ.real s : ℝ) = 1 := by ring
    simp [h1]
    norm_num
  have hsubg' (i : ℕ) : HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) P := hc_val ▸ hsubg i
  have hneg_indep : iIndepFun (fun i ω ↦ -Y i ω) P :=
    hY_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hneg_subg (i : ℕ) : HasSubgaussianMGF (fun ω ↦ -Y i ω) (1 / 4 : ℝ≥0) P :=
    (hsubg' i).neg
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep (s := Finset.range n)
    (fun i _ ↦ hsubg' i) hε
  have hlo := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hneg_indep (s := Finset.range n)
    (fun i _ ↦ hneg_subg i) hε
  have hsum_c : (∑ _i ∈ Finset.range n, (1 / 4 : ℝ≥0) : ℝ≥0) = (n : ℝ) / 4 := by
    simp [div_eq_mul_inv]
  have hexp_eq : -ε ^ 2 / (2 * ↑(∑ _i ∈ Finset.range n, (1 / 4 : ℝ≥0))) =
      -2 * ε ^ 2 / (n : ℝ) := by
    rw [hsum_c]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
    ring
  rw [hexp_eq] at hup hlo
  have hlo' : P.real {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} ≤ Real.exp (-2 * ε ^ 2 / (n : ℝ)) := by
    have hset : {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} =
        {ω | ε ≤ ∑ i ∈ Finset.range n, -Y i ω} := by
      ext ω; simp [Finset.sum_neg_distrib]
    rwa [hset]
  calc P.real {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|}
      ≤ P.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} +
          P.real {ω | ε ≤ -∑ i ∈ Finset.range n, Y i ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ Real.exp (-2 * ε ^ 2 / (n : ℝ)) + Real.exp (-2 * ε ^ 2 / (n : ℝ)) :=
        add_le_add hup hlo'
    _ = 2 * Real.exp (-2 * ε ^ 2 / (n : ℝ)) := by ring

/-- Second-order Taylor and first-order Lipschitz bounds for `cdf μ` around `ξ ∈ (a, b)`. -/
theorem taylor_cdf_bound {μ : Measure ℝ} {a b ξ M₁ M₂ : ℝ} {f f' : ℝ → ℝ}
    (hξ : ξ ∈ Set.Ioo a b)
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (cdf μ) (f x) x)
    (hfderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hM₁ : ∀ x ∈ Set.Ioo a b, |f x| ≤ M₁)
    (hM₂ : ∀ x ∈ Set.Ioo a b, |f' x| ≤ M₂)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    |cdf μ x - cdf μ ξ - f ξ * (x - ξ)| ≤ M₂ * (x - ξ) ^ 2 ∧
      |cdf μ x - cdf μ ξ| ≤ M₁ * |x - ξ| := by
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (f' ξ)).trans (hM₂ ξ hξ)
  have hfl : ∀ y ∈ Set.Ioo a b, |f y - f ξ| ≤ M₂ * |y - ξ| := fun y hy ↦ by
    rcases lt_trichotomy ξ y with hlt | rfl | hgt
    · have hsub : Set.Icc ξ y ⊆ Set.Ioo a b := fun z hz ↦ ⟨hξ.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
      have hcont : ContinuousOn f (Set.Icc ξ y) :=
        fun z hz ↦ (hfderiv z (hsub hz)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
        (fun z hz ↦ hfderiv z (hsub (Set.Ioo_subset_Icc_self hz)))
      have hdiff : f y - f ξ = f' c * (y - ξ) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM₂ c (hsub (Set.Ioo_subset_Icc_self hc))) (abs_nonneg _)
    · simp
    · have hsub : Set.Icc y ξ ⊆ Set.Ioo a b := fun z hz ↦ ⟨hy.1.trans_le hz.1, hz.2.trans_lt hξ.2⟩
      have hcont : ContinuousOn f (Set.Icc y ξ) :=
        fun z hz ↦ (hfderiv z (hsub hz)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont
        (fun z hz ↦ hfderiv z (hsub (Set.Ioo_subset_Icc_self hz)))
      have hdiff : f y - f ξ = f' c * (y - ξ) := by
        have : f ξ - f y = f' c * (ξ - y) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        linarith
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM₂ c (hsub (Set.Ioo_subset_Icc_self hc))) (abs_nonneg _)
  rcases lt_trichotomy ξ x with hlt | rfl | hgt
  · have hsub : Set.Icc ξ x ⊆ Set.Ioo a b := fun z hz ↦ ⟨hξ.1.trans_le hz.1, hz.2.trans_lt hx.2⟩
    have hcont : ContinuousOn (cdf μ) (Set.Icc ξ x) :=
      fun z hz ↦ (hderiv z (hsub hz)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cdf μ) f hlt hcont
      (fun z hz ↦ hderiv z (hsub (Set.Ioo_subset_Icc_self hz)))
    have hdiff : cdf μ x - cdf μ ξ = f c * (x - ξ) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hc_mem : c ∈ Set.Ioo a b := hsub (Set.Ioo_subset_Icc_self hc)
    have hcx : |c - ξ| ≤ |x - ξ| := by
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hlt)]
      linarith [hc.2]
    refine ⟨?_, ?_⟩
    · rw [hdiff, ← sub_mul, abs_mul]
      calc |f c - f ξ| * |x - ξ|
          ≤ (M₂ * |c - ξ|) * |x - ξ| := mul_le_mul_of_nonneg_right (hfl c hc_mem) (abs_nonneg _)
        _ ≤ (M₂ * |x - ξ|) * |x - ξ| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx hM₂_nn) (abs_nonneg _)
        _ = M₂ * (x - ξ) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM₁ c hc_mem) (abs_nonneg _)
  · simp
  · have hsub : Set.Icc x ξ ⊆ Set.Ioo a b := fun z hz ↦ ⟨hx.1.trans_le hz.1, hz.2.trans_lt hξ.2⟩
    have hcont : ContinuousOn (cdf μ) (Set.Icc x ξ) :=
      fun z hz ↦ (hderiv z (hsub hz)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cdf μ) f hgt hcont
      (fun z hz ↦ hderiv z (hsub (Set.Ioo_subset_Icc_self hz)))
    have hdiff : cdf μ x - cdf μ ξ = f c * (x - ξ) := by
      have : cdf μ ξ - cdf μ x = f c * (ξ - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      linarith
    have hc_mem : c ∈ Set.Ioo a b := hsub (Set.Ioo_subset_Icc_self hc)
    have hcx : |c - ξ| ≤ |x - ξ| := by
      rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hgt)]
      linarith [hc.1]
    refine ⟨?_, ?_⟩
    · rw [hdiff, ← sub_mul, abs_mul]
      calc |f c - f ξ| * |x - ξ|
          ≤ (M₂ * |c - ξ|) * |x - ξ| := mul_le_mul_of_nonneg_right (hfl c hc_mem) (abs_nonneg _)
        _ ≤ (M₂ * |x - ξ|) * |x - ξ| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx hM₂_nn) (abs_nonneg _)
        _ = M₂ * (x - ξ) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM₁ c hc_mem) (abs_nonneg _)

private lemma exists_closed_subinterval_pos_deriv {μ : Measure ℝ} {a b ξ : ℝ} {f : ℝ → ℝ}
    (hξ : ξ ∈ Set.Ioo a b) (hcont : ContinuousOn f (Set.Ioo a b))
    (hfpos : ∀ x ∈ Set.Ioo a b, 0 < f x) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (cdf μ) (f x) x) :
    ∃ δ > 0, Set.Icc (ξ - δ) (ξ + δ) ⊆ Set.Ioo a b ∧
      ∃ m > 0, ∀ x ∈ Set.Icc (ξ - δ) (ξ + δ), m ≤ f x ∧
        |cdf μ x - cdf μ ξ| ≥ m * |x - ξ| := by
  have hfξ_pos : 0 < f ξ := hfpos ξ hξ
  have hcontAt : ContinuousAt f ξ := hcont.continuousAt (Ioo_mem_nhds hξ.1 hξ.2)
  have hdist_pos : 0 < min (ξ - a) (b - ξ) := lt_min (sub_pos.mpr hξ.1) (sub_pos.mpr hξ.2)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcontAt (f ξ / 2) (half_pos hfξ_pos)
  let δ : ℝ := min (min (ξ - a) (b - ξ) / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hdist_pos) (half_pos hr_pos)
  have hδ_ab : Set.Icc (ξ - δ) (ξ + δ) ⊆ Set.Ioo a b := fun x hx ↦ by
    have h1 : δ ≤ (ξ - a) / 2 :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 : δ ≤ (b - ξ) / 2 :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    exact ⟨by linarith [hx.1, hξ.1], by linarith [hx.2, hξ.2]⟩
  refine ⟨δ, hδ_pos, hδ_ab, f ξ / 2, half_pos hfξ_pos, fun x hx ↦ ?_⟩
  have hge_f : ∀ y ∈ Set.Icc (ξ - δ) (ξ + δ), f ξ / 2 ≤ f y := fun y hy ↦ by
    have habs : |y - ξ| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdist : dist y ξ < r := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt habs (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos))
    have hfy := hr hdist
    rw [Real.dist_eq] at hfy
    linarith [(abs_lt.mp hfy).1]
  refine ⟨hge_f x hx, ?_⟩
  rcases lt_trichotomy ξ x with hlt | rfl | hgt
  · have hsub : Set.Icc ξ x ⊆ Set.Icc (ξ - δ) (ξ + δ) :=
      fun z hz ↦ ⟨by linarith [hz.1, hδ_pos], hz.2.trans hx.2⟩
    have hc : ContinuousOn (cdf μ) (Set.Icc ξ x) :=
      fun z hz ↦ (hderiv z (hδ_ab (hsub hz))).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope (cdf μ) f hlt hc
      (fun z hz ↦ hderiv z (hδ_ab (hsub (Set.Ioo_subset_Icc_self hz))))
    have hdiff : cdf μ x - cdf μ ξ = f c * (x - ξ) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hfc : f ξ / 2 ≤ f c := hge_f c (hsub (Set.Ioo_subset_Icc_self hc_mem))
    have hpos : 0 < x - ξ := sub_pos.mpr hlt
    rw [hdiff, abs_of_pos (mul_pos (lt_of_lt_of_le (half_pos hfξ_pos) hfc) hpos),
      abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right hfc hpos.le
  · simp
  · have hsub : Set.Icc x ξ ⊆ Set.Icc (ξ - δ) (ξ + δ) :=
      fun z hz ↦ ⟨hx.1.trans hz.1, by linarith [hz.2, hδ_pos]⟩
    have hc : ContinuousOn (cdf μ) (Set.Icc x ξ) :=
      fun z hz ↦ (hderiv z (hδ_ab (hsub hz))).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope (cdf μ) f hgt hc
      (fun z hz ↦ hderiv z (hδ_ab (hsub (Set.Ioo_subset_Icc_self hz))))
    have hdiff : cdf μ ξ - cdf μ x = f c * (ξ - x) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    have hfc : f ξ / 2 ≤ f c := hge_f c (hsub (Set.Ioo_subset_Icc_self hc_mem))
    have hpos : 0 < ξ - x := sub_pos.mpr hgt
    rw [abs_sub_comm, hdiff, abs_of_pos (mul_pos (lt_of_lt_of_le (half_pos hfξ_pos) hfc) hpos),
      abs_sub_comm, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right hfc hpos.le

/-- `√(log n / n) → 0` as `n → ∞`. -/
theorem tendsto_sqrt_log_div_zero :
    Tendsto (fun n : ℕ ↦ √(Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (zero_lt_one : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine (h1.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp [Real.rpow_one]
  exact ((Real.continuous_sqrt.tendsto 0).comp h2).trans (by simp)

private lemma summable_exp_neg_two_log_nat :
    Summable (fun n : ℕ ↦ Real.exp (-2 * Real.log (n : ℝ))) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) ?_ (hbase.add
    (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0)
      fun n hn ↦ ite_eq_right (Finset.notMem_singleton.mp hn)))
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have heq : Real.exp (-2 * Real.log (n : ℝ)) = ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) * Real.log (n : ℝ) = -((2 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
    rw [heq, ite_eq_right hn, add_zero]

/-- First Borel–Cantelli specialization for events whose probabilities eventually decay at rate
`C * exp (-2 * log n)`. -/
theorem measure_of_eventually_le_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ n : ℕ in atTop, P.real (E n) ≤ C * Real.exp (-2 * Real.log (n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  refine ae_eventually_notMem ?_
  have hsum_real : Summable (fun n : ℕ ↦ P.real (E n)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (f := fun n ↦
        (if n < N then (1 : ℝ) else 0) + C * Real.exp (-2 * Real.log (n : ℝ))) ?_ ?_
    · intro n
      by_cases hlt : n < N
      · rw [ite_eq_left hlt]
        have hpos : 0 ≤ C * Real.exp (-2 * Real.log (n : ℝ)) :=
          mul_nonneg hC (Real.exp_pos _).le
        linarith [measureReal_le_one (μ := P) (s := E n)]
      · rw [ite_eq_right hlt, zero_add]
        exact hN n (not_lt.mp hlt)
    · exact (summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦
        ite_eq_right (by simpa [Finset.mem_range] using hn)).add
        (summable_exp_neg_two_log_nat.mul_left C)
  have hEq : (fun n : ℕ ↦ P (E n)) = fun n ↦ ENNReal.ofReal (P.real (E n)) := by
    ext n
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P (E n))]
  rw [hEq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
  exact ENNReal.ofReal_ne_top

/-- Step 1 of Bahadur's (1966) proof: almost surely, eventually
`|sampleQuantile X p n ω - μ.quantile p| ≤ (2 / m) * √(log n / n)`. -/
theorem bahadur_step1_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hreg : IsSmoothAtQuantile μ p) :
    ∃ a b δ m : ℝ, a < μ.quantile p ∧ μ.quantile p < b ∧ 0 < δ ∧ 0 < m ∧
      Set.Icc (μ.quantile p - δ) (μ.quantile p + δ) ⊆ Set.Ioo a b ∧
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        |sampleQuantile X p n ω - μ.quantile p| ≤ (2 / m) * √(Real.log (n : ℝ) / (n : ℝ)) := by
  rcases hreg with ⟨hp, a, b, ha, hb, f, _, hderiv, hcont, hfpos, _⟩
  set ξ := μ.quantile p
  have hcdf_ξ : cdf μ ξ = p :=
    Measure.cdf_quantile' μ hp.1 hp.2 (IsSmoothAtQuantile.measure_singleton_eq_zero hderiv ⟨ha, hb⟩)
  obtain ⟨δ, hδ_pos, hδ_ab, m, hm_pos, hm_bound⟩ :=
    exists_closed_subinterval_pos_deriv ⟨ha, hb⟩ hcont hfpos hderiv
  refine ⟨a, b, δ, m, ha, hb, hδ_pos, hm_pos, hδ_ab, ?_⟩
  let a_n (n : ℕ) : ℝ := (2 / m) * √(Real.log (n : ℝ) / (n : ℝ))
  have ha_tendsto : Tendsto a_n atTop (𝓝 0) := by
    simpa [a_n] using tendsto_sqrt_log_div_zero.const_mul (2 / m)
  have hsqrt_log_top : Tendsto (fun n : ℕ ↦ √((n : ℝ) * Real.log (n : ℝ))) atTop atTop := by
    have hlog1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans h3)
    refine Real.tendsto_sqrt_atTop.comp ?_
    refine tendsto_atTop_mono' atTop (hlog1.mono fun n hn ↦ ?_) tendsto_natCast_atTop_atTop
    exact le_mul_of_one_le_right (Nat.cast_nonneg n) hn
  have hbound : ∀ᶠ n : ℕ in atTop,
      P.real {ω | a_n n < |sampleQuantile X p n ω - ξ|} ≤
        4 * Real.exp (-2 * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 3,
      ha_tendsto.eventually (gt_mem_nhds hδ_pos),
      hsqrt_log_top.eventually (eventually_gt_atTop (1 : ℝ))] with n hn3 ha_lt hbig
    have hn_pos : 0 < n := by omega
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have ha_nn : 0 ≤ a_n n := by dsimp only [a_n]; positivity
    have hsub : {ω | a_n n < |sampleQuantile X p n ω - ξ|} ⊆
        {ω | ξ + a_n n < sampleQuantile X p n ω} ∪
        {ω | sampleQuantile X p n ω < ξ - a_n n} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rcases lt_abs.mp hω with h1 | h2
      · left; linarith
      · right; linarith
    have hle_sum : P.real {ω | a_n n < |sampleQuantile X p n ω - ξ|} ≤
        P.real {ω | ξ + a_n n < sampleQuantile X p n ω} +
        P.real {ω | sampleQuantile X p n ω < ξ - a_n n} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hidx := sampleQuantileIdx_approx hn_pos hp
    have hε_eq : (n : ℝ) * (m * a_n n) = 2 * √((n : ℝ) * Real.log (n : ℝ)) := by
      dsimp only [a_n]
      rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hnR_pos.le]
      field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hnR_pos).ne']
      nlinarith [Real.sq_sqrt hnR_pos.le]
    have hhalf_ge : √((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * (m * a_n n) - 1 := by linarith
    have hε_nn : 0 ≤ √((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have hexp_eq : -2 * (√((n : ℝ) * Real.log (n : ℝ))) ^ 2 / (n : ℝ) =
        -2 * Real.log (n : ℝ) := by
      rw [Real.sq_sqrt (mul_nonneg hnR_pos.le hlog_pos.le)]
      field_simp [hnR_pos.ne']
    have hup : P.real {ω | ξ + a_n n < sampleQuantile X p n ω} ≤
        2 * Real.exp (-2 * Real.log (n : ℝ)) := by
      have hmem : ξ + a_n n ∈ Set.Icc (ξ - δ) (ξ + δ) := ⟨by linarith, by linarith⟩
      have hcdf_inc : m * a_n n ≤ cdf μ (ξ + a_n n) - p := by
        have h1 := (hm_bound (ξ + a_n n) hmem).2
        have hmono : p ≤ cdf μ (ξ + a_n n) := hcdf_ξ ▸ monotone_cdf μ (by linarith)
        rw [hcdf_ξ, abs_of_nonneg (sub_nonneg.mpr hmono),
          show (ξ + a_n n) - ξ = a_n n by ring, abs_of_nonneg ha_nn] at h1
        exact h1
      have hμ_Ioi : μ.real (Set.Ioi (ξ + a_n n)) = 1 - cdf μ (ξ + a_n n) := by
        rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
      have hsub1 : {ω | ξ + a_n n < sampleQuantile X p n ω} ⊆
          {ω | √((n : ℝ) * Real.log (n : ℝ)) ≤
            |∑ i ∈ Finset.range n, ((Set.Ioi (ξ + a_n n)).indicator (1 : ℝ → ℝ) (X i ω) -
              μ.real (Set.Ioi (ξ + a_n n)))|} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hgt : (n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1) <
            upperExceedCount X (ξ + a_n n) n ω :=
          lt_of_not_ge ((sampleQuantile_le_iff_upperExceedCount X hn_pos hp _ ω).not.mp
            (not_le.mpr hω))
        have hsum_eq : ∑ i ∈ Finset.range n,
            ((Set.Ioi (ξ + a_n n)).indicator (1 : ℝ → ℝ) (X i ω) -
              μ.real (Set.Ioi (ξ + a_n n))) =
            upperExceedCount X (ξ + a_n n) n ω - (n : ℝ) * (1 - cdf μ (ξ + a_n n)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hμ_Ioi]
          rfl
        rw [hsum_eq]
        have hidx_lo : (n : ℝ) * (1 - p) - 1 ≤ (n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1) := by
          linarith [(abs_le.mp hidx).1]
        have hdiff_ge : √((n : ℝ) * Real.log (n : ℝ)) ≤
            upperExceedCount X (ξ + a_n n) n ω - (n : ℝ) * (1 - cdf μ (ξ + a_n n)) := by
          nlinarith
        exact hdiff_ge.trans (le_abs_self _)
      calc P.real {ω | ξ + a_n n < sampleQuantile X p n ω}
          ≤ P.real {ω | √((n : ℝ) * Real.log (n : ℝ)) ≤
              |∑ i ∈ Finset.range n, ((Set.Ioi (ξ + a_n n)).indicator (1 : ℝ → ℝ) (X i ω) -
                μ.real (Set.Ioi (ξ + a_n n)))|} := measureReal_mono hsub1
        _ ≤ 2 * Real.exp (-2 * (√((n : ℝ) * Real.log (n : ℝ))) ^ 2 / (n : ℝ)) :=
            bernoulli_hoeffding_tail hindep hlaw measurableSet_Ioi hn_pos hε_nn
        _ = 2 * Real.exp (-2 * Real.log (n : ℝ)) := by rw [hexp_eq]
    have hlo : P.real {ω | sampleQuantile X p n ω < ξ - a_n n} ≤
        2 * Real.exp (-2 * Real.log (n : ℝ)) := by
      have hmem : ξ - a_n n ∈ Set.Icc (ξ - δ) (ξ + δ) := ⟨by linarith, by linarith⟩
      have hcdf_dec : m * a_n n ≤ p - cdf μ (ξ - a_n n) := by
        have h1 := (hm_bound (ξ - a_n n) hmem).2
        have hmono : cdf μ (ξ - a_n n) ≤ p := hcdf_ξ ▸ monotone_cdf μ (by linarith)
        rw [hcdf_ξ, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono),
          show (ξ - a_n n) - ξ = -a_n n by ring, abs_neg, abs_of_nonneg ha_nn] at h1
        exact h1
      have hμ_Ioi : μ.real (Set.Ioi (ξ - a_n n)) = 1 - cdf μ (ξ - a_n n) := by
        rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
      have hsub2 : {ω | sampleQuantile X p n ω < ξ - a_n n} ⊆
          {ω | √((n : ℝ) * Real.log (n : ℝ)) ≤
            |∑ i ∈ Finset.range n, ((Set.Ioi (ξ - a_n n)).indicator (1 : ℝ → ℝ) (X i ω) -
              μ.real (Set.Ioi (ξ - a_n n)))|} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hle_cnt : upperExceedCount X (ξ - a_n n) n ω ≤
            (n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1) :=
          (sampleQuantile_le_iff_upperExceedCount X hn_pos hp _ ω).mp hω.le
        have hsum_eq : ∑ i ∈ Finset.range n,
            ((Set.Ioi (ξ - a_n n)).indicator (1 : ℝ → ℝ) (X i ω) -
              μ.real (Set.Ioi (ξ - a_n n))) =
            upperExceedCount X (ξ - a_n n) n ω - (n : ℝ) * (1 - cdf μ (ξ - a_n n)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hμ_Ioi]
          rfl
        rw [hsum_eq]
        have hidx_hi : (n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1) ≤ (n : ℝ) * (1 - p) + 1 := by
          linarith [(abs_le.mp hidx).2]
        have hdiff_ge : √((n : ℝ) * Real.log (n : ℝ)) ≤
            -(upperExceedCount X (ξ - a_n n) n ω - (n : ℝ) * (1 - cdf μ (ξ - a_n n))) := by
          nlinarith
        exact hdiff_ge.trans (neg_le_abs _)
      calc P.real {ω | sampleQuantile X p n ω < ξ - a_n n}
          ≤ P.real {ω | √((n : ℝ) * Real.log (n : ℝ)) ≤
              |∑ i ∈ Finset.range n, ((Set.Ioi (ξ - a_n n)).indicator (1 : ℝ → ℝ) (X i ω) -
                μ.real (Set.Ioi (ξ - a_n n)))|} := measureReal_mono hsub2
        _ ≤ 2 * Real.exp (-2 * (√((n : ℝ) * Real.log (n : ℝ))) ^ 2 / (n : ℝ)) :=
            bernoulli_hoeffding_tail hindep hlaw measurableSet_Ioi hn_pos hε_nn
        _ = 2 * Real.exp (-2 * Real.log (n : ℝ)) := by rw [hexp_eq]
    linarith
  have hae := measure_of_eventually_le_summable (by norm_num : (0 : ℝ) ≤ 4) hbound
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with n hn
  exact not_lt.mp hn

end ProbabilityTheory
