module

public import PaperLib.Probability.OptimalStopping.ProphetCascade
public import PaperLib.Probability.OptimalStopping.SnellProphet.ExtremalStoppingRules
public import PaperLib.Statistics.Sequential.WaldExponential
public import PaperLib.Statistics.Sequential.WaldIdentity
public import PaperLib.Statistics.Sequential.WaldMoment
public import TauCeti.Probability.Quantile

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Cdf
import TauCeti.Probability.Process.StoppedValue

/-!
# Krengel–Sucheston–Garling Prophet Inequality and Wald's Stopped-Sum Identities

This module develops two foundational pillars of discrete-time optimal stopping and sequential
analysis:

1. **Krengel–Sucheston–Garling `1 / 2`-Prophet Inequality and Tightness**:
   For an arbitrary finite sequence `X 0, …, X (n - 1)` (`n ≥ 1`) of independent, nonnegative,
   integrable random variables (not necessarily identically distributed):
   - **General balanced-revenue threshold decomposition
     (`prophet_general_threshold_bound`, `prophet_general_strict_threshold_bound`)**: for every
     threshold `t : ℝ`, stopping at the weak exceedance rule `firstExceedanceTime X n (fun _ ↦ t)`
     (resp. strict exceedance rule `strictExceedanceTime X n (fun _ ↦ t)`) achieves at least
     `t * μ.real {ω | t ≤ finMax X n ω} +`
     `μ.real {ω | finMax X n ω < t} * ∫ ω, max (finMax X n ω - t) 0 ∂μ`
     (resp. with `{ω | t < finMax X n ω}` and `{ω | finMax X n ω ≤ t}`).
   - **Samuel-Cahn mean-threshold `1 / 2` bound (`prophet_threshold_half_bound`)**: for the
     constant threshold `t = prophetMeanThreshold μ X n = (1 / 2) * ∫ ω, finMax X n ω ∂μ`,
     stopping at `firstExceedanceTime X n (fun _ ↦ t)` (and hence also at
     `minimalOptStopping X (iidNaturalFiltration X) μ (n - 1) 0` and the Snell envelope
     `snellEnvelope X (iidNaturalFiltration X) μ (n - 1) 0`) achieves expected reward at least
     `(1 / 2) * ∫ ω, finMax X n ω ∂μ`.
   - **Samuel-Cahn median-threshold `1 / 2` bound (`prophet_median_half_bound`,
     `prophet_median_half_bound_of_atomless`)**: for the median threshold
     `m = prophetMedianThreshold μ X n = (μ.map (finMax X n)).quantile (1 / 2)`, at least one of
     the weak exceedance rule `firstExceedanceTime X n (fun _ ↦ m)` and the strict exceedance
     rule `strictExceedanceTime X n (fun _ ↦ m)` (and in particular the Snell envelope
     `snellEnvelope` and `minimalOptStopping`, and both rules whenever `μ.map (finMax X n) {m} = 0`)
     achieves expected reward at least `(1 / 2) * ∫ ω, finMax X n ω ∂μ`.
   - **Tightness / Sharpness (`prophet_half_sharp_witness`)**: for every `ε > 0`, there exist a
     finite probability space `Bool`, natural filtration, and `2` independent nonnegative
     integrable random variables `X 0, X 1` with `0 < ∫ ω, finMax X 2 ω ∂μ` such that every
     admissible stopping time `τ` (as well as the Snell envelope at date `0`) satisfies
     `∫ ω, stoppedValue X τ ω ∂μ < (1 / 2 + ε) * ∫ ω, finMax X 2 ω ∂μ`.

2. **Wald's Stopped-Sum Identities**:
   Connecting stopped cumulative partial sums `stoppedPartialSum X τ` and stopped index
   expectations `∫ ω, ((τ ω).untopD 0 : ℝ) ∂μ` with `WaldIdentity`, `WaldMoment`, and
   `WaldExponential`:
   - **Wald's First Identity (`wald_first_identity_stoppedSum`,
     `wald_first_identity_stoppedSum_of_le`)**: for both bounded stopping times `τ ≤ N` (under
     adapted increments with `μ[X k | ℱ k] =ᵐ[μ] fun _ ↦ m`) and unbounded integrable stopping
     times `Integrable (fun ω ↦ ((τ ω).untopD 0 : ℝ)) μ` (under `prefixFiltration`
     i.i.d. `L¹` increments),
     `∫ ω, stoppedPartialSum X τ ω ∂μ = (∫ ω, ((τ ω).untopD 0 : ℝ) ∂μ) * m`.
   - **Wald's Second Identity (`wald_second_variance_identity`,
     `wald_second_variance_identity_of_le`)**: for both bounded stopping times `τ ≤ N` (under
     adapted `L²` increments with conditional mean `m` and conditional variance `σSq`) and
     unbounded integrable stopping times `Integrable (fun ω ↦ ((τ ω).untopD 0 : ℝ)) μ` (under
     step-independent or `prefixFiltration` i.i.d. `L²` increments),
     `∫ ω, (stoppedPartialSum X τ ω - ((τ ω).untopD 0 : ℝ) * m) ^ 2 ∂μ =`
     `(∫ ω, ((τ ω).untopD 0 : ℝ) ∂μ) * σSq`.
   - **Wald's Exponential Martingale Identity (`wald_exponential_martingale_identity`,
     `wald_exponential_martingale_identity_of_le`)**: for bounded stopping times `τ ≤ N` and
     unbounded stopping times under the tilt/upper-bound guard,
     `∫ ω, Real.exp (θ * stoppedPartialSum X τ ω - ((τ ω).untopD 0 : ℝ) * cgf (X 0) μ θ) ∂μ = 1`.
   - **Non-degenerate witness (`exists_nondegenerate_prophet_and_wald_witness`)**.

## Main declarations

* `ProbabilityTheory.SnellProphet.strictExceedanceTime`: earliest `k < n - 1` with `t k < X k ω`,
  defaulting to `n - 1`.
* `ProbabilityTheory.SnellProphet.prophetMeanThreshold`: `(1 / 2) * ∫ ω, finMax X n ω ∂μ`.
* `ProbabilityTheory.SnellProphet.prophetMedianThreshold`: `(μ.map (finMax X n)).quantile (1 / 2)`.
* `ProbabilityTheory.SnellProphet.prophet_general_threshold_bound`,
  `ProbabilityTheory.SnellProphet.prophet_general_strict_threshold_bound`: general balanced-revenue
  threshold lower bounds for weak and strict first-exceedance stopping rules.
* `ProbabilityTheory.SnellProphet.prophet_threshold_half_bound`: Krengel–Sucheston–Garling `1 / 2`
  prophet inequality via the mean-half threshold.
* `ProbabilityTheory.SnellProphet.prophet_median_half_bound`,
  `ProbabilityTheory.SnellProphet.prophet_median_half_bound_of_atomless`: Krengel–Sucheston–Garling
  `1 / 2` prophet inequality via the median threshold.
* `ProbabilityTheory.SnellProphet.prophet_half_sharp_witness`: sharpness (`< 1 / 2 + ε`) on an
  explicit two-step independent instance for every `ε > 0`.
* `ProbabilityTheory.SnellProphet.stoppedPartialSum`: stopped cumulative partial sum
  `stoppedValue (partialSumProcess X) τ`.
* `ProbabilityTheory.SnellProphet.wald_first_identity_stoppedSum`,
  `ProbabilityTheory.SnellProphet.wald_first_identity_stoppedSum_of_le`: Wald's first identity.
* `ProbabilityTheory.SnellProphet.wald_second_variance_identity`,
  `ProbabilityTheory.SnellProphet.wald_second_variance_identity_of_le`: Wald's second identity.
* `ProbabilityTheory.SnellProphet.wald_exponential_martingale_identity`,
  `ProbabilityTheory.SnellProphet.wald_exponential_martingale_identity_of_le`: Wald's fundamental
  exponential martingale identity.
* `ProbabilityTheory.SnellProphet.exists_nondegenerate_prophet_and_wald_witness`: joint non-vacuity
  witness.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory.SnellProphet

/-! ### Strict-Exceedance Stopping Time and General Threshold Decomposition -/

section ThresholdStoppingRules

variable {Ω : Type*}

/-- Earliest pre-horizon date `k < n - 1` with strict exceedance `t k < X k ω`, defaulting to
`n - 1` otherwise. -/
noncomputable def strictExceedanceTime (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℕ → ℝ) (ω : Ω) :
    WithTop ℕ := by
  classical
  exact if h : ∃ k < n - 1, t k < X k ω then (Nat.find h : WithTop ℕ) else ((n - 1 : ℕ) : WithTop ℕ)

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.strictExceedanceTime`. -/
theorem strictExceedanceTime_def (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℕ → ℝ) (ω : Ω) :
    strictExceedanceTime X n t ω = by
      classical
      exact if h : ∃ k < n - 1, t k < X k ω then (Nat.find h : WithTop ℕ)
        else ((n - 1 : ℕ) : WithTop ℕ) := by
  simp only [strictExceedanceTime]

/-- `strictExceedanceTime X n t` is pointwise nonnegative (`0 ≤ τ ω`). -/
theorem zero_le_strictExceedanceTime (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℕ → ℝ) (ω : Ω) :
    (0 : WithTop ℕ) ≤ strictExceedanceTime X n t ω := by
  classical
  rw [strictExceedanceTime_def]
  split_ifs <;> exact WithTop.coe_le_coe.mpr (Nat.zero_le _)

/-- `strictExceedanceTime X n t` is pointwise bounded above by `n - 1`. -/
theorem strictExceedanceTime_le (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℕ → ℝ) (ω : Ω) :
    strictExceedanceTime X n t ω ≤ ((n - 1 : ℕ) : WithTop ℕ) := by
  classical
  rw [strictExceedanceTime_def]
  split_ifs with h
  · exact WithTop.coe_le_coe.mpr (Nat.find_spec h).1.le
  · exact le_rfl

/-- At horizon `n = 1`, `strictExceedanceTime X 1 t` vanishes identically. -/
@[simp, grind =]
theorem strictExceedanceTime_one (X : ℕ → Ω → ℝ) (t : ℕ → ℝ) (ω : Ω) :
    strictExceedanceTime X 1 t ω = 0 := by
  simpa using le_antisymm (strictExceedanceTime_le X 1 t ω) (zero_le_strictExceedanceTime X 1 t ω)

/-- Sublevel characterization of `strictExceedanceTime` at any pre-horizon date `m < n - 1`. -/
theorem strictExceedanceTime_le_iff {X : ℕ → Ω → ℝ} {n m : ℕ} {t : ℕ → ℝ} (hm : m < n - 1)
    {ω : Ω} : strictExceedanceTime X n t ω ≤ (m : WithTop ℕ) ↔ ∃ k ≤ m, t k < X k ω := by
  classical
  rw [strictExceedanceTime_def]
  split_ifs with h
  · rw [Nat.cast_le, Nat.find_le_iff]
    exact ⟨fun ⟨k, hkm, _, hgt⟩ ↦ ⟨k, hkm, hgt⟩,
      fun ⟨k, hkm, hgt⟩ ↦ ⟨k, hkm, Nat.lt_of_le_of_lt hkm hm, hgt⟩⟩
  · exact ⟨fun hle ↦ absurd (Nat.cast_le.mp hle) (not_le_of_gt hm),
      fun ⟨k, hkm, hgt⟩ ↦ absurd ⟨k, Nat.lt_of_le_of_lt hkm hm, hgt⟩ h⟩

/-- `strictExceedanceTime X n t` is a stopping time for `iidNaturalFiltration X`. -/
theorem isStoppingTime_strictExceedanceTime [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ j < n - 1, Measurable (X j)) (t : ℕ → ℝ) :
    IsStoppingTime (iidNaturalFiltration X) (strictExceedanceTime X n t) := by
  intro m
  rcases lt_or_ge m (n - 1) with hm | hm
  · have heq : {ω : Ω | strictExceedanceTime X n t ω ≤ (m : WithTop ℕ)} =
        ⋃ k ∈ Finset.Iic m, {ω : Ω | t k < X k ω} := by
      ext ω; simp [strictExceedanceTime_le_iff hm]
    change MeasurableSet[iidNaturalFiltration X m]
      {ω : Ω | strictExceedanceTime X n t ω ≤ (m : WithTop ℕ)}
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
    have hkm : k ≤ m := Finset.mem_Iic.mp hk
    exact (measurable_iidNaturalFiltration_of_le hkm (hX k (Nat.lt_of_le_of_lt hkm hm)))
      measurableSet_Ioi
  · have huniv : {ω : Ω | strictExceedanceTime X n t ω ≤ (m : WithTop ℕ)} = Set.univ := by
      ext ω; simpa using (strictExceedanceTime_le X n t ω).trans (WithTop.coe_le_coe.mpr hm)
    exact huniv ▸ MeasurableSet.univ

/-- `strictExceedanceTime X n t` is `[0, n - 1]`-admissible for `iidNaturalFiltration X`. -/
theorem isAdmissibleStoppingTime_strictExceedanceTime [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ j < n - 1, Measurable (X j)) (t : ℕ → ℝ) :
    IsAdmissibleStoppingTime (iidNaturalFiltration X) 0 (n - 1) (strictExceedanceTime X n t) :=
  ⟨isStoppingTime_strictExceedanceTime hX t, zero_le_strictExceedanceTime X n t,
    strictExceedanceTime_le X n t⟩

/-- Samuel-Cahn mean-half prophet threshold `(1 / 2) * ∫ ω, finMax X n ω ∂μ`. -/
noncomputable def prophetMeanThreshold [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.prophetMeanThreshold`. -/
theorem prophetMeanThreshold_def [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    prophetMeanThreshold μ X n = (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ := by
  simp only [prophetMeanThreshold]

/-- Samuel-Cahn median prophet threshold `(μ.map (finMax X n)).quantile (1 / 2)`. -/
noncomputable def prophetMedianThreshold [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (n : ℕ) : ℝ :=
  (μ.map (finMax X n)).quantile (1 / 2)

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.prophetMedianThreshold`. -/
theorem prophetMedianThreshold_def [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    prophetMedianThreshold μ X n = (μ.map (finMax X n)).quantile (1 / 2) := by
  simp only [prophetMedianThreshold]

end ThresholdStoppingRules

section BalancedRevenueDecomposition

private lemma ae_forall_nonneg_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} : ∀ n : ℕ, (∀ j < n, ∀ᵐ ω ∂μ, 0 ≤ X j ω) → ∀ᵐ ω ∂μ, ∀ j < n, 0 ≤ X j ω
  | 0, _ => ae_of_all μ fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)
  | m + 1, h => by
    filter_upwards [ae_forall_nonneg_of_ae m (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
      h m (Nat.lt_succ_self m)] with ω h1 h2 j hj
    exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) (fun heq ↦ heq ▸ h2)

private lemma pointwise_weak_threshold_decom {Ω : Type*} {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (t : ℝ) {ω : Ω} (hω : ∀ j < n, 0 ≤ X j ω) :
    {ω' | t ≤ finMax X n ω'}.indicator (fun _ ↦ t) ω +
        ∑ k ∈ Finset.range n,
          {ω' | ∀ j < k, X j ω' < t}.indicator (fun ω' ↦ max (X k ω' - t) 0) ω ≤
      stoppedValue X (firstExceedanceTime X n (fun _ ↦ t)) ω := by
  classical
  have hle_n1 := firstExceedanceTime_le X n (fun _ ↦ t) ω
  lift firstExceedanceTime X n (fun _ ↦ t) ω to ℕ using
    ne_top_of_le_ne_top WithTop.coe_ne_top hle_n1 with m hm
  have hm_lt : m < n := by
    have hm_le : m ≤ n - 1 := WithTop.coe_le_coe.mp (hm.symm ▸ hle_n1)
    omega
  rw [stoppedValue_of_eq hm.symm]
  by_cases hmax : t ≤ finMax X n ω
  · obtain ⟨j₀, hj₀, htj₀⟩ : ∃ j < n, t ≤ X j ω := by
      by_contra! hlt
      have hmax_lt : finMax X n ω < t := by
        obtain ⟨j₁, hj₁, hsup⟩ := (Finset.range n).exists_mem_eq_sup'
          (Finset.nonempty_range_iff.mpr hn.ne') (fun j ↦ X j ω)
        rw [show finMax X n ω = X j₁ ω by simp [finMax_def, hn, hsup]]
        exact hlt j₁ (Finset.mem_range.mp hj₁)
      exact absurd hmax (not_le_of_gt hmax_lt)
    have hex_fin : (Finset.filter (fun k ↦ t ≤ X k ω) (Finset.range n)).Nonempty :=
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀, htj₀⟩⟩
    set k₀ := (Finset.filter (fun k ↦ t ≤ X k ω) (Finset.range n)).min' hex_fin
    have hk₀_mem := Finset.min'_mem _ hex_fin
    have hk₀_lt : k₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
    have htk₀ : t ≤ X k₀ ω := (Finset.mem_filter.mp hk₀_mem).2
    have hlt_prev : ∀ j < k₀, X j ω < t := fun j hj ↦ by
      by_contra! hle
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hj.trans hk₀_lt), hle⟩)) (not_le_of_gt hj)
    have hm_eq : m = k₀ := by
      rcases lt_or_eq_of_le (Nat.le_pred_of_lt hk₀_lt) with hk₀_pred | hk₀_pred
      · have hle_k₀ : firstExceedanceTime X n (fun _ ↦ t) ω ≤ (k₀ : WithTop ℕ) :=
          (firstExceedanceTime_le_iff hk₀_pred).mpr ⟨k₀, le_rfl, htk₀⟩
        have hk₀_le : (k₀ : WithTop ℕ) ≤ firstExceedanceTime X n (fun _ ↦ t) ω := by
          rcases eq_or_lt_of_le hle_k₀ with heq | hlt
          · exact heq.symm.le
          · have hm_lt_k₀ : m < k₀ := WithTop.coe_lt_coe.mp (hm.symm ▸ hlt)
            obtain ⟨j, hjm, htj⟩ := (firstExceedanceTime_le_iff (hm_lt_k₀.trans hk₀_pred)).mp
              (by rw [← hm]; exact le_rfl)
            exact absurd htj (not_le_of_gt (hlt_prev j (lt_of_le_of_lt hjm hm_lt_k₀)))
        exact WithTop.coe_inj.mp (hm.symm ▸ le_antisymm hle_k₀ hk₀_le)
      · have hk₀_eq : k₀ = n - 1 := by omega
        rw [hk₀_eq]
        refine le_antisymm (WithTop.coe_le_coe.mp (hm.symm ▸ hle_n1)) ?_
        by_contra! hm_lt_n1
        obtain ⟨j, hjm, htj⟩ := (firstExceedanceTime_le_iff hm_lt_n1).mp
          (by rw [← hm]; exact le_rfl)
        exact absurd htj (not_le_of_gt (hlt_prev j (hk₀_eq ▸ lt_of_le_of_lt hjm hm_lt_n1)))
    subst hm_eq
    rw [Set.indicator_of_mem hmax]
    have hsum_eq : (∑ k ∈ Finset.range n,
        {ω' | ∀ j < k, X j ω' < t}.indicator (fun ω' ↦ max (X k ω' - t) 0) ω) =
        X k₀ ω - t := by
      rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_range.mpr hk₀_lt)]
      · rw [Set.indicator_of_mem hlt_prev, max_eq_left (sub_nonneg.mpr htk₀)]
      · intro k hk hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Set.indicator_apply]; split_ifs
          · exact max_eq_right (sub_nonpos.mpr (hlt_prev k hlt).le)
          · rfl
        · rw [Set.indicator_of_notMem (fun hmem ↦
            absurd htk₀ (not_le_of_gt ((Set.mem_ofPred_eq.mp hmem) k₀ hgt)))]
    linarith
  · have hlt_all : ∀ j < n, X j ω < t := fun j hj ↦ by
      by_contra! hle
      exact hmax (hle.trans (le_finMax hj ω))
    rw [Set.indicator_of_notMem hmax]
    have hsum_zero : (∑ k ∈ Finset.range n,
        {ω' | ∀ j < k, X j ω' < t}.indicator (fun ω' ↦ max (X k ω' - t) 0) ω) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Set.indicator_apply]; split_ifs
        · exact max_eq_right (sub_nonpos.mpr (hlt_all k (Finset.mem_range.mp hk)).le)
        · rfl
    rw [zero_add, hsum_zero]
    exact hω m hm_lt

private lemma pointwise_strict_threshold_decom {Ω : Type*} {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (t : ℝ) {ω : Ω} (hω : ∀ j < n, 0 ≤ X j ω) :
    {ω' | t < finMax X n ω'}.indicator (fun _ ↦ t) ω +
        ∑ k ∈ Finset.range n,
          {ω' | ∀ j < k, X j ω' ≤ t}.indicator (fun ω' ↦ max (X k ω' - t) 0) ω ≤
      stoppedValue X (strictExceedanceTime X n (fun _ ↦ t)) ω := by
  classical
  have hle_n1 := strictExceedanceTime_le X n (fun _ ↦ t) ω
  lift strictExceedanceTime X n (fun _ ↦ t) ω to ℕ using
    ne_top_of_le_ne_top WithTop.coe_ne_top hle_n1 with m hm
  have hm_lt : m < n := by
    have hm_le : m ≤ n - 1 := WithTop.coe_le_coe.mp (hm.symm ▸ hle_n1)
    omega
  rw [stoppedValue_of_eq hm.symm]
  by_cases hmax : t < finMax X n ω
  · obtain ⟨j₀, hj₀, htj₀⟩ := (lt_finMax_iff hn).mp hmax
    have hex_fin : (Finset.filter (fun k ↦ t < X k ω) (Finset.range n)).Nonempty :=
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀, htj₀⟩⟩
    set k₀ := (Finset.filter (fun k ↦ t < X k ω) (Finset.range n)).min' hex_fin
    have hk₀_mem := Finset.min'_mem _ hex_fin
    have hk₀_lt : k₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
    have htk₀ : t < X k₀ ω := (Finset.mem_filter.mp hk₀_mem).2
    have hle_prev : ∀ j < k₀, X j ω ≤ t := fun j hj ↦ by
      by_contra! hlt
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hj.trans hk₀_lt), hlt⟩)) (not_le_of_gt hj)
    have hm_eq : m = k₀ := by
      rcases lt_or_eq_of_le (Nat.le_pred_of_lt hk₀_lt) with hk₀_pred | hk₀_pred
      · have hle_k₀ : strictExceedanceTime X n (fun _ ↦ t) ω ≤ (k₀ : WithTop ℕ) :=
          (strictExceedanceTime_le_iff hk₀_pred).mpr ⟨k₀, le_rfl, htk₀⟩
        have hk₀_le : (k₀ : WithTop ℕ) ≤ strictExceedanceTime X n (fun _ ↦ t) ω := by
          rcases eq_or_lt_of_le hle_k₀ with heq | hlt
          · exact heq.symm.le
          · have hm_lt_k₀ : m < k₀ := WithTop.coe_lt_coe.mp (hm.symm ▸ hlt)
            obtain ⟨j, hjm, htj⟩ := (strictExceedanceTime_le_iff (hm_lt_k₀.trans hk₀_pred)).mp
              (by rw [← hm]; exact le_rfl)
            exact absurd htj (not_lt_of_ge (hle_prev j (lt_of_le_of_lt hjm hm_lt_k₀)))
        exact WithTop.coe_inj.mp (hm.symm ▸ le_antisymm hle_k₀ hk₀_le)
      · have hk₀_eq : k₀ = n - 1 := by omega
        rw [hk₀_eq]
        refine le_antisymm (WithTop.coe_le_coe.mp (hm.symm ▸ hle_n1)) ?_
        by_contra! hm_lt_n1
        obtain ⟨j, hjm, htj⟩ := (strictExceedanceTime_le_iff hm_lt_n1).mp
          (by rw [← hm]; exact le_rfl)
        exact absurd htj (not_lt_of_ge (hle_prev j (hk₀_eq ▸ lt_of_le_of_lt hjm hm_lt_n1)))
    subst hm_eq
    rw [Set.indicator_of_mem hmax]
    have hsum_eq : (∑ k ∈ Finset.range n,
        {ω' | ∀ j < k, X j ω' ≤ t}.indicator (fun ω' ↦ max (X k ω' - t) 0) ω) =
        X k₀ ω - t := by
      rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_range.mpr hk₀_lt)]
      · rw [Set.indicator_of_mem hle_prev, max_eq_left (sub_nonneg.mpr htk₀.le)]
      · intro k hk hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Set.indicator_apply]; split_ifs
          · exact max_eq_right (sub_nonpos.mpr (hle_prev k hlt))
          · rfl
        · rw [Set.indicator_of_notMem (fun hmem ↦
            absurd htk₀ (not_lt_of_ge ((Set.mem_ofPred_eq.mp hmem) k₀ hgt)))]
    linarith
  · have hle_all : ∀ j < n, X j ω ≤ t := (finMax_le_iff hn).mp (not_lt.mp hmax)
    rw [Set.indicator_of_notMem hmax]
    have hsum_zero : (∑ k ∈ Finset.range n,
        {ω' | ∀ j < k, X j ω' ≤ t}.indicator (fun ω' ↦ max (X k ω' - t) 0) ω) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Set.indicator_apply]; split_ifs
        · exact max_eq_right (sub_nonpos.mpr (hle_all k (Finset.mem_range.mp hk)))
        · rfl
    rw [zero_add, hsum_zero]
    exact hω m hm_lt

private lemma indepFun_prefixPred_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX_meas : ∀ j < n, Measurable (X j))
    (hX_indep : iIndepFun (fun j : Fin n ↦ X j) μ)
    {k : ℕ} (hk : k < n) (p : ℝ → Prop)
    (hp_meas : MeasurableSet {x : ℝ | p x}) :
    IndepFun ({ω | ∀ j < k, p (X j ω)}.indicator (fun _ ↦ (1 : ℝ))) (X k) μ := by
  classical
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  let S : Finset (Fin n) := (Finset.range k).attach.map
    ⟨fun j ↦ ⟨j.1, (Finset.mem_range.mp j.2).trans hk⟩,
      fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
  let T : Finset (Fin n) := {⟨k, hk⟩}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
      not_exists]
    intro j hjk heq; exact absurd (congrArg Fin.val heq) hjk.ne
  have hfin := hX_indep.indepFun_finset S T hST fun i ↦ hX_meas i.1 i.2
  let E : Set (S → ℝ) := {f | ∀ i : S, p (f i)}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ i : S, (fun f : S → ℝ ↦ f i) ⁻¹' {x : ℝ | p x} := by
      ext f; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) hp_meas
  let φ : (S → ℝ) → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  let ψ : (T → ℝ) → ℝ := fun g ↦ g ⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩
  have hφ_meas : Measurable φ := measurable_const.indicator hE_meas
  have hψ_meas : Measurable ψ := measurable_pi_apply _
  have hcomp := hfin.comp hφ_meas hψ_meas
  have hL : (φ ∘ fun ω (i : S) ↦ X i.1 ω) =
      {ω | ∀ j < k, p (X j ω)}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    have hmem : (fun (i : S) ↦ X i.1 ω) ∈ E ↔ ∀ j < k, p (X j ω) := by
      simp only [E, Set.mem_ofPred_eq, Subtype.forall, S, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      refine ⟨fun h j hjk ↦ h ⟨j, hjk.trans hk⟩ ⟨j, hjk, rfl⟩, fun h i ⟨j, hjk, hij⟩ ↦ ?_⟩
      rw [← hij]; exact h j hjk
    dsimp [φ]
    by_cases hω : ∀ j < k, p (X j ω)
    · rw [Set.indicator_of_mem (hmem.mpr hω), Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem (hmem.not.mpr hω), Set.indicator_of_notMem hω]
  have hR : (ψ ∘ fun ω (i : T) ↦ X i.1 ω) = X k := rfl
  rwa [hL, hR] at hcomp

private lemma max_finMax_sub_le_sum {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (ω : Ω) :
    max (finMax X n ω - t) 0 ≤ ∑ k ∈ Finset.range n, max (X k ω - t) 0 := by
  refine max_le ?_ (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  obtain ⟨k₀, hk₀, hmax⟩ := (Finset.range n).exists_mem_eq_sup'
    (Finset.nonempty_range_iff.mpr hn.ne') (fun j ↦ X j ω)
  have hfin : finMax X n ω = X k₀ ω := by simp [finMax_def, hn, hmax]
  rw [hfin]
  exact (le_max_left (X k₀ ω - t) 0).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_right (X j ω - t) 0) hk₀)

private lemma threshold_integral_core {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_nonneg : ∀ j < n, ∀ᵐ ω ∂μ, 0 ≤ X j ω) (hX_int : ∀ j < n, Integrable (X j) μ)
    (hX_indep : iIndepFun (fun j : Fin n ↦ X j) μ)
    (τ : Ω → WithTop ℕ) (hτ_meas : Measurable τ)
    (hτ_le : ∀ ω, τ ω ≤ ((n - 1 : ℕ) : WithTop ℕ))
    (t : ℝ) (p : ℝ → Prop) (hp_meas : MeasurableSet {x : ℝ | p x})
    (A : Set Ω) (hA_meas : MeasurableSet A) (hA_sub : ∀ k < n, A ⊆ {ω | ∀ j < k, p (X j ω)})
    (hpt : ∀ {ω : Ω}, (∀ j < n, 0 ≤ X j ω) →
      Aᶜ.indicator (fun _ ↦ t) ω +
          ∑ k ∈ Finset.range n,
            {ω' | ∀ j < k, p (X j ω')}.indicator (fun ω' ↦ max (X k ω' - t) 0) ω ≤
        stoppedValue X τ ω) :
    t * μ.real Aᶜ + μ.real A * ∫ ω, max (finMax X n ω - t) 0 ∂μ ≤
      ∫ ω, stoppedValue X τ ω ∂μ := by
  classical
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  let X' : ℕ → Ω → ℝ := fun k ω ↦ if k < n then X k ω else 0
  have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ by
    dsimp [X']; split_ifs with h
    · exact hX_meas k h
    · exact measurable_const
  have hX'_int : ∀ k ≤ n - 1, Integrable (X' k) μ := fun k _ ↦ by
    dsimp [X']; split_ifs with h
    · exact hX_int k h
    · exact integrable_zero _ _ _
  have hτ_eq : stoppedValue X τ = stoppedValue X' τ := by
    ext ω
    have hfin := ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω)
    lift τ ω to ℕ using hfin with m hm
    have hm_lt : m < n := by
      have hm_le : m ≤ n - 1 := WithTop.coe_le_coe.mp (hm.symm ▸ hτ_le ω)
      omega
    rw [stoppedValue_of_eq hm.symm, stoppedValue_of_eq hm.symm]
    simp [X', hm_lt]
  have hτ_int : Integrable (stoppedValue X τ) μ := by
    rw [hτ_eq]
    have hsum_int : Integrable
        (fun ω ↦ ∑ k ∈ Finset.Icc 0 (n - 1), {ω' | τ ω' = (k : WithTop ℕ)}.indicator (X' k) ω)
        μ :=
      integrable_finsetSum (Finset.Icc 0 (n - 1)) fun k hk ↦
        (hX'_int k (Finset.mem_Icc.mp hk).2).indicator (hτ_meas (measurableSet_singleton _))
    refine hsum_int.congr (ae_of_all μ fun ω ↦ ?_)
    have hadm : IsAdmissibleStoppingTime (⊤ : Filtration ℕ inferInstance) 0 (n - 1) τ :=
      ⟨fun i ↦ hτ_meas measurableSet_Iic, fun _ ↦ zero_le, hτ_le⟩
    simpa only [Finset.sum_apply] using
      (congrFun (stoppedValue_eq_sum_of_isAdmissibleStoppingTime (X := X') hadm) ω).symm
  let B : ℕ → Set Ω := fun k ↦ {ω | ∀ j < k, p (X j ω)}
  have hB_meas : ∀ k < n, MeasurableSet (B k) := fun k hk ↦ by
    have heq : B k = ⋂ j ∈ Finset.range k, X j ⁻¹' {x : ℝ | p x} := by
      ext ω; simp [B]
    rw [heq]
    exact Finset.measurableSet_biInter (Finset.range k) fun j hj ↦
      hX_meas j ((Finset.mem_range.mp hj).trans hk) hp_meas
  let g : ℕ → Ω → ℝ := fun k ω ↦ (B k).indicator (fun ω' ↦ max (X k ω' - t) 0) ω
  have hg_int : ∀ k < n, Integrable (g k) μ := fun k hk ↦ by
    have hmax_int : Integrable (fun ω ↦ max (X k ω - t) 0) μ :=
      ((hX_int k hk).sub (integrable_const t)).pos_part
    exact hmax_int.indicator (hB_meas k hk)
  have hg_sum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, g k ω) μ :=
    integrable_finsetSum (Finset.range n) fun k hk ↦ hg_int k (Finset.mem_range.mp hk)
  have hsum_int : Integrable (fun ω ↦ Aᶜ.indicator (fun _ ↦ t) ω + ∑ k ∈ Finset.range n, g k ω) μ :=
    ((integrable_const t).indicator hA_meas.compl).add hg_sum_int
  have hmono_int : ∫ ω, (Aᶜ.indicator (fun _ ↦ t) ω + ∑ k ∈ Finset.range n, g k ω) ∂μ ≤
      ∫ ω, stoppedValue X τ ω ∂μ :=
    integral_mono_ae hsum_int hτ_int <| by
      filter_upwards [ae_forall_nonneg_of_ae n hX_nonneg] with ω hω
      exact hpt hω
  rw [integral_add ((integrable_const t).indicator hA_meas.compl) hg_sum_int,
    integral_indicator hA_meas.compl, setIntegral_const, smul_eq_mul, mul_comm,
    integral_finsetSum _ fun k hk ↦ hg_int k (Finset.mem_range.mp hk)] at hmono_int
  have hterm_ge : ∀ k ∈ Finset.range n,
      μ.real A * ∫ ω, max (X k ω - t) 0 ∂μ ≤ ∫ ω, g k ω ∂μ := by
    intro k hk
    have hk_lt := Finset.mem_range.mp hk
    have hind : IndepFun ((B k).indicator (fun _ ↦ (1 : ℝ)))
        (fun ω ↦ max (X k ω - t) 0) μ :=
      (indepFun_prefixPred_of_iIndepFun hX_meas hX_indep hk_lt p hp_meas).comp
        measurable_id (measurable_id.sub_const t |>.max measurable_const)
    have hg_eq : g k = fun ω ↦ (B k).indicator (fun _ ↦ (1 : ℝ)) ω * max (X k ω - t) 0 := by
      ext ω; by_cases hω : ω ∈ B k <;> simp [g, hω]
    have hmul_int : ∫ ω, g k ω ∂μ = μ.real (B k) * ∫ ω, max (X k ω - t) 0 ∂μ := by
      rw [hg_eq, hind.integral_fun_mul_eq_mul_integral
        ((measurable_const.indicator (hB_meas k hk_lt)).aestronglyMeasurable)
        (((hX_meas k hk_lt).sub_const t).max measurable_const).aestronglyMeasurable,
        integral_indicator (hB_meas k hk_lt), setIntegral_const, smul_eq_mul, mul_one]
    rw [hmul_int]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (hA_sub k hk_lt))
      (integral_nonneg fun _ ↦ le_max_right _ _)
  have hsum_terms : μ.real A * ∫ ω, max (finMax X n ω - t) 0 ∂μ ≤
      ∑ k ∈ Finset.range n, ∫ ω, g k ω ∂μ := by
    have hpos_int : ∀ k < n, Integrable (fun ω ↦ max (X k ω - t) 0) μ := fun k hk ↦
      ((hX_int k hk).sub (integrable_const t)).pos_part
    have hmax_pos_int : Integrable (fun ω ↦ max (finMax X n ω - t) 0) μ :=
      ((integrable_finMax hX_nonneg hX_int).sub (integrable_const t)).pos_part
    calc μ.real A * ∫ ω, max (finMax X n ω - t) 0 ∂μ
        ≤ μ.real A * ∫ ω, ∑ k ∈ Finset.range n, max (X k ω - t) 0 ∂μ :=
          mul_le_mul_of_nonneg_left
            (integral_mono hmax_pos_int
              (integrable_finsetSum (Finset.range n) fun k hk ↦
                hpos_int k (Finset.mem_range.mp hk))
              (max_finMax_sub_le_sum X hn t))
            measureReal_nonneg
      _ = ∑ k ∈ Finset.range n, μ.real A * ∫ ω, max (X k ω - t) 0 ∂μ := by
          rw [integral_finsetSum _ fun k hk ↦ hpos_int k (Finset.mem_range.mp hk), Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range n, ∫ ω, g k ω ∂μ := Finset.sum_le_sum hterm_ge
  linarith

end BalancedRevenueDecomposition

/-! ### Krengel–Sucheston–Garling `1 / 2`-Prophet Inequalities and Sharpness -/

section ProphetInequality

/-- **Balanced-revenue threshold decomposition (weak exceedance rule).** For independent,
nonnegative, integrable random variables `X 0, …, X (n - 1)` (`n ≥ 1`) and any threshold `t : ℝ`,
stopping at the first weak exceedance `firstExceedanceTime X n (fun _ ↦ t)` achieves expected reward
at least `t * μ.real {ω | t ≤ finMax X n ω} + μ.real {ω | finMax X n ω < t} *
∫ ω, max (finMax X n ω - t) 0 ∂μ`. -/
theorem prophet_general_threshold_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_nonneg : ∀ j < n, ∀ᵐ ω ∂μ, 0 ≤ X j ω) (hX_int : ∀ j < n, Integrable (X j) μ)
    (hX_indep : iIndepFun (fun j : Fin n ↦ X j) μ) (t : ℝ) :
    t * μ.real {ω | t ≤ finMax X n ω} +
        μ.real {ω | finMax X n ω < t} * ∫ ω, max (finMax X n ω - t) 0 ∂μ ≤
      ∫ ω, stoppedValue X (firstExceedanceTime X n (fun _ ↦ t)) ω ∂μ := by
  let A : Set Ω := {ω | finMax X n ω < t}
  have hA_compl : Aᶜ = {ω | t ≤ finMax X n ω} := by ext ω; simp [A]
  have hA_meas : MeasurableSet A := measurableSet_lt (measurable_finMax hX_meas) measurable_const
  have hτ_stop : IsStoppingTime (iidNaturalFiltration X) (firstExceedanceTime X n (fun _ ↦ t)) :=
    isStoppingTime_firstExceedanceTime
      (fun j hj ↦ hX_meas j (Nat.lt_of_lt_of_le hj (Nat.sub_le n 1))) (fun _ ↦ t)
  simpa only [A, hA_compl] using threshold_integral_core hn hX_meas hX_nonneg hX_int hX_indep
    (firstExceedanceTime X n (fun _ ↦ t)) hτ_stop.measurable'
    (firstExceedanceTime_le X n (fun _ ↦ t)) t (fun x ↦ x < t) measurableSet_Iio
    A hA_meas (fun k hk ω hω j hj ↦ lt_of_le_of_lt (le_finMax (hj.trans hk) ω) hω)
    (fun hω ↦ hA_compl ▸ pointwise_weak_threshold_decom hn t hω)

/-- **Balanced-revenue threshold decomposition (strict exceedance rule).** For independent,
nonnegative, integrable random variables `X 0, …, X (n - 1)` (`n ≥ 1`) and any threshold `t : ℝ`,
stopping at the first strict exceedance `strictExceedanceTime X n (fun _ ↦ t)` achieves expected
reward at least `t * μ.real {ω | t < finMax X n ω} + μ.real {ω | finMax X n ω ≤ t} *
∫ ω, max (finMax X n ω - t) 0 ∂μ`. -/
theorem prophet_general_strict_threshold_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_nonneg : ∀ j < n, ∀ᵐ ω ∂μ, 0 ≤ X j ω) (hX_int : ∀ j < n, Integrable (X j) μ)
    (hX_indep : iIndepFun (fun j : Fin n ↦ X j) μ) (t : ℝ) :
    t * μ.real {ω | t < finMax X n ω} +
        μ.real {ω | finMax X n ω ≤ t} * ∫ ω, max (finMax X n ω - t) 0 ∂μ ≤
      ∫ ω, stoppedValue X (strictExceedanceTime X n (fun _ ↦ t)) ω ∂μ := by
  let A : Set Ω := {ω | finMax X n ω ≤ t}
  have hA_compl : Aᶜ = {ω | t < finMax X n ω} := by ext ω; simp [A]
  have hA_meas : MeasurableSet A := measurableSet_le (measurable_finMax hX_meas) measurable_const
  have hτ_stop : IsStoppingTime (iidNaturalFiltration X) (strictExceedanceTime X n (fun _ ↦ t)) :=
    isStoppingTime_strictExceedanceTime
      (fun j hj ↦ hX_meas j (Nat.lt_of_lt_of_le hj (Nat.sub_le n 1))) (fun _ ↦ t)
  simpa only [A, hA_compl] using threshold_integral_core hn hX_meas hX_nonneg hX_int hX_indep
    (strictExceedanceTime X n (fun _ ↦ t)) hτ_stop.measurable'
    (strictExceedanceTime_le X n (fun _ ↦ t)) t (fun x ↦ x ≤ t) measurableSet_Iic
    A hA_meas (fun k hk ω hω j hj ↦ (le_finMax (hj.trans hk) ω).trans hω)
    (fun hω ↦ hA_compl ▸ pointwise_strict_threshold_decom hn t hω)

private lemma integral_finMax_sub_le_pos_part {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX_nonneg : ∀ j < n, ∀ᵐ ω ∂μ, 0 ≤ X j ω) (hX_int : ∀ j < n, Integrable (X j) μ) (t : ℝ) :
    ∫ ω, finMax X n ω ∂μ - t ≤ ∫ ω, max (finMax X n ω - t) 0 ∂μ := by
  have hM_int : Integrable (finMax X n) μ := integrable_finMax hX_nonneg hX_int
  have hsub_int : ∫ ω, (finMax X n ω - t) ∂μ = ∫ ω, finMax X n ω ∂μ - t := by
    rw [integral_sub hM_int (integrable_const t), integral_const, probReal_univ, one_smul]
  rw [← hsub_int]
  exact integral_mono (hM_int.sub (integrable_const t)) (hM_int.sub (integrable_const t)).pos_part
    fun ω ↦ le_max_left _ 0

private lemma snellEnvelope_ge_of_admissible_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hX_meas : ∀ j < n, Measurable (X j)) (hX_int : ∀ j < n, Integrable (X j) μ)
    {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime (iidNaturalFiltration X) 0 (n - 1) τ) :
    ∫ ω, stoppedValue X τ ω ∂μ ≤
        ∫ ω, snellEnvelope X (iidNaturalFiltration X) μ (n - 1) 0 ω ∂μ ∧
      ∫ ω, snellEnvelope X (iidNaturalFiltration X) μ (n - 1) 0 ω ∂μ =
        ∫ ω, stoppedValue X (minimalOptStopping X (iidNaturalFiltration X) μ (n - 1) 0) ω ∂μ := by
  have hX_adp : ∀ k ≤ n - 1, StronglyMeasurable[iidNaturalFiltration X k] (X k) := fun k hk ↦
    stronglyMeasurable_iidNaturalFiltration_of_le (fun j hj ↦ hX_meas j (by omega)) hk
  have hX_int' : ∀ k ≤ n - 1, Integrable (X k) μ := fun k hk ↦ hX_int k (by omega)
  refine ⟨integral_stoppedValue_le_snellEnvelope (Nat.zero_le (n - 1)) hτ hX_adp hX_int', ?_⟩
  rw [show minimalOptStopping X (iidNaturalFiltration X) μ (n - 1) 0 =
    firstOptimalStoppingTime X (iidNaturalFiltration X) μ (n - 1) 0 from
    funext (minimalOptStopping_def X (iidNaturalFiltration X) μ (n - 1) 0)]
  exact integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime
    (Nat.zero_le (n - 1)) hX_adp hX_int'

/-- **Krengel–Sucheston–Garling `1 / 2`-Prophet Inequality (mean-threshold rule).** For any finite
sequence `X 0, …, X (n - 1)` (`n ≥ 1`) of independent, nonnegative, integrable random variables,
the weak exceedance rule at threshold `t = prophetMeanThreshold μ X n = (1 / 2) * ∫ finMax X n ∂μ`
(and hence also the Snell envelope `snellEnvelope` and `minimalOptStopping`) achieves expected
reward at least `(1 / 2) * ∫ ω, finMax X n ω ∂μ`. -/
theorem prophet_threshold_half_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_nonneg : ∀ j < n, ∀ᵐ ω ∂μ, 0 ≤ X j ω) (hX_int : ∀ j < n, Integrable (X j) μ)
    (hX_indep : iIndepFun (fun j : Fin n ↦ X j) μ) :
    let t := prophetMeanThreshold μ X n
    (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, stoppedValue X (firstExceedanceTime X n (fun _ ↦ t)) ω ∂μ ∧
      (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, snellEnvelope X (iidNaturalFiltration X) μ (n - 1) 0 ω ∂μ ∧
      (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, stoppedValue X (minimalOptStopping X (iidNaturalFiltration X) μ (n - 1) 0) ω ∂μ := by
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  dsimp only
  set t := prophetMeanThreshold μ X n
  have hgen := prophet_general_threshold_bound hn hX_meas hX_nonneg hX_int hX_indep t
  have hpos := integral_finMax_sub_le_pos_part hX_nonneg hX_int t
  have hA_meas : MeasurableSet {ω | finMax X n ω < t} :=
    measurableSet_lt (measurable_finMax hX_meas) measurable_const
  have hcompl : {ω | finMax X n ω < t}ᶜ = {ω | t ≤ finMax X n ω} := by ext ω; simp
  have hsum_prob : μ.real {ω | finMax X n ω < t} + μ.real {ω | t ≤ finMax X n ω} = 1 := by
    rw [← hcompl]; exact probReal_add_probReal_compl (μ := μ) hA_meas
  have hhalf : (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
      ∫ ω, stoppedValue X (firstExceedanceTime X n (fun _ ↦ t)) ω ∂μ := by
    have hmul : μ.real {ω | finMax X n ω < t} * (∫ ω, finMax X n ω ∂μ - t) ≤
        μ.real {ω | finMax X n ω < t} * ∫ ω, max (finMax X n ω - t) 0 ∂μ :=
      mul_le_mul_of_nonneg_left hpos measureReal_nonneg
    have ht_def : t = (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ := prophetMeanThreshold_def μ X n
    have hcomb : (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        t * μ.real {ω | t ≤ finMax X n ω} +
          μ.real {ω | finMax X n ω < t} * (∫ ω, finMax X n ω ∂μ - t) := by
      have hid : t * μ.real {ω | t ≤ finMax X n ω} +
          μ.real {ω | finMax X n ω < t} * (∫ ω, finMax X n ω ∂μ - t) = t := by
        calc t * μ.real {ω | t ≤ finMax X n ω} +
              μ.real {ω | finMax X n ω < t} * (∫ ω, finMax X n ω ∂μ - t)
            = t * μ.real {ω | t ≤ finMax X n ω} + μ.real {ω | finMax X n ω < t} * t := by
                congr 2; linarith
          _ = t * (μ.real {ω | finMax X n ω < t} + μ.real {ω | t ≤ finMax X n ω}) := by ring
          _ = t := by rw [hsum_prob, mul_one]
      linarith
    linarith
  have hadm : IsAdmissibleStoppingTime (iidNaturalFiltration X) 0 (n - 1)
      (firstExceedanceTime X n (fun _ ↦ t)) :=
    isAdmissibleStoppingTime_firstExceedanceTime
      (fun j hj ↦ hX_meas j (Nat.lt_of_lt_of_le hj (Nat.sub_le n 1))) (fun _ ↦ t)
  obtain ⟨hsnell_ge, hsnell_min⟩ := snellEnvelope_ge_of_admissible_iid hn hX_meas hX_int hadm
  exact ⟨hhalf, hhalf.trans hsnell_ge, hsnell_min ▸ hhalf.trans hsnell_ge⟩

private lemma finMax_compl_prob_sums {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX_meas : ∀ j < n, Measurable (X j)) (m : ℝ) :
    μ.real {ω | finMax X n ω < m} + μ.real {ω | m ≤ finMax X n ω} = 1 ∧
      μ.real {ω | finMax X n ω ≤ m} + μ.real {ω | m < finMax X n ω} = 1 := by
  have hM_meas : Measurable (finMax X n) := measurable_finMax hX_meas
  have hcompl_lt : {ω | finMax X n ω < m}ᶜ = {ω | m ≤ finMax X n ω} := by ext ω; simp
  have hcompl_le : {ω | finMax X n ω ≤ m}ᶜ = {ω | m < finMax X n ω} := by ext ω; simp
  refine ⟨?_, ?_⟩
  · rw [← hcompl_lt]
    exact probReal_add_probReal_compl (μ := μ) (measurableSet_lt hM_meas measurable_const)
  · rw [← hcompl_le]
    exact probReal_add_probReal_compl (μ := μ) (measurableSet_le hM_meas measurable_const)

private lemma prophet_median_prob_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ} (hX_meas : ∀ j < n, Measurable (X j)) :
    let m := prophetMedianThreshold μ X n
    (1 / 2 : ℝ) ≤ μ.real {ω | finMax X n ω ≤ m} ∧
      μ.real {ω | finMax X n ω < m} ≤ 1 / 2 ∧
      (1 / 2 : ℝ) ≤ μ.real {ω | m ≤ finMax X n ω} ∧
      μ.real {ω | m < finMax X n ω} ≤ 1 / 2 := by
  dsimp only
  set m := prophetMedianThreshold μ X n
  have hM_meas : Measurable (finMax X n) := measurable_finMax hX_meas
  have : IsProbabilityMeasure (μ.map (finMax X n)) :=
    (Measure.isProbabilityMeasure_map_iff hM_meas.aemeasurable).mpr inferInstance
  have hle_cdf : (1 / 2 : ℝ) ≤ μ.real {ω | finMax X n ω ≤ m} := by
    have h1 := Measure.le_cdf_quantile (μ.map (finMax X n)) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [Measure.cdf_map μ (finMax X n) hM_meas.aemeasurable] at h1
    exact h1
  have hlt_le : μ.real {ω | finMax X n ω < m} ≤ 1 / 2 := by
    have h2 := Measure.measureReal_Iio_quantile_le (μ.map (finMax X n))
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [measureReal_def, Measure.map_apply hM_meas measurableSet_Iio] at h2
    exact h2
  obtain ⟨hsum1, hsum2⟩ := finMax_compl_prob_sums (μ := μ) hX_meas m
  exact ⟨hle_cdf, hlt_le, by linarith, by linarith⟩

/-- **Krengel–Sucheston–Garling `1 / 2`-Prophet Inequality (median-threshold rule).** For any
finite sequence `X 0, …, X (n - 1)` (`n ≥ 1`) of independent, nonnegative, integrable random
variables with `m = prophetMedianThreshold μ X n = (μ.map (finMax X n)).quantile (1 / 2)`, at least
one of the weak exceedance rule `firstExceedanceTime X n (fun _ ↦ m)` and the strict exceedance rule
`strictExceedanceTime X n (fun _ ↦ m)` (and in particular `snellEnvelope` and `minimalOptStopping`)
achieves expected reward at least `(1 / 2) * ∫ ω, finMax X n ω ∂μ`. -/
theorem prophet_median_half_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_nonneg : ∀ j < n, ∀ᵐ ω ∂μ, 0 ≤ X j ω) (hX_int : ∀ j < n, Integrable (X j) μ)
    (hX_indep : iIndepFun (fun j : Fin n ↦ X j) μ) :
    let m := prophetMedianThreshold μ X n
    ((1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, stoppedValue X (firstExceedanceTime X n (fun _ ↦ m)) ω ∂μ ∨
      (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, stoppedValue X (strictExceedanceTime X n (fun _ ↦ m)) ω ∂μ) ∧
      (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, snellEnvelope X (iidNaturalFiltration X) μ (n - 1) 0 ω ∂μ ∧
      (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, stoppedValue X (minimalOptStopping X (iidNaturalFiltration X) μ (n - 1) 0) ω ∂μ := by
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  dsimp only
  set m := prophetMedianThreshold μ X n with hm_def
  obtain ⟨hq_ge, hlt_le, hp_ge, hgt_le⟩ := prophet_median_prob_bounds (μ := μ) hX_meas
  rw [← hm_def] at hq_ge hlt_le hp_ge hgt_le
  obtain ⟨hsum1, hsum2⟩ := finMax_compl_prob_sums (μ := μ) hX_meas m
  have hpos := integral_finMax_sub_le_pos_part hX_nonneg hX_int m
  have hor : (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
      ∫ ω, stoppedValue X (firstExceedanceTime X n (fun _ ↦ m)) ω ∂μ ∨
    (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
      ∫ ω, stoppedValue X (strictExceedanceTime X n (fun _ ↦ m)) ω ∂μ := by
    rcases le_or_gt ((1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ) m with hm_ge | hm_lt
    · left
      have hweak := prophet_general_threshold_bound hn hX_meas hX_nonneg hX_int hX_indep m
      have hmul : μ.real {ω | finMax X n ω < m} * (∫ ω, finMax X n ω ∂μ - m) ≤
          μ.real {ω | finMax X n ω < m} * ∫ ω, max (finMax X n ω - m) 0 ∂μ :=
        mul_le_mul_of_nonneg_left hpos measureReal_nonneg
      have hprod : 0 ≤ (2 * μ.real {ω | m ≤ finMax X n ω} - 1) *
          (m - (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ) :=
        mul_nonneg (by linarith) (by linarith)
      have hsub : μ.real {ω | finMax X n ω < m} = 1 - μ.real {ω | m ≤ finMax X n ω} := by linarith
      rw [hsub] at hmul hweak
      linarith
    · right
      have hstrict := prophet_general_strict_threshold_bound hn hX_meas hX_nonneg hX_int hX_indep m
      have hmul : μ.real {ω | finMax X n ω ≤ m} * (∫ ω, finMax X n ω ∂μ - m) ≤
          μ.real {ω | finMax X n ω ≤ m} * ∫ ω, max (finMax X n ω - m) 0 ∂μ :=
        mul_le_mul_of_nonneg_left hpos measureReal_nonneg
      have hprod : 0 ≤ (2 * μ.real {ω | finMax X n ω ≤ m} - 1) *
          ((1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ - m) :=
        mul_nonneg (by linarith) (by linarith)
      have hsub : μ.real {ω | m < finMax X n ω} = 1 - μ.real {ω | finMax X n ω ≤ m} := by linarith
      rw [hsub] at hstrict
      linarith
  have hadm_weak := isAdmissibleStoppingTime_firstExceedanceTime
    (fun j hj ↦ hX_meas j (Nat.lt_of_lt_of_le hj (Nat.sub_le n 1))) (fun _ ↦ m)
  have hadm_strict := isAdmissibleStoppingTime_strictExceedanceTime
    (fun j hj ↦ hX_meas j (Nat.lt_of_lt_of_le hj (Nat.sub_le n 1))) (fun _ ↦ m)
  obtain ⟨hsnell_w, hsnell_min⟩ := snellEnvelope_ge_of_admissible_iid hn hX_meas hX_int hadm_weak
  obtain ⟨hsnell_s, _⟩ := snellEnvelope_ge_of_admissible_iid hn hX_meas hX_int hadm_strict
  have hsnell : (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
      ∫ ω, snellEnvelope X (iidNaturalFiltration X) μ (n - 1) 0 ω ∂μ :=
    hor.elim (fun h ↦ h.trans hsnell_w) (fun h ↦ h.trans hsnell_s)
  exact ⟨hor, hsnell, hsnell_min ▸ hsnell⟩

/-- **Atomless median-threshold `1 / 2`-prophet inequality.** When the distribution of `finMax X n`
has no atom at `m = prophetMedianThreshold μ X n`, *both* the weak exceedance rule
`firstExceedanceTime X n (fun _ ↦ m)` and the strict exceedance rule
`strictExceedanceTime X n (fun _ ↦ m)` achieve expected reward at least
`(1 / 2) * ∫ ω, finMax X n ω ∂μ`. -/
theorem prophet_median_half_bound_of_atomless {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) (hX_meas : ∀ j < n, Measurable (X j))
    (hX_nonneg : ∀ j < n, ∀ᵐ ω ∂μ, 0 ≤ X j ω) (hX_int : ∀ j < n, Integrable (X j) μ)
    (hX_indep : iIndepFun (fun j : Fin n ↦ X j) μ)
    (hatom : μ.map (finMax X n) {prophetMedianThreshold μ X n} = 0) :
    let m := prophetMedianThreshold μ X n
    (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, stoppedValue X (firstExceedanceTime X n (fun _ ↦ m)) ω ∂μ ∧
      (1 / 2 : ℝ) * ∫ ω, finMax X n ω ∂μ ≤
        ∫ ω, stoppedValue X (strictExceedanceTime X n (fun _ ↦ m)) ω ∂μ := by
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  dsimp only
  set m := prophetMedianThreshold μ X n with hm_def
  obtain ⟨hq_ge, hlt_le, hp_ge, hgt_le⟩ := prophet_median_prob_bounds (μ := μ) hX_meas
  rw [← hm_def] at hq_ge hlt_le hp_ge hgt_le
  have hM_meas : Measurable (finMax X n) := measurable_finMax hX_meas
  have hzero_atom : μ.real {ω | finMax X n ω = m} = 0 := by
    rw [measureReal_def]
    change (μ (finMax X n ⁻¹' {m})).toReal = 0
    rw [← Measure.map_apply hM_meas (measurableSet_singleton m), hatom, ENNReal.toReal_zero]
  have hunion : {ω | finMax X n ω ≤ m} = {ω | finMax X n ω < m} ∪ {ω | finMax X n ω = m} := by
    ext ω; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint {ω | finMax X n ω < m} {ω | finMax X n ω = m} :=
    Set.disjoint_left.mpr fun _ hlt heq ↦ ne_of_lt hlt heq
  have hq_eq_lt : μ.real {ω | finMax X n ω ≤ m} = μ.real {ω | finMax X n ω < m} := by
    rw [hunion, measureReal_union hdisj (hM_meas (measurableSet_singleton m)), hzero_atom, add_zero]
  obtain ⟨hsum1, hsum2⟩ := finMax_compl_prob_sums (μ := μ) hX_meas m
  have hq_half : μ.real {ω | finMax X n ω ≤ m} = 1 / 2 := by linarith
  have hlt_half : μ.real {ω | finMax X n ω < m} = 1 / 2 := by linarith
  have hp_half : μ.real {ω | m ≤ finMax X n ω} = 1 / 2 := by linarith
  have hgt_half : μ.real {ω | m < finMax X n ω} = 1 / 2 := by linarith
  have hpos := integral_finMax_sub_le_pos_part hX_nonneg hX_int m
  have hweak := prophet_general_threshold_bound hn hX_meas hX_nonneg hX_int hX_indep m
  have hstrict := prophet_general_strict_threshold_bound hn hX_meas hX_nonneg hX_int hX_indep m
  rw [hp_half, hlt_half] at hweak
  rw [hgt_half, hq_half] at hstrict
  exact ⟨by linarith, by linarith⟩

private lemma iIndepFun_const_zero_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {c : ℝ} (h0 : ∀ ω, X 0 ω = c) :
    iIndepFun (fun j : Fin 2 ↦ X j) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s _
  by_cases h0m : (0 : Fin 2) ∈ S
  · by_cases h1m : (1 : Fin 2) ∈ S
    · have hS_eq : S = {0, 1} := by ext i; fin_cases i <;> simp [h0m, h1m]
      subst hS_eq
      have hinter : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), X i ⁻¹' s i) =
          X 0 ⁻¹' s 0 ∩ X 1 ⁻¹' s 1 := by ext ω; simp
      rw [hinter, Finset.prod_pair zero_ne_one, Fin.val_zero, Fin.val_one]
      by_cases hc : c ∈ s 0
      · have hpre0 : X 0 ⁻¹' s 0 = Set.univ := by ext ω; simp [h0, hc]
        rw [hpre0, Set.univ_inter, measure_univ, one_mul]
      · have hpre0 : X 0 ⁻¹' s 0 = ∅ := by ext ω; simp [h0, hc]
        rw [hpre0, Set.empty_inter, measure_empty, zero_mul]
    · have hS_eq : S = {0} := by ext i; fin_cases i <;> simp [h0m, h1m]
      subst hS_eq; simp
  · have hsub : S ⊆ {1} := fun i hi ↦ by
      fin_cases i
      · exact absurd hi h0m
      · simp
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · simp
    · simp

/-- **Sharpness / Tightness of the `1 / 2`-Prophet Inequality.** For every `ε > 0`, there exist a
probability space, independent nonnegative integrable random variables `X 0, X 1` with strictly
positive `∫ ω, finMax X 2 ω ∂μ`, such that every `[0, 1]`-admissible stopping time `τ` (and hence
also the Snell envelope at date `0`) achieves expected reward strictly less than
`(1 / 2 + ε) * ∫ ω, finMax X 2 ω ∂μ`. -/
theorem prophet_half_sharp_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ),
      (∀ j, Measurable (X j)) ∧
      (∀ j ω, 0 ≤ X j ω) ∧
      (∀ j, Integrable (X j) μ) ∧
      iIndepFun (fun j : Fin 2 ↦ X j) μ ∧
      0 < ∫ ω, finMax X 2 ω ∂μ ∧
      (∀ τ : Ω → WithTop ℕ, IsAdmissibleStoppingTime (iidNaturalFiltration X) 0 1 τ →
        ∫ ω, stoppedValue X τ ω ∂μ < (1 / 2 + ε) * ∫ ω, finMax X 2 ω ∂μ) ∧
      ∫ ω, snellEnvelope X (iidNaturalFiltration X) μ 1 0 ω ∂μ <
        (1 / 2 + ε) * ∫ ω, finMax X 2 ω ∂μ := by
  let p_real : ℝ := min (1 / 2 : ℝ) (ε / (1 + 2 * ε))
  have hp_pos : 0 < p_real := lt_min (by norm_num) (div_pos hε (by linarith))
  have hp_le_half : p_real ≤ 1 / 2 := min_le_left _ _
  have hp_le_eps : p_real ≤ ε / (1 + 2 * ε) := min_le_right _ _
  let μ : Measure Bool := bernoulliMeasure true false ⟨p_real, ⟨hp_pos.le, by linarith⟩⟩
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let X : ℕ → Bool → ℝ :=
    fun k ω ↦ if k = 0 then 1 else if k = 1 then (if ω then 1 / p_real else 0) else 0
  have hX_meas : ∀ j, Measurable (X j) := fun _ ↦ Measurable.of_discrete
  have hX_nonneg : ∀ j ω, 0 ≤ X j ω := fun j ω ↦ by
    dsimp [X]; split_ifs
    · exact zero_le_one
    · exact div_nonneg zero_le_one hp_pos.le
    · exact le_rfl
    · exact le_rfl
  have hX_int : ∀ j, Integrable (X j) μ := fun _ ↦ Integrable.of_finite
  have hX_indep : iIndepFun (fun j : Fin 2 ↦ X j) μ :=
    iIndepFun_const_zero_pair (c := 1) fun _ ↦ rfl
  have h_int_bernoulli : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = p_real * f true + (1 - p_real) * f false :=
    fun f ↦ by simp [μ, integral_bernoulliMeasure]
  have hX1_int : ∫ ω, X 1 ω ∂μ = 1 := by
    rw [h_int_bernoulli]
    dsimp [X]; simp only [mul_zero, add_zero]
    exact mul_one_div_cancel hp_pos.ne'
  have hmax_int : ∫ ω, finMax X 2 ω ∂μ = 2 - p_real := by
    have hmax_val : ∀ ω : Bool, finMax X 2 ω = if ω then 1 / p_real else 1 := fun ω ↦ by
      have h2 : finMax X 2 ω = max (X 0 ω) (X 1 ω) := by
        simpa [finMax_one] using finMax_succ X (n := 1) Nat.one_pos ω
      rw [h2]; dsimp [X]; cases ω
      · simp
      · simp only [↓reduceIte, max_eq_right_iff]
        exact (one_le_div hp_pos).mpr (hp_le_half.trans (by norm_num))
    simp_rw [hmax_val]
    rw [h_int_bernoulli]; simp only [↓reduceIte, Bool.false_eq_true]
    have hmul : p_real * (1 / p_real) = 1 := mul_one_div_cancel hp_pos.ne'
    linarith
  have hmax_pos : 0 < ∫ ω, finMax X 2 ω ∂μ := by rw [hmax_int]; linarith
  have h_one_lt : 1 < (1 / 2 + ε) * ∫ ω, finMax X 2 ω ∂μ := by
    rw [hmax_int]
    have hp_prod : (1 / 2 + ε) * p_real ≤ ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hp_le_eps (by linarith : (0 : ℝ) ≤ 1 / 2 + ε)
      have h2 : (1 / 2 + ε) * (ε / (1 + 2 * ε)) = ε / 2 := by
        have hne : (1 + 2 * ε : ℝ) ≠ 0 := by linarith
        field_simp [hne]
      linarith
    linarith
  have h_tau_eq_one : ∀ τ : Bool → WithTop ℕ,
      IsAdmissibleStoppingTime (iidNaturalFiltration X) 0 1 τ →
      ∫ ω, stoppedValue X τ ω ∂μ = 1 := by
    intro τ hτ
    have hF0 : iidNaturalFiltration X 0 = ⊥ := by
      rw [iidNaturalFiltration_def]
      have hcomap : MeasurableSpace.comap (X 0) inferInstance = ⊥ := by
        refine le_bot_iff.mp ?_
        rintro _ ⟨t, -, rfl⟩
        by_cases h1 : (1 : ℝ) ∈ t
        · have heq : X 0 ⁻¹' t = Set.univ := by ext ω; simp [X, h1]
          rw [heq]; exact @MeasurableSet.univ Bool ⊥
        · have heq : X 0 ⁻¹' t = ∅ := by ext ω; simp [X, h1]
          rw [heq]; exact @MeasurableSet.empty Bool ⊥
      have hsup : (⨆ j ≤ 0, MeasurableSpace.comap (X j) inferInstance) = ⊥ := by
        simp [hcomap]
      rw [hsup, bot_inf_eq]
    have hmeas0 : MeasurableSet[⊥] {ω : Bool | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
      rw [← hF0]; exact hτ.1 0
    rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas0 with hemp | huniv
    · have htau1 : ∀ ω : Bool, τ ω = (1 : WithTop ℕ) := fun ω ↦ by
        have hnot0 : ¬ τ ω ≤ ((0 : ℕ) : WithTop ℕ) := by
          intro hle
          have hmem : ω ∈ ({ω' : Bool | τ ω' ≤ ((0 : ℕ) : WithTop ℕ)} : Set Bool) := hle
          rw [hemp] at hmem; exact hmem
        have hle1 := hτ.2.2 ω
        lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle1 with k hk
        have hk0 : ¬ k ≤ 0 := fun h ↦ hnot0 (WithTop.coe_le_coe.mpr h)
        have hk1 : k ≤ 1 := WithTop.coe_le_coe.mp hle1
        have hk_eq : k = 1 := by omega
        rw [hk_eq]; rfl
      have hstop1 : stoppedValue X τ = X 1 := funext fun ω ↦ stoppedValue_of_eq (htau1 ω)
      rw [hstop1, hX1_int]
    · have htau0 : ∀ ω : Bool, τ ω = (0 : WithTop ℕ) := fun ω ↦ by
        have hmem : ω ∈ ({ω' : Bool | τ ω' ≤ ((0 : ℕ) : WithTop ℕ)} : Set Bool) := by
          rw [huniv]; trivial
        exact le_antisymm hmem (hτ.2.1 ω)
      have hstop0 : stoppedValue X τ = X 0 := funext fun ω ↦ stoppedValue_of_eq (htau0 ω)
      rw [hstop0]
      simp only [X, ↓reduceIte, integral_const, probReal_univ, one_smul]
  refine ⟨Bool, inferInstance, μ, inferInstance, X, hX_meas, hX_nonneg, hX_int, hX_indep,
    hmax_pos, fun τ hτ ↦ (h_tau_eq_one τ hτ).symm ▸ h_one_lt, ?_⟩
  have hX_adp : ∀ k ≤ 1, StronglyMeasurable[iidNaturalFiltration X k] (X k) := fun k hk ↦
    stronglyMeasurable_iidNaturalFiltration_of_le (fun j _ ↦ hX_meas j) hk
  rw [integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime (Nat.zero_le 1) hX_adp
    (fun k _ ↦ hX_int k)]
  exact (h_tau_eq_one _ (isAdmissibleStoppingTime_firstOptimalStoppingTime
    (Nat.zero_le 1) hX_adp)).symm ▸ h_one_lt

end ProphetInequality

/-! ### Wald's Stopped-Sum Identities -/

section WaldStoppedSums

/-- The cumulative partial sum `S_τ(ω) = ∑_{k < τ(ω)} X_k(ω)` stopped at a random time `τ`,
defined as `stoppedValue (partialSumProcess X) τ`. -/
@[expose] noncomputable def stoppedPartialSum {Ω M : Type*} [AddCommMonoid M] (X : ℕ → Ω → M)
    (τ : Ω → WithTop ℕ) (ω : Ω) : M :=
  stoppedValue (partialSumProcess X) τ ω

/-- Definitional unfolding of `ProbabilityTheory.SnellProphet.stoppedPartialSum`. -/
theorem stoppedPartialSum_def {Ω M : Type*} [AddCommMonoid M] (X : ℕ → Ω → M)
    (τ : Ω → WithTop ℕ) (ω : Ω) :
    stoppedPartialSum X τ ω = stoppedValue (partialSumProcess X) τ ω := rfl

/-- At the zero stopping time, `stoppedPartialSum` vanishes identically. -/
@[simp, grind =]
theorem stoppedPartialSum_zero {Ω M : Type*} [AddCommMonoid M] (X : ℕ → Ω → M) (ω : Ω) :
    stoppedPartialSum X 0 ω = 0 := by
  rw [stoppedPartialSum_def,
    stoppedValue_of_eq (τ := (0 : Ω → WithTop ℕ)) (i := (0 : ℕ)) WithTop.coe_zero.symm,
    partialSumProcess_zero]

/-- At a deterministic finite stopping time `n`, `stoppedPartialSum` equals
`partialSumProcess X n`. -/
theorem stoppedPartialSum_const {Ω M : Type*} [AddCommMonoid M] (X : ℕ → Ω → M)
    (n : ℕ) (ω : Ω) :
    stoppedPartialSum X (fun _ ↦ (n : WithTop ℕ)) ω = partialSumProcess X n ω :=
  stoppedValue_of_eq rfl

/-- Pointwise evaluation of `stoppedPartialSum` when `τ ω = (n : WithTop ℕ)`. -/
theorem stoppedPartialSum_of_eq {Ω M : Type*} [AddCommMonoid M] {X : ℕ → Ω → M}
    {τ : Ω → WithTop ℕ} {n : ℕ} {ω : Ω} (h : τ ω = (n : WithTop ℕ)) :
    stoppedPartialSum X τ ω = partialSumProcess X n ω :=
  stoppedValue_of_eq h

private lemma integral_untopD_zero_eq_toReal_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {τ : Ω → WithTop ℕ}
    (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hτ_int : Integrable (fun ω ↦ (Nat.cast ((τ ω).untopD 0) : ℝ)) μ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal = ∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ := by
  have hae : (fun ω ↦ ENat.toENNReal (τ ω)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (Nat.cast ((τ ω).untopD 0) : ℝ) := by
    filter_upwards [hτ_fin] with ω hfin
    lift τ ω to ℕ using hfin with n hn
    rw [WithTop.untopD_coe, ENNReal.ofReal_natCast]
    exact ENat.toENNReal_coe n
  have hlint_eq : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ := lintegral_congr_ae hae
  have hfin_lint : ∫⁻ ω, ENNReal.ofReal (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ < ⊤ := by
    have hnorm : (fun ω ↦ ENNReal.ofReal (Nat.cast ((τ ω).untopD 0) : ℝ)) =
        fun ω ↦ ‖(Nat.cast ((τ ω).untopD 0) : ℝ)‖ₑ := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hnorm]
    exact hτ_int.2
  refine ⟨hlint_eq ▸ hfin_lint.ne, ?_⟩
  rw [hlint_eq, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all μ fun _ ↦ Nat.cast_nonneg _) hτ_int.aestronglyMeasurable]

/-- **Wald's First Identity (bounded stopping time).** If `X` is adapted to `ℱ` with constant
conditional expectation `μ[X k | ℱ k] =ᵐ[μ] fun _ ↦ m` and `τ ≤ N` is a bounded `ℱ`-stopping
time, then `∫ ω, stoppedPartialSum X τ ω ∂μ = (∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * m`. -/
theorem wald_first_identity_stoppedSum_of_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {m : ℝ} {N : ℕ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_int : ∀ k, Integrable (X k) μ)
    (hmean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] fun _ ↦ m)
    (hτ : IsStoppingTime ℱ τ) (hbdd : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    ∫ ω, stoppedPartialSum X τ ω ∂μ = (∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * m := by
  have hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ :=
    ae_of_all μ fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω)
  have hτ_int : Integrable (fun ω ↦ (Nat.cast ((τ ω).untopD 0) : ℝ)) μ := by
    refine Integrable.of_bound
      ((Measurable.of_discrete (f := fun x : WithTop ℕ ↦ (Nat.cast (x.untopD 0) : ℝ))).comp
        hτ.measurable').aestronglyMeasurable (N : ℝ) (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle := hbdd ω
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle with k hk
    rw [WithTop.untopD_coe]
    exact (Nat.cast_le (α := ℝ)).mpr (WithTop.coe_le_coe.mp hle)
  obtain ⟨_, hτ_eq⟩ := integral_untopD_zero_eq_toReal_lintegral hfin hτ_int
  simp_rw [stoppedPartialSum_def]
  rw [integral_stoppedValue_partialSumProcess_of_le hX_meas hX_int hmean hτ hbdd,
    hτ_eq, mul_comm]

/-- **Wald's First Identity (integrable stopping time for i.i.d. increments).** For mutually
independent identically distributed `L¹(μ)` random variables `X` and an integrable stopping time `τ`
with respect to `prefixFiltration X hX`,
`∫ ω, stoppedPartialSum X τ ω ∂μ =
  (∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * ∫ ω, X 0 ω ∂μ`. -/
theorem wald_first_identity_stoppedSum {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX0_int : Integrable (X 0) μ)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hτ_int : Integrable (fun ω ↦ (Nat.cast ((τ ω).untopD 0) : ℝ)) μ) :
    ∫ ω, stoppedPartialSum X τ ω ∂μ =
      (∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * ∫ ω, X 0 ω ∂μ := by
  obtain ⟨hlint_ne, hτ_eq⟩ := integral_untopD_zero_eq_toReal_lintegral hτ_fin hτ_int
  simp_rw [stoppedPartialSum_def]
  rw [integral_stoppedValue_partialSumProcess_of_iIndepFun hX hindep hident hX0_int hτ hlint_ne,
    hτ_eq, mul_comm]

/-- **Wald's Second Variance Identity (bounded stopping time).** Under adapted `L²(μ)` increments
with conditional mean `m` and conditional variance `σSq` and a bounded stopping time `τ ≤ N`,
`∫ ω, (stoppedPartialSum X τ ω - (Nat.cast ((τ ω).untopD 0) : ℝ) * m) ^ 2 ∂μ =
(∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * σSq`. -/
theorem wald_second_variance_identity_of_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {m σSq : ℝ} {N : ℕ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_L2 : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] fun _ ↦ m)
    (hvar : ∀ k, μ[fun ω ↦ (X k ω - m) ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ σSq)
    (hτ : IsStoppingTime ℱ τ) (hbdd : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    ∫ ω, (stoppedPartialSum X τ ω - (Nat.cast ((τ ω).untopD 0) : ℝ) * m) ^ 2 ∂μ =
      (∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * σSq := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - m
  have hY_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k) := fun k ↦
    (hX_meas k).sub stronglyMeasurable_const
  have hY_L2 : ∀ k, MemLp (Y k) 2 μ := fun k ↦ (hX_L2 k).sub (memLp_const m)
  have hY_mean : ∀ k, μ[Y k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    filter_upwards [condExp_sub ((hX_L2 k).integrable one_le_two) (integrable_const m) (ℱ k),
      hmean k] with ω hsub hm
    have hc : μ[(fun _ : Ω ↦ m) | ℱ k] ω = m := by
      rw [condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_const (integrable_const m)]
    change μ[fun ω' ↦ X k ω' - m | ℱ k] ω = 0
    rw [show (fun ω' ↦ X k ω' - m) = X k - fun _ ↦ m from rfl, hsub, Pi.sub_apply, hm, hc,
      sub_self]
  have hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ :=
    ae_of_all μ fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω)
  have hτ_int : Integrable (fun ω ↦ (Nat.cast ((τ ω).untopD 0) : ℝ)) μ := by
    refine Integrable.of_bound
      ((Measurable.of_discrete (f := fun x : WithTop ℕ ↦ (Nat.cast (x.untopD 0) : ℝ))).comp
        hτ.measurable').aestronglyMeasurable (N : ℝ) (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle := hbdd ω
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle with k hk
    rw [WithTop.untopD_coe]
    exact (Nat.cast_le (α := ℝ)).mpr (WithTop.coe_le_coe.mp hle)
  obtain ⟨_, hτ_eq⟩ := integral_untopD_zero_eq_toReal_lintegral hfin hτ_int
  have hsq := integral_stoppedValue_partialSumProcess_sq_of_le hY_meas hY_L2 hY_mean hvar hτ hbdd
  have hrewrite : ∀ ω, stoppedValue (partialSumProcess Y) τ ω =
      stoppedPartialSum X τ ω - (Nat.cast ((τ ω).untopD 0) : ℝ) * m := fun ω ↦ by
    have hle := hbdd ω
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hle with k hk
    rw [stoppedPartialSum_def, stoppedValue_of_eq hk.symm, stoppedValue_of_eq hk.symm,
      WithTop.untopD_coe]
    simp [Y, partialSumProcess_sub, partialSumProcess_const]
  simpa only [hrewrite, hτ_eq, mul_comm] using hsq

/-- **Wald's Second Variance Identity (integrable stopping time for i.i.d. `L²` increments).**
For mutually independent identically distributed `L²(μ)` random variables `X` with mean
`m = ∫ ω, X 0 ω ∂μ` and an integrable stopping time `τ` for `prefixFiltration X hX`,
`∫ ω, (stoppedPartialSum X τ ω - (Nat.cast ((τ ω).untopD 0) : ℝ) * ∫ ω', X 0 ω' ∂μ) ^ 2 ∂μ =
(∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * variance (X 0) μ`. -/
theorem wald_second_variance_identity {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX0_L2 : MemLp (X 0) 2 μ)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hτ_int : Integrable (fun ω ↦ (Nat.cast ((τ ω).untopD 0) : ℝ)) μ) :
    ∫ ω, (stoppedPartialSum X τ ω -
        (Nat.cast ((τ ω).untopD 0) : ℝ) * ∫ ω', X 0 ω' ∂μ) ^ 2 ∂μ =
      (∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * variance (X 0) μ := by
  obtain ⟨hlint_ne, hτ_eq⟩ := integral_untopD_zero_eq_toReal_lintegral hτ_fin hτ_int
  have hae : (fun ω ↦ (stoppedPartialSum X τ ω -
      (Nat.cast ((τ ω).untopD 0) : ℝ) * ∫ ω', X 0 ω' ∂μ) ^ 2) =ᵐ[μ]
      fun ω ↦ (stoppedValue (partialSumProcess X) τ ω -
        ((τ ω).untopA : ℝ) * ∫ ω', X 0 ω' ∂μ) ^ 2 := by
    filter_upwards [hτ_fin] with ω hfin
    lift τ ω to ℕ using hfin with k hk
    rw [stoppedPartialSum_def, WithTop.untopD_coe, WithTop.untopA, WithTop.untopD_coe]
  rw [integral_congr_ae hae,
    integral_stoppedValue_partialSumProcess_sub_mean_sq_of_iIndepFun hX hindep hident hX0_L2 hτ
      hlint_ne,
    hτ_eq, mul_comm]

private lemma exp_cgf_eq_waldExpProcess_at_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {θ : ℝ}
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) μ)
    {τ : Ω → WithTop ℕ} {ω : Ω} (hfin : τ ω ≠ ⊤) :
    Real.exp (θ * stoppedPartialSum X τ ω - (Nat.cast ((τ ω).untopD 0) : ℝ) * cgf (X 0) μ θ) =
      stoppedValue (waldExpProcess X θ (mgf (X 0) μ θ)) τ ω := by
  lift τ ω to ℕ using hfin with n hn
  have hmgf_pos : 0 < mgf (X 0) μ θ := mgf_pos hX0_exp
  have hexp_cgf : Real.exp (cgf (X 0) μ θ) = mgf (X 0) μ θ := Real.exp_log hmgf_pos
  rw [stoppedPartialSum_of_eq hn.symm, stoppedValue_of_eq hn.symm, waldExpProcess_def,
    WithTop.untopD_coe]
  simp only [sub_eq_add_neg, Real.exp_add]
  have hpow : Real.exp (-((n : ℝ) * cgf (X 0) μ θ)) = (mgf (X 0) μ θ) ^ (-(n : ℤ)) := by
    rw [← hexp_cgf, zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
  rw [hpow, mul_comm]

/-- **Wald's Exponential Martingale Identity (bounded stopping time).** For mutually independent
identically distributed observations `X` with finite moment generating function at `θ`, cumulant
generating function `cgf (X 0) μ θ = Real.log (mgf (X 0) μ θ)`, and a bounded stopping time
`τ ≤ N` for `prefixFiltration X hX`,
`∫ ω, Real.exp (θ * stoppedPartialSum X τ ω -
  (Nat.cast ((τ ω).untopD 0) : ℝ) * cgf (X 0) μ θ) ∂μ = 1`. -/
theorem wald_exponential_martingale_identity_of_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    {θ : ℝ} {N : ℕ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) μ)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ) (hbdd : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    ∫ ω, Real.exp (θ * stoppedPartialSum X τ ω -
        (Nat.cast ((τ ω).untopD 0) : ℝ) * cgf (X 0) μ θ) ∂μ = 1 := by
  have hae : (fun ω ↦ Real.exp (θ * stoppedPartialSum X τ ω -
      (Nat.cast ((τ ω).untopD 0) : ℝ) * cgf (X 0) μ θ)) =ᵐ[μ]
      stoppedValue (waldExpProcess X θ (mgf (X 0) μ θ)) τ :=
    ae_of_all μ fun ω ↦ exp_cgf_eq_waldExpProcess_at_ne_top hX0_exp
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hbdd ω))
  rw [integral_congr_ae hae]
  have hmart := martingale_waldExpProcess_of_indep
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    (hindep.indep_prefixFiltration hX) hident hX0_exp
  simpa only [waldExpProcess_zero, integral_const, probReal_univ, one_smul] using
    hmart.expected_stoppedValue_eq_zero hτ hbdd

/-- **Wald's Exponential Martingale Identity (unbounded stopping time under tilt guard).** For
mutually independent identically distributed observations `X` with finite MGF `1 ≤ mgf (X 0) μ θ`,
almost-surely finite `prefixFiltration` stopping time `τ`, and uniform upper tilt bound
`θ * stoppedPartialSum X (fun ω' ↦ min (τ ω') n) ω ≤ B` a.s.,
`∫ ω, Real.exp (θ * stoppedPartialSum X τ ω -
  (Nat.cast ((τ ω).untopD 0) : ℝ) * cgf (X 0) μ θ) ∂μ = 1`. -/
theorem wald_exponential_martingale_identity {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {θ : ℝ}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX0_exp : Integrable (fun ω ↦ Real.exp (θ * X 0 ω)) μ)
    (hmgf_ge_one : 1 ≤ mgf (X 0) μ θ)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hbdd : ∃ B : ℝ, ∀ n : ℕ, ∀ᵐ ω ∂μ,
      θ * stoppedPartialSum X (fun ω' ↦ min (τ ω') n) ω ≤ B) :
    ∫ ω, Real.exp (θ * stoppedPartialSum X τ ω -
        (Nat.cast ((τ ω).untopD 0) : ℝ) * cgf (X 0) μ θ) ∂μ = 1 := by
  have hae : (fun ω ↦ Real.exp (θ * stoppedPartialSum X τ ω -
      (Nat.cast ((τ ω).untopD 0) : ℝ) * cgf (X 0) μ θ)) =ᵐ[μ]
      stoppedValue (waldExpProcess X θ (mgf (X 0) μ θ)) τ := by
    filter_upwards [hτ_fin] with ω hfin
    exact exp_cgf_eq_waldExpProcess_at_ne_top hX0_exp hfin
  rw [integral_congr_ae hae]
  exact integral_stoppedValue_waldExpProcess_of_iIndepFun hX hindep hident hX0_exp hmgf_ge_one
    hτ hτ_fin hbdd

/-- **Non-degenerate joint witness** exhibiting both (a) a nontrivial independent nonnegative
instance where the Samuel-Cahn mean-threshold rule achieves the `1 / 2`-prophet lower bound with
strictly positive `∫ finMax`, and (b) a nontrivial i.i.d. sequence and non-constant bounded
stopping time satisfying all three Wald stopped-sum identities (`wald_first_identity_stoppedSum`,
`wald_second_variance_identity`, and `wald_exponential_martingale_identity`). -/
theorem exists_nondegenerate_prophet_and_wald_witness :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → ℝ),
        (∀ j, Measurable (X j)) ∧ (∀ j ω, 0 ≤ X j ω) ∧ (∀ j, Integrable (X j) μ) ∧
        iIndepFun (fun j : Fin 2 ↦ X j) μ ∧ 0 < ∫ ω, finMax X 2 ω ∂μ ∧
        (1 / 2 : ℝ) * ∫ ω, finMax X 2 ω ∂μ ≤
          ∫ ω, stoppedValue X
            (firstExceedanceTime X 2 (fun _ ↦ prophetMeanThreshold μ X 2)) ω ∂μ) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (Y : ℕ → Ω → ℝ) (hY : ∀ k, Measurable (Y k))
        (τ : Ω → WithTop ℕ),
        iIndepFun Y μ ∧ (∀ k, IdentDistrib (Y k) (Y 0) μ μ) ∧
        IsStoppingTime (prefixFiltration Y hY) τ ∧ (∃ ω₁ ω₂, τ ω₁ ≠ τ ω₂) ∧
        ∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ = 3 / 2 ∧
        ∫ ω, stoppedPartialSum Y τ ω ∂μ =
          (∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * ∫ ω, Y 0 ω ∂μ ∧
        ∫ ω, (stoppedPartialSum Y τ ω -
            (Nat.cast ((τ ω).untopD 0) : ℝ) * ∫ ω', Y 0 ω' ∂μ) ^ 2 ∂μ =
          (∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂μ) * variance (Y 0) μ ∧
        ∫ ω, Real.exp (1 * stoppedPartialSum Y τ ω -
          (Nat.cast ((τ ω).untopD 0) : ℝ) * cgf (Y 0) μ 1) ∂μ = 1) := by
  let coin : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have : IsProbabilityMeasure coin := by dsimp [coin]; infer_instance
  have hcoin_int : ∀ f : Bool → ℝ, ∫ b, f b ∂coin = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false :=
    fun f ↦ by simp [coin, integral_bernoulliMeasure]; norm_num
  refine ⟨?_, ?_⟩
  · let X : ℕ → Bool → ℝ :=
      fun k ω ↦ if k = 0 then 1 else if k = 1 then (if ω then 2 else 0) else 0
    have hXm : ∀ j, Measurable (X j) := fun _ ↦ Measurable.of_discrete
    have hXnn : ∀ j ω, 0 ≤ X j ω := fun j ω ↦ by
      dsimp [X]; split_ifs <;> norm_num
    have hXi : ∀ j, Integrable (X j) coin := fun _ ↦ Integrable.of_finite
    have hind : iIndepFun (fun j : Fin 2 ↦ X j) coin :=
      iIndepFun_const_zero_pair (c := 1) fun _ ↦ rfl
    have hmax_val : ∀ ω : Bool, finMax X 2 ω = if ω then 2 else 1 := fun ω ↦ by
      have h2 : finMax X 2 ω = max (X 0 ω) (X 1 ω) := by
        simpa [finMax_one] using finMax_succ X (n := 1) Nat.one_pos ω
      rw [h2]; dsimp [X]; cases ω <;> norm_num
    have hmax_pos : 0 < ∫ ω, finMax X 2 ω ∂coin := by
      simp_rw [hmax_val]; rw [hcoin_int]; norm_num
    exact ⟨Bool, inferInstance, inferInstance, coin, inferInstance, X, hXm, hXnn, hXi, hind,
      hmax_pos, (prophet_threshold_half_bound Nat.zero_lt_two (fun j _ ↦ hXm j)
        (fun j _ ↦ ae_of_all coin (hXnn j)) (fun j _ ↦ hXi j) hind).1⟩
  · let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ coin)
    let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
    let Y : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ φ (ω k)
    have hφ_meas : Measurable φ := Measurable.of_discrete
    have hY : ∀ k, Measurable (Y k) := fun k ↦ hφ_meas.comp (measurable_pi_apply k)
    have hmap : ∀ k, P.map (fun ω : ℕ → Bool ↦ ω k) = coin :=
      fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ coin) k
    have hind : iIndepFun Y P :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ coin) (X := fun _ ↦ φ) (fun _ ↦ hφ_meas)
    have hident : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k ↦
      (IdentDistrib.mk (measurable_pi_apply k).aemeasurable
        (measurable_pi_apply 0).aemeasurable ((hmap k).trans (hmap 0).symm)).comp hφ_meas
    have hY0_L2 : MemLp (Y 0) 2 P := MemLp.of_bound (hY 0).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; dsimp [Y, φ]; cases ω 0 <;> norm_num)
    have hY0_exp : Integrable (fun ω ↦ Real.exp (1 * Y 0 ω)) P :=
      Integrable.of_bound
        ((Real.measurable_exp.comp ((hY 0).const_mul 1)).aestronglyMeasurable)
        (Real.exp 1) (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (by dsimp [Y, φ]; cases ω 0 <;> norm_num))
    let τ₀ : (ℕ → Bool) → ℕ := fun ω ↦ if ω 0 then 1 else 2
    let τ : (ℕ → Bool) → WithTop ℕ := fun ω ↦ (τ₀ ω : WithTop ℕ)
    have hτ : IsStoppingTime (prefixFiltration Y hY) τ := fun n ↦ match n with
      | 0 => show MeasurableSet[prefixFiltration Y hY 0] {ω | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} from by
          rw [show {ω : ℕ → Bool | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, τ]
            exact not_le_of_gt (WithTop.coe_lt_coe.mpr (by dsimp [τ₀]; split_ifs <;> omega))]
          exact @MeasurableSet.empty _ (prefixFiltration Y hY 0)
      | 1 => show MeasurableSet[prefixFiltration Y hY 1] {ω | τ ω ≤ ((1 : ℕ) : WithTop ℕ)} from by
          rw [show {ω : ℕ → Bool | τ ω ≤ ((1 : ℕ) : WithTop ℕ)} = Y 0 ⁻¹' {1} by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, τ, τ₀, Y,
              φ]
            cases ω 0 <;> norm_num]
          exact measurable_prefixFiltration_succ Y hY 0 (measurableSet_singleton 1)
      | n + 2 => show MeasurableSet[prefixFiltration Y hY (n + 2)]
          {ω | τ ω ≤ ((n + 2 : ℕ) : WithTop ℕ)} from by
          rw [show {ω : ℕ → Bool | τ ω ≤ ((n + 2 : ℕ) : WithTop ℕ)} = Set.univ by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, τ]
            exact WithTop.coe_le_coe.mpr (by dsimp [τ₀]; split_ifs <;> omega)]
          exact @MeasurableSet.univ _ (prefixFiltration Y hY (n + 2))
    have hτ_bdd : ∀ ω, τ ω ≤ ((2 : ℕ) : WithTop ℕ) :=
      fun ω ↦ WithTop.coe_le_coe.mpr (by dsimp [τ₀]; split_ifs <;> omega)
    have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
      ae_of_all P fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_bdd ω)
    have hτ_int : Integrable (fun ω ↦ (Nat.cast ((τ ω).untopD 0) : ℝ)) P :=
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun x : WithTop ℕ ↦ (Nat.cast (x.untopD 0) : ℝ))).comp
          hτ.measurable').aestronglyMeasurable 2 (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          change ((τ₀ ω : ℕ) : ℝ) ≤ 2
          dsimp [τ₀]; split_ifs <;> norm_num)
    have hτ_exp : ∫ ω, (Nat.cast ((τ ω).untopD 0) : ℝ) ∂P = 3 / 2 := by
      let ψ : Bool → ℝ := fun b ↦ if b then 1 else 2
      rw [show (fun ω : ℕ → Bool ↦ (Nat.cast ((τ ω).untopD 0) : ℝ)) = fun ω ↦ ψ (ω 0) from
          funext fun ω ↦ by
            change ((τ₀ ω : ℕ) : ℝ) = ψ (ω 0); dsimp [τ₀, ψ]; cases ω 0 <;> norm_num,
        ← integral_map (measurable_pi_apply 0).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable, hmap 0, hcoin_int]
      dsimp [ψ]; norm_num
    refine ⟨ℕ → Bool, inferInstance, inferInstance, P, inferInstance, Y, hY, τ, hind, hident, hτ,
      ⟨fun _ ↦ true, fun _ ↦ false, by simp [τ, τ₀]⟩, hτ_exp,
      wald_first_identity_stoppedSum hY hind hident (hY0_L2.integrable one_le_two) hτ hτ_fin hτ_int,
      wald_second_variance_identity hY hind hident hY0_L2 hτ hτ_fin hτ_int,
      wald_exponential_martingale_identity_of_le hY hind hident hY0_exp hτ hτ_bdd⟩

end WaldStoppedSums

end ProbabilityTheory.SnellProphet
