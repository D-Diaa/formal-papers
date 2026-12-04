/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Time-Averaged Occupation Measures and Infinitesimal Invariance for Stochastic Approximation

This module develops time-averaged Dirac occupation measures along algorithmic step-size clocks,
Portmanteau support preservation for closed graphs, and almost-sure infinitesimal invariance
(closed-measure identities) via second-order Taylor expansions and martingale tail bounds:

1. **Time-averaged occupation measures** (`ProbabilityTheory.timeAveragedOccupation`): pushforward
   of normalized Lebesgue measure on `(0, T]` under the piecewise-constant index map
   `s ↦ w (stepClockIndex a s)`, Bochner integral formulas on `[0, T]` and at algorithmic clock
   times `stepClock a n` (`ProbabilityTheory.integral_timeAveragedOccupation_eq`,
   `ProbabilityTheory.integral_timeAveragedOccupation_stepClock_eq`).
2. **Weak limit-point support and test-function vanishing**
   (`ProbabilityTheory.measure_eq_one_of_mapClusterPt_timeAveragedOccupation`,
   `ProbabilityTheory.integral_eq_zero_of_mapClusterPt_timeAveragedOccupation`): Portmanteau
   support concentration on closed sets containing the trajectory and vanishing of weak limit-point
   expectations from algorithmic-clock Cesàro convergence.
3. **Second-order Taylor bound and almost-sure closed-measure identity**
   (`ProbabilityTheory.norm_sub_sub_fderiv_le_of_contDiff`,
   `ProbabilityTheory.ae_summable_sq_step_mul_norm_noise_sq_on_event`,
   `ProbabilityTheory.ae_tendsto_closedMeasurePairing_stepClock_zero`): quadratic remainder bound
   for `C^2` test functions with bounded second derivative, almost-sure square-weighted noise
   summability on bounded-iterate events, and almost-sure vanishing of the averaged directional
   derivative pairing along stochastic recursive inclusion iterates.

## Main declarations

- `ProbabilityTheory.timeAveragedOccupation`, `ProbabilityTheory.timeAveragedOccupation_def`,
  `ProbabilityTheory.integral_timeAveragedOccupation_eq`,
  `ProbabilityTheory.integral_timeAveragedOccupation_stepClock_eq`.
- `ProbabilityTheory.measure_eq_one_of_mapClusterPt_timeAveragedOccupation`,
  `ProbabilityTheory.integral_eq_zero_of_mapClusterPt_timeAveragedOccupation`.
- `ProbabilityTheory.norm_sub_sub_fderiv_le_of_contDiff`,
  `ProbabilityTheory.ae_summable_sq_step_mul_norm_noise_sq_on_event`,
  `ProbabilityTheory.ae_tendsto_closedMeasurePairing_stepClock_zero`.
-/

open Filter Finset intervalIntegral MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-! ## 1. Time-Averaged Occupation Measures -/

section OccupationBasic

variable {S : Type*} [MeasurableSpace S]

private lemma measurable_stepClockIndex (a : ℕ → ℝ) : Measurable (stepClockIndex a) := by
  classical
  refine measurable_to_countable fun t₀ : ℝ ↦ ?_
  set n : ℕ := stepClockIndex a t₀
  clear_value n
  by_cases hn0 : n = 0
  · subst hn0
    have hpre : stepClockIndex a ⁻¹' ({0} : Set ℕ) =
        Set.Iic 0 ∪ (Set.Ioi 0 ∩ {t : ℝ | ∀ m : ℕ, stepClock a (m + 1) ≤ t} ∪
          (Set.Ioi 0 ∩ Set.Iio (stepClock a 1))) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, stepClockIndex_def, Set.mem_union,
        Set.mem_Iic, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Iio]
      split_ifs with h
      · rw [Nat.find_eq_zero]
        constructor
        · intro h0
          by_cases hneg : t ≤ 0
          · exact Or.inl hneg
          · exact Or.inr (Or.inr ⟨lt_of_not_ge hneg, h0⟩)
        · rintro (hneg | ⟨_, hall⟩ | ⟨_, hlt1⟩)
          · exact (not_lt_of_ge hneg h.1).elim
          · obtain ⟨m, hm⟩ := h.2
            exact (not_lt_of_ge (hall m) hm).elim
          · exact hlt1
      · push Not at h
        constructor
        · intro _
          by_cases hneg : t ≤ 0
          · exact Or.inl hneg
          · have hpos : 0 < t := lt_of_not_ge hneg
            exact Or.inr (Or.inl ⟨hpos, h hpos⟩)
        · intro _; rfl
    rw [hpre]
    refine measurableSet_Iic.union
      (MeasurableSet.union ?_ (measurableSet_Ioi.inter measurableSet_Iio))
    have heq : {t : ℝ | ∀ m : ℕ, stepClock a (m + 1) ≤ t} =
        ⋂ m : ℕ, Set.Ici (stepClock a (m + 1)) := by
      ext t; simp
    rw [heq]
    exact measurableSet_Ioi.inter (MeasurableSet.iInter fun _ ↦ measurableSet_Ici)
  · have hpre : stepClockIndex a ⁻¹' ({n} : Set ℕ) =
        (Set.Ioi 0 ∩ Set.Iio (stepClock a (n + 1))) \
          ⋃ k < n, Set.Iio (stepClock a (k + 1)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, stepClockIndex_def, Set.mem_sdiff,
        Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_iUnion, exists_prop]
      split_ifs with h
      · rw [Nat.find_eq_iff]
        constructor
        · intro ⟨hn_lt, hmin⟩
          refine ⟨⟨h.1, hn_lt⟩, ?_⟩
          rintro ⟨k, hkn, hk_lt⟩
          exact hmin k hkn hk_lt
        · rintro ⟨⟨_, hn_lt⟩, hno⟩
          refine ⟨hn_lt, fun k hkn hk_lt ↦ hno ⟨k, hkn, hk_lt⟩⟩
      · constructor
        · intro h0; exact (hn0 h0.symm).elim
        · rintro ⟨⟨hpos, hn_lt⟩, _⟩
          exact (h ⟨hpos, ⟨n, hn_lt⟩⟩).elim
    rw [hpre]
    exact (measurableSet_Ioi.inter measurableSet_Iio).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_Iio)

private lemma stepClockIndex_lt_of_lt_stepClock {t : ℝ} (ht_pos : 0 < t) {a : ℕ → ℝ} {m : ℕ}
    (htm : t < stepClock a m) : stepClockIndex a t < m := by
  classical
  cases m with
  | zero => rw [stepClock_zero] at htm; linarith
  | succ k =>
    have hex : ∃ j : ℕ, t < stepClock a (j + 1) := ⟨k, htm⟩
    have heq : stepClockIndex a t = Nat.find hex := by
      rw [stepClockIndex_def, dite_eq_left ⟨ht_pos, hex⟩]
    rw [heq]
    exact Nat.lt_succ_of_le (Nat.find_min' hex htm)

private lemma isProbabilityMeasure_normalizedIoc {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)) := by
  refine ⟨?_⟩
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top

/-- For `T > 0`, pushing forward normalized Lebesgue measure on `(0, T]` along
`s ↦ w (stepClockIndex a s)` yields a probability measure on `S`. -/
public theorem isProbabilityMeasure_map_normalizedIoc (a : ℕ → ℝ) (w : ℕ → S)
    {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure
      (((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map
        fun s ↦ w (stepClockIndex a s)) := by
  let : IsProbabilityMeasure ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)) :=
    isProbabilityMeasure_normalizedIoc hT
  have hf_meas : Measurable fun s ↦ w (stepClockIndex a s) :=
    (measurable_from_nat (f := w)).comp (measurable_stepClockIndex a)
  refine ⟨?_⟩
  rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

/-- The **time-averaged occupation measure** on a measurable space `S` along step sizes
`a : ℕ → ℝ` and trajectory values `w : ℕ → S`: for `T > 0`, the pushforward of normalized Lebesgue
measure on `(0, T]` under `s ↦ w (stepClockIndex a s)`, and `Measure.dirac (w 0)` for `T ≤ 0`. -/
@[expose]
public noncomputable def timeAveragedOccupation (a : ℕ → ℝ) (w : ℕ → S) (T : ℝ) :
    ProbabilityMeasure S :=
  if hT : 0 < T then
    ⟨((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map fun s ↦ w (stepClockIndex a s),
      isProbabilityMeasure_map_normalizedIoc a w hT⟩
  else
    ⟨Measure.dirac (w 0), Measure.dirac.isProbabilityMeasure⟩

/-- Definitional unfolding of `ProbabilityTheory.timeAveragedOccupation`. -/
public theorem timeAveragedOccupation_def (a : ℕ → ℝ) (w : ℕ → S) (T : ℝ) :
    timeAveragedOccupation a w T =
      if hT : 0 < T then
        ⟨((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map fun s ↦ w (stepClockIndex a s),
          isProbabilityMeasure_map_normalizedIoc a w hT⟩
      else
        ⟨Measure.dirac (w 0), Measure.dirac.isProbabilityMeasure⟩ :=
  rfl

private lemma integral_timeAveragedOccupation_of_ae_bound (a : ℕ → ℝ) (w : ℕ → S)
    {T : ℝ} (hT : 0 < T) {φ : S → ℝ} (hφ_meas : Measurable φ)
    {C : ℝ} (hφ_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ‖φ (w (stepClockIndex a s))‖ ≤ C) :
    ∫ x, φ x ∂(timeAveragedOccupation a w T) =
      T⁻¹ * ∫ s in (0 : ℝ)..T, φ (w (stepClockIndex a s)) := by
  have hmap : (timeAveragedOccupation a w T : Measure S) =
      ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map
        fun s ↦ w (stepClockIndex a s) := by
    simp [timeAveragedOccupation_def, hT]
  have hf_meas : Measurable fun s ↦ w (stepClockIndex a s) :=
    (measurable_from_nat (f := w)).comp (measurable_stepClockIndex a)
  have hφ_int_map : Integrable φ
      (((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map
        fun s ↦ w (stepClockIndex a s)) := by
    let : IsProbabilityMeasure
        (((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map
          fun s ↦ w (stepClockIndex a s)) :=
      isProbabilityMeasure_map_normalizedIoc a w hT
    refine Integrable.of_bound hφ_meas.aestronglyMeasurable C ?_
    rw [ae_map_iff hf_meas.aemeasurable (measurableSet_le hφ_meas.norm measurable_const),
      ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    exact Or.inr (ae_iff.mp hφ_ae)
  rw [hmap, integral_map hf_meas.aemeasurable hφ_int_map.aestronglyMeasurable,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le,
    smul_eq_mul, intervalIntegral.integral_of_le hT.le]

/-- For `T > 0` and any measurable function `φ : S → ℝ` bounded along `w`, integration against
`timeAveragedOccupation a w T` equals `T⁻¹ * ∫ s in (0 : ℝ)..T, φ (w (stepClockIndex a s))`. -/
public theorem integral_timeAveragedOccupation_eq (a : ℕ → ℝ) (w : ℕ → S) {T : ℝ} (hT : 0 < T)
    {φ : S → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ k : ℕ, ‖φ (w k)‖ ≤ C) :
    ∫ x, φ x ∂(timeAveragedOccupation a w T) =
      T⁻¹ * ∫ s in (0 : ℝ)..T, φ (w (stepClockIndex a s)) :=
  let ⟨_, hC⟩ := hφ_bdd
  integral_timeAveragedOccupation_of_ae_bound a w hT hφ_meas
    (ae_of_all _ fun s ↦ hC (stepClockIndex a s))

private lemma intervalIntegrable_stepClock_piecewise {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (g : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (fun s ↦ g (stepClockIndex a s)) volume 0 (stepClock a n) := by
  have h0n : (0 : ℝ) ≤ stepClock a n := stepClock_nonneg (fun k ↦ (ha_pos k).le) n
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ ∑ k ∈ Finset.range n, ‖g k‖)
    intervalIntegrable_const
    ((measurable_from_nat (f := g)).comp (measurable_stepClockIndex a)).aestronglyMeasurable ?_
  change ∀ᵐ s ∂(volume.restrict (uIoc 0 (stepClock a n))),
    ‖g (stepClockIndex a s)‖ ≤ ∑ k ∈ Finset.range n, ‖g k‖
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le h0n]
  have hne_end : ∀ᵐ s : ℝ ∂volume, s ≠ stepClock a n := by
    rw [ae_iff]; simp
  filter_upwards [hne_end] with s hne hs
  have hk_lt : stepClockIndex a s < n :=
    stepClockIndex_lt_of_lt_stepClock hs.1 (lt_of_le_of_ne hs.2 hne)
  exact Finset.single_le_sum (f := fun k ↦ ‖g k‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr hk_lt)

private lemma intervalIntegral_stepClock_piecewise {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (g : ℕ → ℝ) (n : ℕ) :
    ∫ s in (0 : ℝ)..(stepClock a n), g (stepClockIndex a s) =
      ∑ k ∈ Finset.range n, a k * g k := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hmm1 : stepClock a m ≤ stepClock a (m + 1) :=
      (stepClock_strictMono ha_pos (Nat.lt_succ_self m)).le
    have h0m : (0 : ℝ) ≤ stepClock a m := stepClock_nonneg (fun k ↦ (ha_pos k).le) m
    have h0m1 : (0 : ℝ) ≤ stepClock a (m + 1) := stepClock_nonneg (fun k ↦ (ha_pos k).le) (m + 1)
    have hint1 := intervalIntegrable_stepClock_piecewise ha_pos g m
    have hint2 : IntervalIntegrable (fun s ↦ g (stepClockIndex a s)) volume
        (stepClock a m) (stepClock a (m + 1)) :=
      (intervalIntegrable_stepClock_piecewise ha_pos g (m + 1)).mono_set
        (by rw [uIcc_of_le hmm1, uIcc_of_le h0m1]; exact Set.Icc_subset_Icc_left h0m)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih, Finset.sum_range_succ]
    congr 1
    have hcongr : ∫ s in (stepClock a m)..(stepClock a (m + 1)), g (stepClockIndex a s) =
        ∫ _ in (stepClock a m)..(stepClock a (m + 1)), g m := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hmm1]
      have hne_end : ∀ᵐ s : ℝ ∂volume, s ≠ stepClock a (m + 1) := by
        rw [ae_iff]; simp
      filter_upwards [hne_end] with s hne hs
      have hlt : s < stepClock a (m + 1) := lt_of_le_of_ne hs.2 hne
      rw [stepClockIndex_eq_of_mem_Ico ha_pos ⟨hs.1.le, hlt⟩]
    rw [hcongr, intervalIntegral.integral_const, stepClock_succ, add_sub_cancel_left, smul_eq_mul]

/-- At an algorithmic clock instant `T = stepClock a n` (`n ≥ 1`) for positive step sizes `a`,
the occupation expectation of `φ` equals the step-weighted average
`(∑ k ∈ Finset.range n, a k * φ (w k)) / (∑ k ∈ Finset.range n, a k)`. -/
theorem integral_timeAveragedOccupation_stepClock_eq {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (w : ℕ → S) {n : ℕ} (hn : 1 ≤ n) {φ : S → ℝ} (hφ_meas : Measurable φ) :
    ∫ x, φ x ∂(timeAveragedOccupation a w (stepClock a n)) =
      (∑ k ∈ Finset.range n, a k * φ (w k)) / (∑ k ∈ Finset.range n, a k) := by
  have hT : 0 < stepClock a n := by
    simpa only [stepClock_zero] using stepClock_strictMono ha_pos (Nat.zero_lt_of_lt hn)
  have hφ_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 (stepClock a n))),
      ‖φ (w (stepClockIndex a s))‖ ≤ ∑ k ∈ Finset.range n, ‖φ (w k)‖ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne_end : ∀ᵐ s : ℝ ∂volume, s ≠ stepClock a n := by
      rw [ae_iff]; simp
    filter_upwards [hne_end] with s hne hs
    have hlt : stepClockIndex a s < n :=
      stepClockIndex_lt_of_lt_stepClock hs.1 (lt_of_le_of_ne hs.2 hne)
    exact Finset.single_le_sum (f := fun j ↦ ‖φ (w j)‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hlt)
  rw [integral_timeAveragedOccupation_of_ae_bound a w hT hφ_meas hφ_ae,
    intervalIntegral_stepClock_piecewise ha_pos (fun k ↦ φ (w k)) n,
    stepClock_def, div_eq_inv_mul, mul_comm]

end OccupationBasic

/-! ## 2. Weak Limit-Point Support and Test-Function Vanishing -/

section OccupationPortmanteau

variable {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [OpensMeasurableSpace S]

/-- **Portmanteau support preservation**: if `w k ∈ G` for all `k` where `G` is closed, then every
weak limit point `μStar : ProbabilityMeasure S` of `timeAveragedOccupation a w` as `T → +∞`
assigns full mass `(μStar : Measure S) G = 1` to `G`. -/
theorem measure_eq_one_of_mapClusterPt_timeAveragedOccupation
    [HasOuterApproxClosed S] (a : ℕ → ℝ) {w : ℕ → S} {G : Set S}
    (hG_closed : IsClosed G) (hwG : ∀ k : ℕ, w k ∈ G)
    {μStar : ProbabilityMeasure S}
    (hclust : MapClusterPt μStar atTop (timeAveragedOccupation a w)) :
    (μStar : Measure S) G = 1 := by
  let F : Filter (ProbabilityMeasure S) :=
    𝓝 μStar ⊓ Filter.map (timeAveragedOccupation a w) atTop
  have hF_neBot : F.NeBot := hclust
  have hF_tendsto : Tendsto (fun μ : ProbabilityMeasure S ↦ μ.toFiniteMeasure) F
      (𝓝 μStar.toFiniteMeasure) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.mono_left inf_le_left
  have hlimsup : Filter.limsup (fun μ : ProbabilityMeasure S ↦ (μ : Measure S) G) F ≤
      (μStar : Measure S) G :=
    FiniteMeasure.limsup_measure_closed_le_of_tendsto hF_tendsto hG_closed
  have hev_one : ∀ᶠ μ : ProbabilityMeasure S in F, (μ : Measure S) G = 1 := by
    refine Filter.mem_inf_of_right (Filter.mem_map.mpr ?_)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T (hT : 0 < T)
    change (timeAveragedOccupation a w T : Measure S) G = 1
    have hmap : (timeAveragedOccupation a w T : Measure S) =
        ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)).map
          fun s ↦ w (stepClockIndex a s) := by
      simp [timeAveragedOccupation_def, hT]
    have hf_meas : Measurable fun s ↦ w (stepClockIndex a s) :=
      (measurable_from_nat (f := w)).comp (measurable_stepClockIndex a)
    have hpre : (fun s ↦ w (stepClockIndex a s)) ⁻¹' G = Set.univ := by
      ext s; simp [hwG]
    rw [hmap, Measure.map_apply hf_meas hG_closed.measurableSet, hpre]
    let : IsProbabilityMeasure ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)) :=
      isProbabilityMeasure_normalizedIoc hT
    exact measure_univ
  have hlim_one : Filter.limsup (fun μ : ProbabilityMeasure S ↦ (μ : Measure S) G) F = 1 :=
    (tendsto_const_nhds.congr' (hev_one.mono fun _ h ↦ h.symm)).limsup_eq
  rw [hlim_one] at hlimsup
  exact le_antisymm prob_le_one hlimsup

/-- **Weak limit-point expectation vanishing**: if `a` is positive, non-summable, and vanishes at
infinity, and `∫ x, φ x ∂(timeAveragedOccupation a w (stepClock a n)) → 0` for a bounded continuous
function `φ : S →ᵇ ℝ`, then `∫ x, φ x ∂μStar = 0` for every weak limit point `μStar`. -/
theorem integral_eq_zero_of_mapClusterPt_timeAveragedOccupation
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_div : ¬ Summable a)
    (ha_zero : Tendsto a atTop (𝓝 0)) (w : ℕ → S) (φ : S →ᵇ ℝ)
    (hlim_clock : Tendsto (fun n ↦ ∫ x, φ x ∂(timeAveragedOccupation a w (stepClock a n)))
      atTop (𝓝 0))
    {μStar : ProbabilityMeasure S}
    (hclust : MapClusterPt μStar atTop (timeAveragedOccupation a w)) :
    ∫ x, φ x ∂μStar = 0 := by
  have hT_lim : Tendsto (fun T : ℝ ↦ ∫ x, φ x ∂(timeAveragedOccupation a w T)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hlim_clock ha_zero ⊢
    intro ε hε
    let C : ℝ := ‖φ‖ + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨N₁, hN₁⟩ := hlim_clock (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := ha_zero (ε / (3 * C)) (by positivity)
    let N : ℕ := max N₁ N₂
    refine ⟨max (stepClock a N + 1) (stepClock a 1 + 1), fun T hT ↦ ?_⟩
    have hT_ge_1 : 1 ≤ T := by
      have h0N : 0 ≤ stepClock a N := stepClock_nonneg (fun k ↦ (ha_pos k).le) N
      linarith [le_max_left (stepClock a N + 1) (stepClock a 1 + 1)]
    have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge_1
    let n : ℕ := stepClockIndex a T
    have hn_spec := stepClockIndex_spec ha_pos ha_div hT_pos
    have hn_ge_N : N ≤ n := by
      by_contra hlt
      push Not at hlt
      have hle : stepClock a (n + 1) ≤ stepClock a N :=
        (stepClock_strictMono ha_pos).monotone (Nat.succ_le_of_lt hlt)
      linarith [hn_spec.2, le_max_left (stepClock a N + 1) (stepClock a 1 + 1)]
    have hn_pos : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
      have : stepClock a (n + 1) = stepClock a 1 := by simp [hn0]
      linarith [hn_spec.2, le_max_right (stepClock a N + 1) (stepClock a 1 + 1)]
    have htn_pos : 0 < stepClock a n := by
      simpa only [stepClock_zero] using stepClock_strictMono ha_pos hn_pos
    have hφ_bdd : ∃ B : ℝ, ∀ k : ℕ, ‖φ (w k)‖ ≤ B := ⟨‖φ‖, fun k ↦ φ.norm_coe_le_norm (w k)⟩
    rw [integral_timeAveragedOccupation_eq a w hT_pos φ.continuous.measurable hφ_bdd]
    have hclock_eq := integral_timeAveragedOccupation_eq a w htn_pos φ.continuous.measurable hφ_bdd
    have h0n : 0 ≤ stepClock a n := stepClock_nonneg (fun k ↦ (ha_pos k).le) n
    have h0n1 : 0 ≤ stepClock a (n + 1) := stepClock_nonneg (fun k ↦ (ha_pos k).le) (n + 1)
    have hint_split : ∫ s in (0 : ℝ)..T, φ (w (stepClockIndex a s)) =
        (∫ s in (0 : ℝ)..(stepClock a n), φ (w (stepClockIndex a s))) +
          ∫ s in (stepClock a n)..T, φ (w (stepClockIndex a s)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_stepClock_piecewise ha_pos (fun k ↦ φ (w k)) n)
        ((intervalIntegrable_stepClock_piecewise ha_pos (fun k ↦ φ (w k)) (n + 1)).mono_set
          (by rw [uIcc_of_le hn_spec.1, uIcc_of_le h0n1]
              exact Set.Icc_subset_Icc h0n hn_spec.2.le))).symm
    have htail_bound : ‖∫ s in (stepClock a n)..T, φ (w (stepClockIndex a s))‖ ≤
        ‖φ‖ * (T - stepClock a n) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖φ‖) fun s _ ↦
        φ.norm_coe_le_norm _).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hn_spec.1)]
    have hT_sub_le : T - stepClock a n ≤ a n := by linarith [hn_spec.2, stepClock_succ a n]
    have han_lt : a n < ε / (3 * C) := by
      simpa [Real.dist_eq, abs_of_pos (ha_pos n)] using hN₂ n ((le_max_right N₁ N₂).trans hn_ge_N)
    have h1 : ‖∫ x, φ x ∂(timeAveragedOccupation a w (stepClock a n))‖ < ε / 3 := by
      simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn_ge_N)
    rw [Real.dist_eq, sub_zero, hint_split, mul_add]
    have hdecomp : T⁻¹ * (∫ s in (0 : ℝ)..(stepClock a n), φ (w (stepClockIndex a s))) =
        (stepClock a n / T) * ∫ x, φ x ∂(timeAveragedOccupation a w (stepClock a n)) := by
      rw [hclock_eq, div_eq_mul_inv]
      field_simp [hT_pos.ne', htn_pos.ne']
    rw [hdecomp]
    calc ‖(stepClock a n / T) * ∫ x, φ x ∂(timeAveragedOccupation a w (stepClock a n)) +
          T⁻¹ * ∫ s in (stepClock a n)..T, φ (w (stepClockIndex a s))‖
        ≤ ‖(stepClock a n / T) * ∫ x, φ x ∂(timeAveragedOccupation a w (stepClock a n))‖ +
            ‖T⁻¹ * ∫ s in (stepClock a n)..T, φ (w (stepClockIndex a s))‖ := norm_add_le _ _
      _ ≤ 1 * (ε / 3) + T⁻¹ * (‖φ‖ * (T - stepClock a n)) := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (div_nonneg htn_pos.le hT_pos.le),
            Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le)]
          refine add_le_add
            (mul_le_mul ((div_le_one hT_pos).mpr hn_spec.1) h1.le (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left htail_bound (inv_nonneg.mpr hT_pos.le))
      _ ≤ ε / 3 + C * a n := by
          have hinv1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT_ge_1
          have hmul : T⁻¹ * (‖φ‖ * (T - stepClock a n)) ≤ C * a n := by
            calc T⁻¹ * (‖φ‖ * (T - stepClock a n))
                ≤ 1 * (‖φ‖ * a n) := mul_le_mul hinv1
                  (mul_le_mul_of_nonneg_left hT_sub_le (norm_nonneg _))
                  (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hn_spec.1)) zero_le_one
              _ ≤ C * a n := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 1 by norm_num])
                    (ha_pos n).le
          linarith
      _ < ε / 3 + C * (ε / (3 * C)) := by gcongr
      _ = 2 * ε / 3 := by field_simp [hC_pos.ne']; ring
      _ < ε := by linarith
  let F : Filter (ProbabilityMeasure S) := 𝓝 μStar ⊓ Filter.map (timeAveragedOccupation a w) atTop
  have hF_neBot : F.NeBot := hclust
  have hlim1 : Tendsto (fun μ : ProbabilityMeasure S ↦ ∫ x, φ x ∂μ) F (𝓝 (∫ x, φ x ∂μStar)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_id.mono_left inf_le_left)) φ
  have hlim2 : Tendsto (fun μ : ProbabilityMeasure S ↦ ∫ x, φ x ∂μ) F (𝓝 0) :=
    (Filter.tendsto_map' hT_lim).mono_left inf_le_right
  exact tendsto_nhds_unique hlim1 hlim2

end OccupationPortmanteau

/-! ## 3. Second-Order Taylor Bound and Almost-Sure Closed-Measure Identity -/

section TaylorClosedMeasure

/-- **Second-order Taylor remainder bound**: for any `C^2` scalar function `f : E → ℝ` on a real
normed space whose second Fréchet derivative satisfies `‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂` (`0 ≤ C₂`),
the linear approximation error satisfies `‖f (x + Δ) - f x - fderiv ℝ f x Δ‖ ≤ (C₂ / 2) * ‖Δ‖ ^ 2`.
-/
theorem norm_sub_sub_fderiv_le_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {C₂ : ℝ}
    (hC₂ : ∀ x : E, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) (x Δ : E) :
    ‖f (x + Δ) - f x - fderiv ℝ f x Δ‖ ≤ (C₂ / 2) * ‖Δ‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • Δ)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ f (x + t • Δ) Δ
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasFDerivAt f (fderiv ℝ f (x + t • Δ)) (x + t • Δ) :=
      (hf.differentiable (by decide)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ x + s • Δ) Δ t := by
      simpa using ((hasDerivAt_id t).smul_const Δ).const_add x
    exact HasFDerivAt.comp_hasDerivAt t h1 h2
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (iteratedFDeriv ℝ 2 f (x + t • Δ) ![Δ, Δ]) t := fun t ↦ by
    have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at hf
      exact hf.fderiv_right (m := 1) le_rfl
    have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (x + t • Δ)) (x + t • Δ) :=
      (hf1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ x + s • Δ) Δ t := by
      simpa using ((hasDerivAt_id t).smul_const Δ).const_add x
    have h3 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • Δ))
        (fderiv ℝ (fderiv ℝ f) (x + t • Δ) Δ) t := h1.comp_hasDerivAt t h2
    have h4 := h3.clm_apply (hasDerivAt_const t Δ)
    simpa [g', iteratedFDeriv_two_apply] using h4
  have hg'_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t - g' 0‖ ≤ (C₂ * ‖Δ‖ ^ 2) * t := fun t ht ↦ by
    have hbnd : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ‖iteratedFDeriv ℝ 2 f (x + s • Δ) ![Δ, Δ]‖ ≤ C₂ * ‖Δ‖ ^ 2 := fun s _ ↦ by
      calc ‖iteratedFDeriv ℝ 2 f (x + s • Δ) ![Δ, Δ]‖
          ≤ ‖iteratedFDeriv ℝ 2 f (x + s • Δ)‖ * ∏ i : Fin 2, ‖(![Δ, Δ] : Fin 2 → E) i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ C₂ * (‖Δ‖ * ‖Δ‖) := by
            rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            exact mul_le_mul_of_nonneg_right (hC₂ _) (by positivity)
        _ = C₂ * ‖Δ‖ ^ 2 := by ring
    have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg'_deriv s).hasDerivWithinAt) hbnd
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    simpa [Real.norm_of_nonneg ht.1] using hmv
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg'_deriv t).continuousAt
  have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      (hg'_cont.intervalIntegrable 0 1)).symm
  have hsub_int : f (x + Δ) - f x - fderiv ℝ f x Δ = ∫ t in (0 : ℝ)..1, (g' t - g' 0) := by
    have hg1 : g 1 = f (x + Δ) := by simp [g]
    have hg0 : g 0 = f x := by simp [g]
    have hg'0 : g' 0 = fderiv ℝ f x Δ := by simp [g']
    rw [← hg1, ← hg0, ← hg'0, hftc, intervalIntegral.integral_sub
      (hg'_cont.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hsub_int]
  have hquad : ∫ t in (0 : ℝ)..1, (C₂ * ‖Δ‖ ^ 2) * t = (C₂ / 2) * ‖Δ‖ ^ 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (C₂ / 2) * ‖Δ‖ ^ 2 * s ^ 2) ((C₂ * ‖Δ‖ ^ 2) * t) t := fun t _ ↦ by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
        · ext s; simp [sq]
        · ring
      convert hsq.const_mul ((C₂ / 2) * ‖Δ‖ ^ 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
    norm_num
  calc ‖∫ t in (0 : ℝ)..1, (g' t - g' 0)‖
      ≤ ∫ t in (0 : ℝ)..1, (C₂ * ‖Δ‖ ^ 2) * t := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
        exact ae_of_all _ fun t ht ↦ hg'_lip t ⟨ht.1.le, ht.2⟩
    _ = (C₂ / 2) * ‖Δ‖ ^ 2 := hquad

/-- **Almost-sure square-weighted noise summability on bounded-iterate events**: on a finite measure
space, if `d` is an $L^2$ martingale-difference sequence satisfying
`μ[‖d n‖^2 | ℱ n] ≤ K * (1 + ‖x n‖^2)` a.s. and `∑ n, a n ^ 2 < ∞`, then for `μ`-almost every `ω`,
boundedness of `{‖x n ω‖}` implies `Summable (fun n ↦ a n ^ 2 * ‖d n ω‖ ^ 2)`. -/
theorem ae_summable_sq_step_mul_norm_noise_sq_on_event
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {a : ℕ → ℝ} (ha_sum : Summable (fun n ↦ a n ^ 2))
    {x d : ℕ → Ω → E} (hx_adp : StronglyAdapted ℱ x) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hcond : ∀ n : ℕ, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω ≤ K * (1 + ‖x n ω‖ ^ 2)) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖x n ω‖) →
      Summable (fun n ↦ a n ^ 2 * ‖d n ω‖ ^ 2) := by
  classical
  have hR_sum : ∀ R : ℕ, ∀ᵐ ω ∂μ, (∀ n, ‖x n ω‖ ≤ (R : ℝ)) →
      Summable (fun n ↦ a n ^ 2 * ‖d n ω‖ ^ 2) := fun R ↦ by
    let F : ℕ → Set Ω := fun n ↦ ⋂ k ≤ n, {ω | ‖x k ω‖ ≤ (R : ℝ)}
    have hF_meas : ∀ n, MeasurableSet[ℱ n] (F n) := fun n ↦
      MeasurableSet.biInter (Set.to_countable _) fun k hkn ↦
        ((hx_adp k).mono (ℱ.mono hkn)).norm.measurableSet_le stronglyMeasurable_const
    let g : ℕ → Ω → ℝ := fun n ω ↦ (F n).indicator (fun ω' ↦ a n ^ 2 * ‖d n ω'‖ ^ 2) ω
    have hg_nn : ∀ n, 0 ≤ᵐ[μ] g n := fun n ↦
      ae_of_all _ fun ω ↦ Set.indicator_apply_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hd_sq_int : ∀ n, Integrable (fun ω' ↦ ‖d n ω'‖ ^ 2) μ := fun n ↦
      (hd_L2 n).integrable_norm_pow (by norm_num)
    have hg_int : ∀ n, Integrable (g n) μ := fun n ↦
      ((hd_sq_int n).const_mul (a n ^ 2)).indicator ((ℱ.le n) _ (hF_meas n))
    have hg_sum_int : Summable (fun n ↦ ∫ ω, g n ω ∂μ) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ integral_nonneg_of_ae (hg_nn n)) (fun n ↦ ?_)
        (ha_sum.mul_left (μ.real Set.univ * (K * (1 + (R : ℝ) ^ 2))))
      have heq1 : g n = (F n).indicator (fun _ ↦ a n ^ 2) * fun ω' ↦ ‖d n ω'‖ ^ 2 := by
        ext ω
        dsimp only [g, Pi.mul_apply]
        rw [Set.indicator_apply, Set.indicator_apply]
        split_ifs <;> ring
      have hint_prod : Integrable ((F n).indicator (fun _ ↦ a n ^ 2) * fun ω' ↦ ‖d n ω'‖ ^ 2) μ :=
        heq1 ▸ hg_int n
      have hpull := condExp_mul_of_stronglyMeasurable_left
        ((stronglyMeasurable_const : StronglyMeasurable[ℱ n] (fun _ : Ω ↦ a n ^ 2)).indicator
          (hF_meas n))
        hint_prod (hd_sq_int n)
      rw [heq1, ← integral_condExp (ℱ.le n), integral_congr_ae hpull]
      have hdom : Integrable (fun ω ↦ (F n).indicator (fun _ ↦ a n ^ 2) ω *
          (K * (1 + (R : ℝ) ^ 2))) μ :=
        ((integrable_const (a n ^ 2)).indicator ((ℱ.le n) _ (hF_meas n))).mul_const _
      refine (integral_mono_ae (integrable_condExp.congr hpull) hdom ?_).trans ?_
      · filter_upwards [hcond n] with ω hω
        dsimp only [Pi.mul_apply]; rw [Set.indicator_apply]; split_ifs with hωF
        · have hxR : ‖x n ω‖ ≤ (R : ℝ) := by
            have := Set.mem_iInter.mp hωF n
            exact Set.mem_iInter.mp this le_rfl
          have hsq : ‖x n ω‖ ^ 2 ≤ (R : ℝ) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg R)]
            exact hxR)
          exact mul_le_mul_of_nonneg_left (hω.trans (by nlinarith)) (sq_nonneg _)
        · simp
      · rw [MeasureTheory.integral_mul_const,
          MeasureTheory.integral_indicator ((ℱ.le n) _ (hF_meas n)),
          setIntegral_const, smul_eq_mul]
        have hprob_le : μ.real (F n) ≤ μ.real Set.univ :=
          MeasureTheory.measureReal_mono (Set.subset_univ _)
        calc μ.real (F n) * a n ^ 2 * (K * (1 + (R : ℝ) ^ 2))
            ≤ μ.real Set.univ * a n ^ 2 * (K * (1 + (R : ℝ) ^ 2)) := by gcongr
          _ = μ.real Set.univ * (K * (1 + (R : ℝ) ^ 2)) * a n ^ 2 := by ring
    filter_upwards
      [MeasureTheory.ae_summable_of_nonneg_of_summable_integral hg_int hg_nn hg_sum_int]
      with ω hsum_g hbdd
    have hF_all : ∀ n, ω ∈ F n := fun n ↦ by
      rw [Set.mem_iInter]; intro k; rw [Set.mem_iInter]; intro _; exact hbdd k
    simpa [g, Set.indicator_of_mem (hF_all _)] using hsum_g
  filter_upwards [ae_all_iff.mpr hR_sum] with ω hω ⟨B, hB⟩
  obtain ⟨R, hR⟩ := exists_nat_ge B
  exact hω R fun n ↦ (hB ⟨n, rfl⟩).trans hR

/-- **Almost-sure infinitesimal invariance (closed-measure identity)**: on a finite measure space,
for a stochastic recursive inclusion `x (n + 1) = x n + a n • (z n + d n)` driven by positive
Robbins–Monro step sizes `a`, linear-growth selections `‖z n ω‖ ≤ K' * (1 + ‖x n ω‖)`, and an
$L^2$ martingale-difference sequence `d` with `μ[‖d n‖^2 | ℱ n] ≤ K * (1 + ‖x n‖^2)`, for every
bounded `C^2` test function `f : E → ℝ` with bounded first and second derivatives,
`(∑ k ∈ Finset.range n, a k * fderiv ℝ f (x k ω) (z k ω)) / (∑ k ∈ Finset.range n, a k) → 0`
for `μ`-almost every `ω` whose trajectory `{x n ω}` is bounded. -/
theorem ae_tendsto_closedMeasurePairing_stepClock_zero
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_div : ¬ Summable a)
    (ha_sum : Summable (fun n ↦ a n ^ 2))
    {x z d : ℕ → Ω → E} (hx_adp : StronglyAdapted ℱ x)
    (hrec : ∀ n ω, x (n + 1) ω = x n ω + a n • (z n ω + d n ω))
    (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ n, MemLp (d n) 2 μ)
    {K K' : ℝ} (hK_nn : 0 ≤ K) (hK'_nn : 0 ≤ K')
    (hz_lin : ∀ n ω, ‖z n ω‖ ≤ K' * (1 + ‖x n ω‖))
    (hcond : ∀ n : ℕ, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω ≤ K * (1 + ‖x n ω‖ ^ 2))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {C₀ C₁ C₂ : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hC₀ : ∀ u : E, ‖f u‖ ≤ C₀) (hC₁ : ∀ u : E, ‖fderiv ℝ f u‖ ≤ C₁)
    (hC₂ : ∀ u : E, ‖iteratedFDeriv ℝ 2 f u‖ ≤ C₂) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖x n ω‖) →
      Tendsto (fun n ↦ (∑ k ∈ Finset.range n, a k * fderiv ℝ f (x k ω) (z k ω)) /
        (∑ k ∈ Finset.range n, a k)) atTop (𝓝 0) := by
  obtain ⟨hd_sm, hd_int, hd_ce⟩ := isMartingaleDifference_iff.mp hd
  have hf1 : Continuous (fderiv ℝ f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at hf
    exact (hf.fderiv_right (m := 1) le_rfl).continuous
  let w : ℕ → Ω → ℝ := fun k ω ↦ a k * fderiv ℝ f (x k ω) (d k ω)
  have hw_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (w k) := fun k ↦ by
    have hsm1 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ fderiv ℝ f (x k ω)) :=
      (hf1.comp_stronglyMeasurable (hx_adp k)).mono (ℱ.mono (Nat.le_succ k))
    have hsm2 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ fderiv ℝ f (x k ω) (d k ω)) :=
      isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hsm1.prodMk (hd_sm k))
    exact stronglyMeasurable_const.mul hsm2
  have hw_L2 : ∀ k, MemLp (w k) 2 μ := fun k ↦ by
    have hbound : ∀ ω, ‖w k ω‖ ≤ (|a k| * C₁) * ‖d k ω‖ := fun ω ↦ by
      dsimp only [w]
      rw [norm_mul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _))
    exact (hd_L2 k).of_le_mul (c := |a k| * C₁)
      ((hw_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable (ae_of_all _ hbound)
  have hmg_diff : IsMartingaleDifference w ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨hw_sm, fun k ↦ (hw_L2 k).integrable one_le_two, fun k ↦ ?_⟩
    have hsm1 : StronglyMeasurable[ℱ k] (fun ω ↦ a k • fderiv ℝ f (x k ω)) :=
      (hf1.comp_stronglyMeasurable (hx_adp k)).const_smul (a k)
    have hpull := MeasureTheory.condExp_stronglyMeasurable_bilin_of_bound
      (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) (ℱ.le k) hsm1 (hd_int k) (|a k| * C₁)
      (ae_of_all _ fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC₁ _) (abs_nonneg _))
    filter_upwards [hpull, hd_ce k] with ω h1 h2
    have hweq : w k = fun ω' ↦ (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
        (a k • fderiv ℝ f (x k ω')) (d k ω') := by
      ext ω'; simp [w]
    rw [hweq]
    exact h1.trans (by simp [h2])
  have hmg_conv := hmg_diff.ae_exists_tendsto_weightedNoiseSum_on_event hw_L2
    (w := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const)
  have hnoise_sq := ae_summable_sq_step_mul_norm_noise_sq_on_event ha_sum hx_adp hd_L2 hK_nn hcond
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg (fderiv ℝ f 0)).trans (hC₁ 0)
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg (f 0)).trans (hC₀ 0)
  have hcond_w : ∀ k : ℕ, ∀ᵐ ω ∂μ, μ[fun ω' ↦ ‖w k ω'‖ ^ 2 | ℱ k] ω ≤
      (|a k| * C₁) ^ 2 * (K * (1 + ‖x k ω‖ ^ 2)) := fun k ↦ by
    have hle : ∀ ω', ‖w k ω'‖ ^ 2 ≤ (|a k| * C₁) ^ 2 * ‖d k ω'‖ ^ 2 := fun ω' ↦ by
      have hb : ‖w k ω'‖ ≤ (|a k| * C₁) * ‖d k ω'‖ := by
        dsimp only [w]
        rw [norm_mul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _))) (abs_nonneg _)
      calc ‖w k ω'‖ ^ 2 ≤ ((|a k| * C₁) * ‖d k ω'‖) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (by positivity)]; exact hb)
        _ = (|a k| * C₁) ^ 2 * ‖d k ω'‖ ^ 2 := by ring
    filter_upwards [condExp_mono ((hw_L2 k).integrable_norm_pow (by norm_num))
        (((hd_L2 k).integrable_norm_pow (by norm_num)).const_mul ((|a k| * C₁) ^ 2))
        (ae_of_all _ hle),
      MeasureTheory.condExp_smul ((|a k| * C₁) ^ 2) (fun ω' ↦ ‖d k ω'‖ ^ 2) (ℱ k),
      hcond k] with ω h1 h2 h3
    rw [Pi.smul_apply, smul_eq_mul] at h2
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)))
  have hcond_w_nn : ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 ≤ μ[fun ω' ↦ ‖w k ω'‖ ^ 2 | ℱ k] ω :=
    ae_all_iff.mpr fun k ↦ condExp_nonneg (m := ℱ k) (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [hmg_conv, hnoise_sq, ae_all_iff.mpr hcond_w, hcond_w_nn] with
    ω hmgω hsqω hcw hcwnn ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hxR : ∀ k, ‖x k ω‖ ≤ R := fun k ↦ (hR₀ ⟨k, rfl⟩).trans (le_max_left _ _)
  have hmg_sum : Summable (fun k ↦ (1 : ℝ) ^ 2 * μ[fun ω' ↦ ‖w k ω'‖ ^ 2 | ℱ k] ω) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (hcwnn k))
      (fun k ↦ ?_)
      (ha_sum.mul_left (C₁ ^ 2 * (K * (1 + R ^ 2))))
    rw [one_pow, one_mul]
    have hxsq : ‖x k ω‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR_nn]; exact hxR k)
    calc μ[fun ω' ↦ ‖w k ω'‖ ^ 2 | ℱ k] ω
        ≤ (|a k| * C₁) ^ 2 * (K * (1 + ‖x k ω‖ ^ 2)) := hcw k
      _ ≤ (a k ^ 2 * C₁ ^ 2) * (K * (1 + R ^ 2)) := by
          rw [mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = C₁ ^ 2 * (K * (1 + R ^ 2)) * a k ^ 2 := by ring
  obtain ⟨s, hs⟩ := hmgω hmg_sum
  have hs_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, w k ω) atTop (𝓝 s) :=
    hs.congr fun n ↦ by rw [weightedNoiseSum_def]; simp
  let ζ : ℕ → ℝ := fun k ↦
    f (x (k + 1) ω) - f (x k ω) - a k * fderiv ℝ f (x k ω) (z k ω) - w k ω
  have hζ_bound : ∀ k, ‖ζ k‖ ≤
      (C₂ * K' ^ 2 * (1 + R) ^ 2) * a k ^ 2 + C₂ * (a k ^ 2 * ‖d k ω‖ ^ 2) := fun k ↦ by
    have hstep : x (k + 1) ω = x k ω + a k • (z k ω + d k ω) := hrec k ω
    have hζ_eq : ζ k = f (x k ω + a k • (z k ω + d k ω)) - f (x k ω) -
        fderiv ℝ f (x k ω) (a k • (z k ω + d k ω)) := by
      dsimp only [ζ, w]
      rw [hstep, map_smul, smul_eq_mul, map_add, mul_add]
      ring
    rw [hζ_eq]
    have htay := norm_sub_sub_fderiv_le_of_contDiff hf hC₂ (x k ω) (a k • (z k ω + d k ω))
    have hnorm_sq : ‖a k • (z k ω + d k ω)‖ ^ 2 ≤
        2 * K' ^ 2 * (1 + R) ^ 2 * a k ^ 2 + 2 * (a k ^ 2 * ‖d k ω‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hadd := norm_add_le (z k ω) (d k ω)
      have htri : ‖z k ω + d k ω‖ ^ 2 ≤ 2 * ‖z k ω‖ ^ 2 + 2 * ‖d k ω‖ ^ 2 := by
        nlinarith [norm_nonneg (z k ω), norm_nonneg (d k ω), norm_nonneg (z k ω + d k ω),
          sq_nonneg (‖z k ω‖ - ‖d k ω‖), hadd]
      have hzR : ‖z k ω‖ ≤ K' * (1 + R) := (hz_lin k ω).trans (by nlinarith [hxR k])
      have hzsq : ‖z k ω‖ ^ 2 ≤ K' ^ 2 * (1 + R) ^ 2 := by
        calc ‖z k ω‖ ^ 2 ≤ (K' * (1 + R)) ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hzR)
          _ = K' ^ 2 * (1 + R) ^ 2 := by ring
      nlinarith [sq_nonneg (a k)]
    calc ‖f (x k ω + a k • (z k ω + d k ω)) - f (x k ω) -
            fderiv ℝ f (x k ω) (a k • (z k ω + d k ω))‖
        ≤ (C₂ / 2) * ‖a k • (z k ω + d k ω)‖ ^ 2 := htay
      _ ≤ (C₂ / 2) * (2 * K' ^ 2 * (1 + R) ^ 2 * a k ^ 2 + 2 * (a k ^ 2 * ‖d k ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
      _ = (C₂ * K' ^ 2 * (1 + R) ^ 2) * a k ^ 2 + C₂ * (a k ^ 2 * ‖d k ω‖ ^ 2) := by ring
  have hζ_sum : Summable (fun k ↦ ‖ζ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hζ_bound
      ((ha_sum.mul_left _).add ((hsqω ⟨R₀, hR₀⟩).mul_left C₂))
  have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range n, a k * fderiv ℝ f (x k ω) (z k ω) =
      f (x n ω) - f (x 0 ω) - (∑ k ∈ Finset.range n, w k ω) - (∑ k ∈ Finset.range n, ζ k) := by
    intro n
    have htele : ∑ k ∈ Finset.range n, (f (x (k + 1) ω) - f (x k ω)) = f (x n ω) - f (x 0 ω) :=
      Finset.sum_range_sub (fun k ↦ f (x k ω)) n
    have hterm : ∀ k, a k * fderiv ℝ f (x k ω) (z k ω) =
        (f (x (k + 1) ω) - f (x k ω)) - w k ω - ζ k := fun k ↦ by dsimp only [ζ]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htele]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hs_sum 1 zero_lt_one
  let B : ℝ := 2 * C₀ + (|s| + 1) + ∑' k, ‖ζ k‖
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ ∑' k, ‖ζ k‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    positivity
  have hnum_bdd : ∀ n ≥ N₀, ‖∑ k ∈ Finset.range n, a k * fderiv ℝ f (x k ω) (z k ω)‖ ≤ B := by
    intro n hn
    rw [hsum_eq n]
    have h1 : ‖f (x n ω) - f (x 0 ω)‖ ≤ 2 * C₀ := by
      calc ‖f (x n ω) - f (x 0 ω)‖ ≤ ‖f (x n ω)‖ + ‖f (x 0 ω)‖ := norm_sub_le _ _
        _ ≤ C₀ + C₀ := add_le_add (hC₀ _) (hC₀ _)
        _ = 2 * C₀ := by ring
    have h2 : ‖∑ k ∈ Finset.range n, w k ω‖ ≤ |s| + 1 := by
      have hd := hN₀ n hn
      rw [Real.dist_eq] at hd
      have htri := norm_sub_norm_le (∑ k ∈ Finset.range n, w k ω) s
      simp only [Real.norm_eq_abs] at htri
      rw [Real.norm_eq_abs]
      linarith
    have h3 : ‖∑ k ∈ Finset.range n, ζ k‖ ≤ ∑' k, ‖ζ k‖ :=
      (norm_sum_le _ _).trans (hζ_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
    calc ‖f (x n ω) - f (x 0 ω) - (∑ k ∈ Finset.range n, w k ω) - (∑ k ∈ Finset.range n, ζ k)‖
        ≤ ‖f (x n ω) - f (x 0 ω) - (∑ k ∈ Finset.range n, w k ω)‖ + ‖∑ k ∈ Finset.range n, ζ k‖ :=
          norm_sub_le _ _
      _ ≤ ‖f (x n ω) - f (x 0 ω)‖ + ‖∑ k ∈ Finset.range n, w k ω‖ +
            ‖∑ k ∈ Finset.range n, ζ k‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ B := by dsimp only [B]; linarith
  have hclock_top : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop :=
    ((tendsto_stepClock_atTop_iff_not_summable fun k ↦ (ha_pos k).le).mpr ha_div).congr
      fun n ↦ stepClock_def a n
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hclock_top.eventually_gt_atTop ((B + 1) / ε))
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have hS_pos : 0 < ∑ k ∈ Finset.range n, a k := by
    have : 0 ≤ (B + 1) / ε := by positivity
    linarith [hN₁ n ((le_max_right N₀ N₁).trans hn)]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hS_pos, ← Real.norm_eq_abs]
  have hlt : B < ε * ∑ k ∈ Finset.range n, a k := by
    have hgt := hN₁ n ((le_max_right N₀ N₁).trans hn)
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  exact (div_lt_iff₀ hS_pos).mpr
    ((hnum_bdd n ((le_max_left N₀ N₁).trans hn)).trans_lt (by linarith))

end TaylorClosedMeasure

end ProbabilityTheory
