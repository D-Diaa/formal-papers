module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Portmanteau Continuity-Set Convergence in Probability

This module develops weak convergence in probability for sequences of random probability measures
on a pseudometric measurable space `(X, d)`, together with Portmanteau lower-semicontinuity on
open sets, continuity-set convergence in probability on sets with null frontier, convergence of
expectations for bounded sequences converging in probability, and a two-scale squeeze criterion
in probability.

## Main declarations

* `MeasureTheory.TendstoWeakInProb`: convergence in probability of `∫ x, f x ∂(μs n ω)` to
  `∫ x, f x ∂μ` for every bounded continuous test function `f : X →ᵇ ℝ`, with API lemmas
  `MeasureTheory.tendstoWeakInProb_def`, `MeasureTheory.tendstoWeakInProb_iff`, and
  `MeasureTheory.tendstoWeakInProb_const`.
* `MeasureTheory.TendstoWeakInProb.tendsto_measure_real_of_isOpen_lower`: Portmanteau lower bound
  in probability on open sets: `(P n).real {ω | (μ : Measure X).real U - ε ≥ (μs n ω).real U} → 0`
  for every open set `U` and `ε > 0`.
* `MeasureTheory.TendstoWeakInProb.tendsto_measure_real_of_null_frontier`: Portmanteau
  continuity-set convergence in probability:
  `(P n).real {ω | ε ≤ |(μs n ω).real A - (μ : Measure X).real A|} → 0` for every measurable set `A`
  with `(μ : Measure X) (frontier A) = 0` and `ε > 0`.
* `MeasureTheory.tendsto_real_integral_of_tendsto_in_prob_bounded`: convergence of expectations
  `∫ ω, X n ω ∂(P n) → c` for uniformly bounded nonnegative measurable real random variables
  converging to `c` in probability.
* `MeasureTheory.tendsto_real_of_liminf_limsup_prob`: two-scale (`R → ∞`, `n → ∞`) squeeze
  criterion for convergence in probability.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Theorem 2.1.
* R. van der Hofstad, *Random Graphs and Complex Networks*, Vol. 2, Cambridge University Press,
  2024, Section 2.1.
-/

public section

open Filter Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A sequence of random probability measures `μs n : Ω n → ProbabilityMeasure X` converges weakly
in probability to `μ : ProbabilityMeasure X` under probability (or finite) measures `(P n)` if for
every bounded continuous function `f : X →ᵇ ℝ` and every `ε > 0`,
`(P n).real {ω | ε ≤ |∫ x, f x ∂(μs n ω) - ∫ x, f x ∂μ|}` tends to `0` as `n → ∞`. -/
def TendstoWeakInProb (P : ∀ n, Measure (Ω n)) (μs : ∀ n, Ω n → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) : Prop :=
  ∀ (f : X →ᵇ ℝ) (ε : ℝ), 0 < ε →
    Filter.Tendsto
      (fun n ↦ (P n).real
        {ω | ε ≤ |∫ x, f x ∂(μs n ω : Measure X) - ∫ x, f x ∂(μ : Measure X)|})
      Filter.atTop (nhds 0)

/-- Definitional unfolding of `MeasureTheory.TendstoWeakInProb`. -/
theorem tendstoWeakInProb_def (P : ∀ n, Measure (Ω n)) (μs : ∀ n, Ω n → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) :
    TendstoWeakInProb P μs μ ↔
      ∀ (f : X →ᵇ ℝ) (ε : ℝ), 0 < ε →
        Filter.Tendsto
          (fun n ↦ (P n).real
            {ω | ε ≤ |∫ x, f x ∂(μs n ω : Measure X) - ∫ x, f x ∂(μ : Measure X)|})
          Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Characterization of `MeasureTheory.TendstoWeakInProb` in terms of test integrals against
bounded continuous functions. -/
theorem tendstoWeakInProb_iff {P : ∀ n, Measure (Ω n)} {μs : ∀ n, Ω n → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} :
    TendstoWeakInProb P μs μ ↔
      ∀ (f : X →ᵇ ℝ) (ε : ℝ), 0 < ε →
        Filter.Tendsto
          (fun n ↦ (P n).real
            {ω | ε ≤ |∫ x, f x ∂(μs n ω : Measure X) - ∫ x, f x ∂(μ : Measure X)|})
          Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Any constant sequence of probability measures converges weakly in probability to itself. -/
theorem tendstoWeakInProb_const (P : ∀ n, Measure (Ω n)) (μ : ProbabilityMeasure X) :
    TendstoWeakInProb P (fun _ _ ↦ μ) μ := by
  intro f ε hε
  have hempty : ∀ n,
      {ω : Ω n | ε ≤ |∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X)|} = ∅ := by
    intro n
    ext ω
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_empty_iff_false, iff_false, not_le]
    exact hε
  simp only [hempty, measureReal_empty]
  exact tendsto_const_nhds

end Definitions

section PortmanteauHelpers

private noncomputable def openApproxFun {X : Type*} [PseudoMetricSpace X] (U : Set X) (k : ℕ)
    (x : X) : ℝ :=
  min 1 ((k : ℝ) * Metric.infDist x Uᶜ)

private lemma openApproxFun_nonneg {X : Type*} [PseudoMetricSpace X] (U : Set X) (k : ℕ)
    (x : X) : 0 ≤ openApproxFun U k x := by
  unfold openApproxFun
  exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg)

private lemma openApproxFun_le_one {X : Type*} [PseudoMetricSpace X] (U : Set X) (k : ℕ)
    (x : X) : openApproxFun U k x ≤ 1 :=
  min_le_left _ _

private lemma norm_openApproxFun_le_one {X : Type*} [PseudoMetricSpace X] (U : Set X) (k : ℕ)
    (x : X) : ‖openApproxFun U k x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (openApproxFun_nonneg U k x)]
  exact openApproxFun_le_one U k x

private lemma continuous_openApproxFun {X : Type*} [PseudoMetricSpace X] (U : Set X) (k : ℕ) :
    Continuous (openApproxFun U k) := by
  unfold openApproxFun
  exact continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))

private noncomputable def openApproxBCF {X : Type*} [PseudoMetricSpace X] (U : Set X) (k : ℕ) :
    X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (openApproxFun U k)
    (continuous_openApproxFun U k) 1 (norm_openApproxFun_le_one U k)

private lemma openApproxBCF_apply {X : Type*} [PseudoMetricSpace X] (U : Set X) (k : ℕ)
    (x : X) : openApproxBCF U k x = openApproxFun U k x :=
  rfl

private lemma openApproxBCF_le_indicator {X : Type*} [PseudoMetricSpace X] (U : Set X) (k : ℕ)
    (x : X) : openApproxBCF U k x ≤ U.indicator (1 : X → ℝ) x := by
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Pi.one_apply, openApproxBCF_apply]
    exact openApproxFun_le_one U k x
  · rw [Set.indicator_of_notMem hx, openApproxBCF_apply, openApproxFun]
    have hxc : x ∈ Uᶜ := hx
    rw [Metric.infDist_zero_of_mem hxc, mul_zero, min_eq_right zero_le_one]

private lemma tendsto_openApproxBCF {X : Type*} [PseudoMetricSpace X] {U : Set X}
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty) (x : X) :
    Filter.Tendsto (fun k ↦ openApproxBCF U k x) Filter.atTop
      (nhds (U.indicator (1 : X → ℝ) x)) := by
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    have hnot_cl : x ∉ closure Uᶜ := by
      rw [hU.isClosed_compl.closure_eq]
      exact notMem_compl_iff.mpr hx
    have hd : 0 < Metric.infDist x Uᶜ :=
      (Metric.infDist_pos_iff_notMem_closure hUc).mp hnot_cl
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / Metric.infDist x Uᶜ)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    rw [openApproxBCF_apply, openApproxFun, min_eq_left]
    have hk' : 1 / Metric.infDist x Uᶜ ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
    exact (div_le_iff₀ hd).mp hk'
  · rw [Set.indicator_of_notMem hx]
    have heq : ∀ k, openApproxBCF U k x = 0 := fun k ↦ by
      rw [openApproxBCF_apply, openApproxFun, Metric.infDist_zero_of_mem hx, mul_zero,
        min_eq_right zero_le_one]
    simp only [heq]
    exact tendsto_const_nhds

private lemma integrable_openApproxBCF {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (U : Set X) (k : ℕ) :
    Integrable (openApproxBCF U k) ν :=
  Integrable.of_bound (openApproxBCF U k).continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ norm_openApproxFun_le_one U k x)

private lemma integral_openApproxBCF_le_measureReal {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {U : Set X} (hU : IsOpen U) (k : ℕ) :
    ∫ x, openApproxBCF U k x ∂ν ≤ ν.real U := by
  have hint_ind : Integrable (U.indicator (1 : X → ℝ)) ν :=
    (integrable_indicator_iff hU.measurableSet).mpr (integrable_const (1 : ℝ)).integrableOn
  calc
    ∫ x, openApproxBCF U k x ∂ν ≤ ∫ x, U.indicator (1 : X → ℝ) x ∂ν :=
      integral_mono (integrable_openApproxBCF ν U k) hint_ind (openApproxBCF_le_indicator U k)
    _ = ν.real U := integral_indicator_one hU.measurableSet

private lemma eventually_lt_of_limsup_lt_real {u : ℕ → ℝ} {b M c : ℝ}
    (hb : ∀ n, b ≤ u n) (hM : ∀ n, u n ≤ M) (hsup : Filter.limsup u Filter.atTop < c) :
    ∀ᶠ n in Filter.atTop, u n < c := by
  have hbdd : BddBelow {a : ℝ | ∀ᶠ n in Filter.atTop, u n ≤ a} :=
    ⟨b, fun a ha ↦ let ⟨n, hn⟩ := ha.exists; (hb n).trans hn⟩
  have hne : {a : ℝ | ∀ᶠ n in Filter.atTop, u n ≤ a}.Nonempty :=
    ⟨M, Filter.Eventually.of_forall hM⟩
  rw [Filter.limsup_eq] at hsup
  obtain ⟨a, ha_ev, ha_lt⟩ := (csInf_lt_iff hbdd hne).mp hsup
  exact ha_ev.mono fun n hn ↦ hn.trans_lt ha_lt

end PortmanteauHelpers

section MainTheorems

/-- Portmanteau lower-semicontinuity in probability on open sets: if `(μs n)` converges weakly in
probability to `μ`, then for every open set `U` and every `ε > 0`, the probability that
`(μs n ω).real U ≤ (μ : Measure X).real U - ε` tends to `0`. -/
theorem TendstoWeakInProb.tendsto_measure_real_of_isOpen_lower
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μs : ∀ n, Ω n → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : TendstoWeakInProb P μs μ)
    {U : Set X} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (P n).real {ω | (μ : Measure X).real U - ε ≥ (μs n ω : Measure X).real U})
      Filter.atTop (nhds 0) := by
  by_cases hU_univ : U = Set.univ
  · have hempty : ∀ n,
        {ω : Ω n | (μ : Measure X).real U - ε ≥ (μs n ω : Measure X).real U} = ∅ := by
      intro n
      ext ω
      simp only [hU_univ, probReal_univ, Set.mem_ofPred_eq, ge_iff_le,
        Set.mem_empty_iff_false, iff_false, not_le]
      linarith
    simp only [hempty, measureReal_empty]
    exact tendsto_const_nhds
  · have hUc : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_univ
    have htend_int :
        Filter.Tendsto (fun k ↦ ∫ x, openApproxBCF U k x ∂(μ : Measure X)) Filter.atTop
          (nhds ((μ : Measure X).real U)) := by
      rw [← integral_indicator_one (μ := (μ : Measure X)) hU.measurableSet]
      exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : X ↦ (1 : ℝ))
        (fun k ↦ (openApproxBCF U k).continuous.aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun k ↦ Filter.Eventually.of_forall fun x ↦ norm_openApproxFun_le_one U k x)
        (Filter.Eventually.of_forall fun x ↦ tendsto_openApproxBCF hU hUc x)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend_int (ε / 2) (half_pos hε)
    have hk_sub : (μ : Measure X).real U - ε / 2 <
        ∫ x, openApproxBCF U k x ∂(μ : Measure X) := by
      have hk' := hk k le_rfl
      rw [Real.dist_eq, abs_sub_lt_iff] at hk'
      linarith [hk'.2]
    have hsub : ∀ n,
        {ω : Ω n | (μ : Measure X).real U - ε ≥ (μs n ω : Measure X).real U} ⊆
          {ω : Ω n | ε / 2 ≤
            |∫ x, openApproxBCF U k x ∂(μs n ω : Measure X) -
              ∫ x, openApproxBCF U k x ∂(μ : Measure X)|} := by
      intro n ω hω
      simp only [Set.mem_ofPred_eq, ge_iff_le] at hω ⊢
      have hle_ω : ∫ x, openApproxBCF U k x ∂(μs n ω : Measure X) ≤
          (μs n ω : Measure X).real U :=
        integral_openApproxBCF_le_measureReal (μs n ω : Measure X) hU k
      have hdiff : ε / 2 ≤
          ∫ x, openApproxBCF U k x ∂(μ : Measure X) -
            ∫ x, openApproxBCF U k x ∂(μs n ω : Measure X) := by
        linarith
      rw [abs_sub_comm]
      exact hdiff.trans (le_abs_self _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hweak (openApproxBCF U k) (ε / 2) (half_pos hε))
      (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono (hsub n))

/-- Portmanteau continuity-set convergence in probability: if `(μs n)` converges weakly in
probability to `μ` and `A` is a measurable set whose frontier has `μ`-measure zero, then
`(μs n ω).real A` converges in probability to `(μ : Measure X).real A`. -/
theorem TendstoWeakInProb.tendsto_measure_real_of_null_frontier
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {μs : ∀ n, Ω n → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : TendstoWeakInProb P μs μ)
    {A : Set X} (hA : MeasurableSet A) (hfront : (μ : Measure X) (frontier A) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ |(μs n ω : Measure X).real A - (μ : Measure X).real A|})
      Filter.atTop (nhds 0) := by
  have hcl_eq : closure A = interior A ∪ frontier A :=
    (Set.union_sdiff_cancel interior_subset_closure).symm
  have hμ_cl_le : (μ : Measure X).real (closure A) ≤ (μ : Measure X).real (interior A) := by
    calc
      (μ : Measure X).real (closure A) =
          (μ : Measure X).real (interior A ∪ frontier A) := by rw [hcl_eq]
      _ ≤ (μ : Measure X).real (interior A) + (μ : Measure X).real (frontier A) :=
          measureReal_union_le _ _
      _ = (μ : Measure X).real (interior A) := by simp [Measure.real, hfront]
  have hμ_int : (μ : Measure X).real (interior A) = (μ : Measure X).real A :=
    le_antisymm (measureReal_mono interior_subset)
      ((measureReal_mono subset_closure).trans hμ_cl_le)
  have hμ_cl : (μ : Measure X).real (closure A) = (μ : Measure X).real A :=
    le_antisymm (hμ_cl_le.trans (measureReal_mono interior_subset))
      (measureReal_mono subset_closure)
  have hA_prob : (μ : Measure X).real A + (μ : Measure X).real Aᶜ = 1 :=
    probReal_add_probReal_compl hA
  have hμ_compl_cl : (μ : Measure X).real (closure A)ᶜ = 1 - (μ : Measure X).real A := by
    have hcl_prob : (μ : Measure X).real (closure A) + (μ : Measure X).real (closure A)ᶜ = 1 :=
      probReal_add_probReal_compl isClosed_closure.measurableSet
    linarith
  have hsub : ∀ n,
      {ω : Ω n | ε ≤ |(μs n ω : Measure X).real A - (μ : Measure X).real A|} ⊆
        {ω : Ω n |
          (μ : Measure X).real (interior A) - ε ≥ (μs n ω : Measure X).real (interior A)} ∪
        {ω : Ω n |
          (μ : Measure X).real (closure A)ᶜ - ε ≥ (μs n ω : Measure X).real (closure A)ᶜ} := by
    intro n ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, ge_iff_le] at hω ⊢
    rcases le_abs.mp hω with hpos | hneg
    · right
      have hcl_ω : (μs n ω : Measure X).real (closure A)ᶜ =
          1 - (μs n ω : Measure X).real (closure A) :=
        probReal_compl_eq_one_sub isClosed_closure.measurableSet
      have hmono_ω : (μs n ω : Measure X).real A ≤ (μs n ω : Measure X).real (closure A) :=
        measureReal_mono subset_closure
      linarith
    · left
      have hmono_ω : (μs n ω : Measure X).real (interior A) ≤ (μs n ω : Measure X).real A :=
        measureReal_mono interior_subset
      linarith
  have hsum_tendsto :
      Filter.Tendsto
        (fun n ↦
          (P n).real
            {ω | (μ : Measure X).real (interior A) - ε ≥ (μs n ω : Measure X).real (interior A)} +
          (P n).real
            {ω | (μ : Measure X).real (closure A)ᶜ - ε ≥
              (μs n ω : Measure X).real (closure A)ᶜ})
        Filter.atTop (nhds 0) := by
    simpa only [add_zero] using
      (hweak.tendsto_measure_real_of_isOpen_lower isOpen_interior hε).add
        (hweak.tendsto_measure_real_of_isOpen_lower isClosed_closure.isOpen_compl hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _))

/-- Convergence of expectations for uniformly bounded nonnegative measurable real random variables
converging in probability to a constant `c`. -/
theorem tendsto_real_integral_of_tendsto_in_prob_bounded
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ n ω, 0 ≤ X n ω ∧ X n ω ≤ B)
    (c : ℝ)
    (hprob : ∀ ε > 0, Filter.Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ |X n ω - c|}) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∫ ω, X n ω ∂(P n)) Filter.atTop (nhds c) := by
  have hc_le : |c| ≤ B := by
    by_contra! hlt
    have hη : 0 < (|c| - B) / 2 := half_pos (sub_pos.mpr hlt)
    have huniv : ∀ n, {ω : Ω n | (|c| - B) / 2 ≤ |X n ω - c|} = Set.univ := by
      intro n
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hxB : |X n ω| ≤ B := abs_le.mpr ⟨by linarith [(hbound n ω).1], (hbound n ω).2⟩
      have htri : |c| ≤ |X n ω - c| + |X n ω| := by
        rw [abs_sub_comm]
        simpa using abs_add_le (c - X n ω) (X n ω)
      linarith
    have hlim := hprob ((|c| - B) / 2) hη
    simp only [huniv, probReal_univ] at hlim
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hmul_tendsto :
      Filter.Tendsto (fun n ↦ (2 * B) * (P n).real {ω | ε / 2 ≤ |X n ω - c|})
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (hprob (ε / 2) hε2).const_mul (2 * B)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmul_tendsto (ε / 2) hε2
  refine ⟨N, fun n hn ↦ ?_⟩
  let E : Set (Ω n) := {ω | ε / 2 ≤ |X n ω - c|}
  have hmeasE : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((hX n).sub measurable_const))
  have hintX : Integrable (X n) (P n) :=
    Integrable.of_bound (hX n).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound n ω).1]
        exact (hbound n ω).2)
  have hintc : Integrable (fun _ : Ω n ↦ c) (P n) := integrable_const c
  have hint_ind : Integrable (E.indicator (fun _ : Ω n ↦ 2 * B)) (P n) :=
    (integrable_indicator_iff hmeasE).mpr (integrable_const (2 * B)).integrableOn
  have hpt : ∀ ω, |X n ω - c| ≤ E.indicator (fun _ : Ω n ↦ 2 * B) ω + ε / 2 := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hxB : |X n ω| ≤ B := abs_le.mpr ⟨by linarith [(hbound n ω).1], (hbound n ω).2⟩
      have htri : |X n ω - c| ≤ |X n ω| + |c| := by
        simpa [sub_eq_add_neg] using abs_add_le (X n ω) (-c)
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      simp only [E, Set.mem_ofPred_eq, not_le] at hω
      exact hω.le
  have hint_bound : ∫ ω, |X n ω - c| ∂(P n) ≤ (2 * B) * (P n).real E + ε / 2 := by
    calc
      ∫ ω, |X n ω - c| ∂(P n)
          ≤ ∫ ω, (E.indicator (fun _ : Ω n ↦ 2 * B) ω + ε / 2) ∂(P n) :=
        integral_mono (hintX.sub hintc).abs (hint_ind.add (integrable_const (ε / 2))) hpt
      _ = ∫ ω, E.indicator (fun _ : Ω n ↦ 2 * B) ω ∂(P n) + ∫ _, ε / 2 ∂(P n) :=
        integral_add hint_ind (integrable_const (ε / 2))
      _ = (2 * B) * (P n).real E + ε / 2 := by
        rw [integral_indicator_const _ hmeasE, smul_eq_mul, mul_comm, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
  have hdist_int : dist (∫ ω, X n ω ∂(P n)) c ≤ ∫ ω, |X n ω - c| ∂(P n) := by
    rw [Real.dist_eq]
    have hc_int : ∫ _, c ∂(P n) = c := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc
      |∫ ω, X n ω ∂(P n) - c|
          = |∫ ω, X n ω ∂(P n) - ∫ _, c ∂(P n)| := by rw [hc_int]
      _ = |∫ ω, (X n ω - c) ∂(P n)| := by rw [← integral_sub hintX hintc]
      _ ≤ ∫ ω, |X n ω - c| ∂(P n) := abs_integral_le_integral_abs
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)] at hNn
  linarith

/-- Two-scale squeeze criterion in probability: if `|X R n - Y n|` has vanishing `limsup` in
probability as `n → ∞` followed by `R → ∞`, `X R n` converges in probability to `a R` as `n → ∞`
for each `R`, and `a R → L` as `R → ∞`, then `Y n` converges in probability to `L`. -/
theorem tendsto_real_of_liminf_limsup_prob {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → ∀ n, Ω n → ℝ) (Y : ∀ n, Ω n → ℝ) (a : ℕ → ℝ) (L : ℝ)
    (h1 : ∀ ε > 0, Filter.Tendsto
      (fun R ↦ Filter.limsup (fun n ↦ (P n).real {ω | ε ≤ |X R n ω - Y n ω|}) Filter.atTop)
      Filter.atTop (nhds 0))
    (h2 : ∀ R, ∀ ε > 0, Filter.Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ |X R n ω - a R|}) Filter.atTop (nhds 0))
    (h3 : Filter.Tendsto a Filter.atTop (nhds L)) :
    ∀ ε > 0, Filter.Tendsto
      (fun n ↦ (P n).real {ω | ε ≤ |Y n ω - L|}) Filter.atTop (nhds 0) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  have hε3 : 0 < ε / 3 := by positivity
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (h1 (ε / 3) hε3) (η / 2) hη2
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp h3 (ε / 3) hε3
  let R := max R₁ R₂
  have hsup_lt :
      Filter.limsup (fun n ↦ (P n).real {ω | ε / 3 ≤ |X R n ω - Y n ω|}) Filter.atTop < η / 2 := by
    have hR := hR₁ R (le_max_left R₁ R₂)
    rw [Real.dist_eq, sub_zero] at hR
    exact (le_abs_self _).trans_lt hR
  have ha_lt : |a R - L| < ε / 3 := by
    simpa only [Real.dist_eq] using hR₂ R (le_max_right R₁ R₂)
  have hev1 : ∀ᶠ n in Filter.atTop,
      (P n).real {ω | ε / 3 ≤ |X R n ω - Y n ω|} < η / 2 :=
    eventually_lt_of_limsup_lt_real (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) hsup_lt
  have hev2 : ∀ᶠ n in Filter.atTop,
      (P n).real {ω | ε / 3 ≤ |X R n ω - a R|} < η / 2 := by
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (h2 R (ε / 3) hε3) (η / 2) hη2
    refine Filter.eventually_atTop.mpr ⟨N₂, fun n hn ↦ ?_⟩
    have hn' := hN₂ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn'
    exact hn'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub :
      {ω : Ω n | ε ≤ |Y n ω - L|} ⊆
        {ω : Ω n | ε / 3 ≤ |X R n ω - Y n ω|} ∪
        {ω : Ω n | ε / 3 ≤ |X R n ω - a R|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hboth
    have htri1 : |Y n ω - L| ≤ |Y n ω - X R n ω| + |X R n ω - L| := by
      simpa using abs_add_le (Y n ω - X R n ω) (X R n ω - L)
    have htri2 : |X R n ω - L| ≤ |X R n ω - a R| + |a R - L| := by
      simpa using abs_add_le (X R n ω - a R) (a R - L)
    rw [abs_sub_comm (Y n ω) (X R n ω)] at htri1
    linarith [hboth.1, hboth.2]
  have hmeas_le :
      (P n).real {ω | ε ≤ |Y n ω - L|} < η := by
    calc
      (P n).real {ω | ε ≤ |Y n ω - L|}
          ≤ (P n).real ({ω | ε / 3 ≤ |X R n ω - Y n ω|} ∪ {ω | ε / 3 ≤ |X R n ω - a R|}) :=
        measureReal_mono hsub
      _ ≤ (P n).real {ω | ε / 3 ≤ |X R n ω - Y n ω|} +
            (P n).real {ω | ε / 3 ≤ |X R n ω - a R|} :=
        measureReal_union_le _ _
      _ < η / 2 + η / 2 := add_lt_add (hN n hn).1 (hN n hn).2
      _ = η := add_halves η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hmeas_le

end MainTheorems

end MeasureTheory
