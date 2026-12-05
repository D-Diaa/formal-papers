module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.MarkovChain.RandomWalk

/-!
# Intermittent Search Processes, Variable-Cost Detection Times, and Ball Exit Times

This module develops discrete-time detection and exit-time infrastructure for intermittent search
processes and additive random walks on general state spaces.

Given a discrete-time process `X : ℕ → Ω → S` and a target set `A : Set S`, `detectionStep X A`
is the first hitting index of `A` from time `0`, and `meanDetectionStep P X A` is its extended
real expectation. When each search step `s` incurs a nonnegative extended-real duration or cost
`cost s ω : ℝ≥0∞`, `elapsedStepSum cost m ω` accumulates the first `m` step costs, and
`detectionTime cost τ ω` (with expectation `meanDetectionTime P cost τ`) records the total elapsed
cost up to a stopping index `τ : Ω → WithTop ℕ`.

We establish the unfolding, monotonicity, measurability, tail-sum, Markov-kernel disintegration,
and pushforward invariance APIs for these quantities, derive constant-bound comparisons and Tonelli
series identities for `meanDetectionTime`, specialize to metric ball exit steps `exitBallStep` and
expectations `meanExitBallTime`, relate `additivePath` trajectories to `Measure.additiveWalk` via
homomorphic projection and i.i.d. path laws, and verify non-vacuity on concrete deterministic and
two-state probabilistic search witnesses.

## Main declarations

* `ProbabilityTheory.detectionStep`, `ProbabilityTheory.meanDetectionStep`: first target hitting
  step and its expected step count, with unfolding, measurability, tail-sum, Markov-kernel
  disintegration, and measurable-map invariance theorems.
* `ProbabilityTheory.elapsedStepSum`, `ProbabilityTheory.detectionTime`,
  `ProbabilityTheory.meanDetectionTime`: cumulative step costs, stopped detection times, expected
  detection times, constant lower/upper step-cost bounds, and Tonelli series representations.
* `ProbabilityTheory.exitBallStep`, `ProbabilityTheory.meanExitBallTime`: first step leaving the
  open ball of radius `r` around the initial state and its expected step count.
* `ProbabilityTheory.additivePath`, `ProbabilityTheory.map_additivePath`,
  `ProbabilityTheory.meanDetectionStep_additivePath_eq_meanSetHittingTime`: additive walk paths,
  additive homomorphism equivariance, and Markov random-walk hitting expectation bridge.
* `ProbabilityTheory.exists_deterministic_additivePath_search_witness`,
  `ProbabilityTheory.exists_twoState_intermittentSearch_witness`: deterministic integer-walk and
  two-state probabilistic search non-vacuity witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal

namespace ProbabilityTheory

private lemma toENNReal_withTop_zero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero

private lemma toENNReal_withTop_top : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top

private lemma toENNReal_withTop_coe (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = n :=
  ENat.toENNReal_coe n

/-! ### 1. Intermittent Detection Step and Mean Detection Step -/

section DetectionStep

/-- The **intermittent detection step** of a target set `A : Set S` along a discrete-time
process `X : ℕ → Ω → S`, defined as the first hitting time `MeasureTheory.hittingAfter X A 0`. -/
def detectionStep {Ω S : Type*} (X : ℕ → Ω → S) (A : Set S) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter X A 0

/-- Definitional expansion of `detectionStep`. -/
theorem detectionStep_def {Ω S : Type*} (X : ℕ → Ω → S) (A : Set S) :
    detectionStep X A = MeasureTheory.hittingAfter X A 0 :=
  (rfl)

/-- Pointwise evaluation of `detectionStep`. -/
@[simp]
theorem detectionStep_apply {Ω S : Type*} (X : ℕ → Ω → S) (A : Set S) (ω : Ω) :
    detectionStep X A ω = MeasureTheory.hittingAfter X A 0 ω :=
  (rfl)

/-- The detection step of the empty set is `⊤` on every sample path. -/
theorem detectionStep_empty {Ω S : Type*} (X : ℕ → Ω → S) (ω : Ω) :
    detectionStep X ∅ ω = ⊤ := by
  simp

/-- The detection step of the full space `Set.univ` is `0` on every sample path. -/
theorem detectionStep_univ {Ω S : Type*} (X : ℕ → Ω → S) (ω : Ω) :
    detectionStep X Set.univ ω = 0 := by
  simp

/-- `detectionStep X A ω = ⊤` if and only if the process never visits `A`. -/
theorem detectionStep_eq_top_iff {Ω S : Type*} (X : ℕ → Ω → S) (A : Set S) (ω : Ω) :
    detectionStep X A ω = ⊤ ↔ ∀ j : ℕ, X j ω ∉ A := by
  simp [hittingAfter_eq_top_iff]

/-- `detectionStep X A ω ≤ i` if and only if `A` is hit by time `i`. -/
theorem detectionStep_le_iff {Ω S : Type*} (X : ℕ → Ω → S) (A : Set S) (ω : Ω) (i : ℕ) :
    detectionStep X A ω ≤ i ↔ ∃ j ≤ i, X j ω ∈ A := by
  rw [detectionStep_apply, ← ENat.some_eq_natCast, hittingAfter_le_iff]
  simp

/-- `detectionStep X A ω < i` if and only if `A` is hit strictly before time `i`. -/
theorem detectionStep_lt_iff {Ω S : Type*} (X : ℕ → Ω → S) (A : Set S) (ω : Ω) (i : ℕ) :
    detectionStep X A ω < i ↔ ∃ j < i, X j ω ∈ A := by
  rw [detectionStep_apply, ← ENat.some_eq_natCast, hittingAfter_lt_iff]
  simp

/-- If the detection step is finite, the process belongs to `A` at the attained step. -/
theorem detectionStep_mem_set_of_ne_top {Ω S : Type*} {X : ℕ → Ω → S} {A : Set S} {ω : Ω}
    (h : detectionStep X A ω ≠ ⊤) :
    X (detectionStep X A ω).untopA ω ∈ A :=
  hittingAfter_mem_set_of_ne_top h

/-- Before the detection step, the process has not yet visited `A`. -/
theorem notMem_of_lt_detectionStep {Ω S : Type*} {X : ℕ → Ω → S} {A : Set S} {ω : Ω} {k : ℕ}
    (hk : (k : WithTop ℕ) < detectionStep X A ω) :
    X k ω ∉ A :=
  notMem_of_lt_hittingAfter hk (Nat.zero_le k)

/-- Enlarging the target set cannot increase the detection step. -/
theorem detectionStep_anti {Ω S : Type*} (X : ℕ → Ω → S) :
    Antitone (detectionStep X) :=
  fun _ _ hAB ↦ hittingAfter_anti X 0 hAB

/-- The detection step vanishes if and only if the initial state belongs to `A`. -/
theorem detectionStep_eq_zero_iff {Ω S : Type*} (X : ℕ → Ω → S) (A : Set S) (ω : Ω) :
    detectionStep X A ω = 0 ↔ X 0 ω ∈ A := by
  rw [← le_zero_iff, show (0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) from rfl,
    detectionStep_le_iff]
  constructor
  · rintro ⟨j, hj, hjA⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact hjA
  · intro h0
    exact ⟨0, le_rfl, h0⟩

/-- Mapping the state space pulls back target membership into the preimage under `f`. -/
theorem detectionStep_comp {Ω S T : Type*} (f : S → T) (X : ℕ → Ω → S) (A : Set T) :
    detectionStep (fun n ω ↦ f (X n ω)) A = detectionStep X (f ⁻¹' A) :=
  (rfl)

/-- If each coordinate `X n` is measurable and `A` is a measurable target set, then
`detectionStep X A` is measurable. -/
@[fun_prop]
theorem measurable_detectionStep {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) {A : Set S} (hA : MeasurableSet A) :
    Measurable (detectionStep X A) := by
  intro s _
  rw [show detectionStep X A ⁻¹' s = ⋃ t ∈ s, {ω | detectionStep X A ω = t} by ext; simp]
  refine MeasurableSet.biUnion s.to_countable fun t _ ↦ ?_
  induction t using WithTop.recTopCoe with
  | top =>
    have heq : {ω | detectionStep X A ω = ⊤} = ⋂ j : ℕ, (X j ⁻¹' A)ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage]
      exact detectionStep_eq_top_iff X A ω
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (hX j hA).compl
  | coe n =>
    rw [ENat.some_eq_natCast]
    have heq : {ω | detectionStep X A ω = (n : WithTop ℕ)} =
        (⋃ j ≤ n, X j ⁻¹' A) \ (⋃ j < n, X j ⁻¹' A) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
      rw [eq_iff_le_not_lt, detectionStep_le_iff, detectionStep_lt_iff]
    rw [heq]
    exact (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hX j hA).diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hX j hA)

end DetectionStep

section MeanDetectionStep

/-- The **mean detection step** of `A` along `X` under measure `P`, valued in `ℝ≥0∞`. -/
def meanDetectionStep {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → S)
    (A : Set S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (detectionStep X A ω) ∂P

/-- Definitional expansion of `meanDetectionStep`. -/
theorem meanDetectionStep_def {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → S) (A : Set S) :
    meanDetectionStep P X A = ∫⁻ ω, ENat.toENNReal (detectionStep X A ω) ∂P :=
  (rfl)

/-- Under a nonzero measure `P`, the mean detection step of the empty target is `⊤`. -/
theorem meanDetectionStep_empty {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω) [NeZero P]
    (X : ℕ → Ω → S) :
    meanDetectionStep P X ∅ = ⊤ := by
  rw [meanDetectionStep_def]
  simp_rw [detectionStep_empty, toENNReal_withTop_top]
  rw [lintegral_const, ENNReal.top_mul (Measure.measure_univ_ne_zero.mpr (NeZero.ne P))]

/-- The mean detection step of `Set.univ` is `0`. -/
theorem meanDetectionStep_univ {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → S) :
    meanDetectionStep P X Set.univ = 0 := by
  simp [meanDetectionStep_def, toENNReal_withTop_zero]

/-- Enlarging the target set cannot increase the mean detection step. -/
theorem meanDetectionStep_anti {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → S) :
    Antitone (meanDetectionStep P X) :=
  fun _ _ hAB ↦ lintegral_mono fun ω ↦ ENat.toENNReal_mono (detectionStep_anti X hAB ω)

/-- Pushforward invariance of the mean detection step under an arbitrary state map `f : S → T`. -/
theorem meanDetectionStep_comp {Ω S T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : S → T) (X : ℕ → Ω → S) (A : Set T) :
    meanDetectionStep P (fun n ω ↦ f (X n ω)) A = meanDetectionStep P X (f ⁻¹' A) :=
  (rfl)

/-- **Strict tail-sum formula for `meanDetectionStep`.** -/
theorem meanDetectionStep_eq_tsum_measure_gt {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n))
    {A : Set S} (hA : MeasurableSet A) :
    meanDetectionStep P X A = ∑' k : ℕ, P {ω | (k : WithTop ℕ) < detectionStep X A ω} :=
  MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt P (measurable_detectionStep hX hA)

/-- **Successor tail-sum formula for `meanDetectionStep`.** -/
theorem meanDetectionStep_eq_tsum_measure_ge_succ {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n))
    {A : Set S} (hA : MeasurableSet A) :
    meanDetectionStep P X A =
      ∑' k : ℕ, P {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ detectionStep X A ω} :=
  MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ P (measurable_detectionStep hX hA)

/-- **Markov-chain bridge for `meanDetectionStep`.** If the trajectory `fun ω n ↦ X n ω` has law
`markovChainLaw ν κ`, then `meanDetectionStep P X A` equals the `ν`-integral of
`κ.meanSetHittingTime A`. -/
theorem meanDetectionStep_eq_lintegral_meanSetHittingTime {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S} {P : Measure Ω}
    {X : ℕ → Ω → S} (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) P)
    {A : Set S} (hA : MeasurableSet A) :
    meanDetectionStep P X A = ∫⁻ x, κ.meanSetHittingTime A x ∂ν :=
  ProbabilityTheory.HasLaw.lintegral_hittingAfter_eq hX hA

end MeanDetectionStep

/-! ### 2. Elapsed Step Costs and Stopped Detection Time -/

section ElapsedCost

/-- Cumulative elapsed cost `∑ s ∈ Finset.range m, cost s ω` over the first `m` steps. -/
def elapsedStepSum {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ s ∈ Finset.range m, cost s ω

/-- Definitional expansion of `elapsedStepSum`. -/
theorem elapsedStepSum_def {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) (m : ℕ) (ω : Ω) :
    elapsedStepSum cost m ω = ∑ s ∈ Finset.range m, cost s ω :=
  (rfl)

/-- The cumulative cost over `0` steps is `0`. -/
@[simp]
theorem elapsedStepSum_zero {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    elapsedStepSum cost 0 ω = 0 := by
  simp [elapsedStepSum_def]

/-- One-step recurrence for `elapsedStepSum`. -/
theorem elapsedStepSum_succ {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) (m : ℕ) (ω : Ω) :
    elapsedStepSum cost (m + 1) ω = elapsedStepSum cost m ω + cost m ω := by
  simp [elapsedStepSum_def, Finset.sum_range_succ]

/-- `elapsedStepSum cost · ω` is monotone nondecreasing in the step count `m`. -/
theorem elapsedStepSum_mono {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
    Monotone (fun m ↦ elapsedStepSum cost m ω) :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

/-- Pointwise dominance of step costs implies dominance of cumulative step sums. -/
theorem elapsedStepSum_mono_cost {Ω : Type*} {cost₁ cost₂ : ℕ → Ω → ℝ≥0∞} {m : ℕ} {ω : Ω}
    (hcost : ∀ s, cost₁ s ω ≤ cost₂ s ω) :
    elapsedStepSum cost₁ m ω ≤ elapsedStepSum cost₂ m ω :=
  Finset.sum_le_sum fun s _ ↦ hcost s

/-- If every step cost `cost s` is measurable, then `elapsedStepSum cost m` is measurable. -/
@[fun_prop]
theorem measurable_elapsedStepSum {Ω : Type*} [MeasurableSpace Ω] {cost : ℕ → Ω → ℝ≥0∞}
    (hcost : ∀ s, Measurable (cost s)) (m : ℕ) :
    Measurable (elapsedStepSum cost m) :=
  Finset.measurable_sum (Finset.range m) fun s _ ↦ hcost s

end ElapsedCost

section DetectionTime

/-- The **total detection time** (accumulated step cost) up to stopping step `τ : Ω → WithTop ℕ`,
returning `⊤` when `τ ω = ⊤`. -/
def detectionTime {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  WithTop.recTopCoe ⊤ (fun m ↦ elapsedStepSum cost m ω) (τ ω)

/-- Definitional expansion of `detectionTime`. -/
theorem detectionTime_def {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) (τ : Ω → WithTop ℕ) (ω : Ω) :
    detectionTime cost τ ω = WithTop.recTopCoe ⊤ (fun m ↦ elapsedStepSum cost m ω) (τ ω) :=
  (rfl)

/-- Evaluation of `detectionTime` when `τ ω = ⊤`. -/
@[simp]
theorem detectionTime_top {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) {τ : Ω → WithTop ℕ} {ω : Ω}
    (h : τ ω = ⊤) :
    detectionTime cost τ ω = ⊤ := by
  simp [detectionTime_def, h]

/-- Evaluation of `detectionTime` at a finite stopping step `τ ω = m`. -/
@[simp]
theorem detectionTime_coe {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) {τ : Ω → WithTop ℕ} {ω : Ω}
    {m : ℕ} (h : τ ω = m) :
    detectionTime cost τ ω = elapsedStepSum cost m ω := by
  rw [detectionTime_def, h, ← ENat.some_eq_natCast]
  rfl

/-- If `τ ω = 0`, the detection time vanishes. -/
theorem detectionTime_eq_zero_of_zero {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) {τ : Ω → WithTop ℕ}
    {ω : Ω} (h : τ ω = 0) :
    detectionTime cost τ ω = 0 := by
  have h0 : τ ω = ((0 : ℕ) : WithTop ℕ) := h
  rw [detectionTime_coe cost h0, elapsedStepSum_zero]

/-- Increasing the stopping index `τ` cannot decrease `detectionTime`. -/
theorem detectionTime_mono_right {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞) {τ₁ τ₂ : Ω → WithTop ℕ}
    {ω : Ω} (h : τ₁ ω ≤ τ₂ ω) :
    detectionTime cost τ₁ ω ≤ detectionTime cost τ₂ ω := by
  by_cases h₂ : τ₂ ω = ⊤
  · simp [h₂]
  · obtain ⟨m₂, hm₂⟩ := WithTop.ne_top_iff_exists.mp h₂
    rw [ENat.some_eq_natCast] at hm₂
    have hne : τ₁ ω ≠ ⊤ := ne_top_of_le_ne_top (hm₂ ▸ WithTop.natCast_ne_top m₂) h
    obtain ⟨m₁, hm₁⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [ENat.some_eq_natCast] at hm₁
    rw [detectionTime_coe cost hm₁.symm, detectionTime_coe cost hm₂.symm]
    refine elapsedStepSum_mono cost ω ?_
    rw [← hm₁, ← hm₂] at h
    exact Nat.cast_le.mp h

/-- Pointwise dominance of step costs implies dominance of `detectionTime`. -/
theorem detectionTime_mono_cost {Ω : Type*} {cost₁ cost₂ : ℕ → Ω → ℝ≥0∞} (τ : Ω → WithTop ℕ)
    {ω : Ω} (hcost : ∀ s, cost₁ s ω ≤ cost₂ s ω) :
    detectionTime cost₁ τ ω ≤ detectionTime cost₂ τ ω := by
  by_cases h : τ ω = ⊤
  · simp [h]
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp h
    rw [ENat.some_eq_natCast] at hm
    rw [detectionTime_coe cost₁ hm.symm, detectionTime_coe cost₂ hm.symm]
    exact elapsedStepSum_mono_cost hcost

/-- If every step cost `cost s` and the stopping index `τ` are measurable, then
`detectionTime cost τ` is measurable. -/
@[fun_prop]
theorem measurable_detectionTime {Ω : Type*} [MeasurableSpace Ω] {cost : ℕ → Ω → ℝ≥0∞}
    (hcost : ∀ s, Measurable (cost s)) {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    Measurable (detectionTime cost τ) := by
  intro s hs
  have hpre : detectionTime cost τ ⁻¹' s =
      (τ ⁻¹' {⊤} ∩ {ω | (⊤ : ℝ≥0∞) ∈ s}) ∪
        ⋃ m : ℕ, (τ ⁻¹' {(m : WithTop ℕ)} ∩ elapsedStepSum cost m ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    by_cases h : τ ω = ⊤
    · simp [h]
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp h
      rw [ENat.some_eq_natCast] at hm
      simp only [← hm, WithTop.natCast_ne_top, false_and, false_or, Nat.cast_inj, exists_eq_left']
      rw [detectionTime_coe cost hm.symm]
  rw [hpre]
  refine ((hτ (measurableSet_singleton ⊤)).inter ?_).union
    (MeasurableSet.iUnion fun m ↦ (hτ (measurableSet_singleton _)).inter
      (measurable_elapsedStepSum hcost m hs))
  by_cases htop : (⊤ : ℝ≥0∞) ∈ s
  · simp [htop]
  · simp [htop]

/-- Uniform step-cost lower bound `c ≤ cost s ω` yields `c * ENat.toENNReal (τ ω) ≤
detectionTime cost τ ω` for all `ω` (including when `τ ω = ⊤` or `c = 0`). -/
theorem mul_toENNReal_le_detectionTime {Ω : Type*} {cost : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ}
    {ω : Ω} {c : ℝ≥0∞} (hc : ∀ s, c ≤ cost s ω) :
    c * ENat.toENNReal (τ ω) ≤ detectionTime cost τ ω := by
  by_cases h : τ ω = ⊤
  · simp [h]
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp h
    rw [ENat.some_eq_natCast] at hm
    rw [detectionTime_coe cost hm.symm, ← hm, toENNReal_withTop_coe]
    calc c * (m : ℝ≥0∞)
        = ∑ _s ∈ Finset.range m, c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ elapsedStepSum cost m ω :=
          Finset.sum_le_sum fun s _ ↦ hc s

/-- Under a uniform step-cost upper bound `cost s ω ≤ C` and finite stopping index `τ ω ≠ ⊤`,
`detectionTime cost τ ω ≤ C * ENat.toENNReal (τ ω)`. -/
theorem detectionTime_le_mul_toENNReal_of_ne_top {Ω : Type*} {cost : ℕ → Ω → ℝ≥0∞}
    {τ : Ω → WithTop ℕ} {ω : Ω} {C : ℝ≥0∞} (hτ : τ ω ≠ ⊤) (hC : ∀ s, cost s ω ≤ C) :
    detectionTime cost τ ω ≤ C * ENat.toENNReal (τ ω) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ
  rw [ENat.some_eq_natCast] at hm
  rw [detectionTime_coe cost hm.symm, ← hm, toENNReal_withTop_coe]
  calc elapsedStepSum cost m ω
      ≤ ∑ _s ∈ Finset.range m, C := Finset.sum_le_sum fun s _ ↦ hC s
    _ = C * m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Under a strictly positive uniform step-cost upper bound `0 < C` and `cost s ω ≤ C`,
`detectionTime cost τ ω ≤ C * ENat.toENNReal (τ ω)` holds even when `τ ω = ⊤`. -/
theorem detectionTime_le_mul_toENNReal_of_pos {Ω : Type*} {cost : ℕ → Ω → ℝ≥0∞}
    {τ : Ω → WithTop ℕ} {ω : Ω} {C : ℝ≥0∞} (hC0 : 0 < C) (hC : ∀ s, cost s ω ≤ C) :
    detectionTime cost τ ω ≤ C * ENat.toENNReal (τ ω) := by
  by_cases h : τ ω = ⊤
  · rw [detectionTime_top cost h, h, toENNReal_withTop_top, ENNReal.mul_top hC0.ne']
  · exact detectionTime_le_mul_toENNReal_of_ne_top h hC

/-- When `τ ω ≠ ⊤`, `detectionTime cost τ ω` equals the series of strictly pre-stopping step
costs. -/
theorem detectionTime_eq_tsum_of_ne_top {Ω : Type*} (cost : ℕ → Ω → ℝ≥0∞)
    {τ : Ω → WithTop ℕ} {ω : Ω} (hτ : τ ω ≠ ⊤) :
    detectionTime cost τ ω =
      ∑' s : ℕ, if (s : WithTop ℕ) < τ ω then cost s ω else 0 := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hτ
  rw [ENat.some_eq_natCast] at hm
  rw [detectionTime_coe cost hm.symm, ← hm, elapsedStepSum_def]
  have htsum : (∑' s : ℕ, if (s : WithTop ℕ) < (m : WithTop ℕ) then cost s ω else 0) =
      ∑ s ∈ Finset.range m, cost s ω := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.cast_lt.mpr hs) hnot]
    · intro s hs
      rw [Finset.mem_range, not_lt] at hs
      rw [ite_eq_right_iff.mpr fun hlt ↦ absurd (Nat.cast_lt.mp hlt) (not_lt.mpr hs)]
  exact htsum.symm

/-- Under a strictly positive uniform step-cost lower bound `0 < c` and `c ≤ cost s ω`,
`detectionTime cost τ ω` equals `∑' s : ℕ, if (s : WithTop ℕ) < τ ω then cost s ω else 0`
for every `ω`, including when `τ ω = ⊤`. -/
theorem detectionTime_eq_tsum_of_pos_le {Ω : Type*} {cost : ℕ → Ω → ℝ≥0∞}
    (τ : Ω → WithTop ℕ) (ω : Ω) {c : ℝ≥0∞} (hc0 : 0 < c) (hc : ∀ s, c ≤ cost s ω) :
    detectionTime cost τ ω =
      ∑' s : ℕ, if (s : WithTop ℕ) < τ ω then cost s ω else 0 := by
  by_cases hτ : τ ω = ⊤
  · rw [detectionTime_top cost hτ]
    have hlt : ∀ s : ℕ, (s : WithTop ℕ) < τ ω := fun s ↦ hτ ▸ WithTop.coe_lt_top s
    have hterm : (fun s : ℕ ↦ if (s : WithTop ℕ) < τ ω then cost s ω else 0) =
        fun s : ℕ ↦ cost s ω :=
      funext fun s ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (hlt s) hnot
    rw [hterm]
    exact (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hc0.ne').symm.le.trans
      (tsum_le_tsum fun s ↦ hc s))).symm
  · exact detectionTime_eq_tsum_of_ne_top cost hτ

end DetectionTime

section MeanDetectionTime

/-- The **mean detection time** `∫⁻ ω, detectionTime cost τ ω ∂P` under measure `P`. -/
def meanDetectionTime {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (cost : ℕ → Ω → ℝ≥0∞)
    (τ : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, detectionTime cost τ ω ∂P

/-- Definitional expansion of `meanDetectionTime`. -/
theorem meanDetectionTime_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cost : ℕ → Ω → ℝ≥0∞) (τ : Ω → WithTop ℕ) :
    meanDetectionTime P cost τ = ∫⁻ ω, detectionTime cost τ ω ∂P :=
  (rfl)

/-- Increasing the stopping index `τ` cannot decrease `meanDetectionTime`. -/
theorem meanDetectionTime_mono_right {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cost : ℕ → Ω → ℝ≥0∞) {τ₁ τ₂ : Ω → WithTop ℕ} (h : ∀ ω, τ₁ ω ≤ τ₂ ω) :
    meanDetectionTime P cost τ₁ ≤ meanDetectionTime P cost τ₂ :=
  lintegral_mono fun ω ↦ detectionTime_mono_right cost (h ω)

/-- Pointwise dominance of step costs implies dominance of `meanDetectionTime`. -/
theorem meanDetectionTime_mono_cost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {cost₁ cost₂ : ℕ → Ω → ℝ≥0∞} (τ : Ω → WithTop ℕ) (hcost : ∀ s ω, cost₁ s ω ≤ cost₂ s ω) :
    meanDetectionTime P cost₁ τ ≤ meanDetectionTime P cost₂ τ :=
  lintegral_mono fun ω ↦ detectionTime_mono_cost τ (fun s ↦ hcost s ω)

/-- Uniform step-cost lower bound for `meanDetectionTime`. -/
theorem mul_lintegral_toENNReal_le_meanDetectionTime {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {cost : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    {c : ℝ≥0∞} (hc : ∀ s ω, c ≤ cost s ω) :
    c * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≤ meanDetectionTime P cost τ := by
  have hm : Measurable fun ω ↦ ENat.toENNReal (τ ω) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ
  rw [← lintegral_const_mul c hm]
  exact lintegral_mono fun ω ↦ mul_toENNReal_le_detectionTime (fun s ↦ hc s ω)

/-- Uniform strictly-positive step-cost upper bound for `meanDetectionTime`. -/
theorem meanDetectionTime_le_mul_lintegral_toENNReal_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {cost : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    {C : ℝ≥0∞} (hC0 : 0 < C) (hC : ∀ s ω, cost s ω ≤ C) :
    meanDetectionTime P cost τ ≤ C * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
  have hm : Measurable fun ω ↦ ENat.toENNReal (τ ω) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ
  rw [← lintegral_const_mul C hm]
  exact lintegral_mono fun ω ↦ detectionTime_le_mul_toENNReal_of_pos hC0 (fun s ↦ hC s ω)

private lemma measurable_preStopIndicator {Ω : Type*} [MeasurableSpace Ω]
    {cost : ℕ → Ω → ℝ≥0∞} (hcost : ∀ s, Measurable (cost s)) {τ : Ω → WithTop ℕ}
    (hτ : Measurable τ) (s : ℕ) :
    Measurable ({ω | (s : WithTop ℕ) < τ ω}.indicator (cost s)) :=
  (hcost s).indicator ((measurableSet_Ioi : MeasurableSet (Set.Ioi (s : WithTop ℕ))).preimage hτ)

/-- **Tonelli series identity for `meanDetectionTime` under strictly positive step costs.** -/
theorem meanDetectionTime_eq_tsum_setLIntegral_of_pos_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {cost : ℕ → Ω → ℝ≥0∞} (hcost : ∀ s, Measurable (cost s))
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) {c : ℝ≥0∞} (hc0 : 0 < c)
    (hc : ∀ s ω, c ≤ cost s ω) :
    meanDetectionTime P cost τ =
      ∑' s : ℕ, ∫⁻ ω in {ω | (s : WithTop ℕ) < τ ω}, cost s ω ∂P := by
  have hfun : detectionTime cost τ =
      fun ω ↦ ∑' s : ℕ, {ω' | (s : WithTop ℕ) < τ ω'}.indicator (cost s) ω := by
    ext ω
    rw [detectionTime_eq_tsum_of_pos_le τ ω hc0 (fun s ↦ hc s ω)]
    refine tsum_congr fun s ↦ ?_
    by_cases hs : (s : WithTop ℕ) < τ ω <;> simp [hs]
  rw [meanDetectionTime_def, hfun,
    lintegral_tsum (fun s ↦ (measurable_preStopIndicator hcost hτ s).aemeasurable)]
  refine tsum_congr fun s ↦ ?_
  exact lintegral_indicator
    ((measurableSet_Ioi : MeasurableSet (Set.Ioi (s : WithTop ℕ))).preimage hτ) (cost s)

/-- **Tonelli series identity for `meanDetectionTime` under almost-surely finite stopping time.** -/
theorem meanDetectionTime_eq_tsum_setLIntegral_of_ae_ne_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {cost : ℕ → Ω → ℝ≥0∞} (hcost : ∀ s, Measurable (cost s))
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    meanDetectionTime P cost τ =
      ∑' s : ℕ, ∫⁻ ω in {ω | (s : WithTop ℕ) < τ ω}, cost s ω ∂P := by
  have hae : detectionTime cost τ =ᵐ[P]
      fun ω ↦ ∑' s : ℕ, {ω' | (s : WithTop ℕ) < τ ω'}.indicator (cost s) ω := by
    filter_upwards [hfin] with ω hω
    rw [detectionTime_eq_tsum_of_ne_top cost hω]
    refine tsum_congr fun s ↦ ?_
    by_cases hs : (s : WithTop ℕ) < τ ω <;> simp [hs]
  rw [meanDetectionTime_def, lintegral_congr_ae hae,
    lintegral_tsum (fun s ↦ (measurable_preStopIndicator hcost hτ s).aemeasurable)]
  refine tsum_congr fun s ↦ ?_
  exact lintegral_indicator
    ((measurableSet_Ioi : MeasurableSet (Set.Ioi (s : WithTop ℕ))).preimage hτ) (cost s)

/-- Under a strictly positive constant step cost `0 < c`, `meanDetectionTime P (fun _ _ ↦ c) τ`
equals `c * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P`. -/
theorem meanDetectionTime_const_eq_mul_lintegral_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {τ : Ω → WithTop ℕ} (hτ : Measurable τ) {c : ℝ≥0∞} (hc0 : 0 < c) :
    meanDetectionTime P (fun _ _ ↦ c) τ = c * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P :=
  le_antisymm
    (meanDetectionTime_le_mul_lintegral_toENNReal_of_pos P hτ hc0 fun _ _ ↦ le_rfl)
    (mul_lintegral_toENNReal_le_meanDetectionTime P hτ fun _ _ ↦ le_rfl)

/-- **Deterministic step-cost tail-sum formula.** When the step cost `c s` depends only on the
step index `s` and is uniformly bounded below by `c₀ > 0`, `meanDetectionTime P (fun s _ ↦ c s) τ`
equals `∑' s : ℕ, c s * P {ω | (s : WithTop ℕ) < τ ω}`. -/
theorem meanDetectionTime_det_eq_tsum_of_pos_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {c : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞} (hc0 : 0 < c₀) (hc : ∀ s, c₀ ≤ c s)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    meanDetectionTime P (fun s _ ↦ c s) τ =
      ∑' s : ℕ, c s * P {ω | (s : WithTop ℕ) < τ ω} := by
  rw [meanDetectionTime_eq_tsum_setLIntegral_of_pos_le P (fun _ ↦ measurable_const) hτ hc0
    (fun s _ ↦ hc s)]
  refine tsum_congr fun s ↦ ?_
  rw [setLIntegral_const]

end MeanDetectionTime

/-! ### 3. Ball Exit Time and Mean Exit Time -/

section ExitBall

/-- The **ball exit step** of radius `r : ℝ` around the initial state `X 0 ω`, defined as the
first step `n` with `r ≤ dist (X n ω) (X 0 ω)` (i.e., leaving `Metric.ball (X 0 ω) r`). -/
def exitBallStep {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S) (r : ℝ) :
    Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun n ω ↦ dist (X n ω) (X 0 ω)) (Set.Ici r) 0

/-- Definitional expansion of `exitBallStep`. -/
theorem exitBallStep_def {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S) (r : ℝ) :
    exitBallStep X r =
      MeasureTheory.hittingAfter (fun n ω ↦ dist (X n ω) (X 0 ω)) (Set.Ici r) 0 :=
  (rfl)

/-- Pointwise evaluation of `exitBallStep`. -/
@[simp]
theorem exitBallStep_apply {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S) (r : ℝ)
    (ω : Ω) :
    exitBallStep X r ω =
      MeasureTheory.hittingAfter (fun n ω ↦ dist (X n ω) (X 0 ω)) (Set.Ici r) 0 ω :=
  (rfl)

/-- `exitBallStep X r` coincides with `detectionStep` of the radial distance process against
`Set.Ici r`. -/
theorem exitBallStep_eq_detectionStep {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S)
    (r : ℝ) :
    exitBallStep X r = detectionStep (fun n ω ↦ dist (X n ω) (X 0 ω)) (Set.Ici r) :=
  (rfl)

/-- `exitBallStep X r ω = ⊤` if and only if the trajectory stays strictly within distance `r`
of `X 0 ω` at all times. -/
theorem exitBallStep_eq_top_iff {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S) (r : ℝ)
    (ω : Ω) :
    exitBallStep X r ω = ⊤ ↔ ∀ j : ℕ, dist (X j ω) (X 0 ω) < r := by
  simp [hittingAfter_eq_top_iff]

/-- `exitBallStep X r ω ≤ i` if and only if the process reaches distance at least `r` from
`X 0 ω` by time `i`. -/
theorem exitBallStep_le_iff {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S) (r : ℝ)
    (ω : Ω) (i : ℕ) :
    exitBallStep X r ω ≤ i ↔ ∃ j ≤ i, r ≤ dist (X j ω) (X 0 ω) := by
  rw [exitBallStep_apply, ← ENat.some_eq_natCast, hittingAfter_le_iff]
  simp

/-- `exitBallStep X r ω < i` if and only if the process reaches distance at least `r` strictly
before time `i`. -/
theorem exitBallStep_lt_iff {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S) (r : ℝ)
    (ω : Ω) (i : ℕ) :
    exitBallStep X r ω < i ↔ ∃ j < i, r ≤ dist (X j ω) (X 0 ω) := by
  rw [exitBallStep_apply, ← ENat.some_eq_natCast, hittingAfter_lt_iff]
  simp

/-- Increasing the ball radius `r` cannot decrease the exit step. -/
theorem exitBallStep_mono {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S) (ω : Ω) :
    Monotone (fun r ↦ exitBallStep X r ω) :=
  fun _ _ hrs ↦ hittingAfter_anti _ 0 (Set.Ici_subset_Ici.mpr hrs) ω

/-- For nonpositive radius `r ≤ 0`, `exitBallStep X r ω = 0`. -/
theorem exitBallStep_eq_zero_of_nonpos {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S)
    {r : ℝ} (hr : r ≤ 0) (ω : Ω) :
    exitBallStep X r ω = 0 := by
  rw [exitBallStep_eq_detectionStep, detectionStep_eq_zero_iff]
  simpa using hr

/-- For strictly positive radius `0 < r`, exiting the ball takes at least one step. -/
theorem one_le_exitBallStep_of_pos {Ω S : Type*} [PseudoMetricSpace S] (X : ℕ → Ω → S)
    {r : ℝ} (hr : 0 < r) (ω : Ω) :
    1 ≤ exitBallStep X r ω := by
  rw [show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl]
  by_contra! hlt
  rw [exitBallStep_lt_iff] at hlt
  obtain ⟨j, hj, hdist⟩ := hlt
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  rw [dist_self] at hdist
  exact hr.not_ge hdist

/-- Measurability of `exitBallStep X r` for measurable processes on a second-countable
pseudo-metric space with open measurable sets. -/
@[fun_prop]
theorem measurable_exitBallStep {Ω S : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) (r : ℝ) :
    Measurable (exitBallStep X r) := by
  rw [exitBallStep_eq_detectionStep]
  exact measurable_detectionStep (fun n ↦ (hX n).dist (hX 0)) measurableSet_Ici

/-- The **mean ball exit step** `∫⁻ ω, ENat.toENNReal (exitBallStep X r ω) ∂P`. -/
def meanExitBallTime {Ω S : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S] (P : Measure Ω)
    (X : ℕ → Ω → S) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (exitBallStep X r ω) ∂P

/-- Definitional expansion of `meanExitBallTime`. -/
theorem meanExitBallTime_def {Ω S : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    (P : Measure Ω) (X : ℕ → Ω → S) (r : ℝ) :
    meanExitBallTime P X r = ∫⁻ ω, ENat.toENNReal (exitBallStep X r ω) ∂P :=
  (rfl)

/-- `meanExitBallTime` coincides with `meanDetectionStep` for the radial distance process. -/
theorem meanExitBallTime_eq_meanDetectionStep {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] (P : Measure Ω) (X : ℕ → Ω → S) (r : ℝ) :
    meanExitBallTime P X r =
      meanDetectionStep P (fun n ω ↦ dist (X n ω) (X 0 ω)) (Set.Ici r) :=
  (rfl)

/-- Increasing the ball radius `r` cannot decrease `meanExitBallTime`. -/
theorem meanExitBallTime_mono {Ω S : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    (P : Measure Ω) (X : ℕ → Ω → S) :
    Monotone (meanExitBallTime P X) :=
  fun _ _ hrs ↦ lintegral_mono fun ω ↦ ENat.toENNReal_mono (exitBallStep_mono X ω hrs)

/-- For nonpositive radius `r ≤ 0`, `meanExitBallTime P X r = 0`. -/
theorem meanExitBallTime_of_nonpos {Ω S : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S]
    (P : Measure Ω) (X : ℕ → Ω → S) {r : ℝ} (hr : r ≤ 0) :
    meanExitBallTime P X r = 0 := by
  have hzero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
  simp_rw [meanExitBallTime_def, exitBallStep_eq_zero_of_nonpos X hr, hzero, lintegral_zero]

/-- Tail-sum expectation identity for `meanExitBallTime`. -/
theorem meanExitBallTime_eq_tsum_measure_ge_succ {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [SecondCountableTopology S] (P : Measure Ω) {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n))
    (r : ℝ) :
    meanExitBallTime P X r =
      ∑' k : ℕ, P {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep X r ω} :=
  MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ P (measurable_exitBallStep hX r)

end ExitBall

/-! ### 4. Additive Walk Paths and Non-Vacuity Witnesses -/

section AdditivePath

/-- Partial-sum walk path `x₀ + ∑ s ∈ Finset.range m, V s` in an additive commutative monoid. -/
def additivePath {α : Type*} [AddCommMonoid α] (x₀ : α) (V : ℕ → α) (m : ℕ) : α :=
  x₀ + ∑ s ∈ Finset.range m, V s

/-- Definitional expansion of `additivePath`. -/
theorem additivePath_def {α : Type*} [AddCommMonoid α] (x₀ : α) (V : ℕ → α) (m : ℕ) :
    additivePath x₀ V m = x₀ + ∑ s ∈ Finset.range m, V s :=
  (rfl)

/-- At time `0`, `additivePath` equals the starting state `x₀`. -/
@[simp]
theorem additivePath_zero {α : Type*} [AddCommMonoid α] (x₀ : α) (V : ℕ → α) :
    additivePath x₀ V 0 = x₀ := by
  simp [additivePath_def]

/-- One-step recurrence for `additivePath`. -/
theorem additivePath_succ {α : Type*} [AddCommMonoid α] (x₀ : α) (V : ℕ → α) (m : ℕ) :
    additivePath x₀ V (m + 1) = additivePath x₀ V m + V m := by
  simp [additivePath_def, Finset.sum_range_succ, add_assoc]

/-- Shifting the starting position by a constant `y` shifts the entire additive path by `y`. -/
theorem additivePath_add_const {α : Type*} [AddCommMonoid α] (x₀ y : α) (V : ℕ → α) (m : ℕ) :
    additivePath (x₀ + y) V m = additivePath x₀ V m + y := by
  simp only [additivePath_def]
  ac_rfl

/-- Additive monoid homomorphisms intertwine `additivePath`. -/
theorem map_additivePath {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] (f : α →+ β)
    (x₀ : α) (V : ℕ → α) (m : ℕ) :
    f (additivePath x₀ V m) = additivePath (f x₀) (fun s ↦ f (V s)) m := by
  simp [additivePath_def, map_add, map_sum]

/-- Target detection along a projected additive walk equals detection of the preimage target
along the unprojected additive walk. -/
theorem detectionStep_map_additivePath {Ω α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (f : α →+ β) (x₀ : Ω → α) (V : ℕ → Ω → α) (A : Set β) :
    detectionStep (fun n ω ↦ additivePath (f (x₀ ω)) (fun s ↦ f (V s ω)) n) A =
      detectionStep (fun n ω ↦ additivePath (x₀ ω) (fun s ↦ V s ω) n) (f ⁻¹' A) := by
  simp_rw [← map_additivePath]
  exact detectionStep_comp f _ A

/-- **Random-walk Markov bridge.** The mean detection step of a measurable target `A` for an
additive walk with i.i.d. increments `U` of common probability law `μ` started at `a` equals
`μ.additiveWalk.meanSetHittingTime A a`. -/
theorem meanDetectionStep_additivePath_eq_meanSetHittingTime {α Ω : Type*}
    [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α] [MeasurableSpace Ω]
    {P : Measure Ω} {U : ℕ → Ω → α} {μ : Measure α} [IsProbabilityMeasure μ]
    (hU : ∀ n, Measurable (U n)) (hindep : iIndepFun U P) (hlaw : ∀ n, HasLaw (U n) μ P)
    (a : α) {A : Set α} (hA : MeasurableSet A) :
    meanDetectionStep P (fun n ω ↦ additivePath a (fun s ↦ U s ω) n) A =
      (μ.additiveWalk).meanSetHittingTime A a := by
  have hwalk : HasLaw (fun ω n ↦ additivePath a (fun s ↦ U s ω) n)
      (markovChainLaw (Measure.dirac a) μ.additiveWalk) P := by
    simpa only [additivePath_def] using
      TauCeti.Probability.hasLaw_markovChainLaw_partialSums hU hindep hlaw a
  rw [meanDetectionStep_eq_lintegral_meanSetHittingTime hwalk hA,
    lintegral_dirac' a ((μ.additiveWalk).measurable_meanSetHittingTime hA)]

end AdditivePath

section Witnesses

/-- **Deterministic additive-path search witness.** The unit-step walk `n ↦ (n : ℤ)` on `ℤ`
under constant step cost `2` detects `Set.Ici (3 : ℤ)` at step `3`, exits the open ball of radius
`2` at step `2`, and incurs detection time `6`. -/
theorem exists_deterministic_additivePath_search_witness :
    ∃ (X : ℕ → Unit → ℤ) (cost : ℕ → Unit → ℝ≥0∞),
      (∀ n ω, X n ω = additivePath (0 : ℤ) (fun _ ↦ (1 : ℤ)) n) ∧
      detectionStep X (Set.Ici (3 : ℤ)) () = 3 ∧
      exitBallStep X (2 : ℝ) () = 2 ∧
      detectionTime cost (detectionStep X (Set.Ici (3 : ℤ))) () = 6 := by
  let X : ℕ → Unit → ℤ := fun n _ ↦ additivePath (0 : ℤ) (fun _ ↦ (1 : ℤ)) n
  let cost : ℕ → Unit → ℝ≥0∞ := fun _ _ ↦ 2
  have hX : ∀ n ω, X n ω = (n : ℤ) := fun n _ ↦ by
    simp [X, additivePath_def]
  have hdet : detectionStep X (Set.Ici (3 : ℤ)) () = 3 := by
    apply le_antisymm
    · rw [show (3 : WithTop ℕ) = ((3 : ℕ) : WithTop ℕ) from rfl, detectionStep_le_iff]
      exact ⟨3, le_rfl, by simp [hX 3 ()]⟩
    · by_contra! hlt
      rw [show (3 : WithTop ℕ) = ((3 : ℕ) : WithTop ℕ) from rfl, detectionStep_lt_iff] at hlt
      obtain ⟨j, hj, hjA⟩ := hlt
      rw [hX j ()] at hjA
      change (3 : ℤ) ≤ (j : ℤ) at hjA
      omega
  have hexit : exitBallStep X (2 : ℝ) () = 2 := by
    apply le_antisymm
    · rw [show (2 : WithTop ℕ) = ((2 : ℕ) : WithTop ℕ) from rfl, exitBallStep_le_iff]
      refine ⟨2, le_rfl, ?_⟩
      rw [hX 2 (), hX 0 (), Int.dist_eq]
      norm_num
    · by_contra! hlt
      rw [show (2 : WithTop ℕ) = ((2 : ℕ) : WithTop ℕ) from rfl, exitBallStep_lt_iff] at hlt
      obtain ⟨j, hj, hdist⟩ := hlt
      rw [hX j (), hX 0 (), Int.dist_eq] at hdist
      have hj1 : j = 0 ∨ j = 1 := by omega
      rcases hj1 with rfl | rfl <;> norm_num at hdist
  have htime : detectionTime cost (detectionStep X (Set.Ici (3 : ℤ))) () = 6 := by
    have hdet3 : detectionStep X (Set.Ici (3 : ℤ)) () = ((3 : ℕ) : WithTop ℕ) := hdet
    rw [detectionTime_coe cost hdet3, elapsedStepSum_def]
    norm_num [cost]
  exact ⟨X, cost, fun _ _ ↦ rfl, hdet, hexit, htime⟩

/-- **Two-state probabilistic intermittent search witness.** On `Bool` with fair Bernoulli law
`(2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true`, a process starting at
`ω` and reaching `true` by step `1` under positive step cost `c : ℝ≥0∞` has mean detection step
`2⁻¹` and mean detection time `2⁻¹ * c`. -/
theorem exists_twoState_intermittentSearch_witness (c : ℝ≥0∞) :
    ∃ (P : Measure Bool) (X : ℕ → Bool → Bool),
      IsProbabilityMeasure P ∧
      meanDetectionStep P X {true} = 2⁻¹ ∧
      meanDetectionTime P (fun _ _ ↦ c) (detectionStep X {true}) = 2⁻¹ * c := by
  let P : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hhalves : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
  have hP : IsProbabilityMeasure P := ⟨by simp [P, hhalves]⟩
  let X : ℕ → Bool → Bool := fun n ω ↦ if n = 0 then ω else true
  have htrue : detectionStep X {true} true = 0 := by
    rw [detectionStep_eq_zero_iff]
    simp [X]
  have hfalse : detectionStep X {true} false = ((1 : ℕ) : WithTop ℕ) := by
    apply le_antisymm
    · rw [detectionStep_le_iff]
      exact ⟨1, le_rfl, by simp [X]⟩
    · by_contra! hlt
      rw [detectionStep_lt_iff] at hlt
      obtain ⟨j, hj, hjmem⟩ := hlt
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      simp [X] at hjmem
  have hmeanStep : meanDetectionStep P X {true} = 2⁻¹ := by
    rw [meanDetectionStep_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _), hfalse, htrue,
      toENNReal_withTop_coe 1, toENNReal_withTop_zero]
    simp
  have hmeanTime : meanDetectionTime P (fun _ _ ↦ c) (detectionStep X {true}) = 2⁻¹ * c := by
    rw [meanDetectionTime_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _),
      detectionTime_coe _ hfalse, detectionTime_eq_zero_of_zero _ htrue,
      elapsedStepSum_succ, elapsedStepSum_zero, zero_add]
    simp
  exact ⟨P, X, hP, hmeanStep, hmeanTime⟩

end Witnesses

end ProbabilityTheory

end
