module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Statistics.Classification.RelativeMargin
public import PaperLib.Statistics.Classification.SurrogateLoss
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Multi-Stage Dynamic Treatment Regimes

Reusable measure-theoretic framework for multi-stage Dynamic Treatment Regimes (DTRs) with `T`
decision stages and `k t` categorical treatments at each stage `t : Fin T`.

## Main definitions

* `Statistics.Causal.DynamicTreatmentSpace`: carrier-parameterized, universe-polymorphic `T`-stage
  DTR probability space on `(Ω, P)` with stagewise history spaces `H t`, causal filtration
  monotonicity, categorical actions `action t : Ω → Fin (k t)`, rewards `reward t : Ω → ℝ`, and
  propensity scores `propensity t : H t → Fin (k t) → ℝ`.
* `Statistics.Causal.DynamicTreatmentSpace.SatisfiesPositivity`, `RewardBoundedAbove`,
  `SatisfiesRewardPositivity`, `SatisfiesRewardNonneg`, `SatisfiesStandardAssumptions`,
  `SatisfiesRelaxedAssumptions`: standing regularity assumptions for inverse probability weighting.
* `Statistics.Causal.DynamicTreatmentSpace.Policy`, `IsMeasurablePolicy`, `ClassScore`,
  `IsMeasurableClassScore`, `policyOfScore`, `RelClassScore`, `IsMeasurableRelClassScore`,
  `embedRelClassScore`, `relDiffClassScore`: policies, class-score functions, and reduced relative
  class-score parameterizations.
* `Statistics.Causal.DynamicTreatmentSpace.totalReward`, `propensityProd`, `ipwWeight`,
  `policyIndicator`, `valueFun`, `scoreValueFun`, `optimalValue`: IPW value functionals and bounds.
* `Statistics.Causal.DynamicTreatmentSpace.IsCondExpGivenHistoryAction`, `IsOptimalQFunctions`,
  `canonicalOptimalPolicy`, `SatisfiesSmallNoise`, `Statistics.Causal.blipFun`: conditional
  expectations given `(H_t, A_t)`, optimal Q-functions, blip functions, and Tsybakov small-noise
  margin conditions using `Statistics.Classification.marginGap`.
* `Statistics.Causal.DynamicTreatmentSpace.ulift`: universe lifting preserving standing
  assumptions, small-noise conditions, and value functionals.
-/

public section

namespace Statistics.Causal

open MeasureTheory
open scoped BigOperators ENNReal

universe u v u' v'

/-! ### Multi-stage DTR probability space -/

/-- A carrier-parameterized, universe-polymorphic `T`-stage Dynamic Treatment Regime (DTR)
probability space on sample space `Ω` with stagewise history spaces `H t` and `k t` categorical
treatments at stage `t : Fin T`. -/
structure DynamicTreatmentSpace (Ω : Type u) [MeasurableSpace Ω]
    {T : ℕ} (k : Fin T → ℕ) (H : Fin T → Type v) [∀ t, MeasurableSpace (H t)] where
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  isProbability : IsProbabilityMeasure P
  /-- Stage-`t` observed history map. -/
  history : (t : Fin T) → Ω → H t
  /-- Stage-`t` categorical treatment action. -/
  action : (t : Fin T) → Ω → Fin (k t)
  /-- Stage-`t` real-valued reward. -/
  reward : (t : Fin T) → Ω → ℝ
  /-- Stage-`t` propensity score `π_t(a | h)`. -/
  propensity : (t : Fin T) → H t → Fin (k t) → ℝ
  /-- Measurability of each history map. -/
  measurable_history : ∀ t, Measurable (history t)
  /-- Measurability of each action map. -/
  measurable_action : ∀ t, Measurable (action t)
  /-- Measurability of each reward map. -/
  measurable_reward : ∀ t, Measurable (reward t)
  /-- Measurability of each propensity coordinate in the history. -/
  measurable_propensity : ∀ t a, Measurable (fun h ↦ propensity t h a)
  /-- Filtration monotonicity of histories across stages. -/
  history_mono : ∀ ⦃s t : Fin T⦄, s ≤ t →
    MeasurableSpace.comap (history s) inferInstance ≤
      MeasurableSpace.comap (history t) inferInstance
  /-- Earlier actions are measurable with respect to later histories. -/
  action_le_history : ∀ ⦃s t : Fin T⦄, s < t →
    MeasurableSpace.comap (action s) inferInstance ≤
      MeasurableSpace.comap (history t) inferInstance
  /-- Earlier rewards are measurable with respect to later histories. -/
  reward_le_history : ∀ ⦃s t : Fin T⦄, s < t →
    MeasurableSpace.comap (reward s) inferInstance ≤
      MeasurableSpace.comap (history t) inferInstance
  /-- Nonnegativity of propensity scores. -/
  propensity_nonneg : ∀ t h a, 0 ≤ propensity t h a
  /-- Propensity scores sum to `1` across treatments at each stage and history. -/
  propensity_sum_one : ∀ t h, ∑ a : Fin (k t), propensity t h a = 1
  /-- Conditional probability specification of propensity scores given `history t`. -/
  propensity_spec : ∀ (t : Fin T) (a : Fin (k t)) (E : Set (H t)), MeasurableSet E →
    ∫ ω in (history t) ⁻¹' E, (if action t ω = a then (1 : ℝ) else 0) ∂P =
      ∫ ω in (history t) ⁻¹' E, propensity t (history t ω) a ∂P

namespace DynamicTreatmentSpace

variable {Ω : Type u} [MeasurableSpace Ω] {T : ℕ} {k : Fin T → ℕ}
  {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)]

/-- The probability measure instance on `M.P`. -/
instance instIsProbabilityMeasureP (M : DynamicTreatmentSpace Ω k H) :
    IsProbabilityMeasure M.P :=
  M.isProbability

/-- Every propensity score is bounded above by `1`. -/
theorem propensity_le_one (M : DynamicTreatmentSpace Ω k H) (t : Fin T) (h : H t)
    (a : Fin (k t)) : M.propensity t h a ≤ 1 := by
  calc M.propensity t h a
      ≤ ∑ b : Fin (k t), M.propensity t h b :=
        Finset.single_le_sum (f := fun b ↦ M.propensity t h b)
          (fun b _ ↦ M.propensity_nonneg t h b) (Finset.mem_univ a)
    _ = 1 := M.propensity_sum_one t h

/-- The underlying sample space `Ω` of a `DynamicTreatmentSpace` is nonempty. -/
theorem nonempty_omega (M : DynamicTreatmentSpace Ω k H) : Nonempty Ω := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h1 : M.P Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1
  exact zero_ne_one h1

/-- Any bounded measurable real-valued function on `Ω` is integrable with respect to `M.P`. -/
theorem integrable_of_abs_le {M : DynamicTreatmentSpace Ω k H} {f : Ω → ℝ} {C : ℝ}
    (hf : Measurable f) (hbdd : ∀ ω, |f ω| ≤ C) : Integrable f M.P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd ω)

/-! ### Standing assumptions -/

/-- Strict positivity (overlap) of propensity scores bounded below by `Cπ ∈ (0, 1)`. -/
def SatisfiesPositivity (M : DynamicTreatmentSpace Ω k H) : Prop :=
  ∃ Cπ : ℝ, 0 < Cπ ∧ Cπ < 1 ∧ ∀ t h a, Cπ < M.propensity t h a

/-- Definitional expansion of `SatisfiesPositivity`. -/
theorem satisfiesPositivity_def (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesPositivity ↔
      ∃ Cπ : ℝ, 0 < Cπ ∧ Cπ < 1 ∧ ∀ t h a, Cπ < M.propensity t h a := Iff.rfl

/-- Simp characterization of `SatisfiesPositivity`. -/
@[simp, grind =] theorem satisfiesPositivity_iff (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesPositivity ↔
      ∃ Cπ : ℝ, 0 < Cπ ∧ Cπ < 1 ∧ ∀ t h a, Cπ < M.propensity t h a := Iff.rfl

/-- Uniform upper bound on stagewise rewards. -/
def RewardBoundedAbove (M : DynamicTreatmentSpace Ω k H) : Prop :=
  ∃ Cmax : ℝ, ∀ t ω, M.reward t ω ≤ Cmax

/-- Definitional expansion of `RewardBoundedAbove`. -/
theorem rewardBoundedAbove_def (M : DynamicTreatmentSpace Ω k H) :
    M.RewardBoundedAbove ↔ ∃ Cmax : ℝ, ∀ t ω, M.reward t ω ≤ Cmax := Iff.rfl

/-- Simp characterization of `RewardBoundedAbove`. -/
@[simp, grind =] theorem rewardBoundedAbove_iff (M : DynamicTreatmentSpace Ω k H) :
    M.RewardBoundedAbove ↔ ∃ Cmax : ℝ, ∀ t ω, M.reward t ω ≤ Cmax := Iff.rfl

/-- Strict uniform positivity of stagewise rewards. -/
def SatisfiesRewardPositivity (M : DynamicTreatmentSpace Ω k H) : Prop :=
  ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ t ω, Cmin < M.reward t ω

/-- Definitional expansion of `SatisfiesRewardPositivity`. -/
theorem satisfiesRewardPositivity_def (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesRewardPositivity ↔ ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ t ω, Cmin < M.reward t ω := Iff.rfl

/-- Simp characterization of `SatisfiesRewardPositivity`. -/
@[simp, grind =] theorem satisfiesRewardPositivity_iff (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesRewardPositivity ↔ ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ t ω, Cmin < M.reward t ω := Iff.rfl

/-- Pointwise nonnegativity of stagewise rewards. -/
def SatisfiesRewardNonneg (M : DynamicTreatmentSpace Ω k H) : Prop :=
  ∀ t ω, 0 ≤ M.reward t ω

/-- Definitional expansion of `SatisfiesRewardNonneg`. -/
theorem satisfiesRewardNonneg_def (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesRewardNonneg ↔ ∀ t ω, 0 ≤ M.reward t ω := Iff.rfl

/-- Simp characterization of `SatisfiesRewardNonneg`. -/
@[simp, grind =] theorem satisfiesRewardNonneg_iff (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesRewardNonneg ↔ ∀ t ω, 0 ≤ M.reward t ω := Iff.rfl

/-- Standard DTR regularity assumptions: strict propensity positivity, reward upper bound, and
strict reward positivity. -/
def SatisfiesStandardAssumptions (M : DynamicTreatmentSpace Ω k H) : Prop :=
  M.SatisfiesPositivity ∧ M.RewardBoundedAbove ∧ M.SatisfiesRewardPositivity

/-- Definitional expansion of `SatisfiesStandardAssumptions`. -/
theorem satisfiesStandardAssumptions_def (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesStandardAssumptions ↔
      M.SatisfiesPositivity ∧ M.RewardBoundedAbove ∧ M.SatisfiesRewardPositivity := Iff.rfl

/-- Characterization of `SatisfiesStandardAssumptions`. -/
theorem satisfiesStandardAssumptions_iff (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesStandardAssumptions ↔
      M.SatisfiesPositivity ∧ M.RewardBoundedAbove ∧ M.SatisfiesRewardPositivity := Iff.rfl

/-- Relaxed DTR regularity assumptions: strict propensity positivity, reward upper bound, and
reward nonnegativity. -/
def SatisfiesRelaxedAssumptions (M : DynamicTreatmentSpace Ω k H) : Prop :=
  M.SatisfiesPositivity ∧ M.RewardBoundedAbove ∧ M.SatisfiesRewardNonneg

/-- Definitional expansion of `SatisfiesRelaxedAssumptions`. -/
theorem satisfiesRelaxedAssumptions_def (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesRelaxedAssumptions ↔
      M.SatisfiesPositivity ∧ M.RewardBoundedAbove ∧ M.SatisfiesRewardNonneg := Iff.rfl

/-- Characterization of `SatisfiesRelaxedAssumptions`. -/
theorem satisfiesRelaxedAssumptions_iff (M : DynamicTreatmentSpace Ω k H) :
    M.SatisfiesRelaxedAssumptions ↔
      M.SatisfiesPositivity ∧ M.RewardBoundedAbove ∧ M.SatisfiesRewardNonneg := Iff.rfl

/-- Standard DTR regularity assumptions imply the relaxed assumptions. -/
theorem SatisfiesStandardAssumptions.toRelaxed {M : DynamicTreatmentSpace Ω k H}
    (h : M.SatisfiesStandardAssumptions) : M.SatisfiesRelaxedAssumptions := by
  refine ⟨h.1, h.2.1, ?_⟩
  obtain ⟨Cmin, hCmin_pos, hrew⟩ := h.2.2
  exact fun t ω ↦ (hCmin_pos.trans (hrew t ω)).le

/-- Standard DTR regularity assumptions entail `RewardBoundedAbove`. -/
theorem SatisfiesStandardAssumptions.rewardBoundedAbove {M : DynamicTreatmentSpace Ω k H}
    (h : M.SatisfiesStandardAssumptions) : M.RewardBoundedAbove :=
  h.2.1

/-- Relaxed DTR regularity assumptions entail `RewardBoundedAbove`. -/
theorem SatisfiesRelaxedAssumptions.rewardBoundedAbove {M : DynamicTreatmentSpace Ω k H}
    (h : M.SatisfiesRelaxedAssumptions) : M.RewardBoundedAbove :=
  h.2.1

/-! ### Policies, class scores, and relative class scores -/

/-- A deterministic multi-stage dynamic treatment regime mapping each stage history to an action. -/
abbrev Policy (_M : DynamicTreatmentSpace Ω k H) : Type v :=
  (t : Fin T) → H t → Fin (k t)

/-- Measurability of a deterministic policy at every stage. -/
def IsMeasurablePolicy (M : DynamicTreatmentSpace Ω k H) (d : M.Policy) : Prop :=
  ∀ t, Measurable (d t)

/-- Definitional expansion of `IsMeasurablePolicy`. -/
theorem isMeasurablePolicy_def (M : DynamicTreatmentSpace Ω k H) (d : M.Policy) :
    M.IsMeasurablePolicy d ↔ ∀ t, Measurable (d t) := Iff.rfl

/-- Simp characterization of `IsMeasurablePolicy`. -/
@[simp, grind =] theorem isMeasurablePolicy_iff (M : DynamicTreatmentSpace Ω k H) (d : M.Policy) :
    M.IsMeasurablePolicy d ↔ ∀ t, Measurable (d t) := Iff.rfl

/-- A multi-stage real-valued class-score function assigning a vector of action scores at each
stage history. -/
abbrev ClassScore (_M : DynamicTreatmentSpace Ω k H) : Type v :=
  (t : Fin T) → H t → Fin (k t) → ℝ

/-- Measurability of a class-score function at every stage. -/
def IsMeasurableClassScore (M : DynamicTreatmentSpace Ω k H) (f : M.ClassScore) : Prop :=
  ∀ t, Measurable (f t)

/-- Definitional expansion of `IsMeasurableClassScore`. -/
theorem isMeasurableClassScore_def (M : DynamicTreatmentSpace Ω k H) (f : M.ClassScore) :
    M.IsMeasurableClassScore f ↔ ∀ t, Measurable (f t) := Iff.rfl

/-- Simp characterization of `IsMeasurableClassScore`. -/
@[simp, grind =] theorem isMeasurableClassScore_iff (M : DynamicTreatmentSpace Ω k H)
    (f : M.ClassScore) : M.IsMeasurableClassScore f ↔ ∀ t, Measurable (f t) := Iff.rfl

/-- Deterministic policy induced by a class-score function via the largest-argmax link. -/
noncomputable def policyOfScore [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (f : M.ClassScore) : M.Policy :=
  fun t h ↦ Statistics.Classification.pred (f t h)

/-- Definitional expansion of `policyOfScore`. -/
theorem policyOfScore_def [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (f : M.ClassScore) :
    M.policyOfScore f = fun t h ↦ Statistics.Classification.pred (f t h) := by rfl

/-- Evaluation of `policyOfScore` at stage `t` and history `h`. -/
@[simp, grind =] theorem policyOfScore_apply [∀ t, NeZero (k t)]
    (M : DynamicTreatmentSpace Ω k H) (f : M.ClassScore) (t : Fin T) (h : H t) :
    M.policyOfScore f t h = Statistics.Classification.pred (f t h) := by rfl

/-- Every measurable class-score function induces a measurable policy. -/
theorem IsMeasurableClassScore.policyOfScore [∀ t, NeZero (k t)]
    {M : DynamicTreatmentSpace Ω k H} {f : M.ClassScore} (hf : M.IsMeasurableClassScore f) :
    M.IsMeasurablePolicy (M.policyOfScore f) :=
  fun t ↦ Statistics.Classification.measurable_pred.comp (hf t)

/-- A reduced multi-stage relative class-score function when stage `t` has `k' t + 1` actions,
storing the `k' t` pairwise differences relative to action `0`. -/
abbrev RelClassScore {k' : Fin T → ℕ}
    (_M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) : Type v :=
  (t : Fin T) → H t → Fin (k' t) → ℝ

/-- Measurability of a relative class-score function at every stage. -/
def IsMeasurableRelClassScore {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (g : M.RelClassScore) : Prop :=
  ∀ t, Measurable (g t)

/-- Definitional expansion of `IsMeasurableRelClassScore`. -/
theorem isMeasurableRelClassScore_def {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (g : M.RelClassScore) :
    M.IsMeasurableRelClassScore g ↔ ∀ t, Measurable (g t) := Iff.rfl

/-- Simp characterization of `IsMeasurableRelClassScore`. -/
@[simp, grind =] theorem isMeasurableRelClassScore_iff {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (g : M.RelClassScore) :
    M.IsMeasurableRelClassScore g ↔ ∀ t, Measurable (g t) := Iff.rfl

/-- Canonical embedding of a reduced relative class score into full `(k' t + 1)`-action scores
with coordinate `0` pinned to `0`. -/
def embedRelClassScore {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (g : M.RelClassScore) : M.ClassScore :=
  fun t h ↦ Statistics.Classification.embedRelScore (g t h)

/-- Definitional expansion of `embedRelClassScore`. -/
theorem embedRelClassScore_def {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (g : M.RelClassScore) :
    M.embedRelClassScore g = fun t h ↦ Statistics.Classification.embedRelScore (g t h) := by rfl

/-- Evaluation of `embedRelClassScore` at stage `t` and history `h`. -/
@[simp, grind =] theorem embedRelClassScore_apply {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (g : M.RelClassScore)
    (t : Fin T) (h : H t) :
    M.embedRelClassScore g t h = Statistics.Classification.embedRelScore (g t h) := by rfl

/-- Stagewise relative score differences `(f t h 0 - f t h j.succ)` of a full class score `f`. -/
def relDiffClassScore {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (f : M.ClassScore) : M.RelClassScore :=
  fun t h ↦ Statistics.Classification.relDiffFirst (f t h)

/-- Definitional expansion of `relDiffClassScore`. -/
theorem relDiffClassScore_def {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (f : M.ClassScore) :
    M.relDiffClassScore f = fun t h ↦ Statistics.Classification.relDiffFirst (f t h) := by rfl

/-- Evaluation of `relDiffClassScore` at stage `t` and history `h`. -/
@[simp, grind =] theorem relDiffClassScore_apply {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (f : M.ClassScore)
    (t : Fin T) (h : H t) :
    M.relDiffClassScore f t h = Statistics.Classification.relDiffFirst (f t h) := by rfl

/-- Embedding a measurable relative class score yields a measurable full class score. -/
theorem IsMeasurableRelClassScore.embedRelClassScore {k' : Fin T → ℕ}
    {M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H} {g : M.RelClassScore}
    (hg : M.IsMeasurableRelClassScore g) :
    M.IsMeasurableClassScore (M.embedRelClassScore g) :=
  fun t ↦ Statistics.Classification.measurable_embedRelScore.comp (hg t)

/-- Taking relative differences of a measurable class score yields a measurable relative score. -/
theorem IsMeasurableClassScore.relDiffClassScore {k' : Fin T → ℕ}
    {M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H} {f : M.ClassScore}
    (hf : M.IsMeasurableClassScore f) :
    M.IsMeasurableRelClassScore (M.relDiffClassScore f) :=
  fun t ↦ Statistics.Classification.measurable_relDiffFirst.comp (hf t)

/-- Taking relative differences recovers any embedded relative class score. -/
@[simp] theorem relDiffClassScore_embedRelClassScore {k' : Fin T → ℕ}
    (M : DynamicTreatmentSpace Ω (fun t ↦ k' t + 1) H) (g : M.RelClassScore) :
    M.relDiffClassScore (M.embedRelClassScore g) = g := by
  funext t h
  simp [Statistics.Classification.relDiffFirst_embedRelScore]

/-! ### IPW functionals and basic bounds -/

/-- Cumulative reward `∑ t, reward t ω` along a trajectory `ω`. -/
def totalReward (M : DynamicTreatmentSpace Ω k H) (ω : Ω) : ℝ :=
  ∑ t : Fin T, M.reward t ω

/-- Definitional expansion of `totalReward`. -/
theorem totalReward_def (M : DynamicTreatmentSpace Ω k H) :
    M.totalReward = fun ω ↦ ∑ t : Fin T, M.reward t ω := by rfl

/-- Evaluation of `totalReward` at `ω`. -/
@[simp, grind =] theorem totalReward_apply (M : DynamicTreatmentSpace Ω k H) (ω : Ω) :
    M.totalReward ω = ∑ t : Fin T, M.reward t ω := by rfl

/-- Product of observed stagewise propensity scores `∏ t, propensity t (history t ω) (action t ω)`.
-/
def propensityProd (M : DynamicTreatmentSpace Ω k H) (ω : Ω) : ℝ :=
  ∏ t : Fin T, M.propensity t (M.history t ω) (M.action t ω)

/-- Definitional expansion of `propensityProd`. -/
theorem propensityProd_def (M : DynamicTreatmentSpace Ω k H) :
    M.propensityProd = fun ω ↦ ∏ t : Fin T, M.propensity t (M.history t ω) (M.action t ω) := by
  rfl

/-- Evaluation of `propensityProd` at `ω`. -/
@[simp, grind =] theorem propensityProd_apply (M : DynamicTreatmentSpace Ω k H) (ω : Ω) :
    M.propensityProd ω = ∏ t : Fin T, M.propensity t (M.history t ω) (M.action t ω) := by rfl

/-- Inverse-probability-weighted total reward `totalReward ω / propensityProd ω`. -/
noncomputable def ipwWeight (M : DynamicTreatmentSpace Ω k H) (ω : Ω) : ℝ :=
  M.totalReward ω / M.propensityProd ω

/-- Definitional expansion of `ipwWeight`. -/
theorem ipwWeight_def (M : DynamicTreatmentSpace Ω k H) :
    M.ipwWeight = fun ω ↦ M.totalReward ω / M.propensityProd ω := by rfl

/-- Evaluation of `ipwWeight` at `ω`. -/
theorem ipwWeight_apply (M : DynamicTreatmentSpace Ω k H) (ω : Ω) :
    M.ipwWeight ω = M.totalReward ω / M.propensityProd ω := by rfl

/-- Trajectory indicator equal to `1` if `d` matches every observed action and `0` otherwise. -/
def policyIndicator (M : DynamicTreatmentSpace Ω k H) (d : M.Policy) (ω : Ω) : ℝ :=
  ∏ t : Fin T, if d t (M.history t ω) = M.action t ω then 1 else 0

/-- Definitional expansion of `policyIndicator`. -/
theorem policyIndicator_def (M : DynamicTreatmentSpace Ω k H) (d : M.Policy) :
    M.policyIndicator d =
      fun ω ↦ ∏ t : Fin T, if d t (M.history t ω) = M.action t ω then 1 else 0 := by rfl

/-- Evaluation of `policyIndicator` at `d` and `ω`. -/
@[simp, grind =] theorem policyIndicator_apply (M : DynamicTreatmentSpace Ω k H)
    (d : M.Policy) (ω : Ω) :
    M.policyIndicator d ω =
      ∏ t : Fin T, if d t (M.history t ω) = M.action t ω then 1 else 0 := by rfl

/-- Inverse-probability-weighted value function of a policy `d`. -/
noncomputable def valueFun (M : DynamicTreatmentSpace Ω k H) (d : M.Policy) : ℝ :=
  ∫ ω, M.policyIndicator d ω * M.ipwWeight ω ∂M.P

/-- Definitional expansion of `valueFun`. -/
theorem valueFun_def (M : DynamicTreatmentSpace Ω k H) :
    M.valueFun = fun d ↦ ∫ ω, M.policyIndicator d ω * M.ipwWeight ω ∂M.P := by rfl

/-- Evaluation of `valueFun` at `d`. -/
theorem valueFun_apply (M : DynamicTreatmentSpace Ω k H) (d : M.Policy) :
    M.valueFun d = ∫ ω, M.policyIndicator d ω * M.ipwWeight ω ∂M.P := by rfl

/-- Value function of the policy induced by a class-score function `f`. -/
noncomputable def scoreValueFun [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (f : M.ClassScore) : ℝ :=
  M.valueFun (M.policyOfScore f)

/-- Definitional expansion of `scoreValueFun`. -/
theorem scoreValueFun_def [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H) :
    M.scoreValueFun = fun f ↦ M.valueFun (M.policyOfScore f) := by rfl

/-- Evaluation of `scoreValueFun` at `f`. -/
@[simp, grind =] theorem scoreValueFun_apply [∀ t, NeZero (k t)]
    (M : DynamicTreatmentSpace Ω k H) (f : M.ClassScore) :
    M.scoreValueFun f = M.valueFun (M.policyOfScore f) := by rfl

/-- Optimal value over all measurable class-score functions. -/
noncomputable def optimalValue [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H) : ℝ :=
  sSup (Set.range fun f : {f : M.ClassScore // M.IsMeasurableClassScore f} ↦ M.scoreValueFun f.1)

/-- Definitional expansion of `optimalValue`. -/
theorem optimalValue_def [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H) :
    M.optimalValue =
      sSup (Set.range fun f : {f : M.ClassScore // M.IsMeasurableClassScore f} ↦
        M.scoreValueFun f.1) := by rfl

/-- Under a uniform propensity lower bound `Cπ > 0`, the product of observed propensities is
bounded below by `Cπ ^ T`. -/
theorem propensityProd_ge_pow {M : DynamicTreatmentSpace Ω k H} {Cπ : ℝ} (hCπ : 0 < Cπ)
    (hprop : ∀ t h a, Cπ < M.propensity t h a) (ω : Ω) :
    Cπ ^ T ≤ M.propensityProd ω := by
  rw [propensityProd_apply]
  calc Cπ ^ T = ∏ _t : Fin T, Cπ := by simp
    _ ≤ ∏ t : Fin T, M.propensity t (M.history t ω) (M.action t ω) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hCπ.le) fun t _ ↦ (hprop t _ _).le

/-- Under `SatisfiesPositivity`, the product of observed propensities is strictly positive and
uniformly bounded below by `Cπ ^ T`. -/
theorem propensityProd_pos {M : DynamicTreatmentSpace Ω k H} (hpos : M.SatisfiesPositivity) :
    ∃ Cπ : ℝ, 0 < Cπ ∧ Cπ < 1 ∧
      ∀ ω : Ω, Cπ ^ T ≤ M.propensityProd ω ∧ 0 < M.propensityProd ω := by
  obtain ⟨Cπ, hCπ_pos, hCπ_lt, hprop⟩ := hpos
  refine ⟨Cπ, hCπ_pos, hCπ_lt, fun ω ↦ ?_⟩
  have hge := M.propensityProd_ge_pow hCπ_pos hprop ω
  exact ⟨hge, lt_of_lt_of_le (pow_pos hCπ_pos T) hge⟩

/-- Under `SatisfiesRelaxedAssumptions`, the IPW weight is pointwise nonnegative and uniformly
bounded above by `(T * Cmax) / Cπ ^ T`. -/
theorem ipwWeight_bdd {M : DynamicTreatmentSpace Ω k H} (hrel : M.SatisfiesRelaxedAssumptions) :
    ∃ Cπ Cmax : ℝ, 0 < Cπ ∧ Cπ < 1 ∧ 0 ≤ Cmax ∧
      ∀ ω : Ω, 0 ≤ M.ipwWeight ω ∧ M.ipwWeight ω ≤ (T : ℝ) * Cmax / Cπ ^ T := by
  obtain ⟨⟨Cπ, hCπ_pos, hCπ_lt, hprop⟩, ⟨Cmax0, hmax0⟩, hnonneg⟩ := hrel
  let Cmax : ℝ := max Cmax0 0
  have hCmax_nonneg : 0 ≤ Cmax := le_max_right Cmax0 0
  refine ⟨Cπ, Cmax, hCπ_pos, hCπ_lt, hCmax_nonneg, fun ω ↦ ?_⟩
  have htot_nonneg : 0 ≤ M.totalReward ω := Finset.sum_nonneg fun t _ ↦ hnonneg t ω
  have htot_le : M.totalReward ω ≤ (T : ℝ) * Cmax := by
    rw [totalReward_apply]
    calc ∑ t : Fin T, M.reward t ω
        ≤ ∑ _t : Fin T, Cmax :=
          Finset.sum_le_sum fun t _ ↦ (hmax0 t ω).trans (le_max_left Cmax0 0)
      _ = (T : ℝ) * Cmax := by simp
  have hprod_ge : Cπ ^ T ≤ M.propensityProd ω := M.propensityProd_ge_pow hCπ_pos hprop ω
  have hpow_pos : 0 < Cπ ^ T := pow_pos hCπ_pos T
  have hprod_pos : 0 < M.propensityProd ω := lt_of_lt_of_le hpow_pos hprod_ge
  refine ⟨div_nonneg htot_nonneg hprod_pos.le, ?_⟩
  rw [ipwWeight_apply]
  exact (div_le_div_of_nonneg_right htot_le hprod_pos.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg T) hCmax_nonneg) hpow_pos hprod_ge)

/-- The inverse-probability-weighted total reward `M.ipwWeight` is measurable. -/
theorem measurable_ipwWeight (M : DynamicTreatmentSpace Ω k H) : Measurable M.ipwWeight := by
  rw [ipwWeight_def]
  have htot : Measurable M.totalReward := by
    rw [totalReward_def]
    exact Finset.measurable_sum Finset.univ fun t _ ↦ M.measurable_reward t
  have hprod : Measurable M.propensityProd := by
    rw [propensityProd_def]
    refine Finset.measurable_prod Finset.univ fun t _ ↦ ?_
    have hpi : Measurable (fun p : H t × Fin (k t) ↦ M.propensity t p.1 p.2) :=
      measurable_from_prod_countable_left fun a ↦ M.measurable_propensity t a
    exact hpi.comp ((M.measurable_history t).prodMk (M.measurable_action t))
  exact htot.div hprod

/-- Every policy indicator takes values in `[0, 1]`. -/
theorem policyIndicator_bounds (M : DynamicTreatmentSpace Ω k H) (d : M.Policy) (ω : Ω) :
    0 ≤ M.policyIndicator d ω ∧ M.policyIndicator d ω ≤ 1 := by
  rw [policyIndicator_apply]
  exact ⟨Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
    Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
      (fun _ _ ↦ by split_ifs <;> norm_num)⟩

/-- Every measurable policy has a measurable trajectory indicator. -/
theorem measurable_policyIndicator (M : DynamicTreatmentSpace Ω k H) {d : M.Policy}
    (hd : M.IsMeasurablePolicy d) : Measurable (M.policyIndicator d) := by
  rw [policyIndicator_def]
  refine Finset.measurable_prod Finset.univ fun t _ ↦ ?_
  have hset : MeasurableSet {ω : Ω | d t (M.history t ω) = M.action t ω} :=
    measurableSet_eq_fun ((hd t).comp (M.measurable_history t)) (M.measurable_action t)
  exact measurable_const.ite hset measurable_const

/-- Under `SatisfiesRelaxedAssumptions`, the range of `scoreValueFun` over measurable class scores
is bounded above. -/
theorem scoreValueFun_bddAbove [∀ t, NeZero (k t)] {M : DynamicTreatmentSpace Ω k H}
    (hrel : M.SatisfiesRelaxedAssumptions) :
    BddAbove (Set.range fun f : {f : M.ClassScore // M.IsMeasurableClassScore f} ↦
      M.scoreValueFun f.1) := by
  obtain ⟨Cπ, Cmax, _, _, _, hbdd⟩ := M.ipwWeight_bdd hrel
  let B : ℝ := (T : ℝ) * Cmax / Cπ ^ T
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨f, hf⟩, rfl⟩
  dsimp only
  rw [scoreValueFun_apply, valueFun_apply]
  have hle : ∀ ω, M.policyIndicator (M.policyOfScore f) ω * M.ipwWeight ω ≤ B := fun ω ↦ by
    have ⟨_, h1⟩ := M.policyIndicator_bounds (M.policyOfScore f) ω
    have ⟨hw0, hwB⟩ := hbdd ω
    exact (mul_le_mul h1 hwB hw0 zero_le_one).trans_eq (one_mul B)
  have hint : Integrable (fun ω ↦ M.policyIndicator (M.policyOfScore f) ω * M.ipwWeight ω) M.P :=
    M.integrable_of_abs_le
      ((M.measurable_policyIndicator hf.policyOfScore).mul M.measurable_ipwWeight) fun ω ↦ by
      have ⟨h0, _⟩ := M.policyIndicator_bounds (M.policyOfScore f) ω
      rw [abs_of_nonneg (mul_nonneg h0 (hbdd ω).1)]
      exact hle ω
  calc ∫ ω, M.policyIndicator (M.policyOfScore f) ω * M.ipwWeight ω ∂M.P
      ≤ ∫ _ω, B ∂M.P := integral_mono hint (integrable_const B) hle
    _ = B := by simp

/-- Law of iterated expectations for the stage-`t` action indicator against any measurable function
of the stage-`t` history. -/
theorem integral_mul_indicator_eq_propensity (M : DynamicTreatmentSpace Ω k H) (t : Fin T)
    (a : Fin (k t)) {g : H t → ℝ} (hg_meas : Measurable g) :
    ∫ ω, g (M.history t ω) * (if M.action t ω = a then (1 : ℝ) else 0) ∂M.P =
      ∫ ω, g (M.history t ω) * M.propensity t (M.history t ω) a ∂M.P := by
  let S : Set Ω := (M.action t) ⁻¹' {a}
  have hS : MeasurableSet S := M.measurable_action t (measurableSet_singleton a)
  let pFun : Ω → ℝ := fun ω ↦ M.propensity t (M.history t ω) a
  have hp_meas : Measurable pFun := (M.measurable_propensity t a).comp (M.measurable_history t)
  have hp_nonneg : ∀ ω, 0 ≤ pFun ω := fun ω ↦ M.propensity_nonneg t (M.history t ω) a
  let μ₁ : Measure (H t) := (M.P.restrict S).map (M.history t)
  let μ₂ : Measure (H t) :=
    (M.P.withDensity (fun ω ↦ ENNReal.ofReal (pFun ω))).map (M.history t)
  have hμ_eq : μ₁ = μ₂ := by
    refine Measure.ext fun E hE ↦ ?_
    have hpre : MeasurableSet ((M.history t) ⁻¹' E) := M.measurable_history t hE
    rw [Measure.map_apply (M.measurable_history t) hE,
      Measure.map_apply (M.measurable_history t) hE,
      Measure.restrict_apply hpre, withDensity_apply _ hpre]
    have h1 : ENNReal.ofReal
        (∫ ω in (M.history t) ⁻¹' E, (if M.action t ω = a then (1 : ℝ) else 0) ∂M.P) =
        M.P ((M.history t) ⁻¹' E ∩ S) := by
      have hind : (fun ω ↦ if M.action t ω = a then (1 : ℝ) else 0) =
          S.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : M.action t ω = a <;> simp [S, hω]
      rw [hind, integral_indicator hS, Measure.restrict_restrict hS, Set.inter_comm]
      simp [Measure.real]
    have hp_int : IntegrableOn pFun ((M.history t) ⁻¹' E) M.P :=
      (M.integrable_of_abs_le hp_meas fun ω ↦ by
        rw [abs_of_nonneg (hp_nonneg ω)]
        exact M.propensity_le_one t (M.history t ω) a).integrableOn
    have h2 : ENNReal.ofReal (∫ ω in (M.history t) ⁻¹' E, pFun ω ∂M.P) =
        ∫⁻ ω in (M.history t) ⁻¹' E, ENNReal.ofReal (pFun ω) ∂M.P :=
      ofReal_integral_eq_lintegral_ofReal hp_int (Filter.Eventually.of_forall hp_nonneg)
    rw [← h1, ← h2, M.propensity_spec t a E hE]
  have hlhs : ∫ h, g h ∂μ₁ =
      ∫ ω, g (M.history t ω) * (if M.action t ω = a then (1 : ℝ) else 0) ∂M.P := by
    rw [integral_map (M.measurable_history t).aemeasurable hg_meas.aestronglyMeasurable,
      ← integral_indicator hS]
    congr 1; ext ω; by_cases hω : M.action t ω = a <;> simp [S, hω]
  have hrhs : ∫ h, g h ∂μ₂ = ∫ ω, g (M.history t ω) * pFun ω ∂M.P := by
    rw [integral_map (M.measurable_history t).aemeasurable hg_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext ω; rw [ENNReal.toReal_ofReal (hp_nonneg ω), smul_eq_mul, mul_comm]
  exact hlhs.symm.trans ((by rw [hμ_eq] : ∫ h, g h ∂μ₁ = ∫ h, g h ∂μ₂).trans hrhs)

/-! ### Conditional expectations, optimal Q-functions, and small-noise margin condition -/

/-- Specification that `q (history t ω) (action t ω)` is a version of the conditional expectation
`E[Z | H_t, A_t]` on all measurable cylinder rectangles `H_t ∈ E, A_t = a`. -/
def IsCondExpGivenHistoryAction (M : DynamicTreatmentSpace Ω k H) (Z : Ω → ℝ) (t : Fin T)
    (q : H t → Fin (k t) → ℝ) : Prop :=
  (∀ a, Measurable (fun h ↦ q h a)) ∧
    ∀ (a : Fin (k t)) (E : Set (H t)), MeasurableSet E →
      ∫ ω in (M.history t) ⁻¹' E ∩ (M.action t) ⁻¹' {a}, Z ω ∂M.P =
        ∫ ω in (M.history t) ⁻¹' E ∩ (M.action t) ⁻¹' {a}, q (M.history t ω) a ∂M.P

/-- Definitional expansion of `IsCondExpGivenHistoryAction`. -/
theorem isCondExpGivenHistoryAction_def (M : DynamicTreatmentSpace Ω k H) (Z : Ω → ℝ)
    (t : Fin T) (q : H t → Fin (k t) → ℝ) :
    M.IsCondExpGivenHistoryAction Z t q ↔
      (∀ a, Measurable (fun h ↦ q h a)) ∧
        ∀ (a : Fin (k t)) (E : Set (H t)), MeasurableSet E →
          ∫ ω in (M.history t) ⁻¹' E ∩ (M.action t) ⁻¹' {a}, Z ω ∂M.P =
            ∫ ω in (M.history t) ⁻¹' E ∩ (M.action t) ⁻¹' {a}, q (M.history t ω) a ∂M.P :=
  Iff.rfl

/-- Simp characterization of `IsCondExpGivenHistoryAction`. -/
@[simp, grind =] theorem isCondExpGivenHistoryAction_iff (M : DynamicTreatmentSpace Ω k H)
    (Z : Ω → ℝ) (t : Fin T) (q : H t → Fin (k t) → ℝ) :
    M.IsCondExpGivenHistoryAction Z t q ↔
      (∀ a, Measurable (fun h ↦ q h a)) ∧
        ∀ (a : Fin (k t)) (E : Set (H t)), MeasurableSet E →
          ∫ ω in (M.history t) ⁻¹' E ∩ (M.action t) ⁻¹' {a}, Z ω ∂M.P =
            ∫ ω in (M.history t) ⁻¹' E ∩ (M.action t) ⁻¹' {a}, q (M.history t ω) a ∂M.P :=
  Iff.rfl

/-- Backward Bellman recursion characterizing a family of optimal stagewise Q-functions. -/
def IsOptimalQFunctions [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (Q : (t : Fin T) → H t → Fin (k t) → ℝ) : Prop :=
  ∀ t : Fin T,
    if h : t.val + 1 < T then
      M.IsCondExpGivenHistoryAction
        (fun ω ↦ M.reward t ω +
          Statistics.Classification.vecMax (Q ⟨t.val + 1, h⟩ (M.history ⟨t.val + 1, h⟩ ω)))
        t (Q t)
    else
      M.IsCondExpGivenHistoryAction (M.reward t) t (Q t)

/-- Definitional expansion of `IsOptimalQFunctions`. -/
theorem isOptimalQFunctions_def [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (Q : (t : Fin T) → H t → Fin (k t) → ℝ) :
    M.IsOptimalQFunctions Q ↔
      ∀ t : Fin T,
        if h : t.val + 1 < T then
          M.IsCondExpGivenHistoryAction
            (fun ω ↦ M.reward t ω +
              Statistics.Classification.vecMax (Q ⟨t.val + 1, h⟩ (M.history ⟨t.val + 1, h⟩ ω)))
            t (Q t)
        else
          M.IsCondExpGivenHistoryAction (M.reward t) t (Q t) := Iff.rfl

/-- Characterization of `IsOptimalQFunctions`. -/
theorem isOptimalQFunctions_iff [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (Q : (t : Fin T) → H t → Fin (k t) → ℝ) :
    M.IsOptimalQFunctions Q ↔
      ∀ t : Fin T,
        if h : t.val + 1 < T then
          M.IsCondExpGivenHistoryAction
            (fun ω ↦ M.reward t ω +
              Statistics.Classification.vecMax (Q ⟨t.val + 1, h⟩ (M.history ⟨t.val + 1, h⟩ ω)))
            t (Q t)
        else
          M.IsCondExpGivenHistoryAction (M.reward t) t (Q t) := Iff.rfl

/-- Canonical greedy policy associated with a family of Q-functions via largest-argmax. -/
noncomputable def canonicalOptimalPolicy [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (Q : (t : Fin T) → H t → Fin (k t) → ℝ) : M.Policy :=
  fun t h ↦ Statistics.Classification.pred (Q t h)

/-- Definitional expansion of `canonicalOptimalPolicy`. -/
theorem canonicalOptimalPolicy_def [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (Q : (t : Fin T) → H t → Fin (k t) → ℝ) :
    M.canonicalOptimalPolicy Q = fun t h ↦ Statistics.Classification.pred (Q t h) := by rfl

/-- Evaluation of `canonicalOptimalPolicy` at stage `t` and history `h`. -/
@[simp, grind =] theorem canonicalOptimalPolicy_apply [∀ t, NeZero (k t)]
    (M : DynamicTreatmentSpace Ω k H) (Q : (t : Fin T) → H t → Fin (k t) → ℝ)
    (t : Fin T) (h : H t) :
    M.canonicalOptimalPolicy Q t h = Statistics.Classification.pred (Q t h) := by rfl

/-- Multiclass Tsybakov small-noise condition on a family of stagewise Q-functions with margin
exponent `α`, expressed via `Statistics.Classification.marginGap`. -/
def SatisfiesSmallNoise [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (Q : (t : Fin T) → H t → Fin (k t) → ℝ) (α : ℝ) : Prop :=
  ∃ C z₀ : ℝ, 0 < C ∧ 0 < z₀ ∧
    ∀ z : ℝ, 0 < z → z ≤ z₀ →
      M.P.real {ω | ∃ t : Fin T, Statistics.Classification.marginGap (Q t (M.history t ω)) ≤ z} ≤
        C * z ^ (1 + α)

/-- Definitional expansion of `SatisfiesSmallNoise`. -/
theorem satisfiesSmallNoise_def [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (Q : (t : Fin T) → H t → Fin (k t) → ℝ) (α : ℝ) :
    M.SatisfiesSmallNoise Q α ↔
      ∃ C z₀ : ℝ, 0 < C ∧ 0 < z₀ ∧
        ∀ z : ℝ, 0 < z → z ≤ z₀ →
          M.P.real
            {ω | ∃ t : Fin T, Statistics.Classification.marginGap (Q t (M.history t ω)) ≤ z} ≤
            C * z ^ (1 + α) := Iff.rfl

/-- Simp characterization of `SatisfiesSmallNoise`. -/
@[simp, grind =] theorem satisfiesSmallNoise_iff [∀ t, NeZero (k t)]
    (M : DynamicTreatmentSpace Ω k H) (Q : (t : Fin T) → H t → Fin (k t) → ℝ) (α : ℝ) :
    M.SatisfiesSmallNoise Q α ↔
      ∃ C z₀ : ℝ, 0 < C ∧ 0 < z₀ ∧
        ∀ z : ℝ, 0 < z → z ≤ z₀ →
          M.P.real
            {ω | ∃ t : Fin T, Statistics.Classification.marginGap (Q t (M.history t ω)) ≤ z} ≤
            C * z ^ (1 + α) := Iff.rfl

end DynamicTreatmentSpace

/-- Stagewise blip (contrast) function `Q_t(h, 0) - Q_t(h, j + 1)` comparing baseline action `0`
against each non-baseline action `j.succ`. -/
def blipFun {T : ℕ} {k' : Fin T → ℕ} {H : Fin T → Type v}
    (Q : (t : Fin T) → H t → Fin (k' t + 1) → ℝ) (t : Fin T) (h : H t) (j : Fin (k' t)) : ℝ :=
  Q t h 0 - Q t h j.succ

/-- Definitional expansion of `blipFun`. -/
theorem blipFun_def {T : ℕ} {k' : Fin T → ℕ} {H : Fin T → Type v}
    (Q : (t : Fin T) → H t → Fin (k' t + 1) → ℝ) :
    blipFun Q = fun t h j ↦ Q t h 0 - Q t h j.succ := by rfl

/-- Evaluation of `blipFun` at stage `t`, history `h`, and contrast index `j`. -/
@[simp, grind =] theorem blipFun_apply {T : ℕ} {k' : Fin T → ℕ} {H : Fin T → Type v}
    (Q : (t : Fin T) → H t → Fin (k' t + 1) → ℝ) (t : Fin T) (h : H t) (j : Fin (k' t)) :
    blipFun Q t h j = Q t h 0 - Q t h j.succ := by rfl

/-- The blip vector at `(t, h)` coincides with `Statistics.Classification.relDiffFirst (Q t h)`. -/
theorem blipFun_eq_relDiffFirst {T : ℕ} {k' : Fin T → ℕ} {H : Fin T → Type v}
    (Q : (t : Fin T) → H t → Fin (k' t + 1) → ℝ) (t : Fin T) (h : H t) :
    blipFun Q t h = Statistics.Classification.relDiffFirst (Q t h) := by
  funext j
  simp [Statistics.Classification.relDiffFirst_apply]

/-! ### Universe lifting of DTR spaces -/

namespace DynamicTreatmentSpace

variable {Ω : Type u} [MeasurableSpace Ω] {T : ℕ} {k : Fin T → ℕ}
  {H : Fin T → Type v} [∀ t, MeasurableSpace (H t)]

private theorem comap_ulift_up {α : Type u} [m : MeasurableSpace α] :
    MeasurableSpace.comap (ULift.up : α → ULift.{u'} α) inferInstance = m := by
  have hup : Measurable (ULift.up : α → ULift.{u'} α) :=
    (@MeasurableEquiv.ulift.{u, u'} α m).symm.measurable
  have hdown : Measurable (ULift.down : ULift.{u'} α → α) :=
    (@MeasurableEquiv.ulift.{u, u'} α m).measurable
  refine le_antisymm hup.comap_le ?_
  calc m = MeasurableSpace.comap (ULift.down ∘ (ULift.up : α → ULift.{u'} α)) m :=
        MeasurableSpace.comap_id.symm
    _ = MeasurableSpace.comap (ULift.up : α → ULift.{u'} α) (MeasurableSpace.comap ULift.down m) :=
        MeasurableSpace.comap_comp.symm
    _ ≤ MeasurableSpace.comap (ULift.up : α → ULift.{u'} α) inferInstance :=
        MeasurableSpace.comap_mono hdown.comap_le

/-- Lift a `DynamicTreatmentSpace Ω k H` to `ULift.{u'} Ω` and `fun t ↦ ULift.{v'} (H t)`. -/
noncomputable def ulift (M : DynamicTreatmentSpace Ω k H) :
    DynamicTreatmentSpace (ULift.{u'} Ω) k (fun t ↦ ULift.{v'} (H t)) where
  P := M.P.map (@MeasurableEquiv.ulift.{u, u'} Ω _).symm
  isProbability :=
    ⟨by
      rw [Measure.map_apply (@MeasurableEquiv.ulift.{u, u'} Ω _).symm.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  history := fun t ω ↦ ULift.up (M.history t ω.down)
  action := fun t ω ↦ M.action t ω.down
  reward := fun t ω ↦ M.reward t ω.down
  propensity := fun t h a ↦ M.propensity t h.down a
  measurable_history := fun t ↦
    ((@MeasurableEquiv.ulift.{v, v'} (H t) _).symm.measurable.comp (M.measurable_history t)).comp
      (@MeasurableEquiv.ulift.{u, u'} Ω _).measurable
  measurable_action := fun t ↦
    (M.measurable_action t).comp (@MeasurableEquiv.ulift.{u, u'} Ω _).measurable
  measurable_reward := fun t ↦
    (M.measurable_reward t).comp (@MeasurableEquiv.ulift.{u, u'} Ω _).measurable
  measurable_propensity := fun t a ↦
    (M.measurable_propensity t a).comp (@MeasurableEquiv.ulift.{v, v'} (H t) _).measurable
  history_mono := fun s t hst ↦ by
    have hs : (fun ω : ULift.{u'} Ω ↦ ULift.up (M.history s ω.down)) =
        ULift.up ∘ (M.history s ∘ ULift.down) := rfl
    have ht : (fun ω : ULift.{u'} Ω ↦ ULift.up (M.history t ω.down)) =
        ULift.up ∘ (M.history t ∘ ULift.down) := rfl
    rw [hs, ht]
    simp_rw [← MeasurableSpace.comap_comp, comap_ulift_up]
    exact MeasurableSpace.comap_mono (M.history_mono hst)
  action_le_history := fun s t hst ↦ by
    have ha : (fun ω : ULift.{u'} Ω ↦ M.action s ω.down) = M.action s ∘ ULift.down := rfl
    have ht : (fun ω : ULift.{u'} Ω ↦ ULift.up (M.history t ω.down)) =
        ULift.up ∘ (M.history t ∘ ULift.down) := rfl
    rw [ha, ht]
    simp_rw [← MeasurableSpace.comap_comp, comap_ulift_up]
    exact MeasurableSpace.comap_mono (M.action_le_history hst)
  reward_le_history := fun s t hst ↦ by
    have hr : (fun ω : ULift.{u'} Ω ↦ M.reward s ω.down) = M.reward s ∘ ULift.down := rfl
    have ht : (fun ω : ULift.{u'} Ω ↦ ULift.up (M.history t ω.down)) =
        ULift.up ∘ (M.history t ∘ ULift.down) := rfl
    rw [hr, ht]
    simp_rw [← MeasurableSpace.comap_comp, comap_ulift_up]
    exact MeasurableSpace.comap_mono (M.reward_le_history hst)
  propensity_nonneg := fun t h a ↦ M.propensity_nonneg t h.down a
  propensity_sum_one := fun t h ↦ M.propensity_sum_one t h.down
  propensity_spec := fun t a E hE ↦ by
    let eΩ := (@MeasurableEquiv.ulift.{u, u'} Ω _).symm
    let eH := (@MeasurableEquiv.ulift.{v, v'} (H t) _).symm
    have hE' : MeasurableSet (eH ⁻¹' E) := eH.measurable hE
    rw [eΩ.measurableEmbedding.setIntegral_map, eΩ.measurableEmbedding.setIntegral_map]
    exact M.propensity_spec t a (eH ⁻¹' E) hE'

/-- Measure projection of `ulift`. -/
@[simp] theorem ulift_P (M : DynamicTreatmentSpace Ω k H) :
    (M.ulift.{u, v, u', v'}).P = M.P.map (@MeasurableEquiv.ulift.{u, u'} Ω _).symm := by rfl

/-- History projection of `ulift`. -/
@[simp] theorem ulift_history (M : DynamicTreatmentSpace Ω k H) (t : Fin T) (ω : ULift.{u'} Ω) :
    (M.ulift.{u, v, u', v'}).history t ω = ULift.up (M.history t ω.down) := by rfl

/-- Action projection of `ulift`. -/
@[simp] theorem ulift_action (M : DynamicTreatmentSpace Ω k H) (t : Fin T) (ω : ULift.{u'} Ω) :
    (M.ulift.{u, v, u', v'}).action t ω = M.action t ω.down := by rfl

/-- Reward projection of `ulift`. -/
@[simp] theorem ulift_reward (M : DynamicTreatmentSpace Ω k H) (t : Fin T) (ω : ULift.{u'} Ω) :
    (M.ulift.{u, v, u', v'}).reward t ω = M.reward t ω.down := by rfl

/-- Propensity projection of `ulift`. -/
@[simp] theorem ulift_propensity (M : DynamicTreatmentSpace Ω k H) (t : Fin T)
    (h : ULift.{v'} (H t)) (a : Fin (k t)) :
    (M.ulift.{u, v, u', v'}).propensity t h a = M.propensity t h.down a := by rfl

/-- `ulift` preserves `ipwWeight`. -/
@[simp] theorem ulift_ipwWeight (M : DynamicTreatmentSpace Ω k H) (ω : ULift.{u'} Ω) :
    (M.ulift.{u, v, u', v'}).ipwWeight ω = M.ipwWeight ω.down := by
  simp [ipwWeight_apply]

/-- Pulling back a measurable class score from `M.ulift` along `ULift.up` preserves measurability.
-/
theorem isMeasurableClassScore_ulift_down {M : DynamicTreatmentSpace Ω k H}
    {f : (M.ulift.{u, v, u', v'}).ClassScore}
    (hf : (M.ulift.{u, v, u', v'}).IsMeasurableClassScore f) :
    M.IsMeasurableClassScore (fun t h ↦ f t (ULift.up h)) :=
  fun t ↦ (hf t).comp (@MeasurableEquiv.ulift.{v, v'} (H t) _).symm.measurable

/-- Pushing forward a measurable class score to `M.ulift` along `ULift.down` preserves
measurability. -/
theorem isMeasurableClassScore_ulift_up {M : DynamicTreatmentSpace Ω k H}
    {f : M.ClassScore} (hf : M.IsMeasurableClassScore f) :
    (M.ulift.{u, v, u', v'}).IsMeasurableClassScore (fun t h ↦ f t h.down) :=
  fun t ↦ (hf t).comp (@MeasurableEquiv.ulift.{v, v'} (H t) _).measurable

/-- `ulift` preserves `SatisfiesPositivity`. -/
theorem ulift_satisfiesPositivity (M : DynamicTreatmentSpace Ω k H) :
    (M.ulift.{u, v, u', v'}).SatisfiesPositivity ↔ M.SatisfiesPositivity :=
  ⟨fun ⟨Cπ, h1, h2, h3⟩ ↦ ⟨Cπ, h1, h2, fun t h a ↦ h3 t (ULift.up h) a⟩,
   fun ⟨Cπ, h1, h2, h3⟩ ↦ ⟨Cπ, h1, h2, fun t h a ↦ h3 t h.down a⟩⟩

/-- `ulift` preserves `RewardBoundedAbove`. -/
theorem ulift_rewardBoundedAbove (M : DynamicTreatmentSpace Ω k H) :
    (M.ulift.{u, v, u', v'}).RewardBoundedAbove ↔ M.RewardBoundedAbove :=
  ⟨fun ⟨Cmax, h⟩ ↦ ⟨Cmax, fun t ω ↦ h t (ULift.up ω)⟩,
   fun ⟨Cmax, h⟩ ↦ ⟨Cmax, fun t ω ↦ h t ω.down⟩⟩

/-- `ulift` preserves `SatisfiesRewardPositivity`. -/
theorem ulift_satisfiesRewardPositivity (M : DynamicTreatmentSpace Ω k H) :
    (M.ulift.{u, v, u', v'}).SatisfiesRewardPositivity ↔ M.SatisfiesRewardPositivity :=
  ⟨fun ⟨Cmin, h1, h2⟩ ↦ ⟨Cmin, h1, fun t ω ↦ h2 t (ULift.up ω)⟩,
   fun ⟨Cmin, h1, h2⟩ ↦ ⟨Cmin, h1, fun t ω ↦ h2 t ω.down⟩⟩

/-- `ulift` preserves `SatisfiesRewardNonneg`. -/
theorem ulift_satisfiesRewardNonneg (M : DynamicTreatmentSpace Ω k H) :
    (M.ulift.{u, v, u', v'}).SatisfiesRewardNonneg ↔ M.SatisfiesRewardNonneg :=
  ⟨fun h t ω ↦ h t (ULift.up ω), fun h t ω ↦ h t ω.down⟩

/-- `ulift` preserves `SatisfiesStandardAssumptions`. -/
theorem ulift_satisfiesStandardAssumptions (M : DynamicTreatmentSpace Ω k H) :
    (M.ulift.{u, v, u', v'}).SatisfiesStandardAssumptions ↔ M.SatisfiesStandardAssumptions := by
  rw [satisfiesStandardAssumptions_iff, satisfiesStandardAssumptions_iff,
    ulift_satisfiesPositivity, ulift_rewardBoundedAbove, ulift_satisfiesRewardPositivity]

/-- `ulift` preserves `SatisfiesRelaxedAssumptions`. -/
theorem ulift_satisfiesRelaxedAssumptions (M : DynamicTreatmentSpace Ω k H) :
    (M.ulift.{u, v, u', v'}).SatisfiesRelaxedAssumptions ↔ M.SatisfiesRelaxedAssumptions := by
  rw [satisfiesRelaxedAssumptions_iff, satisfiesRelaxedAssumptions_iff,
    ulift_satisfiesPositivity, ulift_rewardBoundedAbove, ulift_satisfiesRewardNonneg]

/-- `ulift` preserves `SatisfiesSmallNoise`. -/
theorem ulift_satisfiesSmallNoise [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (Q : (t : Fin T) → H t → Fin (k t) → ℝ) (α : ℝ) :
    (M.ulift.{u, v, u', v'}).SatisfiesSmallNoise (fun t h ↦ Q t h.down) α ↔
      M.SatisfiesSmallNoise Q α := by
  have hmeas_eq : ∀ z : ℝ,
      (M.ulift.{u, v, u', v'}).P.real
        {ω | ∃ t : Fin T,
          Statistics.Classification.marginGap (Q t ((M.ulift.{u, v, u', v'}).history t ω).down) ≤
            z} =
      M.P.real {ω | ∃ t : Fin T, Statistics.Classification.marginGap (Q t (M.history t ω)) ≤ z} :=
    fun z ↦ by
      rw [Measure.real, Measure.real, ulift_P]
      congr 1
      let eΩ := (@MeasurableEquiv.ulift.{u, u'} Ω _).symm
      rw [eΩ.measurableEmbedding.map_apply]
      rfl
  simp only [satisfiesSmallNoise_iff, hmeas_eq]

/-- `ulift` preserves the IPW value function for every policy. -/
theorem ulift_valueFun (M : DynamicTreatmentSpace Ω k H)
    (d : (M.ulift.{u, v, u', v'}).Policy) :
    (M.ulift.{u, v, u', v'}).valueFun d = M.valueFun (fun t h ↦ d t (ULift.up h)) := by
  rw [valueFun_apply, valueFun_apply, ulift_P]
  exact (@MeasurableEquiv.ulift.{u, u'} Ω _).symm.measurableEmbedding.integral_map
    (μ := M.P) (fun ω : ULift.{u'} Ω ↦
      (M.ulift.{u, v, u', v'}).policyIndicator d ω * (M.ulift.{u, v, u', v'}).ipwWeight ω)

/-- `ulift` preserves the score-induced value function for every class score. -/
theorem ulift_scoreValueFun [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H)
    (f : (M.ulift.{u, v, u', v'}).ClassScore) :
    (M.ulift.{u, v, u', v'}).scoreValueFun f = M.scoreValueFun (fun t h ↦ f t (ULift.up h)) := by
  rw [scoreValueFun_apply, scoreValueFun_apply, ulift_valueFun]; rfl

/-- `ulift` preserves `optimalValue`. -/
@[simp] theorem ulift_optimalValue [∀ t, NeZero (k t)] (M : DynamicTreatmentSpace Ω k H) :
    (M.ulift.{u, v, u', v'}).optimalValue = M.optimalValue := by
  rw [optimalValue_def, optimalValue_def]
  congr 1; ext r; simp only [Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨f, hf, hr⟩ ↦ ⟨fun t h ↦ f t (ULift.up h), isMeasurableClassScore_ulift_down hf,
      hr ▸ (M.ulift_scoreValueFun f).symm⟩,
    fun ⟨f, hf, hr⟩ ↦ ⟨fun t h ↦ f t h.down, isMeasurableClassScore_ulift_up hf,
      hr ▸ M.ulift_scoreValueFun (fun t h ↦ f t h.down)⟩⟩

end DynamicTreatmentSpace

/-! ### Non-degenerate two-stage witness -/

private abbrev TwoStageΩ : Type := Fin 2 × Fin 3 × Fin 2

private abbrev twoStageK : Fin 2 → ℕ := fun t ↦ (if t = 0 then 2 else 1) + 1

private abbrev twoStageH : Fin 2 → Type :=
  fun t ↦ match t with | ⟨0, _⟩ => Fin 2 | ⟨1, _⟩ => Fin 2 × Fin 3

private instance instMeasTwoStageH (t : Fin 2) : MeasurableSpace (twoStageH t) :=
  match t with
  | ⟨0, _⟩ => (inferInstance : MeasurableSpace (Fin 2))
  | ⟨1, _⟩ => (inferInstance : MeasurableSpace (Fin 2 × Fin 3))

private def twoStageHistory : (t : Fin 2) → TwoStageΩ → twoStageH t
  | ⟨0, _⟩, ω => ω.1
  | ⟨1, _⟩, ω => (ω.1, ω.2.1)

private def twoStageAction : (t : Fin 2) → TwoStageΩ → Fin (twoStageK t)
  | ⟨0, _⟩, ω => ω.2.1
  | ⟨1, _⟩, ω => ω.2.2

private def twoStageReward : (t : Fin 2) → TwoStageΩ → ℝ
  | ⟨0, _⟩, ω => 1 + (ω.1.val : ℝ) + (ω.2.1.val : ℝ)
  | ⟨1, _⟩, ω => 1 + if ω.2.2.val = 0 then (ω.1.val : ℝ) else (ω.2.1.val : ℝ)

private noncomputable def twoStagePropensity :
    (t : Fin 2) → twoStageH t → Fin (twoStageK t) → ℝ
  | ⟨0, _⟩, _, _ => (1 : ℝ) / 3
  | ⟨1, _⟩, _, _ => (1 : ℝ) / 2

private noncomputable def twoStageP : Measure TwoStageΩ :=
  ((12 : ℝ≥0∞)⁻¹) • Measure.count

private theorem twoStageP_isProb : IsProbabilityMeasure twoStageP := by
  refine ⟨?_⟩
  have hcard : Nat.card TwoStageΩ = 12 := by simp [TwoStageΩ]
  rw [twoStageP, smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_natCard, hcard]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem twoStageP_setIntegral (s : Set TwoStageΩ) (f : TwoStageΩ → ℝ) :
    ∫ ω in s, f ω ∂twoStageP =
      ∑ ω : TwoStageΩ, s.indicator f ω * ((1 : ℝ) / 12) := by
  have _ : IsProbabilityMeasure twoStageP := twoStageP_isProb
  rw [← integral_indicator (MeasurableSet.of_discrete (s := s)),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hreal : twoStageP.real {ω} = (1 : ℝ) / 12 := by
    rw [Measure.real, twoStageP, smul_apply, Measure.count_singleton, smul_eq_mul,
      mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [hreal, smul_eq_mul, mul_comm]

private theorem twoStageP_integral (f : TwoStageΩ → ℝ) :
    ∫ ω, f ω ∂twoStageP = ∑ ω : TwoStageΩ, f ω * ((1 : ℝ) / 12) := by
  have h := twoStageP_setIntegral Set.univ f
  simpa using h

private noncomputable def twoStageSpace :
    DynamicTreatmentSpace TwoStageΩ twoStageK twoStageH where
  P := twoStageP
  isProbability := twoStageP_isProb
  history := twoStageHistory
  action := twoStageAction
  reward := twoStageReward
  propensity := twoStagePropensity
  measurable_history := fun _ ↦ measurable_of_finite _
  measurable_action := fun _ ↦ measurable_of_finite _
  measurable_reward := fun _ ↦ measurable_of_finite _
  measurable_propensity := fun t _ ↦ match t with
    | ⟨0, _⟩ => measurable_const
    | ⟨1, _⟩ => measurable_const
  history_mono := fun s t hst ↦ match s, t with
    | ⟨0, _⟩, ⟨0, _⟩ => le_rfl
    | ⟨0, _⟩, ⟨1, _⟩ => by
      change MeasurableSpace.comap (Prod.fst ∘ (fun ω : TwoStageΩ ↦ (ω.1, ω.2.1)))
          (inferInstance : MeasurableSpace (Fin 2)) ≤
        MeasurableSpace.comap (fun ω : TwoStageΩ ↦ (ω.1, ω.2.1))
          (inferInstance : MeasurableSpace (Fin 2 × Fin 3))
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
    | ⟨1, _⟩, ⟨0, _⟩ => (not_le_of_gt (by decide : (0 : Fin 2) < 1) hst).elim
    | ⟨1, _⟩, ⟨1, _⟩ => le_rfl
  action_le_history := fun s t hst ↦ match s, t with
    | ⟨0, _⟩, ⟨0, _⟩ => (lt_irrefl _ hst).elim
    | ⟨0, _⟩, ⟨1, _⟩ => by
      change MeasurableSpace.comap (Prod.snd ∘ (fun ω : TwoStageΩ ↦ (ω.1, ω.2.1)))
          (inferInstance : MeasurableSpace (Fin 3)) ≤
        MeasurableSpace.comap (fun ω : TwoStageΩ ↦ (ω.1, ω.2.1))
          (inferInstance : MeasurableSpace (Fin 2 × Fin 3))
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
    | ⟨1, _⟩, ⟨0, _⟩ => (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hst).elim
    | ⟨1, _⟩, ⟨1, _⟩ => (lt_irrefl _ hst).elim
  reward_le_history := fun s t hst ↦ match s, t with
    | ⟨0, _⟩, ⟨0, _⟩ => (lt_irrefl _ hst).elim
    | ⟨0, _⟩, ⟨1, _⟩ => by
      change MeasurableSpace.comap
          ((fun p : Fin 2 × Fin 3 ↦ 1 + (p.1.val : ℝ) + (p.2.val : ℝ)) ∘
            (fun ω : TwoStageΩ ↦ (ω.1, ω.2.1))) inferInstance ≤
        MeasurableSpace.comap (fun ω : TwoStageΩ ↦ (ω.1, ω.2.1))
          (inferInstance : MeasurableSpace (Fin 2 × Fin 3))
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
    | ⟨1, _⟩, ⟨0, _⟩ => (not_lt_of_ge (by decide : (0 : Fin 2) ≤ 1) hst).elim
    | ⟨1, _⟩, ⟨1, _⟩ => (lt_irrefl _ hst).elim
  propensity_nonneg := fun t _ _ ↦ match t with
    | ⟨0, _⟩ => by norm_num [twoStagePropensity]
    | ⟨1, _⟩ => by norm_num [twoStagePropensity]
  propensity_sum_one := fun t _ ↦ match t with
    | ⟨0, _⟩ => by simp [twoStagePropensity]; ring
    | ⟨1, _⟩ => by simp [twoStagePropensity]; ring
  propensity_spec := fun t a E _ ↦ by
    classical
    match t with
    | ⟨0, _⟩ =>
      rw [twoStageP_setIntegral, twoStageP_setIntegral]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ E
      · simp only [Set.indicator_apply, Set.mem_preimage, twoStageHistory, twoStageAction,
          twoStagePropensity, Fin.sum_univ_three, Fin.sum_univ_two]
        fin_cases a <;> simp [hx, Fin.ext_iff] <;> norm_num
      · simp [twoStageHistory, hx]
    | ⟨1, _⟩ =>
      rw [twoStageP_setIntegral, twoStageP_setIntegral]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a0 _ ↦ ?_
      by_cases hx : (x, a0) ∈ E
      · simp only [Set.indicator_apply, Set.mem_preimage, twoStageHistory, twoStageAction,
          twoStagePropensity, Fin.sum_univ_two]
        fin_cases a <;> simp [hx] <;> norm_num
      · simp [twoStageHistory, hx]

private noncomputable def twoStageQ : (t : Fin 2) → twoStageH t → Fin (twoStageK t) → ℝ
  | ⟨0, _⟩, x, a0 =>
      (1 + (x.val : ℝ) + (a0.val : ℝ)) +
        Statistics.Classification.vecMax
          (fun a1 : Fin 2 ↦ 1 + if a1.val = 0 then (x.val : ℝ) else (a0.val : ℝ))
  | ⟨1, _⟩, h, a1 => 1 + if a1.val = 0 then (h.1.val : ℝ) else (h.2.val : ℝ)

/-- Non-degenerate two-stage DTR witness with treatment cardinalities `(3, 2)` satisfying the
standard regularity assumptions, with non-constant rewards at every stage, explicit optimal
Q-functions solving the Bellman recursion, and measurable class scores achieving strictly distinct
values. -/
theorem exists_dynamicTreatmentSpace_twoStage_three_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (H : Fin 2 → Type) (_ : ∀ t, MeasurableSpace (H t))
      (M : DynamicTreatmentSpace Ω (fun t : Fin 2 ↦ (if t = 0 then 2 else 1) + 1) H)
      (Q : (t : Fin 2) → H t → Fin ((if t = 0 then 2 else 1) + 1) → ℝ),
      M.SatisfiesStandardAssumptions ∧
      (∀ t : Fin 2, ∃ ω₁ ω₂ : Ω, M.reward t ω₁ ≠ M.reward t ω₂) ∧
      M.IsOptimalQFunctions Q ∧
      (∃ f₁ f₂ : M.ClassScore, M.IsMeasurableClassScore f₁ ∧ M.IsMeasurableClassScore f₂ ∧
        M.scoreValueFun f₁ < M.scoreValueFun f₂) := by
  refine ⟨TwoStageΩ, inferInstance, twoStageH, instMeasTwoStageH, twoStageSpace, twoStageQ,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨(1 : ℝ) / 4, by norm_num, by norm_num, fun t _ _ ↦ match t with
        | ⟨0, _⟩ => by norm_num [twoStageSpace, twoStagePropensity]
        | ⟨1, _⟩ => by norm_num [twoStageSpace, twoStagePropensity]⟩,
      ⟨10, fun t ω ↦ match t with
        | ⟨0, _⟩ => by
          dsimp [twoStageSpace, twoStageReward]
          have h1 : (ω.1.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp ω.1.isLt
          have h2 : (ω.2.1.val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp ω.2.1.isLt
          linarith
        | ⟨1, _⟩ => by
          dsimp [twoStageSpace, twoStageReward]
          have h1 : (ω.1.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp ω.1.isLt
          have h2 : (ω.2.1.val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp ω.2.1.isLt
          split_ifs <;> linarith⟩,
      ⟨(1 : ℝ) / 2, by norm_num, fun t ω ↦ match t with
        | ⟨0, _⟩ => by
          dsimp [twoStageSpace, twoStageReward]
          have h1 : (0 : ℝ) ≤ ω.1.val := Nat.cast_nonneg _
          have h2 : (0 : ℝ) ≤ ω.2.1.val := Nat.cast_nonneg _
          linarith
        | ⟨1, _⟩ => by
          dsimp [twoStageSpace, twoStageReward]
          have h1 : (0 : ℝ) ≤ ω.1.val := Nat.cast_nonneg _
          have h2 : (0 : ℝ) ≤ ω.2.1.val := Nat.cast_nonneg _
          split_ifs <;> linarith⟩⟩
  · intro t
    match t with
    | ⟨0, _⟩ => exact ⟨(0, 0, 0), (1, 0, 0), by norm_num [twoStageSpace, twoStageReward]⟩
    | ⟨1, _⟩ => exact ⟨(0, 0, 0), (1, 0, 0), by norm_num [twoStageSpace, twoStageReward]⟩
  · intro t
    match t with
    | ⟨0, _⟩ =>
      simp only [Nat.zero_add, Nat.one_lt_ofNat, ↓reduceDIte]
      refine ⟨fun _ ↦ @measurable_of_finite (Fin 2) _ _ _ _ _ _, fun a E _ ↦ ?_⟩
      refine setIntegral_congr_fun MeasurableSet.of_discrete fun ω hω ↦ ?_
      have ha : ω.2.1 = a := hω.2
      subst ha; rfl
    | ⟨1, _⟩ =>
      simp only [Nat.reduceAdd, lt_self_iff_false, ↓reduceDIte]
      refine ⟨fun _ ↦ @measurable_of_finite (Fin 2 × Fin 3) _ _ _ _ _ _, fun a E _ ↦ ?_⟩
      refine setIntegral_congr_fun MeasurableSet.of_discrete fun ω hω ↦ ?_
      have ha : ω.2.2 = a := hω.2
      subst ha; rfl
  · let f₁ : twoStageSpace.ClassScore := fun _ _ a ↦ if a.val = 0 then (1 : ℝ) else 0
    let f₂ : twoStageSpace.ClassScore := fun _ _ _ ↦ (0 : ℝ)
    have hf₁_pred0 : ∀ h, Statistics.Classification.pred (f₁ 0 h) = (0 : Fin 3) := fun h ↦
      Statistics.Classification.pred_eq_of_strict_max fun i hi ↦ by
        fin_cases i
        · exact (hi rfl).elim
        · simp [f₁]
        · simp [f₁]
    have hf₁_pred1 : ∀ h, Statistics.Classification.pred (f₁ 1 h) = (0 : Fin 2) := fun h ↦
      Statistics.Classification.pred_eq_of_strict_max fun i hi ↦ by
        fin_cases i
        · exact (hi rfl).elim
        · simp [f₁]
    have hf₂_pred : ∀ t h, Statistics.Classification.pred (f₂ t h) = Fin.last _ := fun t h ↦ by
      rw [Statistics.Classification.pred_eq_iff]
      exact ⟨by simp [f₂, Statistics.Classification.vecMax_const], fun i _ ↦ Fin.le_last i⟩
    refine ⟨f₁, f₂, fun _ ↦ measurable_const, fun _ ↦ measurable_const, ?_⟩
    rw [DynamicTreatmentSpace.scoreValueFun_apply, DynamicTreatmentSpace.scoreValueFun_apply,
      DynamicTreatmentSpace.valueFun_apply, DynamicTreatmentSpace.valueFun_apply]
    change ∫ ω, twoStageSpace.policyIndicator (twoStageSpace.policyOfScore f₁) ω *
        twoStageSpace.ipwWeight ω ∂twoStageP <
      ∫ ω, twoStageSpace.policyIndicator (twoStageSpace.policyOfScore f₂) ω *
        twoStageSpace.ipwWeight ω ∂twoStageP
    rw [twoStageP_integral, twoStageP_integral]
    simp only [Fintype.sum_prod_type, DynamicTreatmentSpace.policyIndicator_apply,
      DynamicTreatmentSpace.policyOfScore_apply, DynamicTreatmentSpace.ipwWeight_apply,
      DynamicTreatmentSpace.totalReward_apply, DynamicTreatmentSpace.propensityProd_apply,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_three,
      hf₁_pred0, hf₁_pred1, hf₂_pred, Fin.ext_iff, Fin.val_last]
    norm_num [twoStageSpace, twoStageHistory, twoStageAction, twoStageReward, twoStagePropensity,
      twoStageK]

/-- Non-degenerate two-stage `(3, 2)` witness directly establishing `RewardBoundedAbove` with
non-constant stagewise rewards. -/
theorem exists_rewardBoundedAbove_twoStage_three_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (H : Fin 2 → Type) (_ : ∀ t, MeasurableSpace (H t))
      (M : DynamicTreatmentSpace Ω (fun t : Fin 2 ↦ (if t = 0 then 2 else 1) + 1) H),
      M.RewardBoundedAbove ∧
      (∀ t : Fin 2, ∃ ω₁ ω₂ : Ω, M.reward t ω₁ ≠ M.reward t ω₂) := by
  obtain ⟨Ω, _, H, _, M, _, hstd, hnonconst, _, _⟩ :=
    exists_dynamicTreatmentSpace_twoStage_three_two
  exact ⟨Ω, _, H, _, M, hstd.rewardBoundedAbove, hnonconst⟩

end Statistics.Causal
