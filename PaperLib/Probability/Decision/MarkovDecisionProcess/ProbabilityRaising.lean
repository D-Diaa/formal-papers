module

public import PaperLib.Computability.Automata.RabinAutomaton
public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PathMeasure

import Mathlib.Data.Fin.Basic

/-!
# Probability-Raising Causality and Quality Measures in Finite MDPs

Defines state-based and omega-regular/co-safety probability-raising causality in finite Markov
decision processes (global probability-raising `GPR` and strict probability-raising `SPR`),
confusion-matrix counts (`TP`, `FP`, `FN`, `TN`), scheduler-level and worst-case quality measures
(precision, recall, coverage ratio in `ℝ≥0∞`, and F-score), temporal priority, and concrete
witness constructions.

## Main declarations

- State-based GPR/SPR causality (`ProbabilityTheory.EnabledFiniteMDP.*`):
  `IsPRCauseCandidate`, `SatisfiesGPR`, `SatisfiesSPR`, `IsGPRCause`, `IsSPRCause`,
  `singletonSPRStates`, `canonicalSPRCause`.
- Confusion matrix and quality measures (`ProbabilityTheory.EnabledFiniteMDP.*`):
  `eventTP`, `eventFP`, `eventFN`, `eventTN`, `eventPrecisionSched`, `eventRecallSched`,
  `eventCovRatioSched`, `eventFScoreSched`, `eventRecall`, `eventCovRatio`, `eventFScore`, and
  their state-based specializations `causeTP`, `causeFP`, `causeFN`, `causeTN`, `causePrecision`,
  `causeRecallSched`, `causeCovRatioSched`, `causeFScoreSched`, `causeRecall`, `causeCovRatio`,
  `causeFScore`.
- Omega-regular effects and co-safety causes (`ProbabilityTheory.EnabledFiniteMDP.*`):
  `wordCylinderEvent`, `measurableSet_wordCylinderEvent`, `SatisfiesReachabilityGPR`,
  `SatisfiesReachabilitySPR`, `IsReachabilityGPRCause`, `IsReachabilitySPRCause`,
  `SatisfiesTempPrio`, `SatisfiesCoSafetyGPR`, `SatisfiesCoSafetySPR`, `IsCoSafetyGPRCause`,
  `IsCoSafetySPRCause`.
- Basic probability-matrix identities and concrete witnesses:
  `ProbabilityTheory.EnabledFiniteMDP.eventTP_add_eventFP_add_eventFN_add_eventTN`,
  `ProbabilityTheory.examplePRCauseMDP`, `ProbabilityTheory.exampleNonPRCauseMDP`,
  `ProbabilityTheory.exists_prCause_witness`, `ProbabilityTheory.exists_not_prCause_witness`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

universe u v

namespace ProbabilityTheory

noncomputable section

namespace EnabledFiniteMDP

/-! ### State-based GPR and SPR causality -/

section StateCausality

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- Candidate condition for a state-based probability-raising cause `Cause` with respect to
effect set `Eff`: `Cause` is nonempty, disjoint from `Eff`, and every `c ∈ Cause` can be reached
before leaving `Causeᶜ` with strictly positive probability under some scheduler. -/
def IsPRCauseCandidate (M : EnabledFiniteMDP S A) (Eff Cause : Set S) : Prop :=
  Cause.Nonempty ∧ Cause ⊆ Effᶜ ∧ ∀ c ∈ Cause, 0 < M.maxProb M.init (untilEvent Causeᶜ {c})

/-- Definitional characterization of `EnabledFiniteMDP.IsPRCauseCandidate`. -/
theorem isPRCauseCandidate_def (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.IsPRCauseCandidate Eff Cause =
      (Cause.Nonempty ∧ Cause ⊆ Effᶜ ∧
        ∀ c ∈ Cause, 0 < M.maxProb M.init (untilEvent Causeᶜ {c})) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsPRCauseCandidate`. -/
theorem isPRCauseCandidate_iff (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.IsPRCauseCandidate Eff Cause ↔
      Cause.Nonempty ∧ Cause ⊆ Effᶜ ∧
        ∀ c ∈ Cause, 0 < M.maxProb M.init (untilEvent Causeᶜ {c}) := by exact Iff.rfl

/-- Global probability-raising (GPR) condition for a state set `Cause` with respect to `Eff`:
every scheduler giving positive probability to `◇ Cause` strictly raises the probability of
`◇ Eff` when conditioned on `◇ Cause`. -/
def SatisfiesGPR (M : EnabledFiniteMDP S A) (Eff Cause : Set S) : Prop :=
  ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (eventuallyEvent Cause) →
    M.eventProbInit σ (eventuallyEvent Eff) <
      M.mdpCondProb σ M.init (eventuallyEvent Eff) (eventuallyEvent Cause)

/-- Definitional characterization of `EnabledFiniteMDP.SatisfiesGPR`. -/
theorem satisfiesGPR_def (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.SatisfiesGPR Eff Cause =
      (∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (eventuallyEvent Cause) →
        M.eventProbInit σ (eventuallyEvent Eff) <
          M.mdpCondProb σ M.init (eventuallyEvent Eff) (eventuallyEvent Cause)) := by rfl

/-- Characterization of `EnabledFiniteMDP.SatisfiesGPR`. -/
theorem satisfiesGPR_iff (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.SatisfiesGPR Eff Cause ↔
      ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (eventuallyEvent Cause) →
        M.eventProbInit σ (eventuallyEvent Eff) <
          M.mdpCondProb σ M.init (eventuallyEvent Eff) (eventuallyEvent Cause) := by exact Iff.rfl

/-- Strict probability-raising (SPR) condition for a state set `Cause` with respect to `Eff`:
for every `c ∈ Cause` and every scheduler assigning positive probability to reaching `c` first
among `Cause` (`Causeᶜ U {c}`), conditioning on `Causeᶜ U {c}` strictly raises the probability of
`◇ Eff`. -/
def SatisfiesSPR (M : EnabledFiniteMDP S A) (Eff Cause : Set S) : Prop :=
  ∀ c ∈ Cause, ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c}) →
    M.eventProbInit σ (eventuallyEvent Eff) <
      M.mdpCondProb σ M.init (eventuallyEvent Eff) (untilEvent Causeᶜ {c})

/-- Definitional characterization of `EnabledFiniteMDP.SatisfiesSPR`. -/
theorem satisfiesSPR_def (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.SatisfiesSPR Eff Cause =
      (∀ c ∈ Cause, ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c}) →
        M.eventProbInit σ (eventuallyEvent Eff) <
          M.mdpCondProb σ M.init (eventuallyEvent Eff) (untilEvent Causeᶜ {c})) := by rfl

/-- Characterization of `EnabledFiniteMDP.SatisfiesSPR`. -/
theorem satisfiesSPR_iff (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.SatisfiesSPR Eff Cause ↔
      ∀ c ∈ Cause, ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c}) →
        M.eventProbInit σ (eventuallyEvent Eff) <
          M.mdpCondProb σ M.init (eventuallyEvent Eff) (untilEvent Causeᶜ {c}) := by exact Iff.rfl

/-- A state set `Cause` is a global probability-raising (GPR) cause for `Eff` if it is a candidate
cause satisfying GPR. -/
def IsGPRCause (M : EnabledFiniteMDP S A) (Eff Cause : Set S) : Prop :=
  M.IsPRCauseCandidate Eff Cause ∧ M.SatisfiesGPR Eff Cause

/-- Definitional characterization of `EnabledFiniteMDP.IsGPRCause`. -/
theorem isGPRCause_def (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.IsGPRCause Eff Cause =
      (M.IsPRCauseCandidate Eff Cause ∧ M.SatisfiesGPR Eff Cause) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsGPRCause`. -/
@[simp]
theorem isGPRCause_iff (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.IsGPRCause Eff Cause ↔
      M.IsPRCauseCandidate Eff Cause ∧ M.SatisfiesGPR Eff Cause := by exact Iff.rfl

/-- A state set `Cause` is a strict probability-raising (SPR) cause for `Eff` if it is a candidate
cause satisfying SPR. -/
def IsSPRCause (M : EnabledFiniteMDP S A) (Eff Cause : Set S) : Prop :=
  M.IsPRCauseCandidate Eff Cause ∧ M.SatisfiesSPR Eff Cause

/-- Definitional characterization of `EnabledFiniteMDP.IsSPRCause`. -/
theorem isSPRCause_def (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.IsSPRCause Eff Cause =
      (M.IsPRCauseCandidate Eff Cause ∧ M.SatisfiesSPR Eff Cause) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsSPRCause`. -/
@[simp]
theorem isSPRCause_iff (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.IsSPRCause Eff Cause ↔
      M.IsPRCauseCandidate Eff Cause ∧ M.SatisfiesSPR Eff Cause := by exact Iff.rfl

/-- The set of states `c` whose singleton `{c}` is an SPR cause for `Eff`. -/
def singletonSPRStates (M : EnabledFiniteMDP S A) (Eff : Set S) : Set S :=
  {c | M.IsSPRCause Eff {c}}

/-- Definitional characterization of `EnabledFiniteMDP.singletonSPRStates`. -/
theorem singletonSPRStates_def (M : EnabledFiniteMDP S A) (Eff : Set S) :
    M.singletonSPRStates Eff = {c | M.IsSPRCause Eff {c}} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.singletonSPRStates`. -/
@[simp]
theorem mem_singletonSPRStates_iff (M : EnabledFiniteMDP S A) (Eff : Set S) (c : S) :
    c ∈ M.singletonSPRStates Eff ↔ M.IsSPRCause Eff {c} := by exact Iff.rfl

/-- The canonical SPR cause `C_can(Eff)` consisting of singleton-SPR states `c` that can be
reached first among `singletonSPRStates Eff` with positive probability under some scheduler. -/
def canonicalSPRCause (M : EnabledFiniteMDP S A) (Eff : Set S) : Set S :=
  {c ∈ M.singletonSPRStates Eff |
    ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent (M.singletonSPRStates Eff)ᶜ {c})}

/-- Definitional characterization of `EnabledFiniteMDP.canonicalSPRCause`. -/
theorem canonicalSPRCause_def (M : EnabledFiniteMDP S A) (Eff : Set S) :
    M.canonicalSPRCause Eff =
      {c ∈ M.singletonSPRStates Eff |
        ∃ σ : MDPScheduler M,
          0 < M.eventProbInit σ (untilEvent (M.singletonSPRStates Eff)ᶜ {c})} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.canonicalSPRCause`. -/
theorem mem_canonicalSPRCause_iff (M : EnabledFiniteMDP S A) (Eff : Set S) (c : S) :
    c ∈ M.canonicalSPRCause Eff ↔
      c ∈ M.singletonSPRStates Eff ∧
        ∃ σ : MDPScheduler M,
          0 < M.eventProbInit σ (untilEvent (M.singletonSPRStates Eff)ᶜ {c}) := by exact Iff.rfl

end StateCausality

/-! ### Confusion matrix and quality measures for trajectory events -/

section QualityMeasures

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- True positives for cause event `E_cause` and effect event `E_eff` under scheduler `σ`. -/
def eventTP (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  M.eventProbInit σ (E_cause ∩ E_eff)

/-- Definitional characterization of `EnabledFiniteMDP.eventTP`. -/
theorem eventTP_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventTP σ E_cause E_eff = M.eventProbInit σ (E_cause ∩ E_eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventTP`. -/
theorem eventTP_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventTP σ E_cause E_eff = M.eventProbInit σ (E_cause ∩ E_eff) := by rfl

/-- False positives for cause event `E_cause` and effect event `E_eff` under scheduler `σ`. -/
def eventFP (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  M.eventProbInit σ (E_cause ∩ E_effᶜ)

/-- Definitional characterization of `EnabledFiniteMDP.eventFP`. -/
theorem eventFP_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventFP σ E_cause E_eff = M.eventProbInit σ (E_cause ∩ E_effᶜ) := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventFP`. -/
theorem eventFP_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventFP σ E_cause E_eff = M.eventProbInit σ (E_cause ∩ E_effᶜ) := by rfl

/-- False negatives for cause event `E_cause` and effect event `E_eff` under scheduler `σ`. -/
def eventFN (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  M.eventProbInit σ (E_causeᶜ ∩ E_eff)

/-- Definitional characterization of `EnabledFiniteMDP.eventFN`. -/
theorem eventFN_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventFN σ E_cause E_eff = M.eventProbInit σ (E_causeᶜ ∩ E_eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventFN`. -/
theorem eventFN_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventFN σ E_cause E_eff = M.eventProbInit σ (E_causeᶜ ∩ E_eff) := by rfl

/-- True negatives for cause event `E_cause` and effect event `E_eff` under scheduler `σ`. -/
def eventTN (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  M.eventProbInit σ (E_causeᶜ ∩ E_effᶜ)

/-- Definitional characterization of `EnabledFiniteMDP.eventTN`. -/
theorem eventTN_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventTN σ E_cause E_eff = M.eventProbInit σ (E_causeᶜ ∩ E_effᶜ) := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventTN`. -/
theorem eventTN_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventTN σ E_cause E_eff = M.eventProbInit σ (E_causeᶜ ∩ E_effᶜ) := by rfl

/-- Scheduler-level precision `P(E_eff | E_cause)` under `σ`. -/
def eventPrecisionSched (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  M.mdpCondProb σ M.init E_eff E_cause

/-- Definitional characterization of `EnabledFiniteMDP.eventPrecisionSched`. -/
theorem eventPrecisionSched_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventPrecisionSched σ E_cause E_eff = M.mdpCondProb σ M.init E_eff E_cause := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventPrecisionSched`. -/
theorem eventPrecisionSched_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventPrecisionSched σ E_cause E_eff = M.mdpCondProb σ M.init E_eff E_cause := by rfl

/-- Scheduler-level recall `P(E_cause | E_eff)` under `σ`. -/
def eventRecallSched (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  M.mdpCondProb σ M.init E_cause E_eff

/-- Definitional characterization of `EnabledFiniteMDP.eventRecallSched`. -/
theorem eventRecallSched_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventRecallSched σ E_cause E_eff = M.mdpCondProb σ M.init E_cause E_eff := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventRecallSched`. -/
@[simp]
theorem eventRecallSched_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventRecallSched σ E_cause E_eff = M.mdpCondProb σ M.init E_cause E_eff := by rfl

/-- Scheduler-level coverage ratio in `ℝ≥0∞` under `σ`, taking `⊤` when `fn = 0` and
`0 < P(E_cause)`, and `ENNReal.ofReal tp / ENNReal.ofReal fn` otherwise. -/
def eventCovRatioSched (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ≥0∞ := by
  classical
  exact if M.eventFN σ E_cause E_eff = 0 ∧ 0 < M.eventProbInit σ E_cause then ⊤
    else ENNReal.ofReal (M.eventTP σ E_cause E_eff) /
      ENNReal.ofReal (M.eventFN σ E_cause E_eff)

/-- Definitional characterization of `EnabledFiniteMDP.eventCovRatioSched`. -/
theorem eventCovRatioSched_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A))
    [Decidable (M.eventFN σ E_cause E_eff = 0 ∧ 0 < M.eventProbInit σ E_cause)] :
    M.eventCovRatioSched σ E_cause E_eff =
      if M.eventFN σ E_cause E_eff = 0 ∧ 0 < M.eventProbInit σ E_cause then ⊤
      else ENNReal.ofReal (M.eventTP σ E_cause E_eff) /
        ENNReal.ofReal (M.eventFN σ E_cause E_eff) := by
  dsimp only [eventCovRatioSched]
  split_ifs <;> rfl

/-- Evaluation of `EnabledFiniteMDP.eventCovRatioSched`. -/
@[simp]
theorem eventCovRatioSched_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A))
    [Decidable (M.eventFN σ E_cause E_eff = 0 ∧ 0 < M.eventProbInit σ E_cause)] :
    M.eventCovRatioSched σ E_cause E_eff =
      if M.eventFN σ E_cause E_eff = 0 ∧ 0 < M.eventProbInit σ E_cause then ⊤
      else ENNReal.ofReal (M.eventTP σ E_cause E_eff) /
        ENNReal.ofReal (M.eventFN σ E_cause E_eff) :=
  M.eventCovRatioSched_def σ E_cause E_eff

/-- Scheduler-level F-score `2 * tp / (2 * tp + fp + fn)` under `σ`. -/
def eventFScoreSched (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  (2 * M.eventTP σ E_cause E_eff) /
    (2 * M.eventTP σ E_cause E_eff + M.eventFP σ E_cause E_eff + M.eventFN σ E_cause E_eff)

/-- Definitional characterization of `EnabledFiniteMDP.eventFScoreSched`. -/
theorem eventFScoreSched_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventFScoreSched σ E_cause E_eff =
      (2 * M.eventTP σ E_cause E_eff) /
        (2 * M.eventTP σ E_cause E_eff + M.eventFP σ E_cause E_eff +
          M.eventFN σ E_cause E_eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventFScoreSched`. -/
@[simp]
theorem eventFScoreSched_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventFScoreSched σ E_cause E_eff =
      (2 * M.eventTP σ E_cause E_eff) /
        (2 * M.eventTP σ E_cause E_eff + M.eventFP σ E_cause E_eff +
          M.eventFN σ E_cause E_eff) := by rfl

/-- Worst-case recall of `E_cause` for `E_eff`, taking the infimum over schedulers with
`0 < P(E_eff)`. -/
def eventRecall (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  sInf {r : ℝ | ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ E_eff ∧
    r = M.eventRecallSched σ E_cause E_eff}

/-- Definitional characterization of `EnabledFiniteMDP.eventRecall`. -/
theorem eventRecall_def (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventRecall E_cause E_eff =
      sInf {r : ℝ | ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ E_eff ∧
        r = M.eventRecallSched σ E_cause E_eff} := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventRecall`. -/
@[simp]
theorem eventRecall_apply (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventRecall E_cause E_eff =
      sInf {r : ℝ | ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ E_eff ∧
        r = M.eventRecallSched σ E_cause E_eff} := by rfl

/-- Worst-case coverage ratio of `E_cause` for `E_eff` in `ℝ≥0∞`, taking the infimum over
schedulers with `0 < fn ∨ 0 < P(E_cause)`. -/
def eventCovRatio (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ σ : MDPScheduler M,
    (0 < M.eventFN σ E_cause E_eff ∨ 0 < M.eventProbInit σ E_cause) ∧
      r = M.eventCovRatioSched σ E_cause E_eff}

/-- Definitional characterization of `EnabledFiniteMDP.eventCovRatio`. -/
theorem eventCovRatio_def (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventCovRatio E_cause E_eff =
      sInf {r : ℝ≥0∞ | ∃ σ : MDPScheduler M,
        (0 < M.eventFN σ E_cause E_eff ∨ 0 < M.eventProbInit σ E_cause) ∧
          r = M.eventCovRatioSched σ E_cause E_eff} := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventCovRatio`. -/
@[simp]
theorem eventCovRatio_apply (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ →
    FiniteHistory S A)) :
    M.eventCovRatio E_cause E_eff =
      sInf {r : ℝ≥0∞ | ∃ σ : MDPScheduler M,
        (0 < M.eventFN σ E_cause E_eff ∨ 0 < M.eventProbInit σ E_cause) ∧
          r = M.eventCovRatioSched σ E_cause E_eff} := by rfl

/-- Worst-case F-score of `E_cause` for `E_eff`, taking the infimum over schedulers with
`0 < P(E_cause) ∨ 0 < P(E_eff)`. -/
def eventFScore (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : ℝ :=
  sInf {r : ℝ | ∃ σ : MDPScheduler M,
    (0 < M.eventProbInit σ E_cause ∨ 0 < M.eventProbInit σ E_eff) ∧
      r = M.eventFScoreSched σ E_cause E_eff}

/-- Definitional characterization of `EnabledFiniteMDP.eventFScore`. -/
theorem eventFScore_def (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventFScore E_cause E_eff =
      sInf {r : ℝ | ∃ σ : MDPScheduler M,
        (0 < M.eventProbInit σ E_cause ∨ 0 < M.eventProbInit σ E_eff) ∧
          r = M.eventFScoreSched σ E_cause E_eff} := by rfl

/-- Evaluation of `EnabledFiniteMDP.eventFScore`. -/
@[simp]
theorem eventFScore_apply (M : EnabledFiniteMDP S A) (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventFScore E_cause E_eff =
      sInf {r : ℝ | ∃ σ : MDPScheduler M,
        (0 < M.eventProbInit σ E_cause ∨ 0 < M.eventProbInit σ E_eff) ∧
          r = M.eventFScoreSched σ E_cause E_eff} := by rfl

/-! ### State-based confusion matrix and quality measure specializations -/

/-- State-based true positives for `Cause` and `Eff` under scheduler `σ`. -/
def causeTP (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) : ℝ :=
  M.eventTP σ (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeTP`. -/
theorem causeTP_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeTP σ Eff Cause = M.eventTP σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeTP`. -/
@[simp]
theorem causeTP_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeTP σ Eff Cause = M.eventTP σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based false positives for `Cause` and `Eff` under scheduler `σ`. -/
def causeFP (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) : ℝ :=
  M.eventFP σ (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeFP`. -/
theorem causeFP_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeFP σ Eff Cause = M.eventFP σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeFP`. -/
@[simp]
theorem causeFP_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeFP σ Eff Cause = M.eventFP σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based false negatives for `Cause` and `Eff` under scheduler `σ`. -/
def causeFN (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) : ℝ :=
  M.eventFN σ (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeFN`. -/
theorem causeFN_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeFN σ Eff Cause = M.eventFN σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeFN`. -/
@[simp]
theorem causeFN_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeFN σ Eff Cause = M.eventFN σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based true negatives for `Cause` and `Eff` under scheduler `σ`. -/
def causeTN (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) : ℝ :=
  M.eventTN σ (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeTN`. -/
theorem causeTN_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeTN σ Eff Cause = M.eventTN σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeTN`. -/
@[simp]
theorem causeTN_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeTN σ Eff Cause = M.eventTN σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based precision of `Cause` for `Eff` under scheduler `σ`. -/
def causePrecision (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) : ℝ :=
  M.eventPrecisionSched σ (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causePrecision`. -/
theorem causePrecision_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causePrecision σ Eff Cause =
      M.eventPrecisionSched σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causePrecision`. -/
@[simp]
theorem causePrecision_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causePrecision σ Eff Cause =
      M.eventPrecisionSched σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based scheduler recall of `Cause` for `Eff` under `σ`. -/
def causeRecallSched (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) : ℝ :=
  M.eventRecallSched σ (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeRecallSched`. -/
theorem causeRecallSched_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeRecallSched σ Eff Cause =
      M.eventRecallSched σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeRecallSched`. -/
@[simp]
theorem causeRecallSched_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeRecallSched σ Eff Cause =
      M.eventRecallSched σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based scheduler coverage ratio of `Cause` for `Eff` under `σ`. -/
def causeCovRatioSched (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) : ℝ≥0∞ :=
  M.eventCovRatioSched σ (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeCovRatioSched`. -/
theorem causeCovRatioSched_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeCovRatioSched σ Eff Cause =
      M.eventCovRatioSched σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeCovRatioSched`. -/
@[simp]
theorem causeCovRatioSched_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S)
    :
    M.causeCovRatioSched σ Eff Cause =
      M.eventCovRatioSched σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based scheduler F-score of `Cause` for `Eff` under `σ`. -/
def causeFScoreSched (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) : ℝ :=
  M.eventFScoreSched σ (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeFScoreSched`. -/
theorem causeFScoreSched_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeFScoreSched σ Eff Cause =
      M.eventFScoreSched σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeFScoreSched`. -/
@[simp]
theorem causeFScoreSched_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (Eff Cause : Set S) :
    M.causeFScoreSched σ Eff Cause =
      M.eventFScoreSched σ (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based worst-case recall of `Cause` for `Eff`. -/
def causeRecall (M : EnabledFiniteMDP S A) (Eff Cause : Set S) : ℝ :=
  M.eventRecall (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeRecall`. -/
theorem causeRecall_def (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.causeRecall Eff Cause = M.eventRecall (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeRecall`. -/
@[simp]
theorem causeRecall_apply (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.causeRecall Eff Cause = M.eventRecall (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based worst-case coverage ratio of `Cause` for `Eff` in `ℝ≥0∞`. -/
def causeCovRatio (M : EnabledFiniteMDP S A) (Eff Cause : Set S) : ℝ≥0∞ :=
  M.eventCovRatio (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeCovRatio`. -/
theorem causeCovRatio_def (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.causeCovRatio Eff Cause =
      M.eventCovRatio (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeCovRatio`. -/
@[simp]
theorem causeCovRatio_apply (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.causeCovRatio Eff Cause =
      M.eventCovRatio (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- State-based worst-case F-score of `Cause` for `Eff`. -/
def causeFScore (M : EnabledFiniteMDP S A) (Eff Cause : Set S) : ℝ :=
  M.eventFScore (eventuallyEvent Cause) (eventuallyEvent Eff)

/-- Definitional characterization of `EnabledFiniteMDP.causeFScore`. -/
theorem causeFScore_def (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.causeFScore Eff Cause = M.eventFScore (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

/-- Evaluation of `EnabledFiniteMDP.causeFScore`. -/
@[simp]
theorem causeFScore_apply (M : EnabledFiniteMDP S A) (Eff Cause : Set S) :
    M.causeFScore Eff Cause = M.eventFScore (eventuallyEvent Cause) (eventuallyEvent Eff) := by rfl

end QualityMeasures

/-! ### Omega-regular effects and co-safety causes -/

section OmegaCoSafety

variable {S : Type u} {A : Type v}

/-- The trajectory event consisting of trajectories whose state trace starts with finite word
`u`. -/
def wordCylinderEvent (u : List S) : Set (ℕ → FiniteHistory S A) :=
  omegaEvent {w : ℕ → S | Computability.IsPrefixOfWord u w}

/-- Definitional characterization of `EnabledFiniteMDP.wordCylinderEvent`. -/
theorem wordCylinderEvent_def (u : List S) :
    wordCylinderEvent (A := A) u =
      omegaEvent {w : ℕ → S | Computability.IsPrefixOfWord u w} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.wordCylinderEvent`. -/
@[simp]
theorem mem_wordCylinderEvent_iff {u : List S} {ω : ℕ → FiniteHistory S A} :
    ω ∈ wordCylinderEvent u ↔ Computability.IsPrefixOfWord u (stateTrace ω) := by
  rw [wordCylinderEvent_def, mem_omegaEvent_iff, Set.mem_ofPred_eq]

/-- Every word-cylinder trajectory event is measurable. -/
theorem measurableSet_wordCylinderEvent (u : List S) :
    MeasurableSet (wordCylinderEvent (A := A) u) := by
  have hEq : wordCylinderEvent (A := A) u =
      ⋂ i : Fin u.length,
        (fun ω : ℕ → FiniteHistory S A ↦ ω i.1) ⁻¹' {h | h.histLast = u[i.1]} := by
    ext ω
    rw [mem_wordCylinderEvent_iff, Computability.isPrefixOfWord_iff]
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, stateTrace_apply]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) MeasurableSet.of_discrete

variable [Fintype S] [Fintype A]

/-- Global probability-raising (GPR) condition for a state set `Cause` with respect to an
omega-regular effect language `rEff`. -/
def SatisfiesReachabilityGPR (M : EnabledFiniteMDP S A) (rEff : Set (ℕ →
    S)) (Cause : Set S) : Prop :=
  ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (eventuallyEvent Cause) →
    M.eventProbInit σ (omegaEvent rEff) <
      M.mdpCondProb σ M.init (omegaEvent rEff) (eventuallyEvent Cause)

/-- Definitional characterization of `EnabledFiniteMDP.SatisfiesReachabilityGPR`. -/
theorem satisfiesReachabilityGPR_def (M : EnabledFiniteMDP S A) (rEff : Set (ℕ →
    S)) (Cause : Set S) :
    M.SatisfiesReachabilityGPR rEff Cause =
      (∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (eventuallyEvent Cause) →
        M.eventProbInit σ (omegaEvent rEff) <
          M.mdpCondProb σ M.init (omegaEvent rEff) (eventuallyEvent Cause)) := by rfl

/-- Characterization of `EnabledFiniteMDP.SatisfiesReachabilityGPR`. -/
@[simp]
theorem satisfiesReachabilityGPR_iff (M : EnabledFiniteMDP S A) (rEff : Set (ℕ →
    S)) (Cause : Set S) :
    M.SatisfiesReachabilityGPR rEff Cause ↔
      ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (eventuallyEvent Cause) →
        M.eventProbInit σ (omegaEvent rEff) <
          M.mdpCondProb σ M.init (omegaEvent rEff) (eventuallyEvent Cause) := by exact Iff.rfl

/-- Strict probability-raising (SPR) condition for a state set `Cause` with respect to an
omega-regular effect language `rEff`. -/
def SatisfiesReachabilitySPR (M : EnabledFiniteMDP S A) (rEff : Set (ℕ →
    S)) (Cause : Set S) : Prop :=
  ∀ c ∈ Cause, ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c}) →
    M.eventProbInit σ (omegaEvent rEff) <
      M.mdpCondProb σ M.init (omegaEvent rEff) (untilEvent Causeᶜ {c})

/-- Definitional characterization of `EnabledFiniteMDP.SatisfiesReachabilitySPR`. -/
theorem satisfiesReachabilitySPR_def (M : EnabledFiniteMDP S A) (rEff : Set (ℕ →
    S)) (Cause : Set S) :
    M.SatisfiesReachabilitySPR rEff Cause =
      (∀ c ∈ Cause, ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c}) →
        M.eventProbInit σ (omegaEvent rEff) <
          M.mdpCondProb σ M.init (omegaEvent rEff) (untilEvent Causeᶜ {c})) := by rfl

/-- Characterization of `EnabledFiniteMDP.SatisfiesReachabilitySPR`. -/
@[simp]
theorem satisfiesReachabilitySPR_iff (M : EnabledFiniteMDP S A) (rEff : Set (ℕ →
    S)) (Cause : Set S) :
    M.SatisfiesReachabilitySPR rEff Cause ↔
      ∀ c ∈ Cause, ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c}) →
        M.eventProbInit σ (omegaEvent rEff) <
          M.mdpCondProb σ M.init (omegaEvent rEff) (untilEvent Causeᶜ {c}) := by exact Iff.rfl

/-- A state set `Cause` is a reachability GPR cause for `rEff` if `rEff` is omega-regular,
`Cause` is nonempty, every `c ∈ Cause` is positively reachable first among `Cause` under some
scheduler, and `Cause` satisfies reachability GPR for `rEff`. -/
def IsReachabilityGPRCause (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) : Prop :=
  Computability.IsOmegaRegular rEff ∧ Cause.Nonempty ∧
    (∀ c ∈ Cause, ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c})) ∧
    M.SatisfiesReachabilityGPR rEff Cause

/-- Definitional characterization of `EnabledFiniteMDP.IsReachabilityGPRCause`. -/
theorem isReachabilityGPRCause_def (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) :
    M.IsReachabilityGPRCause rEff Cause =
      (Computability.IsOmegaRegular rEff ∧ Cause.Nonempty ∧
        (∀ c ∈ Cause, ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c})) ∧
        M.SatisfiesReachabilityGPR rEff Cause) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsReachabilityGPRCause`. -/
@[simp]
theorem isReachabilityGPRCause_iff (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) :
    M.IsReachabilityGPRCause rEff Cause ↔
      Computability.IsOmegaRegular rEff ∧ Cause.Nonempty ∧
        (∀ c ∈ Cause, ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c})) ∧
        M.SatisfiesReachabilityGPR rEff Cause := by exact Iff.rfl

/-- A state set `Cause` is a reachability SPR cause for `rEff` if `rEff` is omega-regular,
`Cause` is nonempty, every `c ∈ Cause` is positively reachable first among `Cause` under some
scheduler, and `Cause` satisfies reachability SPR for `rEff`. -/
def IsReachabilitySPRCause (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) : Prop :=
  Computability.IsOmegaRegular rEff ∧ Cause.Nonempty ∧
    (∀ c ∈ Cause, ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c})) ∧
    M.SatisfiesReachabilitySPR rEff Cause

/-- Definitional characterization of `EnabledFiniteMDP.IsReachabilitySPRCause`. -/
theorem isReachabilitySPRCause_def (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) :
    M.IsReachabilitySPRCause rEff Cause =
      (Computability.IsOmegaRegular rEff ∧ Cause.Nonempty ∧
        (∀ c ∈ Cause, ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c})) ∧
        M.SatisfiesReachabilitySPR rEff Cause) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsReachabilitySPRCause`. -/
@[simp]
theorem isReachabilitySPRCause_iff (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) :
    M.IsReachabilitySPRCause rEff Cause ↔
      Computability.IsOmegaRegular rEff ∧ Cause.Nonempty ∧
        (∀ c ∈ Cause, ∃ σ : MDPScheduler M, 0 < M.eventProbInit σ (untilEvent Causeᶜ {c})) ∧
        M.SatisfiesReachabilitySPR rEff Cause := by exact Iff.rfl

/-- Temporal priority condition for state set `Cause` relative to effect language `rEff`:
for each `c ∈ Cause`, the infimum conditional probability of `rEff` given `Causeᶜ U {c}` is
strictly below `1`. -/
def SatisfiesTempPrio (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) : Prop :=
  ∀ c ∈ Cause, M.minCondProb M.init (omegaEvent rEff) (untilEvent Causeᶜ {c}) < 1

/-- Definitional characterization of `EnabledFiniteMDP.SatisfiesTempPrio`. -/
theorem satisfiesTempPrio_def (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) :
    M.SatisfiesTempPrio rEff Cause =
      (∀ c ∈ Cause, M.minCondProb M.init (omegaEvent rEff) (untilEvent Causeᶜ {c}) < 1) := by
  rfl

/-- Characterization of `EnabledFiniteMDP.SatisfiesTempPrio`. -/
@[simp]
theorem satisfiesTempPrio_iff (M : EnabledFiniteMDP S A) (rEff : Set (ℕ → S)) (Cause : Set S) :
    M.SatisfiesTempPrio rEff Cause ↔
      ∀ c ∈ Cause, M.minCondProb M.init (omegaEvent rEff) (untilEvent Causeᶜ {c}) < 1 := by
  exact Iff.rfl

/-- Global probability-raising (GPR) condition for a co-safety cause language `rCause` with
respect to an omega-regular effect language `rEff`. -/
def SatisfiesCoSafetyGPR (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) : Prop :=
  ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (omegaEvent rCause) →
    M.eventProbInit σ (omegaEvent rEff) <
      M.mdpCondProb σ M.init (omegaEvent rEff) (omegaEvent rCause)

/-- Definitional characterization of `EnabledFiniteMDP.SatisfiesCoSafetyGPR`. -/
theorem satisfiesCoSafetyGPR_def (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) :
    M.SatisfiesCoSafetyGPR rEff rCause =
      (∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (omegaEvent rCause) →
        M.eventProbInit σ (omegaEvent rEff) <
          M.mdpCondProb σ M.init (omegaEvent rEff) (omegaEvent rCause)) := by rfl

/-- Characterization of `EnabledFiniteMDP.SatisfiesCoSafetyGPR`. -/
@[simp]
theorem satisfiesCoSafetyGPR_iff (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) :
    M.SatisfiesCoSafetyGPR rEff rCause ↔
      ∀ σ : MDPScheduler M, 0 < M.eventProbInit σ (omegaEvent rCause) →
        M.eventProbInit σ (omegaEvent rEff) <
          M.mdpCondProb σ M.init (omegaEvent rEff) (omegaEvent rCause) := by exact Iff.rfl

/-- Strict probability-raising (SPR) condition for a co-safety cause language `rCause` with
respect to `rEff`, quantifying over minimal good prefixes `u ∈ minimalGoodPrefixes rCause`. -/
def SatisfiesCoSafetySPR (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) : Prop :=
  ∀ u ∈ Computability.minimalGoodPrefixes rCause, ∀ σ : MDPScheduler M,
    0 < M.eventProbInit σ (wordCylinderEvent u) →
      M.eventProbInit σ (omegaEvent rEff) <
        M.mdpCondProb σ M.init (omegaEvent rEff) (wordCylinderEvent u)

/-- Definitional characterization of `EnabledFiniteMDP.SatisfiesCoSafetySPR`. -/
theorem satisfiesCoSafetySPR_def (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) :
    M.SatisfiesCoSafetySPR rEff rCause =
      (∀ u ∈ Computability.minimalGoodPrefixes rCause, ∀ σ : MDPScheduler M,
        0 < M.eventProbInit σ (wordCylinderEvent u) →
          M.eventProbInit σ (omegaEvent rEff) <
            M.mdpCondProb σ M.init (omegaEvent rEff) (wordCylinderEvent u)) := by rfl

/-- Characterization of `EnabledFiniteMDP.SatisfiesCoSafetySPR`. -/
@[simp]
theorem satisfiesCoSafetySPR_iff (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) :
    M.SatisfiesCoSafetySPR rEff rCause ↔
      ∀ u ∈ Computability.minimalGoodPrefixes rCause, ∀ σ : MDPScheduler M,
        0 < M.eventProbInit σ (wordCylinderEvent u) →
          M.eventProbInit σ (omegaEvent rEff) <
            M.mdpCondProb σ M.init (omegaEvent rEff) (wordCylinderEvent u) := by exact Iff.rfl

/-- A language `rCause` is a co-safety GPR cause for `rEff` if `rEff` and `rCause` are
omega-regular, `rCause` is co-safety, and `rCause` satisfies co-safety GPR for `rEff`. -/
def IsCoSafetyGPRCause (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) : Prop :=
  Computability.IsOmegaRegular rEff ∧ Computability.IsOmegaRegular rCause ∧
    LTL.IsCoSafetyProperty rCause ∧ M.SatisfiesCoSafetyGPR rEff rCause

/-- Definitional characterization of `EnabledFiniteMDP.IsCoSafetyGPRCause`. -/
theorem isCoSafetyGPRCause_def (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) :
    M.IsCoSafetyGPRCause rEff rCause =
      (Computability.IsOmegaRegular rEff ∧ Computability.IsOmegaRegular rCause ∧
        LTL.IsCoSafetyProperty rCause ∧ M.SatisfiesCoSafetyGPR rEff rCause) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsCoSafetyGPRCause`. -/
@[simp]
theorem isCoSafetyGPRCause_iff (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) :
    M.IsCoSafetyGPRCause rEff rCause ↔
      Computability.IsOmegaRegular rEff ∧ Computability.IsOmegaRegular rCause ∧
        LTL.IsCoSafetyProperty rCause ∧ M.SatisfiesCoSafetyGPR rEff rCause := by exact Iff.rfl

/-- A language `rCause` is a co-safety SPR cause for `rEff` if `rEff` and `rCause` are
omega-regular, `rCause` is co-safety, and `rCause` satisfies co-safety SPR for `rEff`. -/
def IsCoSafetySPRCause (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) : Prop :=
  Computability.IsOmegaRegular rEff ∧ Computability.IsOmegaRegular rCause ∧
    LTL.IsCoSafetyProperty rCause ∧ M.SatisfiesCoSafetySPR rEff rCause

/-- Definitional characterization of `EnabledFiniteMDP.IsCoSafetySPRCause`. -/
theorem isCoSafetySPRCause_def (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) :
    M.IsCoSafetySPRCause rEff rCause =
      (Computability.IsOmegaRegular rEff ∧ Computability.IsOmegaRegular rCause ∧
        LTL.IsCoSafetyProperty rCause ∧ M.SatisfiesCoSafetySPR rEff rCause) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsCoSafetySPRCause`. -/
@[simp]
theorem isCoSafetySPRCause_iff (M : EnabledFiniteMDP S A) (rEff rCause : Set (ℕ → S)) :
    M.IsCoSafetySPRCause rEff rCause ↔
      Computability.IsOmegaRegular rEff ∧ Computability.IsOmegaRegular rCause ∧
        LTL.IsCoSafetyProperty rCause ∧ M.SatisfiesCoSafetySPR rEff rCause := by exact Iff.rfl

end OmegaCoSafety

/-! ### Basic confusion-matrix identities -/

section BasicIdentities

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- All four confusion-matrix entries are nonnegative. -/
theorem eventTP_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : 0 ≤ M.eventTP σ E_cause E_eff := by
  rw [eventTP_def, eventProbInit_def]
  exact M.mdpEventProb_nonneg σ M.init _

/-- False positives are nonnegative. -/
theorem eventFP_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : 0 ≤ M.eventFP σ E_cause E_eff := by
  rw [eventFP_def, eventProbInit_def]
  exact M.mdpEventProb_nonneg σ M.init _

/-- False negatives are nonnegative. -/
theorem eventFN_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : 0 ≤ M.eventFN σ E_cause E_eff := by
  rw [eventFN_def, eventProbInit_def]
  exact M.mdpEventProb_nonneg σ M.init _

/-- True negatives are nonnegative. -/
theorem eventTN_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) : 0 ≤ M.eventTN σ E_cause E_eff := by
  rw [eventTN_def, eventProbInit_def]
  exact M.mdpEventProb_nonneg σ M.init _

/-- For measurable cause and effect events, the four confusion-matrix probabilities sum to `1`. -/
theorem eventTP_add_eventFP_add_eventFN_add_eventTN (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {E_cause E_eff : Set (ℕ → FiniteHistory S A)}
    (hc : MeasurableSet E_cause) (he : MeasurableSet E_eff) :
    M.eventTP σ E_cause E_eff + M.eventFP σ E_cause E_eff +
        M.eventFN σ E_cause E_eff + M.eventTN σ E_cause E_eff = 1 := by
  have h1 : M.eventTP σ E_cause E_eff + M.eventFP σ E_cause E_eff =
      M.eventProbInit σ E_cause := by
    rw [eventTP_def, eventFP_def, eventProbInit_def, eventProbInit_def, eventProbInit_def,
      ← M.mdpEventProb_union_disjoint σ M.init
        (Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          rw [Set.mem_inter_iff] at h1 h2
          exact h2.2 h1.2)
        (hc.inter he.compl)]
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  have h2 : M.eventFN σ E_cause E_eff + M.eventTN σ E_cause E_eff =
      M.eventProbInit σ E_causeᶜ := by
    rw [eventFN_def, eventTN_def, eventProbInit_def, eventProbInit_def, eventProbInit_def,
      ← M.mdpEventProb_union_disjoint σ M.init
        (Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          rw [Set.mem_inter_iff] at h1 h2
          exact h2.2 h1.2)
        (hc.compl.inter he.compl)]
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  rw [add_assoc, h1, h2, eventProbInit_def, eventProbInit_def,
    ← M.mdpEventProb_union_disjoint σ M.init disjoint_compl_right hc.compl,
    Set.union_compl_self, mdpEventProb_univ]

/-- When `fn = 0` and `0 < P(E_cause)`, the scheduler-level coverage ratio evaluates to `⊤` in
`ℝ≥0∞`. -/
theorem eventCovRatioSched_eq_top_of_fn_zero_cause_pos (M : EnabledFiniteMDP S A)
    (σ : MDPScheduler M)
    {E_cause E_eff : Set (ℕ → FiniteHistory S A)}
    (hfn : M.eventFN σ E_cause E_eff = 0) (hc : 0 < M.eventProbInit σ E_cause) :
    M.eventCovRatioSched σ E_cause E_eff = ⊤ := by
  classical
  rw [eventCovRatioSched_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hfn, hc⟩ h

/-- When `fn = 0` and `tp > 0`, the scheduler-level coverage ratio evaluates to `⊤` in `ℝ≥0∞`. -/
theorem eventCovRatioSched_eq_top_of_fn_zero_tp_pos (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {E_cause E_eff : Set (ℕ → FiniteHistory S A)}
    (hfn : M.eventFN σ E_cause E_eff = 0) (htp : 0 < M.eventTP σ E_cause E_eff) :
    M.eventCovRatioSched σ E_cause E_eff = ⊤ := by
  have hle : M.eventTP σ E_cause E_eff ≤ M.eventProbInit σ E_cause := by
    rw [eventTP_def, eventProbInit_def, eventProbInit_def]
    exact M.mdpEventProb_mono σ M.init Set.inter_subset_left
  exact M.eventCovRatioSched_eq_top_of_fn_zero_cause_pos σ hfn (lt_of_lt_of_le htp hle)

/-- When `0 < fn`, the scheduler-level coverage ratio equals
`ENNReal.ofReal tp / ENNReal.ofReal fn`. -/
theorem eventCovRatioSched_eq_div_of_fn_pos (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {E_cause E_eff : Set (ℕ → FiniteHistory S A)}
    (hfn : 0 < M.eventFN σ E_cause E_eff) :
    M.eventCovRatioSched σ E_cause E_eff =
      ENNReal.ofReal (M.eventTP σ E_cause E_eff) / ENNReal.ofReal (M.eventFN σ E_cause E_eff) := by
  classical
  rw [eventCovRatioSched_def]
  split_ifs with h
  · exact absurd h.1 hfn.ne'
  · rfl

/-- When `tp = 0` and either `0 < fn` or `P(E_cause) = 0`, the scheduler-level coverage ratio
evaluates to `0` in `ℝ≥0∞`. -/
theorem eventCovRatioSched_eq_zero_of_tp_zero (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {E_cause E_eff : Set (ℕ → FiniteHistory S A)}
    (hdom : 0 < M.eventFN σ E_cause E_eff ∨ M.eventProbInit σ E_cause = 0)
    (htp : M.eventTP σ E_cause E_eff = 0) :
    M.eventCovRatioSched σ E_cause E_eff = 0 := by
  classical
  have hneg : ¬ (M.eventFN σ E_cause E_eff = 0 ∧ 0 < M.eventProbInit σ E_cause) := by
    rintro ⟨hfn0, hc0⟩
    rcases hdom with hfn | hc
    · exact hfn.ne' hfn0
    · rw [hc] at hc0
      exact lt_irrefl _ hc0
  rw [eventCovRatioSched_def]
  split_ifs
  rw [htp, ENNReal.ofReal_zero, ENNReal.zero_div]

/-- `eventCovRatio` equals the infimum of `eventCovRatioSched` over schedulers with `0 < fn`
(since every scheduler with `fn = 0` and `0 < P(E_cause)` evaluates to `⊤`). -/
theorem eventCovRatio_eq_sInf_fn_pos (M : EnabledFiniteMDP S A)
    (E_cause E_eff : Set (ℕ → FiniteHistory S A)) :
    M.eventCovRatio E_cause E_eff =
      sInf {r : ℝ≥0∞ | ∃ σ : MDPScheduler M, 0 < M.eventFN σ E_cause E_eff ∧
        r = M.eventCovRatioSched σ E_cause E_eff} := by
  rw [eventCovRatio_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro r ⟨σ, hfn, rfl⟩
    exact sInf_le ⟨σ, Or.inl hfn, rfl⟩
  · refine le_sInf ?_
    rintro r ⟨σ, hfn | hc, rfl⟩
    · exact sInf_le ⟨σ, hfn, rfl⟩
    · by_cases hfn0 : M.eventFN σ E_cause E_eff = 0
      · rw [M.eventCovRatioSched_eq_top_of_fn_zero_cause_pos σ hfn0 hc]
        exact le_top
      · have hfn_pos : 0 < M.eventFN σ E_cause E_eff :=
          lt_of_le_of_ne (M.eventFN_nonneg σ E_cause E_eff) (Ne.symm hfn0)
        exact sInf_le ⟨σ, hfn_pos, rfl⟩

/-- When `P(E_cause) = 0`, `eventTP` vanishes, so the scheduler-level F-score is `0`. -/
theorem eventFScoreSched_eq_zero_of_cause_zero (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {E_cause E_eff : Set (ℕ → FiniteHistory S A)}
    (hc : M.eventProbInit σ E_cause = 0) :
    M.eventFScoreSched σ E_cause E_eff = 0 := by
  have hle : M.eventTP σ E_cause E_eff ≤ M.eventProbInit σ E_cause := by
    rw [eventTP_def, eventProbInit_def, eventProbInit_def]
    exact M.mdpEventProb_mono σ M.init Set.inter_subset_left
  have htp : M.eventTP σ E_cause E_eff = 0 :=
    le_antisymm (hc ▸ hle) (M.eventTP_nonneg σ E_cause E_eff)
  rw [eventFScoreSched_def, htp, mul_zero, zero_div]

end BasicIdentities

end EnabledFiniteMDP

/-! ### Concrete non-degenerate witnesses -/

section Witnesses

/-- A minimal 4-state, 2-action finite MDP starting at `0` with cause state `1`, terminal effect
state `2`, and terminal sink state `3`. Action `0` at `0` branches equally to `1` and `3`, action
`1` at `0` transitions directly to `3`, and state `1` transitions deterministically to `2`.
Thus `{1}` is a genuine GPR and SPR cause for `{2}`. -/
@[expose] def examplePRCauseMDP : EnabledFiniteMDP (Fin 4) (Fin 2) where
  init := 0
  trans s a t := match s, a, t with
    | 0, 0, 1 => (1 : ℝ) / 2
    | 0, 0, 3 => (1 : ℝ) / 2
    | 0, 1, 3 => 1
    | 1, 0, 2 => 1
    | _, _, _ => 0
  trans_nonneg s a t := by
    fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  trans_sum_zero_or_one s a := by
    fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_four]; norm_num

private theorem examplePRCauseMDP_init_def : examplePRCauseMDP.init = 0 := by rfl

private theorem examplePRCauseMDP_enabled_zero (a : Fin 2) : a ∈ examplePRCauseMDP.enabled 0 := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  fin_cases a <;> simp [examplePRCauseMDP, Fin.sum_univ_four]; norm_num

private theorem examplePRCauseMDP_enabled_one : (0 : Fin 2) ∈ examplePRCauseMDP.enabled 1 := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  simp [examplePRCauseMDP, Fin.sum_univ_four]

private theorem examplePRCauseMDP_isTerminal_two : examplePRCauseMDP.IsMDPTerminal 2 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]; ext a
  simp only [EnabledFiniteMDP.mem_enabled_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> simp [examplePRCauseMDP]

private theorem examplePRCauseMDP_isTerminal_three : examplePRCauseMDP.IsMDPTerminal 3 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]; ext a
  simp only [EnabledFiniteMDP.mem_enabled_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> simp [examplePRCauseMDP]

private def prCauseZeroSched : MDScheduler examplePRCauseMDP where
  act _ := 0
  act_mem s hnt := by
    fin_cases s
    · exact examplePRCauseMDP_enabled_zero 0
    · exact examplePRCauseMDP_enabled_one
    · exact absurd examplePRCauseMDP_isTerminal_two hnt
    · exact absurd examplePRCauseMDP_isTerminal_three hnt

private theorem examplePRCauseMDP_eventually_iff_ae (σ : MDPScheduler examplePRCauseMDP) :
    ∀ᵐ ω ∂(examplePRCauseMDP.mdpPathMeasure σ examplePRCauseMDP.init),
      (ω ∈ EnabledFiniteMDP.eventuallyEvent {2} ↔ ω ∈ EnabledFiniteMDP.eventuallyEvent {1}) ∧
        (ω ∈ EnabledFiniteMDP.eventuallyEvent {1} ↔
          ω ∈ EnabledFiniteMDP.mdpCylinderEvent
            ((FiniteHistory.histSingleton (0 : Fin 4)).histSnoc 0 1)) := by
  filter_upwards [examplePRCauseMDP.pathMeasure_ae_prefix_chain σ examplePRCauseMDP.init]
    with ω ⟨h0, hstep⟩
  have h1next : ∀ n : ℕ, (ω n).histLast = 1 → (ω (n + 1)).histLast = 2 := by
    intro n h1
    rcases hstep n with ⟨ht1, _⟩ | ⟨a, t, _, hsnoc, hpos⟩
    · exfalso
      have ha0 : (0 : Fin 2) ∈ examplePRCauseMDP.enabled 1 := examplePRCauseMDP_enabled_one
      rw [h1, EnabledFiniteMDP.isMDPTerminal_iff] at ht1; rw [ht1] at ha0; exact ha0
    · rw [hsnoc, FiniteHistory.histLast_histSnoc]
      rw [h1] at hpos
      fin_cases a <;> fin_cases t <;> simp [examplePRCauseMDP] at hpos
      rfl
  have hω0 : (ω 0).histLast = 0 := by
    rw [h0, examplePRCauseMDP_init_def, FiniteHistory.histLast_histSingleton]
  have hstep0 : (ω 1 = (FiniteHistory.histSingleton (0 : Fin 4)).histSnoc 0 1) ∨
      ((ω 1).histLast = 3 ∧ ∀ m ≥ 1, (ω m).histLast = 3) := by
    rcases hstep 0 with ⟨ht0, _⟩ | ⟨a, t, _, hsnoc, hpos⟩
    · exfalso
      have ha0 : (0 : Fin 2) ∈ examplePRCauseMDP.enabled 0 := examplePRCauseMDP_enabled_zero 0
      rw [hω0, EnabledFiniteMDP.isMDPTerminal_iff] at ht0; rw [ht0] at ha0; exact ha0
    · rw [h0, examplePRCauseMDP_init_def] at hsnoc
      rw [hω0] at hpos
      fin_cases a <;> fin_cases t <;> simp [examplePRCauseMDP] at hpos
      · left; exact hsnoc
      · right
        have h31 : (ω 1).histLast = 3 := by rw [hsnoc, FiniteHistory.histLast_histSnoc]; rfl
        refine ⟨h31, fun m hm ↦ ?_⟩
        induction m, hm using Nat.le_induction with
        | base => exact h31
        | succ k _ ihk =>
          rcases hstep k with ⟨_, heq⟩ | ⟨_, _, hnt, _, _⟩
          · rw [heq, ihk]
          · rw [ihk] at hnt; exact absurd examplePRCauseMDP_isTerminal_three hnt
      · right
        have h31 : (ω 1).histLast = 3 := by rw [hsnoc, FiniteHistory.histLast_histSnoc]; rfl
        refine ⟨h31, fun m hm ↦ ?_⟩
        induction m, hm using Nat.le_induction with
        | base => exact h31
        | succ k _ ihk =>
          rcases hstep k with ⟨_, heq⟩ | ⟨_, _, hnt, _, _⟩
          · rw [heq, ihk]
          · rw [ihk] at hnt; exact absurd examplePRCauseMDP_isTerminal_three hnt
  have hlen1 :
      ((FiniteHistory.histSingleton (0 : Fin 4)).histSnoc (0 : Fin 2) 1).histLength = 1 := by
    simp [FiniteHistory.histLength_def]
  constructor
  · constructor
    · intro h2ev
      rw [EnabledFiniteMDP.mem_eventuallyEvent_iff] at h2ev
      rcases h2ev with ⟨n, hn⟩
      change (ω n).histLast = 2 at hn
      rcases hstep0 with h1c | ⟨_, hm3⟩
      · rw [EnabledFiniteMDP.mem_eventuallyEvent_iff]
        refine ⟨1, ?_⟩; change (ω 1).histLast = 1; rw [h1c, FiniteHistory.histLast_histSnoc]
      · exfalso
        cases n with
        | zero => exact absurd (hω0.symm.trans hn) (by decide)
        | succ k =>
          have h32 : (3 : Fin 4) ≠ 2 := by decide
          exact absurd ((hm3 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).symm.trans hn) h32
    · intro h1ev
      rw [EnabledFiniteMDP.mem_eventuallyEvent_iff] at h1ev ⊢
      rcases h1ev with ⟨n, hn⟩
      exact ⟨n + 1, h1next n hn⟩
  · constructor
    · intro h1ev
      rw [EnabledFiniteMDP.mem_eventuallyEvent_iff] at h1ev
      rcases h1ev with ⟨n, hn⟩
      change (ω n).histLast = 1 at hn
      rcases hstep0 with h1c | ⟨_, hm3⟩
      · rw [EnabledFiniteMDP.mem_mdpCylinderEvent_iff, hlen1]; exact h1c
      · exfalso
        cases n with
        | zero => exact absurd (hω0.symm.trans hn) (by decide)
        | succ k =>
          have h31 : (3 : Fin 4) ≠ 1 := by decide
          exact absurd ((hm3 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).symm.trans hn) h31
    · intro hc
      rw [EnabledFiniteMDP.mem_mdpCylinderEvent_iff, hlen1] at hc
      rw [EnabledFiniteMDP.mem_eventuallyEvent_iff]
      refine ⟨1, ?_⟩; change (ω 1).histLast = 1; rw [hc, FiniteHistory.histLast_histSnoc]

private theorem examplePRCauseMDP_eventProb_eventually_one_le_half
    (σ : MDPScheduler examplePRCauseMDP) :
    examplePRCauseMDP.eventProbInit σ (EnabledFiniteMDP.eventuallyEvent {1}) ≤ (1 : ℝ) / 2 := by
  have hEq : examplePRCauseMDP.eventProbInit σ (EnabledFiniteMDP.eventuallyEvent {1}) =
      examplePRCauseMDP.eventProbInit σ
        (EnabledFiniteMDP.mdpCylinderEvent ((FiniteHistory.histSingleton (0 : Fin 4)).histSnoc 0 1))
          := by
    rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.eventProbInit_def,
      EnabledFiniteMDP.mdpEventProb_def, EnabledFiniteMDP.mdpEventProb_def]
    congr 1
    refine MeasureTheory.measure_congr ?_
    filter_upwards [examplePRCauseMDP_eventually_iff_ae σ] with ω hω
    exact hω.2
  rw [hEq, EnabledFiniteMDP.eventProbInit_def]
  have hhead : ((FiniteHistory.histSingleton (0 : Fin 4)).histSnoc (0 : Fin 2) 1).head =
      examplePRCauseMDP.init := by simp [examplePRCauseMDP_init_def]
  conv_lhs => arg 3; rw [← hhead]
  rw [EnabledFiniteMDP.mdpEventProb_mdpCylinderEvent, EnabledFiniteMDP.pathProb_snoc,
    EnabledFiniteMDP.pathProb_singleton, FiniteHistory.histLast_histSingleton, one_mul]
  have hle : (σ.choose (FiniteHistory.histSingleton 0) 0).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
  have htr : examplePRCauseMDP.trans 0 0 1 = (1 : ℝ) / 2 := rfl
  rw [htr]
  linarith

private theorem examplePRCauseMDP_until_one_eq_eventually_one
    (σ : MDPScheduler examplePRCauseMDP) :
    examplePRCauseMDP.eventProbInit σ (EnabledFiniteMDP.untilEvent ({1} : Set (Fin 4))ᶜ {1}) =
      examplePRCauseMDP.eventProbInit σ (EnabledFiniteMDP.eventuallyEvent {1}) := by
  rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.eventProbInit_def,
    EnabledFiniteMDP.mdpEventProb_def, EnabledFiniteMDP.mdpEventProb_def]
  congr 1
  refine MeasureTheory.measure_congr ?_
  filter_upwards [examplePRCauseMDP_eventually_iff_ae σ,
    examplePRCauseMDP.pathMeasure_ae_prefix_chain σ examplePRCauseMDP.init] with ω hω ⟨h0, _⟩
  constructor
  · intro hu
    rw [EnabledFiniteMDP.mem_untilEvent_iff] at hu
    rw [EnabledFiniteMDP.mem_eventuallyEvent_iff]
    rcases hu with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  · intro hev
    have hcyl := hω.2.mp hev
    have hlen1 :
        ((FiniteHistory.histSingleton (0 : Fin 4)).histSnoc (0 : Fin 2) 1).histLength = 1 := by
      simp [FiniteHistory.histLength_def]
    rw [EnabledFiniteMDP.mem_mdpCylinderEvent_iff, hlen1] at hcyl
    rw [EnabledFiniteMDP.mem_untilEvent_iff]
    refine ⟨1, fun i hi ↦ ?_,
      by change (ω 1).histLast = 1; rw [hcyl, FiniteHistory.histLast_histSnoc]⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    change (ω 0).histLast ∈ ({1} : Set (Fin 4))ᶜ
    rw [h0, examplePRCauseMDP_init_def, FiniteHistory.histLast_histSingleton]
    decide

/-- Non-degenerate positive witness: in `examplePRCauseMDP`, `{1}` is a genuine GPR (and SPR)
cause for `{2}`. -/
theorem exists_prCause_witness :
    ∃ (M : EnabledFiniteMDP (Fin 4) (Fin 2)) (Eff Cause : Set (Fin 4)),
      M.IsGPRCause Eff Cause ∧ M.IsSPRCause Eff Cause := by
  refine ⟨examplePRCauseMDP, {2}, {1}, ?_⟩
  have hcand : examplePRCauseMDP.IsPRCauseCandidate {2} {1} := by
    refine ⟨⟨1, rfl⟩, ?_, ?_⟩
    · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; decide
    · intro c hc; rw [Set.mem_singleton_iff] at hc; subst hc
      have hprob : examplePRCauseMDP.eventProbInit prCauseZeroSched.toScheduler
          (EnabledFiniteMDP.untilEvent ({1} : Set (Fin 4))ᶜ {1}) = (1 : ℝ) / 2 := by
        rw [examplePRCauseMDP_until_one_eq_eventually_one, EnabledFiniteMDP.eventProbInit_def,
          EnabledFiniteMDP.mdpEventProb_def]
        have hcyl : examplePRCauseMDP.mdpPathMeasure prCauseZeroSched.toScheduler
              examplePRCauseMDP.init (EnabledFiniteMDP.eventuallyEvent {1}) =
            examplePRCauseMDP.mdpPathMeasure prCauseZeroSched.toScheduler examplePRCauseMDP.init
              (EnabledFiniteMDP.mdpCylinderEvent
                ((FiniteHistory.histSingleton (0 : Fin 4)).histSnoc 0 1)) := by
          refine MeasureTheory.measure_congr ?_
          filter_upwards [examplePRCauseMDP_eventually_iff_ae prCauseZeroSched.toScheduler]
            with ω hω
          exact hω.2
        rw [hcyl]
        have hhead : ((FiniteHistory.histSingleton (0 : Fin 4)).histSnoc (0 : Fin 2) 1).head =
            examplePRCauseMDP.init := by simp [examplePRCauseMDP_init_def]
        rw [← EnabledFiniteMDP.mdpEventProb_def]
        conv_lhs => arg 3; rw [← hhead]
        rw [EnabledFiniteMDP.mdpEventProb_mdpCylinderEvent, EnabledFiniteMDP.pathProb_snoc,
          EnabledFiniteMDP.pathProb_singleton, FiniteHistory.histLast_histSingleton]
        simp [prCauseZeroSched, examplePRCauseMDP, PMF.pure_apply]
      have hle := examplePRCauseMDP.mdpEventProb_le_maxProb prCauseZeroSched.toScheduler
        examplePRCauseMDP.init (EnabledFiniteMDP.untilEvent ({1} : Set (Fin 4))ᶜ {1})
      rw [EnabledFiniteMDP.eventProbInit_def] at hprob
      linarith
  have hgpr : examplePRCauseMDP.SatisfiesGPR {2} {1} := by
    intro σ hpos
    have heq21 : examplePRCauseMDP.eventProbInit σ (EnabledFiniteMDP.eventuallyEvent {2}) =
        examplePRCauseMDP.eventProbInit σ (EnabledFiniteMDP.eventuallyEvent {1}) := by
      rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.eventProbInit_def,
        EnabledFiniteMDP.mdpEventProb_def, EnabledFiniteMDP.mdpEventProb_def]
      congr 1
      refine MeasureTheory.measure_congr ?_
      filter_upwards [examplePRCauseMDP_eventually_iff_ae σ] with ω hω
      exact hω.1
    have hinter : examplePRCauseMDP.eventProbInit σ
        (EnabledFiniteMDP.eventuallyEvent {2} ∩ EnabledFiniteMDP.eventuallyEvent {1}) =
        examplePRCauseMDP.eventProbInit σ (EnabledFiniteMDP.eventuallyEvent {1}) := by
      rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.eventProbInit_def,
        EnabledFiniteMDP.mdpEventProb_def, EnabledFiniteMDP.mdpEventProb_def]
      congr 1
      refine MeasureTheory.measure_congr ?_
      filter_upwards [examplePRCauseMDP_eventually_iff_ae σ] with ω hω
      exact ⟨And.right, fun h1 ↦ ⟨hω.1.mpr h1, h1⟩⟩
    rw [EnabledFiniteMDP.mdpCondProb_def, ← EnabledFiniteMDP.eventProbInit_def,
      ← EnabledFiniteMDP.eventProbInit_def,
      hinter, div_self hpos.ne', heq21]
    exact lt_of_le_of_lt (examplePRCauseMDP_eventProb_eventually_one_le_half σ) (by norm_num)
  have hspr : examplePRCauseMDP.SatisfiesSPR {2} {1} := by
    intro c hc σ hpos
    rw [Set.mem_singleton_iff] at hc; subst hc
    rw [examplePRCauseMDP_until_one_eq_eventually_one] at hpos
    have hcond : examplePRCauseMDP.mdpCondProb σ examplePRCauseMDP.init
        (EnabledFiniteMDP.eventuallyEvent {2})
          (EnabledFiniteMDP.untilEvent ({1} : Set (Fin 4))ᶜ {1}) =
        examplePRCauseMDP.mdpCondProb σ examplePRCauseMDP.init
        (EnabledFiniteMDP.eventuallyEvent {2}) (EnabledFiniteMDP.eventuallyEvent {1}) := by
      rw [EnabledFiniteMDP.mdpCondProb_def, EnabledFiniteMDP.mdpCondProb_def,
        ← EnabledFiniteMDP.eventProbInit_def,
        ← EnabledFiniteMDP.eventProbInit_def, examplePRCauseMDP_until_one_eq_eventually_one,
        ← EnabledFiniteMDP.eventProbInit_def, ← EnabledFiniteMDP.eventProbInit_def]
      congr 1
      rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.eventProbInit_def,
        EnabledFiniteMDP.mdpEventProb_def, EnabledFiniteMDP.mdpEventProb_def]
      congr 1
      refine MeasureTheory.measure_congr ?_
      filter_upwards [examplePRCauseMDP_eventually_iff_ae σ,
        examplePRCauseMDP.pathMeasure_ae_prefix_chain σ examplePRCauseMDP.init]
        with ω hω ⟨h0, _⟩
      constructor
      · rintro ⟨h2, hu⟩
        rw [EnabledFiniteMDP.mem_untilEvent_iff] at hu
        rcases hu with ⟨j, _, hj⟩
        exact ⟨h2, (EnabledFiniteMDP.mem_eventuallyEvent_iff).mpr ⟨j, hj⟩⟩
      · rintro ⟨h2, hev⟩
        refine ⟨h2, ?_⟩
        rw [EnabledFiniteMDP.mem_untilEvent_iff]
        refine ⟨1, fun i hi ↦ ?_, ?_⟩
        · have hi0 : i = 0 := Nat.lt_one_iff.mp hi
          subst hi0
          change (ω 0).histLast ∈ ({1} : Set (Fin 4))ᶜ
          rw [h0, examplePRCauseMDP_init_def, FiniteHistory.histLast_histSingleton]
          decide
        · have hcyl := hω.2.mp hev
          have hlen1 :
              ((FiniteHistory.histSingleton (0 : Fin 4)).histSnoc (0 : Fin 2) 1).histLength =
                1 := by
            simp [FiniteHistory.histLength_def]
          rw [EnabledFiniteMDP.mem_mdpCylinderEvent_iff, hlen1] at hcyl
          change (ω 1).histLast = 1; rw [hcyl, FiniteHistory.histLast_histSnoc]
    rw [hcond]
    exact hgpr σ hpos
  exact ⟨⟨hcand, hgpr⟩, ⟨hcand, hspr⟩⟩

/-- A 3-state, 2-action finite MDP starting at `0` where action `0` moves with probability `1/2`
to terminal state `1` and probability `1/2` to terminal state `2`, giving a negative witness
where `{1}` is not a GPR cause for `{2}`. -/
@[expose] def exampleNonPRCauseMDP : EnabledFiniteMDP (Fin 3) (Fin 2) where
  init := 0
  trans s a t := match s, a, t with
    | 0, 0, 1 => (1 : ℝ) / 2
    | 0, 0, 2 => (1 : ℝ) / 2
    | _, _, _ => 0
  trans_nonneg s a t := by
    fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  trans_sum_zero_or_one s a := by
    fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_three]; norm_num

private theorem exampleNonPRCauseMDP_init_def : exampleNonPRCauseMDP.init = 0 := by rfl

private theorem exampleNonPRCauseMDP_enabled_zero :
    (0 : Fin 2) ∈ exampleNonPRCauseMDP.enabled 0 := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  simp [exampleNonPRCauseMDP, Fin.sum_univ_three]; norm_num

private theorem exampleNonPRCauseMDP_isTerminal_one : exampleNonPRCauseMDP.IsMDPTerminal 1 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]; ext a
  simp only [EnabledFiniteMDP.mem_enabled_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> simp [exampleNonPRCauseMDP]

private theorem exampleNonPRCauseMDP_isTerminal_two : exampleNonPRCauseMDP.IsMDPTerminal 2 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]; ext a
  simp only [EnabledFiniteMDP.mem_enabled_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> simp [exampleNonPRCauseMDP]

private def nonPRCauseZeroSched : MDScheduler exampleNonPRCauseMDP where
  act _ := 0
  act_mem s hnt := by
    fin_cases s
    · exact exampleNonPRCauseMDP_enabled_zero
    · exact absurd exampleNonPRCauseMDP_isTerminal_one hnt
    · exact absurd exampleNonPRCauseMDP_isTerminal_two hnt

private theorem exampleNonPRCauseMDP_until_one_ge_half :
    (1 : ℝ) / 2 ≤ exampleNonPRCauseMDP.eventProbInit nonPRCauseZeroSched.toScheduler
      (EnabledFiniteMDP.untilEvent ({1} : Set (Fin 3))ᶜ {1}) := by
  have hle : exampleNonPRCauseMDP.eventProbInit nonPRCauseZeroSched.toScheduler
      (EnabledFiniteMDP.mdpCylinderEvent ((FiniteHistory.histSingleton (0 : Fin 3)).histSnoc 0 1)) ≤
      exampleNonPRCauseMDP.eventProbInit nonPRCauseZeroSched.toScheduler
        (EnabledFiniteMDP.untilEvent ({1} : Set (Fin 3))ᶜ {1}) := by
    rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.eventProbInit_def,
      EnabledFiniteMDP.mdpEventProb_def, EnabledFiniteMDP.mdpEventProb_def]
    refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
    let h : FiniteHistory (Fin 3) (Fin 2) := (FiniteHistory.histSingleton 0).histSnoc 0 1
    have hlen : h.histLength = 1 := by simp [h, FiniteHistory.histLength_def]
    have hcyl : (EnabledFiniteMDP.mdpCylinderEvent h : Set _) =ᵐ[exampleNonPRCauseMDP.mdpPathMeasure
          nonPRCauseZeroSched.toScheduler exampleNonPRCauseMDP.init]
        {ω : ℕ → FiniteHistory (Fin 3) (Fin 2) |
          ω 0 = FiniteHistory.histSingleton 0 ∧ ω 1 = h} := by
      filter_upwards [exampleNonPRCauseMDP.pathMeasure_ae_prefix_chain
        nonPRCauseZeroSched.toScheduler exampleNonPRCauseMDP.init] with ω ⟨h0, _⟩
      rw [EnabledFiniteMDP.mem_mdpCylinderEvent_iff, hlen, exampleNonPRCauseMDP_init_def] at *
      exact ⟨fun h1 ↦ ⟨h0, h1⟩, And.right⟩
    rw [MeasureTheory.measure_congr hcyl]
    refine MeasureTheory.measure_mono ?_
    rintro ω ⟨h0, h1⟩
    rw [EnabledFiniteMDP.mem_untilEvent_iff]
    refine ⟨1, fun i hi ↦ ?_, by rw [h1]; simp [h]⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rw [h0, FiniteHistory.histLast_histSingleton]
    decide
  have hcyl : exampleNonPRCauseMDP.eventProbInit nonPRCauseZeroSched.toScheduler
      (EnabledFiniteMDP.mdpCylinderEvent ((FiniteHistory.histSingleton (0 : Fin 3)).histSnoc 0 1)) =
      (1 : ℝ) / 2 := by
    rw [EnabledFiniteMDP.eventProbInit_def]
    have hhead : ((FiniteHistory.histSingleton (0 : Fin 3)).histSnoc (0 : Fin 2) 1).head =
        exampleNonPRCauseMDP.init := by simp [exampleNonPRCauseMDP_init_def]
    conv_lhs => arg 3; rw [← hhead]
    rw [EnabledFiniteMDP.mdpEventProb_mdpCylinderEvent]
    simp [nonPRCauseZeroSched, exampleNonPRCauseMDP, PMF.pure_apply]
  linarith

private theorem exampleNonPRCauseMDP_eventually_disjoint (σ : MDPScheduler exampleNonPRCauseMDP) :
    exampleNonPRCauseMDP.eventProbInit σ (EnabledFiniteMDP.eventuallyEvent {1} ∩
      EnabledFiniteMDP.eventuallyEvent {2}) = 0 := by
  rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.mdpEventProb_def]
  have hzero : exampleNonPRCauseMDP.mdpPathMeasure σ exampleNonPRCauseMDP.init
      (EnabledFiniteMDP.eventuallyEvent {1} ∩ EnabledFiniteMDP.eventuallyEvent {2}) = 0 := by
    rw [← MeasureTheory.measure_empty (μ := exampleNonPRCauseMDP.mdpPathMeasure σ
      exampleNonPRCauseMDP.init)]
    refine MeasureTheory.measure_congr ?_
    filter_upwards [exampleNonPRCauseMDP.pathMeasure_ae_prefix_chain σ exampleNonPRCauseMDP.init]
      with ω ⟨h0, hstep⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1ev, h2ev⟩
    rw [EnabledFiniteMDP.mem_eventuallyEvent_iff] at h1ev h2ev
    rcases h1ev with ⟨i, hi⟩; rcases h2ev with ⟨j, hj⟩
    change (ω i).histLast = 1 at hi; change (ω j).histLast = 2 at hj
    have hinv : ∀ n : ℕ, (ω n).histLast = 0 ∨
        (ω n).histLast = 1 ∧ (∀ m ≥ n, (ω m).histLast = 1) ∨
        (ω n).histLast = 2 ∧ (∀ m ≥ n, (ω m).histLast = 2) := by
      intro n
      induction n with
      | zero => left; rw [h0, exampleNonPRCauseMDP_init_def, FiniteHistory.histLast_histSingleton]
      | succ n ih =>
        rcases ih with hlast0 | ⟨_, hm1⟩ | ⟨_, hm2⟩
        · rcases hstep n with ⟨ht0, _⟩ | ⟨a, t, _, hsnoc, hpos⟩
          · exfalso
            have ha0 : (0 : Fin 2) ∈ exampleNonPRCauseMDP.enabled 0 :=
              exampleNonPRCauseMDP_enabled_zero
            rw [hlast0, EnabledFiniteMDP.isMDPTerminal_iff] at ht0; rw [ht0] at ha0; exact ha0
          · rw [hsnoc, FiniteHistory.histLast_histSnoc]
            rw [hlast0] at hpos
            have ht : t = 1 ∨ t = 2 := by
              fin_cases a <;> fin_cases t <;> simp [exampleNonPRCauseMDP] at hpos <;> simp
            rcases ht with rfl | rfl
            · right; left; refine ⟨rfl, fun m hm ↦ ?_⟩
              induction m, hm using Nat.le_induction with
              | base => rw [hsnoc, FiniteHistory.histLast_histSnoc]
              | succ k _ ihk =>
                rcases hstep k with ⟨_, heq⟩ | ⟨_, _, hnt, _, _⟩
                · rw [heq, ihk]
                · rw [ihk] at hnt; exact absurd exampleNonPRCauseMDP_isTerminal_one hnt
            · right; right; refine ⟨rfl, fun m hm ↦ ?_⟩
              induction m, hm using Nat.le_induction with
              | base => rw [hsnoc, FiniteHistory.histLast_histSnoc]
              | succ k _ ihk =>
                rcases hstep k with ⟨_, heq⟩ | ⟨_, _, hnt, _, _⟩
                · rw [heq, ihk]
                · rw [ihk] at hnt; exact absurd exampleNonPRCauseMDP_isTerminal_two hnt
        · right; left; exact ⟨hm1 (n + 1) (Nat.le_succ n), fun m hm ↦ hm1 m (Nat.le_of_succ_le hm)⟩
        · right; right; exact ⟨hm2 (n + 1) (Nat.le_succ n), fun m hm ↦ hm2 m (Nat.le_of_succ_le hm)⟩
    rcases le_total i j with hij | hji
    · rcases hinv i with h0i | ⟨_, hmi⟩ | ⟨h2i, _⟩
      · exact absurd (h0i.symm.trans hi) (by decide)
      · exact absurd ((hmi j hij).symm.trans hj) (by decide)
      · exact absurd (h2i.symm.trans hi) (by decide)
    · rcases hinv j with h0j | ⟨h1j, _⟩ | ⟨_, hmj⟩
      · exact absurd (h0j.symm.trans hj) (by decide)
      · exact absurd (h1j.symm.trans hj) (by decide)
      · exact absurd ((hmj i hji).symm.trans hi) (by decide)
  rw [hzero, ENNReal.toReal_zero]

/-- Non-degenerate negative witness: in `exampleNonPRCauseMDP`, `{1}` is reachable with positive
probability from `0`, disjoint from `{2}`, yet fails to be a GPR cause for `{2}` because
reaching `1` precludes ever reaching `2`. -/
theorem exists_not_prCause_witness :
    ∃ (M : EnabledFiniteMDP (Fin 3) (Fin 2)) (Eff Cause : Set (Fin 3)),
      M.IsPRCauseCandidate Eff Cause ∧ ¬ M.IsGPRCause Eff Cause := by
  refine ⟨exampleNonPRCauseMDP, {2}, {1}, ?_, ?_⟩
  · refine ⟨⟨1, rfl⟩, ?_, ?_⟩
    · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; decide
    · intro c hc; rw [Set.mem_singleton_iff] at hc; subst hc
      have hprob := exampleNonPRCauseMDP_until_one_ge_half
      have hmax := exampleNonPRCauseMDP.mdpEventProb_le_maxProb nonPRCauseZeroSched.toScheduler
        exampleNonPRCauseMDP.init (EnabledFiniteMDP.untilEvent ({1} : Set (Fin 3))ᶜ {1})
      rw [EnabledFiniteMDP.eventProbInit_def] at hprob; linarith
  · rintro ⟨_, hgpr⟩
    have hpos1 : 0 < exampleNonPRCauseMDP.eventProbInit nonPRCauseZeroSched.toScheduler
        (EnabledFiniteMDP.eventuallyEvent {1}) := by
      have hle : exampleNonPRCauseMDP.eventProbInit nonPRCauseZeroSched.toScheduler
          (EnabledFiniteMDP.untilEvent ({1} : Set (Fin 3))ᶜ {1}) ≤
          exampleNonPRCauseMDP.eventProbInit nonPRCauseZeroSched.toScheduler
            (EnabledFiniteMDP.eventuallyEvent {1}) := by
        rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.eventProbInit_def]
        refine exampleNonPRCauseMDP.mdpEventProb_mono _ _ fun ω hu ↦ ?_
        rw [EnabledFiniteMDP.mem_untilEvent_iff] at hu
        rw [EnabledFiniteMDP.mem_eventuallyEvent_iff]
        rcases hu with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      linarith [exampleNonPRCauseMDP_until_one_ge_half]
    have hlt := hgpr nonPRCauseZeroSched.toScheduler hpos1
    rw [EnabledFiniteMDP.mdpCondProb_def, ← EnabledFiniteMDP.eventProbInit_def,
      ← EnabledFiniteMDP.eventProbInit_def, Set.inter_comm] at hlt
    have hdisj : exampleNonPRCauseMDP.eventProbInit nonPRCauseZeroSched.toScheduler
        (EnabledFiniteMDP.eventuallyEvent {1} ∩ EnabledFiniteMDP.eventuallyEvent {2}) = 0 :=
      exampleNonPRCauseMDP_eventually_disjoint nonPRCauseZeroSched.toScheduler
    rw [hdisj, zero_div] at hlt
    have hnn := exampleNonPRCauseMDP.mdpEventProb_nonneg nonPRCauseZeroSched.toScheduler
      exampleNonPRCauseMDP.init (EnabledFiniteMDP.eventuallyEvent {2})
    rw [← EnabledFiniteMDP.eventProbInit_def] at hnn; linarith

end Witnesses

end

end ProbabilityTheory
