module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Path Measures and Expected Visit Frequencies for Finite MDPs

Constructs the canonical discrete-time path probability measure induced by a finite Markov
decision process and a general history-dependent randomized scheduler via the history-valued
Markov kernel and Ionescu-Tulcea law (`TauCeti.Probability.markovChainLaw`), with stuttering
at terminal states, and establishes cylinder-event probability bridges, almost-sure trajectory
invariants, step-wise non-terminal decompositions, and exact `ℝ≥0∞`-valued expected visit
frequency identities (including the flow-balance equation) under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.instMeasurableSpaceFiniteHistory`,
  `ProbabilityTheory.instDiscreteMeasurableSpaceFiniteHistory`: discrete measurable space on
  `FiniteHistory S A`.
- `ProbabilityTheory.EnabledFiniteMDP.mdpStepPMF`,
  `ProbabilityTheory.EnabledFiniteMDP.historyKernel`,
  `ProbabilityTheory.EnabledFiniteMDP.mdpPathMeasure`: one-step history transition mass function
  (with terminal stuttering), Markov kernel, and path measure on `ℕ → FiniteHistory S A`.
- `ProbabilityTheory.EnabledFiniteMDP.stateTrace`,
  `ProbabilityTheory.EnabledFiniteMDP.mdpEventProb`,
  `ProbabilityTheory.EnabledFiniteMDP.eventProbInit`,
  `ProbabilityTheory.EnabledFiniteMDP.maxProb`, `ProbabilityTheory.EnabledFiniteMDP.minProb`,
  `ProbabilityTheory.EnabledFiniteMDP.mdpCondProb`,
  `ProbabilityTheory.EnabledFiniteMDP.maxCondProb`,
  `ProbabilityTheory.EnabledFiniteMDP.minCondProb`: induced state traces, event probabilities,
  extremal probabilities, and conditional probabilities.
- `ProbabilityTheory.EnabledFiniteMDP.mdpCylinderEvent`,
  `ProbabilityTheory.EnabledFiniteMDP.untilEvent`,
  `ProbabilityTheory.EnabledFiniteMDP.eventuallyEvent`,
  `ProbabilityTheory.EnabledFiniteMDP.omegaEvent`: standard cylinder, until, reachability, and
  omega-regular trajectory events together with measurability and probability-algebra theorems.
- `ProbabilityTheory.EnabledFiniteMDP.mdpPathMeasure_mdpCylinderEvent`,
  `ProbabilityTheory.EnabledFiniteMDP.mdpEventProb_mdpCylinderEvent`,
  `ProbabilityTheory.EnabledFiniteMDP.pathMeasure_ae_prefix_chain`,
  `ProbabilityTheory.EnabledFiniteMDP.pathMeasure_ae_terminal_stutter`,
  `ProbabilityTheory.EnabledFiniteMDP.pathMeasure_nonTerminal_at_step`: finite-path bridge,
  almost-sure trajectory invariants, and fixed-step non-terminal decomposition.
- `ProbabilityTheory.EnabledFiniteMDP.visitCountState`, `visitCountSA`, `expectedFreqState`,
  `expectedFreqSA`, `expectedFreqSet`: fresh-visit counters and `ℝ≥0∞`-valued expected visit
  frequencies with exact series representations (`expectedFreqState_eq_tsum_pathProb`,
  `expectedFreqSA_eq_tsum_pathProb`), action marginalization
  (`expectedFreqState_eq_sum_expectedFreqSA_of_not_isTerminal`), terminal reachability identity
  (`expectedFreqState_eq_pathMeasure_eventually_of_isTerminal`), and the flow-balance equation
  (`expectedFreqState_balance`).
- `ProbabilityTheory.exampleBranchMDP`, `ProbabilityTheory.exampleBranchZeroScheduler`,
  `ProbabilityTheory.exampleZeroScheduler`: concrete non-degenerate witnesses computing
  cylinder-event probabilities, expected visit frequencies, and terminal reachability.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

universe u v

namespace ProbabilityTheory

/-! ### Discrete measurable space on finite histories -/

/-- The discrete measurable space on finite execution histories. -/
instance instMeasurableSpaceFiniteHistory {S : Type u} {A : Type v} :
    MeasurableSpace (FiniteHistory S A) := ⊤

/-- Every subset of finite execution histories is measurable. -/
instance instDiscreteMeasurableSpaceFiniteHistory {S : Type u} {A : Type v} :
    DiscreteMeasurableSpace (FiniteHistory S A) :=
  ⟨fun _ ↦ trivial⟩

noncomputable section

namespace EnabledFiniteMDP

/-! ### Traces, path events, and fresh-visit counters -/

section Events

variable {S : Type u} {A : Type v}

/-- The infinite sequence of visited states extracted from a history trajectory. -/
def stateTrace (ω : ℕ → FiniteHistory S A) : ℕ → S := fun n ↦ (ω n).histLast

/-- Definitional characterization of `EnabledFiniteMDP.stateTrace`. -/
theorem stateTrace_def (ω : ℕ → FiniteHistory S A) :
    stateTrace ω = fun n ↦ (ω n).histLast := by rfl

/-- Evaluation of `EnabledFiniteMDP.stateTrace` at time `n`. -/
@[simp] theorem stateTrace_apply (ω : ℕ → FiniteHistory S A) (n : ℕ) :
    stateTrace ω n = (ω n).histLast := by rfl

/-- The cylinder event consisting of trajectories passing through finite history `h` at time
`h.histLength`. -/
def mdpCylinderEvent (h : FiniteHistory S A) : Set (ℕ → FiniteHistory S A) :=
  {ω | ω h.histLength = h}

/-- Definitional characterization of `EnabledFiniteMDP.mdpCylinderEvent`. -/
theorem mdpCylinderEvent_def (h : FiniteHistory S A) :
    mdpCylinderEvent h = {ω | ω h.histLength = h} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.mdpCylinderEvent`. -/
@[simp] theorem mem_mdpCylinderEvent_iff {h : FiniteHistory S A} {ω : ℕ → FiniteHistory S A} :
    ω ∈ mdpCylinderEvent h ↔ ω h.histLength = h := by exact Iff.rfl

/-- The until event `X U T`: the state trace remains in `X` strictly before reaching `T`. -/
def untilEvent (X T : Set S) : Set (ℕ → FiniteHistory S A) :=
  {ω | ∃ j : ℕ, (∀ i < j, (ω i).histLast ∈ X) ∧ (ω j).histLast ∈ T}

/-- Definitional characterization of `EnabledFiniteMDP.untilEvent`. -/
theorem untilEvent_def (X T : Set S) :
    untilEvent (A :=
      A) X T = {ω | ∃ j : ℕ, (∀ i < j, (ω i).histLast ∈ X) ∧ (ω j).histLast ∈ T} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.untilEvent`. -/
@[simp] theorem mem_untilEvent_iff {X T : Set S} {ω : ℕ → FiniteHistory S A} :
    ω ∈ untilEvent X T ↔ ∃ j : ℕ, (∀ i < j, (ω i).histLast ∈ X) ∧ (ω j).histLast ∈ T := by
      exact Iff.rfl

/-- The reachability event `◇ T`: the state trace eventually visits a state in `T`. -/
def eventuallyEvent (T : Set S) : Set (ℕ → FiniteHistory S A) := untilEvent Set.univ T

/-- Definitional characterization of `EnabledFiniteMDP.eventuallyEvent`. -/
theorem eventuallyEvent_def (T : Set S) :
    eventuallyEvent (A := A) T = untilEvent Set.univ T := by rfl

/-- Membership characterization for `EnabledFiniteMDP.eventuallyEvent`. -/
@[simp] theorem mem_eventuallyEvent_iff {T : Set S} {ω : ℕ → FiniteHistory S A} :
    ω ∈ eventuallyEvent T ↔ ∃ j : ℕ, (ω j).histLast ∈ T := by simp [eventuallyEvent_def]

/-- Lift an omega-language `L` over states to the corresponding set of history trajectories. -/
def omegaEvent (L : Set (ℕ → S)) : Set (ℕ → FiniteHistory S A) := {ω | stateTrace ω ∈ L}

/-- Definitional characterization of `EnabledFiniteMDP.omegaEvent`. -/
theorem omegaEvent_def (L : Set (ℕ → S)) :
    omegaEvent (A := A) L = {ω | stateTrace ω ∈ L} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.omegaEvent`. -/
@[simp] theorem mem_omegaEvent_iff {L : Set (ℕ → S)} {ω : ℕ → FiniteHistory S A} :
    ω ∈ omegaEvent L ↔ stateTrace ω ∈ L := by exact Iff.rfl

/-- Every cylinder event is measurable. -/
theorem measurableSet_mdpCylinderEvent (h : FiniteHistory S A) : MeasurableSet (mdpCylinderEvent h)
    := by
  change MeasurableSet ((fun ω : ℕ → FiniteHistory S A ↦ ω h.histLength) ⁻¹' ({h} : Set _))
  exact (measurable_pi_apply h.histLength) MeasurableSet.of_discrete

/-- Every until event is measurable. -/
theorem measurableSet_untilEvent (X T : Set S) : MeasurableSet (untilEvent (A := A) X T) := by
  have hEq : untilEvent (A := A) X T = ⋃ j : ℕ,
      (⋂ i : ℕ, ⋂ (_ : i < j), (fun ω : ℕ → FiniteHistory S A ↦ ω i) ⁻¹' {h | h.histLast ∈ X}) ∩
        ((fun ω : ℕ → FiniteHistory S A ↦ ω j) ⁻¹' {h | h.histLast ∈ T}) := by
    ext ω; simp [untilEvent_def]
  rw [hEq]
  refine MeasurableSet.iUnion fun j ↦ MeasurableSet.inter ?_
    ((measurable_pi_apply j) MeasurableSet.of_discrete)
  exact MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun _ ↦ (measurable_pi_apply i) MeasurableSet.of_discrete

/-- Every reachability event is measurable. -/
theorem measurableSet_eventuallyEvent (T : Set S) :
    MeasurableSet (eventuallyEvent (A := A) T) := by
  rw [eventuallyEvent_def]; exact measurableSet_untilEvent Set.univ T

/-- The number of fresh visits to state `s` along a history trajectory `ω`, counting time steps
`n` with `(ω n).histLength = n` and `(ω n).histLast = s`. -/
def visitCountState (s : S) (ω : ℕ → FiniteHistory S A) : ℝ≥0∞ :=
  ∑' n : ℕ, {ω' : ℕ → FiniteHistory S A | (ω' n).histLength = n ∧ (ω' n).histLast = s}.indicator 1 ω

/-- Definitional characterization of `EnabledFiniteMDP.visitCountState`. -/
theorem visitCountState_def (s : S) (ω : ℕ → FiniteHistory S A) :
    visitCountState s ω = ∑' n : ℕ,
      {ω' : ℕ → FiniteHistory S A | (ω' n).histLength = n ∧ (ω' n).histLast = s}.indicator 1 ω := by
        rfl

private theorem measurableSet_freshVisitState (s : S) (n : ℕ) :
    MeasurableSet {ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ (ω n).histLast = s} := by
  change MeasurableSet ((fun ω : ℕ → FiniteHistory S A ↦ ω n) ⁻¹'
    {h : FiniteHistory S A | h.histLength = n ∧ h.histLast = s})
  exact (measurable_pi_apply n) MeasurableSet.of_discrete

/-- The state visit counter `visitCountState s` is measurable. -/
theorem measurable_visitCountState (s : S) : Measurable (visitCountState (A := A) s) := by
  rw [show visitCountState (A := A) s = fun ω ↦ ∑' n : ℕ,
      {ω' : ℕ → FiniteHistory S A | (ω' n).histLength = n ∧ (ω' n).histLast = s}.indicator 1 ω from
    funext fun ω ↦ visitCountState_def s ω]
  exact Measurable.tsum fun n ↦ measurable_const.indicator (measurableSet_freshVisitState s n)

/-- The number of fresh state-action visits to `(s, a)` along a history trajectory `ω`, counting
time steps `n` with `(ω n).histLength = n`, `(ω n).histLast = s`, and the `n`-th step of `ω (n + 1)`
taking action `a`. -/
def visitCountSA (s : S) (a : A) (ω : ℕ → FiniteHistory S A) : ℝ≥0∞ :=
  ∑' n : ℕ, {ω' : ℕ → FiniteHistory S A | (ω' n).histLength = n ∧ (ω' n).histLast = s ∧
    (ω' (n + 1)).steps[n]?.map Prod.fst = some a}.indicator 1 ω

/-- Definitional characterization of `EnabledFiniteMDP.visitCountSA`. -/
theorem visitCountSA_def (s : S) (a : A) (ω : ℕ → FiniteHistory S A) :
    visitCountSA s a ω = ∑' n : ℕ, {ω' : ℕ → FiniteHistory S A | (ω' n).histLength = n ∧
      (ω' n).histLast = s ∧ (ω' (n + 1)).steps[n]?.map Prod.fst = some a}.indicator 1 ω := by rfl

private theorem measurableSet_freshVisitSA (s : S) (a : A) (n : ℕ) :
    MeasurableSet {ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ (ω n).histLast = s ∧
      (ω (n + 1)).steps[n]?.map Prod.fst = some a} := by
  have hEq : {ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ (ω n).histLast = s ∧
        (ω (n + 1)).steps[n]?.map Prod.fst = some a} =
      ((fun ω : ℕ → FiniteHistory S A ↦ ω n) ⁻¹' {h | h.histLength = n ∧ h.histLast = s}) ∩
        ((fun ω : ℕ → FiniteHistory S A ↦ ω (n + 1)) ⁻¹'
          {h | h.steps[n]?.map Prod.fst = some a}) := by ext ω; simp [and_assoc]
  rw [hEq]
  exact ((measurable_pi_apply n) MeasurableSet.of_discrete).inter
    ((measurable_pi_apply (n + 1)) MeasurableSet.of_discrete)

/-- The state-action visit counter `visitCountSA s a` is measurable. -/
theorem measurable_visitCountSA (s : S) (a : A) : Measurable (visitCountSA s a) := by
  rw [show visitCountSA s a = fun ω ↦ ∑' n : ℕ, {ω' : ℕ → FiniteHistory S A |
      (ω' n).histLength = n ∧ (ω' n).histLast = s ∧
        (ω' (n + 1)).steps[n]?.map Prod.fst = some a}.indicator 1 ω from
    funext fun ω ↦ visitCountSA_def s a ω]
  exact Measurable.tsum fun n ↦ measurable_const.indicator (measurableSet_freshVisitSA s a n)

end Events

/-! ### One-step history kernel and path probability measure -/

section KernelLaw

variable {S : Type u} {A : Type v}

private theorem snoc_ne_self (h : FiniteHistory S A) (a : A) (t : S) : h.histSnoc a t ≠ h := by
  intro heq; have hlen := congrArg FiniteHistory.histLength heq; simp at hlen

variable [Fintype S] [Fintype A]

/-- One-step history transition distribution under scheduler `σ`: terminal histories stutter in
place, while non-terminal histories extend by `(a, t)` with probability
`σ.choose h a * ENNReal.ofReal (M.trans h.histLast a t)`. -/
def mdpStepPMF (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (h : FiniteHistory S A) :
    PMF (FiniteHistory S A) := by
  classical
  exact if M.IsMDPTerminal h.histLast then PMF.pure h
    else (σ.choose h).bind fun a ↦
      if ha : a ∈ M.enabled h.histLast then (M.transPMF h.histLast a ha).map (h.histSnoc a)
      else PMF.pure h

/-- Definitional characterization of `EnabledFiniteMDP.mdpStepPMF`. -/
theorem mdpStepPMF_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (h : FiniteHistory S A)
    [Decidable (M.IsMDPTerminal h.histLast)] [DecidablePred (· ∈ M.enabled h.histLast)] :
    M.mdpStepPMF σ h =
      if M.IsMDPTerminal h.histLast then PMF.pure h
      else (σ.choose h).bind fun a ↦
        if ha : a ∈ M.enabled h.histLast then (M.transPMF h.histLast a ha).map (h.histSnoc a)
        else PMF.pure h := by
  classical
  unfold mdpStepPMF; split_ifs
  · rfl
  · congr 1; funext a; split_ifs <;> rfl

/-- At a terminal history, `mdpStepPMF` is the Dirac point mass at `h`. -/
theorem mdpStepPMF_of_isMDPTerminal (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {h : FiniteHistory S A} (ht : M.IsMDPTerminal h.histLast) : M.mdpStepPMF σ h = PMF.pure h := by
  classical
  rw [mdpStepPMF_def]; exact ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt

private theorem choose_eq_zero_of_notMem_enabled (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {h : FiniteHistory S A} (hnt : ¬ M.IsMDPTerminal h.histLast) {a : A}
      (ha : a ∉ M.enabled h.histLast) :
    σ.choose h a = 0 := by
  by_contra hne; exact ha (σ.choose_support h hnt a (pos_iff_ne_zero.mpr hne))

/-- Evaluation of `mdpStepPMF` at any one-step extension `h.histSnoc a t`. -/
@[simp]
theorem mdpStepPMF_apply_histSnoc (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (h : FiniteHistory S A) (a : A) (t : S) :
    M.mdpStepPMF σ h (h.histSnoc a t) = σ.choose h a * ENNReal.ofReal (M.trans h.histLast a t) := by
  classical
  rw [mdpStepPMF_def]
  by_cases ht : M.IsMDPTerminal h.histLast
  · rw [ite_eq_left_iff.mpr (fun hnt ↦ absurd ht hnt), PMF.pure_apply]
    simp [snoc_ne_self h a t, M.trans_eq_zero_of_isMDPTerminal ht a t]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' ht), PMF.bind_apply]
    have hterm : ∀ a' : A,
        σ.choose h a' *
          (if ha' : a' ∈ M.enabled h.histLast then
            (M.transPMF h.histLast a' ha').map (h.histSnoc a')
          else PMF.pure h) (h.histSnoc a t) =
          if a' = a then σ.choose h a * ENNReal.ofReal (M.trans h.histLast a t) else 0 := by
      intro a'
      by_cases ha' : a' ∈ M.enabled h.histLast
      · have hdite :
            (if h0 : a' ∈ M.enabled h.histLast then
              (M.transPMF h.histLast a' h0).map (h.histSnoc a')
            else PMF.pure h) = (M.transPMF h.histLast a' ha').map (h.histSnoc a') := by
                split_ifs; rfl
        rw [hdite, PMF.map_apply]
        by_cases haeq : a' = a
        · subst haeq; rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
          have hsum : (∑' t' : S,
              if h.histSnoc a' t = h.histSnoc a' t' then M.transPMF h.histLast a' ha' t' else 0) =
              M.transPMF h.histLast a' ha' t := by
            rw [tsum_eq_single t]
            · simp
            · intro t' ht'
              exact ite_eq_right_iff.mpr fun heq ↦
                absurd (FiniteHistory.histSnoc_inj.mp heq).2.2.symm ht'
          simp_rw [transPMF_apply] at hsum; simp
        · rw [ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq haeq)]
          have hzero : (∑' t' : S,
              if h.histSnoc a t = h.histSnoc a' t' then M.transPMF h.histLast a' ha' t' else 0) =
                0 :=
            tsum_eq_zero_iff.mpr fun t' ↦ ite_eq_right_iff.mpr fun heq ↦
              absurd (FiniteHistory.histSnoc_inj.mp heq).2.1.symm haeq
          simpa using congrArg (σ.choose h a' * ·) hzero
      · have hcz : σ.choose h a' = 0 := choose_eq_zero_of_notMem_enabled M σ ht ha'
        rw [hcz, zero_mul]
        split_ifs with haeq
        · subst haeq; rw [hcz, zero_mul]
        · rfl
    simp_rw [hterm]; rw [tsum_eq_single a]
    · simp
    · intro a' ha'; simp [ha']

/-- At a non-terminal history, `mdpStepPMF` assigns zero mass to any history that is not a one-step
extension `h.histSnoc a t`. -/
theorem mdpStepPMF_apply_eq_zero_of_not_histSnoc (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {h h' : FiniteHistory S A} (hnt : ¬ M.IsMDPTerminal h.histLast)
    (hns : ∀ (a : A) (t : S), h' ≠ h.histSnoc a t) : M.mdpStepPMF σ h h' = 0 := by
  classical
  rw [mdpStepPMF_def, ite_eq_right_iff.mpr (fun ht ↦ absurd ht hnt), PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun a ↦ ?_
  by_cases ha : a ∈ M.enabled h.histLast
  · have hdite :
        (if h0 : a ∈ M.enabled h.histLast then (M.transPMF h.histLast a h0).map (h.histSnoc a)
          else PMF.pure h) = (M.transPMF h.histLast a ha).map (h.histSnoc a) := by split_ifs; rfl
    rw [hdite, PMF.map_apply]
    have hz : (∑' t : S, if h' = h.histSnoc a t then M.transPMF h.histLast a ha t else 0) = 0 :=
      tsum_eq_zero_iff.mpr fun t ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (hns a t)
    simpa using congrArg (σ.choose h a * ·) hz
  · rw [choose_eq_zero_of_notMem_enabled M σ hnt ha, zero_mul]

/-- The one-step history Markov kernel associated with scheduler `σ`. -/
def historyKernel (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) :
    Kernel (FiniteHistory S A) (FiniteHistory S A) :=
  Kernel.ofFunOfCountable (fun h ↦ (M.mdpStepPMF σ h).toMeasure)

/-- Definitional characterization of `EnabledFiniteMDP.historyKernel`. -/
theorem historyKernel_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) :
    M.historyKernel σ = Kernel.ofFunOfCountable (fun h ↦ (M.mdpStepPMF σ h).toMeasure) := by rfl

/-- Evaluation of `EnabledFiniteMDP.historyKernel` at a history `h`. -/
theorem historyKernel_apply (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (h : FiniteHistory S A)
    :
    M.historyKernel σ h = (M.mdpStepPMF σ h).toMeasure := by rw [historyKernel_def]; rfl

/-- Evaluation of `EnabledFiniteMDP.historyKernel` on a singleton history `{h'}`. -/
@[simp] theorem historyKernel_apply_singleton (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (h h' : FiniteHistory S A) : M.historyKernel σ h {h'} = M.mdpStepPMF σ h h' := by
  rw [historyKernel_apply, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]

/-- The history transition kernel `M.historyKernel σ` is a Markov kernel. -/
instance instIsMarkovKernelHistoryKernel (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) :
    IsMarkovKernel (M.historyKernel σ) where
  isProbabilityMeasure h := by
    rw [historyKernel_apply]; exact PMF.toMeasure.isProbabilityMeasure (M.mdpStepPMF σ h)

/-- The canonical path probability measure on `ℕ → FiniteHistory S A` starting from state `s`
under scheduler `σ`. -/
def mdpPathMeasure (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    Measure (ℕ → FiniteHistory S A) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (FiniteHistory.histSingleton s))
    (M.historyKernel σ)

/-- Definitional characterization of `EnabledFiniteMDP.mdpPathMeasure`. -/
theorem mdpPathMeasure_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.mdpPathMeasure σ s = TauCeti.Probability.markovChainLaw
      (Measure.dirac (FiniteHistory.histSingleton s)) (M.historyKernel σ) := by rfl

/-- The path measure `M.mdpPathMeasure σ s` is a probability measure. -/
instance instIsProbabilityMeasurePathMeasure (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    :
    IsProbabilityMeasure (M.mdpPathMeasure σ s) := by rw [mdpPathMeasure_def]; infer_instance

end KernelLaw

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-! ### Event probabilities, extremal probabilities, and conditional probabilities -/

/-- The real-valued probability of a trajectory event `E` starting from state `s` under `σ`. -/
def mdpEventProb (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E : Set (ℕ → FiniteHistory S A)) : ℝ := (M.mdpPathMeasure σ s E).toReal

/-- Definitional characterization of `EnabledFiniteMDP.mdpEventProb`. -/
theorem mdpEventProb_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E : Set (ℕ → FiniteHistory S A)) : M.mdpEventProb σ s E = (M.mdpPathMeasure σ s E).toReal := by
      rfl

/-- The real-valued probability of a trajectory event `E` starting from `M.init` under `σ`. -/
def eventProbInit (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E : Set (ℕ → FiniteHistory S A)) : ℝ := M.mdpEventProb σ M.init E

/-- Definitional characterization of `EnabledFiniteMDP.eventProbInit`. -/
theorem eventProbInit_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (E : Set (ℕ → FiniteHistory S A)) : M.eventProbInit σ E = M.mdpEventProb σ M.init E := by rfl

/-- The supremum probability of event `E` from state `s` over all general schedulers. -/
def maxProb (M : EnabledFiniteMDP S A) (s : S) (E : Set (ℕ → FiniteHistory S A)) : ℝ :=
  sSup {r : ℝ | ∃ σ : MDPScheduler M, r = M.mdpEventProb σ s E}

/-- Definitional characterization of `EnabledFiniteMDP.maxProb`. -/
theorem maxProb_def (M : EnabledFiniteMDP S A) (s : S) (E : Set (ℕ → FiniteHistory S A)) :
    M.maxProb s E = sSup {r : ℝ | ∃ σ : MDPScheduler M, r = M.mdpEventProb σ s E} := by rfl

/-- The infimum probability of event `E` from state `s` over all general schedulers. -/
def minProb (M : EnabledFiniteMDP S A) (s : S) (E : Set (ℕ → FiniteHistory S A)) : ℝ :=
  sInf {r : ℝ | ∃ σ : MDPScheduler M, r = M.mdpEventProb σ s E}

/-- Definitional characterization of `EnabledFiniteMDP.minProb`. -/
theorem minProb_def (M : EnabledFiniteMDP S A) (s : S) (E : Set (ℕ → FiniteHistory S A)) :
    M.minProb s E = sInf {r : ℝ | ∃ σ : MDPScheduler M, r = M.mdpEventProb σ s E} := by rfl

/-- The conditional probability of event `E` given `F` starting from `s` under `σ`. -/
def mdpCondProb (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E F : Set (ℕ → FiniteHistory S A)) : ℝ :=
  M.mdpEventProb σ s (E ∩ F) / M.mdpEventProb σ s F

/-- Definitional characterization of `EnabledFiniteMDP.mdpCondProb`. -/
theorem mdpCondProb_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E F : Set (ℕ → FiniteHistory S A)) :
    M.mdpCondProb σ s E F = M.mdpEventProb σ s (E ∩ F) / M.mdpEventProb σ s F := by rfl

/-- The supremum conditional probability of `E` given `F` from state `s` over all schedulers
assigning positive probability to `F`. -/
def maxCondProb (M : EnabledFiniteMDP S A) (s : S) (E F : Set (ℕ → FiniteHistory S A)) : ℝ :=
  sSup {r : ℝ | ∃ σ : MDPScheduler M, 0 < M.mdpEventProb σ s F ∧ r = M.mdpCondProb σ s E F}

/-- Definitional characterization of `EnabledFiniteMDP.maxCondProb`. -/
theorem maxCondProb_def (M : EnabledFiniteMDP S A) (s : S) (E F : Set (ℕ → FiniteHistory S A)) :
    M.maxCondProb s E F =
      sSup {r : ℝ | ∃ σ : MDPScheduler M, 0 < M.mdpEventProb σ s F ∧
        r = M.mdpCondProb σ s E F} := by
  rfl

/-- The infimum conditional probability of `E` given `F` from state `s` over all schedulers
assigning positive probability to `F`. -/
def minCondProb (M : EnabledFiniteMDP S A) (s : S) (E F : Set (ℕ → FiniteHistory S A)) : ℝ :=
  sInf {r : ℝ | ∃ σ : MDPScheduler M, 0 < M.mdpEventProb σ s F ∧ r = M.mdpCondProb σ s E F}

/-- Definitional characterization of `EnabledFiniteMDP.minCondProb`. -/
theorem minCondProb_def (M : EnabledFiniteMDP S A) (s : S) (E F : Set (ℕ → FiniteHistory S A)) :
    M.minCondProb s E F =
      sInf {r : ℝ | ∃ σ : MDPScheduler M, 0 < M.mdpEventProb σ s F ∧
        r = M.mdpCondProb σ s E F} := by
  rfl

/-! ### Basic probability algebra -/

/-- Every event probability is nonnegative. -/
theorem mdpEventProb_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E : Set (ℕ → FiniteHistory S A)) : 0 ≤ M.mdpEventProb σ s E := ENNReal.toReal_nonneg

/-- Every event probability is at most `1`. -/
theorem mdpEventProb_le_one (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E : Set (ℕ → FiniteHistory S A)) : M.mdpEventProb σ s E ≤ 1 := by
  rw [mdpEventProb_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ E)).trans_eq
    measure_univ)).trans_eq ENNReal.toReal_one

/-- The empty event has probability `0`. -/
@[simp] theorem mdpEventProb_empty (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.mdpEventProb σ s ∅ = 0 := by simp [mdpEventProb_def]

/-- The universal event has probability `1`. -/
@[simp] theorem mdpEventProb_univ (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.mdpEventProb σ s Set.univ = 1 := by simp [mdpEventProb_def]

/-- Event probability is monotone with respect to set inclusion. -/
theorem mdpEventProb_mono (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    {E₁ E₂ : Set (ℕ → FiniteHistory S A)} (h : E₁ ⊆ E₂) :
    M.mdpEventProb σ s E₁ ≤ M.mdpEventProb σ s E₂ :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

/-- Complement rule for measurable events. -/
theorem mdpEventProb_compl (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    {E : Set (ℕ → FiniteHistory S A)} (hE : MeasurableSet E) :
    M.mdpEventProb σ s Eᶜ = 1 - M.mdpEventProb σ s E := by
  rw [mdpEventProb_def, mdpEventProb_def, prob_compl_eq_one_sub hE,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Finite additivity of `mdpEventProb` on disjoint events. -/
theorem mdpEventProb_union_disjoint (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    {E₁ E₂ : Set (ℕ → FiniteHistory S A)} (hd : Disjoint E₁ E₂) (hE₂ : MeasurableSet E₂) :
    M.mdpEventProb σ s (E₁ ∪ E₂) = M.mdpEventProb σ s E₁ + M.mdpEventProb σ s E₂ := by
  rw [mdpEventProb_def, mdpEventProb_def, mdpEventProb_def, measure_union hd hE₂,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- Finite additivity of `mdpEventProb` over a `Finset`-indexed family of pairwise disjoint
measurable events. -/
theorem mdpEventProb_biUnion_finset (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    {ι : Type*} (I : Finset ι) {E : ι → Set (ℕ → FiniteHistory S A)}
    (hd : (I : Set ι).PairwiseDisjoint E) (hm : ∀ i ∈ I, MeasurableSet (E i)) :
    M.mdpEventProb σ s (⋃ i ∈ I, E i) = ∑ i ∈ I, M.mdpEventProb σ s (E i) := by
  simp_rw [mdpEventProb_def]
  rw [measure_biUnion_finset hd hm, ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]

/-- Every scheduler's event probability is bounded above by `maxProb`. -/
theorem mdpEventProb_le_maxProb (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E : Set (ℕ → FiniteHistory S A)) : M.mdpEventProb σ s E ≤ M.maxProb s E := by
  rw [maxProb_def]; refine le_csSup ⟨1, ?_⟩ ⟨σ, rfl⟩
  rintro r ⟨σ', rfl⟩; exact M.mdpEventProb_le_one σ' s E

/-- Every scheduler's event probability is bounded below by `minProb`. -/
theorem minProb_le_mdpEventProb (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E : Set (ℕ → FiniteHistory S A)) : M.minProb s E ≤ M.mdpEventProb σ s E := by
  rw [minProb_def]; refine csInf_le ⟨0, ?_⟩ ⟨σ, rfl⟩
  rintro r ⟨σ', rfl⟩; exact M.mdpEventProb_nonneg σ' s E

/-- Conditional probabilities are nonnegative. -/
theorem mdpCondProb_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E F : Set (ℕ → FiniteHistory S A)) : 0 ≤ M.mdpCondProb σ s E F :=
  div_nonneg (M.mdpEventProb_nonneg σ s _) (M.mdpEventProb_nonneg σ s _)

/-- Conditional probabilities are at most `1`. -/
theorem mdpCondProb_le_one (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (E F : Set (ℕ → FiniteHistory S A)) : M.mdpCondProb σ s E F ≤ 1 := by
  rw [mdpCondProb_def]
  by_cases hF : M.mdpEventProb σ s F = 0
  · simp [hF]
  · exact (div_le_one (lt_of_le_of_ne (M.mdpEventProb_nonneg σ s F) (Ne.symm hF))).mpr
      (M.mdpEventProb_mono σ s Set.inter_subset_right)

/-! ### Almost-sure trajectory invariants and cylinder-event probability bridge -/

private def ValidStep (M : EnabledFiniteMDP S A) (h h' : FiniteHistory S A) : Prop :=
  (M.IsMDPTerminal h.histLast ∧ h' = h) ∨
    ∃ a t, ¬ M.IsMDPTerminal h.histLast ∧ h' = h.histSnoc a t ∧ 0 < M.trans h.histLast a t

private def ValidTraj (M : EnabledFiniteMDP S A) (s : S) (ω : ℕ → FiniteHistory S A) : Prop :=
  ω 0 = FiniteHistory.histSingleton s ∧ ∀ n : ℕ, M.ValidStep (ω n) (ω (n + 1))

private theorem measurableSet_validTraj (M : EnabledFiniteMDP S A) (s : S) :
    MeasurableSet {ω : ℕ → FiniteHistory S A | M.ValidTraj s ω} := by
  have hEq : {ω : ℕ → FiniteHistory S A | M.ValidTraj s ω} =
      ((fun ω : ℕ → FiniteHistory S A ↦ ω 0) ⁻¹' {FiniteHistory.histSingleton s}) ∩
        ⋂ n : ℕ, (fun ω : ℕ → FiniteHistory S A ↦ (ω n, ω (n + 1))) ⁻¹'
          {p : FiniteHistory S A × FiniteHistory S A | M.ValidStep p.1 p.2} := by
    ext ω; simp [ValidTraj]
  rw [hEq]
  exact ((measurable_pi_apply 0) MeasurableSet.of_discrete).inter (MeasurableSet.iInter fun n ↦
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) MeasurableSet.of_discrete)

private theorem validTraj_head {M : EnabledFiniteMDP S A} {s : S} {ω : ℕ → FiniteHistory S A}
    (hω : M.ValidTraj s ω) (n : ℕ) : (ω n).head = s := by
  induction n with
  | zero => rw [hω.1, FiniteHistory.head_histSingleton]
  | succ n ih =>
    rcases hω.2 n with ⟨_, heq⟩ | ⟨a, t, _, heq, _⟩
    · rw [heq, ih]
    · rw [heq, FiniteHistory.head_histSnoc, ih]

private theorem validTraj_length_le {M : EnabledFiniteMDP S A} {s : S} {ω : ℕ → FiniteHistory S A}
    (hω : M.ValidTraj s ω) (n : ℕ) : (ω n).histLength ≤ n := by
  induction n with
  | zero => rw [hω.1, FiniteHistory.histLength_histSingleton]
  | succ n ih =>
    rcases hω.2 n with ⟨_, heq⟩ | ⟨a, t, _, heq, _⟩
    · rw [heq]; omega
    · rw [heq, FiniteHistory.histLength_histSnoc]; omega

private theorem validTraj_stutter {M : EnabledFiniteMDP S A} {s : S} {ω : ℕ → FiniteHistory S A}
    (hω : M.ValidTraj s ω) {n m : ℕ} (ht : M.IsMDPTerminal (ω n).histLast) (hnm : n ≤ m) :
    ω m = ω n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    have htm : M.IsMDPTerminal (ω m).histLast := by rw [ih]; exact ht
    rcases hω.2 m with ⟨_, heq⟩ | ⟨_, _, hnt, _, _⟩
    · rw [heq, ih]
    · exact absurd htm hnt

private theorem validTraj_take_of_length_eq {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : M.ValidTraj s ω) :
    ∀ {n k : ℕ}, (ω n).histLength = n → k ≤ n → ω k = (ω n).histTake k
  | 0, k, _, hk => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [FiniteHistory.histTake_zero, hω.1, FiniteHistory.head_histSingleton]
  | n + 1, k, hlen, hk => by
    rcases hω.2 n with ⟨_, heq⟩ | ⟨a, t, _, heq, _⟩
    · have hle : (ω n).histLength ≤ n := validTraj_length_le hω n; rw [heq] at hlen; omega
    · have hlen_n : (ω n).histLength = n := by
        rw [heq, FiniteHistory.histLength_histSnoc] at hlen; omega
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · conv_rhs => arg 2; rw [← hlen]
        exact (FiniteHistory.histTake_histLength (ω (n + 1))).symm
      · rw [heq, FiniteHistory.histTake_histSnoc_of_le _ _ _ (by omega)]
        exact validTraj_take_of_length_eq hω hlen_n (Nat.lt_succ_iff.mp hlt)

private theorem validTraj_length_eq_of_not_isTerminal {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : M.ValidTraj s ω) {n : ℕ}
    (hnt : ¬ M.IsMDPTerminal (ω n).histLast) : (ω n).histLength = n := by
  induction n with
  | zero => rw [hω.1, FiniteHistory.histLength_histSingleton]
  | succ n ih =>
    rcases hω.2 n with ⟨ht, heq⟩ | ⟨a, t, hntn, heq, _⟩
    · rw [heq] at hnt; exact absurd ht hnt
    · rw [heq, FiniteHistory.histLength_histSnoc, ih hntn]

/-- Almost every trajectory under `M.mdpPathMeasure σ s` starts at `FiniteHistory.histSingleton s`
and
at every step either stutters at a terminal state or extends by a positive-probability transition
step `(a, t)`. -/
theorem pathMeasure_ae_prefix_chain (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    ∀ᵐ ω ∂(M.mdpPathMeasure σ s),
      ω 0 = FiniteHistory.histSingleton s ∧
        ∀ n : ℕ,
          (M.IsMDPTerminal (ω n).histLast ∧ ω (n + 1) = ω n) ∨
            ∃ a t, ¬ M.IsMDPTerminal (ω n).histLast ∧ ω (n + 1) = (ω n).histSnoc a t ∧
              0 < M.trans (ω n).histLast a t := by
  have h0 : ∀ᵐ ω ∂(M.mdpPathMeasure σ s), ω 0 = FiniteHistory.histSingleton s := by
    rw [mdpPathMeasure_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := M.historyKernel σ)
      (FiniteHistory.histSingleton s)
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂(M.mdpPathMeasure σ s), M.ValidStep (ω n) (ω (n + 1)) := by
    intro n; rw [ae_iff]
    let Bad : Set (FiniteHistory S A × FiniteHistory S A) := {p | ¬ M.ValidStep p.1 p.2}
    have hBad : MeasurableSet Bad := MeasurableSet.of_discrete
    have hpair : Measurable (fun ω : ℕ → FiniteHistory S A ↦ (ω n, ω (n + 1))) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
    have hpre : {ω : ℕ → FiniteHistory S A | ¬ M.ValidStep (ω n) (ω (n + 1))} =
        (fun ω ↦ (ω n, ω (n + 1))) ⁻¹' Bad := rfl
    rw [hpre, ← Measure.map_apply hpair hBad, mdpPathMeasure_def,
      TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hBad]
    refine (lintegral_eq_zero_iff (Measurable.of_discrete)).mpr ?_
    refine Filter.Eventually.of_forall fun h ↦ ?_
    change M.historyKernel σ h (Prod.mk h ⁻¹' Bad) = 0
    rw [M.historyKernel_apply σ h, PMF.toMeasure_apply (hs := MeasurableSet.of_discrete)]
    refine tsum_eq_zero_iff.mpr fun h' ↦ ?_
    by_cases hmem : h' ∈ Prod.mk h ⁻¹' Bad
    · rw [Set.indicator_of_mem hmem]
      have hnv : ¬ M.ValidStep h h' := hmem
      by_cases ht : M.IsMDPTerminal h.histLast
      · rw [M.mdpStepPMF_of_isMDPTerminal σ ht, PMF.pure_apply]
        by_cases heq : h' = h
        · exact absurd (Or.inl ⟨ht, heq⟩) hnv
        · simp [heq]
      · by_cases hsnoc : ∃ a t, h' = h.histSnoc a t
        · rcases hsnoc with ⟨a, t, rfl⟩; rw [mdpStepPMF_apply_histSnoc]
          have hle : M.trans h.histLast a t ≤ 0 := by
            by_contra hlt; exact hnv (Or.inr ⟨a, t, ht, rfl, not_le.mp hlt⟩)
          rw [le_antisymm hle (M.trans_nonneg h.histLast a t), ENNReal.ofReal_zero, mul_zero]
        · push Not at hsnoc; exact M.mdpStepPMF_apply_eq_zero_of_not_histSnoc σ ht hsnoc
    · exact Set.indicator_of_notMem hmem _
  exact h0.and (ae_all_iff.mpr hstep)

/-- Almost every trajectory under `M.mdpPathMeasure σ s` remains constant once it reaches a terminal
state. -/
theorem pathMeasure_ae_terminal_stutter (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    ∀ᵐ ω ∂(M.mdpPathMeasure σ s),
      ∀ n m : ℕ, M.IsMDPTerminal (ω n).histLast → n ≤ m → ω m = ω n := by
  filter_upwards [M.pathMeasure_ae_prefix_chain σ s] with ω hω n m ht hnm
  exact validTraj_stutter hω ht hnm

private theorem prod_historyKernel_take_eq_ofReal_pathProb (M : EnabledFiniteMDP S A)
    (σ : MDPScheduler M) (h : FiniteHistory S A) :
    (∏ i : Fin h.histLength, M.historyKernel σ (h.histTake i.1) {h.histTake (i.1 + 1)}) =
      ENNReal.ofReal (M.pathProb σ h) := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s => simp
  | hsnoc h a t ih =>
    rw [FiniteHistory.histLength_histSnoc, Fin.prod_univ_castSucc]
    have hpref : (∏ i : Fin h.histLength, M.historyKernel σ ((h.histSnoc a t).histTake i.castSucc.1)
          {(h.histSnoc a t).histTake (i.castSucc.1 + 1)}) =
        ∏ i : Fin h.histLength, M.historyKernel σ (h.histTake i.1) {h.histTake (i.1 + 1)} := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change M.historyKernel σ ((h.histSnoc a t).histTake i.1) {(h.histSnoc a t).histTake (i.1 +
        1)} =
        M.historyKernel σ (h.histTake i.1) {h.histTake (i.1 + 1)}
      rw [FiniteHistory.histTake_histSnoc_of_le h a t (Nat.le_of_lt i.2),
        FiniteHistory.histTake_histSnoc_of_le h a t i.2]
    have hlast : M.historyKernel σ ((h.histSnoc a t).histTake (Fin.last h.histLength).1)
          {(h.histSnoc a t).histTake ((Fin.last h.histLength).1 + 1)} =
        σ.choose h a * ENNReal.ofReal (M.trans h.histLast a t) := by
      change M.historyKernel σ ((h.histSnoc a t).histTake h.histLength)
        {(h.histSnoc a t).histTake (h.histLength + 1)} =
        σ.choose h a * ENNReal.ofReal (M.trans h.histLast a t)
      rw [FiniteHistory.histTake_histSnoc_of_le h a t le_rfl, FiniteHistory.histTake_histLength,
        ← FiniteHistory.histLength_histSnoc h a t, FiniteHistory.histTake_histLength,
        historyKernel_apply_singleton, mdpStepPMF_apply_histSnoc]
    have hneTop : σ.choose h a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    rw [hpref, ih, hlast, pathProb_snoc,
      ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg σ h) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (M.pathProb_nonneg σ h), ENNReal.ofReal_toReal hneTop, mul_assoc]

/-- The path measure of the cylinder event determined by finite history `h` equals
`ENNReal.ofReal (M.pathProb σ h)`. -/
theorem mdpPathMeasure_mdpCylinderEvent (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (h : FiniteHistory S A) :
    M.mdpPathMeasure σ h.head (mdpCylinderEvent h) = ENNReal.ofReal (M.pathProb σ h) := by
  let w : Fin (h.histLength + 1) → FiniteHistory S A := fun i ↦ h.histTake i.1
  have hae : (mdpCylinderEvent h : Set (ℕ → FiniteHistory S A)) =ᵐ[M.mdpPathMeasure σ h.head]
      (fun ω : ℕ → FiniteHistory S A ↦ fun i : Fin (h.histLength + 1) ↦ ω i.1) ⁻¹' {w} := by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ h.head] with ω hω
    change (ω h.histLength = h) ↔ ((fun i : Fin (h.histLength + 1) ↦ ω i.1) = w)
    constructor
    · intro heq; funext i
      have hlen : (ω h.histLength).histLength = h.histLength := by rw [heq]
      rw [validTraj_take_of_length_eq hω hlen (Nat.le_of_lt_succ i.2), heq]
    · intro hfun; simpa [w] using congrFun hfun (Fin.last h.histLength)
  have hmap : Measurable (fun ω : ℕ → FiniteHistory S A ↦ fun i : Fin (h.histLength + 1) ↦ ω i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [measure_congr hae, ← Measure.map_apply hmap (MeasurableSet.of_discrete (s := {w})),
    mdpPathMeasure_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  have hw0 : w 0 = FiniteHistory.histSingleton h.head := by simp [w]
  rw [hw0, Measure.dirac_apply_of_mem (Set.mem_singleton _), one_mul]
  simpa [w] using M.prod_historyKernel_take_eq_ofReal_pathProb σ h

/-- The real-valued probability of the cylinder event determined by `h` equals `M.pathProb σ h`. -/
theorem mdpEventProb_mdpCylinderEvent (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (h : FiniteHistory S A) : M.mdpEventProb σ h.head (mdpCylinderEvent h) = M.pathProb σ h := by
  rw [mdpEventProb_def, mdpPathMeasure_mdpCylinderEvent,
    ENNReal.toReal_ofReal (M.pathProb_nonneg σ h)]

/-- If `h.head ≠ s`, then the cylinder event of `h` has probability zero starting from `s`. -/
theorem mdpPathMeasure_mdpCylinderEvent_of_head_ne (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {s : S} {h : FiniteHistory S A} (hne : h.head ≠ s) :
    M.mdpPathMeasure σ s (mdpCylinderEvent h) = 0 := by
  have hae : (mdpCylinderEvent h : Set (ℕ → FiniteHistory S A)) =ᵐ[M.mdpPathMeasure σ s]
      (∅ : Set _) := by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ s] with ω hω
    change (ω h.histLength = h) ↔ False
    simp only [iff_false]
    intro heq
    have hhead := validTraj_head hω h.histLength
    rw [heq] at hhead; exact hne hhead
  rw [measure_congr hae, measure_empty]

omit [Fintype S] [Fintype A] in
private theorem ofFn_injective (s : S) (n : ℕ) :
    Function.Injective (fun f : Fin n → A × S ↦ (⟨s, List.ofFn f⟩ : FiniteHistory S A)) :=
  fun _ _ hfg ↦ List.ofFn_injective (congrArg FiniteHistory.steps hfg)

private theorem pathMeasure_fresh_pred (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (n : ℕ) (P : FiniteHistory S A → Prop) [DecidablePred P] :
    M.mdpPathMeasure σ s {ω | (ω n).histLength = n ∧ P (ω n)} =
      ∑ f : Fin n → A × S,
        if P ⟨s, List.ofFn f⟩ then ENNReal.ofReal (M.pathProb σ ⟨s, List.ofFn f⟩) else 0 := by
  let I : Finset (Fin n → A × S) := Finset.univ.filter fun f ↦ P ⟨s, List.ofFn f⟩
  have hae : ({ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ P (ω n)} : Set _) =ᵐ[
      M.mdpPathMeasure σ s] ⋃ f ∈ I, mdpCylinderEvent (⟨s, List.ofFn f⟩ : FiniteHistory S A) := by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ s] with ω hω
    constructor
    · rintro ⟨hlen, hP⟩
      have hhead : (ω n).head = s := validTraj_head hω n
      have hstepslen : (ω n).steps.length = n := by simpa [FiniteHistory.histLength_def] using hlen
      let f : Fin n → A × S := fun i ↦ (ω n).steps[i.1]'(by omega)
      have hEq : (⟨s, List.ofFn f⟩ : FiniteHistory S A) = ω n := by
        refine FiniteHistory.ext hhead.symm (List.ext_getElem (by simp [hstepslen]) ?_)
        intro i _ _; simp [f]
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ f, by rwa [hEq]⟩) ?_
      have hlenf : (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLength = n := by
        simp [FiniteHistory.histLength_def]
      rw [mem_mdpCylinderEvent_iff, hlenf, hEq]
    · intro hmem; rcases Set.mem_iUnion₂.mp hmem with ⟨f, hf, hcyl⟩
      have hlenf : (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLength = n := by
        simp [FiniteHistory.histLength_def]
      rw [mem_mdpCylinderEvent_iff, hlenf] at hcyl; rw [hcyl]
      exact ⟨hlenf, (Finset.mem_filter.mp hf).2⟩
  have hdisj : (I : Set (Fin n → A × S)).PairwiseDisjoint
      (fun f ↦ mdpCylinderEvent (⟨s, List.ofFn f⟩ : FiniteHistory S A)) := by
    intro f₁ _ f₂ _ hne
    change Disjoint (mdpCylinderEvent (⟨s, List.ofFn f₁⟩ : FiniteHistory S A))
      (mdpCylinderEvent (⟨s, List.ofFn f₂⟩ : FiniteHistory S A))
    rw [Set.disjoint_left]; intro ω h1 h2
    have hlen1 : (⟨s, List.ofFn f₁⟩ : FiniteHistory S A).histLength = n := by
      simp [FiniteHistory.histLength_def]
    have hlen2 : (⟨s, List.ofFn f₂⟩ : FiniteHistory S A).histLength = n := by
      simp [FiniteHistory.histLength_def]
    rw [mem_mdpCylinderEvent_iff, hlen1] at h1; rw [mem_mdpCylinderEvent_iff, hlen2] at h2
    exact hne (ofFn_injective s n (h1.symm.trans h2))
  rw [measure_congr hae, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_mdpCylinderEvent _)]
  have hterm : ∀ f ∈ I,
      M.mdpPathMeasure σ s (mdpCylinderEvent (⟨s, List.ofFn f⟩ : FiniteHistory S A)) =
        ENNReal.ofReal (M.pathProb σ ⟨s, List.ofFn f⟩) := fun f _ ↦
    M.mdpPathMeasure_mdpCylinderEvent σ ⟨s, List.ofFn f⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter]

/-- At any step `n`, the probability of being in a non-terminal state equals the sum of
finite-path probabilities over all length-`n` histories starting at `s` whose final state is
non-terminal. -/
theorem pathMeasure_nonTerminal_at_step (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (n : ℕ) [DecidablePred (fun h : FiniteHistory S A ↦ ¬ M.IsMDPTerminal h.histLast)] :
    M.mdpPathMeasure σ s {ω | ¬ M.IsMDPTerminal (ω n).histLast} =
      ∑ f : Fin n → A × S,
        if ¬ M.IsMDPTerminal (⟨s, List.ofFn f⟩ : FiniteHistory S A).histLast
        then ENNReal.ofReal (M.pathProb σ ⟨s, List.ofFn f⟩) else 0 := by
  have hae : ({ω : ℕ → FiniteHistory S A | ¬ M.IsMDPTerminal (ω n).histLast} : Set _) =ᵐ[
      M.mdpPathMeasure σ s] {ω | (ω n).histLength = n ∧ ¬ M.IsMDPTerminal (ω n).histLast} := by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ s] with ω hω
    exact ⟨fun hnt ↦ ⟨validTraj_length_eq_of_not_isTerminal hω hnt, hnt⟩, And.right⟩
  rw [measure_congr hae]
  exact M.pathMeasure_fresh_pred σ s n (fun h ↦ ¬ M.IsMDPTerminal h.histLast)

/-! ### Expected visit frequencies and flow-balance identities -/

/-- The expected number of fresh visits to state `s` from the initial state under scheduler `σ`,
valued in `ℝ≥0∞`. -/
def expectedFreqState (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) : ℝ≥0∞ :=
  ∫⁻ ω, visitCountState s ω ∂(M.mdpPathMeasure σ M.init)

/-- Definitional characterization of `EnabledFiniteMDP.expectedFreqState`. -/
theorem expectedFreqState_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.expectedFreqState σ s = ∫⁻ ω, visitCountState s ω ∂(M.mdpPathMeasure σ M.init) := by rfl

/-- The expected number of fresh visits to state-action pair `(s, a)` from the initial state
under scheduler `σ`, valued in `ℝ≥0∞`. -/
def expectedFreqSA (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (a : A) : ℝ≥0∞ :=
  ∫⁻ ω, visitCountSA s a ω ∂(M.mdpPathMeasure σ M.init)

/-- Definitional characterization of `EnabledFiniteMDP.expectedFreqSA`. -/
theorem expectedFreqSA_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (a : A) :
    M.expectedFreqSA σ s a = ∫⁻ ω, visitCountSA s a ω ∂(M.mdpPathMeasure σ M.init) := by rfl

/-- The total expected number of fresh visits to states in `T` from the initial state under `σ`. -/
def expectedFreqSet (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (T : Set S) : ℝ≥0∞ :=
  ∑ s : S, T.indicator (M.expectedFreqState σ) s

/-- Definitional characterization of `EnabledFiniteMDP.expectedFreqSet`. -/
theorem expectedFreqSet_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (T : Set S) :
    M.expectedFreqSet σ T = ∑ s : S, T.indicator (M.expectedFreqState σ) s := by rfl

/-- Express `expectedFreqSet` as a filtered finite sum. -/
theorem expectedFreqSet_eq_sum_filter (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (T : Set S)
    [DecidablePred (· ∈ T)] :
    M.expectedFreqSet σ T = ∑ s ∈ Finset.univ.filter (· ∈ T), M.expectedFreqState σ s := by
  rw [expectedFreqSet_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ ↦ by by_cases hs : s ∈ T <;> simp [hs]

/-- The expected visit frequency of the empty state set is `0`. -/
@[simp] theorem expectedFreqSet_empty (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) :
    M.expectedFreqSet σ ∅ = 0 := by simp [expectedFreqSet_def]

/-- The expected visit frequency of a singleton `{s}` equals `M.expectedFreqState σ s`. -/
@[simp] theorem expectedFreqSet_singleton (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.expectedFreqSet σ {s} = M.expectedFreqState σ s := by
  classical
  rw [expectedFreqSet_eq_sum_filter,
    show Finset.univ.filter (· ∈ ({s} : Set S)) = {s} from by ext u; simp, Finset.sum_singleton]

/-- The expected visit frequency of `Set.univ` is the sum over all states. -/
@[simp] theorem expectedFreqSet_univ (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) :
    M.expectedFreqSet σ Set.univ = ∑ s : S, M.expectedFreqState σ s := by
  simp [expectedFreqSet_def]

/-- Step-wise series expansion of `expectedFreqState`. -/
theorem expectedFreqState_eq_tsum_step (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.expectedFreqState σ s =
      ∑' n : ℕ, M.mdpPathMeasure σ M.init {ω | (ω n).histLength = n ∧ (ω n).histLast = s} := by
  rw [expectedFreqState_def, show (fun ω : ℕ → FiniteHistory S A ↦ visitCountState s ω) =
      fun ω ↦ ∑' n : ℕ,
        {ω' : ℕ → FiniteHistory S A | (ω' n).histLength = n ∧ (ω' n).histLast = s}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω from funext fun ω ↦ visitCountState_def s ω,
    lintegral_tsum fun n ↦
      (measurable_const.indicator (measurableSet_freshVisitState s n)).aemeasurable]
  exact tsum_congr fun n ↦ lintegral_indicator_one (measurableSet_freshVisitState s n)

private def histEquivSigma (s₀ s : S) :
    (Σ n : ℕ, {f : Fin n → A × S // (⟨s₀, List.ofFn f⟩ : FiniteHistory S A).histLast = s}) ≃
      {h : FiniteHistory S A // h.head = s₀ ∧ h.histLast = s} where
  toFun p := ⟨⟨s₀, List.ofFn p.2.1⟩, rfl, p.2.2⟩
  invFun h :=
    ⟨h.1.steps.length,
      ⟨fun i ↦ h.1.steps[i.1], by
        have hEq : (⟨s₀, List.ofFn (fun i : Fin h.1.steps.length ↦ h.1.steps[i.1])⟩ :
            FiniteHistory S A) = h.1 := by
          refine FiniteHistory.ext h.2.1.symm (List.ext_getElem (by simp) ?_)
          intro i _ _; simp
        rw [hEq]; exact h.2.2⟩⟩
  left_inv := fun ⟨n, ⟨f, hf⟩⟩ ↦ by
    have hlen : (List.ofFn f).length = n := List.length_ofFn
    refine Sigma.ext hlen ?_
    let P : ∀ k, (Fin k → A × S) → Prop :=
      fun _ g ↦ (⟨s₀, List.ofFn g⟩ : FiniteHistory S A).histLast = s
    have hsub : ∀ {k : ℕ} (hk : k = n) (g : Fin k → A × S) (hg : P k g),
        g ≍ f → (⟨g, hg⟩ : {f' // P k f'}) ≍ (⟨f, hf⟩ : {f' // P n f'}) := by
      intro k hk g hg hfg; subst hk; exact heq_of_eq (Subtype.ext (eq_of_heq hfg))
    exact hsub hlen _ _ ((Fin.heq_fun_iff hlen).mpr fun i ↦ by simp)
  right_inv := fun ⟨h, hh1, hh2⟩ ↦ by
    refine Subtype.ext (FiniteHistory.ext hh1.symm (List.ext_getElem (by simp) ?_))
    intro i _ _; simp

/-- Exact series expansion of `expectedFreqState` over all finite histories starting at `M.init`
and ending at `s`. -/
theorem expectedFreqState_eq_tsum_pathProb (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.expectedFreqState σ s =
      ∑' h : {h : FiniteHistory S A // h.head = M.init ∧ h.histLast = s},
        ENNReal.ofReal (M.pathProb σ h.1) := by
  classical
  rw [expectedFreqState_eq_tsum_step, ← Equiv.tsum_eq (histEquivSigma (A := A) M.init s),
    tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  rw [M.pathMeasure_fresh_pred σ M.init n (fun h ↦ h.histLast = s)]
  change (∑ f : Fin n → A × S,
      if (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s
      then ENNReal.ofReal (M.pathProb σ ⟨M.init, List.ofFn f⟩) else 0) =
    ∑' f : {f : Fin n → A × S // (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s},
      ENNReal.ofReal (M.pathProb σ ⟨M.init, List.ofFn f.1⟩)
  rw [tsum_fintype, ← Finset.sum_subtype (Finset.univ.filter fun f : Fin n → A × S ↦
      (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s)
    (fun f ↦ by simp) (fun f ↦ ENNReal.ofReal (M.pathProb σ ⟨M.init, List.ofFn f⟩)),
    Finset.sum_filter]

/-- Step-wise series expansion of `expectedFreqSA`. -/
theorem expectedFreqSA_eq_tsum_step (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (a : A)
    :
    M.expectedFreqSA σ s a =
      ∑' n : ℕ, M.mdpPathMeasure σ M.init
        {ω | (ω n).histLength = n ∧ (ω n).histLast = s ∧
          (ω (n + 1)).steps[n]?.map Prod.fst = some a} := by
  rw [expectedFreqSA_def, show (fun ω : ℕ → FiniteHistory S A ↦ visitCountSA s a ω) =
      fun ω ↦ ∑' n : ℕ,
        {ω' : ℕ → FiniteHistory S A | (ω' n).histLength = n ∧ (ω' n).histLast = s ∧
          (ω' (n + 1)).steps[n]?.map Prod.fst = some a}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω from
      funext fun ω ↦ visitCountSA_def s a ω,
    lintegral_tsum fun n ↦
      (measurable_const.indicator (measurableSet_freshVisitSA s a n)).aemeasurable]
  exact tsum_congr fun n ↦ lintegral_indicator_one (measurableSet_freshVisitSA s a n)

/-- Every terminal state has zero expected state-action visit frequency for every action. -/
theorem expectedFreqSA_of_isTerminal (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {s : S} (ht : M.IsMDPTerminal s) (a : A) : M.expectedFreqSA σ s a = 0 := by
  rw [expectedFreqSA_eq_tsum_step]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  have hae : ({ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ (ω n).histLast = s ∧
        (ω (n + 1)).steps[n]?.map Prod.fst = some a} : Set _) =ᵐ[M.mdpPathMeasure σ M.init]
      (∅ : Set _) := by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ M.init] with ω hω
    simp only [Set.mem_empty_iff_false, iff_false, not_and]
    intro hlen hlast hact
    have hstut : ω (n + 1) = ω n := validTraj_stutter hω (by rwa [hlast]) (Nat.le_succ n)
    have hnone : (ω n).steps[n]? = none := by
      rw [List.getElem?_eq_none_iff]; simpa [FiniteHistory.histLength_def] using le_of_eq hlen
    rw [hstut, hnone] at hact; simp at hact
  rw [measure_congr hae, measure_empty]

private theorem sum_ofReal_pathProb_snoc_state (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {h : FiniteHistory S A} (hnt : ¬ M.IsMDPTerminal h.histLast) (a : A) :
    ∑ t : S, ENNReal.ofReal (M.pathProb σ (h.histSnoc a t)) =
      ENNReal.ofReal (M.pathProb σ h) * σ.choose h a := by
  have hneTop : σ.choose h a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hterm : ∀ t : S,
      ENNReal.ofReal (M.pathProb σ (h.histSnoc a t)) =
        ENNReal.ofReal (M.pathProb σ h) * σ.choose h a * ENNReal.ofReal (M.trans h.histLast a t)
          := by
    intro t
    rw [pathProb_snoc,
      ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg σ h) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (M.pathProb_nonneg σ h), ENNReal.ofReal_toReal hneTop]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ M.trans_nonneg h.histLast a t)]
  by_cases ha : a ∈ M.enabled h.histLast
  · rw [(M.mem_enabled_iff).mp ha, ENNReal.ofReal_one, mul_one]
  · rw [choose_eq_zero_of_notMem_enabled M σ hnt ha, mul_zero, zero_mul]

/-- Exact series expansion of `expectedFreqSA` at a non-terminal state `s`. -/
theorem expectedFreqSA_eq_tsum_pathProb (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {s : S} (hnt : ¬ M.IsMDPTerminal s) (a : A) :
    M.expectedFreqSA σ s a =
      ∑' h : {h : FiniteHistory S A // h.head = M.init ∧ h.histLast = s},
        ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a := by
  classical
  rw [expectedFreqSA_eq_tsum_step, ← Equiv.tsum_eq (histEquivSigma (A := A) M.init s),
    tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  let I : Finset ((Fin n → A × S) × S) :=
    Finset.univ.filter fun p ↦ (⟨M.init, List.ofFn p.1⟩ : FiniteHistory S A).histLast = s
  have hae : ({ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ (ω n).histLast = s ∧
        (ω (n + 1)).steps[n]?.map Prod.fst = some a} : Set _) =ᵐ[M.mdpPathMeasure σ M.init]
      ⋃ p ∈ I, mdpCylinderEvent ((⟨M.init, List.ofFn p.1⟩ : FiniteHistory S A).histSnoc a p.2) := by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ M.init] with ω hω
    constructor
    · rintro ⟨hlen, hlast, hact⟩
      have hhead : (ω n).head = M.init := validTraj_head hω n
      have hstepslen : (ω n).steps.length = n := by simpa [FiniteHistory.histLength_def] using hlen
      let f : Fin n → A × S := fun i ↦ (ω n).steps[i.1]'(by omega)
      have hEq : (⟨M.init, List.ofFn f⟩ : FiniteHistory S A) = ω n := by
        refine FiniteHistory.ext hhead.symm (List.ext_getElem (by simp [hstepslen]) ?_)
        intro i _ _; simp [f]
      rcases hω.2 n with ⟨ht, _⟩ | ⟨a', t, _, hsnoc, _⟩
      · rw [hlast] at ht; exact absurd ht hnt
      · have haeq : a' = a := by
          rw [hsnoc, FiniteHistory.steps_histSnoc, List.getElem?_append_right (by omega)] at hact
          simp only [hstepslen, tsub_self, List.length_cons, List.length_nil, zero_add,
            Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero, Option.map_some,
            Option.some.injEq] at hact
          exact hact
        subst haeq
        refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (f, t), by rwa [hEq]⟩) ?_
        rw [mem_mdpCylinderEvent_iff]
        have hlen1 :
            ((⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histSnoc a' t).histLength = n + 1 := by
          simp [FiniteHistory.histLength_def]
        rw [hlen1, hsnoc, hEq]
    · intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨⟨f, t⟩, hp, hcyl⟩
      have hlastf : (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s :=
        (Finset.mem_filter.mp hp).2
      have hlen1 :
          ((⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histSnoc a t).histLength = n + 1 := by
        simp [FiniteHistory.histLength_def]
      rw [mem_mdpCylinderEvent_iff, hlen1] at hcyl
      have htake : ω n = ⟨M.init, List.ofFn f⟩ := by
        have hlen_succ : (ω (n + 1)).histLength = n + 1 := by rw [hcyl, hlen1]
        have htake1 : ω n = (ω (n + 1)).histTake n :=
          validTraj_take_of_length_eq hω hlen_succ (Nat.le_succ n)
        have hlenf : (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLength = n := by
          simp [FiniteHistory.histLength_def]
        have htake_snoc :
            ((⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histSnoc a t).histTake n =
            (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histTake n :=
          FiniteHistory.histTake_histSnoc_of_le _ _ _ hlenf.ge
        have htake_self : (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histTake n =
            ⟨M.init, List.ofFn f⟩ := by
          conv_lhs => arg 2; rw [← hlenf]
          exact FiniteHistory.histTake_histLength _
        rw [htake1, hcyl, htake_snoc, htake_self]
      refine ⟨by rw [htake]; simp [FiniteHistory.histLength_def], by rw [htake]; exact hlastf, ?_⟩
      rw [hcyl, FiniteHistory.steps_histSnoc, List.getElem?_append_right (by simp)]; simp
  have hdisj : (I : Set ((Fin n → A × S) × S)).PairwiseDisjoint
      (fun p ↦ mdpCylinderEvent ((⟨M.init,
        List.ofFn p.1⟩ : FiniteHistory S A).histSnoc a p.2)) := by
    intro p₁ _ p₂ _ hne
    change Disjoint
      (mdpCylinderEvent ((⟨M.init, List.ofFn p₁.1⟩ : FiniteHistory S A).histSnoc a p₁.2))
      (mdpCylinderEvent ((⟨M.init, List.ofFn p₂.1⟩ : FiniteHistory S A).histSnoc a p₂.2))
    rw [Set.disjoint_left]; intro ω h1 h2
    have hlen1 :
        ((⟨M.init, List.ofFn p₁.1⟩ : FiniteHistory S A).histSnoc a p₁.2).histLength = n + 1 := by
      simp [FiniteHistory.histLength_def]
    have hlen2 :
        ((⟨M.init, List.ofFn p₂.1⟩ : FiniteHistory S A).histSnoc a p₂.2).histLength = n + 1 := by
      simp [FiniteHistory.histLength_def]
    rw [mem_mdpCylinderEvent_iff, hlen1] at h1
    rw [mem_mdpCylinderEvent_iff, hlen2] at h2
    have hEq := FiniteHistory.histSnoc_inj.mp (h1.symm.trans h2)
    exact hne (Prod.ext (ofFn_injective M.init n hEq.1) hEq.2.2)
  rw [measure_congr hae, measure_biUnion_finset hdisj (fun p _ ↦ measurableSet_mdpCylinderEvent _)]
  have hterm : ∀ p ∈ I,
      M.mdpPathMeasure σ M.init
          (mdpCylinderEvent ((⟨M.init, List.ofFn p.1⟩ : FiniteHistory S A).histSnoc a p.2)) =
        ENNReal.ofReal
          (M.pathProb σ ((⟨M.init, List.ofFn p.1⟩ : FiniteHistory S A).histSnoc a p.2)) := by
    intro p _
    have hhead : ((⟨M.init, List.ofFn p.1⟩ : FiniteHistory S A).histSnoc a p.2).head = M.init := by
      simp
    simpa [hhead] using M.mdpPathMeasure_mdpCylinderEvent σ
      ((⟨M.init, List.ofFn p.1⟩ : FiniteHistory S A).histSnoc a p.2)
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter, Fintype.sum_prod_type]
  change (∑ f : Fin n → A × S, ∑ t : S,
      if (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s
      then ENNReal.ofReal (M.pathProb σ ((⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histSnoc a t))
      else 0) =
    ∑' f : {f : Fin n → A × S // (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s},
      ENNReal.ofReal (M.pathProb σ ⟨M.init, List.ofFn f.1⟩) * σ.choose ⟨M.init, List.ofFn f.1⟩ a
  rw [tsum_fintype, ← Finset.sum_subtype (Finset.univ.filter fun f : Fin n → A × S ↦
      (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s) (fun f ↦ by simp)
    (fun f ↦ ENNReal.ofReal (M.pathProb σ ⟨M.init, List.ofFn f⟩) *
      σ.choose ⟨M.init, List.ofFn f⟩ a), Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hlast : (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s
  · have hite : (∑ t : S,
        if (⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histLast = s
        then ENNReal.ofReal
          (M.pathProb σ ((⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histSnoc a t))
        else 0) =
        ∑ t : S,
          ENNReal.ofReal
            (M.pathProb σ ((⟨M.init, List.ofFn f⟩ : FiniteHistory S A).histSnoc a t)) :=
      Finset.sum_congr rfl fun t _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hlast hn
    rw [hite, ite_eq_left_iff.mpr (fun hn ↦ absurd hlast hn)]
    exact M.sum_ofReal_pathProb_snoc_state σ (by rwa [hlast]) a
  · rw [ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq hlast), Finset.sum_eq_zero]
    intro t _; exact ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hlast

/-- At any non-terminal state `s`, the expected state visit frequency equals the sum of the
expected state-action visit frequencies over all enabled actions. -/
theorem expectedFreqState_eq_sum_expectedFreqSA_of_not_isTerminal (M : EnabledFiniteMDP S A)
    (σ : MDPScheduler M) {s : S} (hnt : ¬ M.IsMDPTerminal s) :
    M.expectedFreqState σ s = ∑ a ∈ M.enabledFinset s, M.expectedFreqSA σ s a := by
  simp_rw [M.expectedFreqSA_eq_tsum_pathProb σ hnt]
  rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable),
    M.expectedFreqState_eq_tsum_pathProb σ s]
  refine tsum_congr fun h ↦ ?_
  rw [← Finset.mul_sum]
  have hsum : ∑ a ∈ M.enabledFinset s, σ.choose h.1 a = 1 := by
    have hEq : ∑ a ∈ M.enabledFinset s, σ.choose h.1 a = ∑ a : A, σ.choose h.1 a := by
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
      rw [mem_enabledFinset] at ha; rw [← h.2.2] at ha hnt
      exact choose_eq_zero_of_notMem_enabled M σ hnt ha
    rw [hEq, ← tsum_fintype (L := SummationFilter.unconditional A), PMF.tsum_coe]
  rw [hsum, mul_one]

/-- For a terminal state `t`, the expected number of fresh visits to `t` equals the probability
of eventually reaching `t`. -/
theorem expectedFreqState_eq_pathMeasure_eventually_of_isTerminal (M : EnabledFiniteMDP S A)
    (σ : MDPScheduler M) {t : S} (ht : M.IsMDPTerminal t) :
    M.expectedFreqState σ t = M.mdpPathMeasure σ M.init (eventuallyEvent {t}) := by
  rw [expectedFreqState_eq_tsum_step]
  let V : Set (ℕ → FiniteHistory S A) := {ω | M.ValidTraj M.init ω}
  have hVm : MeasurableSet V := M.measurableSet_validTraj M.init
  have hVae : ∀ᵐ ω ∂(M.mdpPathMeasure σ M.init), ω ∈ V := M.pathMeasure_ae_prefix_chain σ M.init
  have hstep : ∀ n : ℕ,
      M.mdpPathMeasure σ M.init {ω | (ω n).histLength = n ∧ (ω n).histLast = t} =
        M.mdpPathMeasure σ M.init ({ω | (ω n).histLength = n ∧ (ω n).histLast = t} ∩ V) := fun n ↦
    measure_congr (by filter_upwards [hVae] with ω hω; exact ⟨fun h ↦ ⟨h, hω⟩, And.left⟩)
  simp_rw [hstep]
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ (ω n).histLast = t} ∩ V) := by
    intro m n hne
    change Disjoint
      ({ω : ℕ → FiniteHistory S A | (ω m).histLength = m ∧ (ω m).histLast = t} ∩ V)
      ({ω : ℕ → FiniteHistory S A | (ω n).histLength = n ∧ (ω n).histLast = t} ∩ V)
    rw [Set.disjoint_left]; rintro ω ⟨⟨hm, hml⟩, hω⟩ ⟨⟨hn, hnl⟩, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstut : ω n = ω m := validTraj_stutter hω (by rwa [hml]) (Nat.le_of_lt hlt)
      rw [hstut] at hn; omega
    · have hstut : ω m = ω n := validTraj_stutter hω (by rwa [hnl]) (Nat.le_of_lt hgt)
      rw [hstut] at hm; omega
  rw [← measure_iUnion hdisj fun n ↦ (measurableSet_freshVisitState t n).inter hVm]
  refine measure_congr ?_
  filter_upwards [hVae] with ω hω
  constructor
  · intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨n, ⟨_, hlast⟩, _⟩
    exact (mem_eventuallyEvent_iff).mpr ⟨n, hlast⟩
  · intro hmem
    have hex : ∃ j : ℕ, (ω j).histLast = t := by
      rcases (mem_eventuallyEvent_iff).mp hmem with ⟨j, hj⟩; exact ⟨j, hj⟩
    classical
    let k : ℕ := Nat.find hex
    have hk : (ω k).histLast = t := Nat.find_spec hex
    have hmin : ∀ i < k, (ω i).histLast ≠ t := fun i hi ↦ Nat.find_min hex hi
    have hlen : (ω k).histLength = k := by
      have haux : ∀ m ≤ k, (ω m).histLength = m := by
        intro m; induction m with
        | zero => intro _; rw [hω.1, FiniteHistory.histLength_histSingleton]
        | succ m ih =>
          intro hm; rcases hω.2 m with ⟨htm, _⟩ | ⟨_, _, _, hsnoc, _⟩
          · have hstut : ω k = ω m := validTraj_stutter hω htm (Nat.le_of_lt hm)
            have hlastm : (ω m).histLast = t := by rw [← hstut]; exact hk
            exact absurd hlastm (hmin m hm)
          · rw [hsnoc, FiniteHistory.histLength_histSnoc, ih (Nat.le_of_lt hm)]
      exact haux k le_rfl
    exact Set.mem_iUnion.mpr ⟨k, ⟨hlen, hk⟩, hω⟩

private theorem tsum_ofReal_pathProb_snoc_eq_expectedFreqSA_mul (M : EnabledFiniteMDP S A)
    (σ : MDPScheduler M) (u s : S) (a : A) :
    (∑' h : {h : FiniteHistory S A // h.head = M.init ∧ h.histLast = u},
        ENNReal.ofReal (M.pathProb σ (h.1.histSnoc a s))) =
      M.expectedFreqSA σ u a * ENNReal.ofReal (M.trans u a s) := by
  by_cases ht : M.IsMDPTerminal u
  · rw [M.trans_eq_zero_of_isMDPTerminal ht a s, ENNReal.ofReal_zero, mul_zero]
    refine tsum_eq_zero_iff.mpr fun h ↦ ?_
    rw [pathProb_snoc, h.2.2, M.trans_eq_zero_of_isMDPTerminal ht a s, mul_zero,
      ENNReal.ofReal_zero]
  · rw [M.expectedFreqSA_eq_tsum_pathProb σ ht a, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun h ↦ ?_
    have hneTop : σ.choose h.1 a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    rw [pathProb_snoc, h.2.2,
      ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg σ h.1) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (M.pathProb_nonneg σ h.1), ENNReal.ofReal_toReal hneTop]

private def nonEmptyHistEquiv (s₀ s : S) :
    (Σ u : S, Σ _ : A, {h : FiniteHistory S A // h.head = s₀ ∧ h.histLast = u}) ≃
      {h : FiniteHistory S A // h.head = s₀ ∧ h.histLast = s ∧ h.steps ≠ []} where
  toFun p := ⟨p.2.2.1.histSnoc p.2.1 s, by simpa using p.2.2.2.1,
    FiniteHistory.histLast_histSnoc _ _ _, by simp⟩
  invFun h :=
    match hrev : h.1.steps.reverse with
    | [] => absurd (List.reverse_eq_nil_iff.mp hrev) h.2.2.2
    | (a, _t) :: rest =>
      let h' : FiniteHistory S A := ⟨s₀, rest.reverse⟩; ⟨h'.histLast, a, ⟨h', rfl, rfl⟩⟩
  left_inv := fun ⟨u, _a, ⟨h, hh1, hh2⟩⟩ ↦ by
    cases h with | mk head steps =>
      simp only at hh1 hh2; subst hh1; dsimp only; split
      next hnil => simp [FiniteHistory.histSnoc_def] at hnil
      next a' t' rest hcons =>
        simp only [FiniteHistory.histSnoc_def, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append, List.cons.injEq,
          Prod.mk.injEq] at hcons
        rcases hcons with ⟨⟨rfl, rfl⟩, hrest⟩
        have hsteps : rest.reverse = steps := by rw [← hrest, List.reverse_reverse]
        subst hsteps; subst hh2; rfl
  right_inv := fun ⟨h, hh1, hh2, hne⟩ ↦ by
    cases h with | mk head steps =>
      simp only at hh1 hh2 hne; subst hh1; dsimp only; split
      next hnil => exact absurd (List.reverse_eq_nil_iff.mp hnil) hne
      next a t rest hcons =>
        have hsteps : steps = rest.reverse ++ [(a, t)] := by simpa using congrArg List.reverse hcons
        have ht : t = s := by rw [FiniteHistory.histLast_def, hsteps] at hh2; simpa using hh2
        subst ht
        refine Subtype.ext (FiniteHistory.ext (by simp [FiniteHistory.histSnoc_def]) ?_)
        simp [FiniteHistory.histSnoc_def, hsteps]

/-- Flow-balance equation for expected visit frequencies: for every state `s`, the expected
number of fresh visits to `s` equals the initial mass at `s` plus the total expected incoming
transition flow into `s`. -/
theorem expectedFreqState_balance (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    [Decidable (s = M.init)] :
    M.expectedFreqState σ s =
      (if s = M.init then 1 else 0) +
        ∑ u : S, ∑ a : A, M.expectedFreqSA σ u a * ENNReal.ofReal (M.trans u a s) := by
  classical
  rw [M.expectedFreqState_eq_tsum_pathProb σ s]
  let H := {h : FiniteHistory S A // h.head = M.init ∧ h.histLast = s}
  let e : ({h : H // h.1.steps = []} ⊕ {h : H // h.1.steps ≠ []}) ≃ H :=
    Equiv.sumCompl (fun h : H ↦ h.1.steps = [])
  have hsplit : (∑' h : H, ENNReal.ofReal (M.pathProb σ h.1)) =
      (∑' h : {h : H // h.1.steps = []}, ENNReal.ofReal (M.pathProb σ h.1.1)) +
        ∑' h : {h : H // h.1.steps ≠ []}, ENNReal.ofReal (M.pathProb σ h.1.1) := by
    rw [← Equiv.tsum_eq e, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]; rfl
  rw [hsplit]
  congr 1
  · by_cases hs : s = M.init
    · subst hs; rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
      let h0 : {h : H // h.1.steps = []} :=
        ⟨⟨FiniteHistory.histSingleton M.init, FiniteHistory.head_histSingleton M.init,
          FiniteHistory.histLast_histSingleton M.init⟩, FiniteHistory.steps_histSingleton M.init⟩
      rw [tsum_eq_single h0]
      · simp [h0]
      · intro h hne; exfalso; apply hne
        exact Subtype.ext (Subtype.ext (FiniteHistory.ext
          (h.1.2.1.trans (FiniteHistory.head_histSingleton M.init).symm)
          (h.2.trans (FiniteHistory.steps_histSingleton M.init).symm)))
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hs)]
      refine tsum_eq_zero_iff.mpr fun h ↦ ?_; exfalso
      have hEq : h.1.1 = FiniteHistory.histSingleton M.init :=
        FiniteHistory.ext (h.1.2.1.trans (FiniteHistory.head_histSingleton M.init).symm)
          (h.2.trans (FiniteHistory.steps_histSingleton M.init).symm)
      exact hs (h.1.2.2.symm.trans (by rw [hEq, FiniteHistory.histLast_histSingleton]))
  · let e₁ : {h : FiniteHistory S A // h.head = M.init ∧ h.histLast = s ∧ h.steps ≠ []} ≃
        {h : H // h.1.steps ≠ []} :=
      { toFun := fun h ↦ ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
        invFun := fun h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Equiv.tsum_eq ((nonEmptyHistEquiv (A := A) M.init s).trans e₁),
      tsum_sigma', tsum_fintype]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun a _ ↦ M.tsum_ofReal_pathProb_snoc_eq_expectedFreqSA_mul σ u s a

end EnabledFiniteMDP

/-! ### Non-degenerate witness on a 3-state, 2-action finite MDP -/

/-- An explicit 3-state, 2-action finite MDP matching `exampleFiniteMDP` with exposed transition
probabilities for concrete probability and expected-frequency calculations. -/
@[expose] def exampleBranchMDP : EnabledFiniteMDP (Fin 3) (Fin 2) where
  init := 0
  trans s a t := match s, a, t with
    | 0, 0, 1 => (1 : ℝ) / 2
    | 0, 0, 2 => (1 : ℝ) / 2
    | 0, 1, 0 => (1 : ℝ) / 2
    | 0, 1, 1 => (1 : ℝ) / 2
    | 1, 0, 2 => 1
    | _, _, _ => 0
  trans_nonneg s a t := by fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  trans_sum_zero_or_one s a := by
    fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_three] <;> norm_num

private theorem exampleBranchMDP_init_def : exampleBranchMDP.init = 0 := by rfl

private theorem exampleBranchMDP_enabled_zero (a : Fin 2) : a ∈ exampleBranchMDP.enabled 0 := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  fin_cases a <;> simp [exampleBranchMDP, Fin.sum_univ_three] <;> norm_num

private theorem exampleBranchMDP_enabled_one : (0 : Fin 2) ∈ exampleBranchMDP.enabled 1 := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  simp [exampleBranchMDP, Fin.sum_univ_three]

private theorem exampleBranchMDP_isTerminal_two : exampleBranchMDP.IsMDPTerminal 2 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]; ext a
  simp only [EnabledFiniteMDP.mem_enabled_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> simp [exampleBranchMDP]

/-- A history-dependent scheduler on `exampleBranchMDP` selecting action `1` at the initial
length-zero history and action `0` thereafter. -/
@[expose] def exampleBranchHistScheduler : MDPScheduler exampleBranchMDP where
  choose h := if h.histLast = 0 ∧ h.histLength = 0 then PMF.pure 1 else PMF.pure 0
  choose_support h hnt a ha := by
    have hs : h.histLast = 0 ∨ h.histLast = 1 := by
      have haux : ∀ s : Fin 3, ¬ exampleBranchMDP.IsMDPTerminal s → s = 0 ∨ s = 1 := fun s hnt' ↦ by
        fin_cases s
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd exampleBranchMDP_isTerminal_two hnt'
      exact haux h.histLast hnt
    rcases hs with h0 | h1
    · rw [h0]; exact exampleBranchMDP_enabled_zero a
    · have ha0 : a = 0 := by by_contra hne; simp [h1, PMF.pure_apply, hne] at ha
      rw [h1, ha0]; exact exampleBranchMDP_enabled_one

/-- A memoryless deterministic scheduler on `exampleBranchMDP` always selecting action `0`. -/
@[expose] def exampleBranchZeroScheduler : MDScheduler exampleBranchMDP where
  act _ := 0
  act_mem s hnt := by
    fin_cases s
    · exact exampleBranchMDP_enabled_zero 0
    · exact exampleBranchMDP_enabled_one
    · exact absurd exampleBranchMDP_isTerminal_two hnt

/-- Concrete cylinder-event probability on `exampleBranchMDP` under `exampleBranchHistScheduler`:
starting at `0`, taking action `1` to `0` and then action `0` to `2` has probability `1 / 4`. -/
theorem exampleBranchMDP_eventProb_cylinder :
    exampleBranchMDP.eventProbInit exampleBranchHistScheduler
        (EnabledFiniteMDP.mdpCylinderEvent
          (((FiniteHistory.histSingleton 0).histSnoc 1 0).histSnoc 0 2)) = (1 : ℝ) / 4 := by
  have hhead :
      (((FiniteHistory.histSingleton (0 : Fin 3)).histSnoc (1 : Fin 2) 0).histSnoc 0 2).head =
      exampleBranchMDP.init := by simp [exampleBranchMDP_init_def]
  rw [EnabledFiniteMDP.eventProbInit_def, ← hhead, EnabledFiniteMDP.mdpEventProb_mdpCylinderEvent]
  simp only [EnabledFiniteMDP.pathProb_snoc, EnabledFiniteMDP.pathProb_singleton,
    FiniteHistory.histLast_histSnoc, FiniteHistory.histLast_histSingleton]
  have hc1 : exampleBranchHistScheduler.choose (FiniteHistory.histSingleton 0) 1 = 1 := by
    change (if (FiniteHistory.histSingleton (0 : Fin 3)).histLast = 0 ∧
        (FiniteHistory.histSingleton (0 : Fin 3)).histLength = 0
      then PMF.pure (1 : Fin 2) else PMF.pure 0) 1 = 1; simp [PMF.pure_apply]
  have hc2 :
      exampleBranchHistScheduler.choose ((FiniteHistory.histSingleton 0).histSnoc 1 0) 0 = 1 := by
    change (if ((FiniteHistory.histSingleton (0 : Fin 3)).histSnoc (1 : Fin 2) 0).histLast = 0 ∧
        ((FiniteHistory.histSingleton (0 : Fin 3)).histSnoc (1 : Fin 2) 0).histLength = 0
      then PMF.pure (1 : Fin 2) else PMF.pure 0) 0 = 1; simp [PMF.pure_apply]
  rw [hc1, hc2]
  norm_num [exampleBranchMDP]

private theorem exampleBranchZeroScheduler_expectedFreqSA_one (s : Fin 3) :
    exampleBranchMDP.expectedFreqSA exampleBranchZeroScheduler.toScheduler s 1 = 0 := by
  by_cases ht : exampleBranchMDP.IsMDPTerminal s
  · exact exampleBranchMDP.expectedFreqSA_of_isTerminal _ ht 1
  · rw [exampleBranchMDP.expectedFreqSA_eq_tsum_pathProb _ ht 1]
    refine tsum_eq_zero_iff.mpr fun h ↦ ?_
    simp [MDScheduler.toScheduler_choose, exampleBranchZeroScheduler, PMF.pure_apply]

/-- Under `exampleBranchZeroScheduler`, the expected number of fresh visits to state `0` is `1`. -/
theorem exampleBranchMDP_expectedFreqState_zero :
    exampleBranchMDP.expectedFreqState exampleBranchZeroScheduler.toScheduler 0 = 1 := by
  rw [exampleBranchMDP.expectedFreqState_balance _ 0]
  have hinit : (0 : Fin 3) = exampleBranchMDP.init := exampleBranchMDP_init_def.symm
  rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hinit hne)]
  have hsum :
      (∑ u : Fin 3, ∑ a : Fin 2,
        exampleBranchMDP.expectedFreqSA exampleBranchZeroScheduler.toScheduler u a *
          ENNReal.ofReal (exampleBranchMDP.trans u a 0)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_; fin_cases a
    · have htr : exampleBranchMDP.trans u 0 0 = 0 := by
        dsimp [exampleBranchMDP]; fin_cases u <;> rfl
      change exampleBranchMDP.expectedFreqSA exampleBranchZeroScheduler.toScheduler u 0 *
          ENNReal.ofReal (exampleBranchMDP.trans u 0 0) = 0; rw [htr, ENNReal.ofReal_zero, mul_zero]
    · change exampleBranchMDP.expectedFreqSA exampleBranchZeroScheduler.toScheduler u 1 *
          ENNReal.ofReal (exampleBranchMDP.trans u 1 0) = 0
      rw [exampleBranchZeroScheduler_expectedFreqSA_one u, zero_mul]
  rw [hsum, add_zero]

private theorem exampleBranchZeroScheduler_expectedFreqSA_zero_zero :
    exampleBranchMDP.expectedFreqSA exampleBranchZeroScheduler.toScheduler 0 0 = 1 := by
  have hnt0 : ¬ exampleBranchMDP.IsMDPTerminal 0 :=
    (EnabledFiniteMDP.not_isMDPTerminal_iff_nonempty _).mpr ⟨0, exampleBranchMDP_enabled_zero 0⟩
  have h0 := exampleBranchMDP.expectedFreqState_eq_sum_expectedFreqSA_of_not_isTerminal
    exampleBranchZeroScheduler.toScheduler hnt0
  rw [exampleBranchMDP_expectedFreqState_zero] at h0
  have hen : exampleBranchMDP.enabledFinset 0 = {0, 1} := by
    ext a; simp only [EnabledFiniteMDP.mem_enabledFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ ↦ by fin_cases a <;> simp, fun _ ↦ exampleBranchMDP_enabled_zero a⟩
  rw [hen, Finset.sum_pair (by decide), exampleBranchZeroScheduler_expectedFreqSA_one 0,
    add_zero] at h0
  exact h0.symm

/-- Under `exampleBranchZeroScheduler`, the expected number of fresh visits to state `1` is
`1 / 2`. -/
theorem exampleBranchMDP_expectedFreqState_one :
    exampleBranchMDP.expectedFreqState exampleBranchZeroScheduler.toScheduler 1 =
      ENNReal.ofReal ((1 : ℝ) / 2) := by
  rw [exampleBranchMDP.expectedFreqState_balance _ 1]
  have hne : (1 : Fin 3) ≠ exampleBranchMDP.init := by rw [exampleBranchMDP_init_def]; decide
  rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), zero_add, Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, exampleBranchZeroScheduler_expectedFreqSA_one, zero_mul, add_zero]
  rw [exampleBranchZeroScheduler_expectedFreqSA_zero_zero]; norm_num [exampleBranchMDP]

/-- Under `exampleBranchZeroScheduler`, the expected number of fresh visits to terminal state `2`
is `1`. -/
theorem exampleBranchMDP_expectedFreqState_two :
    exampleBranchMDP.expectedFreqState exampleBranchZeroScheduler.toScheduler 2 = 1 := by
  have hnt1 : ¬ exampleBranchMDP.IsMDPTerminal 1 :=
    (EnabledFiniteMDP.not_isMDPTerminal_iff_nonempty _).mpr ⟨0, exampleBranchMDP_enabled_one⟩
  have hsa1 : exampleBranchMDP.expectedFreqSA exampleBranchZeroScheduler.toScheduler 1 0 =
      ENNReal.ofReal ((1 : ℝ) / 2) := by
    have h1 := exampleBranchMDP.expectedFreqState_eq_sum_expectedFreqSA_of_not_isTerminal
      exampleBranchZeroScheduler.toScheduler hnt1
    rw [exampleBranchMDP_expectedFreqState_one] at h1
    have hen : exampleBranchMDP.enabledFinset 1 = {0} := by
      ext a; simp only [EnabledFiniteMDP.mem_enabledFinset, Finset.mem_singleton]
      constructor
      · intro ha; fin_cases a
        · rfl
        · rw [EnabledFiniteMDP.mem_enabled_iff] at ha
          simp [exampleBranchMDP] at ha
      · rintro rfl; exact exampleBranchMDP_enabled_one
    rw [hen, Finset.sum_singleton] at h1; exact h1.symm
  rw [exampleBranchMDP.expectedFreqState_balance _ 2]
  have hne : (2 : Fin 3) ≠ exampleBranchMDP.init := by rw [exampleBranchMDP_init_def]; decide
  rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), zero_add, Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, exampleBranchZeroScheduler_expectedFreqSA_one, zero_mul, add_zero]
  rw [exampleBranchZeroScheduler_expectedFreqSA_zero_zero, hsa1]; norm_num [exampleBranchMDP]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- Under `exampleBranchZeroScheduler`, terminal state `2` is reached almost surely from the
initial state. -/
theorem exampleBranchMDP_eventProbInit_eventually_two :
    exampleBranchMDP.eventProbInit exampleBranchZeroScheduler.toScheduler
        (EnabledFiniteMDP.eventuallyEvent {2}) = 1 := by
  rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.mdpEventProb_def,
    ← exampleBranchMDP.expectedFreqState_eq_pathMeasure_eventually_of_isTerminal
      exampleBranchZeroScheduler.toScheduler exampleBranchMDP_isTerminal_two,
    exampleBranchMDP_expectedFreqState_two, ENNReal.toReal_one]

/-- A memoryless deterministic scheduler on `exampleFiniteMDP` always selecting action `0`. -/
@[expose] def exampleZeroScheduler : MDScheduler exampleFiniteMDP where
  act _ := 0
  act_mem s hnt := by
    fin_cases s
    · exact exampleFiniteMDP_enabled_zero 0
    · exact exampleFiniteMDP_enabled_one
    · exact absurd exampleFiniteMDP_isTerminal_two hnt

/-- Under `exampleZeroScheduler`, the expected number of fresh visits to `exampleFiniteMDP.init`
is at least `1`. -/
theorem exampleFiniteMDP_one_le_expectedFreqState_init :
    1 ≤ exampleFiniteMDP.expectedFreqState exampleZeroScheduler.toScheduler
      exampleFiniteMDP.init := by
  rw [exampleFiniteMDP.expectedFreqState_balance _ exampleFiniteMDP.init,
    ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  exact le_add_right le_rfl

end

end ProbabilityTheory
