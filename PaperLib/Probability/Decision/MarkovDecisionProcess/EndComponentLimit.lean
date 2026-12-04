module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PathMeasure
public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponent

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Fundamental Theorem of End Components

Establishes the asymptotic end-component decomposition for finite Markov decision processes under
general history-dependent randomized schedulers (de Alfaro 1997; Baier and Katoen 2008,
Theorem 10.120), together with Markov suffix factorization along cylinder events and concrete
non-degenerate witness theorems on `exampleMECFiniteMDP`, all under standard Lean axioms.

## Main declarations

- Infinite-path events (`ProbabilityTheory.EnabledFiniteMDP.*`):
  `stepActionAt`, `takesSA`, `infOftenSA`, `isInfiniteRun`, `reachesTerminalEvent`,
  `staysInECEvent`, `staysInSomeECEvent`, `staysInSomeMECEvent`,
  `staysInSomeECEvent_eq_staysInSomeMECEvent`.
- Suffix factorization & Fundamental Theorem (`ProbabilityTheory.EnabledFiniteMDP.*`):
  `pathMeasure_restrict_cylinderEvent_map_suffix`,
  `pathMeasure_biUnion_cylinderEvent_inter_suffix`,
  `pathMeasure_infOftenSA_isEndComponent_of_infinite`,
  `pathMeasure_reachesTerminal_union_staysInSomeEC_eq_one`,
  `eventProb_reachesTerminal_add_staysInSomeEC_eq_one`,
  `eventProbInit_reachesTerminal_add_staysInSomeEC_eq_one`,
  `sum_eventProb_terminal_add_staysInSomeEC_eq_one`.
- Witnesses: `ProbabilityTheory.exampleMECFiniteMDP_eventProb_staysInSomeEC`,
  `ProbabilityTheory.exampleMECFiniteMDP_eventProb_zero_staysInSomeEC`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory Filter

universe u v

namespace ProbabilityTheory

namespace EnabledFiniteMDP

/-! ### Infinite-path events and infinitely-often state-action pairs -/

section PathEvents

variable {S : Type u} {A : Type v}

/-- The action taken at step `n` along a history trajectory `ω`, extracted from `ω (n + 1)`. -/
def stepActionAt (ω : ℕ → FiniteHistory S A) (n : ℕ) : Option A :=
  (ω (n + 1)).steps[n]?.map Prod.fst

/-- Definitional characterization of `EnabledFiniteMDP.stepActionAt`. -/
theorem stepActionAt_def (ω : ℕ → FiniteHistory S A) (n : ℕ) :
    stepActionAt ω n = (ω (n + 1)).steps[n]?.map Prod.fst := by rfl

/-- Evaluation of `EnabledFiniteMDP.stepActionAt` at step `n`. -/
@[simp]
theorem stepActionAt_apply (ω : ℕ → FiniteHistory S A) (n : ℕ) :
    stepActionAt ω n = (ω (n + 1)).steps[n]?.map Prod.fst := by rfl

/-- `stepActionAt · n` is measurable with respect to the discrete `σ`-algebra on `Option A`. -/
theorem measurable_stepActionAt (n : ℕ) :
    let : MeasurableSpace (Option A) := ⊤
    Measurable (fun ω : ℕ → FiniteHistory S A ↦ stepActionAt ω n) := by
  let : MeasurableSpace (Option A) := ⊤
  have : DiscreteMeasurableSpace (Option A) := ⟨fun _ ↦ trivial⟩
  exact (Measurable.of_discrete (f := fun h : FiniteHistory S A ↦ h.steps[n]?.map Prod.fst)).comp
    (measurable_pi_apply (n + 1))

/-- Predicate asserting that trajectory `ω` freshly visits state `s` at time `n` and selects
action `a` on step `n`. -/
def takesSA (ω : ℕ → FiniteHistory S A) (n : ℕ) (s : S) (a : A) : Prop :=
  (ω n).histLength = n ∧ (ω n).histLast = s ∧ (ω (n + 1)).steps[n]?.map Prod.fst = some a

/-- Definitional characterization of `EnabledFiniteMDP.takesSA`. -/
theorem takesSA_def (ω : ℕ → FiniteHistory S A) (n : ℕ) (s : S) (a : A) :
    takesSA ω n s a =
      ((ω n).histLength = n ∧ (ω n).histLast = s ∧
        (ω (n + 1)).steps[n]?.map Prod.fst = some a) := by
  rfl

/-- Characterization of `EnabledFiniteMDP.takesSA`. -/
@[simp]
theorem takesSA_iff {ω : ℕ → FiniteHistory S A} {n : ℕ} {s : S} {a : A} :
    takesSA ω n s a ↔
      (ω n).histLength = n ∧ (ω n).histLast = s ∧ (ω (n + 1)).steps[n]?.map Prod.fst = some a :=
        Iff.rfl

/-- The set of trajectories taking `(s, a)` at step `n` is measurable. -/
theorem measurableSet_takesSA (n : ℕ) (s : S) (a : A) :
    MeasurableSet {ω : ℕ → FiniteHistory S A | takesSA ω n s a} := by
  have hEq : {ω : ℕ → FiniteHistory S A | takesSA ω n s a} =
      ((fun ω : ℕ → FiniteHistory S A ↦ ω n) ⁻¹' {h | h.histLength = n ∧ h.histLast = s}) ∩
        ((fun ω : ℕ → FiniteHistory S A ↦ ω (n + 1)) ⁻¹'
          {h | h.steps[n]?.map Prod.fst = some a}) := by ext ω; simp [and_assoc]
  rw [hEq]
  exact ((measurable_pi_apply n) MeasurableSet.of_discrete).inter
    ((measurable_pi_apply (n + 1)) MeasurableSet.of_discrete)

/-- The set of state-action pairs `(s, a)` occurring infinitely often along trajectory `ω`. -/
def infOftenSA (ω : ℕ → FiniteHistory S A) : Set (S × A) :=
  {p | ∃ᶠ n in atTop, takesSA ω n p.1 p.2}

/-- Definitional characterization of `EnabledFiniteMDP.infOftenSA`. -/
theorem infOftenSA_def (ω : ℕ → FiniteHistory S A) :
    infOftenSA ω = {p | ∃ᶠ n in atTop, takesSA ω n p.1 p.2} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.infOftenSA`. -/
@[simp]
theorem mem_infOftenSA_iff {ω : ℕ → FiniteHistory S A} {p : S × A} :
    p ∈ infOftenSA ω ↔ ∃ᶠ n in atTop, takesSA ω n p.1 p.2 := Iff.rfl

/-- Predicate asserting that `ω` grows by one transition at every step (`(ω n).histLength = n`). -/
def isInfiniteRun (ω : ℕ → FiniteHistory S A) : Prop := ∀ n : ℕ, (ω n).histLength = n

/-- Definitional characterization of `EnabledFiniteMDP.isInfiniteRun`. -/
theorem isInfiniteRun_def (ω : ℕ → FiniteHistory S A) :
    isInfiniteRun ω = (∀ n : ℕ, (ω n).histLength = n) := by rfl

/-- Characterization of `EnabledFiniteMDP.isInfiniteRun`. -/
@[simp]
theorem isInfiniteRun_iff {ω : ℕ → FiniteHistory S A} :
    isInfiniteRun ω ↔ ∀ n : ℕ, (ω n).histLength = n := Iff.rfl

/-- The set of infinite-run trajectories is measurable. -/
theorem measurableSet_isInfiniteRun :
    MeasurableSet {ω : ℕ → FiniteHistory S A | isInfiniteRun ω} := by
  have hEq : {ω : ℕ → FiniteHistory S A | isInfiniteRun ω} =
      ⋂ n : ℕ, (fun ω : ℕ → FiniteHistory S A ↦ ω n) ⁻¹' {h | h.histLength = n} := by ext ω; simp
  rw [hEq]; exact MeasurableSet.iInter fun n ↦ (measurable_pi_apply n) MeasurableSet.of_discrete

/-- The event that `ω` is an infinite run whose state-action pairs eventually remain inside `E`. -/
def staysInECEvent (E : Set (S × A)) : Set (ℕ → FiniteHistory S A) :=
  {ω | isInfiniteRun ω ∧
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : A, takesSA ω n (ω n).histLast a ∧ ((ω n).histLast, a) ∈ E}

/-- Definitional characterization of `EnabledFiniteMDP.staysInECEvent`. -/
theorem staysInECEvent_def (E : Set (S × A)) :
    staysInECEvent E =
      {ω | isInfiniteRun ω ∧
        ∃ N : ℕ, ∀ n ≥ N, ∃ a : A, takesSA ω n (ω n).histLast a ∧ ((ω n).histLast, a) ∈ E} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.staysInECEvent`. -/
@[simp]
theorem mem_staysInECEvent_iff {E : Set (S × A)} {ω : ℕ → FiniteHistory S A} :
    ω ∈ staysInECEvent E ↔
      isInfiniteRun ω ∧
        ∃ N : ℕ, ∀ n ≥ N, ∃ a : A, takesSA ω n (ω n).histLast a ∧ ((ω n).histLast, a) ∈ E := by
  exact Iff.rfl

/-- `staysInECEvent` is monotone with respect to inclusion of state-action sets. -/
theorem staysInECEvent_mono {E₁ E₂ : Set (S × A)} (hsub : E₁ ⊆ E₂) :
    staysInECEvent E₁ ⊆ staysInECEvent E₂ := by
  rintro ω ⟨hinf, N, hN⟩
  refine ⟨hinf, N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨a, htake, hmem⟩
  exact ⟨a, htake, hsub hmem⟩

/-- The event `staysInECEvent E` is measurable for every state-action set `E` over a countable
action space. -/
theorem measurableSet_staysInECEvent [Countable A] (E : Set (S × A)) :
    MeasurableSet (staysInECEvent E) := by
  classical
  let StepIn (n : ℕ) : Set (ℕ → FiniteHistory S A) :=
    ⋃ a : A, {ω | takesSA ω n (ω n).histLast a} ∩
      ((fun ω : ℕ → FiniteHistory S A ↦ ω n) ⁻¹' {h | (h.histLast, a) ∈ E})
  have hStepMeas : ∀ n : ℕ, MeasurableSet (StepIn n) := by
    intro n; refine MeasurableSet.iUnion fun a ↦ ?_
    have htake : {ω : ℕ → FiniteHistory S A | takesSA ω n (ω n).histLast a} =
        ((fun ω : ℕ → FiniteHistory S A ↦ ω n) ⁻¹' {h | h.histLength = n}) ∩
          ((fun ω : ℕ → FiniteHistory S A ↦ ω (n + 1)) ⁻¹'
            {h | h.steps[n]?.map Prod.fst = some a}) := by ext ω; simp
    rw [htake]
    exact (((measurable_pi_apply n) MeasurableSet.of_discrete).inter
      ((measurable_pi_apply (n + 1)) MeasurableSet.of_discrete)).inter
      ((measurable_pi_apply n) MeasurableSet.of_discrete)
  have hEq : staysInECEvent E =
      {ω : ℕ → FiniteHistory S A | isInfiniteRun ω} ∩
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), StepIn n := by
    ext ω; simp only [mem_staysInECEvent_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_iInter, ge_iff_le, StepIn, Set.mem_preimage]
  rw [hEq]
  exact measurableSet_isInfiniteRun.inter
    (MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ hStepMeas n)

end PathEvents

section MDPEvents

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- The event that trajectory `ω` eventually visits a terminal state of `M`. -/
def reachesTerminalEvent (M : EnabledFiniteMDP S A) : Set (ℕ → FiniteHistory S A) :=
  eventuallyEvent {t | M.IsMDPTerminal t}

/-- Definitional characterization of `EnabledFiniteMDP.reachesTerminalEvent`. -/
theorem reachesTerminalEvent_def (M : EnabledFiniteMDP S A) :
    M.reachesTerminalEvent = eventuallyEvent {t | M.IsMDPTerminal t} := by rfl

/-- Membership characterization for `EnabledFiniteMDP.reachesTerminalEvent`. -/
@[simp]
theorem mem_reachesTerminalEvent_iff (M : EnabledFiniteMDP S A) {ω : ℕ → FiniteHistory S A} :
    ω ∈ M.reachesTerminalEvent ↔ ∃ j : ℕ, M.IsMDPTerminal (ω j).histLast := by
  simp [reachesTerminalEvent_def]

/-- The terminal-reachability event `M.reachesTerminalEvent` is measurable. -/
theorem measurableSet_reachesTerminalEvent (M : EnabledFiniteMDP S A) :
    MeasurableSet M.reachesTerminalEvent := by
  rw [M.reachesTerminalEvent_def]; exact measurableSet_eventuallyEvent _

/-- Distinct maximal end components induce disjoint `staysInECEvent` events. -/
theorem IsMEC.disjoint_staysInECEvent_of_ne {M : EnabledFiniteMDP S A} {E₁ E₂ : Set (S × A)}
    (h₁ : M.IsMEC E₁) (h₂ : M.IsMEC E₂) (hne : E₁ ≠ E₂) :
    Disjoint (staysInECEvent E₁) (staysInECEvent E₂) := by
  rw [Set.disjoint_left]; rintro ω ⟨_, N₁, hN₁⟩ ⟨_, N₂, hN₂⟩
  rcases hN₁ (max N₁ N₂) (le_max_left _ _) with ⟨a₁, _, hm₁⟩
  rcases hN₂ (max N₁ N₂) (le_max_right _ _) with ⟨a₂, _, hm₂⟩
  exact Set.disjoint_left.mp (h₁.disjoint_states_of_ne h₂ hne)
    ⟨((ω (max N₁ N₂)).histLast, a₁), hm₁, rfl⟩ ⟨((ω (max N₁ N₂)).histLast, a₂), hm₂, rfl⟩

/-- The event that an infinite run eventually stays inside some end component of `M`. -/
def staysInSomeECEvent (M : EnabledFiniteMDP S A) : Set (ℕ → FiniteHistory S A) :=
  ⋃ E ∈ {E : Set (S × A) | M.IsEndComponent E}, staysInECEvent E

/-- Definitional characterization of `EnabledFiniteMDP.staysInSomeECEvent`. -/
theorem staysInSomeECEvent_def (M : EnabledFiniteMDP S A) :
    M.staysInSomeECEvent =
      ⋃ E ∈ {E : Set (S × A) | M.IsEndComponent E}, staysInECEvent E := by rfl

/-- Membership characterization for `EnabledFiniteMDP.staysInSomeECEvent`. -/
@[simp]
theorem mem_staysInSomeECEvent_iff (M : EnabledFiniteMDP S A) {ω : ℕ → FiniteHistory S A} :
    ω ∈ M.staysInSomeECEvent ↔
      ∃ E : Set (S × A), M.IsEndComponent E ∧ ω ∈ staysInECEvent E := by
  simp only [staysInSomeECEvent_def, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]

/-- The event that an infinite run eventually stays inside some maximal end component of `M`. -/
def staysInSomeMECEvent (M : EnabledFiniteMDP S A) : Set (ℕ → FiniteHistory S A) :=
  ⋃ E ∈ {E : Set (S × A) | M.IsMEC E}, staysInECEvent E

/-- Definitional characterization of `EnabledFiniteMDP.staysInSomeMECEvent`. -/
theorem staysInSomeMECEvent_def (M : EnabledFiniteMDP S A) :
    M.staysInSomeMECEvent =
      ⋃ E ∈ {E : Set (S × A) | M.IsMEC E}, staysInECEvent E := by rfl

/-- Membership characterization for `EnabledFiniteMDP.staysInSomeMECEvent`. -/
@[simp]
theorem mem_staysInSomeMECEvent_iff (M : EnabledFiniteMDP S A) {ω : ℕ → FiniteHistory S A} :
    ω ∈ M.staysInSomeMECEvent ↔
      ∃ E : Set (S × A), M.IsMEC E ∧ ω ∈ staysInECEvent E := by
  simp only [staysInSomeMECEvent_def, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]

/-- Staying eventually in some end component coincides with staying eventually in some maximal
end component. -/
theorem staysInSomeECEvent_eq_staysInSomeMECEvent (M : EnabledFiniteMDP S A) :
    M.staysInSomeECEvent = M.staysInSomeMECEvent := by
  ext ω; simp only [mem_staysInSomeECEvent_iff, mem_staysInSomeMECEvent_iff]
  exact ⟨fun ⟨E, hE, hω⟩ ↦ let ⟨E', hE', hsub⟩ := M.exists_isMEC_superset hE
    ⟨E', hE', staysInECEvent_mono hsub hω⟩, fun ⟨E, hE, hω⟩ ↦ ⟨E, hE.isEndComponent, hω⟩⟩

/-- The event `M.staysInSomeECEvent` is measurable. -/
theorem measurableSet_staysInSomeECEvent (M : EnabledFiniteMDP S A) :
    MeasurableSet M.staysInSomeECEvent := by
  rw [M.staysInSomeECEvent_eq_staysInSomeMECEvent, staysInSomeMECEvent_def]
  exact MeasurableSet.biUnion M.finite_isMEC.countable fun E _ ↦ measurableSet_staysInECEvent E

/-- `M.reachesTerminalEvent` and `staysInECEvent E` are almost-everywhere disjoint under any
path measure `M.mdpPathMeasure σ s`. -/
theorem aeDisjoint_reachesTerminalEvent_staysInECEvent (M : EnabledFiniteMDP S A)
    (σ : MDPScheduler M) (s : S) (E : Set (S × A)) :
    AEDisjoint (M.mdpPathMeasure σ s) M.reachesTerminalEvent (staysInECEvent E) := by
  rw [AEDisjoint, ← nonpos_iff_eq_zero, ← measure_empty (μ := M.mdpPathMeasure σ s)]
  refine measure_mono_ae ?_
  filter_upwards [M.pathMeasure_ae_terminal_stutter σ s] with ω hstut ⟨hreach, hstay⟩
  rcases (M.mem_reachesTerminalEvent_iff).mp hreach with ⟨j, ht⟩
  have heq : ω (j + 1) = ω j := hstut j (j + 1) ht (Nat.le_succ j)
  have h1 := hstay.1 (j + 1); have h0 := hstay.1 j; rw [heq, h0] at h1; omega

/-- `M.reachesTerminalEvent` and `M.staysInSomeECEvent` are almost-everywhere disjoint under any
path measure `M.mdpPathMeasure σ s`. -/
theorem aeDisjoint_reachesTerminalEvent_staysInSomeECEvent (M : EnabledFiniteMDP S A)
    (σ : MDPScheduler M) (s : S) :
    AEDisjoint (M.mdpPathMeasure σ s) M.reachesTerminalEvent M.staysInSomeECEvent := by
  rw [AEDisjoint, M.staysInSomeECEvent_eq_staysInSomeMECEvent, staysInSomeMECEvent_def,
    Set.inter_iUnion₂, measure_biUnion_null_iff M.finite_isMEC.countable]
  exact fun E _ ↦ M.aeDisjoint_reachesTerminalEvent_staysInECEvent σ s E

end MDPEvents

/-! ### Markov suffix factorization along cylinder events -/

section SuffixFactorization

variable {S : Type u} {A : Type v}

/-- Suffix of history `h` after prefix `g`, anchored at `g.histLast`. -/
def mdpSuffixFrom (g h : FiniteHistory S A) : FiniteHistory S A :=
  ⟨g.histLast, h.steps.drop g.histLength⟩

/-- Definitional characterization of `EnabledFiniteMDP.mdpSuffixFrom`. -/
theorem mdpSuffixFrom_def (g h : FiniteHistory S A) :
    mdpSuffixFrom g h = ⟨g.histLast, h.steps.drop g.histLength⟩ := by rfl

/-- Evaluation of `EnabledFiniteMDP.mdpSuffixFrom`. -/
theorem mdpSuffixFrom_apply (g h : FiniteHistory S A) :
    mdpSuffixFrom g h = ⟨g.histLast, h.steps.drop g.histLength⟩ := by rfl

/-- Shifting by `g.histLength` and applying `mdpSuffixFrom g` is measurable. -/
theorem measurable_mdpSuffixFrom (g : FiniteHistory S A) :
    Measurable (fun (ω : ℕ → FiniteHistory S A) (k : ℕ) ↦ mdpSuffixFrom g (ω (g.histLength + k))) :=
  measurable_pi_iff.mpr fun k ↦
    (Measurable.of_discrete (f := mdpSuffixFrom g)).comp (measurable_pi_apply (g.histLength + k))

/-- Extracting the suffix from `g.histAppend ζ` recovers `ζ` when `ζ.head = g.histLast`. -/
theorem mdpSuffixFrom_histAppend {g ζ : FiniteHistory S A} (heq : ζ.head = g.histLast) :
    mdpSuffixFrom g (g.histAppend ζ) = ζ := by
  ext
  · exact heq.symm
  · simp [mdpSuffixFrom, FiniteHistory.histAppend_def, FiniteHistory.histLength_def]

private theorem mdpSuffixFrom_self (g : FiniteHistory S A) :
    mdpSuffixFrom g g = FiniteHistory.histSingleton g.histLast := by
  ext <;> simp [mdpSuffixFrom, FiniteHistory.histLength_def]

private theorem mdpSuffixFrom_histSnoc_of_le_histLength {g h : FiniteHistory S A}
    (hlen : g.histLength ≤ h.histLength) (a : A) (t : S) :
    mdpSuffixFrom g (h.histSnoc a t) = (mdpSuffixFrom g h).histSnoc a t := by
  refine FiniteHistory.ext (by simp [mdpSuffixFrom]) ?_
  simp only [mdpSuffixFrom, FiniteHistory.steps_histSnoc, FiniteHistory.histLength_def] at hlen ⊢
  exact List.drop_append_of_le_length hlen

private theorem mdpPathMeasure_dirac_map_mdpSuffixFrom
    [Fintype S] [Fintype A] (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (g : FiniteHistory S A)
      :
    (TauCeti.Probability.markovChainLaw (Measure.dirac g) (M.historyKernel σ)).map
        (fun ω k ↦ mdpSuffixFrom g (ω k)) =
      M.mdpPathMeasure (σ.schedResidual g) g.histLast := by
  let Sg : Set (FiniteHistory S A) :=
    {h | ∃ ζ : FiniteHistory S A, ζ.head = g.histLast ∧ h = g.histAppend ζ}
  have hSg : MeasurableSet Sg := MeasurableSet.of_discrete
  have hgMem : g ∈ Sg :=
    ⟨FiniteHistory.histSingleton g.histLast, FiniteHistory.head_histSingleton _, by ext <;> simp⟩
  let κ := M.historyKernel σ
  have hClosed : κ.IsClosedSet Sg := by
    rw [Kernel.isClosedSet_def]; rintro h ⟨ζ, hζ, rfl⟩
    have hnot : ∀ h' ∈ Sgᶜ, h' ≠ g.histAppend ζ ∧ ∀ a t, h' ≠ (g.histAppend ζ).histSnoc a t := by
      intro h' hh'
      refine ⟨fun heq ↦ hh' ⟨ζ, hζ, heq⟩, fun a t heq ↦ hh' ⟨ζ.histSnoc a t, by simpa using hζ, ?_⟩⟩
      rw [heq]; ext <;> simp
    rw [historyKernel_apply, PMF.toMeasure_apply (hs := MeasurableSet.of_discrete)]
    refine tsum_eq_zero_iff.mpr fun h' ↦ ?_
    by_cases hh' : h' ∈ Sgᶜ
    · rw [Set.indicator_of_mem hh']
      obtain ⟨hne, hns⟩ := hnot h' hh'
      by_cases ht : M.IsMDPTerminal (g.histAppend ζ).histLast
      · rw [M.mdpStepPMF_of_isMDPTerminal σ ht, PMF.pure_apply]; simp [hne]
      · exact M.mdpStepPMF_apply_eq_zero_of_not_histSnoc σ ht hns
    · exact Set.indicator_of_notMem hh' _
  have hMarkovSub : IsMarkovKernel (κ.subtype hSg) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hSg).mpr hClosed
  let toSuf : Sg → FiniteHistory S A := fun x ↦ mdpSuffixFrom g x.1
  have hstep : ∀ x : Sg,
      ((κ.subtype hSg) x).map toSuf = M.historyKernel (σ.schedResidual g) (toSuf x) := by
    intro x; rcases x.2 with ⟨ζ, hζ, hx⟩
    have hto : toSuf x = ζ := by simp [toSuf, hx, mdpSuffixFrom_histAppend hζ]
    refine Measure.ext_of_singleton fun ζ' ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ζ'),
      Kernel.subtype_apply', historyKernel_apply_singleton, hto]
    by_cases hhead : ζ'.head = g.histLast
    · have himg : Subtype.val '' (toSuf ⁻¹' {ζ'}) = {g.histAppend ζ'} := by
        ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨y', ⟨ζ₁, hζ₁, rfl⟩⟩, hsy, rfl⟩
          have hζeq : ζ₁ = ζ' := by simpa [toSuf, mdpSuffixFrom_histAppend hζ₁] using hsy
          cases hζeq; rfl
        · rintro rfl
          exact ⟨⟨g.histAppend ζ', ⟨ζ', hhead, rfl⟩⟩, mdpSuffixFrom_histAppend hhead, rfl⟩
      rw [himg, historyKernel_apply_singleton, hx]
      have hlastEq : (g.histAppend ζ).histLast = ζ.histLast :=
        FiniteHistory.histLast_histAppend_eq g ζ hζ.symm
      by_cases ht : M.IsMDPTerminal ζ.histLast
      · have htg : M.IsMDPTerminal (g.histAppend ζ).histLast := by rwa [hlastEq]
        rw [M.mdpStepPMF_of_isMDPTerminal σ htg,
          M.mdpStepPMF_of_isMDPTerminal (σ.schedResidual g) ht,
          PMF.pure_apply, PMF.pure_apply]
        rcases Classical.em (ζ' = ζ) with hζeq | hζeq
        · subst hζeq; simp
        · have hneq : g.histAppend ζ' ≠ g.histAppend ζ := fun heq ↦ hζeq (by
            simpa [mdpSuffixFrom_histAppend hhead,
              mdpSuffixFrom_histAppend hζ] using congrArg (mdpSuffixFrom g) heq)
          simp only [hζeq, hneq, ↓reduceIte]
      · have hntg : ¬ M.IsMDPTerminal (g.histAppend ζ).histLast := by rwa [hlastEq]
        by_cases hsnoc : ∃ a t, ζ' = ζ.histSnoc a t
        · rcases hsnoc with ⟨a, t, rfl⟩
          have happ : g.histAppend (ζ.histSnoc a t) = (g.histAppend ζ).histSnoc a t := by
            ext <;> simp
          rw [happ, mdpStepPMF_apply_histSnoc, mdpStepPMF_apply_histSnoc,
            MDPScheduler.schedResidual_choose_of_head_eq σ g ζ hζ, hlastEq]
        · push Not at hsnoc
          have hnsg : ∀ a t, g.histAppend ζ' ≠ (g.histAppend ζ).histSnoc a t := by
            intro a t heq
            have h1 := congrArg (mdpSuffixFrom g) heq
            have hlen : g.histLength ≤ (g.histAppend ζ).histLength := by simp
            rw [mdpSuffixFrom_histAppend hhead, mdpSuffixFrom_histSnoc_of_le_histLength hlen,
              mdpSuffixFrom_histAppend hζ] at h1
            exact hsnoc a t h1
          rw [M.mdpStepPMF_apply_eq_zero_of_not_histSnoc σ hntg hnsg,
            M.mdpStepPMF_apply_eq_zero_of_not_histSnoc (σ.schedResidual g) ht hsnoc]
    · have himg : Subtype.val '' (toSuf ⁻¹' {ζ'}) = ∅ := by
        ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro ⟨y', ⟨ζ₁, hζ₁, rfl⟩⟩ hsy _
        have hζeq : ζ₁ = ζ' := by simpa [toSuf, mdpSuffixFrom_histAppend hζ₁] using hsy
        rw [← hζeq] at hhead; exact hhead hζ₁
      rw [himg, measure_empty]
      have hns : ∀ a t, ζ' ≠ ζ.histSnoc a t := fun a t heq ↦ hhead (by rw [heq]; simpa using hζ)
      by_cases ht : M.IsMDPTerminal ζ.histLast
      · rw [M.mdpStepPMF_of_isMDPTerminal (σ.schedResidual g) ht, PMF.pure_apply,
          ite_eq_right fun heq ↦ absurd (by rw [heq]; exact hζ) hhead]
      · exact (M.mdpStepPMF_apply_eq_zero_of_not_histSnoc (σ.schedResidual g) ht hns).symm
  have hcomp := Measure.markovChainLaw_map_comp (Measure.dirac ⟨g, hgMem⟩)
    (κ.subtype hSg) (M.historyKernel (σ.schedResidual g)) Measurable.of_discrete hstep
  have hsub := Kernel.markovChainLaw_map_subtype κ hSg (Measure.dirac ⟨g, hgMem⟩)
  simp only [Measure.map_dirac] at hsub hcomp
  have hto0 : toSuf ⟨g, hgMem⟩ = FiniteHistory.histSingleton g.histLast := mdpSuffixFrom_self g
  rw [hto0, ← mdpPathMeasure_def] at hcomp
  have hm0 : Measurable (fun (ω : ℕ → FiniteHistory S A) (k : ℕ) ↦ mdpSuffixFrom g (ω k)) :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := mdpSuffixFrom g)).comp (measurable_pi_apply k)
  have hm1 : Measurable (fun (ω : ℕ → Sg) (n : ℕ) ↦ (ω n).1) :=
    measurable_pi_iff.mpr fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
  change Measure.map ((fun (ω : ℕ → FiniteHistory S A) (k : ℕ) ↦ mdpSuffixFrom g (ω k)) ∘
    (fun (ω : ℕ → Sg) (n : ℕ) ↦ (ω n).1)) _ = _ at hcomp
  rw [← Measure.map_map hm0 hm1, hsub] at hcomp
  exact hcomp

/-- Markov suffix factorization of `M.mdpPathMeasure σ s` restricted to `mdpCylinderEvent g`. -/
theorem pathMeasure_restrict_cylinderEvent_map_suffix
    [Fintype S] [Fintype A] (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (g : FiniteHistory S A) :
    ((M.mdpPathMeasure σ s).restrict (mdpCylinderEvent g)).map
        (fun ω k ↦ mdpSuffixFrom g (ω (g.histLength + k))) =
      (M.mdpPathMeasure σ s (mdpCylinderEvent g)) •
        M.mdpPathMeasure (σ.schedResidual g) g.histLast := by
  let m := g.histLength
  let Aset : Set (Fin (m + 1) → FiniteHistory S A) := {w | w (Fin.last m) = g}
  have hA : MeasurableSet Aset := MeasurableSet.of_discrete
  have hpre : (fun (ω : ℕ → FiniteHistory S A) (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' Aset =
      mdpCylinderEvent g := by ext ω; simp [Aset, mdpCylinderEvent_def, m]
  have hshift := Measure.markovChainLaw_restrict_map_shift_iterate
    (Measure.dirac (FiniteHistory.histSingleton s)) (M.historyKernel σ) m hA
  rw [hpre, ← mdpPathMeasure_def] at hshift
  have hmarg : (((M.mdpPathMeasure σ s).restrict (mdpCylinderEvent g)).map fun ω ↦ ω m) =
      (M.mdpPathMeasure σ s (mdpCylinderEvent g)) • Measure.dirac g := by
    refine Measure.ext_of_singleton fun h ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton h),
      Measure.restrict_apply' (measurableSet_mdpCylinderEvent g), smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton h), smul_eq_mul]
    rcases Classical.em (h = g) with hh | hh
    · subst hh
      have hinter : (fun ω : ℕ → FiniteHistory S A ↦ ω m) ⁻¹' {h} ∩ mdpCylinderEvent h =
          mdpCylinderEvent h := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          mdpCylinderEvent_def, Set.mem_ofPred_eq, and_self, m]
      simp [hinter]
    · have hinter : (fun ω : ℕ → FiniteHistory S A ↦ ω m) ⁻¹' {h} ∩ mdpCylinderEvent g = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          mdpCylinderEvent_def, Set.mem_empty_iff_false, iff_false, not_and, m]
        intro h1 h2; exact hh (h1.symm.trans h2)
      simp [hinter, Ne.symm hh]
  rw [hmarg] at hshift
  have hsmul : TauCeti.Probability.markovChainLaw
      ((M.mdpPathMeasure σ s (mdpCylinderEvent g)) • Measure.dirac g) (M.historyKernel σ) =
      (M.mdpPathMeasure σ s (mdpCylinderEvent g)) •
        TauCeti.Probability.markovChainLaw (Measure.dirac g) (M.historyKernel σ) := by
    ext B hB
    rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_smul_measure, smul_apply,
      Measure.bind_apply hB (Kernel.aemeasurable _), smul_eq_mul]
  rw [hsmul] at hshift
  have hmap : (fun (ω : ℕ → FiniteHistory S A) (k : ℕ) ↦ mdpSuffixFrom g (ω (m + k))) =
      (fun (ω : ℕ → FiniteHistory S A) (k : ℕ) ↦ mdpSuffixFrom g (ω k)) ∘
        (TauCeti.Probability.shift (FiniteHistory S A))^[m] := by
    funext ω k; simp [TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
  have hm0 : Measurable (fun (ω : ℕ → FiniteHistory S A) (k : ℕ) ↦ mdpSuffixFrom g (ω k)) :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := mdpSuffixFrom g)).comp (measurable_pi_apply k)
  rw [hmap, ← Measure.map_map hm0 (TauCeti.Probability.measurable_shift_iterate m),
    hshift, Measure.map_smul, mdpPathMeasure_dirac_map_mdpSuffixFrom]
  exact hm0.aemeasurable

/-- Decomposition of a finite disjoint union of cylinder prefix events intersected with suffix
events under `M.mdpPathMeasure σ s`. -/
theorem pathMeasure_biUnion_cylinderEvent_inter_suffix
    [Fintype S] [Fintype A] (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (G : Finset (FiniteHistory S A))
    (hdisj : (G : Set (FiniteHistory S A)).PairwiseDisjoint mdpCylinderEvent)
    {B : Set (ℕ → FiniteHistory S A)} (hB : MeasurableSet B) :
    M.mdpPathMeasure σ s
        (⋃ g ∈ G, mdpCylinderEvent g ∩ (fun ω k ↦ mdpSuffixFrom g (ω (g.histLength + k))) ⁻¹' B) =
      ∑ g ∈ G,
        M.mdpPathMeasure σ s (mdpCylinderEvent g) *
          M.mdpPathMeasure (σ.schedResidual g) g.histLast B := by
  have hdisj' : (G : Set (FiniteHistory S A)).PairwiseDisjoint
      (fun g ↦ mdpCylinderEvent g ∩ (fun ω k ↦ mdpSuffixFrom g (ω (g.histLength + k))) ⁻¹' B) :=
    fun g₁ hg₁ g₂ hg₂ hne ↦ (hdisj hg₁ hg₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas' : ∀ g ∈ G, MeasurableSet
      (mdpCylinderEvent g ∩ (fun ω k ↦ mdpSuffixFrom g (ω (g.histLength + k))) ⁻¹' B) := fun g _ ↦
    (measurableSet_mdpCylinderEvent g).inter (hB.preimage (measurable_mdpSuffixFrom g))
  rw [measure_biUnion_finset hdisj' hmeas']
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  calc M.mdpPathMeasure σ s (mdpCylinderEvent g ∩ (fun ω k ↦ mdpSuffixFrom g (ω (g.histLength +
    k))) ⁻¹' B)
      = ((M.mdpPathMeasure σ s).restrict (mdpCylinderEvent g)).map
          (fun ω k ↦ mdpSuffixFrom g (ω (g.histLength + k))) B := by
        rw [Measure.map_apply (measurable_mdpSuffixFrom g) hB,
          Measure.restrict_apply (hB.preimage (measurable_mdpSuffixFrom g)), Set.inter_comm]
    _ = M.mdpPathMeasure σ s (mdpCylinderEvent g) *
          M.mdpPathMeasure (σ.schedResidual g) g.histLast B := by
        rw [pathMeasure_restrict_cylinderEvent_map_suffix, smul_apply, smul_eq_mul]

end SuffixFactorization

/-! ### Fundamental Theorem of End Components -/

section FundamentalTheorem

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- One-step prefix-chain transition relation for valid MDP trajectories. -/
def ValidStep (M : EnabledFiniteMDP S A) (h h' : FiniteHistory S A) : Prop :=
  (M.IsMDPTerminal h.histLast ∧ h' = h) ∨
    ∃ a t, ¬ M.IsMDPTerminal h.histLast ∧ h' = h.histSnoc a t ∧ 0 < M.trans h.histLast a t

/-- Definitional characterization of `EnabledFiniteMDP.ValidStep`. -/
theorem validStep_def (M : EnabledFiniteMDP S A) (h h' : FiniteHistory S A) :
    ValidStep M h h' = ((M.IsMDPTerminal h.histLast ∧ h' = h) ∨
      ∃ a t, ¬ M.IsMDPTerminal h.histLast ∧ h' = h.histSnoc a t ∧ 0 < M.trans h.histLast a t) := by
        rfl

/-- Characterization of `EnabledFiniteMDP.ValidStep`. -/
@[simp] theorem validStep_iff {M : EnabledFiniteMDP S A} {h h' : FiniteHistory S A} :
    ValidStep M h h' ↔ (M.IsMDPTerminal h.histLast ∧ h' = h) ∨
      ∃ a t, ¬ M.IsMDPTerminal h.histLast ∧ h' = h.histSnoc a t ∧ 0 < M.trans h.histLast a t :=
        Iff.rfl

/-- Prefix-chain invariant satisfied almost surely by trajectories from initial state `s`. -/
def ValidTraj (M : EnabledFiniteMDP S A) (s : S) (ω : ℕ → FiniteHistory S A) : Prop :=
  ω 0 = FiniteHistory.histSingleton s ∧ ∀ n : ℕ, ValidStep M (ω n) (ω (n + 1))

/-- Definitional characterization of `EnabledFiniteMDP.ValidTraj`. -/
theorem validTraj_def (M : EnabledFiniteMDP S A) (s : S) (ω : ℕ → FiniteHistory S A) :
    ValidTraj M s ω =
      (ω 0 = FiniteHistory.histSingleton s ∧ ∀ n : ℕ, ValidStep M (ω n) (ω (n + 1))) := by rfl

/-- Characterization of `EnabledFiniteMDP.ValidTraj`. -/
@[simp] theorem validTraj_iff {M : EnabledFiniteMDP S A} {s : S} {ω : ℕ → FiniteHistory S A} :
    ValidTraj M s ω ↔
      ω 0 = FiniteHistory.histSingleton s ∧ ∀ n : ℕ, ValidStep M (ω n) (ω (n + 1)) := Iff.rfl

/-- Almost every trajectory under `M.mdpPathMeasure σ s` satisfies `ValidTraj M s`. -/
theorem validTraj_ae (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    ∀ᵐ ω ∂(M.mdpPathMeasure σ s), ValidTraj M s ω :=
  M.pathMeasure_ae_prefix_chain σ s

/-- Intersecting any event with `{ω | ValidTraj M s ω}` preserves `M.mdpPathMeasure σ s`. -/
theorem measure_eq_measure_inter_validTraj (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (s : S) (E : Set (ℕ → FiniteHistory S A)) :
    M.mdpPathMeasure σ s E = M.mdpPathMeasure σ s (E ∩ {ω | ValidTraj M s ω}) := by
  refine measure_congr ?_
  filter_upwards [validTraj_ae M σ s] with ω hω
  exact ⟨fun h ↦ ⟨h, hω⟩, And.left⟩

private theorem cylZero_of_not_isSchedPath (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S)
    (g : FiniteHistory S A) (hnotSched : ¬ σ.IsSchedPath g) :
    M.mdpPathMeasure σ s (mdpCylinderEvent g) = 0 := by
  by_cases hhead : g.head = s
  · subst hhead
    rw [M.mdpPathMeasure_mdpCylinderEvent]
    have hle : M.pathProb σ g ≤ 0 := by
      by_contra hpos
      exact hnotSched ((M.pathProb_pos_iff_isSchedPath σ g).mp (not_le.mp hpos))
    rw [le_antisymm hle (M.pathProb_nonneg σ g), ENNReal.ofReal_zero]
  · exact M.mdpPathMeasure_mdpCylinderEvent_of_head_ne σ hhead

/-- Every history along a valid trajectory from `s` starts at `s`. -/
theorem validTraj_head {M : EnabledFiniteMDP S A} {s : S} {ω : ℕ → FiniteHistory S A}
    (hω : ValidTraj M s ω) (n : ℕ) : (ω n).head = s := by
  induction n with
  | zero => rw [hω.1, FiniteHistory.head_histSingleton]
  | succ n ih =>
    rcases hω.2 n with ⟨_, hst⟩ | ⟨_, _, _, hsn, _⟩
    · rw [hst, ih]
    · rw [hsn, FiniteHistory.head_histSnoc, ih]

private theorem validTraj_length_le {M : EnabledFiniteMDP S A} {s : S} {ω : ℕ → FiniteHistory S A}
    (hω : ValidTraj M s ω) (n : ℕ) : (ω n).histLength ≤ n := by
  induction n with
  | zero => rw [hω.1, FiniteHistory.histLength_histSingleton]
  | succ n ih =>
    rcases hω.2 n with ⟨_, hst⟩ | ⟨_, _, _, hsn, _⟩
    · rw [hst]; omega
    · rw [hsn, FiniteHistory.histLength_histSnoc]; omega

/-- If no state before step `k` is terminal, then `(ω k).histLength = k`. -/
theorem validTraj_length_eq_of_forall_not_isTerminal {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : ValidTraj M s ω) (k : ℕ)
    (hnt : ∀ j < k, ¬ M.IsMDPTerminal (ω j).histLast) : (ω k).histLength = k := by
  induction k with
  | zero => rw [hω.1, FiniteHistory.histLength_histSingleton]
  | succ k ih =>
    rcases hω.2 k with ⟨ht, _⟩ | ⟨_, _, _, hsn, _⟩
    · exact absurd ht (hnt k (Nat.lt_succ_self k))
    · rw [hsn, FiniteHistory.histLength_histSnoc, ih fun j hj ↦ hnt j (Nat.lt_succ_of_lt hj)]

/-- Once a valid trajectory reaches a terminal state at step `n`, it stutters forever. -/
theorem validTraj_stutter {M : EnabledFiniteMDP S A} {s : S} {ω : ℕ → FiniteHistory S A}
    (hω : ValidTraj M s ω) {n m : ℕ} (ht : M.IsMDPTerminal (ω n).histLast) (hnm : n ≤ m) :
    ω m = ω n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    have htm : M.IsMDPTerminal (ω m).histLast := by rw [ih]; exact ht
    rcases hω.2 m with ⟨_, hst⟩ | ⟨_, _, hntm, _⟩
    · rw [hst, ih]
    · exact absurd htm hntm

private theorem validTraj_at_length {M : EnabledFiniteMDP S A} {s : S} {ω : ℕ → FiniteHistory S A}
    (hω : ValidTraj M s ω) (n : ℕ) : ω (ω n).histLength = ω n := by
  induction n with
  | zero => rw [hω.1, FiniteHistory.histLength_histSingleton, ← hω.1]
  | succ n ih =>
    rcases hω.2 n with ⟨_, hst⟩ | ⟨a, t, hnt, hsn, _⟩
    · rw [hst, ih]
    · have hlen : (ω n).histLength = n :=
        validTraj_length_eq_of_forall_not_isTerminal hω n fun j hj ht ↦
          hnt (by rw [validTraj_stutter hω ht (Nat.le_of_lt hj)]; exact ht)
      rw [hsn, FiniteHistory.histLength_histSnoc, hlen, ← hsn]

/-- When `(ω n).histLength = n`, every earlier history `ω k` (`k ≤ n`) equals `(ω n).histTake k`. -/
theorem validTraj_take_of_length_eq {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : ValidTraj M s ω) :
    ∀ {n k : ℕ}, (ω n).histLength = n → k ≤ n → ω k = (ω n).histTake k
  | 0, k, _, hk => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [FiniteHistory.histTake_zero, hω.1, FiniteHistory.head_histSingleton]
  | n + 1, k, hlen, hk => by
    rcases hω.2 n with ⟨_, hst⟩ | ⟨a, t, _, hsn, _⟩
    · have hle := validTraj_length_le hω n; rw [hst] at hlen; omega
    · have hlen_n : (ω n).histLength = n := by
        rw [hsn, FiniteHistory.histLength_histSnoc] at hlen; omega
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · conv_rhs => arg 2; rw [← hlen]
        exact (FiniteHistory.histTake_histLength (ω (n + 1))).symm
      · rw [hsn, FiniteHistory.histTake_histSnoc_of_le _ _ _ (by omega)]
        exact validTraj_take_of_length_eq hω hlen_n (Nat.lt_succ_iff.mp hlt)

private theorem validTraj_mk_ofFn {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : ValidTraj M s ω) (n : ℕ) :
    (⟨s, List.ofFn fun i : Fin (ω n).histLength ↦ (ω n).steps[i.1]'(by
      rw [← FiniteHistory.histLength_def]; exact i.2)⟩ : FiniteHistory S A) = ω n := by
  refine FiniteHistory.ext (validTraj_head hω n).symm
    (List.ext_getElem (by simp [FiniteHistory.histLength_def]) ?_)
  intro i _ _; simp

omit [Fintype S] [Fintype A] in
/-- Cylinder events of distinct histories of equal length are pairwise disjoint. -/
theorem pairwiseDisjoint_cylinderEvent_of_length_eq
    {G : Finset (FiniteHistory S A)} {L : ℕ} (hlen : ∀ g ∈ G, g.histLength = L) :
    (G : Set (FiniteHistory S A)).PairwiseDisjoint mdpCylinderEvent := by
  intro g₁ hg₁ g₂ hg₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω hc1 hc2
  rw [mem_mdpCylinderEvent_iff, hlen g₁ hg₁] at hc1
  rw [mem_mdpCylinderEvent_iff, hlen g₂ hg₂] at hc2
  exact hne (hc1.symm.trans hc2)

/-- Almost surely under `M.mdpPathMeasure σ s`, every prefix `ω n` is a valid scheduler path. -/
theorem pathMeasure_ae_isSchedPath (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    ∀ᵐ ω ∂(M.mdpPathMeasure σ s), ∀ n : ℕ, σ.IsSchedPath (ω n) := by
  rw [ae_all_iff]
  intro n
  classical
  let BadN : Finset (FiniteHistory S A) :=
    (Finset.biUnion (Finset.range (n + 1)) fun L ↦
      Finset.univ.image fun f : Fin L → A × S ↦
        (⟨s, List.ofFn f⟩ : FiniteHistory S A)).filter
      fun g ↦ ¬ σ.IsSchedPath g
  have hsub : {ω : ℕ → FiniteHistory S A | ¬ σ.IsSchedPath (ω n)} ∩ {ω | ValidTraj M s ω} ⊆
      ⋃ g ∈ BadN, mdpCylinderEvent g := by
    rintro ω ⟨hnot, hvalid⟩
    have hlenLe := validTraj_length_le hvalid n
    let L := (ω n).histLength
    let f : Fin L → A × S := fun i ↦ (ω n).steps[i.1]'(by
      rw [← FiniteHistory.histLength_def]; exact i.2)
    have hωEq := validTraj_mk_ofFn hvalid n
    have hmem : ω n ∈ BadN := by
      rw [← hωEq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨L, Finset.mem_range.mpr (Nat.lt_succ_of_le hlenLe),
          Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩⟩, ?_⟩
      rwa [hωEq]
    exact Set.mem_biUnion hmem
      (by rw [mem_mdpCylinderEvent_iff]; exact validTraj_at_length hvalid n)
  have hnull : M.mdpPathMeasure σ s {ω | ¬ σ.IsSchedPath (ω n)} = 0 := by
    rw [measure_eq_measure_inter_validTraj, ← nonpos_iff_eq_zero]
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
    exact Finset.sum_eq_zero fun g hg ↦
      cylZero_of_not_isSchedPath M σ s g (Finset.mem_filter.mp hg).2
  exact ae_iff.mpr hnull

/-- If `ω g.histLength = g`, every subsequent state `ω (g.histLength + k)` factors as `g.histAppend
ζ`. -/
theorem validTraj_append_of_cylinder {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : ValidTraj M s ω) {g : FiniteHistory S A}
    (hcyl : ω g.histLength = g) (k : ℕ) :
    ∃ ζ : FiniteHistory S A, ζ.head = g.histLast ∧ ω (g.histLength + k) = g.histAppend ζ := by
  induction k with
  | zero =>
    refine ⟨FiniteHistory.histSingleton g.histLast, FiniteHistory.head_histSingleton _, ?_⟩
    rw [Nat.add_zero, hcyl]; ext <;> simp
  | succ k ih =>
    rcases ih with ⟨ζ, hζ, heq⟩
    rcases hω.2 (g.histLength + k) with ⟨_, hstut⟩ | ⟨a, t, _, hsnoc, _⟩
    · refine ⟨ζ, hζ, ?_⟩
      rw [← Nat.add_assoc, hstut, heq]
    · refine ⟨ζ.histSnoc a t, by simpa using hζ, ?_⟩
      rw [← Nat.add_assoc, hsnoc, heq]; ext <;> simp

private theorem validTraj_snoc_of_takesSA {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : ValidTraj M s ω) {n : ℕ} {u : S} {a : A}
    (htake : takesSA ω n u a) :
    ∃ t : S, ¬ M.IsMDPTerminal u ∧ ω (n + 1) = (ω n).histSnoc a t ∧ 0 < M.trans u a t := by
  rcases htake with ⟨hlen, hlast, hstep⟩
  rcases hω.2 n with ⟨_, hstut⟩ | ⟨a', t, hnt, hsnoc, hpos⟩
  · rw [hstut] at hstep
    have hnone : (ω n).steps[n]? = none :=
      List.getElem?_eq_none (by rw [← FiniteHistory.histLength_def, hlen])
    simp [hnone] at hstep
  · rw [hsnoc, FiniteHistory.steps_histSnoc,
      List.getElem?_append_right (by rw [← FiniteHistory.histLength_def, hlen])] at hstep
    simp only [← FiniteHistory.histLength_def, hlen, Nat.sub_self, List.getElem?_cons_zero,
      Option.map_some] at hstep
    have ha : a' = a := Option.some.inj hstep
    subst ha
    rw [hlast] at hnt hpos
    exact ⟨t, hnt, hsnoc, hpos⟩

private theorem validTraj_takesSA_snoc {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : ValidTraj M s ω) {n : ℕ}
    (hnt : ¬ M.IsMDPTerminal (ω n).histLast) :
    ∃ a t, takesSA ω n (ω n).histLast a ∧ ω (n + 1) = (ω n).histSnoc a t ∧
      0 < M.trans (ω n).histLast a t := by
  have hlen : (ω n).histLength = n :=
    validTraj_length_eq_of_forall_not_isTerminal hω n fun j hj ht ↦
      hnt (by rw [validTraj_stutter hω ht (Nat.le_of_lt hj)]; exact ht)
  rcases hω.2 n with ⟨ht, _⟩ | ⟨a, t, _, hsnoc, hpos⟩
  · exact absurd ht hnt
  · refine ⟨a, t, ⟨hlen, rfl, ?_⟩, hsnoc, hpos⟩
    rw [hsnoc, FiniteHistory.steps_histSnoc,
      List.getElem?_append_right (by rw [← FiniteHistory.histLength_def, hlen])]
    simp [← FiniteHistory.histLength_def, hlen]

private def BadEvent (u : S) (a : A) (t : S) (N k : ℕ) : Set (ℕ → FiniteHistory S A) :=
  {ω | (∀ m ≥ N, (ω m).histLast ≠ t) ∧
    ∃ f : Fin k → ℕ, (∀ i, N ≤ f i) ∧ StrictMono f ∧ ∀ i, takesSA ω (f i) u a}

omit [Fintype S] [Fintype A] in
private theorem measurableSet_badEvent (u : S) (a : A) (t : S) (N k : ℕ) :
    MeasurableSet (BadEvent u a t N k) := by
  have hEq : BadEvent u a t N k =
      (⋂ m : ℕ, ⋂ (_ : N ≤ m), (fun ω : ℕ → FiniteHistory S A ↦ ω m) ⁻¹' {h | h.histLast ≠ t}) ∩
        ⋃ f : Fin k → ℕ, ⋃ (_ : (∀ i, N ≤ f i) ∧ StrictMono f),
          ⋂ i : Fin k, {ω | takesSA ω (f i) u a} := by
    ext ω
    simp only [BadEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, ge_iff_le,
      Set.mem_preimage, Set.mem_iUnion, exists_prop]
    tauto
  rw [hEq]
  refine (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    (measurable_pi_apply m) MeasurableSet.of_discrete).inter ?_
  exact MeasurableSet.iUnion fun f ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun i ↦ measurableSet_takesSA (f i) u a

private def FirstHit (u : S) (a : A) (N n : ℕ) : Set (ℕ → FiniteHistory S A) :=
  {ω | N ≤ n ∧ (∀ m, N ≤ m → m < n → ¬ takesSA ω m u a) ∧ takesSA ω n u a}

omit [Fintype S] [Fintype A] in
private theorem firstHit_pairwiseDisjoint (u : S) (a : A) (N : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (FirstHit u a N) := by
  intro n₁ _ n₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro ω ⟨hN₁, hmin₁, ht₁⟩ ⟨hN₂, hmin₂, ht₂⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact hmin₂ n₁ hN₁ hlt ht₁
  · exact hne rfl
  · exact hmin₁ n₂ hN₂ hgt ht₂

omit [Fintype S] [Fintype A] in
private theorem measurableSet_firstHit (u : S) (a : A) (N n : ℕ) :
    MeasurableSet (FirstHit u a N n) := by
  by_cases hNn : N ≤ n
  · have hEq : FirstHit u a N n =
        (⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ (_ : m < n), {ω | takesSA ω m u a}ᶜ) ∩
          {ω | takesSA ω n u a} := by
      ext ω; simp [FirstHit, hNn]
    rw [hEq]
    exact (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_takesSA m u a).compl).inter (measurableSet_takesSA n u a)
  · have hEq : FirstHit u a N n = ∅ := by ext ω; simp [FirstHit, hNn]
    rw [hEq]; exact MeasurableSet.empty

private def IsFirstHitHist (u : S) (a : A) (N n : ℕ) (h : FiniteHistory S A) : Prop :=
  h.histLength = n ∧ h.histLast = u ∧
    ∀ m, N ≤ m → m < n → ¬ ((h.histTake m).histLast = u ∧ h.steps[m]?.map Prod.fst = some a)

private theorem validTraj_infOftenSA_props {M : EnabledFiniteMDP S A} {s : S}
    {ω : ℕ → FiniteHistory S A} (hω : ValidTraj M s ω) (hinf : isInfiniteRun ω) :
    (infOftenSA ω).Nonempty ∧
      (∀ p ∈ infOftenSA ω, p.2 ∈ M.enabled p.1) ∧
      (∀ u ∈ ecStates (infOftenSA ω), ∀ v ∈ ecStates (infOftenSA ω),
        Relation.ReflTransGen (M.ECStepRel (infOftenSA ω)) u v) := by
  classical
  have hnt : ∀ n : ℕ, ¬ M.IsMDPTerminal (ω n).histLast := by
    intro n ht
    have heq := validTraj_stutter hω ht (Nat.le_succ n)
    have h1 := hinf (n + 1); have h0 := hinf n; rw [heq, h0] at h1; omega
  have hexStep : ∀ n : ℕ, ∃ a t, takesSA ω n (ω n).histLast a ∧
      ω (n + 1) = (ω n).histSnoc a t ∧ 0 < M.trans (ω n).histLast a t :=
    fun n ↦ validTraj_takesSA_snoc hω (hnt n)
  let actSeq : ℕ → A := fun n ↦ (hexStep n).choose
  have hactSpec : ∀ n : ℕ, ∃ t, takesSA ω n (ω n).histLast (actSeq n) ∧
      ω (n + 1) = (ω n).histSnoc (actSeq n) t ∧ 0 < M.trans (ω n).histLast (actSeq n) t :=
    fun n ↦ (hexStep n).choose_spec
  let pairSeq : ℕ → S × A := fun n ↦ ((ω n).histLast, actSeq n)
  have hinfMem : ∀ p : S × A, p ∈ infOftenSA ω ↔ (pairSeq ⁻¹' {p}).Infinite := by
    intro p
    rw [mem_infOftenSA_iff, Filter.frequently_atTop]
    constructor
    · intro hfreq
      refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
      obtain ⟨n, hn, htake⟩ := hfreq (N + 1)
      obtain ⟨_, htakeAct, _, _⟩ := hactSpec n
      refine ⟨n, ?_, by omega⟩
      ext
      · exact htake.2.1
      · have h1 := htake.2.2; have h2 := htakeAct.2.2; rw [h1] at h2
        exact Option.some.inj h2.symm
    · intro hinfSet N
      obtain ⟨n, hn, hge⟩ := hinfSet.exists_gt N
      obtain ⟨_, htakeAct, _, _⟩ := hactSpec n
      refine ⟨n, le_of_lt hge, htakeAct.1, congrArg Prod.fst hn, ?_⟩
      have hp2 : actSeq n = p.2 := congrArg Prod.snd hn
      rw [← hp2]; exact htakeAct.2.2
  have hnonempty : (infOftenSA ω).Nonempty := by
    obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber pairSeq
    exact ⟨p, (hinfMem p).mpr (Set.infinite_coe_iff.mp hp)⟩
  have henabled : ∀ p ∈ infOftenSA ω, p.2 ∈ M.enabled p.1 := by
    intro p hp
    obtain ⟨n, _, htake⟩ := (Filter.frequently_atTop.mp (mem_infOftenSA_iff.mp hp)) 0
    rcases validTraj_snoc_of_takesSA hω htake with ⟨_, _, _, hpos⟩
    exact M.trans_pos_imp_mem_enabled hpos
  let BadPairs := Finset.univ.filter fun p : S × A ↦ p ∉ infOftenSA ω
  have hfinEach : ∀ p ∈ BadPairs, ∃ Np : ℕ, ∀ n ≥ Np, pairSeq n ≠ p := by
    intro p hp
    have hnot : p ∉ infOftenSA ω := (Finset.mem_filter.mp hp).2
    rw [hinfMem, Set.not_infinite] at hnot
    by_cases hemp : (pairSeq ⁻¹' {p}).Nonempty
    · have hfinPos : hnot.toFinset.Nonempty := by
        rcases hemp with ⟨n, hn⟩; exact ⟨n, hnot.mem_toFinset.mpr hn⟩
      refine ⟨hnot.toFinset.max' hfinPos + 1, fun n hn heq ↦ ?_⟩
      have hle := Finset.le_max' _ n (hnot.mem_toFinset.mpr heq)
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine ⟨0, fun n _ heq ↦ ?_⟩
      have : n ∈ pairSeq ⁻¹' {p} := heq
      rw [hemp] at this; exact this
  choose Np hNp using hfinEach
  let N0 := BadPairs.sup fun p ↦ if h : p ∈ BadPairs then Np p h else 0
  have hN : ∀ n ≥ N0, pairSeq n ∈ infOftenSA ω := by
    intro n hn
    by_contra hnot
    have hmem : pairSeq n ∈ BadPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle : Np (pairSeq n) hmem ≤ N0 := by
      have hs := Finset.le_sup (f := fun p ↦ if h : p ∈ BadPairs then Np p h else 0) hmem
      simpa [hmem] using hs
    exact hNp (pairSeq n) hmem n (le_trans hle hn) rfl
  have hconn : ∀ u ∈ ecStates (infOftenSA ω), ∀ v ∈ ecStates (infOftenSA ω),
      Relation.ReflTransGen (M.ECStepRel (infOftenSA ω)) u v := by
    intro u hu v hv
    rcases (mem_ecStates_iff.mp hu) with ⟨au, hau⟩
    rcases (mem_ecStates_iff.mp hv) with ⟨av, hav⟩
    obtain ⟨n₁, hn₁, htake₁⟩ := (Filter.frequently_atTop.mp (mem_infOftenSA_iff.mp hau)) N0
    obtain ⟨n₂, hn₂, htake₂⟩ := (Filter.frequently_atTop.mp (mem_infOftenSA_iff.mp hav)) (n₁ + 1)
    suffices hreach : ∀ k : ℕ,
        Relation.ReflTransGen (M.ECStepRel (infOftenSA ω)) (ω n₁).histLast (ω (n₁ + k)).histLast by
      have hk := hreach (n₂ - n₁)
      rw [Nat.add_sub_of_le (by omega), htake₁.2.1, htake₂.2.1] at hk
      exact hk
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.trans (Relation.ReflTransGen.single ?_)
      have hpair : pairSeq (n₁ + k) ∈ infOftenSA ω := hN (n₁ + k) (by omega)
      obtain ⟨t, _, hsnoc, hpos⟩ := hactSpec (n₁ + k)
      rw [← Nat.add_assoc, hsnoc, FiniteHistory.histLast_histSnoc]
      exact (M.ecStepRel_iff).mpr ⟨actSeq (n₁ + k), hpair, hpos⟩
  exact ⟨hnonempty, henabled, hconn⟩

private theorem pathMeasure_badEvent_le
    (M : EnabledFiniteMDP S A) (u : S) (a : A) (t : S) (k : ℕ) :
    ∀ (σ : MDPScheduler M) (s : S) (N : ℕ),
      M.mdpPathMeasure σ s (BadEvent u a t N k) ≤ ENNReal.ofReal ((1 - M.trans u a t) ^ k) := by
  have hp1 : M.trans u a t ≤ 1 := M.trans_le_one u a t
  have h1p0 : 0 ≤ 1 - M.trans u a t := sub_nonneg.mpr hp1
  induction k with
  | zero => intro σ s N; simp only [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  | succ k ih =>
    intro σ s N
    let μ := M.mdpPathMeasure σ s
    have hsub : BadEvent u a t N (k + 1) ∩ {ω | ValidTraj M s ω} ⊆
        ⋃ n ∈ Set.Ici N,
          FirstHit u a N n ∩ {ω | (ω (n + 1)).histLast ≠ t} ∩ BadEvent u a t (n + 1) k := by
      rintro ω ⟨⟨hnoT, f, hfN, hfMono, hfTake⟩, _⟩
      have hex : ∃ n, N ≤ n ∧ takesSA ω n u a := ⟨f 0, hfN 0, hfTake 0⟩
      classical
      let n₀ := Nat.find hex
      have hn₀ : N ≤ n₀ ∧ takesSA ω n₀ u a := Nat.find_spec hex
      have hmin : ∀ m, N ≤ m → m < n₀ → ¬ takesSA ω m u a := fun m hm hlt htake ↦
        Nat.find_min hex hlt ⟨hm, htake⟩
      have hf0 : n₀ ≤ f 0 := Nat.find_min' hex ⟨hfN 0, hfTake 0⟩
      refine Set.mem_biUnion (Set.mem_Ici.mpr hn₀.1) ?_
      refine ⟨⟨⟨hn₀.1, hmin, hn₀.2⟩, hnoT (n₀ + 1) (by omega)⟩, ?_⟩
      refine ⟨fun m hm ↦ hnoT m (by omega), fun i : Fin k ↦ f i.succ, ?_, ?_, ?_⟩
      · intro i; dsimp only; have hlt : f 0 < f i.succ := hfMono (Fin.succ_pos i); omega
      · intro i j hij; exact hfMono (Fin.succ_lt_succ_iff.mpr hij)
      · intro i; exact hfTake i.succ
    rw [measure_eq_measure_inter_validTraj]
    have hUnion : (⋃ n ∈ Set.Ici N,
        FirstHit u a N n ∩ {ω | (ω (n + 1)).histLast ≠ t} ∩ BadEvent u a t (n + 1) k) =
        ⋃ n : ℕ, if N ≤ n then
          FirstHit u a N n ∩ {ω | (ω (n + 1)).histLast ≠ t} ∩ BadEvent u a t (n + 1) k
        else ∅ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_Ici, exists_prop]
      exact ⟨fun ⟨n, hNn, h⟩ ↦ ⟨n, by simp [hNn, h]⟩,
        fun ⟨n, h⟩ ↦ by by_cases hNn : N ≤ n <;> simp_all⟩
    calc μ (BadEvent u a t N (k + 1) ∩ {ω | ValidTraj M s ω})
        ≤ μ (⋃ n ∈ Set.Ici N,
            FirstHit u a N n ∩ {ω | (ω (n + 1)).histLast ≠ t} ∩ BadEvent u a t (n + 1) k) :=
          measure_mono hsub
      _ ≤ ∑' n : ℕ, μ (if N ≤ n then
            FirstHit u a N n ∩ {ω | (ω (n + 1)).histLast ≠ t} ∩ BadEvent u a t (n + 1) k
          else ∅) := by rw [hUnion]; exact measure_iUnion_le _
      _ ≤ ∑' n : ℕ, (μ (if N ≤ n then FirstHit u a N n else ∅) *
            ENNReal.ofReal (1 - M.trans u a t)) * ENNReal.ofReal ((1 - M.trans u a t) ^ k) := by
          refine tsum_le_tsum fun n ↦ ?_
          by_cases hNn : N ≤ n
          · simp only [hNn, ↓reduceIte]
            classical
            let Hn : Finset (FiniteHistory S A) :=
              (Finset.univ.image fun f : Fin n → A × S ↦
                (⟨s, List.ofFn f⟩ : FiniteHistory S A)).filter fun h ↦ IsFirstHitHist u a N n h
            let G : Finset (FiniteHistory S A) :=
              (Hn ×ˢ Finset.univ.filter (· ≠ t)).image fun p ↦ p.1.histSnoc a p.2
            have hGlen : ∀ g ∈ G, g.histLength = n + 1 := by
              intro g hg; rcases Finset.mem_image.mp hg with ⟨⟨h, t'⟩, hp, rfl⟩
              rw [FiniteHistory.histLength_histSnoc,
                (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2.1]
            have hdecomp : FirstHit u a N n ∩ {ω | (ω (n + 1)).histLast ≠ t} ∩
                BadEvent u a t (n + 1) k ∩ {ω | ValidTraj M s ω} ⊆
                ⋃ g ∈ G, mdpCylinderEvent g ∩
                  (fun ω k' ↦ mdpSuffixFrom g (ω (g.histLength + k'))) ⁻¹' BadEvent u a t 0 k := by
              rintro ω ⟨⟨⟨⟨_, hmin, htake⟩, hneT⟩, hnoT, f, hfN, hfMono, hfTake⟩, hvalid⟩
              obtain ⟨t', _, hsnoc, _⟩ := validTraj_snoc_of_takesSA hvalid htake
              have hlen : (ω n).histLength = n := htake.1
              have hstepslen : (ω n).steps.length = n := by
                simpa [FiniteHistory.histLength_def] using hlen
              let f₀ : Fin n → A × S := fun i ↦ (ω n).steps[i.1]'(by omega)
              have hωnEq : (⟨s, List.ofFn f₀⟩ : FiniteHistory S A) = ω n := by
                refine FiniteHistory.ext (validTraj_head hvalid n).symm
                  (List.ext_getElem (by simp [hstepslen]) ?_)
                intro i _ _; simp [f₀]
              have hfirstH : IsFirstHitHist u a N n (ω n) := by
                refine ⟨hlen, htake.2.1, fun m hm hlt hpair ↦ hmin m hm hlt ?_⟩
                have htake_m := validTraj_take_of_length_eq hvalid hlen (Nat.le_of_lt hlt)
                have htake_m1 := validTraj_take_of_length_eq hvalid hlen (Nat.succ_le_of_lt hlt)
                refine ⟨?_, ?_, ?_⟩
                · rw [htake_m, FiniteHistory.histLength_def, FiniteHistory.steps_histTake,
                    List.length_take, hstepslen]; exact Nat.min_eq_left (by omega)
                · rw [htake_m]; exact hpair.1
                · rw [htake_m1, FiniteHistory.steps_histTake,
                    List.getElem?_take_of_lt (Nat.lt_succ_self m)]
                  exact hpair.2
              have hmemHn : ω n ∈ Hn := by
                rw [← hωnEq]
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_image.mpr ⟨f₀, Finset.mem_univ f₀, rfl⟩, by rwa [hωnEq]⟩
              have ht'ne : t' ≠ t := by
                have hne' : (ω (n + 1)).histLast ≠ t := hneT
                rw [hsnoc, FiniteHistory.histLast_histSnoc] at hne'; exact hne'
              have hmemG : ω (n + 1) ∈ G := Finset.mem_image.mpr ⟨(ω n, t'),
                Finset.mem_product.mpr ⟨hmemHn, Finset.mem_filter.mpr ⟨Finset.mem_univ t', ht'ne⟩⟩,
                hsnoc.symm⟩
              have hglen : (ω (n + 1)).histLength = n + 1 := by
                rw [hsnoc, FiniteHistory.histLength_histSnoc, hlen]
              have hcyl : ω (ω (n + 1)).histLength = ω (n + 1) := by rw [hglen]
              have happ := validTraj_append_of_cylinder hvalid hcyl
              refine Set.mem_biUnion hmemG ⟨by rw [mem_mdpCylinderEvent_iff]; exact hcyl, ?_⟩
              refine ⟨fun m _ ↦ ?_, fun i ↦ f i - (n + 1), fun _ ↦ Nat.zero_le _, ?_, ?_⟩
              · rcases happ m with ⟨ζ, hζ, heq⟩
                have hlastEq :
                    (mdpSuffixFrom (ω (n + 1)) (ω ((ω (n + 1)).histLength + m))).histLast =
                    (ω ((ω (n + 1)).histLength + m)).histLast := by
                  rw [heq, mdpSuffixFrom_histAppend hζ,
                    FiniteHistory.histLast_histAppend_eq _ ζ hζ.symm]
                rw [hlastEq, hglen]; exact hnoT (n + 1 + m) (by omega)
              · intro i j hij
                have hfi := hfN i; have hfj := hfN j; have hlt := hfMono hij
                exact Nat.sub_lt_sub_right hfi hlt
              · intro i
                have hfi : n + 1 ≤ f i := hfN i
                have hfeq : (ω (n + 1)).histLength + (f i - (n + 1)) = f i := by omega
                rcases happ (f i - (n + 1)) with ⟨ζ₀, hζ₀, heq₀⟩
                rcases happ (f i - (n + 1) + 1) with ⟨ζ₁, hζ₁, heq₁⟩
                have htk' : takesSA ω ((ω (n + 1)).histLength + (f i - (n + 1))) u a := by
                  rw [hfeq]; exact hfTake i
                rcases htk' with ⟨hlen₀, hlast₀, hstep₀⟩
                refine ⟨?_, ?_, ?_⟩
                · dsimp only; rw [heq₀, mdpSuffixFrom_histAppend hζ₀]
                  rw [heq₀, FiniteHistory.histLength_histAppend] at hlen₀; omega
                · dsimp only; rw [heq₀, mdpSuffixFrom_histAppend hζ₀,
                    ← FiniteHistory.histLast_histAppend_eq _ ζ₀ hζ₀.symm, ← heq₀]; exact hlast₀
                · dsimp only; rw [heq₁, mdpSuffixFrom_histAppend hζ₁]
                  rw [Nat.add_assoc (ω (n + 1)).histLength, heq₁, FiniteHistory.steps_histAppend,
                    List.getElem?_append_right (by simp [FiniteHistory.histLength_def])] at hstep₀
                  simpa [FiniteHistory.histLength_def] using hstep₀
            have hsumCyl : (∑ g ∈ G, μ (mdpCylinderEvent g)) ≤
                μ (FirstHit u a N n) * ENNReal.ofReal (1 - M.trans u a t) := by
              have hHnSub : (⋃ h ∈ Hn, ⋃ t' : S, mdpCylinderEvent (h.histSnoc a t')) ∩
                  {ω | ValidTraj M s ω} ⊆ FirstHit u a N n := by
                rintro ω ⟨hmem, hvalid⟩
                rcases Set.mem_iUnion₂.mp hmem with ⟨h, hh, hmem2⟩
                rcases Set.mem_iUnion.mp hmem2 with ⟨t', hcyl⟩
                rcases Finset.mem_filter.mp hh with ⟨_, hlen, hlast, hminH⟩
                rw [mem_mdpCylinderEvent_iff, FiniteHistory.histLength_histSnoc, hlen] at hcyl
                have hωn : ω n = h := by
                  have ht := validTraj_take_of_length_eq hvalid
                    (by rw [hcyl, FiniteHistory.histLength_histSnoc, hlen]) (Nat.le_succ n)
                  change ω n = (ω (n + 1)).histTake n at ht
                  rw [ht, hcyl, ← hlen, FiniteHistory.histTake_histSnoc_of_le _ _ _ le_rfl,
                    FiniteHistory.histTake_histLength]
                refine ⟨hNn, fun m hm hlt htake ↦ hminH m hm hlt ?_, ?_⟩
                · have hωm := validTraj_take_of_length_eq hvalid
                    (by rw [hωn, hlen]) (Nat.le_of_lt hlt)
                  have hωm1 := validTraj_take_of_length_eq hvalid
                    (by rw [hωn, hlen]) (Nat.succ_le_of_lt hlt)
                  rcases htake with ⟨_, hlastM, hstepM⟩
                  rw [hωm, hωn] at hlastM
                  rw [hωm1, hωn, FiniteHistory.steps_histTake,
                    List.getElem?_take_of_lt (Nat.lt_succ_self m)] at hstepM
                  exact ⟨hlastM, hstepM⟩
                · refine ⟨by rw [hωn, hlen], by rw [hωn, hlast], ?_⟩
                  rw [hcyl, FiniteHistory.steps_histSnoc,
                    List.getElem?_append_right (by rw [← FiniteHistory.histLength_def, hlen])]
                  simp [← FiniteHistory.histLength_def, hlen]
              have hdisjPairs : (↑(Hn ×ˢ (Finset.univ : Finset S)) :
                  Set (FiniteHistory S A × S)).PairwiseDisjoint
                  fun p : FiniteHistory S A × S ↦ mdpCylinderEvent (p.1.histSnoc a p.2) := by
                intro p₁ h1 p₂ h2 hne; rw [Function.onFun, Set.disjoint_left]; intro ω hc1 hc2
                have hl1 := (Finset.mem_filter.mp
                  (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1).2.1
                have hl2 := (Finset.mem_filter.mp
                  (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1).2.1
                rw [mem_mdpCylinderEvent_iff, FiniteHistory.histLength_histSnoc, hl1] at hc1
                rw [mem_mdpCylinderEvent_iff, FiniteHistory.histLength_histSnoc, hl2] at hc2
                have heq := FiniteHistory.histSnoc_inj.mp (hc1.symm.trans hc2)
                exact hne (Prod.ext heq.1 heq.2.2)
              have hAll : (∑ h ∈ Hn, ∑ t' : S, μ (mdpCylinderEvent (h.histSnoc a t'))) ≤
                  μ (FirstHit u a N n) := by
                rw [← Finset.sum_product',
                  ← measure_biUnion_finset hdisjPairs (fun _ _ ↦ measurableSet_mdpCylinderEvent _),
                  measure_eq_measure_inter_validTraj]
                refine measure_mono fun ω ⟨hmem, hvalid⟩ ↦ ?_
                rcases Set.mem_iUnion₂.mp hmem with ⟨⟨h, t'⟩, hp, hcyl⟩
                have hh : h ∈ Hn := (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1
                exact hHnSub ⟨Set.mem_biUnion hh (Set.mem_iUnion.mpr ⟨t', hcyl⟩), hvalid⟩
              have hSingle : ∀ h ∈ Hn,
                  (∑ t' ∈ Finset.univ.filter (· ≠ t), μ (mdpCylinderEvent (h.histSnoc a t'))) ≤
                  (∑ t' : S, μ (mdpCylinderEvent (h.histSnoc a t'))) *
                    ENNReal.ofReal (1 - M.trans u a t) := by
                intro h hh
                rcases Finset.mem_filter.mp hh with ⟨himg, _, hlast, _⟩
                rcases Finset.mem_image.mp himg with ⟨f, _, rfl⟩
                let h₀ : FiniteHistory S A := ⟨s, List.ofFn f⟩
                have hcylEq : ∀ t' : S, μ (mdpCylinderEvent (h₀.histSnoc a t')) =
                    ENNReal.ofReal (M.pathProb σ h₀) *
                      (σ.choose h₀ a * ENNReal.ofReal (M.trans u a t')) := by
                  intro t'
                  have h0 : M.mdpPathMeasure σ s (mdpCylinderEvent (h₀.histSnoc a t')) =
                      ENNReal.ofReal (M.pathProb σ (h₀.histSnoc a t')) := by
                    have hh : (h₀.histSnoc a t').head = s := by simp [h₀]
                    rw [← hh, M.mdpPathMeasure_mdpCylinderEvent σ]
                  dsimp only [μ]
                  rw [h0, pathProb_snoc, hlast,
                    ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg σ _) ENNReal.toReal_nonneg),
                    ENNReal.ofReal_mul (M.pathProb_nonneg σ _),
                    ENNReal.ofReal_toReal
                      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)),
                    mul_assoc]
                change (∑ t' ∈ Finset.univ.filter (· ≠
                  t), μ (mdpCylinderEvent (h₀.histSnoc a t'))) ≤
                  (∑ t' : S, μ (mdpCylinderEvent (h₀.histSnoc a t'))) *
                    ENNReal.ofReal (1 - M.trans u a t)
                simp_rw [hcylEq]
                rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
                  ← ENNReal.ofReal_sum_of_nonneg (fun t' _ ↦ M.trans_nonneg u a t'),
                  ← ENNReal.ofReal_sum_of_nonneg (fun t' _ ↦ M.trans_nonneg u a t'),
                  ← mul_assoc (ENNReal.ofReal (M.pathProb σ h₀))]
                rcases M.trans_sum_zero_or_one u a with hz | ho
                · have hz' : ∑ t' ∈ Finset.univ.filter (· ≠ t), M.trans u a t' = 0 :=
                    le_antisymm
                      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                        (fun _ _ _ ↦ M.trans_nonneg u a _)).trans_eq hz)
                      (Finset.sum_nonneg fun _ _ ↦ M.trans_nonneg u a _)
                  rw [hz, hz']; simp
                · have hsplit : (∑ t' ∈ Finset.univ.filter (· ≠ t), M.trans u a t') +
                      M.trans u a t = ∑ t' : S, M.trans u a t' := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), add_comm]
                    congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext x; simp
                  have hsubEq : ∑ t' ∈ Finset.univ.filter (· ≠ t), M.trans u a t' =
                      1 - M.trans u a t := by linarith
                  rw [ho, hsubEq, ENNReal.ofReal_one, mul_one]
              have hGeq : (∑ g ∈ G, μ (mdpCylinderEvent g)) =
                  ∑ h ∈ Hn, ∑ t' ∈ Finset.univ.filter (· ≠
                    t), μ (mdpCylinderEvent (h.histSnoc a t')) := by
                rw [Finset.sum_image, Finset.sum_product]
                intro p₁ _ p₂ _ heq; have hsn := FiniteHistory.histSnoc_inj.mp heq
                exact Prod.ext hsn.1 hsn.2.2
              rw [hGeq]
              calc (∑ h ∈ Hn, ∑ t' ∈ Finset.univ.filter (· ≠
                t), μ (mdpCylinderEvent (h.histSnoc a t')))
                  ≤ ∑ h ∈ Hn, (∑ t' : S, μ (mdpCylinderEvent (h.histSnoc a t'))) *
                      ENNReal.ofReal (1 - M.trans u a t) := Finset.sum_le_sum hSingle
                _ = (∑ h ∈ Hn, ∑ t' : S, μ (mdpCylinderEvent (h.histSnoc a t'))) *
                      ENNReal.ofReal (1 - M.trans u a t) := (Finset.sum_mul _ _ _).symm
                _ ≤ μ (FirstHit u a N n) * ENNReal.ofReal (1 - M.trans u a t) := by gcongr
            rw [measure_eq_measure_inter_validTraj]
            calc μ (FirstHit u a N n ∩ {ω | (ω (n + 1)).histLast ≠ t} ∩
                    BadEvent u a t (n + 1) k ∩ {ω | ValidTraj M s ω})
                ≤ μ (⋃ g ∈ G, mdpCylinderEvent g ∩
                    (fun ω k' ↦ mdpSuffixFrom g (ω (g.histLength + k'))) ⁻¹' BadEvent u a t 0 k) :=
                  measure_mono hdecomp
              _ = ∑ g ∈ G, μ (mdpCylinderEvent g) *
                    M.mdpPathMeasure (σ.schedResidual g) g.histLast (BadEvent u a t 0 k) :=
                  pathMeasure_biUnion_cylinderEvent_inter_suffix M σ s G
                    (pairwiseDisjoint_cylinderEvent_of_length_eq hGlen)
                    (measurableSet_badEvent u a t 0 k)
              _ ≤ ∑ g ∈ G, μ (mdpCylinderEvent g) * ENNReal.ofReal ((1 - M.trans u a t) ^ k) := by
                  refine Finset.sum_le_sum fun g _ ↦ ?_
                  gcongr; exact ih (σ.schedResidual g) g.histLast 0
              _ = (∑ g ∈ G, μ (mdpCylinderEvent g)) * ENNReal.ofReal ((1 - M.trans u a t) ^ k) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ (μ (FirstHit u a N n) * ENNReal.ofReal (1 - M.trans u a t)) *
                    ENNReal.ofReal ((1 - M.trans u a t) ^ k) := by gcongr
          · simp [hNn]
      _ = (∑' n : ℕ, μ (if N ≤ n then FirstHit u a N n else ∅)) *
            (ENNReal.ofReal (1 - M.trans u a t) * ENNReal.ofReal ((1 - M.trans u a t) ^ k)) := by
          simp_rw [mul_assoc, ENNReal.tsum_mul_right]
      _ ≤ 1 * (ENNReal.ofReal (1 - M.trans u a t) * ENNReal.ofReal ((1 - M.trans u a t) ^ k)) := by
          gcongr
          have hdisj : Pairwise (Function.onFun Disjoint
              (fun n : ℕ ↦ if N ≤ n then FirstHit u a N n else ∅)) := by
            intro n₁ n₂ hne; rw [Function.onFun]
            by_cases h1 : N ≤ n₁ <;> by_cases h2 : N ≤ n₂ <;> simp only [h1, h2, ↓reduceIte,
              ← Set.bot_eq_empty, disjoint_bot_right, disjoint_bot_left]
            exact firstHit_pairwiseDisjoint u a N (Set.mem_univ n₁) (Set.mem_univ n₂) hne
          have hmeas : ∀ n : ℕ, MeasurableSet (if N ≤ n then FirstHit u a N n else ∅) := fun n ↦ by
            split_ifs
            · exact measurableSet_firstHit u a N n
            · exact MeasurableSet.empty
          rw [← measure_iUnion hdisj hmeas]; exact prob_le_one
      _ = ENNReal.ofReal ((1 - M.trans u a t) ^ (k + 1)) := by
          rw [one_mul, ← ENNReal.ofReal_mul h1p0, pow_succ']

private theorem pathMeasure_iInter_badEvent_eq_zero
    (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (u : S) (a : A) (t : S)
    (htrans : 0 < M.trans u a t) (N : ℕ) :
    M.mdpPathMeasure σ s (⋂ k : ℕ, BadEvent u a t N k) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - M.trans u a t) ^ k)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (M.trans_le_one u a t))
        (sub_lt_self 1 htrans))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦
    (measure_mono (Set.iInter_subset _ k)).trans (pathMeasure_badEvent_le M u a t k σ s N)

/-- **Fundamental Theorem of End Components** (de Alfaro 1997; Baier–Katoen Theorem 10.120):
under any history-dependent randomized scheduler `σ`, almost every infinite run `ω` has an
end component `infOftenSA ω` as its set of infinitely often visited state-action pairs. -/
theorem pathMeasure_infOftenSA_isEndComponent_of_infinite
    (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.mdpPathMeasure σ s {ω | isInfiniteRun ω ∧ ¬ M.IsEndComponent (infOftenSA ω)} = 0 := by
  classical
  let PosTriples : Finset (S × A × S) := Finset.univ.filter fun x ↦ 0 < M.trans x.1 x.2.1 x.2.2
  have hsub : {ω : ℕ → FiniteHistory S A | isInfiniteRun ω ∧ ¬ M.IsEndComponent (infOftenSA ω)} ∩
      {ω | ValidTraj M s ω} ⊆
      ⋃ x ∈ PosTriples, ⋃ N : ℕ, ⋂ k : ℕ, BadEvent x.1 x.2.1 x.2.2 N k := by
    rintro ω ⟨⟨hinf, hnotEC⟩, hvalid⟩
    obtain ⟨hne, hen, hconn⟩ := validTraj_infOftenSA_props hvalid hinf
    rw [isEndComponent_iff] at hnotEC; push Not at hnotEC
    have hnotClosed : ¬ ∀ p ∈ infOftenSA ω, ∀ t : S, 0 < M.trans p.1 p.2 t →
        t ∈ Prod.fst '' infOftenSA ω := by
      intro hcl; rcases hnotEC hne hen hcl with ⟨s₁, hs₁, s₂, hs₂, hnoPath⟩
      exact hnoPath (hconn s₁ ((ecStates_def _).symm ▸ hs₁) s₂ ((ecStates_def _).symm ▸ hs₂))
    push Not at hnotClosed
    rcases hnotClosed with ⟨⟨u, a⟩, hpMem, t, hpos, htNotMem⟩
    have htNotVisit : ∃ N : ℕ, ∀ m ≥ N, (ω m).histLast ≠ t := by
      by_contra hfreq; push Not at hfreq
      have hnt : ∀ m : ℕ, ¬ M.IsMDPTerminal (ω m).histLast := by
        intro m ht; have heq := validTraj_stutter hvalid ht (Nat.le_succ m)
        have h1 := hinf (m + 1); have h0 := hinf m; rw [heq, h0] at h1; omega
      let actOf : ℕ → A := fun m ↦ (validTraj_takesSA_snoc hvalid (hnt m)).choose
      have hactOf : ∀ m : ℕ, takesSA ω m (ω m).histLast (actOf m) :=
        fun m ↦ (validTraj_takesSA_snoc hvalid (hnt m)).choose_spec.choose_spec.1
      have hinfT : {m : ℕ | (ω m).histLast = t}.Infinite := Set.infinite_of_forall_exists_gt
        fun N ↦ by obtain ⟨m, hm, hlast⟩ := hfreq (N + 1); exact ⟨m, hlast, by omega⟩
      have hcov : {m : ℕ | (ω m).histLast = t} ⊆
          ⋃ a' ∈ (Finset.univ : Finset A), {m : ℕ | (ω m).histLast = t ∧ actOf m = a'} :=
        fun m hm ↦ Set.mem_biUnion (Finset.mem_univ (actOf m)) ⟨hm, rfl⟩
      have hexInf : ∃ a' : A, {m : ℕ | (ω m).histLast = t ∧ actOf m = a'}.Infinite := by
        by_contra hnone; push Not at hnone
        have hfin : (⋃ a' ∈ (Finset.univ : Finset A),
            {m : ℕ | (ω m).histLast = t ∧ actOf m = a'}).Finite :=
          (Finset.finite_toSet _).biUnion fun a' _ ↦ hnone a'
        exact hinfT (hfin.subset hcov)
      rcases hexInf with ⟨a', ha'⟩
      have hmemInf : (t, a') ∈ infOftenSA ω := by
        rw [mem_infOftenSA_iff, Filter.frequently_atTop]
        intro N
        obtain ⟨m, ⟨hlast, hact⟩, hgt⟩ := ha'.exists_gt N
        refine ⟨m, le_of_lt hgt, ?_⟩
        have htk := hactOf m; rwa [hlast, hact] at htk
      exact htNotMem ⟨(t, a'), hmemInf, rfl⟩
    rcases htNotVisit with ⟨N, hN⟩
    have hxMem : (u, a, t) ∈ PosTriples :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    refine Set.mem_biUnion hxMem (Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun k ↦ ⟨hN, ?_⟩⟩)
    have hfreq := Filter.frequently_atTop.mp (mem_infOftenSA_iff.mp hpMem)
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      rcases ih with ⟨f, hfN, hfMono, hfTake⟩
      let bound := N + ∑ i : Fin k, (f i + 1)
      obtain ⟨m, hm, htake⟩ := hfreq bound
      have hgt : ∀ i : Fin k, f i < m := by
        intro i
        have hle : f i + 1 ≤ ∑ j : Fin k, (f j + 1) :=
          Finset.single_le_sum (f := fun j : Fin k ↦ f j + 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨Fin.snoc f m, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using (by omega : N ≤ m)
        · simpa using hfN j
      · intro i j hij; revert hij; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro hij
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_of_lt hij)
          simpa using hgt i'
        · intro hij
          obtain ⟨i', rfl⟩ :=
            Fin.exists_castSucc_eq.mpr (Fin.ne_of_lt (lt_trans hij (Fin.castSucc_lt_last j')))
          simpa using hfMono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using htake
        · simpa using hfTake j
  rw [measure_eq_measure_inter_validTraj, ← nonpos_iff_eq_zero]
  calc M.mdpPathMeasure σ s
        ({ω | isInfiniteRun ω ∧ ¬ M.IsEndComponent (infOftenSA ω)} ∩ {ω | ValidTraj M s ω})
      ≤ M.mdpPathMeasure σ s
          (⋃ x ∈ PosTriples, ⋃ N : ℕ, ⋂ k : ℕ, BadEvent x.1 x.2.1 x.2.2 N k) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ PosTriples, M.mdpPathMeasure σ s
          (⋃ N : ℕ, ⋂ k : ℕ, BadEvent x.1 x.2.1 x.2.2 N k) :=
        measure_biUnion_finset_le _ _
    _ = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [measure_iUnion_null_iff]; intro N
        exact pathMeasure_iInter_badEvent_eq_zero M σ s x.1 x.2.1 x.2.2
          (Finset.mem_filter.mp hx).2 N

/-- Under any scheduler `σ` and starting state `s`, the union of `M.reachesTerminalEvent` and
`M.staysInSomeECEvent` has path measure `1`. -/
theorem pathMeasure_reachesTerminal_union_staysInSomeEC_eq_one
    (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.mdpPathMeasure σ s (M.reachesTerminalEvent ∪ M.staysInSomeECEvent) = 1 := by
  classical
  have hcomp : (M.reachesTerminalEvent ∪ M.staysInSomeECEvent)ᶜ ∩ {ω | ValidTraj M s ω} ⊆
      {ω | isInfiniteRun ω ∧ ¬ M.IsEndComponent (infOftenSA ω)} := by
    rintro ω ⟨hnot, hvalid⟩
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hnot; rcases hnot with ⟨hnotReach, hnotStay⟩
    have hnt : ∀ n : ℕ, ¬ M.IsMDPTerminal (ω n).histLast := fun n ht ↦
      hnotReach ((M.mem_reachesTerminalEvent_iff).mpr ⟨n, ht⟩)
    have hinf : isInfiniteRun ω := fun n ↦
      validTraj_length_eq_of_forall_not_isTerminal hvalid n fun j _ ↦ hnt j
    refine ⟨hinf, fun hEC ↦ hnotStay ?_⟩; rw [mem_staysInSomeECEvent_iff]
    refine ⟨infOftenSA ω, hEC, hinf, ?_⟩
    let BadPairs := Finset.univ.filter fun p : S × A ↦ p ∉ infOftenSA ω
    have hfinEach : ∀ p ∈ BadPairs, ∃ Np : ℕ, ∀ n ≥ Np, ¬ takesSA ω n p.1 p.2 := by
      intro p hp
      have hnotMem : p ∉ infOftenSA ω := (Finset.mem_filter.mp hp).2
      rw [mem_infOftenSA_iff, Filter.not_frequently, Filter.eventually_atTop] at hnotMem
      exact hnotMem
    choose Np hNp using hfinEach
    let N0 := BadPairs.sup fun p ↦ if h : p ∈ BadPairs then Np p h else 0
    refine ⟨N0, fun n hn ↦ ?_⟩
    obtain ⟨a, _, htake, _, _⟩ := validTraj_takesSA_snoc hvalid (hnt n)
    refine ⟨a, htake, ?_⟩
    by_contra hnotMem
    have hmem : ((ω n).histLast, a) ∈ BadPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotMem⟩
    have hle : Np ((ω n).histLast, a) hmem ≤ N0 := by
      have hs := Finset.le_sup (f := fun p ↦ if h : p ∈ BadPairs then Np p h else 0) hmem
      simpa [hmem] using hs
    exact hNp ((ω n).histLast, a) hmem n (le_trans hle hn) htake
  have hnull : M.mdpPathMeasure σ s (M.reachesTerminalEvent ∪ M.staysInSomeECEvent)ᶜ = 0 := by
    rw [measure_eq_measure_inter_validTraj, ← nonpos_iff_eq_zero]
    exact (measure_mono hcomp).trans_eq (M.pathMeasure_infOftenSA_isEndComponent_of_infinite σ s)
  have huniv := prob_add_prob_compl (μ := M.mdpPathMeasure σ s)
    (M.measurableSet_reachesTerminalEvent.union M.measurableSet_staysInSomeECEvent)
  rw [hnull, add_zero] at huniv; exact huniv

/-- Total probability partition: from any starting state `s` and under any scheduler `σ`, the
probability of reaching a terminal state plus the probability of staying eventually in some end
component equals `1`. -/
theorem eventProb_reachesTerminal_add_staysInSomeEC_eq_one
    (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.mdpEventProb σ s M.reachesTerminalEvent + M.mdpEventProb σ s M.staysInSomeECEvent = 1 := by
  have hadd := measure_union_add_inter M.reachesTerminalEvent M.measurableSet_staysInSomeECEvent
    (μ := M.mdpPathMeasure σ s)
  rw [M.pathMeasure_reachesTerminal_union_staysInSomeEC_eq_one σ s,
    M.aeDisjoint_reachesTerminalEvent_staysInSomeECEvent σ s, add_zero] at hadd
  rw [mdpEventProb_def, mdpEventProb_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hadd, ENNReal.toReal_one]

/-- Total probability partition starting from `M.init`. -/
theorem eventProbInit_reachesTerminal_add_staysInSomeEC_eq_one
    (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) :
    M.eventProbInit σ M.reachesTerminalEvent + M.eventProbInit σ M.staysInSomeECEvent = 1 := by
  rw [eventProbInit_def, eventProbInit_def]
  exact M.eventProb_reachesTerminal_add_staysInSomeEC_eq_one σ M.init

/-- Decomposition of terminal reachability into individual terminal states plus end-component
trapping. -/
theorem sum_eventProb_terminal_add_staysInSomeEC_eq_one
    (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) [DecidablePred M.IsMDPTerminal] :
    (∑ t : S, if M.IsMDPTerminal t then M.mdpEventProb σ s (eventuallyEvent {t}) else 0) +
      M.mdpEventProb σ s M.staysInSomeECEvent = 1 := by
  classical
  let TermFinset : Finset S := Finset.univ.filter M.IsMDPTerminal
  have haeDisj : ∀ t₁ ∈ TermFinset, ∀ t₂ ∈ TermFinset, t₁ ≠ t₂ →
      AEDisjoint (M.mdpPathMeasure σ s) (eventuallyEvent (A := A) {t₁})
        (eventuallyEvent (A := A) {t₂}) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [AEDisjoint, ← nonpos_iff_eq_zero, ← measure_empty (μ := M.mdpPathMeasure σ s)]
    refine measure_mono_ae ?_
    filter_upwards [M.pathMeasure_ae_terminal_stutter σ s] with ω hstut ⟨h1, h2⟩
    rcases (mem_eventuallyEvent_iff.mp h1) with ⟨j₁, hj₁⟩
    rcases (mem_eventuallyEvent_iff.mp h2) with ⟨j₂, hj₂⟩
    simp only [Set.mem_singleton_iff] at hj₁ hj₂
    have ht1 : M.IsMDPTerminal (ω j₁).histLast := by rw [hj₁]; exact (Finset.mem_filter.mp ht₁).2
    have ht2 : M.IsMDPTerminal (ω j₂).histLast := by rw [hj₂]; exact (Finset.mem_filter.mp ht₂).2
    have hlast : (ω j₁).histLast = (ω j₂).histLast := by
      rw [← hstut j₁ (max j₁ j₂) ht1 (le_max_left _ _),
        ← hstut j₂ (max j₁ j₂) ht2 (le_max_right _ _)]
    exact hne (hj₁.symm.trans (hlast.trans hj₂))
  have hmeasUnion : ∀ F : Finset S, (∀ t ∈ F, t ∈ TermFinset) →
      M.mdpPathMeasure σ s (⋃ t ∈ F, eventuallyEvent (A := A) {t}) =
        ∑ t ∈ F, M.mdpPathMeasure σ s (eventuallyEvent (A := A) {t}) := by
    intro F; induction F using Finset.induction_on with
    | empty => intro _; simp
    | @insert a F ha ih =>
      intro hF; rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hmeasR : MeasurableSet (⋃ t ∈ F, eventuallyEvent (A := A) {t}) :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_eventuallyEvent _
      have hdisjA : AEDisjoint (M.mdpPathMeasure σ s)
          (eventuallyEvent (A := A) {a}) (⋃ t ∈ F, eventuallyEvent (A := A) {t}) := by
        change M.mdpPathMeasure σ s
          (eventuallyEvent (A := A) {a} ∩ ⋃ t ∈ (F : Set S), eventuallyEvent (A := A) {t}) = 0
        rw [Set.inter_iUnion₂, measure_biUnion_null_iff F.countable_toSet]; intro t ht
        exact haeDisj a (hF a (Finset.mem_insert_self a F)) t
          (hF t (Finset.mem_insert_of_mem ht)) (fun heq ↦ ha (heq ▸ ht))
      have hadd := measure_union_add_inter (eventuallyEvent (A := A) {a}) hmeasR
        (μ := M.mdpPathMeasure σ s)
      rw [hdisjA, add_zero] at hadd; rw [hadd, ih fun t ht ↦ hF t (Finset.mem_insert_of_mem ht)]
  have hunion : M.reachesTerminalEvent = ⋃ t ∈ TermFinset, eventuallyEvent (A := A) {t} := by
    ext ω; simp [TermFinset]
  have hreachEq : M.mdpEventProb σ s M.reachesTerminalEvent =
      ∑ t : S, if M.IsMDPTerminal t then M.mdpEventProb σ s (eventuallyEvent {t}) else 0 := by
    rw [mdpEventProb_def, hunion, hmeasUnion TermFinset (fun _ h ↦ h),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    simp_rw [TermFinset, Finset.sum_filter, mdpEventProb_def]
  rw [← hreachEq]; exact M.eventProb_reachesTerminal_add_staysInSomeEC_eq_one σ s

end FundamentalTheorem

end EnabledFiniteMDP

/-! ### Concrete non-degenerate witnesses -/

section Witnesses

/-- Memoryless deterministic scheduler on `exampleMECFiniteMDP` choosing action `0` at every
state, thereby staying indefinitely inside the 2-state MEC `{(0, 0), (1, 0)}`. -/
@[expose] def exampleMECStayScheduler : MDScheduler exampleMECFiniteMDP where
  act _ := 0
  act_mem s hnt := by
    fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · exact exampleMECFiniteMDP_isMEC.isEndComponent.enabled_of_mem (Set.mem_insert _ _)
    · exact exampleMECFiniteMDP_isMEC.isEndComponent.enabled_of_mem
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact absurd exampleMECFiniteMDP_isTerminal_two hnt

/-- Definitional characterization of `exampleMECStayScheduler`. -/
theorem exampleMECStayScheduler_act (s : Fin 3) : exampleMECStayScheduler.act s = 0 := by rfl

/-- Starting from any state `s` in the 2-state MEC `{(0, 0), (1, 0)}` of `exampleMECFiniteMDP`
under `exampleMECStayScheduler`, trajectories remain forever inside `staysInSomeECEvent` with
probability `1`. -/
theorem exampleMECFiniteMDP_eventProb_staysInSomeEC {s : Fin 3}
    (hs : s ∈ EnabledFiniteMDP.ecStates ({((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))} :
      Set (Fin 3 × Fin 2))) :
    exampleMECFiniteMDP.mdpEventProb exampleMECStayScheduler.toScheduler s
      exampleMECFiniteMDP.staysInSomeECEvent = 1 := by
  let E₀ : Set (Fin 3 × Fin 2) := {((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2))}
  have hEC : exampleMECFiniteMDP.IsEndComponent E₀ := exampleMECFiniteMDP_isMEC.isEndComponent
  have hstay : ∀ x ∈ Prod.fst '' E₀, (x, exampleMECStayScheduler.act x) ∈ E₀ := by
    rintro x ⟨⟨s', a'⟩, hmem, rfl⟩
    simp only [E₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h <;> cases h <;> simp [E₀, exampleMECStayScheduler_act]
  have hreachZero : exampleMECFiniteMDP.mdpEventProb exampleMECStayScheduler.toScheduler s
      exampleMECFiniteMDP.reachesTerminalEvent = 0 := by
    rw [EnabledFiniteMDP.mdpEventProb_def, ENNReal.toReal_eq_zero_iff]; left
    rw [← nonpos_iff_eq_zero, ← measure_empty
      (μ := exampleMECFiniteMDP.mdpPathMeasure exampleMECStayScheduler.toScheduler s)]
    refine measure_mono_ae ?_
    filter_upwards [exampleMECFiniteMDP.pathMeasure_ae_prefix_chain
        exampleMECStayScheduler.toScheduler s,
      EnabledFiniteMDP.pathMeasure_ae_isSchedPath exampleMECFiniteMDP
        exampleMECStayScheduler.toScheduler s] with ω hvalid0 hschedAll hreach
    rcases (EnabledFiniteMDP.mem_reachesTerminalEvent_iff _).mp hreach with ⟨j, hj⟩
    have hhead : (ω j).head = s := EnabledFiniteMDP.validTraj_head hvalid0 j
    exact hEC.ec_not_isMDPTerminal
      (hEC.mem_states_of_isSchedPath_stay hstay (hschedAll j)
        (by rw [hhead, ← EnabledFiniteMDP.ecStates_def]; exact hs)) hj
  have htot := exampleMECFiniteMDP.eventProb_reachesTerminal_add_staysInSomeEC_eq_one
    exampleMECStayScheduler.toScheduler s; linarith

/-- Starting from state `0` in `exampleMECFiniteMDP` under `exampleMECStayScheduler`, trajectories
remain forever inside `staysInSomeECEvent` with probability `1`. -/
theorem exampleMECFiniteMDP_eventProb_zero_staysInSomeEC :
    exampleMECFiniteMDP.mdpEventProb exampleMECStayScheduler.toScheduler 0
      exampleMECFiniteMDP.staysInSomeECEvent = 1 :=
  exampleMECFiniteMDP_eventProb_staysInSomeEC (EnabledFiniteMDP.mem_ecStates_iff.mpr ⟨0,
    Set.mem_insert _ _⟩)

end Witnesses

end ProbabilityTheory
