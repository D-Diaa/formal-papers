module

public import Mathlib.Logic.Relation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Markov Decision Processes: Histories, Schedulers, and Path Probabilities

Foundational model for finite-state, finite-action Markov decision processes (MDPs) with
state-dependent enabled action sets, terminal states, finite execution histories, general
history-dependent randomized schedulers (along with memoryless randomized, memoryless
deterministic, finite-memory, and schedResidual schedulers), and induced finite-path probabilities
under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.FiniteHistory`: finite state-action execution histories with `singleton`,
  `length`, `last`, `snoc`, `append`, `states`, `take`, countability, and snoc induction.
- `ProbabilityTheory.EnabledFiniteMDP`: finite MDP carrier with transition function `trans`, enabled
  action sets `enabled` / `enabledFinset`, terminal states `IsMDPTerminal`, Markov-chain and
  pairwise-disjoint-action subclasses (`IsMDPMarkovChain`, `PairwiseDisjointActions`), transition
  mass functions `transPMF`, reachability (`MDPStepRel`, `MDPReachable`, `AllStatesReachable`), and
  finite paths (`IsMDPPath`, `IsNonMaximal`).
- `ProbabilityTheory.MDPScheduler`, `ProbabilityTheory.MRScheduler`,
  `ProbabilityTheory.MDScheduler`, `ProbabilityTheory.FiniteMemoryScheduler`: general,
  memoryless randomized, memoryless deterministic, and finite-memory schedulers together with
  `MDPScheduler.schedResidual`, `MDPScheduler.IsDeterministicMDPSched`, `MDPScheduler.IsMemoryless`,
  and
  `MDPScheduler.IsSchedPath`.
- `ProbabilityTheory.EnabledFiniteMDP.pathProb`: probability of a finite history under a scheduler,
  with nonnegativity, unit upper bound, positivity characterization, schedResidual concatenation
  factorization `pathProb_append`, one-step sum identities `sum_snoc_pathProb_*`, and fixed-length
  sum identities `sum_pathProb_length_*`.
- `ProbabilityTheory.exampleFiniteMDP`, `ProbabilityTheory.exists_nontrivial_finiteMDP`,
  `ProbabilityTheory.exists_nonMemoryless_scheduler`: non-degenerate `Fin 3` × `Fin 2` witnesses.
-/

public section

open scoped BigOperators ENNReal

universe u v w

namespace ProbabilityTheory

/-! ### Finite execution histories -/

/-- A finite execution history starting at `head` and followed by action-state transitions
`steps`. -/
@[ext]
structure FiniteHistory (S : Type u) (A : Type v) where
  /-- The initial state of the history. -/
  head : S
  /-- The sequence of `(action, nextState)` transitions. -/
  steps : List (A × S)
  deriving DecidableEq

/-- Finite histories over countable state and action spaces form a countable type. -/
instance instCountableFiniteHistory {S : Type u} {A : Type v} [Countable S] [Countable A] :
    Countable (FiniteHistory S A) :=
  Countable.of_equiv (S × List (A × S))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun h ↦ (h.head, h.steps)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

namespace FiniteHistory

variable {S : Type u} {A : Type v}

/-- The histLength-zero history consisting solely of state `s`. -/
def histSingleton (s : S) : FiniteHistory S A := ⟨s, []⟩

/-- Definitional characterization of `FiniteHistory.histSingleton`. -/
theorem histSingleton_def (s : S) : (histSingleton s : FiniteHistory S A) = ⟨s, []⟩ := by rfl

/-- The initial state of a histSingleton history is its sole state. -/
@[simp]
theorem head_histSingleton (s : S) : (histSingleton s : FiniteHistory S A).head = s := by rfl

/-- A histSingleton history has no transition steps. -/
@[simp]
theorem steps_histSingleton (s : S) : (histSingleton s : FiniteHistory S A).steps = [] := by rfl

/-- The number of action-state transitions in a history. -/
def histLength (h : FiniteHistory S A) : ℕ := h.steps.length

/-- Definitional characterization of `FiniteHistory.histLength`. -/
theorem histLength_def (h : FiniteHistory S A) : h.histLength = h.steps.length := by rfl

/-- The final state of a finite history. -/
def histLast (h : FiniteHistory S A) : S :=
  match h.steps.getLast? with
  | none => h.head
  | some (_, s) => s

/-- Definitional characterization of `FiniteHistory.histLast`. -/
theorem histLast_def (h : FiniteHistory S A) :
    h.histLast = match h.steps.getLast? with | none => h.head | some (_, s) => s := by rfl

/-- Append a single action-state transition `(a, t)` to the end of a history. -/
def histSnoc (h : FiniteHistory S A) (a : A) (t : S) : FiniteHistory S A :=
  ⟨h.head, h.steps ++ [(a, t)]⟩

/-- Definitional characterization of `FiniteHistory.histSnoc`. -/
theorem histSnoc_def (h : FiniteHistory S A) (a : A) (t : S) :
    h.histSnoc a t = ⟨h.head, h.steps ++ [(a, t)]⟩ := by rfl

/-- Appending a step preserves the initial state. -/
@[simp]
theorem head_histSnoc (h : FiniteHistory S A) (a : A) (t : S) : (h.histSnoc a t).head = h.head := by
  rfl

/-- Steps of `h.histSnoc a t`. -/
@[simp]
theorem steps_histSnoc (h : FiniteHistory S A) (a : A) (t : S) :
    (h.histSnoc a t).steps = h.steps ++ [(a, t)] := by rfl

/-- Concatenate the transition steps of `h₂` onto the end of `h₁`. -/
def histAppend (h₁ h₂ : FiniteHistory S A) : FiniteHistory S A :=
  ⟨h₁.head, h₁.steps ++ h₂.steps⟩

/-- Definitional characterization of `FiniteHistory.histAppend`. -/
theorem histAppend_def (h₁ h₂ : FiniteHistory S A) :
    h₁.histAppend h₂ = ⟨h₁.head, h₁.steps ++ h₂.steps⟩ := by rfl

/-- Concatenation preserves the initial state of the first history. -/
@[simp]
theorem head_histAppend (h₁ h₂ : FiniteHistory S A) : (h₁.histAppend h₂).head = h₁.head := by rfl

/-- Steps of `h₁.histAppend h₂`. -/
@[simp]
theorem steps_histAppend (h₁ h₂ : FiniteHistory S A) :
    (h₁.histAppend h₂).steps = h₁.steps ++ h₂.steps := by rfl

/-- The nonempty list of histStates visited by a history, starting at `head`. -/
def histStates (h : FiniteHistory S A) : List S :=
  h.head :: h.steps.map Prod.snd

/-- Definitional characterization of `FiniteHistory.histStates`. -/
theorem histStates_def (h : FiniteHistory S A) :
    h.histStates = h.head :: h.steps.map Prod.snd := by rfl

/-- The prefix of `h` retaining at most its first `n` transitions. -/
def histTake (h : FiniteHistory S A) (n : ℕ) : FiniteHistory S A :=
  ⟨h.head, h.steps.take n⟩

/-- Definitional characterization of `FiniteHistory.histTake`. -/
theorem histTake_def (h : FiniteHistory S A) (n : ℕ) :
    h.histTake n = ⟨h.head, h.steps.take n⟩ := by rfl

/-- Taking a prefix preserves the initial state. -/
@[simp]
theorem head_histTake (h : FiniteHistory S A) (n : ℕ) : (h.histTake n).head = h.head := by rfl

/-- Steps of `h.histTake n`. -/
@[simp]
theorem steps_histTake (h : FiniteHistory S A) (n : ℕ) :
    (h.histTake n).steps = h.steps.take n := by rfl

/-- A histSingleton history has histLength zero. -/
@[simp]
theorem histLength_histSingleton (s : S) : (histSingleton s : FiniteHistory S A).histLength =
    0 := by rfl

/-- Extending a history by one step increases its histLength by `1`. -/
@[simp]
theorem histLength_histSnoc (h : FiniteHistory S A) (a : A) (t : S) :
    (h.histSnoc a t).histLength = h.histLength + 1 := by
  simp [histLength_def, histSnoc_def]

/-- Concatenation adds history lengths. -/
@[simp]
theorem histLength_histAppend (h₁ h₂ : FiniteHistory S A) :
    (h₁.histAppend h₂).histLength = h₁.histLength + h₂.histLength := by
  simp [histLength_def, histAppend_def]

/-- The final state of a histSingleton history is its initial state. -/
@[simp]
theorem histLast_histSingleton (s : S) : (histSingleton s : FiniteHistory S A).histLast = s := by
  rfl

/-- The final state of `h.histSnoc a t` is `t`. -/
@[simp]
theorem histLast_histSnoc (h : FiniteHistory S A) (a : A) (t : S) : (h.histSnoc a t).histLast =
    t := by
  simp [histLast_def, histSnoc_def]

/-- If `h₂` has at least one transition, the final state of `h₁.histAppend h₂` is `h₂.histLast`. -/
theorem histLast_histAppend_of_ne_nil (h₁ h₂ : FiniteHistory S A) (hne : h₂.steps ≠ []) :
    (h₁.histAppend h₂).histLast = h₂.histLast := by
  simp only [histLast_def, histAppend_def, List.getLast?_append_of_ne_nil _ hne]
  cases hget : h₂.steps.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hget) hne
  | some p => rfl

/-- If `h₁.histLast = h₂.head`, then `(h₁.histAppend h₂).histLast = h₂.histLast`. -/
theorem histLast_histAppend_eq (h₁ h₂ : FiniteHistory S A) (heq : h₁.histLast = h₂.head) :
    (h₁.histAppend h₂).histLast = h₂.histLast := by
  cases h₂ with
  | mk head₂ steps₂ =>
    cases steps₂ with
    | nil =>
      simpa [histLast_def, histAppend_def] using heq
    | cons p rest =>
      exact histLast_histAppend_of_ne_nil h₁ ⟨head₂, p :: rest⟩ (List.cons_ne_nil p rest)

/-- The state list of a histSingleton history is `[s]`. -/
@[simp]
theorem histStates_histSingleton (s : S) : (histSingleton s : FiniteHistory S A).histStates =
    [s] := by rfl

/-- Extending a history by `(a, t)` appends `t` to its visited histStates. -/
@[simp]
theorem histStates_histSnoc (h : FiniteHistory S A) (a : A) (t : S) :
    (h.histSnoc a t).histStates = h.histStates ++ [t] := by
  simp [histStates_def, histSnoc_def]

/-- `histSnoc` is injective in all three arguments. -/
@[simp]
theorem histSnoc_inj {h₁ h₂ : FiniteHistory S A} {a₁ a₂ : A} {t₁ t₂ : S} :
    h₁.histSnoc a₁ t₁ = h₂.histSnoc a₂ t₂ ↔ h₁ = h₂ ∧ a₁ = a₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    cases h₁; cases h₂
    simp only [histSnoc_def, mk.injEq] at h
    rcases h with ⟨rfl, hsteps⟩
    have hlast := congrArg List.getLast? hsteps
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
    rcases hlast with ⟨rfl, rfl⟩
    have hpref := List.append_inj_left' hsteps rfl
    exact ⟨by simp [hpref], rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Appending a histSingleton history is a right identity. -/
@[simp]
theorem histAppend_histSingleton (h : FiniteHistory S A) (s : S) :
    h.histAppend (histSingleton s) = h := by
  ext <;> simp [histAppend_def, histSingleton_def]

/-- Prepending `histSingleton h.head` is a left identity. -/
@[simp]
theorem histSingleton_histAppend (h : FiniteHistory S A) :
    (histSingleton h.head).histAppend h = h := by
  ext <;> simp [histAppend_def, histSingleton_def]

/-- History concatenation is associative. -/
@[simp]
theorem histAppend_assoc (h₁ h₂ h₃ : FiniteHistory S A) :
    (h₁.histAppend h₂).histAppend h₃ = h₁.histAppend (h₂.histAppend h₃) := by
  ext <;> simp [histAppend_def, List.append_assoc]

/-- Concatenation commutes with `histSnoc` on the right. -/
@[simp]
theorem histAppend_histSnoc (h₁ h₂ : FiniteHistory S A) (a : A) (t : S) :
    h₁.histAppend (h₂.histSnoc a t) = (h₁.histAppend h₂).histSnoc a t := by
  ext <;> simp [histAppend_def, histSnoc_def, List.append_assoc]

/-- Taking zero steps yields the histSingleton history at `h.head`. -/
@[simp]
theorem histTake_zero (h : FiniteHistory S A) : h.histTake 0 = histSingleton h.head := by
  ext <;> simp [histTake_def, histSingleton_def]

/-- Taking `h.histLength` steps recovers `h`. -/
@[simp]
theorem histTake_histLength (h : FiniteHistory S A) : h.histTake h.histLength = h := by
  ext <;> simp [histTake_def, histLength_def]

/-- Taking at most `h.histLength` steps of `h.histSnoc a t` ignores the appended step. -/
theorem histTake_histSnoc_of_le (h : FiniteHistory S A) (a : A) (t : S) {n : ℕ}
    (hn : n ≤ h.histLength) : (h.histSnoc a t).histTake n = h.histTake n := by
  ext
  · rfl
  · simp [histTake_def, histSnoc_def, List.take_append_of_le_length hn]

/-- The final state of the histLength-zero prefix is `h.head`. -/
theorem histLast_histTake_zero (h : FiniteHistory S A) : (h.histTake 0).histLast = h.head := by
  simp

/-- Snoc-induction principle for finite histories. -/
theorem induction_snoc {P : FiniteHistory S A → Prop}
    (hsingle : ∀ s : S, P (histSingleton s))
    (hsnoc : ∀ (h : FiniteHistory S A) (a : A) (t : S), P h → P (h.histSnoc a t))
    (h : FiniteHistory S A) : P h := by
  cases h with
  | mk s steps =>
    induction steps using List.reverseRecOn with
    | nil => exact hsingle s
    | append_singleton l p ih =>
      rcases p with ⟨a, t⟩
      exact hsnoc ⟨s, l⟩ a t ih

end FiniteHistory

noncomputable section

/-! ### Finite Markov decision processes -/

/-- A finite Markov decision process with state space `S`, action space `A`, initial state `init`,
and transition probability function `trans` summing to `0` (disabled) or `1` (enabled) at each
state-action pair. -/
structure EnabledFiniteMDP (S : Type u) (A : Type v) [Fintype S] [Fintype A] where
  /-- The designated initial state. -/
  init : S
  /-- Transition probability `trans s a t` from state `s` to state `t` under action `a`. -/
  trans : S → A → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s a t, 0 ≤ trans s a t
  /-- Every state-action pair is either disabled (row sum `0`) or enabled (row sum `1`). -/
  trans_sum_zero_or_one : ∀ s a, ∑ t : S, trans s a t = 0 ∨ ∑ t : S, trans s a t = 1

namespace EnabledFiniteMDP

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- The row sum of transition probabilities at `(s, a)` is at most `1`. -/
theorem trans_sum_le_one (M : EnabledFiniteMDP S A) (s : S) (a : A) :
    ∑ t : S, M.trans s a t ≤ 1 := by
  rcases M.trans_sum_zero_or_one s a with h0 | h1
  · linarith
  · linarith

/-- Every individual transition probability is at most `1`. -/
theorem trans_le_one (M : EnabledFiniteMDP S A) (s : S) (a : A) (t : S) : M.trans s a t ≤ 1 := by
  have hle : M.trans s a t ≤ ∑ u : S, M.trans s a u :=
    Finset.single_le_sum (fun u _ ↦ M.trans_nonneg s a u) (Finset.mem_univ t)
  exact hle.trans (M.trans_sum_le_one s a)

/-- If the transition row sum at `(s, a)` is zero, every entry `M.trans s a t` is zero. -/
theorem trans_eq_zero_of_sum_eq_zero (M : EnabledFiniteMDP S A) {s : S} {a : A}
    (h : ∑ t : S, M.trans s a t = 0) (t : S) : M.trans s a t = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ M.trans_nonneg s a u)).mp h
  exact h0 t (Finset.mem_univ t)

/-- Total transition probability from state `s` under action `a` into a target state set `T`. -/
def transSet (M : EnabledFiniteMDP S A) (s : S) (a : A) (T : Set S) : ℝ := by
  classical
  exact ∑ t ∈ Finset.univ.filter (· ∈ T), M.trans s a t

/-- Express `transSet` as a filtered finite sum for any decidable membership predicate. -/
theorem transSet_eq_sum_filter (M : EnabledFiniteMDP S A) (s : S) (a : A) (T : Set S)
    [DecidablePred (· ∈ T)] :
    M.transSet s a T = ∑ t ∈ Finset.univ.filter (· ∈ T), M.trans s a t := by
  unfold transSet
  congr 1
  ext t
  simp

/-- Express `transSet` as a sum of indicator values over all states. -/
theorem transSet_eq_sum_indicator (M : EnabledFiniteMDP S A) (s : S) (a : A) (T : Set S) :
    M.transSet s a T = ∑ t : S, T.indicator (fun u ↦ M.trans s a u) t := by
  classical
  rw [transSet_eq_sum_filter]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t ∈ T <;> simp [ht]

/-- Transition probability into `Set.univ` is the full row sum. -/
@[simp]
theorem transSet_univ (M : EnabledFiniteMDP S A) (s : S) (a : A) :
    M.transSet s a Set.univ = ∑ t : S, M.trans s a t := by
  rw [transSet_eq_sum_indicator]
  simp

/-- Transition probability into the empty set is zero. -/
@[simp]
theorem transSet_empty (M : EnabledFiniteMDP S A) (s : S) (a : A) : M.transSet s a ∅ = 0 := by
  rw [transSet_eq_sum_indicator]
  simp

/-- Transition probability into a singleton `{t}` equals `M.trans s a t`. -/
@[simp]
theorem transSet_singleton (M : EnabledFiniteMDP S A) (s : S) (a : A) (t : S) :
    M.transSet s a {t} = M.trans s a t := by
  classical
  rw [transSet_eq_sum_filter]
  have hfilt : Finset.univ.filter (· ∈ ({t} : Set S)) = {t} := by
    ext u
    simp
  rw [hfilt, Finset.sum_singleton]

/-- Set transition probabilities are nonnegative. -/
theorem transSet_nonneg (M : EnabledFiniteMDP S A) (s : S) (a : A) (T : Set S) :
    0 ≤ M.transSet s a T := by
  classical
  rw [transSet_eq_sum_filter]
  exact Finset.sum_nonneg fun t _ ↦ M.trans_nonneg s a t

/-- Set transition probabilities are monotone in the target set. -/
theorem transSet_mono (M : EnabledFiniteMDP S A) (s : S) (a : A) {T₁ T₂ : Set S} (h : T₁ ⊆ T₂) :
    M.transSet s a T₁ ≤ M.transSet s a T₂ := by
  classical
  rw [transSet_eq_sum_filter, transSet_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ ↦ M.trans_nonneg s a t)
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact h ht

/-- Every set transition probability is at most `1`. -/
theorem transSet_le_one (M : EnabledFiniteMDP S A) (s : S) (a : A) (T : Set S) :
    M.transSet s a T ≤ 1 := by
  have h1 : M.transSet s a T ≤ M.transSet s a Set.univ :=
    M.transSet_mono s a (Set.subset_univ T)
  rw [transSet_univ] at h1
  exact h1.trans (M.trans_sum_le_one s a)

/-! ### Enabled actions, terminal states, subclasses, and reachability -/

/-- The set of actions enabled at state `s` (those whose transition row sums to `1`). -/
def enabled (M : EnabledFiniteMDP S A) (s : S) : Set A :=
  {a | ∑ t : S, M.trans s a t = 1}

/-- Definitional characterization of `EnabledFiniteMDP.enabled`. -/
theorem enabled_def (M : EnabledFiniteMDP S A) (s : S) :
    M.enabled s = {a | ∑ t : S, M.trans s a t = 1} := by rfl

/-- Membership in `M.enabled s` is equivalent to row sum equal to `1`. -/
theorem mem_enabled_iff (M : EnabledFiniteMDP S A) {s : S} {a : A} :
    a ∈ M.enabled s ↔ ∑ t : S, M.trans s a t = 1 := by exact Iff.rfl

/-- Non-membership in `M.enabled s` is equivalent to row sum equal to `0`. -/
theorem notMem_enabled_iff_sum_zero (M : EnabledFiniteMDP S A) {s : S} {a : A} :
    a ∉ M.enabled s ↔ ∑ t : S, M.trans s a t = 0 := by
  rw [mem_enabled_iff]
  rcases M.trans_sum_zero_or_one s a with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Transition probabilities vanish for disabled actions. -/
theorem trans_eq_zero_of_notMem_enabled (M : EnabledFiniteMDP S A) {s : S} {a : A}
    (ha : a ∉ M.enabled s) (t : S) : M.trans s a t = 0 :=
  M.trans_eq_zero_of_sum_eq_zero ((M.notMem_enabled_iff_sum_zero).mp ha) t

/-- Any action with a strictly positive transition probability from `s` is enabled at `s`. -/
theorem trans_pos_imp_mem_enabled (M : EnabledFiniteMDP S A) {s : S} {a : A} {t : S}
    (h : 0 < M.trans s a t) : a ∈ M.enabled s := by
  by_contra ha
  have hz := M.trans_eq_zero_of_notMem_enabled ha t
  linarith

/-- The finite set of actions enabled at state `s`. -/
def enabledFinset (M : EnabledFiniteMDP S A) (s : S) : Finset A := by
  classical
  exact Finset.univ.filter (· ∈ M.enabled s)

/-- Membership in `M.enabledFinset s` coincides with membership in `M.enabled s`. -/
@[simp]
theorem mem_enabledFinset (M : EnabledFiniteMDP S A) {s : S} {a : A} :
    a ∈ M.enabledFinset s ↔ a ∈ M.enabled s := by
  classical
  unfold enabledFinset
  simp

/-- Coercing `M.enabledFinset s` to `Set A` recovers `M.enabled s`. -/
theorem coe_enabledFinset (M : EnabledFiniteMDP S A) (s : S) :
    (M.enabledFinset s : Set A) = M.enabled s := by
  ext a
  simp

/-- A state is terminal if no action is enabled at it. -/
def IsMDPTerminal (M : EnabledFiniteMDP S A) (s : S) : Prop :=
  M.enabled s = ∅

/-- Definitional characterization of `EnabledFiniteMDP.IsMDPTerminal`. -/
theorem isMDPTerminal_def (M : EnabledFiniteMDP S A) (s : S) :
    M.IsMDPTerminal s = (M.enabled s = ∅) := by rfl

/-- A state is terminal iff its enabled action set is empty. -/
theorem isMDPTerminal_iff (M : EnabledFiniteMDP S A) {s : S} :
    M.IsMDPTerminal s ↔ M.enabled s = ∅ := by exact Iff.rfl

/-- A state is non-terminal iff it has at least one enabled action. -/
theorem not_isMDPTerminal_iff_nonempty (M : EnabledFiniteMDP S A) {s : S} :
    ¬ M.IsMDPTerminal s ↔ (M.enabled s).Nonempty := by
  rw [isMDPTerminal_iff, Set.nonempty_iff_ne_empty]

/-- All outgoing transition probabilities from a terminal state vanish. -/
theorem trans_eq_zero_of_isMDPTerminal (M : EnabledFiniteMDP S A) {s : S}
    (hs : M.IsMDPTerminal s) (a : A) (t : S) : M.trans s a t = 0 := by
  apply M.trans_eq_zero_of_notMem_enabled _ t
  rw [isMDPTerminal_iff] at hs
  simp [hs]

/-- An MDP is a Markov chain if every state has at most one enabled action. -/
@[expose]
def IsMDPMarkovChain (M : EnabledFiniteMDP S A) : Prop :=
  ∀ s : S, (M.enabled s).Subsingleton

/-- Definitional characterization of `EnabledFiniteMDP.IsMDPMarkovChain`. -/
theorem isMarkovChain_def (M : EnabledFiniteMDP S A) :
    M.IsMDPMarkovChain = (∀ s : S, (M.enabled s).Subsingleton) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsMDPMarkovChain`. -/
theorem isMarkovChain_iff (M : EnabledFiniteMDP S A) :
    M.IsMDPMarkovChain ↔ ∀ s : S, (M.enabled s).Subsingleton := by exact Iff.rfl

/-- Any finite MDP over a subsingleton action space is a Markov chain. -/
theorem isMarkovChain_of_subsingleton [Subsingleton A] (M : EnabledFiniteMDP S A) :
    M.IsMDPMarkovChain := fun _ _ _ _ _ ↦ Subsingleton.elim _ _

/-- An MDP has pairwise disjoint enabled action sets across distinct states. -/
def PairwiseDisjointActions (M : EnabledFiniteMDP S A) : Prop :=
  ∀ s₁ s₂ : S, s₁ ≠ s₂ → Disjoint (M.enabled s₁) (M.enabled s₂)

/-- Definitional characterization of `EnabledFiniteMDP.PairwiseDisjointActions`. -/
theorem pairwiseDisjointActions_def (M : EnabledFiniteMDP S A) :
    M.PairwiseDisjointActions =
      (∀ s₁ s₂ : S, s₁ ≠ s₂ → Disjoint (M.enabled s₁) (M.enabled s₂)) := by rfl

/-- Characterization of `EnabledFiniteMDP.PairwiseDisjointActions`. -/
theorem pairwiseDisjointActions_iff (M : EnabledFiniteMDP S A) :
    M.PairwiseDisjointActions ↔
      ∀ s₁ s₂ : S, s₁ ≠ s₂ → Disjoint (M.enabled s₁) (M.enabled s₂) := by exact Iff.rfl

/-- The next-state probability mass function induced by an enabled action `a` at state `s`. -/
def transPMF (M : EnabledFiniteMDP S A) (s : S) (a : A) (ha : a ∈ M.enabled s) : PMF S :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal (M.trans s a t)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ M.trans_nonneg s a t),
      (M.mem_enabled_iff).mp ha, ENNReal.ofReal_one]

/-- Evaluation of `transPMF` at a successor state `t`. -/
@[simp]
theorem transPMF_apply (M : EnabledFiniteMDP S A) (s : S) (a : A) (ha : a ∈ M.enabled s) (t : S) :
    M.transPMF s a ha t = ENNReal.ofReal (M.trans s a t) := by rfl

/-- Real-valued evaluation of `transPMF` recovers `M.trans s a t`. -/
theorem toReal_transPMF_apply (M : EnabledFiniteMDP S A) (s : S) (a : A) (ha : a ∈ M.enabled s)
    (t : S) : (M.transPMF s a ha t).toReal = M.trans s a t := by
  rw [transPMF_apply, ENNReal.toReal_ofReal (M.trans_nonneg s a t)]

/-- One-step positive-probability transition relation between states. -/
def MDPStepRel (M : EnabledFiniteMDP S A) (s t : S) : Prop :=
  ∃ a : A, 0 < M.trans s a t

/-- Definitional characterization of `EnabledFiniteMDP.MDPStepRel`. -/
theorem mdpStepRel_def (M : EnabledFiniteMDP S A) (s t : S) :
    M.MDPStepRel s t = (∃ a : A, 0 < M.trans s a t) := by rfl

/-- Characterization of `EnabledFiniteMDP.MDPStepRel`. -/
@[simp]
theorem mdpStepRel_iff (M : EnabledFiniteMDP S A) {s t : S} :
    M.MDPStepRel s t ↔ ∃ a : A, 0 < M.trans s a t := by exact Iff.rfl

/-- Reflexive-transitive reachability in the underlying positive-probability transition graph. -/
def MDPReachable (M : EnabledFiniteMDP S A) (s t : S) : Prop :=
  Relation.ReflTransGen M.MDPStepRel s t

/-- Definitional characterization of `EnabledFiniteMDP.MDPReachable`. -/
theorem mdpReachable_def (M : EnabledFiniteMDP S A) (s t : S) :
    M.MDPReachable s t = Relation.ReflTransGen M.MDPStepRel s t := by rfl

/-- Characterization of `EnabledFiniteMDP.MDPReachable`. -/
theorem mdpReachable_iff (M : EnabledFiniteMDP S A) {s t : S} :
    M.MDPReachable s t ↔ Relation.ReflTransGen M.MDPStepRel s t := by exact Iff.rfl

/-- Every state is reachable from itself. -/
@[simp]
theorem mdpReachable_refl (M : EnabledFiniteMDP S A) (s : S) : M.MDPReachable s s :=
  Relation.ReflTransGen.refl

/-- Reachability is transitive. -/
theorem MDPReachable.mdpReachable_trans {M : EnabledFiniteMDP S A} {s t u : S}
    (h₁ : M.MDPReachable s t) (h₂ : M.MDPReachable t u) : M.MDPReachable s u :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A single positive-probability transition witnesses reachability. -/
theorem mdpReachable_of_trans_pos (M : EnabledFiniteMDP S A) {s t : S} {a : A}
    (h : 0 < M.trans s a t) : M.MDPReachable s t :=
  Relation.ReflTransGen.single ⟨a, h⟩

/-- Every state in `M` is reachable from the initial state `M.init`. -/
def AllStatesReachable (M : EnabledFiniteMDP S A) : Prop :=
  ∀ s : S, M.MDPReachable M.init s

/-- Definitional characterization of `EnabledFiniteMDP.AllStatesReachable`. -/
theorem allStatesReachable_def (M : EnabledFiniteMDP S A) :
    M.AllStatesReachable = (∀ s : S, M.MDPReachable M.init s) := by rfl

/-- Characterization of `EnabledFiniteMDP.AllStatesReachable`. -/
theorem allStatesReachable_iff (M : EnabledFiniteMDP S A) :
    M.AllStatesReachable ↔ ∀ s : S, M.MDPReachable M.init s := by exact Iff.rfl

/-! ### Finite paths in an MDP -/

private def isPathSteps (M : EnabledFiniteMDP S A) : S → List (A × S) → Prop
  | _, [] => True
  | s, (a, t) :: rest => 0 < M.trans s a t ∧ M.isPathSteps t rest

private theorem isPathSteps_append_singleton (M : EnabledFiniteMDP S A) (s : S)
    (l : List (A × S)) (a : A) (t : S) :
    M.isPathSteps s (l ++ [(a, t)]) ↔
      M.isPathSteps s l ∧ 0 < M.trans (FiniteHistory.mk s l).histLast a t := by
  induction l generalizing s with
  | nil =>
    simp [isPathSteps, FiniteHistory.histLast_def]
  | cons p rest ih =>
    rcases p with ⟨a', t'⟩
    have hlast : (FiniteHistory.mk s ((a', t') :: rest)).histLast =
        (FiniteHistory.mk t' rest).histLast := by
      cases rest with
      | nil => simp [FiniteHistory.histLast_def]
      | cons q rest' =>
        simp only [FiniteHistory.histLast_def, List.getLast?_cons_cons]
        cases hget : (q :: rest').getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hget) (List.cons_ne_nil q rest')
        | some p => rfl
    simp only [List.cons_append, isPathSteps, ih t', hlast, and_assoc]

/-- A finite history is a valid path in `M` if every transition step has strictly positive
probability. -/
def IsMDPPath (M : EnabledFiniteMDP S A) (h : FiniteHistory S A) : Prop :=
  M.isPathSteps h.head h.steps

/-- Every singleton history is a valid path. -/
@[simp]
theorem isMDPPath_histSingleton (M : EnabledFiniteMDP S A) (s : S) :
    M.IsMDPPath (FiniteHistory.histSingleton s) := by trivial

/-- Extending a history by `(a, t)` yields a path iff `h` is a path and `M.trans h.histLast a t >
0`. -/
@[simp]
theorem isMDPPath_histSnoc_iff (M : EnabledFiniteMDP S A) (h : FiniteHistory S A) (a : A) (t : S) :
    M.IsMDPPath (h.histSnoc a t) ↔ M.IsMDPPath h ∧ 0 < M.trans h.histLast a t := by
  cases h with
  | mk s steps =>
    simpa [IsMDPPath, FiniteHistory.histSnoc_def] using
      M.isPathSteps_append_singleton s steps a t

/-- Concatenating compatible histories preserves path validity in both directions. -/
theorem isMDPPath_histAppend_iff (M : EnabledFiniteMDP S A) {h₁ h₂ : FiniteHistory S A}
    (heq : h₁.histLast = h₂.head) :
    M.IsMDPPath (h₁.histAppend h₂) ↔ M.IsMDPPath h₁ ∧ M.IsMDPPath h₂ := by
  induction h₂ using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp
  | hsnoc h₂ a t ih =>
    have heq' : h₁.histLast = h₂.head := heq
    have hlast : (h₁.histAppend h₂).histLast = h₂.histLast :=
      FiniteHistory.histLast_histAppend_eq h₁ h₂ heq'
    rw [FiniteHistory.histAppend_histSnoc, isMDPPath_histSnoc_iff, isMDPPath_histSnoc_iff, ih heq',
      hlast, and_assoc]

/-- Every prefix of a valid path is a valid path. -/
theorem isMDPPath_histTake (M : EnabledFiniteMDP S A) {h : FiniteHistory S A} (hp : M.IsMDPPath h)
    (n : ℕ) :
    M.IsMDPPath (h.histTake n) := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    have ht : (FiniteHistory.histSingleton s : FiniteHistory S A).histTake n =
        FiniteHistory.histSingleton s := by
      ext <;> simp [FiniteHistory.histTake_def, FiniteHistory.histSingleton_def]
    rw [ht]
    exact M.isMDPPath_histSingleton s
  | hsnoc h a t ih =>
    rw [isMDPPath_histSnoc_iff] at hp
    by_cases hn : n ≤ h.histLength
    · rw [FiniteHistory.histTake_histSnoc_of_le h a t hn]
      exact ih hp.1
    · have hge : (h.histSnoc a t).steps.length ≤ n := by
        rw [← FiniteHistory.histLength_def, FiniteHistory.histLength_histSnoc]
        omega
      have ht : (h.histSnoc a t).histTake n = h.histSnoc a t :=
        FiniteHistory.ext (FiniteHistory.head_histTake _ _)
          (by rw [FiniteHistory.steps_histTake, List.take_of_length_le hge])
      rw [ht, isMDPPath_histSnoc_iff]
      exact hp

/-- The final state of a valid path is reachable from its initial state. -/
theorem mdpReachable_of_isMDPPath (M : EnabledFiniteMDP S A) {h : FiniteHistory S A}
    (hp : M.IsMDPPath h) :
    M.MDPReachable h.head h.histLast := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp
  | hsnoc h a t ih =>
    rw [isMDPPath_histSnoc_iff] at hp
    rw [FiniteHistory.head_histSnoc, FiniteHistory.histLast_histSnoc]
    exact (ih hp.1).trans (M.mdpReachable_of_trans_pos hp.2)

/-- A finite history is non-maximal if its final state is non-terminal. -/
def IsNonMaximal (M : EnabledFiniteMDP S A) (h : FiniteHistory S A) : Prop :=
  ¬ M.IsMDPTerminal h.histLast

/-- Definitional characterization of `EnabledFiniteMDP.IsNonMaximal`. -/
theorem isNonMaximal_def (M : EnabledFiniteMDP S A) (h : FiniteHistory S A) :
    M.IsNonMaximal h = ¬ M.IsMDPTerminal h.histLast := by rfl

/-- Characterization of `EnabledFiniteMDP.IsNonMaximal`. -/
@[simp]
theorem isNonMaximal_iff (M : EnabledFiniteMDP S A) (h : FiniteHistory S A) :
    M.IsNonMaximal h ↔ ¬ M.IsMDPTerminal h.histLast := by exact Iff.rfl

end EnabledFiniteMDP

/-! ### Schedulers -/

/-- A general history-dependent randomized scheduler for a finite MDP `M`, assigning to each
finite history a probability mass function over actions whose support is contained in the enabled
actions whenever the final state is non-terminal. -/
@[ext]
structure MDPScheduler {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : EnabledFiniteMDP S A) where
  /-- Action distribution chosen after observing a finite history. -/
  choose : FiniteHistory S A → PMF A
  /-- At every non-terminal history, every action assigned positive mass is enabled. -/
  choose_support :
    ∀ h : FiniteHistory S A, ¬ M.IsMDPTerminal h.histLast → ∀ a : A, 0 < choose h a →
      a ∈ M.enabled h.histLast

namespace MDPScheduler

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A}

/-- A scheduler is deterministic if at every non-terminal history it selects a point mass. -/
def IsDeterministicMDPSched (σ : MDPScheduler M) : Prop :=
  ∀ h : FiniteHistory S A, ¬ M.IsMDPTerminal h.histLast → ∃ a : A, σ.choose h = PMF.pure a

/-- Definitional characterization of `MDPScheduler.IsDeterministicMDPSched`. -/
theorem isDeterministicMDPSched_def (σ : MDPScheduler M) :
    σ.IsDeterministicMDPSched =
      (∀ h : FiniteHistory S A, ¬ M.IsMDPTerminal h.histLast →
        ∃ a : A, σ.choose h = PMF.pure a) := by
  rfl

/-- Characterization of `MDPScheduler.IsDeterministicMDPSched`. -/
theorem isDeterministicMDPSched_iff (σ : MDPScheduler M) :
    σ.IsDeterministicMDPSched ↔
      ∀ h : FiniteHistory S A, ¬ M.IsMDPTerminal h.histLast → ∃ a : A, σ.choose h = PMF.pure a := by
  exact Iff.rfl

/-- A scheduler is memoryless (Markovian) if its action distribution depends only on the current
final state. -/
def IsMemoryless (σ : MDPScheduler M) : Prop :=
  ∀ h₁ h₂ : FiniteHistory S A, h₁.histLast = h₂.histLast → σ.choose h₁ = σ.choose h₂

/-- Definitional characterization of `MDPScheduler.IsMemoryless`. -/
theorem isMemoryless_def (σ : MDPScheduler M) :
    σ.IsMemoryless =
      (∀ h₁ h₂ : FiniteHistory S A, h₁.histLast = h₂.histLast → σ.choose h₁ = σ.choose h₂) := by rfl

/-- Characterization of `MDPScheduler.IsMemoryless`. -/
theorem isMemoryless_iff (σ : MDPScheduler M) :
    σ.IsMemoryless ↔
      ∀ h₁ h₂ : FiniteHistory S A, h₁.histLast = h₂.histLast → σ.choose h₁ = σ.choose h₂ := by
  exact Iff.rfl

/-- The schedResidual (shifted) scheduler after prefix history `π`, which applies `σ` to
`π.histAppend ζ`
on continuations `ζ` starting at `π.histLast` and falls back to `σ` otherwise. -/
@[expose]
def schedResidual (σ : MDPScheduler M) (π : FiniteHistory S A) : MDPScheduler M where
  choose ζ := by
    classical
    exact if ζ.head = π.histLast then σ.choose (π.histAppend ζ) else σ.choose ζ
  choose_support ζ hnt a ha := by
    classical
    by_cases heq : ζ.head = π.histLast
    · simp only [heq, ↓reduceIte] at ha
      have hlast : (π.histAppend ζ).histLast = ζ.histLast :=
        FiniteHistory.histLast_histAppend_eq π ζ heq.symm
      rw [← hlast] at hnt ⊢
      exact σ.choose_support (π.histAppend ζ) hnt a ha
    · simp only [heq, ↓reduceIte] at ha
      exact σ.choose_support ζ hnt a ha

/-- Evaluation of `σ.schedResidual π` on a continuation history whose head matches `π.histLast`. -/
theorem schedResidual_choose_of_head_eq (σ : MDPScheduler M) (π ζ : FiniteHistory S A)
    (heq : ζ.head = π.histLast) : (σ.schedResidual π).choose ζ = σ.choose (π.histAppend ζ) := by
  classical
  change (if ζ.head = π.histLast then σ.choose (π.histAppend ζ) else σ.choose ζ) = _
  simp [heq]

/-- Evaluation of `σ.schedResidual π` on a history whose head differs from `π.histLast`. -/
theorem schedResidual_choose_of_head_ne (σ : MDPScheduler M) (π ζ : FiniteHistory S A)
    (hne : ζ.head ≠ π.histLast) : (σ.schedResidual π).choose ζ = σ.choose ζ := by
  classical
  change (if ζ.head = π.histLast then σ.choose (π.histAppend ζ) else σ.choose ζ) = _
  simp [hne]

/-- Explicit case-split formula for `(σ.schedResidual π).choose ζ`. -/
theorem schedResidual_choose_def (σ : MDPScheduler M) (π ζ : FiniteHistory S A)
    [Decidable (ζ.head = π.histLast)] :
    (σ.schedResidual π).choose ζ = if ζ.head =
      π.histLast then σ.choose (π.histAppend ζ) else σ.choose ζ := by
  by_cases h : ζ.head = π.histLast
  · simp [h, schedResidual_choose_of_head_eq]
  · simp [h, schedResidual_choose_of_head_ne]

/-- Iterating schedResidual schedulers along compatible prefixes agrees with taking the
schedResidual along
the concatenated prefix. -/
theorem schedResidual_schedResidual_choose (σ : MDPScheduler M) {π₁ π₂ ζ : FiniteHistory S A}
    (h12 : π₁.histLast = π₂.head) (h2ζ : ζ.head = π₂.histLast) :
    ((σ.schedResidual π₁).schedResidual π₂).choose ζ =
      (σ.schedResidual (π₁.histAppend π₂)).choose ζ := by
  have hlast : (π₁.histAppend π₂).histLast = π₂.histLast :=
    FiniteHistory.histLast_histAppend_eq π₁ π₂ h12
  rw [schedResidual_choose_of_head_eq (σ.schedResidual π₁) π₂ ζ h2ζ,
    schedResidual_choose_of_head_eq σ π₁ (π₂.histAppend ζ) (by simpa using h12.symm),
    schedResidual_choose_of_head_eq σ (π₁.histAppend π₂) ζ (h2ζ.trans hlast.symm),
    FiniteHistory.histAppend_assoc]

private def isSchedPathAux (σ : MDPScheduler M) :
    FiniteHistory S A → List (A × S) → Prop
  | _, [] => True
  | pref, (a, t) :: rest =>
    0 < σ.choose pref a ∧ 0 < M.trans pref.histLast a t ∧
      isSchedPathAux σ (pref.histSnoc a t) rest

private theorem isSchedPathAux_append_singleton (σ : MDPScheduler M)
    (pref : FiniteHistory S A) (l : List (A × S)) (a : A) (t : S) :
    isSchedPathAux σ pref (l ++ [(a, t)]) ↔
      isSchedPathAux σ pref l ∧
        0 < σ.choose ⟨pref.head, pref.steps ++ l⟩ a ∧
        0 < M.trans (FiniteHistory.mk pref.head (pref.steps ++ l)).histLast a t := by
  induction l generalizing pref with
  | nil =>
    simp [isSchedPathAux]
  | cons p rest ih =>
    rcases p with ⟨a', t'⟩
    simp only [List.cons_append, isSchedPathAux, ih (pref.histSnoc a' t'),
      FiniteHistory.head_histSnoc, FiniteHistory.steps_histSnoc, List.append_assoc,
      List.nil_append, and_assoc]

/-- A finite history is a `σ`-path if every transition step has strictly positive scheduler and
transition probability. -/
def IsSchedPath (σ : MDPScheduler M) (h : FiniteHistory S A) : Prop :=
  isSchedPathAux σ (FiniteHistory.histSingleton h.head) h.steps

/-- Every singleton history is a `σ`-path. -/
@[simp]
theorem isSchedPath_singleton (σ : MDPScheduler M) (s : S) :
    σ.IsSchedPath (FiniteHistory.histSingleton s) := by trivial

/-- Extending a history by `(a, t)` yields a `σ`-path iff `h` is a `σ`-path, `σ.choose h a > 0`,
and `M.trans h.histLast a t > 0`. -/
@[simp]
theorem isSchedPath_snoc_iff (σ : MDPScheduler M) (h : FiniteHistory S A) (a : A) (t : S) :
    σ.IsSchedPath (h.histSnoc a t) ↔
      σ.IsSchedPath h ∧ 0 < σ.choose h a ∧ 0 < M.trans h.histLast a t := by
  cases h with
  | mk s steps =>
    simpa [IsSchedPath, FiniteHistory.histSnoc_def, FiniteHistory.histSingleton_def] using
      isSchedPathAux_append_singleton σ (FiniteHistory.histSingleton s) steps a t

/-- Every `σ`-path is a valid path of the underlying MDP. -/
theorem isMDPPath_of_isSchedPath (σ : MDPScheduler M) {h : FiniteHistory S A}
    (hs : σ.IsSchedPath h) : M.IsMDPPath h := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    exact M.isMDPPath_histSingleton s
  | hsnoc h a t ih =>
    rw [isSchedPath_snoc_iff] at hs
    rw [EnabledFiniteMDP.isMDPPath_histSnoc_iff]
    exact ⟨ih hs.1, hs.2.2⟩

/-- Concatenating compatible histories yields a `σ`-path iff the prefix is a `σ`-path and the
suffix is a `(σ.schedResidual h₁)`-path. -/
theorem isSchedPath_append_iff (σ : MDPScheduler M) {h₁ h₂ : FiniteHistory S A}
    (heq : h₁.histLast = h₂.head) :
    σ.IsSchedPath (h₁.histAppend h₂) ↔ σ.IsSchedPath h₁ ∧ (σ.schedResidual h₁).IsSchedPath h₂ := by
  induction h₂ using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp
  | hsnoc h₂ a t ih =>
    have heq' : h₁.histLast = h₂.head := heq
    have hlast : (h₁.histAppend h₂).histLast = h₂.histLast :=
      FiniteHistory.histLast_histAppend_eq h₁ h₂ heq'
    have hres : (σ.schedResidual h₁).choose h₂ = σ.choose (h₁.histAppend h₂) :=
      σ.schedResidual_choose_of_head_eq h₁ h₂ heq'.symm
    rw [FiniteHistory.histAppend_histSnoc, isSchedPath_snoc_iff, isSchedPath_snoc_iff,
      ih heq', hlast, hres, and_assoc]

end MDPScheduler

/-- A memoryless randomized (MR) scheduler choosing an action distribution solely from the
current state. -/
@[ext]
structure MRScheduler {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : EnabledFiniteMDP S A) where
  /-- Action distribution chosen at each state. -/
  actDist : S → PMF A
  /-- At every non-terminal state, every action with positive mass is enabled. -/
  actDist_support : ∀ s : S, ¬ M.IsMDPTerminal s → ∀ a : A, 0 < actDist s a → a ∈ M.enabled s

namespace MRScheduler

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A}

/-- View a memoryless randomized scheduler as a general history-dependent scheduler. -/
def toScheduler (σ : MRScheduler M) : MDPScheduler M where
  choose h := σ.actDist h.histLast
  choose_support h hnt a ha := σ.actDist_support h.histLast hnt a ha

/-- Evaluation of `MRScheduler.toScheduler`. -/
@[simp]
theorem toScheduler_choose (σ : MRScheduler M) (h : FiniteHistory S A) :
    σ.toScheduler.choose h = σ.actDist h.histLast := by rfl

/-- Every memoryless randomized scheduler is memoryless as a general scheduler. -/
theorem isMemoryless_toScheduler (σ : MRScheduler M) : σ.toScheduler.IsMemoryless := by
  intro h₁ h₂ heq
  simp [heq]

/-- Taking the schedResidual of a memoryless randomized scheduler leaves it unchanged. -/
theorem schedResidual_toScheduler (σ : MRScheduler M) (π : FiniteHistory S A) :
    σ.toScheduler.schedResidual π = σ.toScheduler := by
  ext ζ a
  by_cases heq : ζ.head = π.histLast
  · rw [MDPScheduler.schedResidual_choose_of_head_eq _ _ _ heq, toScheduler_choose,
      toScheduler_choose, FiniteHistory.histLast_histAppend_eq π ζ heq.symm]
  · rw [MDPScheduler.schedResidual_choose_of_head_ne _ _ _ heq]

end MRScheduler

/-- A memoryless deterministic (MD) scheduler assigning a single action to each state. -/
@[ext]
structure MDScheduler {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : EnabledFiniteMDP S A) where
  /-- Action selected at each state. -/
  act : S → A
  /-- At every non-terminal state, the selected action is enabled. -/
  act_mem : ∀ s : S, ¬ M.IsMDPTerminal s → act s ∈ M.enabled s

namespace MDScheduler

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A}

/-- View a memoryless deterministic scheduler as a memoryless randomized scheduler. -/
def toMRScheduler (σ : MDScheduler M) : MRScheduler M where
  actDist s := PMF.pure (σ.act s)
  actDist_support s hnt a ha := by
    have hEq : a = σ.act s := by
      by_contra hne
      simp [PMF.pure_apply, hne] at ha
    rw [hEq]
    exact σ.act_mem s hnt

/-- Evaluation of `MDScheduler.toMRScheduler`. -/
@[simp]
theorem toMRScheduler_actDist (σ : MDScheduler M) (s : S) :
    σ.toMRScheduler.actDist s = PMF.pure (σ.act s) := by rfl

/-- View a memoryless deterministic scheduler as a general scheduler. -/
def toScheduler (σ : MDScheduler M) : MDPScheduler M :=
  σ.toMRScheduler.toScheduler

/-- Evaluation of `MDScheduler.toScheduler`. -/
@[simp]
theorem toScheduler_choose (σ : MDScheduler M) (h : FiniteHistory S A) :
    σ.toScheduler.choose h = PMF.pure (σ.act h.histLast) := by rfl

/-- Every memoryless deterministic scheduler is deterministic as a general scheduler. -/
theorem isDeterministicMDPSched_toScheduler (σ : MDScheduler M)
    : σ.toScheduler.IsDeterministicMDPSched := by
  intro h _
  exact ⟨σ.act h.histLast, rfl⟩

/-- Every memoryless deterministic scheduler is memoryless as a general scheduler. -/
theorem isMemoryless_toScheduler (σ : MDScheduler M) : σ.toScheduler.IsMemoryless :=
  σ.toMRScheduler.isMemoryless_toScheduler

end MDScheduler

/-- A finite-memory scheduler with memory mode space `Q`, updating its memory state along
transitions and selecting action distributions from the current state and memory mode. -/
structure FiniteMemoryScheduler {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : EnabledFiniteMDP S A) (Q : Type w) where
  /-- Initial memory mode assigned to a starting state. -/
  initMem : S → Q
  /-- Deterministic memory transition after taking an action and reaching a successor state. -/
  nextMem : Q → A → S → Q
  /-- Action distribution chosen at a given state and memory mode. -/
  actDist : S → Q → PMF A
  /-- At every non-terminal state and memory mode, every positively weighted action is enabled. -/
  actDist_support :
    ∀ s : S, ∀ q : Q, ¬ M.IsMDPTerminal s → ∀ a : A, 0 < actDist s q a → a ∈ M.enabled s

namespace FiniteMemoryScheduler

variable {S : Type u} {A : Type v} {Q : Type w} [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A}

/-- The memory mode reached after executing a finite history `h`. -/
def memAfter (σ : FiniteMemoryScheduler M Q) (h : FiniteHistory S A) : Q :=
  h.steps.foldl (fun q p ↦ σ.nextMem q p.1 p.2) (σ.initMem h.head)

/-- Definitional characterization of `FiniteMemoryScheduler.memAfter`. -/
theorem memAfter_def (σ : FiniteMemoryScheduler M Q) (h : FiniteHistory S A) :
    σ.memAfter h = h.steps.foldl (fun q p ↦ σ.nextMem q p.1 p.2) (σ.initMem h.head) := by rfl

/-- Memory mode at a singleton history is `initMem`. -/
@[simp]
theorem memAfter_singleton (σ : FiniteMemoryScheduler M Q) (s : S) :
    σ.memAfter (FiniteHistory.histSingleton s) = σ.initMem s := by rfl

/-- Memory update law for extending a history by one step. -/
@[simp]
theorem memAfter_snoc (σ : FiniteMemoryScheduler M Q) (h : FiniteHistory S A)
    (a : A) (t : S) : σ.memAfter (h.histSnoc a t) = σ.nextMem (σ.memAfter h) a t := by
  simp [memAfter_def, FiniteHistory.histSnoc_def, List.foldl_append]

/-- View a finite-memory scheduler as a general history-dependent scheduler. -/
def toScheduler (σ : FiniteMemoryScheduler M Q) : MDPScheduler M where
  choose h := σ.actDist h.histLast (σ.memAfter h)
  choose_support h hnt a ha := σ.actDist_support h.histLast (σ.memAfter h) hnt a ha

/-- Evaluation of `FiniteMemoryScheduler.toScheduler`. -/
@[simp]
theorem toScheduler_choose (σ : FiniteMemoryScheduler M Q) (h : FiniteHistory S A) :
    σ.toScheduler.choose h = σ.actDist h.histLast (σ.memAfter h) := by rfl

end FiniteMemoryScheduler

/-- Embed a memoryless randomized scheduler as a trivial-memory (`PUnit`) finite-memory
scheduler. -/
def MRScheduler.toFiniteMemoryScheduler {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    {M : EnabledFiniteMDP S A} (σ : MRScheduler M) : FiniteMemoryScheduler M PUnit where
  initMem _ := PUnit.unit
  nextMem _ _ _ := PUnit.unit
  actDist s _ := σ.actDist s
  actDist_support s _ hnt a ha := σ.actDist_support s hnt a ha

/-- Action distribution of `MRScheduler.toFiniteMemoryScheduler`. -/
@[simp]
theorem MRScheduler.toFiniteMemoryScheduler_actDist {S : Type u} {A : Type v}
    [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A} (σ : MRScheduler M) (s : S) (q : PUnit) :
    σ.toFiniteMemoryScheduler.actDist s q = σ.actDist s := by rfl

/-- Embedding an `MRScheduler` into `FiniteMemoryScheduler M PUnit` preserves the induced general
scheduler. -/
@[simp]
theorem MRScheduler.toFiniteMemoryScheduler_toScheduler {S : Type u} {A : Type v}
    [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A} (σ : MRScheduler M) :
    σ.toFiniteMemoryScheduler.toScheduler = σ.toScheduler := by
  ext h a
  rfl

/-! ### Finite-path probabilities -/

namespace EnabledFiniteMDP

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

private def pathProbAux (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) :
    FiniteHistory S A → List (A × S) → ℝ
  | _, [] => 1
  | pref, (a, t) :: rest =>
    (σ.choose pref a).toReal * M.trans pref.histLast a t *
      M.pathProbAux σ (pref.histSnoc a t) rest

private theorem pathProbAux_append_singleton (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (pref : FiniteHistory S A) (l : List (A × S)) (a : A) (t : S) :
    M.pathProbAux σ pref (l ++ [(a, t)]) =
      M.pathProbAux σ pref l * (σ.choose ⟨pref.head, pref.steps ++ l⟩ a).toReal *
        M.trans (FiniteHistory.mk pref.head (pref.steps ++ l)).histLast a t := by
  induction l generalizing pref with
  | nil =>
    simp [pathProbAux]
  | cons p rest ih =>
    rcases p with ⟨a', t'⟩
    simp only [List.cons_append, pathProbAux, ih (pref.histSnoc a' t'),
      FiniteHistory.head_histSnoc, FiniteHistory.steps_histSnoc, List.append_assoc,
      List.nil_append]
    ring

/-- The probability of observing finite history `h` starting from `h.head` under scheduler `σ`. -/
def pathProb (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (h : FiniteHistory S A) : ℝ :=
  M.pathProbAux σ (FiniteHistory.histSingleton h.head) h.steps

/-- A singleton history has path probability `1`. -/
@[simp]
theorem pathProb_singleton (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) :
    M.pathProb σ (FiniteHistory.histSingleton s) = 1 := by rfl

/-- One-step multiplicative recursion for `pathProb` under `snoc`. -/
@[simp]
theorem pathProb_snoc (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (h : FiniteHistory S A)
    (a : A) (t : S) :
    M.pathProb σ (h.histSnoc a t) =
      M.pathProb σ h * (σ.choose h a).toReal * M.trans h.histLast a t := by
  cases h with
  | mk s steps =>
    simpa [pathProb, FiniteHistory.histSnoc_def, FiniteHistory.histSingleton_def] using
      M.pathProbAux_append_singleton σ (FiniteHistory.histSingleton s) steps a t

/-- Every finite-path probability is nonnegative. -/
theorem pathProb_nonneg (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (h : FiniteHistory S A) :
    0 ≤ M.pathProb σ h := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp
  | hsnoc h a t ih =>
    rw [pathProb_snoc]
    exact mul_nonneg (mul_nonneg ih ENNReal.toReal_nonneg) (M.trans_nonneg h.histLast a t)

/-- Every finite-path probability is at most `1`. -/
theorem pathProb_le_one (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (h : FiniteHistory S A) :
    M.pathProb σ h ≤ 1 := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp
  | hsnoc h a t ih =>
    rw [pathProb_snoc]
    have hact : (σ.choose h a).toReal ≤ 1 := by
      have hle : σ.choose h a ≤ 1 := PMF.coe_le_one (σ.choose h) a
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
    have h1 : M.pathProb σ h * (σ.choose h a).toReal ≤ 1 := by
      nlinarith [M.pathProb_nonneg σ h, ENNReal.toReal_nonneg (a := σ.choose h a)]
    nlinarith [M.pathProb_nonneg σ h, ENNReal.toReal_nonneg (a := σ.choose h a),
      M.trans_nonneg h.histLast a t, M.trans_le_one h.histLast a t]

/-- A finite history has strictly positive path probability iff it is a `σ`-path. -/
theorem pathProb_pos_iff_isSchedPath (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (h : FiniteHistory S A) : 0 < M.pathProb σ h ↔ σ.IsSchedPath h := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp
  | hsnoc h a t ih =>
    rw [pathProb_snoc, MDPScheduler.isSchedPath_snoc_iff, ← ih]
    have hneTop : σ.choose h a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have htoReal : 0 < (σ.choose h a).toReal ↔ 0 < σ.choose h a := by
      rw [ENNReal.toReal_pos_iff]
      exact ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, lt_top_iff_ne_top.mpr hneTop⟩⟩
    have hp0 := M.pathProb_nonneg σ h
    have hq0 : 0 ≤ (σ.choose h a).toReal := ENNReal.toReal_nonneg
    have hr0 := M.trans_nonneg h.histLast a t
    rw [← htoReal]
    constructor
    · intro hpos
      refine ⟨?_, ?_, ?_⟩
      · by_contra hle
        have hz : M.pathProb σ h = 0 := le_antisymm (not_lt.mp hle) hp0
        simp [hz] at hpos
      · by_contra hle
        have hz : (σ.choose h a).toReal = 0 := le_antisymm (not_lt.mp hle) hq0
        simp [hz] at hpos
      · by_contra hle
        have hz : M.trans h.histLast a t = 0 := le_antisymm (not_lt.mp hle) hr0
        simp [hz] at hpos
    · rintro ⟨hp, hq, hr⟩
      exact mul_pos (mul_pos hp hq) hr

/-- Multiplicative factorization of `pathProb` along compatible history concatenation via the
schedResidual scheduler. -/
theorem pathProb_append (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {h₁ h₂ : FiniteHistory S A} (heq : h₁.histLast = h₂.head) :
    M.pathProb σ (h₁.histAppend h₂) = M.pathProb σ h₁ * M.pathProb (σ.schedResidual h₁) h₂ := by
  induction h₂ using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp
  | hsnoc h₂ a t ih =>
    have heq' : h₁.histLast = h₂.head := heq
    have hlast : (h₁.histAppend h₂).histLast = h₂.histLast :=
      FiniteHistory.histLast_histAppend_eq h₁ h₂ heq'
    have hres : (σ.schedResidual h₁).choose h₂ = σ.choose (h₁.histAppend h₂) :=
      σ.schedResidual_choose_of_head_eq h₁ h₂ heq'.symm
    rw [FiniteHistory.histAppend_histSnoc, pathProb_snoc, pathProb_snoc, ih heq', hlast, hres]
    ring

/-- At a non-terminal history, summing one-step extension probabilities over all actions and
successor states recovers `M.pathProb σ h`. -/
theorem sum_snoc_pathProb_of_not_isTerminal (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {h : FiniteHistory S A} (hnt : ¬ M.IsMDPTerminal h.histLast) :
    ∑ a : A, ∑ t : S, M.pathProb σ (h.histSnoc a t) = M.pathProb σ h := by
  calc
    ∑ a : A, ∑ t : S, M.pathProb σ (h.histSnoc a t)
      = ∑ a : A, ∑ t : S, M.pathProb σ h * (σ.choose h a).toReal * M.trans h.histLast a t := by
        simp [pathProb_snoc]
    _ = M.pathProb σ h * ∑ a : A, (σ.choose h a).toReal * ∑ t : S, M.trans h.histLast a t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, mul_assoc]
    _ = M.pathProb σ h * ∑ a : A, (σ.choose h a).toReal := by
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hpos : 0 < σ.choose h a
        · have ha : a ∈ M.enabled h.histLast := σ.choose_support h hnt a hpos
          rw [(M.mem_enabled_iff).mp ha, mul_one]
        · have hz : σ.choose h a = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
          simp [hz]
    _ = M.pathProb σ h := by
        rw [PMF.sum_toReal_eq_one, mul_one]

/-- At a terminal history, all one-step extension probabilities sum to zero. -/
theorem sum_snoc_pathProb_of_isTerminal (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    {h : FiniteHistory S A} (ht : M.IsMDPTerminal h.histLast) :
    ∑ a : A, ∑ t : S, M.pathProb σ (h.histSnoc a t) = 0 := by
  simp [pathProb_snoc, M.trans_eq_zero_of_isMDPTerminal ht]

/-- For every history `h`, the sum of one-step extension probabilities is at most
`M.pathProb σ h`. -/
theorem sum_snoc_pathProb_le (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (h : FiniteHistory S A)
    :
    ∑ a : A, ∑ t : S, M.pathProb σ (h.histSnoc a t) ≤ M.pathProb σ h := by
  by_cases ht : M.IsMDPTerminal h.histLast
  · rw [M.sum_snoc_pathProb_of_isTerminal σ ht]
    exact M.pathProb_nonneg σ h
  · exact le_of_eq (M.sum_snoc_pathProb_of_not_isTerminal σ ht)

private def finSnocEquiv (n : ℕ) :
    (Fin n → A × S) × (A × S) ≃ (Fin (n + 1) → A × S) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv := fun ⟨g, p⟩ ↦ by
    exact Prod.ext (Fin.init_snoc (α := fun _ ↦ A × S) p g)
      (Fin.snoc_last (α := fun _ ↦ A × S) p g)
  right_inv f := Fin.snoc_init_self f

omit [Fintype S] [Fintype A] in
private theorem history_ofFn_finSnoc (s : S) {n : ℕ} (g : Fin n → A × S) (a : A) (t : S) :
    (⟨s, List.ofFn (finSnocEquiv n (g, (a, t)))⟩ : FiniteHistory S A) =
      (⟨s, List.ofFn g⟩ : FiniteHistory S A).histSnoc a t := by
  refine FiniteHistory.ext (by simp) ?_
  rw [FiniteHistory.steps_histSnoc]
  dsimp only [finSnocEquiv, Equiv.coe_fn_mk]
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The total probability of all length-`n` histories starting from `s` is at most `1`. -/
theorem sum_pathProb_length_le_one (M : EnabledFiniteMDP S A) (σ : MDPScheduler M) (s : S) (n : ℕ) :
    ∑ f : Fin n → A × S, M.pathProb σ ⟨s, List.ofFn f⟩ ≤ 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, List.ofFn_zero, ← FiniteHistory.histSingleton_def, M.pathProb_singleton]
  | succ n ih =>
    rw [← Equiv.sum_comp (finSnocEquiv (S := S) (A := A) n), Fintype.sum_prod_type]
    have hstep : ∀ g : Fin n → A × S,
        ∑ p : A × S, M.pathProb σ ⟨s, List.ofFn (finSnocEquiv n (g, p))⟩ ≤
          M.pathProb σ ⟨s, List.ofFn g⟩ := fun g ↦ by
      rw [Fintype.sum_prod_type]
      simp_rw [history_ofFn_finSnoc]
      exact M.sum_snoc_pathProb_le σ ⟨s, List.ofFn g⟩
    exact (Finset.sum_le_sum fun g _ ↦ hstep g).trans ih

/-- If `M` has no terminal states, the probabilities of all length-`n` histories starting from `s`
sum to `1`. -/
theorem sum_pathProb_length_eq_one (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (hnt : ∀ s' : S, ¬ M.IsMDPTerminal s') (s : S) (n : ℕ) :
    ∑ f : Fin n → A × S, M.pathProb σ ⟨s, List.ofFn f⟩ = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, List.ofFn_zero, ← FiniteHistory.histSingleton_def, M.pathProb_singleton]
  | succ n ih =>
    rw [← Equiv.sum_comp (finSnocEquiv (S := S) (A := A) n), Fintype.sum_prod_type]
    have hstep : ∀ g : Fin n → A × S,
        ∑ p : A × S, M.pathProb σ ⟨s, List.ofFn (finSnocEquiv n (g, p))⟩ =
          M.pathProb σ ⟨s, List.ofFn g⟩ := fun g ↦ by
      rw [Fintype.sum_prod_type]
      simp_rw [history_ofFn_finSnoc]
      exact M.sum_snoc_pathProb_of_not_isTerminal σ (hnt _)
    simp_rw [hstep]
    exact ih

end EnabledFiniteMDP

/-! ### Non-degenerate witnesses -/

/-- An explicit 3-state, 2-action finite MDP with non-terminal states `0` (two enabled branching
actions with probabilities `1/2`, `1/2`) and `1` (one enabled action), and terminal state `2`. -/
@[expose] def exampleFiniteMDP : EnabledFiniteMDP (Fin 3) (Fin 2) where
  init := 0
  trans s a t := match s, a, t with
    | 0, 0, 1 => (1 : ℝ) / 2
    | 0, 0, 2 => (1 : ℝ) / 2
    | 0, 1, 0 => (1 : ℝ) / 2
    | 0, 1, 1 => (1 : ℝ) / 2
    | 1, 0, 2 => 1
    | _, _, _ => 0
  trans_nonneg s a t := by
    fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  trans_sum_zero_or_one s a := by
    fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_three] <;> norm_num

/-- At state `0`, both actions `0` and `1` are enabled in `exampleFiniteMDP`. -/
theorem exampleFiniteMDP_enabled_zero (a : Fin 2) : a ∈ exampleFiniteMDP.enabled 0 := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  fin_cases a <;> simp [exampleFiniteMDP, Fin.sum_univ_three] <;> norm_num

/-- At state `1`, action `0` is enabled in `exampleFiniteMDP`. -/
theorem exampleFiniteMDP_enabled_one : (0 : Fin 2) ∈ exampleFiniteMDP.enabled 1 := by
  rw [EnabledFiniteMDP.mem_enabled_iff]
  simp [exampleFiniteMDP, Fin.sum_univ_three]

/-- State `2` is terminal in `exampleFiniteMDP`. -/
theorem exampleFiniteMDP_isTerminal_two : exampleFiniteMDP.IsMDPTerminal 2 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]
  ext a
  simp only [EnabledFiniteMDP.mem_enabled_iff, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> simp [exampleFiniteMDP]

/-- `exampleFiniteMDP` is not a Markov chain because state `0` has two enabled actions. -/
theorem exampleFiniteMDP_not_isMDPMarkovChain : ¬ exampleFiniteMDP.IsMDPMarkovChain := by
  intro hmc
  have hEq : (0 : Fin 2) = 1 :=
    hmc 0 (exampleFiniteMDP_enabled_zero 0) (exampleFiniteMDP_enabled_zero 1)
  exact absurd hEq (by decide)

/-- Every state of `exampleFiniteMDP` is reachable from `exampleFiniteMDP.init`. -/
theorem exampleFiniteMDP_allStatesReachable : exampleFiniteMDP.AllStatesReachable := by
  intro s
  fin_cases s
  · exact exampleFiniteMDP.mdpReachable_refl 0
  · exact exampleFiniteMDP.mdpReachable_of_trans_pos (a := 0)
      (by norm_num [exampleFiniteMDP])
  · exact exampleFiniteMDP.mdpReachable_of_trans_pos (a := 0)
      (by norm_num [exampleFiniteMDP])

/-- Existence of a non-degenerate 3-state, 2-action finite MDP that is not a Markov chain, has
both non-terminal and terminal states, and has all states reachable from the initial state. -/
theorem exists_nontrivial_finiteMDP :
    ∃ M : EnabledFiniteMDP (Fin 3) (Fin 2),
      ¬ M.IsMDPMarkovChain ∧ (∃ s, ¬ M.IsMDPTerminal s) ∧ (∃ s, M.IsMDPTerminal s) ∧
        M.AllStatesReachable := by
  refine ⟨exampleFiniteMDP, exampleFiniteMDP_not_isMDPMarkovChain,
    ⟨0, (EnabledFiniteMDP.not_isMDPTerminal_iff_nonempty _).mpr ⟨0,
      exampleFiniteMDP_enabled_zero 0⟩⟩,
    ⟨2, exampleFiniteMDP_isTerminal_two⟩, exampleFiniteMDP_allStatesReachable⟩

/-- An explicit history-dependent scheduler on `exampleFiniteMDP` that chooses action `1` at
state `0` on length-zero histories and action `0` otherwise. -/
@[expose] def exampleNonMemorylessScheduler : MDPScheduler exampleFiniteMDP where
  choose h :=
    if h.histLast = 0 ∧ h.histLength = 0 then PMF.pure 1 else PMF.pure 0
  choose_support h hnt a ha := by
    have hs : h.histLast = 0 ∨ h.histLast = 1 := by
      have haux : ∀ s : Fin 3, ¬ exampleFiniteMDP.IsMDPTerminal s → s = 0 ∨ s = 1 := by
        intro s hnt'
        fin_cases s
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd exampleFiniteMDP_isTerminal_two hnt'
      exact haux h.histLast hnt
    rcases hs with h0 | h1
    · rw [h0]
      exact exampleFiniteMDP_enabled_zero a
    · simp only [h1, show (1 : Fin 3) ≠ 0 by decide, false_and, ↓reduceIte] at ha
      have ha0 : a = 0 := by
        by_contra hne
        simp [PMF.pure_apply, hne] at ha
      rw [h1, ha0]
      exact exampleFiniteMDP_enabled_one

/-- `exampleNonMemorylessScheduler` is genuinely history-dependent (not memoryless). -/
theorem exampleNonMemorylessScheduler_not_isMemoryless :
    ¬ exampleNonMemorylessScheduler.IsMemoryless := by
  intro hml
  let h₁ : FiniteHistory (Fin 3) (Fin 2) := FiniteHistory.histSingleton 0
  let h₂ : FiniteHistory (Fin 3) (Fin 2) := h₁.histSnoc 1 0
  have hlast : h₁.histLast = h₂.histLast := by simp [h₁, h₂]
  have hEq := hml h₁ h₂ hlast
  have hval := congrArg (fun p : PMF (Fin 2) ↦ p 1) hEq
  simp [exampleNonMemorylessScheduler, h₁, h₂, PMF.pure_apply] at hval

/-- Existence of a non-memoryless scheduler on `exampleFiniteMDP`. -/
theorem exists_nonMemoryless_scheduler :
    ∃ σ : MDPScheduler exampleFiniteMDP, ¬ σ.IsMemoryless :=
  ⟨exampleNonMemorylessScheduler, exampleNonMemorylessScheduler_not_isMemoryless⟩

end

end ProbabilityTheory
