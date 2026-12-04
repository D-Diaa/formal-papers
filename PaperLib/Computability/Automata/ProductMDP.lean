module

public import PaperLib.Computability.Automata.RabinAutomaton
public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import Mathlib.Computability.DFA

import Mathlib.Data.Fintype.Prod

/-!
# Product Markov Decision Processes with Deterministic Finite and Rabin Automata

Read-on-entry synchronous products of a finite Markov decision process
(`ProbabilityTheory.EnabledFiniteMDP`) with a deterministic transition system, specializing to
deterministic finite automata (`DFA`) and deterministic Rabin automata (`Computability.DRA`),
under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.EnabledFiniteMDP.prodStep`, `prodDFA`, `prodDRA`: read-on-entry product MDP
  constructions with unfolding APIs for initial states, transitions, enabled actions, terminal
  states, and positive-probability steps.
- `ProbabilityTheory.FiniteHistory.mapHistoryState`,
  `ProbabilityTheory.EnabledFiniteMDP.projProdHistory`, `liftHistoryStep`, `liftHistoryDFA`,
  `liftHistoryDRA`: history state-mapping, projection, deterministic read-on-entry lifting,
  last-state fold characterizations, and path bijectivity (`prodStep_isPath_liftHistoryStep_iff`,
  `eq_liftHistoryStep_of_prodStep_isPath`).
- `ProbabilityTheory.MDPScheduler.liftToProdStep`, `projFromProdStep` (and `DFA`/`DRA`
  specializations), `MRScheduler.liftToProdStep`, `MDScheduler.liftToProdStep`,
  `MRScheduler.toFiniteMemorySchedulerOfProd`: scheduler lifting/projection preserving finite-path
  probabilities (`prodStep_pathProb_liftToProdStep`, `prodStep_pathProb_projFromProdStep`),
  vanishing probability off lifted histories (`prodStep_pathProb_eq_zero_of_ne_lift`), and
  preservation of MR/MD schedulers (`prodStep_liftToProdStep_preserves_MR`,
  `prodStep_liftToProdStep_preserves_MD`).
- `ProbabilityTheory.EnabledFiniteMDP.liftTraceStep`, `liftTraceDFA`, `liftTraceDRA`:
  infinite-trace lifting and acceptance correspondence (`prodDRA_acceptingRun_liftTrace_iff`,
  `prodDFA_mem_accept_liftTrace_iff`).
- `ProbabilityTheory.exampleProdDRA`, `exampleProdDFA`,
  `ProbabilityTheory.exists_nontrivial_prodDRA_and_prodDFA`: concrete witnesses combining
  `exampleFiniteMDP` with `Computability.reachabilityDRA {2}` and `reachabilityPrefixDFA {2}`.
-/

public section

open scoped BigOperators ENNReal

universe u v w

namespace ProbabilityTheory

/-! ### Mapping states along finite execution histories -/

namespace FiniteHistory

section MapState

variable {S : Type u} {A : Type v} {S' : Type w}

/-- Apply a state map `f : S → S'` to every state appearing in a finite history. -/
def mapHistoryState (f : S → S') (h : FiniteHistory S A) : FiniteHistory S' A :=
  ⟨f h.head, h.steps.map (fun p ↦ (p.1, f p.2))⟩

/-- Definitional characterization of `FiniteHistory.mapHistoryState`. -/
theorem mapHistoryState_def (f : S → S') (h : FiniteHistory S A) :
    h.mapHistoryState f = ⟨f h.head, h.steps.map (fun p ↦ (p.1, f p.2))⟩ := by rfl

/-- The head of a state-mapped history is `f h.head`. -/
@[simp]
theorem head_mapHistoryState (f : S → S') (h : FiniteHistory S A) :
    (h.mapHistoryState f).head = f h.head := by rfl

/-- The steps of a state-mapped history are obtained by mapping `f` over successor states. -/
@[simp]
theorem steps_mapHistoryState (f : S → S') (h : FiniteHistory S A) :
    (h.mapHistoryState f).steps = h.steps.map (fun p ↦ (p.1, f p.2)) := by rfl

/-- Mapping states preserves history length. -/
@[simp]
theorem histLength_mapHistoryState (f : S → S') (h : FiniteHistory S A) :
    (h.mapHistoryState f).histLength = h.histLength := by
  simp [histLength_def, mapHistoryState_def]

/-- Mapping states over a singleton history yields a singleton history. -/
@[simp]
theorem mapHistoryState_histSingleton (f : S → S') (s : S) :
    (histSingleton s : FiniteHistory S A).mapHistoryState f = histSingleton (f s) :=
  FiniteHistory.ext (by simp) (by simp)

/-- Mapping states commutes with `histSnoc`. -/
@[simp]
theorem mapHistoryState_histSnoc (f : S → S') (h : FiniteHistory S A) (a : A) (t : S) :
    (h.histSnoc a t).mapHistoryState f = (h.mapHistoryState f).histSnoc a (f t) :=
  FiniteHistory.ext (by simp) (by simp)

/-- Mapping states commutes with `histAppend`. -/
@[simp]
theorem mapHistoryState_histAppend (f : S → S') (h₁ h₂ : FiniteHistory S A) :
    (h₁.histAppend h₂).mapHistoryState f =
      (h₁.mapHistoryState f).histAppend (h₂.mapHistoryState f) :=
  FiniteHistory.ext (by simp) (by simp)

/-- The final state of a state-mapped history is `f h.histLast`. -/
@[simp]
theorem histLast_mapHistoryState (f : S → S') (h : FiniteHistory S A) :
    (h.mapHistoryState f).histLast = f h.histLast := by
  induction h using induction_snoc with
  | hsingle s => simp
  | hsnoc h a t _ => simp

/-- The visited state list of a state-mapped history is `h.histStates.map f`. -/
@[simp]
theorem histStates_mapHistoryState (f : S → S') (h : FiniteHistory S A) :
    (h.mapHistoryState f).histStates = h.histStates.map f := by
  simp [histStates_def, mapHistoryState_def, List.map_map, Function.comp_def]

/-- Mapping states commutes with `histTake`. -/
@[simp]
theorem mapHistoryState_histTake (f : S → S') (h : FiniteHistory S A) (n : ℕ) :
    (h.histTake n).mapHistoryState f = (h.mapHistoryState f).histTake n :=
  FiniteHistory.ext (by simp) (by simp [List.map_take])

/-- Mapping states by the identity leaves a history unchanged. -/
@[simp]
theorem mapHistoryState_id (h : FiniteHistory S A) : h.mapHistoryState id = h :=
  FiniteHistory.ext (by simp) (by simp)

end MapState

end FiniteHistory

/-! ### Read-on-entry product MDP constructions -/

namespace EnabledFiniteMDP

section ProductMDP

variable {S : Type u} {A : Type v} {Q : Type w} [Fintype S] [Fintype A]

/-- Read-on-entry synchronous product of a finite MDP `M` with a deterministic transition system
`(q₀, step)`. Upon entering state `s` from automaton state `q`, the automaton transitions to
`step q s`; the initial product state is `(M.init, step q₀ M.init)`. -/
def prodStep (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) : EnabledFiniteMDP (S × Q) A where
  init := (M.init, step q₀ M.init)
  trans sq a tr := if tr.2 = step sq.2 tr.1 then M.trans sq.1 a tr.1 else 0
  trans_nonneg sq a tr := by
    split_ifs
    · exact M.trans_nonneg sq.1 a tr.1
    · exact le_rfl
  trans_sum_zero_or_one sq a := by
    have hsum :
        (∑ tr : S × Q, if tr.2 = step sq.2 tr.1 then M.trans sq.1 a tr.1 else 0) =
          ∑ t : S, M.trans sq.1 a t := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ ↦ by simp
    rw [hsum]
    exact M.trans_sum_zero_or_one sq.1 a

/-- Initial state of `M.prodStep q₀ step`. -/
@[simp]
theorem prodStep_init (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) :
    (M.prodStep q₀ step).init = (M.init, step q₀ M.init) := by rfl

/-- Transition probability formula for `M.prodStep q₀ step`. -/
@[simp]
theorem prodStep_trans (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (sq : S × Q) (a : A) (tr : S × Q) :
    (M.prodStep q₀ step).trans sq a tr =
      if tr.2 = step sq.2 tr.1 then M.trans sq.1 a tr.1 else 0 := by rfl

/-- Row sum of transition probabilities in `M.prodStep q₀ step`. -/
theorem prodStep_sum_trans (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (sq : S × Q) (a : A) :
    ∑ tr : S × Q, (M.prodStep q₀ step).trans sq a tr = ∑ t : S, M.trans sq.1 a t := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ ↦ by simp

/-- An action is enabled at `(s, q)` in `M.prodStep q₀ step` iff it is enabled at `s` in `M`. -/
@[simp]
theorem prodStep_mem_enabled_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) {sq : S × Q} {a : A} :
    a ∈ (M.prodStep q₀ step).enabled sq ↔ a ∈ M.enabled sq.1 := by
  rw [mem_enabled_iff, mem_enabled_iff, prodStep_sum_trans]

/-- Enabled action sets in `M.prodStep q₀ step` depend only on the MDP state component. -/
theorem prodStep_enabled (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (sq : S × Q) :
    (M.prodStep q₀ step).enabled sq = M.enabled sq.1 :=
  Set.ext fun _ ↦ M.prodStep_mem_enabled_iff q₀ step

/-- A product state `(s, q)` is terminal in `M.prodStep q₀ step` iff `s` is terminal in `M`. -/
@[simp]
theorem prodStep_isTerminal_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) {sq : S × Q} :
    (M.prodStep q₀ step).IsMDPTerminal sq ↔ M.IsMDPTerminal sq.1 := by
  rw [isMDPTerminal_iff, isMDPTerminal_iff, prodStep_enabled]

/-- Positive-probability transitions in `M.prodStep q₀ step` follow the automaton step function
deterministically and have positive transition probability in `M`. -/
theorem prodStep_trans_pos_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) {sq : S × Q} {a : A} {tr : S × Q} :
    0 < (M.prodStep q₀ step).trans sq a tr ↔
      tr.2 = step sq.2 tr.1 ∧ 0 < M.trans sq.1 a tr.1 := by
  rw [prodStep_trans]
  split_ifs with h <;> simp [h]

/-- Read-on-entry synchronous product of a finite MDP `M` with a deterministic finite automaton
`D`. Exposed as a thin definitional specialization of `prodStep` so dependent types such as
`MDPScheduler (M.prodDFA D)` unify directly with `MDPScheduler (M.prodStep D.start D.step)`. -/
@[expose]
def prodDFA (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (D : DFA S Q) :
    EnabledFiniteMDP (S × Q) A :=
  M.prodStep D.start D.step

/-- Definitional characterization of `EnabledFiniteMDP.prodDFA`. -/
theorem prodDFA_def (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (D : DFA S Q) :
    M.prodDFA D = M.prodStep D.start D.step := by rfl

/-- Initial state of `M.prodDFA D`. -/
theorem prodDFA_init (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (D : DFA S Q) :
    (M.prodDFA D).init = (M.init, D.step D.start M.init) :=
  M.prodStep_init D.start D.step

/-- Transition probability formula for `M.prodDFA D`. -/
theorem prodDFA_trans (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (D : DFA S Q)
    (sq : S × Q) (a : A) (tr : S × Q) :
    (M.prodDFA D).trans sq a tr =
      if tr.2 = D.step sq.2 tr.1 then M.trans sq.1 a tr.1 else 0 :=
  M.prodStep_trans D.start D.step sq a tr

/-- An action is enabled at `sq` in `M.prodDFA D` iff it is enabled at `sq.1` in `M`. -/
theorem prodDFA_mem_enabled_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (D : DFA S Q)
    {sq : S × Q} {a : A} :
    a ∈ (M.prodDFA D).enabled sq ↔ a ∈ M.enabled sq.1 :=
  M.prodStep_mem_enabled_iff D.start D.step

/-- Enabled action sets in `M.prodDFA D`. -/
theorem prodDFA_enabled (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (D : DFA S Q)
    (sq : S × Q) : (M.prodDFA D).enabled sq = M.enabled sq.1 :=
  M.prodStep_enabled D.start D.step sq

/-- A product state `sq` is terminal in `M.prodDFA D` iff `sq.1` is terminal in `M`. -/
theorem prodDFA_isTerminal_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (D : DFA S Q)
    {sq : S × Q} :
    (M.prodDFA D).IsMDPTerminal sq ↔ M.IsMDPTerminal sq.1 :=
  M.prodStep_isTerminal_iff D.start D.step

/-- Characterization of positive-probability transitions in `M.prodDFA D`. -/
theorem prodDFA_trans_pos_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (D : DFA S Q)
    {sq : S × Q} {a : A} {tr : S × Q} :
    0 < (M.prodDFA D).trans sq a tr ↔
      tr.2 = D.step sq.2 tr.1 ∧ 0 < M.trans sq.1 a tr.1 :=
  M.prodStep_trans_pos_iff D.start D.step

/-- Read-on-entry synchronous product of a finite MDP `M` with a deterministic Rabin automaton
`R`. Exposed as a thin definitional specialization of `prodStep` so dependent types such as
`MDPScheduler (M.prodDRA R)` unify directly with `MDPScheduler (M.prodStep R.init R.step)`. -/
@[expose]
def prodDRA (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q] (R : Computability.DRA S Q) :
    EnabledFiniteMDP (S × Q) A :=
  M.prodStep R.init R.step

/-- Definitional characterization of `EnabledFiniteMDP.prodDRA`. -/
theorem prodDRA_def (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) :
    M.prodDRA R = M.prodStep R.init R.step := by rfl

/-- Initial state of `M.prodDRA R`. -/
theorem prodDRA_init (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) :
    (M.prodDRA R).init = (M.init, R.step R.init M.init) :=
  M.prodStep_init R.init R.step

/-- Transition probability formula for `M.prodDRA R`. -/
theorem prodDRA_trans (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q)
    (sq : S × Q) (a : A) (tr : S × Q) :
    (M.prodDRA R).trans sq a tr =
      if tr.2 = R.step sq.2 tr.1 then M.trans sq.1 a tr.1 else 0 :=
  M.prodStep_trans R.init R.step sq a tr

/-- An action is enabled at `sq` in `M.prodDRA R` iff it is enabled at `sq.1` in `M`. -/
theorem prodDRA_mem_enabled_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) {sq : S × Q} {a : A} :
    a ∈ (M.prodDRA R).enabled sq ↔ a ∈ M.enabled sq.1 :=
  M.prodStep_mem_enabled_iff R.init R.step

/-- Enabled action sets in `M.prodDRA R`. -/
theorem prodDRA_enabled (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (sq : S × Q) :
    (M.prodDRA R).enabled sq = M.enabled sq.1 :=
  M.prodStep_enabled R.init R.step sq

/-- A product state `sq` is terminal in `M.prodDRA R` iff `sq.1` is terminal in `M`. -/
theorem prodDRA_isTerminal_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) {sq : S × Q} :
    (M.prodDRA R).IsMDPTerminal sq ↔ M.IsMDPTerminal sq.1 :=
  M.prodStep_isTerminal_iff R.init R.step

/-- Characterization of positive-probability transitions in `M.prodDRA R`. -/
theorem prodDRA_trans_pos_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) {sq : S × Q} {a : A} {tr : S × Q} :
    0 < (M.prodDRA R).trans sq a tr ↔
      tr.2 = R.step sq.2 tr.1 ∧ 0 < M.trans sq.1 a tr.1 :=
  M.prodStep_trans_pos_iff R.init R.step

end ProductMDP

/-! ### History projection and deterministic read-on-entry lifting -/

section HistoryLift

variable {S : Type u} {A : Type v} {Q : Type w}

/-- Project a finite history of a product MDP onto the underlying MDP state space. -/
def projProdHistory (h : FiniteHistory (S × Q) A) : FiniteHistory S A :=
  h.mapHistoryState Prod.fst

/-- Definitional characterization of `EnabledFiniteMDP.projProdHistory`. -/
theorem projProdHistory_def (h : FiniteHistory (S × Q) A) :
    projProdHistory h = h.mapHistoryState Prod.fst := by rfl

/-- The head of a projected history is the first component of `h.head`. -/
@[simp]
theorem projProdHistory_head (h : FiniteHistory (S × Q) A) :
    (projProdHistory h).head = h.head.1 := by rfl

/-- The steps of a projected history drop the automaton state component. -/
@[simp]
theorem projProdHistory_steps (h : FiniteHistory (S × Q) A) :
    (projProdHistory h).steps = h.steps.map (fun p ↦ (p.1, p.2.1)) := by rfl

/-- Projection preserves history length. -/
@[simp]
theorem projProdHistory_length (h : FiniteHistory (S × Q) A) :
    (projProdHistory h).histLength = h.histLength :=
  FiniteHistory.histLength_mapHistoryState Prod.fst h

/-- Projection preserves the final MDP state. -/
@[simp]
theorem projProdHistory_last (h : FiniteHistory (S × Q) A) :
    (projProdHistory h).histLast = h.histLast.1 :=
  FiniteHistory.histLast_mapHistoryState Prod.fst h

/-- Projection maps singleton histories to singleton histories. -/
@[simp]
theorem projProdHistory_singleton (sq : S × Q) :
    projProdHistory (FiniteHistory.histSingleton sq : FiniteHistory (S × Q) A) =
      FiniteHistory.histSingleton sq.1 :=
  FiniteHistory.mapHistoryState_histSingleton Prod.fst sq

/-- Projection commutes with `snoc`. -/
@[simp]
theorem projProdHistory_snoc (h : FiniteHistory (S × Q) A) (a : A) (tr : S × Q) :
    projProdHistory (h.histSnoc a tr) = (projProdHistory h).histSnoc a tr.1 :=
  FiniteHistory.mapHistoryState_histSnoc Prod.fst h a tr

/-- Projection commutes with `append`. -/
@[simp]
theorem projProdHistory_append (h₁ h₂ : FiniteHistory (S × Q) A) :
    projProdHistory (h₁.histAppend h₂) = (projProdHistory h₁).histAppend (projProdHistory h₂) :=
  FiniteHistory.mapHistoryState_histAppend Prod.fst h₁ h₂

/-- Projection maps visited states by `Prod.fst`. -/
@[simp]
theorem projProdHistory_states (h : FiniteHistory (S × Q) A) :
    (projProdHistory h).histStates = h.histStates.map Prod.fst :=
  FiniteHistory.histStates_mapHistoryState Prod.fst h

/-- Projection commutes with `take`. -/
@[simp]
theorem projProdHistory_take (h : FiniteHistory (S × Q) A) (n : ℕ) :
    projProdHistory (h.histTake n) = (projProdHistory h).histTake n :=
  FiniteHistory.mapHistoryState_histTake Prod.fst h n

private def liftSteps (step : Q → S → Q) : Q → List (A × S) → List (A × (S × Q))
  | _, [] => []
  | q, (a, t) :: rest =>
    let q' := step q t
    (a, (t, q')) :: liftSteps step q' rest

private theorem liftSteps_length (step : Q → S → Q) (q : Q) (l : List (A × S)) :
    (liftSteps step q l).length = l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, t⟩
    simp [liftSteps, ih]

private theorem liftSteps_map_fst (step : Q → S → Q) (q : Q) (l : List (A × S)) :
    (liftSteps step q l).map (fun p ↦ (p.1, p.2.1)) = l := by
  induction l generalizing q with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, t⟩
    simp [liftSteps, ih]

private theorem last_mk_liftSteps_snd (step : Q → S → Q) (s : S) (q : Q) (l : List (A × S)) :
    (FiniteHistory.mk (s, q) (liftSteps step q l)).histLast.2 =
      (l.map Prod.snd).foldl step q := by
  induction l generalizing s q with
  | nil => simp [liftSteps, FiniteHistory.histLast_def]
  | cons p rest ih =>
    rcases p with ⟨a, t⟩
    have hlast :
        (FiniteHistory.mk (s, q) ((a, (t, step q t)) :: liftSteps step (step q t) rest)).histLast =
          (FiniteHistory.mk (t, step q t) (liftSteps step (step q t) rest)).histLast := by
      cases hrest : liftSteps step (step q t) rest with
      | nil => simp [FiniteHistory.histLast_def]
      | cons x xs =>
        simp only [FiniteHistory.histLast_def, List.getLast?_cons_cons]
        cases hget : (x :: xs).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hget) (List.cons_ne_nil x xs)
        | some y => rfl
    simp only [liftSteps, hlast, List.map_cons, List.foldl_cons]
    exact ih t (step q t)

private theorem liftSteps_append_singleton (step : Q → S → Q) (q : Q) (l : List (A × S))
    (a : A) (t : S) :
    liftSteps step q (l ++ [(a, t)]) =
      liftSteps step q l ++ [(a, (t, step ((l.map Prod.snd).foldl step q) t))] := by
  induction l generalizing q with
  | nil => simp [liftSteps]
  | cons p rest ih =>
    rcases p with ⟨a', t'⟩
    simp [liftSteps, ih]

/-- Deterministically lift a finite history `h` of an MDP to the read-on-entry product state space
`S × Q` driven by initial automaton state `q₀` and transition function `step`. -/
def liftHistoryStep (step : Q → S → Q) (q₀ : Q) (h : FiniteHistory S A) :
    FiniteHistory (S × Q) A :=
  ⟨(h.head, step q₀ h.head), liftSteps step (step q₀ h.head) h.steps⟩

/-- Lifting a singleton history attaches `step q₀ s` to `s`. -/
@[simp]
theorem liftHistoryStep_singleton (step : Q → S → Q) (q₀ : Q) (s : S) :
    liftHistoryStep step q₀ (FiniteHistory.histSingleton s : FiniteHistory S A) =
      FiniteHistory.histSingleton (s, step q₀ s) :=
  FiniteHistory.ext (by simp [liftHistoryStep]) (by simp [liftHistoryStep, liftSteps])

/-- Lifting a history extended by `(a, t)` appends `(a, (t, step q_last t))` where `q_last` is
the automaton component of the final state of the lifted prefix. -/
@[simp]
theorem liftHistoryStep_snoc (step : Q → S → Q) (q₀ : Q) (h : FiniteHistory S A)
    (a : A) (t : S) :
    liftHistoryStep step q₀ (h.histSnoc a t) =
      (liftHistoryStep step q₀ h).histSnoc a (t,
        step (liftHistoryStep step q₀ h).histLast.2 t) := by
  cases h with
  | mk s steps =>
    refine FiniteHistory.ext ?_ ?_
    · simp [liftHistoryStep]
    · simp only [liftHistoryStep, FiniteHistory.head_histSnoc, FiniteHistory.steps_histSnoc,
        last_mk_liftSteps_snd step s (step q₀ s) steps]
      exact liftSteps_append_singleton step (step q₀ s) steps a t

/-- Head of a deterministically lifted history. -/
@[simp]
theorem liftHistoryStep_head (step : Q → S → Q) (q₀ : Q) (h : FiniteHistory S A) :
    (liftHistoryStep step q₀ h).head = (h.head, step q₀ h.head) := by rfl

/-- Deterministic lifting preserves history length. -/
@[simp]
theorem liftHistoryStep_length (step : Q → S → Q) (q₀ : Q) (h : FiniteHistory S A) :
    (liftHistoryStep step q₀ h).histLength = h.histLength := by
  simp [FiniteHistory.histLength_def, liftHistoryStep, liftSteps_length]

/-- Projecting a deterministically lifted history recovers the original history. -/
@[simp]
theorem projProdHistory_liftHistoryStep (step : Q → S → Q) (q₀ : Q) (h : FiniteHistory S A) :
    projProdHistory (liftHistoryStep step q₀ h) = h := by
  cases h with
  | mk s steps =>
    refine FiniteHistory.ext rfl ?_
    simpa [projProdHistory_steps, liftHistoryStep] using
      liftSteps_map_fst step (step q₀ s) steps

/-- The first component of the final state of `liftHistoryStep step q₀ h` is `h.histLast`. -/
@[simp]
theorem liftHistoryStep_last_fst (step : Q → S → Q) (q₀ : Q) (h : FiniteHistory S A) :
    (liftHistoryStep step q₀ h).histLast.1 = h.histLast := by
  rw [← projProdHistory_last, projProdHistory_liftHistoryStep]

/-- The automaton component of the final state of `liftHistoryStep step q₀ h` equals folding
`step` from `q₀` along `h.histStates`. -/
theorem liftHistoryStep_last_snd (step : Q → S → Q) (q₀ : Q) (h : FiniteHistory S A) :
    (liftHistoryStep step q₀ h).histLast.2 = h.histStates.foldl step q₀ := by
  cases h with
  | mk s steps =>
    simpa [liftHistoryStep, FiniteHistory.histStates_def] using
      last_mk_liftSteps_snd step s (step q₀ s) steps

/-- Deterministic lifting commutes with taking prefixes. -/
@[simp]
theorem liftHistoryStep_take (step : Q → S → Q) (q₀ : Q) (h : FiniteHistory S A) (n : ℕ) :
    (liftHistoryStep step q₀ h).histTake n = liftHistoryStep step q₀ (h.histTake n) := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    have htake : (FiniteHistory.histSingleton s : FiniteHistory S A).histTake n =
        FiniteHistory.histSingleton s := FiniteHistory.ext (by simp) (by simp)
    rw [htake, liftHistoryStep_singleton]
    exact FiniteHistory.ext (by simp) (by simp)
  | hsnoc h a t ih =>
    by_cases hn : n ≤ h.histLength
    · have hn' : n ≤ (liftHistoryStep step q₀ h).histLength := by simpa using hn
      rw [liftHistoryStep_snoc, FiniteHistory.histTake_histSnoc_of_le _ _ _ hn',
        FiniteHistory.histTake_histSnoc_of_le _ _ _ hn, ih]
    · have hge : (h.histSnoc a t).steps.length ≤ n := by
        rw [← FiniteHistory.histLength_def, FiniteHistory.histLength_histSnoc]
        omega
      have hge' : (liftHistoryStep step q₀ (h.histSnoc a t)).steps.length ≤ n := by
        rw [← FiniteHistory.histLength_def, liftHistoryStep_length,
          FiniteHistory.histLength_histSnoc]
        omega
      have ht₁ : (h.histSnoc a t).histTake n = h.histSnoc a t :=
        FiniteHistory.ext (FiniteHistory.head_histTake _ _)
          (by rw [FiniteHistory.steps_histTake, List.take_of_length_le hge])
      have ht₂ : (liftHistoryStep step q₀ (h.histSnoc a t)).histTake n =
          liftHistoryStep step q₀ (h.histSnoc a t) :=
        FiniteHistory.ext (FiniteHistory.head_histTake _ _)
          (by rw [FiniteHistory.steps_histTake, List.take_of_length_le hge'])
      rw [ht₁, ht₂]

/-- Deterministically lift a finite history `h` along a deterministic finite automaton `D`. -/
def liftHistoryDFA (D : DFA S Q) (h : FiniteHistory S A) : FiniteHistory (S × Q) A :=
  liftHistoryStep D.step D.start h

/-- Definitional characterization of `EnabledFiniteMDP.liftHistoryDFA`. -/
theorem liftHistoryDFA_def (D : DFA S Q) (h : FiniteHistory S A) :
    liftHistoryDFA D h = liftHistoryStep D.step D.start h := by rfl

/-- Lifting a singleton history along a DFA `D`. -/
@[simp]
theorem liftHistoryDFA_singleton (D : DFA S Q) (s : S) :
    liftHistoryDFA D (FiniteHistory.histSingleton s : FiniteHistory S A) =
      FiniteHistory.histSingleton (s, D.step D.start s) :=
  liftHistoryStep_singleton D.step D.start s

/-- Lifting an extended history along a DFA `D`. -/
@[simp]
theorem liftHistoryDFA_snoc (D : DFA S Q) (h : FiniteHistory S A) (a : A) (t : S) :
    liftHistoryDFA D (h.histSnoc a t) =
      (liftHistoryDFA D h).histSnoc a (t, D.step (liftHistoryDFA D h).histLast.2 t) :=
  liftHistoryStep_snoc D.step D.start h a t

/-- Head of a DFA-lifted history. -/
@[simp]
theorem liftHistoryDFA_head (D : DFA S Q) (h : FiniteHistory S A) :
    (liftHistoryDFA D h).head = (h.head, D.step D.start h.head) := by rfl

/-- Length of a DFA-lifted history. -/
@[simp]
theorem liftHistoryDFA_length (D : DFA S Q) (h : FiniteHistory S A) :
    (liftHistoryDFA D h).histLength = h.histLength :=
  liftHistoryStep_length D.step D.start h

/-- Projecting a DFA-lifted history recovers `h`. -/
@[simp]
theorem projProdHistory_liftHistoryDFA (D : DFA S Q) (h : FiniteHistory S A) :
    projProdHistory (liftHistoryDFA D h) = h :=
  projProdHistory_liftHistoryStep D.step D.start h

/-- First component of the final state of a DFA-lifted history. -/
@[simp]
theorem liftHistoryDFA_last_fst (D : DFA S Q) (h : FiniteHistory S A) :
    (liftHistoryDFA D h).histLast.1 = h.histLast :=
  liftHistoryStep_last_fst D.step D.start h

/-- The automaton state reached by `liftHistoryDFA D h` is `D.evalFrom D.start h.histStates`. -/
theorem liftHistoryDFA_last_snd (D : DFA S Q) (h : FiniteHistory S A) :
    (liftHistoryDFA D h).histLast.2 = D.evalFrom D.start h.histStates :=
  liftHistoryStep_last_snd D.step D.start h

/-- Deterministically lift a finite history `h` along a deterministic Rabin automaton `R`. -/
def liftHistoryDRA (R : Computability.DRA S Q) (h : FiniteHistory S A) :
    FiniteHistory (S × Q) A :=
  liftHistoryStep R.step R.init h

/-- Definitional characterization of `EnabledFiniteMDP.liftHistoryDRA`. -/
theorem liftHistoryDRA_def (R : Computability.DRA S Q) (h : FiniteHistory S A) :
    liftHistoryDRA R h = liftHistoryStep R.step R.init h := by rfl

/-- Lifting a singleton history along a DRA `R`. -/
@[simp]
theorem liftHistoryDRA_singleton (R : Computability.DRA S Q) (s : S) :
    liftHistoryDRA R (FiniteHistory.histSingleton s : FiniteHistory S A) =
      FiniteHistory.histSingleton (s, R.step R.init s) :=
  liftHistoryStep_singleton R.step R.init s

/-- Lifting an extended history along a DRA `R`. -/
@[simp]
theorem liftHistoryDRA_snoc (R : Computability.DRA S Q) (h : FiniteHistory S A) (a : A) (t : S) :
    liftHistoryDRA R (h.histSnoc a t) =
      (liftHistoryDRA R h).histSnoc a (t, R.step (liftHistoryDRA R h).histLast.2 t) :=
  liftHistoryStep_snoc R.step R.init h a t

/-- Head of a DRA-lifted history. -/
@[simp]
theorem liftHistoryDRA_head (R : Computability.DRA S Q) (h : FiniteHistory S A) :
    (liftHistoryDRA R h).head = (h.head, R.step R.init h.head) := by rfl

/-- Length of a DRA-lifted history. -/
@[simp]
theorem liftHistoryDRA_length (R : Computability.DRA S Q) (h : FiniteHistory S A) :
    (liftHistoryDRA R h).histLength = h.histLength :=
  liftHistoryStep_length R.step R.init h

/-- Projecting a DRA-lifted history recovers `h`. -/
@[simp]
theorem projProdHistory_liftHistoryDRA (R : Computability.DRA S Q) (h : FiniteHistory S A) :
    projProdHistory (liftHistoryDRA R h) = h :=
  projProdHistory_liftHistoryStep R.step R.init h

/-- First component of the final state of a DRA-lifted history. -/
@[simp]
theorem liftHistoryDRA_last_fst (R : Computability.DRA S Q) (h : FiniteHistory S A) :
    (liftHistoryDRA R h).histLast.1 = h.histLast :=
  liftHistoryStep_last_fst R.step R.init h

/-- The automaton state reached by `liftHistoryDRA R h` is `R.draEvalFrom R.init h.histStates`. -/
theorem liftHistoryDRA_last_snd (R : Computability.DRA S Q) (h : FiniteHistory S A) :
    (liftHistoryDRA R h).histLast.2 = R.draEvalFrom R.init h.histStates := by
  rw [R.draEvalFrom_def]
  exact liftHistoryStep_last_snd R.step R.init h

end HistoryLift

section PathBijection

variable {S : Type u} {A : Type v} {Q : Type w} [Fintype S] [Fintype A]

/-- A deterministically lifted history is a valid path in `M.prodStep q₀ step` iff the
underlying history is a valid path in `M`. -/
@[simp]
theorem prodStep_isPath_liftHistoryStep_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (h : FiniteHistory S A) :
    (M.prodStep q₀ step).IsMDPPath (liftHistoryStep step q₀ h) ↔ M.IsMDPPath h := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s => simp
  | hsnoc h a t ih =>
    rw [liftHistoryStep_snoc, isMDPPath_histSnoc_iff, isMDPPath_histSnoc_iff, ih,
      M.prodStep_trans_pos_iff q₀ step]
    simp

/-- Every valid path `h'` in `M.prodStep q₀ step` whose head matches the read-on-entry initial
automaton transition `h'.head.2 = step q₀ h'.head.1` is the deterministic lift of its projection.
-/
theorem eq_liftHistoryStep_of_prodStep_isPath (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) {h' : FiniteHistory (S × Q) A}
    (hp : (M.prodStep q₀ step).IsMDPPath h') (hhead : h'.head.2 = step q₀ h'.head.1) :
    h' = liftHistoryStep step q₀ (projProdHistory h') := by
  induction h' using FiniteHistory.induction_snoc with
  | hsingle sq =>
    rcases sq with ⟨s, q⟩
    simp only [FiniteHistory.head_histSingleton] at hhead
    subst hhead
    simp
  | hsnoc h' a tr ih =>
    rcases tr with ⟨t, r⟩
    rw [FiniteHistory.head_histSnoc] at hhead
    rw [isMDPPath_histSnoc_iff, M.prodStep_trans_pos_iff q₀ step] at hp
    have hih : h' = liftHistoryStep step q₀ (projProdHistory h') := ih hp.1 hhead
    have hr : r = step h'.histLast.2 t := hp.2.1
    rw [projProdHistory_snoc, liftHistoryStep_snoc, ← hih, ← hr]

/-- Path validity equivalence for DFA-lifted histories in `M.prodDFA D`. -/
theorem prodDFA_isPath_liftHistoryDFA_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) (h : FiniteHistory S A) :
    (M.prodDFA D).IsMDPPath (liftHistoryDFA D h) ↔ M.IsMDPPath h :=
  M.prodStep_isPath_liftHistoryStep_iff D.start D.step h

/-- Uniqueness of valid paths in `M.prodDFA D` with read-on-entry initial state. -/
theorem eq_liftHistoryDFA_of_prodDFA_isPath (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) {h' : FiniteHistory (S × Q) A}
    (hp : (M.prodDFA D).IsMDPPath h') (hhead : h'.head.2 = D.step D.start h'.head.1) :
    h' = liftHistoryDFA D (projProdHistory h') :=
  M.eq_liftHistoryStep_of_prodStep_isPath D.start D.step hp hhead

/-- Path validity equivalence for DRA-lifted histories in `M.prodDRA R`. -/
theorem prodDRA_isPath_liftHistoryDRA_iff (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (h : FiniteHistory S A) :
    (M.prodDRA R).IsMDPPath (liftHistoryDRA R h) ↔ M.IsMDPPath h :=
  M.prodStep_isPath_liftHistoryStep_iff R.init R.step h

/-- Uniqueness of valid paths in `M.prodDRA R` with read-on-entry initial state. -/
theorem eq_liftHistoryDRA_of_prodDRA_isPath (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) {h' : FiniteHistory (S × Q) A}
    (hp : (M.prodDRA R).IsMDPPath h') (hhead : h'.head.2 = R.step R.init h'.head.1) :
    h' = liftHistoryDRA R (projProdHistory h') :=
  M.eq_liftHistoryStep_of_prodStep_isPath R.init R.step hp hhead

end PathBijection

end EnabledFiniteMDP

/-! ### Scheduler lifting and projection -/

namespace MDPScheduler

section ProdScheduler

variable {S : Type u} {A : Type v} {Q : Type w} [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A}

/-- Lift a scheduler `σ` on `M` to the product MDP `M.prodStep q₀ step` by ignoring the
automaton state component of the observed history. -/
def liftToProdStep (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) : MDPScheduler (M.prodStep q₀ step) where
  choose h' := σ.choose (EnabledFiniteMDP.projProdHistory h')
  choose_support h' hnt a ha := by
    rw [EnabledFiniteMDP.prodStep_isTerminal_iff] at hnt
    rw [EnabledFiniteMDP.prodStep_mem_enabled_iff]
    simpa using σ.choose_support (EnabledFiniteMDP.projProdHistory h') (by simpa using hnt) a ha

/-- Evaluation of `MDPScheduler.liftToProdStep`. -/
@[simp]
theorem liftToProdStep_choose (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (h' : FiniteHistory (S × Q) A) :
    (σ.liftToProdStep q₀ step).choose h' = σ.choose (EnabledFiniteMDP.projProdHistory h') := by rfl

/-- Project a scheduler `σ'` on `M.prodStep q₀ step` back to `M` by evaluating `σ'` on
deterministically lifted histories. -/
def projFromProdStep [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MDPScheduler (M.prodStep q₀ step)) :
    MDPScheduler M where
  choose h := σ'.choose (EnabledFiniteMDP.liftHistoryStep step q₀ h)
  choose_support h hnt a ha := by
    have hnt' :
        ¬ (M.prodStep q₀ step).IsMDPTerminal
          (EnabledFiniteMDP.liftHistoryStep step q₀ h).histLast := by
      simpa using hnt
    simpa using σ'.choose_support (EnabledFiniteMDP.liftHistoryStep step q₀ h) hnt' a ha

/-- Evaluation of `MDPScheduler.projFromProdStep`. -/
@[simp]
theorem projFromProdStep_choose [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MDPScheduler (M.prodStep q₀ step))
    (h : FiniteHistory S A) :
    (σ'.projFromProdStep q₀ step).choose h =
      σ'.choose (EnabledFiniteMDP.liftHistoryStep step q₀ h) := by rfl

/-- Projecting a lifted scheduler recovers the original scheduler. -/
@[simp]
theorem projFromProdStep_liftToProdStep (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) :
    (σ.liftToProdStep q₀ step).projFromProdStep q₀ step = σ := by
  ext h a
  simp

/-- Lifting a memoryless scheduler to `M.prodStep q₀ step` yields a memoryless scheduler. -/
theorem isMemoryless_liftToProdStep (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (hml : σ.IsMemoryless) :
    (σ.liftToProdStep q₀ step).IsMemoryless := by
  rw [isMemoryless_iff] at hml ⊢
  intro h₁ h₂ heq
  exact hml (EnabledFiniteMDP.projProdHistory h₁) (EnabledFiniteMDP.projProdHistory h₂)
    (by simp [heq])

/-- Lifting a deterministic scheduler to `M.prodStep q₀ step` yields a deterministic scheduler. -/
theorem isDeterministicMDPSched_liftToProdStep (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (hdet : σ.IsDeterministicMDPSched) :
    (σ.liftToProdStep q₀ step).IsDeterministicMDPSched := by
  rw [isDeterministicMDPSched_iff] at hdet ⊢
  intro h' hnt
  rw [EnabledFiniteMDP.prodStep_isTerminal_iff] at hnt
  exact hdet (EnabledFiniteMDP.projProdHistory h') (by simpa using hnt)

/-- Lift a scheduler `σ` on `M` to the DFA product MDP `M.prodDFA D`. -/
def liftToProdDFA (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q] (D : DFA S Q) :
    MDPScheduler (M.prodDFA D) :=
  σ.liftToProdStep D.start D.step

/-- Definitional characterization of `MDPScheduler.liftToProdDFA`. -/
theorem liftToProdDFA_def (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q] (D : DFA S Q) :
    σ.liftToProdDFA D = σ.liftToProdStep D.start D.step := by rfl

/-- Evaluation of `MDPScheduler.liftToProdDFA`. -/
@[simp]
theorem liftToProdDFA_choose (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q] (D : DFA S Q)
    (h' : FiniteHistory (S × Q) A) :
    (σ.liftToProdDFA D).choose h' = σ.choose (EnabledFiniteMDP.projProdHistory h') := by rfl

/-- Project a scheduler `σ'` on `M.prodDFA D` back to `M`. -/
def projFromProdDFA [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) (σ' : MDPScheduler (M.prodDFA D)) : MDPScheduler M :=
  σ'.projFromProdStep D.start D.step

/-- Definitional characterization of `MDPScheduler.projFromProdDFA`. -/
theorem projFromProdDFA_def [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) (σ' : MDPScheduler (M.prodDFA D)) :
    σ'.projFromProdDFA D = σ'.projFromProdStep D.start D.step := by rfl

/-- Evaluation of `MDPScheduler.projFromProdDFA`. -/
@[simp]
theorem projFromProdDFA_choose [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) (σ' : MDPScheduler (M.prodDFA D)) (h : FiniteHistory S A) :
    (σ'.projFromProdDFA D).choose h = σ'.choose (EnabledFiniteMDP.liftHistoryDFA D h) := by rfl

/-- Projecting a DFA-lifted scheduler recovers `σ`. -/
@[simp]
theorem projFromProdDFA_liftToProdDFA (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) :
    (σ.liftToProdDFA D).projFromProdDFA D = σ :=
  σ.projFromProdStep_liftToProdStep D.start D.step

/-- Lift a scheduler `σ` on `M` to the DRA product MDP `M.prodDRA R`. -/
def liftToProdDRA (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q] (R : Computability.DRA S Q) :
    MDPScheduler (M.prodDRA R) :=
  σ.liftToProdStep R.init R.step

/-- Definitional characterization of `MDPScheduler.liftToProdDRA`. -/
theorem liftToProdDRA_def (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) :
    σ.liftToProdDRA R = σ.liftToProdStep R.init R.step := by rfl

/-- Evaluation of `MDPScheduler.liftToProdDRA`. -/
@[simp]
theorem liftToProdDRA_choose (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (h' : FiniteHistory (S × Q) A) :
    (σ.liftToProdDRA R).choose h' = σ.choose (EnabledFiniteMDP.projProdHistory h') := by rfl

/-- Project a scheduler `σ'` on `M.prodDRA R` back to `M`. -/
def projFromProdDRA [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (σ' : MDPScheduler (M.prodDRA R)) : MDPScheduler M :=
  σ'.projFromProdStep R.init R.step

/-- Definitional characterization of `MDPScheduler.projFromProdDRA`. -/
theorem projFromProdDRA_def [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (σ' : MDPScheduler (M.prodDRA R)) :
    σ'.projFromProdDRA R = σ'.projFromProdStep R.init R.step := by rfl

/-- Evaluation of `MDPScheduler.projFromProdDRA`. -/
@[simp]
theorem projFromProdDRA_choose [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (σ' : MDPScheduler (M.prodDRA R)) (h : FiniteHistory S A) :
    (σ'.projFromProdDRA R).choose h = σ'.choose (EnabledFiniteMDP.liftHistoryDRA R h) := by rfl

/-- Projecting a DRA-lifted scheduler recovers `σ`. -/
@[simp]
theorem projFromProdDRA_liftToProdDRA (σ : MDPScheduler M) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) :
    (σ.liftToProdDRA R).projFromProdDRA R = σ :=
  σ.projFromProdStep_liftToProdStep R.init R.step

end ProdScheduler

end MDPScheduler

namespace MRScheduler

variable {S : Type u} {A : Type v} {Q : Type w} [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A}

/-- Lift a memoryless randomized scheduler on `M` to a memoryless randomized scheduler on
`M.prodStep q₀ step`. -/
def liftToProdStep (σ : MRScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) : MRScheduler (M.prodStep q₀ step) where
  actDist sq := σ.actDist sq.1
  actDist_support sq hnt a ha := by
    rw [EnabledFiniteMDP.prodStep_isTerminal_iff] at hnt
    rw [EnabledFiniteMDP.prodStep_mem_enabled_iff]
    exact σ.actDist_support sq.1 hnt a ha

/-- Evaluation of `MRScheduler.liftToProdStep`. -/
@[simp]
theorem liftToProdStep_actDist (σ : MRScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (sq : S × Q) :
    (σ.liftToProdStep q₀ step).actDist sq = σ.actDist sq.1 := by rfl

/-- Lifting an `MRScheduler` commutes with coercion to `MDPScheduler`. -/
@[simp]
theorem liftToProdStep_toScheduler (σ : MRScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) :
    (σ.liftToProdStep q₀ step).toScheduler = σ.toScheduler.liftToProdStep q₀ step := by
  ext h' a
  simp

/-- Every memoryless randomized scheduler on `M.prodStep q₀ step` induces a finite-memory
scheduler on `M` with memory space `Q`. -/
def toFiniteMemorySchedulerOfProd [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MRScheduler (M.prodStep q₀ step)) :
    FiniteMemoryScheduler M Q where
  initMem s := step q₀ s
  nextMem q _ t := step q t
  actDist s q := σ'.actDist (s, q)
  actDist_support s q hnt a ha := by
    have hnt' : ¬ (M.prodStep q₀ step).IsMDPTerminal (s, q) := by simpa using hnt
    simpa using σ'.actDist_support (s, q) hnt' a ha

/-- Action distribution of `MRScheduler.toFiniteMemorySchedulerOfProd`. -/
@[simp]
theorem toFiniteMemorySchedulerOfProd_actDist [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MRScheduler (M.prodStep q₀ step)) (s : S) (q : Q) :
    (σ'.toFiniteMemorySchedulerOfProd q₀ step).actDist s q = σ'.actDist (s, q) := by rfl

/-- The memory mode tracked by `toFiniteMemorySchedulerOfProd` matches the automaton component of
`liftHistoryStep`. -/
theorem toFiniteMemorySchedulerOfProd_memAfter [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MRScheduler (M.prodStep q₀ step))
    (h : FiniteHistory S A) :
    (σ'.toFiniteMemorySchedulerOfProd q₀ step).memAfter h =
      (EnabledFiniteMDP.liftHistoryStep step q₀ h).histLast.2 := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    rw [FiniteMemoryScheduler.memAfter_singleton, EnabledFiniteMDP.liftHistoryStep_singleton,
      FiniteHistory.histLast_histSingleton]
    rfl
  | hsnoc h a t ih =>
    rw [FiniteMemoryScheduler.memAfter_snoc, ih, EnabledFiniteMDP.liftHistoryStep_snoc,
      FiniteHistory.histLast_histSnoc]
    rfl

/-- Converting a memoryless product scheduler into a finite-memory scheduler on `M` produces the
same general scheduler as `MDPScheduler.projFromProdStep`. -/
@[simp]
theorem toFiniteMemorySchedulerOfProd_toScheduler [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MRScheduler (M.prodStep q₀ step)) :
    (σ'.toFiniteMemorySchedulerOfProd q₀ step).toScheduler =
      σ'.toScheduler.projFromProdStep q₀ step := by
  ext h a
  simp only [FiniteMemoryScheduler.toScheduler_choose, toFiniteMemorySchedulerOfProd_actDist,
    toFiniteMemorySchedulerOfProd_memAfter, MDPScheduler.projFromProdStep_choose,
    MRScheduler.toScheduler_choose]
  have hpair :
      (h.histLast, (EnabledFiniteMDP.liftHistoryStep step q₀ h).histLast.2) =
        (EnabledFiniteMDP.liftHistoryStep step q₀ h).histLast :=
    Prod.ext (EnabledFiniteMDP.liftHistoryStep_last_fst step q₀ h).symm rfl
  rw [hpair]

end MRScheduler

namespace MDScheduler

variable {S : Type u} {A : Type v} {Q : Type w} [Fintype S] [Fintype A] {M : EnabledFiniteMDP S A}

/-- Lift a memoryless deterministic scheduler on `M` to a memoryless deterministic scheduler on
`M.prodStep q₀ step`. -/
def liftToProdStep (σ : MDScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) : MDScheduler (M.prodStep q₀ step) where
  act sq := σ.act sq.1
  act_mem sq hnt := by
    rw [EnabledFiniteMDP.prodStep_isTerminal_iff] at hnt
    rw [EnabledFiniteMDP.prodStep_mem_enabled_iff]
    exact σ.act_mem sq.1 hnt

/-- Evaluation of `MDScheduler.liftToProdStep`. -/
@[simp]
theorem liftToProdStep_act (σ : MDScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (sq : S × Q) :
    (σ.liftToProdStep q₀ step).act sq = σ.act sq.1 := by rfl

/-- Lifting an `MDScheduler` commutes with coercion to `MDPScheduler`. -/
@[simp]
theorem liftToProdStep_toScheduler (σ : MDScheduler M) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) :
    (σ.liftToProdStep q₀ step).toScheduler = σ.toScheduler.liftToProdStep q₀ step := by
  ext h' a
  simp

end MDScheduler

/-! ### Path probability preservation in product MDPs -/

namespace EnabledFiniteMDP

section PathProbProd

variable {S : Type u} {A : Type v} {Q : Type w} [Fintype S] [Fintype A]

/-- Path probability of a deterministically lifted history under any product scheduler `σ'`
equals the path probability of the underlying history under the projected scheduler
`σ'.projFromProdStep q₀ step`. -/
theorem prodStep_pathProb_projFromProdStep (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MDPScheduler (M.prodStep q₀ step))
    (h : FiniteHistory S A) :
    (M.prodStep q₀ step).pathProb σ' (liftHistoryStep step q₀ h) =
      M.pathProb (σ'.projFromProdStep q₀ step) h := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s => simp
  | hsnoc h a t ih =>
    rw [liftHistoryStep_snoc, pathProb_snoc, pathProb_snoc, ih,
      MDPScheduler.projFromProdStep_choose, prodStep_trans]
    simp

/-- Lifting a scheduler `σ` to `M.prodStep q₀ step` preserves finite-path probabilities along
deterministically lifted histories. -/
theorem prodStep_pathProb_liftToProdStep (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ : MDPScheduler M) (h : FiniteHistory S A) :
    (M.prodStep q₀ step).pathProb (σ.liftToProdStep q₀ step) (liftHistoryStep step q₀ h) =
      M.pathProb σ h := by
  rw [M.prodStep_pathProb_projFromProdStep q₀ step (σ.liftToProdStep q₀ step) h,
    σ.projFromProdStep_liftToProdStep q₀ step]

/-- Any product history with read-on-entry initial automaton state that disagrees with the
deterministic lift of its projection has zero path probability under every product scheduler. -/
theorem prodStep_pathProb_eq_zero_of_ne_lift (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MDPScheduler (M.prodStep q₀ step))
    {h' : FiniteHistory (S × Q) A}
    (hhead : h'.head.2 = step q₀ h'.head.1)
    (hne : h' ≠ liftHistoryStep step q₀ (projProdHistory h')) :
    (M.prodStep q₀ step).pathProb σ' h' = 0 := by
  by_contra hnz
  have hpos : 0 < (M.prodStep q₀ step).pathProb σ' h' :=
    lt_of_le_of_ne ((M.prodStep q₀ step).pathProb_nonneg σ' h') (Ne.symm hnz)
  have hsp : σ'.IsSchedPath h' :=
    ((M.prodStep q₀ step).pathProb_pos_iff_isSchedPath σ' h').mp hpos
  exact hne
    (M.eq_liftHistoryStep_of_prodStep_isPath q₀ step (σ'.isMDPPath_of_isSchedPath hsp) hhead)

/-- A deterministically lifted history is a `σ'`-path in `M.prodStep q₀ step` iff `h` is a
`(σ'.projFromProdStep q₀ step)`-path in `M`. -/
theorem prodStep_isSchedPath_projFromProdStep_iff (M : EnabledFiniteMDP S A) [Fintype Q]
    [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ' : MDPScheduler (M.prodStep q₀ step))
    (h : FiniteHistory S A) :
    σ'.IsSchedPath (liftHistoryStep step q₀ h) ↔ (σ'.projFromProdStep q₀ step).IsSchedPath h := by
  rw [← (M.prodStep q₀ step).pathProb_pos_iff_isSchedPath,
    ← M.pathProb_pos_iff_isSchedPath,
    M.prodStep_pathProb_projFromProdStep q₀ step σ' h]

/-- A deterministically lifted history is a `(σ.liftToProdStep q₀ step)`-path iff `h` is a
`σ`-path in `M`. -/
theorem prodStep_isSchedPath_liftToProdStep_iff (M : EnabledFiniteMDP S A) [Fintype Q]
    [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ : MDPScheduler M) (h : FiniteHistory S A) :
    (σ.liftToProdStep q₀ step).IsSchedPath (liftHistoryStep step q₀ h) ↔ σ.IsSchedPath h := by
  rw [M.prodStep_isSchedPath_projFromProdStep_iff q₀ step (σ.liftToProdStep q₀ step) h,
    σ.projFromProdStep_liftToProdStep q₀ step]

/-- Lifting a memoryless randomized (MR) scheduler to `M.prodStep q₀ step` preserves the
memoryless property. -/
theorem prodStep_liftToProdStep_preserves_MR (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ : MDPScheduler M) (hml : σ.IsMemoryless) :
    (σ.liftToProdStep q₀ step).IsMemoryless :=
  σ.isMemoryless_liftToProdStep q₀ step hml

/-- Lifting a memoryless deterministic (MD) scheduler to `M.prodStep q₀ step` preserves both the
memoryless and deterministic properties. -/
theorem prodStep_liftToProdStep_preserves_MD (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (step : Q → S → Q) (σ : MDPScheduler M)
    (hml : σ.IsMemoryless) (hdet : σ.IsDeterministicMDPSched) :
    (σ.liftToProdStep q₀ step).IsMemoryless ∧ (σ.liftToProdStep q₀ step).IsDeterministicMDPSched :=
  ⟨σ.isMemoryless_liftToProdStep q₀ step hml, σ.isDeterministicMDPSched_liftToProdStep q₀ step hdet⟩

/-- Path probability preservation for `M.prodDFA D` under scheduler projection. -/
theorem prodDFA_pathProb_projFromProdDFA (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) (σ' : MDPScheduler (M.prodDFA D)) (h : FiniteHistory S A) :
    (M.prodDFA D).pathProb σ' (liftHistoryDFA D h) =
      M.pathProb (σ'.projFromProdDFA D) h :=
  M.prodStep_pathProb_projFromProdStep D.start D.step σ' h

/-- Path probability preservation for `M.prodDFA D` under scheduler lifting. -/
theorem prodDFA_pathProb_liftToProdDFA (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) (σ : MDPScheduler M) (h : FiniteHistory S A) :
    (M.prodDFA D).pathProb (σ.liftToProdDFA D) (liftHistoryDFA D h) = M.pathProb σ h :=
  M.prodStep_pathProb_liftToProdStep D.start D.step σ h

/-- Off-lift histories have zero path probability in `M.prodDFA D`. -/
theorem prodDFA_pathProb_eq_zero_of_ne_lift (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (D : DFA S Q) (σ' : MDPScheduler (M.prodDFA D)) {h' : FiniteHistory (S × Q) A}
    (hhead : h'.head.2 = D.step D.start h'.head.1)
    (hne : h' ≠ liftHistoryDFA D (projProdHistory h')) :
    (M.prodDFA D).pathProb σ' h' = 0 :=
  M.prodStep_pathProb_eq_zero_of_ne_lift D.start D.step σ' hhead hne

/-- Path probability preservation for `M.prodDRA R` under scheduler projection. -/
theorem prodDRA_pathProb_projFromProdDRA (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (σ' : MDPScheduler (M.prodDRA R)) (h : FiniteHistory S A) :
    (M.prodDRA R).pathProb σ' (liftHistoryDRA R h) =
      M.pathProb (σ'.projFromProdDRA R) h :=
  M.prodStep_pathProb_projFromProdStep R.init R.step σ' h

/-- Path probability preservation for `M.prodDRA R` under scheduler lifting. -/
theorem prodDRA_pathProb_liftToProdDRA (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (σ : MDPScheduler M) (h : FiniteHistory S A) :
    (M.prodDRA R).pathProb (σ.liftToProdDRA R) (liftHistoryDRA R h) = M.pathProb σ h :=
  M.prodStep_pathProb_liftToProdStep R.init R.step σ h

/-- Off-lift histories have zero path probability in `M.prodDRA R`. -/
theorem prodDRA_pathProb_eq_zero_of_ne_lift (M : EnabledFiniteMDP S A) [Fintype Q] [DecidableEq Q]
    (R : Computability.DRA S Q) (σ' : MDPScheduler (M.prodDRA R))
    {h' : FiniteHistory (S × Q) A}
    (hhead : h'.head.2 = R.step R.init h'.head.1)
    (hne : h' ≠ liftHistoryDRA R (projProdHistory h')) :
    (M.prodDRA R).pathProb σ' h' = 0 :=
  M.prodStep_pathProb_eq_zero_of_ne_lift R.init R.step σ' hhead hne

end PathProbProd

/-! ### Infinite run lifting and acceptance correspondence -/

section InfiniteTrace

variable {S : Type u} {Q : Type w}

/-- Lift an infinite state trace `w : ℕ → S` to the read-on-entry product trace in `ℕ → S × Q`,
pairing `w n` with the automaton state reached after reading `w 0, …, w n`. -/
def liftTraceStep (step : Q → S → Q) (q₀ : Q) (w : ℕ → S) : ℕ → S × Q :=
  fun n ↦ (w n, (List.ofFn (fun i : Fin (n + 1) ↦ w i)).foldl step q₀)

/-- Definitional characterization of `EnabledFiniteMDP.liftTraceStep`. -/
theorem liftTraceStep_def (step : Q → S → Q) (q₀ : Q) (w : ℕ → S) :
    liftTraceStep step q₀ w =
      fun n ↦ (w n, (List.ofFn (fun i : Fin (n + 1) ↦ w i)).foldl step q₀) := by rfl

/-- Evaluation of `liftTraceStep` at step `n`. -/
theorem liftTraceStep_apply (step : Q → S → Q) (q₀ : Q) (w : ℕ → S) (n : ℕ) :
    liftTraceStep step q₀ w n =
      (w n, (List.ofFn (fun i : Fin (n + 1) ↦ w i)).foldl step q₀) := by rfl

/-- The first component of `liftTraceStep step q₀ w n` is `w n`. -/
@[simp]
theorem liftTraceStep_fst (step : Q → S → Q) (q₀ : Q) (w : ℕ → S) (n : ℕ) :
    (liftTraceStep step q₀ w n).1 = w n := by rfl

/-- The second component of `liftTraceStep step q₀ w n` is the fold of `step` over the length
`n + 1` prefix of `w`. -/
theorem liftTraceStep_snd (step : Q → S → Q) (q₀ : Q) (w : ℕ → S) (n : ℕ) :
    (liftTraceStep step q₀ w n).2 =
      (List.ofFn (fun i : Fin (n + 1) ↦ w i)).foldl step q₀ := by rfl

/-- The initial state of a lifted trace is `(w 0, step q₀ (w 0))`. -/
@[simp]
theorem liftTraceStep_zero (step : Q → S → Q) (q₀ : Q) (w : ℕ → S) :
    liftTraceStep step q₀ w 0 = (w 0, step q₀ (w 0)) := by
  simp [liftTraceStep_apply]

/-- Recursive step law for `liftTraceStep`. -/
@[simp]
theorem liftTraceStep_succ (step : Q → S → Q) (q₀ : Q) (w : ℕ → S) (n : ℕ) :
    liftTraceStep step q₀ w (n + 1) =
      (w (n + 1), step (liftTraceStep step q₀ w n).2 (w (n + 1))) := by
  apply Prod.ext
  · rfl
  · rw [liftTraceStep_snd, liftTraceStep_snd, List.ofFn_succ', List.concat_eq_append,
      List.foldl_append]
    rfl

/-- Lift an infinite state trace along a deterministic finite automaton `D`. -/
def liftTraceDFA (D : DFA S Q) (w : ℕ → S) : ℕ → S × Q :=
  liftTraceStep D.step D.start w

/-- Definitional characterization of `EnabledFiniteMDP.liftTraceDFA`. -/
theorem liftTraceDFA_def (D : DFA S Q) (w : ℕ → S) :
    liftTraceDFA D w = liftTraceStep D.step D.start w := by rfl

/-- Lift an infinite state trace along a deterministic Rabin automaton `R`. -/
def liftTraceDRA (R : Computability.DRA S Q) (w : ℕ → S) : ℕ → S × Q :=
  liftTraceStep R.step R.init w

/-- Definitional characterization of `EnabledFiniteMDP.liftTraceDRA`. -/
theorem liftTraceDRA_def (R : Computability.DRA S Q) (w : ℕ → S) :
    liftTraceDRA R w = liftTraceStep R.step R.init w := by rfl

/-- The automaton state component of `liftTraceStep R.step R.init w` at index `n` equals the
shifted DRA run `R.draRun w (n + 1)`. -/
theorem liftTraceStep_snd_eq_dra_run (R : Computability.DRA S Q) (w : ℕ → S) (n : ℕ) :
    (liftTraceStep R.step R.init w n).2 = R.draRun w (n + 1) := by
  rw [liftTraceStep_snd, R.draRun_eq_draEvalFrom w (n + 1), R.draEvalFrom_def]

/-- The automaton-state projection of the read-on-entry lifted trace satisfies the Rabin acceptance
condition of `R` iff `R` accepts `w`. -/
theorem prodDRA_acceptingRun_liftTrace_iff (R : Computability.DRA S Q) (w : ℕ → S) :
    R.IsDRAAcceptingRun (fun n ↦ (liftTraceStep R.step R.init w n).2) ↔ R.DRAAccepts w := by
  have hfun : (fun n ↦ (liftTraceStep R.step R.init w n).2) = fun n ↦ R.draRun w (n + 1) :=
    funext fun n ↦ liftTraceStep_snd_eq_dra_run R w n
  rw [hfun, R.isDRAAcceptingRun_shift_iff (R.draRun w) 1, R.draAccepts_iff]

/-- The automaton state component of `liftTraceStep D.step D.start w` at index `n` equals
`D.eval` on the length-`(n + 1)` prefix of `w`. -/
theorem liftTraceStep_snd_eq_dfa_eval (D : DFA S Q) (w : ℕ → S) (n : ℕ) :
    (liftTraceStep D.step D.start w n).2 = D.eval (List.ofFn (fun i : Fin (n + 1) ↦ w i)) := by
  rfl

/-- The automaton component of the read-on-entry lifted trace at step `n` belongs to `D.accept` iff
the length-`(n + 1)` prefix of `w` is accepted by `D`. -/
theorem prodDFA_mem_accept_liftTrace_iff (D : DFA S Q) (w : ℕ → S) (n : ℕ) :
    (liftTraceStep D.step D.start w n).2 ∈ D.accept ↔
      List.ofFn (fun i : Fin (n + 1) ↦ w i) ∈ D.accepts := by
  rw [liftTraceStep_snd_eq_dfa_eval, DFA.mem_accepts]

/-- Equivalence between `liftTraceStep` acceptance and `LTL.take` membership in `D.accepts`. -/
theorem prodDFA_mem_accept_liftTrace_iff_take (D : DFA S Q) (w : ℕ → S) (n : ℕ) :
    (liftTraceStep D.step D.start w n).2 ∈ D.accept ↔
      LTL.take w (n + 1) ∈ D.accepts := by
  rw [LTL.take_def]
  exact prodDFA_mem_accept_liftTrace_iff D w n

/-- Consistency between finite history lifting and infinite trace lifting: whenever the visited
states of `h` coincide with the length-`(n + 1)` prefix of `w`, the final state of
`liftHistoryStep step q₀ h` coincides with `liftTraceStep step q₀ w n`. -/
theorem liftHistoryStep_last_eq_liftTraceStep {A : Type v} (step : Q → S → Q) (q₀ : Q)
    (w : ℕ → S) {h : FiniteHistory S A} {n : ℕ}
    (hstates : h.histStates = List.ofFn (fun i : Fin (n + 1) ↦ w i)) :
    (liftHistoryStep step q₀ h).histLast = liftTraceStep step q₀ w n := by
  apply Prod.ext
  · rw [liftHistoryStep_last_fst, liftTraceStep_fst]
    have hlast_states : h.histStates.getLast? = some h.histLast := by
      induction h using FiniteHistory.induction_snoc with
      | hsingle s => simp
      | hsnoc h a t _ =>
        rw [FiniteHistory.histStates_histSnoc, FiniteHistory.histLast_histSnoc,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    have hlast_ofFn :
        (List.ofFn (fun i : Fin (n + 1) ↦ w i)).getLast? = some (w n) := by
      rw [List.ofFn_succ', List.concat_eq_append,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      rfl
    exact Option.some.inj (by rw [← hlast_states, hstates, hlast_ofFn])
  · rw [liftHistoryStep_last_snd, hstates, liftTraceStep_snd]

end InfiniteTrace

end EnabledFiniteMDP

/-! ### Non-degenerate concrete witnesses -/

section Witness

/-- Product of `exampleFiniteMDP` with the two-state reachability DRA targeting terminal state
`2`. -/
noncomputable def exampleProdDRA : EnabledFiniteMDP (Fin 3 × Bool) (Fin 2) :=
  exampleFiniteMDP.prodDRA (Computability.reachabilityDRA ({2} : Set (Fin 3)))

/-- Definitional characterization of `exampleProdDRA`. -/
theorem exampleProdDRA_def :
    exampleProdDRA =
      exampleFiniteMDP.prodDRA (Computability.reachabilityDRA ({2} : Set (Fin 3))) := by rfl

/-- Product of `exampleFiniteMDP` with the three-state minimal-good-prefix reachability DFA
targeting terminal state `2`. -/
noncomputable def exampleProdDFA : EnabledFiniteMDP (Fin 3 × Fin 3) (Fin 2) :=
  exampleFiniteMDP.prodDFA (Computability.reachabilityPrefixDFA ({2} : Set (Fin 3)))

/-- Definitional characterization of `exampleProdDFA`. -/
theorem exampleProdDFA_def :
    exampleProdDFA =
      exampleFiniteMDP.prodDFA (Computability.reachabilityPrefixDFA ({2} : Set (Fin 3))) := by rfl

private theorem exists_isPath_of_reachable {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : EnabledFiniteMDP S A) {s t : S} (hreach : M.MDPReachable s t) :
    ∃ h : FiniteHistory S A, M.IsMDPPath h ∧ h.head = s ∧ h.histLast = t := by
  rw [EnabledFiniteMDP.mdpReachable_iff] at hreach
  induction hreach with
  | refl =>
    exact ⟨FiniteHistory.histSingleton s, M.isMDPPath_histSingleton s,
      FiniteHistory.head_histSingleton s, FiniteHistory.histLast_histSingleton s⟩
  | tail _ hstep ih =>
    rcases ih with ⟨h, hp, hhead, hlast⟩
    rw [EnabledFiniteMDP.mdpStepRel_iff] at hstep
    rcases hstep with ⟨a, hpos⟩
    refine ⟨h.histSnoc a _, (M.isMDPPath_histSnoc_iff h a _).mpr ⟨hp, hlast ▸ hpos⟩, ?_, ?_⟩
    · simpa using hhead
    · simp

private theorem reachabilityDRA_evalFrom_eq_true_of_mem {α : Type u} (T : Set α)
    {q : Bool} {u : List α} (hmem : ∃ x ∈ u, x ∈ T) :
    (Computability.reachabilityDRA T).draEvalFrom q u = true := by
  classical
  have htrue : ∀ v : List α, (Computability.reachabilityDRA T).draEvalFrom true v = true := by
    intro v
    induction v with
    | nil => simp
    | cons a rest ih =>
      rw [Computability.DRA.draEvalFrom_cons, Computability.reachabilityDRA_step]
      simpa using ih
  induction u generalizing q with
  | nil => rcases hmem with ⟨_, h, _⟩; cases h
  | cons a rest ih =>
    rw [Computability.DRA.draEvalFrom_cons, Computability.reachabilityDRA_step]
    rcases hmem with ⟨x, hx, hxT⟩
    rcases List.mem_cons.mp hx with rfl | hrest
    · have hstep : (q || decide (x ∈ T)) = true := by simp [hxT]
      simpa [hstep] using htrue rest
    · exact ih ⟨x, hrest, hxT⟩

/-- Non-degenerate witness combining `exampleFiniteMDP` with both
`Computability.reachabilityDRA {2}` and `Computability.reachabilityPrefixDFA {2}`:
both product MDPs are non-Markov-chain MDPs with both non-terminal and terminal states;
there exists a valid path from `exampleProdDRA.init` reaching `(2, true)`;
there exists a 1-step history with strictly positive path probability under
`exampleNonMemorylessScheduler` preserved identically in both product MDPs;
and along `0, 1, 2, 2, …`, the lifted trace satisfies DRA acceptance and reaches the DFA accepting
state `1` at step `2`. -/
theorem exists_nontrivial_prodDRA_and_prodDFA :
    let R := Computability.reachabilityDRA ({2} : Set (Fin 3))
    let D := Computability.reachabilityPrefixDFA ({2} : Set (Fin 3))
    let h₀ : FiniteHistory (Fin 3) (Fin 2) :=
      ((FiniteHistory.histSingleton 0).histSnoc 1 1).histSnoc 0 2
    let w : ℕ → Fin 3 := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else 2
    ¬ exampleProdDRA.IsMDPMarkovChain ∧
    ¬ exampleProdDFA.IsMDPMarkovChain ∧
    (¬ exampleProdDRA.IsMDPTerminal (0, false) ∧ exampleProdDRA.IsMDPTerminal (2, true)) ∧
    (¬ exampleProdDFA.IsMDPTerminal (0, 0) ∧ exampleProdDFA.IsMDPTerminal (2, 1)) ∧
    (∃ h : FiniteHistory (Fin 3) (Fin 2),
      exampleProdDRA.IsMDPPath (EnabledFiniteMDP.liftHistoryDRA R h) ∧
      (EnabledFiniteMDP.liftHistoryDRA R h).head = exampleProdDRA.init ∧
      (EnabledFiniteMDP.liftHistoryDRA R h).histLast = (2, true)) ∧
    (∃ h : FiniteHistory (Fin 3) (Fin 2),
      0 < exampleFiniteMDP.pathProb exampleNonMemorylessScheduler h ∧
      (exampleFiniteMDP.prodDRA R).pathProb (exampleNonMemorylessScheduler.liftToProdDRA R)
        (EnabledFiniteMDP.liftHistoryDRA R h) =
          exampleFiniteMDP.pathProb exampleNonMemorylessScheduler h ∧
      (exampleFiniteMDP.prodDFA D).pathProb (exampleNonMemorylessScheduler.liftToProdDFA D)
        (EnabledFiniteMDP.liftHistoryDFA D h) =
          exampleFiniteMDP.pathProb exampleNonMemorylessScheduler h) ∧
    (EnabledFiniteMDP.liftHistoryDRA R h₀).histLast = (2, true) ∧
    (EnabledFiniteMDP.liftHistoryDFA D h₀).histLast = (2, 1) ∧
    R.IsDRAAcceptingRun (fun n ↦ (EnabledFiniteMDP.liftTraceStep R.step R.init w n).2) ∧
    (EnabledFiniteMDP.liftTraceStep D.step D.start w 2).2 ∈ D.accept := by
  classical
  dsimp only
  set R := Computability.reachabilityDRA ({2} : Set (Fin 3))
  set D := Computability.reachabilityPrefixDFA ({2} : Set (Fin 3))
  set h₀ : FiniteHistory (Fin 3) (Fin 2) :=
    ((FiniteHistory.histSingleton 0).histSnoc 1 1).histSnoc 0 2
  set w : ℕ → Fin 3 := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else 2
  have hnotmc_dra : ¬ exampleProdDRA.IsMDPMarkovChain := by
    intro hmc
    rw [exampleProdDRA_def, EnabledFiniteMDP.isMarkovChain_iff] at hmc
    have h0 : (0 : Fin 2) ∈ (exampleFiniteMDP.prodDRA R).enabled (0, false) :=
      (exampleFiniteMDP.prodDRA_mem_enabled_iff R).mpr (exampleFiniteMDP_enabled_zero 0)
    have h1 : (1 : Fin 2) ∈ (exampleFiniteMDP.prodDRA R).enabled (0, false) :=
      (exampleFiniteMDP.prodDRA_mem_enabled_iff R).mpr (exampleFiniteMDP_enabled_zero 1)
    exact absurd (hmc (0, false) h0 h1) (by decide)
  have hnotmc_dfa : ¬ exampleProdDFA.IsMDPMarkovChain := by
    intro hmc
    rw [exampleProdDFA_def, EnabledFiniteMDP.isMarkovChain_iff] at hmc
    have h0 : (0 : Fin 2) ∈ (exampleFiniteMDP.prodDFA D).enabled (0, 0) :=
      (exampleFiniteMDP.prodDFA_mem_enabled_iff D).mpr (exampleFiniteMDP_enabled_zero 0)
    have h1 : (1 : Fin 2) ∈ (exampleFiniteMDP.prodDFA D).enabled (0, 0) :=
      (exampleFiniteMDP.prodDFA_mem_enabled_iff D).mpr (exampleFiniteMDP_enabled_zero 1)
    exact absurd (hmc (0, 0) h0 h1) (by decide)
  have hnt0 : ¬ exampleFiniteMDP.IsMDPTerminal 0 :=
    (exampleFiniteMDP.not_isMDPTerminal_iff_nonempty).mpr ⟨0, exampleFiniteMDP_enabled_zero 0⟩
  have hterm_dra :
      ¬ exampleProdDRA.IsMDPTerminal (0, false) ∧ exampleProdDRA.IsMDPTerminal (2, true) := by
    rw [exampleProdDRA_def, EnabledFiniteMDP.prodDRA_isTerminal_iff,
      EnabledFiniteMDP.prodDRA_isTerminal_iff]
    exact ⟨hnt0, exampleFiniteMDP_isTerminal_two⟩
  have hterm_dfa : ¬ exampleProdDFA.IsMDPTerminal (0, 0) ∧ exampleProdDFA.IsMDPTerminal (2, 1) := by
    rw [exampleProdDFA_def, EnabledFiniteMDP.prodDFA_isTerminal_iff,
      EnabledFiniteMDP.prodDFA_isTerminal_iff]
    exact ⟨hnt0, exampleFiniteMDP_isTerminal_two⟩
  have hpath_dra :
      ∃ h : FiniteHistory (Fin 3) (Fin 2),
        exampleProdDRA.IsMDPPath (EnabledFiniteMDP.liftHistoryDRA R h) ∧
        (EnabledFiniteMDP.liftHistoryDRA R h).head = exampleProdDRA.init ∧
        (EnabledFiniteMDP.liftHistoryDRA R h).histLast = (2, true) := by
    obtain ⟨h, hp, hhead, hlast⟩ :=
      exists_isPath_of_reachable exampleFiniteMDP
        ((exampleFiniteMDP.allStatesReachable_iff.mp exampleFiniteMDP_allStatesReachable) 2)
    refine ⟨h, ?_, ?_, ?_⟩
    · rw [exampleProdDRA_def, EnabledFiniteMDP.prodDRA_isPath_liftHistoryDRA_iff]
      exact hp
    · rw [exampleProdDRA_def, EnabledFiniteMDP.prodDRA_init, EnabledFiniteMDP.liftHistoryDRA_head,
      hhead]
    · apply Prod.ext
      · simpa using hlast
      · rw [EnabledFiniteMDP.liftHistoryDRA_last_snd]
        have hmem2 : (2 : Fin 3) ∈ h.histStates := by
          induction h using FiniteHistory.induction_snoc with
          | hsingle s =>
            simp only [FiniteHistory.histLast_histSingleton] at hlast
            simp [hlast]
          | hsnoc h a t _ =>
            simp only [FiniteHistory.histLast_histSnoc] at hlast
            simp [hlast]
        exact reachabilityDRA_evalFrom_eq_true_of_mem ({2} : Set (Fin 3)) ⟨2, hmem2, rfl⟩
  have hpos_prob :
      ∃ h : FiniteHistory (Fin 3) (Fin 2),
        0 < exampleFiniteMDP.pathProb exampleNonMemorylessScheduler h ∧
        (exampleFiniteMDP.prodDRA R).pathProb (exampleNonMemorylessScheduler.liftToProdDRA R)
          (EnabledFiniteMDP.liftHistoryDRA R h) =
            exampleFiniteMDP.pathProb exampleNonMemorylessScheduler h ∧
        (exampleFiniteMDP.prodDFA D).pathProb (exampleNonMemorylessScheduler.liftToProdDFA D)
          (EnabledFiniteMDP.liftHistoryDFA D h) =
            exampleFiniteMDP.pathProb exampleNonMemorylessScheduler h := by
    have hsum :=
      exampleFiniteMDP.sum_snoc_pathProb_of_not_isTerminal exampleNonMemorylessScheduler
        (h := FiniteHistory.histSingleton 0) (by simpa using hnt0)
    rw [exampleFiniteMDP.pathProb_singleton] at hsum
    have hex :
        ∃ a : Fin 2, ∃ t : Fin 3,
          0 < exampleFiniteMDP.pathProb exampleNonMemorylessScheduler
            ((FiniteHistory.histSingleton 0).histSnoc a t) := by
      by_contra hall
      push Not at hall
      have hzero :
          ∑ a : Fin 2, ∑ t : Fin 3,
            exampleFiniteMDP.pathProb exampleNonMemorylessScheduler
              ((FiniteHistory.histSingleton 0).histSnoc a t) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
        exact le_antisymm (hall a t) (exampleFiniteMDP.pathProb_nonneg _ _)
      linarith
    rcases hex with ⟨a, t, hpos⟩
    refine ⟨(FiniteHistory.histSingleton 0).histSnoc a t, hpos, ?_, ?_⟩
    · exact exampleFiniteMDP.prodDRA_pathProb_liftToProdDRA R exampleNonMemorylessScheduler _
    · exact exampleFiniteMDP.prodDFA_pathProb_liftToProdDFA D exampleNonMemorylessScheduler _
  have hlast_dra : (EnabledFiniteMDP.liftHistoryDRA R h₀).histLast = (2, true) := by
    apply Prod.ext
    · simp [h₀]
    · rw [EnabledFiniteMDP.liftHistoryDRA_last_snd, Computability.DRA.draEvalFrom_def]
      have hstates : h₀.histStates = [0, 1, 2] := by simp [h₀]
      rw [hstates]
      simp [R, Computability.reachabilityDRA_init, Computability.reachabilityDRA_step]
  have hlast_dfa : (EnabledFiniteMDP.liftHistoryDFA D h₀).histLast = (2, 1) := by
    apply Prod.ext
    · simp [h₀]
    · rw [EnabledFiniteMDP.liftHistoryDFA_last_snd]
      have hstates : h₀.histStates = [0, 1, 2] := by simp [h₀]
      rw [hstates]
      simp [D, DFA.evalFrom, Computability.reachabilityPrefixDFA_start,
        Computability.reachabilityPrefixDFA_step]
  have hacc_dra :
      R.IsDRAAcceptingRun (fun n ↦ (EnabledFiniteMDP.liftTraceStep R.step R.init w n).2) := by
    rw [EnabledFiniteMDP.prodDRA_acceptingRun_liftTrace_iff]
    have hmem : w ∈ R.draLanguage := by
      rw [show R = Computability.reachabilityDRA ({2} : Set (Fin 3)) by rfl,
        Computability.draLanguage_reachabilityDRA]
      exact ⟨2, by simp [w]⟩
    exact (R.mem_draLanguage_iff w).mp hmem
  have hacc_dfa : (EnabledFiniteMDP.liftTraceStep D.step D.start w 2).2 ∈ D.accept := by
    rw [EnabledFiniteMDP.prodDFA_mem_accept_liftTrace_iff]
    have hlist : List.ofFn (fun i : Fin 3 ↦ w i) = [0, 1, 2] := by
      simp [List.ofFn_succ, w]
    rw [hlist, DFA.mem_accepts, DFA.eval]
    simp [D, DFA.evalFrom, Computability.reachabilityPrefixDFA_start,
      Computability.reachabilityPrefixDFA_step, Computability.reachabilityPrefixDFA_accept]
  exact ⟨hnotmc_dra, hnotmc_dfa, hterm_dra, hterm_dfa, hpath_dra, hpos_prob,
    hlast_dra, hlast_dfa, hacc_dra, hacc_dfa⟩

end Witness

end ProbabilityTheory
