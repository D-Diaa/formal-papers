module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.EndComponent
public import PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteMDP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PathMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Maximal End Component Quotient of Finite Markov Decision Processes

Constructs the trap-state maximal end component (MEC) quotient `M.mecQuotient hdisj` of a finite
Markov decision process `M` with pairwise disjoint state action sets (de Alfaro 1997;
Baier–Piribauer–Ziemek, LICS 2018), proves that the quotient MDP is end-component-free and
characterizes its terminal states, and provides compressed-history entry probability primitives
used by `MECQuotientLift` to establish forward and backward scheduler correspondences under standard
Lean axioms.

## Main declarations

- `ProbabilityTheory.MECQuotientState`, `ProbabilityTheory.MECQuotientAction`: quotient state and
  action spaces with `Fintype` and `DecidableEq` instances.
- `ProbabilityTheory.EnabledFiniteMDP.mecQuotientProj`: canonical projection collapsing each maximal
  end
  component to a single quotient state while preserving non-MEC states.
- `ProbabilityTheory.EnabledFiniteMDP.IsMECOutgoingAction`,
  `ProbabilityTheory.EnabledFiniteMDP.mecQuotient`:
  outgoing MEC action predicate and trap-state MEC-quotient MDP.
- `ProbabilityTheory.EnabledFiniteMDP.mecQuotient_isTerminal_state_iff`,
  `ProbabilityTheory.EnabledFiniteMDP.mecQuotient_isTerminal_bot`,
  `ProbabilityTheory.EnabledFiniteMDP.mecQuotient_not_isTerminal_mec`,
  `ProbabilityTheory.EnabledFiniteMDP.mecQuotient_isTerminal_proj_iff`: terminal-state
  characterizations.
- `ProbabilityTheory.EnabledFiniteMDP.mecQuotient_hasNoEndComponents`: EC-freeness of the MEC
  quotient.
- `ProbabilityTheory.EnabledFiniteMDP.compressHistory`,
  `ProbabilityTheory.EnabledFiniteMDP.IsEntryHist`,
  `ProbabilityTheory.EnabledFiniteMDP.entryProb`, `ProbabilityTheory.EnabledFiniteMDP.InMECWith`,
  `ProbabilityTheory.EnabledFiniteMDP.entryProb_le_one`,
  `ProbabilityTheory.EnabledFiniteMDP.entryProb_inMEC_le`,
  `ProbabilityTheory.EnabledFiniteMDP.eventProbInit_eventually_terminal_eq_of_entryProb_eq`:
  compressed
  quotient history and entry-probability API.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

universe u v

namespace ProbabilityTheory

/-! ### Quotient state and action spaces -/

/-- State space of the trap-state MEC quotient of a finite MDP `M`: non-MEC states are retained,
each maximal end component is collapsed into a single quotient state `.mec E`, and `.bot` is a
fresh terminal trap state. -/
inductive MECQuotientState {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : EnabledFiniteMDP S A) : Type (max u v)
  | state (s : {s : S // ¬ M.inSomeMEC s})
  | mec (E : {E : Set (S × A) // M.IsMEC E})
  | bot

/-- Action space of the trap-state MEC quotient: original actions `.act a` together with a fresh
trap transition action `.tau`. -/
inductive MECQuotientAction (A : Type v) : Type v
  | act (a : A)
  | tau
  deriving DecidableEq

noncomputable section

section Instances

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] (M : EnabledFiniteMDP S A)

private def mecQuotientStateEquivSum :
    MECQuotientState M ≃
      ({s : S // ¬ M.inSomeMEC s} ⊕ {E : Set (S × A) // M.IsMEC E} ⊕ Unit) where
  toFun
    | .state s => Sum.inl s
    | .mec E => Sum.inr (Sum.inl E)
    | .bot => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl s => .state s
    | Sum.inr (Sum.inl E) => .mec E
    | Sum.inr (Sum.inr ()) => .bot
  left_inv q := by cases q <;> rfl
  right_inv x := by rcases x with s | (E | ⟨⟩) <;> rfl

/-- The quotient state space `MECQuotientState M` is finite. -/
instance instFiniteMECQuotientState : Finite (MECQuotientState M) := by
  have : Finite {E : Set (S × A) // M.IsMEC E} := M.finite_isMEC_subtype
  exact Finite.of_equiv _ (mecQuotientStateEquivSum M).symm

/-- Canonical `Fintype` instance on `MECQuotientState M`. -/
instance instFintypeMECQuotientState : Fintype (MECQuotientState M) :=
  Fintype.ofFinite (MECQuotientState M)

/-- Canonical `DecidableEq` instance on `MECQuotientState M`. -/
instance instDecidableEqMECQuotientState : DecidableEq (MECQuotientState M) :=
  Classical.decEq (MECQuotientState M)

/-- Canonical `Fintype` instance on `MECQuotientAction A`. -/
instance instFintypeMECQuotientAction {B : Type v} [Fintype B] :
    Fintype (MECQuotientAction B) :=
  Fintype.ofEquiv (B ⊕ Unit)
    { toFun := fun | Sum.inl a => .act a | Sum.inr () => .tau
      invFun := fun | .act a => Sum.inl a | .tau => Sum.inr ()
      left_inv := fun x ↦ by rcases x with a | ⟨⟩ <;> rfl
      right_inv := fun α ↦ by cases α <;> rfl }

end Instances

namespace EnabledFiniteMDP

section QuotientDef

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- Canonical projection from states of `M` into `MECQuotientState M`, sending non-MEC states to
`.state ⟨s, hs⟩` and states in a maximal end component `E` to `.mec ⟨E, hE⟩`. -/
def mecQuotientProj (M : EnabledFiniteMDP S A) (s : S) : MECQuotientState M := by
  classical
  exact if hs : M.inSomeMEC s then
    .mec ⟨Classical.choose ((M.inSomeMEC_iff).mp hs),
      (Classical.choose_spec ((M.inSomeMEC_iff).mp hs)).1⟩
  else .state ⟨s, hs⟩

/-- Definitional characterization of `EnabledFiniteMDP.mecQuotientProj`. -/
theorem mecQuotientProj_def (M : EnabledFiniteMDP S A) (s : S) [Decidable (M.inSomeMEC s)] :
    M.mecQuotientProj s =
      if hs : M.inSomeMEC s then
        .mec ⟨Classical.choose ((M.inSomeMEC_iff).mp hs),
          (Classical.choose_spec ((M.inSomeMEC_iff).mp hs)).1⟩
      else .state ⟨s, hs⟩ := by
  classical
  unfold mecQuotientProj; split_ifs with hs <;> rfl

/-- On a state outside all maximal end components, `mecQuotientProj` embeds `s` as `.state`. -/
theorem mecQuotientProj_of_not_inSomeMEC (M : EnabledFiniteMDP S A) {s : S}
    (hs : ¬ M.inSomeMEC s) : M.mecQuotientProj s = .state ⟨s, hs⟩ := by
  classical
  rw [mecQuotientProj_def]; split_ifs; rfl

/-- On a state belonging to a maximal end component `E`, `mecQuotientProj` maps `s` to `.mec`. -/
theorem mecQuotientProj_of_mem_ecStates (M : EnabledFiniteMDP S A) {E : Set (S × A)}
    (hE : M.IsMEC E) {s : S} (hs : s ∈ ecStates E) :
    M.mecQuotientProj s = .mec ⟨E, hE⟩ := by
  classical
  rw [ecStates_def] at hs
  have hin : M.inSomeMEC s := (M.inSomeMEC_iff).mpr ⟨E, hE, hs⟩
  rw [mecQuotientProj_def]; split_ifs
  exact congrArg MECQuotientState.mec (Subtype.ext
    ((Classical.choose_spec ((M.inSomeMEC_iff).mp hin)).1.eq_of_state_mem hE
      (Classical.choose_spec ((M.inSomeMEC_iff).mp hin)).2 hs))

/-- Characterization of when `mecQuotientProj s` equals `.state x`. -/
@[simp]
theorem mecQuotientProj_eq_state_iff (M : EnabledFiniteMDP S A) (s : S)
    (x : {s : S // ¬ M.inSomeMEC s}) :
    M.mecQuotientProj s = .state x ↔ s = x.1 := by
  constructor
  · intro h
    by_cases hin : M.inSomeMEC s
    · rcases (M.inSomeMEC_iff).mp hin with ⟨E, hE, hsE⟩
      rw [M.mecQuotientProj_of_mem_ecStates hE (by rwa [ecStates_def])] at h; cases h
    · rw [M.mecQuotientProj_of_not_inSomeMEC hin] at h; cases h; rfl
  · rintro rfl; exact M.mecQuotientProj_of_not_inSomeMEC x.2

/-- Characterization of when `mecQuotientProj s` equals `.mec E`. -/
@[simp]
theorem mecQuotientProj_eq_mec_iff (M : EnabledFiniteMDP S A) (s : S)
    (E : {E : Set (S × A) // M.IsMEC E}) :
    M.mecQuotientProj s = .mec E ↔ s ∈ ecStates E.1 := by
  constructor
  · intro h
    by_cases hs : s ∈ ecStates E.1
    · exact hs
    · by_cases hin : M.inSomeMEC s
      · rcases (M.inSomeMEC_iff).mp hin with ⟨E', hE', hsE'⟩
        rw [M.mecQuotientProj_of_mem_ecStates hE' (by rwa [ecStates_def])] at h; cases h
        rw [ecStates_def] at hs; exact absurd hsE' hs
      · rw [M.mecQuotientProj_of_not_inSomeMEC hin] at h; cases h
  · intro hs; exact M.mecQuotientProj_of_mem_ecStates E.2 hs

/-- `mecQuotientProj` never maps any state of `M` to the trap state `.bot`. -/
@[simp]
theorem mecQuotientProj_ne_bot (M : EnabledFiniteMDP S A) (s : S) :
    M.mecQuotientProj s ≠ .bot := by
  by_cases hin : M.inSomeMEC s
  · rcases (M.inSomeMEC_iff).mp hin with ⟨E, hE, hsE⟩
    rw [M.mecQuotientProj_of_mem_ecStates hE (by rwa [ecStates_def])]; intro h; cases h
  · rw [M.mecQuotientProj_of_not_inSomeMEC hin]; intro h; cases h

/-- Every terminal state of `M` lies outside all maximal end components and projects to `.state`. -/
theorem not_inSomeMEC_of_isTerminal (M : EnabledFiniteMDP S A) {s : S} (ht : M.IsMDPTerminal s) :
    ¬ M.inSomeMEC s := by
  intro hin; rcases (M.inSomeMEC_iff).mp hin with ⟨E, hE, hsE⟩
  exact hE.isEndComponent.ec_not_isMDPTerminal hsE ht

/-- An action `a` is an outgoing action of a state-action set `E` if some state `u ∈ ecStates E`
enables `a` with `(u, a) ∉ E`. -/
def IsMECOutgoingAction (M : EnabledFiniteMDP S A) (E : Set (S × A)) (a : A) : Prop :=
  ∃ u : S, u ∈ ecStates E ∧ a ∈ M.enabled u ∧ (u, a) ∉ E

/-- Definitional characterization of `EnabledFiniteMDP.IsMECOutgoingAction`. -/
theorem isMECOutgoingAction_def (M : EnabledFiniteMDP S A) (E : Set (S × A)) (a : A) :
    M.IsMECOutgoingAction E a =
      (∃ u : S, u ∈ ecStates E ∧ a ∈ M.enabled u ∧ (u, a) ∉ E) := by rfl

/-- Characterization of `EnabledFiniteMDP.IsMECOutgoingAction`. -/
theorem isMECOutgoingAction_iff (M : EnabledFiniteMDP S A) {E : Set (S × A)} {a : A} :
    M.IsMECOutgoingAction E a ↔ ∃ u : S, u ∈ ecStates E ∧ a ∈ M.enabled u ∧ (u, a) ∉ E := by
  exact Iff.rfl

/-- Under pairwise disjoint action sets, any enabled action `a` identifies a unique enabling
state `u`. -/
theorem IsMECOutgoingAction.unique_state {M : EnabledFiniteMDP S A}
    (hdisj : M.PairwiseDisjointActions) {a : A}
    {u₁ u₂ : S} (ha₁ : a ∈ M.enabled u₁) (ha₂ : a ∈ M.enabled u₂) : u₁ = u₂ := by
  by_contra hne
  exact Set.disjoint_left.mp ((M.pairwiseDisjointActions_iff).mp hdisj u₁ u₂ hne) ha₁ ha₂

private def mecQuotientTrans (M : EnabledFiniteMDP S A) :
    MECQuotientState M → MECQuotientAction A → MECQuotientState M → ℝ
  | .state s, .act a, q' => M.transSet s.1 a {t : S | M.mecQuotientProj t = q'}
  | .state _, .tau, _ => 0
  | .mec E, .act a, q' => by
      classical
      exact if h : M.IsMECOutgoingAction E.1 a then
        M.transSet (Classical.choose h) a {t : S | M.mecQuotientProj t = q'}
      else 0
  | .mec _, .tau, q' => if q' = .bot then 1 else 0
  | .bot, _, _ => 0

private theorem sum_mecQuotientProj_transSet (M : EnabledFiniteMDP S A) (s : S) (a : A) :
    ∑ q' : MECQuotientState M, M.transSet s a {t : S | M.mecQuotientProj t = q'} =
      ∑ t : S, M.trans s a t := by
  classical
  simp_rw [M.transSet_eq_sum_filter]
  have hrew : ∀ q' : MECQuotientState M,
      Finset.univ.filter (· ∈ {t : S | M.mecQuotientProj t = q'}) =
        Finset.univ.filter (fun t : S ↦ M.mecQuotientProj t = q') := fun _ ↦ rfl
  simp_rw [hrew]
  exact Finset.sum_fiberwise_of_maps_to (g := M.mecQuotientProj)
    (f := fun t : S ↦ M.trans s a t) (fun t _ ↦ Finset.mem_univ (M.mecQuotientProj t))

private theorem mecQuotientTrans_nonneg (M : EnabledFiniteMDP S A)
    (q : MECQuotientState M) (α : MECQuotientAction A) (q' : MECQuotientState M) :
    0 ≤ mecQuotientTrans M q α q' := by
  classical
  cases q with
  | state s => cases α with | act a => exact M.transSet_nonneg s.1 a _ | tau => exact le_rfl
  | mec E =>
    cases α with
    | act a =>
      dsimp only [mecQuotientTrans]
      split_ifs
      · exact M.transSet_nonneg _ a _
      · exact le_rfl
    | tau => dsimp only [mecQuotientTrans]; split_ifs <;> norm_num
  | bot => exact le_rfl

private theorem mecQuotientTrans_sum_zero_or_one (M : EnabledFiniteMDP S A)
    (q : MECQuotientState M) (α : MECQuotientAction A) :
    ∑ q' : MECQuotientState M, mecQuotientTrans M q α q' = 0 ∨
      ∑ q' : MECQuotientState M, mecQuotientTrans M q α q' = 1 := by
  classical
  cases q with
  | state s =>
    cases α with
    | act a =>
      simp only [mecQuotientTrans,
        sum_mecQuotientProj_transSet]; exact M.trans_sum_zero_or_one s.1 a
    | tau => left; simp [mecQuotientTrans]
  | mec E =>
    cases α with
    | act a =>
      dsimp only [mecQuotientTrans]
      by_cases h : M.IsMECOutgoingAction E.1 a
      · right; simp only [h, ↓reduceDIte, sum_mecQuotientProj_transSet]
        exact (M.mem_enabled_iff).mp (Classical.choose_spec h).2.1
      · left; simp [h]
    | tau => right; simp [mecQuotientTrans]
  | bot => left; simp [mecQuotientTrans]

/-- The trap-state maximal end component quotient of `M` under pairwise disjoint state action
sets: non-MEC states are preserved, each MEC `E` is collapsed to `.mec E` with its outgoing
actions and a deterministic `.tau` transition to `.bot`, and `.bot` is a terminal trap state. -/
def mecQuotient (M : EnabledFiniteMDP S A) (_hdisj : M.PairwiseDisjointActions) :
    EnabledFiniteMDP (MECQuotientState M) (MECQuotientAction A) where
  init := M.mecQuotientProj M.init
  trans := mecQuotientTrans M
  trans_nonneg := mecQuotientTrans_nonneg M
  trans_sum_zero_or_one := mecQuotientTrans_sum_zero_or_one M

/-- The initial state of `M.mecQuotient hdisj` is `M.mecQuotientProj M.init`. -/
@[simp]
theorem mecQuotient_init (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions) :
    (M.mecQuotient hdisj).init = M.mecQuotientProj M.init := by rfl

/-- Transition probability from a non-MEC state under `.act a`. -/
@[simp]
theorem mecQuotient_trans_state_act (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions)
    (s : {s : S // ¬ M.inSomeMEC s}) (a : A) (q' : MECQuotientState M) :
    (M.mecQuotient hdisj).trans (.state s) (.act a) q' =
      M.transSet s.1 a {t : S | M.mecQuotientProj t = q'} := by rfl

/-- Transition probability from a non-MEC state under `.tau` is zero. -/
@[simp]
theorem mecQuotient_trans_state_tau (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions)
    (s : {s : S // ¬ M.inSomeMEC s}) (q' : MECQuotientState M) :
    (M.mecQuotient hdisj).trans (.state s) .tau q' = 0 := by rfl

/-- Transition probability from a collapsed MEC state under `.act a` when `u ∈ ecStates E.1`
enables `a` with `(u, a) ∉ E.1`. -/
theorem mecQuotient_trans_mec_act_of_mem (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions)
    (E : {E : Set (S × A) // M.IsMEC E}) {u : S} {a : A}
    (hu : u ∈ ecStates E.1) (ha : a ∈ M.enabled u) (hout : (u, a) ∉ E.1)
    (q' : MECQuotientState M) :
    (M.mecQuotient hdisj).trans (.mec E) (.act a) q' =
      M.transSet u a {t : S | M.mecQuotientProj t = q'} := by
  classical
  have h : M.IsMECOutgoingAction E.1 a := ⟨u, hu, ha, hout⟩
  change (if h' : M.IsMECOutgoingAction E.1 a then
      M.transSet (Classical.choose h') a {t : S | M.mecQuotientProj t = q'}
    else 0) = _
  split_ifs
  rw [IsMECOutgoingAction.unique_state hdisj (Classical.choose_spec h).2.1 ha]

/-- Transition probability from a collapsed MEC state under `.act a` vanishes when `a` is not an
outgoing action of `E.1`. -/
theorem mecQuotient_trans_mec_act_of_not (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions)
    (E : {E : Set (S × A) // M.IsMEC E}) {a : A}
    (hnot : ¬ M.IsMECOutgoingAction E.1 a) (q' : MECQuotientState M) :
    (M.mecQuotient hdisj).trans (.mec E) (.act a) q' = 0 := by
  classical
  change (if h' : M.IsMECOutgoingAction E.1 a then
      M.transSet (Classical.choose h') a {t : S | M.mecQuotientProj t = q'}
    else 0) = 0
  split_ifs; rfl

/-- Transition probability from a collapsed MEC state under `.tau` is `1` to `.bot` and `0`
elsewhere. -/
@[simp]
theorem mecQuotient_trans_mec_tau (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions)
    (E : {E : Set (S × A) // M.IsMEC E}) (q' : MECQuotientState M) :
    (M.mecQuotient hdisj).trans (.mec E) .tau q' = if q' = .bot then 1 else 0 := by rfl

/-- All outgoing transition probabilities from `.bot` vanish. -/
@[simp]
theorem mecQuotient_trans_bot (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions)
    (α : MECQuotientAction A) (q' : MECQuotientState M) :
    (M.mecQuotient hdisj).trans .bot α q' = 0 := by rfl

/-! ### Enabled actions and terminal states in the MEC quotient -/

/-- Characterization of enabled actions at a non-MEC state `.state s` in `M.mecQuotient hdisj`. -/
@[simp]
theorem mecQuotient_enabled_state_iff (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions)
    (s : {s : S // ¬ M.inSomeMEC s}) (α : MECQuotientAction A) :
    α ∈ (M.mecQuotient hdisj).enabled (.state s) ↔ ∃ a : A, α = .act a ∧ a ∈ M.enabled s.1 := by
  cases α with
  | act a => simp [EnabledFiniteMDP.mem_enabled_iff, sum_mecQuotientProj_transSet]
  | tau => simp [EnabledFiniteMDP.mem_enabled_iff]

/-- Characterization of enabled actions at a collapsed MEC state `.mec E` in
`M.mecQuotient hdisj`. -/
@[simp]
theorem mecQuotient_enabled_mec_iff (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions)
    (E : {E : Set (S × A) // M.IsMEC E}) (α : MECQuotientAction A) :
    α ∈ (M.mecQuotient hdisj).enabled (.mec E) ↔
      α = .tau ∨ ∃ a : A, α = .act a ∧ M.IsMECOutgoingAction E.1 a := by
  classical
  cases α with
  | act a =>
    simp only [EnabledFiniteMDP.mem_enabled_iff, reduceCtorEq, MECQuotientAction.act.injEq,
      exists_eq_left', false_or]
    change (∑ q' : MECQuotientState M,
        if h : M.IsMECOutgoingAction E.1 a then
          M.transSet (Classical.choose h) a {t : S | M.mecQuotientProj t = q'}
        else 0) = 1 ↔ M.IsMECOutgoingAction E.1 a
    by_cases h : M.IsMECOutgoingAction E.1 a
    · simp only [h, ↓reduceDIte, sum_mecQuotientProj_transSet, iff_true]
      exact (M.mem_enabled_iff).mp (Classical.choose_spec h).2.1
    · simp [h]
  | tau => simp [EnabledFiniteMDP.mem_enabled_iff]

/-- No actions are enabled at `.bot` in `M.mecQuotient hdisj`. -/
@[simp]
theorem mecQuotient_enabled_bot (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions) :
    (M.mecQuotient hdisj).enabled .bot = ∅ := by
  ext α; simp [EnabledFiniteMDP.mem_enabled_iff]

/-- A non-MEC quotient state `.state s` is terminal in `M.mecQuotient hdisj` iff `s.1` is
terminal in `M`. -/
theorem mecQuotient_isTerminal_state_iff (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions)
    (s : {s : S // ¬ M.inSomeMEC s}) :
    (M.mecQuotient hdisj).IsMDPTerminal (.state s) ↔ M.IsMDPTerminal s.1 := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff, EnabledFiniteMDP.isMDPTerminal_iff]
  constructor
  · intro h; ext a; simp only [Set.mem_empty_iff_false, iff_false]; intro ha
    have hact : MECQuotientAction.act a ∈ (M.mecQuotient hdisj).enabled (.state s) :=
      (M.mecQuotient_enabled_state_iff hdisj s (.act a)).mpr ⟨a, rfl, ha⟩
    rw [h] at hact; exact Set.notMem_empty _ hact
  · intro h; ext α; simp only [Set.mem_empty_iff_false, iff_false, mecQuotient_enabled_state_iff]
    rintro ⟨a, _, ha⟩; rw [h] at ha; exact Set.notMem_empty _ ha

/-- The trap state `.bot` is terminal in `M.mecQuotient hdisj`. -/
theorem mecQuotient_isTerminal_bot (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions) :
    (M.mecQuotient hdisj).IsMDPTerminal .bot := by
  rw [EnabledFiniteMDP.isMDPTerminal_iff]; exact M.mecQuotient_enabled_bot hdisj

/-- No collapsed MEC state `.mec E` is terminal in `M.mecQuotient hdisj`. -/
theorem mecQuotient_not_isTerminal_mec (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions)
    (E : {E : Set (S × A) // M.IsMEC E}) :
    ¬ (M.mecQuotient hdisj).IsMDPTerminal (.mec E) := by
  rw [EnabledFiniteMDP.not_isMDPTerminal_iff_nonempty]
  exact ⟨.tau, (M.mecQuotient_enabled_mec_iff hdisj E .tau).mpr (Or.inl rfl)⟩

/-- For any state `s : S`, `M.mecQuotientProj s` is terminal in `M.mecQuotient hdisj` iff `s` is
terminal in `M`. -/
theorem mecQuotient_isTerminal_proj_iff (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions)
    (s : S) :
    (M.mecQuotient hdisj).IsMDPTerminal (M.mecQuotientProj s) ↔ M.IsMDPTerminal s := by
  by_cases hin : M.inSomeMEC s
  · rcases (M.inSomeMEC_iff).mp hin with ⟨E, hE, hsE⟩
    rw [M.mecQuotientProj_of_mem_ecStates hE (by rwa [ecStates_def])]
    exact iff_of_false (M.mecQuotient_not_isTerminal_mec hdisj ⟨E, hE⟩)
      (hE.isEndComponent.ec_not_isMDPTerminal hsE)
  · rw [M.mecQuotientProj_of_not_inSomeMEC hin, M.mecQuotient_isTerminal_state_iff hdisj ⟨s, hin⟩]

end QuotientDef

/-! ### End-component-freeness of the MEC quotient -/

section ECFree

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

private theorem exists_mem_of_transSet_pos (M : EnabledFiniteMDP S A) {s : S} {a : A} {T : Set S}
    (hpos : 0 < M.transSet s a T) : ∃ t ∈ T, 0 < M.trans s a t := by
  classical
  by_contra hall; push Not at hall
  have hzero : M.transSet s a T = 0 := by
    rw [M.transSet_eq_sum_filter]
    exact Finset.sum_eq_zero fun t ht ↦
      le_antisymm (hall t (Finset.mem_filter.mp ht).2) (M.trans_nonneg s a t)
  linarith

/-- The trap-state MEC quotient `M.mecQuotient hdisj` contains no end components. -/
theorem mecQuotient_hasNoEndComponents (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) :
    (M.mecQuotient hdisj).HasNoEndComponents := by
  let Q := M.mecQuotient hdisj
  rw [EnabledFiniteMDP.hasNoEndComponents_iff]
  intro F hF
  let U : Set (MECQuotientState M) := Prod.fst '' F
  have hnotBot : MECQuotientState.bot ∉ U := fun hbot ↦
    hF.ec_not_isMDPTerminal hbot (M.mecQuotient_isTerminal_bot hdisj)
  have hactOnly : ∀ {q : MECQuotientState M} {α : MECQuotientAction A},
      (q, α) ∈ F → ∃ a : A, α = .act a := by
    intro q α hqF
    cases α with
    | act a => exact ⟨a, rfl⟩
    | tau =>
      exfalso; have hen : MECQuotientAction.tau ∈ Q.enabled q := hF.enabled_of_mem hqF
      cases q with
      | state s =>
        rcases (M.mecQuotient_enabled_state_iff hdisj s .tau).mp hen with ⟨_, hEq, _⟩; cases hEq
      | mec E => exact hnotBot (hF.ec_closed hqF (by simp [mecQuotient_trans_mec_tau]))
      | bot => exact hnotBot ⟨(.bot, .tau), hqF, rfl⟩
  let Ftilde : Set (S × A) :=
    {p : S × A |
      (∃ hs : ¬ M.inSomeMEC p.1, (.state ⟨p.1, hs⟩, .act p.2) ∈ F) ∨
      (∃ E : {E : Set (S × A) // M.IsMEC E},
        (.mec E, .act p.2) ∈ F ∧ p.1 ∈ ecStates E.1 ∧ p.2 ∈ M.enabled p.1) ∨
      (∃ E : {E : Set (S × A) // M.IsMEC E}, .mec E ∈ U ∧ p ∈ E.1)}
  have hstatesFtilde : Prod.fst '' Ftilde = {s : S | M.mecQuotientProj s ∈ U} := by
    ext s; simp only [Set.mem_image, Set.mem_ofPred_eq, Ftilde]
    constructor
    · rintro ⟨⟨s', a⟩, (⟨hs, hmem⟩ | ⟨E, hmem, hsE, _⟩ | ⟨E, hEU, hpE⟩), rfl⟩
      · rw [M.mecQuotientProj_of_not_inSomeMEC hs]; exact ⟨(.state ⟨s', hs⟩, .act a), hmem, rfl⟩
      · rw [M.mecQuotientProj_of_mem_ecStates E.2 hsE]; exact ⟨(.mec E, .act a), hmem, rfl⟩
      · rw [M.mecQuotientProj_of_mem_ecStates E.2 (by rw [ecStates_def]; exact ⟨(s', a), hpE, rfl⟩)]
        exact hEU
    · intro hproj
      by_cases hin : M.inSomeMEC s
      · rcases (M.inSomeMEC_iff).mp hin with ⟨E, hE, hsE⟩
        rw [M.mecQuotientProj_of_mem_ecStates hE (by rwa [ecStates_def])] at hproj
        rcases hsE with ⟨⟨s', a⟩, hpE, rfl⟩
        exact ⟨(s', a), Or.inr (Or.inr ⟨⟨E, hE⟩, hproj, hpE⟩), rfl⟩
      · rw [M.mecQuotientProj_of_not_inSomeMEC hin] at hproj
        rcases hproj with ⟨⟨q, α⟩, hqF, hqEq⟩; dsimp only at hqEq; subst hqEq
        obtain ⟨a, rfl⟩ := hactOnly hqF; exact ⟨(s, a), Or.inl ⟨hin, hqF⟩, rfl⟩
  have hFtilde_ne : Ftilde.Nonempty := by
    obtain ⟨⟨q, α⟩, hqF⟩ := hF.ec_nonempty; have hqU : q ∈ U := ⟨(q, α), hqF, rfl⟩
    cases q with
    | state s =>
      have hs : s.1 ∈ Prod.fst '' Ftilde := by
        rw [hstatesFtilde]; simpa [M.mecQuotientProj_of_not_inSomeMEC s.2] using hqU
      exact Set.image_nonempty.mp ⟨s.1, hs⟩
    | mec E => obtain ⟨p, hpE⟩ :=
      E.2.isEndComponent.ec_nonempty; exact ⟨p, Or.inr (Or.inr ⟨E, hqU, hpE⟩)⟩
    | bot => exact absurd hqU hnotBot
  have hFtilde_en : ∀ p ∈ Ftilde, p.2 ∈ M.enabled p.1 := by
    rintro ⟨s, a⟩ (⟨hs, hmem⟩ | ⟨_, _, _, ha⟩ | ⟨E, _, hpE⟩)
    · rcases (M.mecQuotient_enabled_state_iff hdisj ⟨s, hs⟩ (.act a)).mp
        (hF.enabled_of_mem hmem) with ⟨_, haEq, ha⟩; cases haEq; exact ha
    · exact ha
    · exact E.2.isEndComponent.enabled_of_mem hpE
  have hFtilde_closed : ∀ p ∈ Ftilde, ∀ t : S, 0 < M.trans p.1 p.2 t → t ∈ Prod.fst '' Ftilde := by
    rintro ⟨s, a⟩ (⟨hs, hmem⟩ | ⟨E, hmem, hsE, ha⟩ | ⟨E, hEU, hpE⟩) t ht
    · rw [hstatesFtilde]; apply hF.ec_closed hmem
      rw [mecQuotient_trans_state_act, M.transSet_eq_sum_filter]
      exact lt_of_lt_of_le ht (Finset.single_le_sum (fun u _ ↦ M.trans_nonneg s a u)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))
    · by_cases hpE : (s, a) ∈ E.1
      · have htE := E.2.isEndComponent.ec_closed hpE ht
        rw [hstatesFtilde, Set.mem_ofPred_eq,
          M.mecQuotientProj_of_mem_ecStates E.2 (by rwa [ecStates_def])]
        exact ⟨(.mec E, .act a), hmem, rfl⟩
      · rw [hstatesFtilde]; apply hF.ec_closed hmem
        rw [M.mecQuotient_trans_mec_act_of_mem hdisj E hsE ha hpE, M.transSet_eq_sum_filter]
        exact lt_of_lt_of_le ht (Finset.single_le_sum (fun u _ ↦ M.trans_nonneg s a u)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))
    · have htE := E.2.isEndComponent.ec_closed hpE ht
      rw [hstatesFtilde, Set.mem_ofPred_eq,
        M.mecQuotientProj_of_mem_ecStates E.2 (by rwa [ecStates_def])]; exact hEU
  have hfiber : ∀ {x y : S}, M.mecQuotientProj x ∈ U →
      M.mecQuotientProj x = M.mecQuotientProj y →
      Relation.ReflTransGen (M.ECStepRel Ftilde) x y := by
    intro x y hxU hxy
    cases hpx : M.mecQuotientProj x with
    | state s₀ =>
      rw [(M.mecQuotientProj_eq_state_iff x s₀).mp hpx,
        (M.mecQuotientProj_eq_state_iff y s₀).mp (hxy.symm.trans hpx)]
    | mec E =>
      have hxE : x ∈ Prod.fst '' E.1 := by
        rw [← ecStates_def]; exact (M.mecQuotientProj_eq_mec_iff x E).mp hpx
      have hyE : y ∈ Prod.fst '' E.1 := by
        rw [← ecStates_def]; exact (M.mecQuotientProj_eq_mec_iff y E).mp (hxy.symm.trans hpx)
      have hEU : MECQuotientState.mec E ∈ U := by rwa [← hpx]
      exact Relation.ReflTransGen.mono
        (fun _ _ hr ↦ ECStepRel.ecStepRel_mono (fun p hp ↦ Or.inr (Or.inr ⟨E, hEU, hp⟩)) hr) x y
        (E.2.isEndComponent.stronglyConnected hxE hyE)
    | bot => exact absurd hpx (M.mecQuotientProj_ne_bot x)
  have hstepLift : ∀ {q₁ q₂ : MECQuotientState M}, Q.ECStepRel F q₁ q₂ →
      ∃ x y : S, M.mecQuotientProj x = q₁ ∧ M.mecQuotientProj y = q₂ ∧
        M.ECStepRel Ftilde x y := by
    intro q₁ q₂ hr
    rcases (Q.ecStepRel_iff).mp hr with ⟨α, hqF, hpos⟩; obtain ⟨a, rfl⟩ := hactOnly hqF
    cases q₁ with
    | state s₁ =>
      rw [mecQuotient_trans_state_act] at hpos
      obtain ⟨y, hy, htrans⟩ := M.exists_mem_of_transSet_pos hpos
      exact ⟨s₁.1, y, M.mecQuotientProj_of_not_inSomeMEC s₁.2, hy,
        (M.ecStepRel_iff).mpr ⟨a, Or.inl ⟨s₁.2, hqF⟩, htrans⟩⟩
    | mec E₁ =>
      classical
      have hout : M.IsMECOutgoingAction E₁.1 a := by
        by_contra hnot; rw [M.mecQuotient_trans_mec_act_of_not hdisj E₁ hnot] at hpos; linarith
      rcases hout with ⟨u, huE, ha, houtE⟩
      rw [M.mecQuotient_trans_mec_act_of_mem hdisj E₁ huE ha houtE] at hpos
      obtain ⟨y, hy, htrans⟩ := M.exists_mem_of_transSet_pos hpos
      exact ⟨u, y, M.mecQuotientProj_of_mem_ecStates E₁.2 huE, hy,
        (M.ecStepRel_iff).mpr ⟨a, Or.inr (Or.inl ⟨E₁, hqF, huE, ha⟩), htrans⟩⟩
    | bot => rw [mecQuotient_trans_bot] at hpos; linarith
  have hFtilde_sc : ∀ s ∈ Prod.fst '' Ftilde, ∀ t ∈ Prod.fst '' Ftilde,
      Relation.ReflTransGen (M.ECStepRel Ftilde) s t := by
    intro s hs t ht; rw [hstatesFtilde] at hs ht
    have haux : ∀ {q₁ q₂ : MECQuotientState M},
        Relation.ReflTransGen (Q.ECStepRel F) q₁ q₂ → q₁ ∈ U →
        ∀ x : S, M.mecQuotientProj x = q₁ →
          ∃ y : S, M.mecQuotientProj y = q₂ ∧
            Relation.ReflTransGen (M.ECStepRel Ftilde) x y := by
      intro q₁ q₂ hrt
      induction hrt with
      | refl => intro _ x hx; exact ⟨x, hx, Relation.ReflTransGen.refl⟩
      | @tail qmid q₂ _ hstep ih =>
        intro hq₁U x hx
        obtain ⟨xmid, hxmid, hreach1⟩ := ih hq₁U x hx
        obtain ⟨u, v, hu, hv, huv⟩ := hstepLift hstep
        have hmidU : qmid ∈ U := by
          rcases (Q.ecStepRel_iff).mp hstep with ⟨α, hmidF, _⟩; exact ⟨(qmid, α), hmidF, rfl⟩
        exact ⟨v, hv, (hreach1.trans (hfiber (by rwa [hxmid]) (hxmid.trans hu.symm))).tail huv⟩
    obtain ⟨y, hy, hreach⟩ := haux (hF.stronglyConnected hs ht) hs s rfl
    exact hreach.trans (hfiber (by rwa [hy]) hy)
  have hFtilde : M.IsEndComponent Ftilde :=
    (M.isEndComponent_iff).mpr ⟨hFtilde_ne, hFtilde_en, hFtilde_closed, hFtilde_sc⟩
  by_cases hexMEC : ∃ E : {E : Set (S × A) // M.IsMEC E}, .mec E ∈ U
  · rcases hexMEC with ⟨E, hEU⟩
    have hEq : Ftilde = E.1 := E.2.mec_maximal hFtilde (fun p hp ↦ Or.inr (Or.inr ⟨E, hEU, hp⟩))
    rcases hEU with ⟨⟨q, α⟩, hqF, hqEq⟩; dsimp only at hqEq; subst hqEq
    obtain ⟨a, rfl⟩ := hactOnly hqF
    rcases (M.mecQuotient_enabled_mec_iff hdisj E (.act a)).mp (hF.enabled_of_mem hqF) with
      htau | ⟨_, haEq, u, huE, ha, houtE⟩
    · cases htau
    · cases haEq; exact houtE (hEq ▸ Or.inr (Or.inl ⟨E, hqF, huE, ha⟩))
  · obtain ⟨p, hpF⟩ := hFtilde_ne
    obtain ⟨E', hE', hsub⟩ := M.exists_isMEC_superset hFtilde
    have hpE' : p.1 ∈ ecStates E' := by rw [ecStates_def]; exact ⟨p, hsub hpF, rfl⟩
    have hpU : M.mecQuotientProj p.1 ∈ U := by
      change p.1 ∈ {s : S | M.mecQuotientProj s ∈ U}; rw [← hstatesFtilde]; exact ⟨p, hpF, rfl⟩
    rw [M.mecQuotientProj_of_mem_ecStates hE' hpE'] at hpU
    exact hexMEC ⟨⟨E', hE'⟩, hpU⟩

end ECFree

/-! ### Terminal reachability correspondence -/

section TerminalReachability

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A]

/-- Predicate asserting that `(s, a)` belongs to some maximal end component of `M`. -/
def isInternalMECStep (M : EnabledFiniteMDP S A) (s : S) (a : A) : Prop :=
  ∃ E : {E : Set (S × A) // M.IsMEC E}, s ∈ ecStates E.1 ∧ (s, a) ∈ E.1

/-- Definitional characterization of `EnabledFiniteMDP.isInternalMECStep`. -/
theorem isInternalMECStep_def (M : EnabledFiniteMDP S A) (s : S) (a : A) :
    M.isInternalMECStep s a =
      (∃ E : {E : Set (S × A) // M.IsMEC E}, s ∈ ecStates E.1 ∧ (s, a) ∈ E.1) := by rfl

/-- Characterization of `EnabledFiniteMDP.isInternalMECStep`. -/
theorem isInternalMECStep_iff (M : EnabledFiniteMDP S A) {s : S} {a : A} :
    M.isInternalMECStep s a ↔
      ∃ E : {E : Set (S × A) // M.IsMEC E}, s ∈ ecStates E.1 ∧ (s, a) ∈ E.1 := by exact Iff.rfl

private def compressSteps (M : EnabledFiniteMDP S A) :
    S → List (A × S) → List (MECQuotientAction A × MECQuotientState M)
  | _, [] => []
  | s, (a, t) :: rest => by
      classical
      exact if isInternalMECStep M s a then compressSteps M t rest
      else (.act a, M.mecQuotientProj t) :: compressSteps M t rest

/-- Compression of a finite history `h` in `M` into a finite history in `M.mecQuotient hdisj` by
eliding internal MEC transitions and projecting visited states. -/
def compressHistory (M : EnabledFiniteMDP S A) (h : FiniteHistory S A) :
    FiniteHistory (MECQuotientState M) (MECQuotientAction A) :=
  ⟨M.mecQuotientProj h.head, compressSteps M h.head h.steps⟩

/-- Compressing a singleton history yields the singleton quotient history at the projected
state. -/
@[simp]
theorem compressHistory_singleton (M : EnabledFiniteMDP S A) (s : S) :
    M.compressHistory (FiniteHistory.histSingleton s) =
      FiniteHistory.histSingleton (M.mecQuotientProj s) := by
  ext <;> simp [compressHistory, compressSteps]

/-- Appending an internal MEC transition leaves `compressHistory` unchanged. -/
theorem compressHistory_snoc_of_internal (M : EnabledFiniteMDP S A) (h : FiniteHistory S A)
    {a : A} (t : S) (hin : isInternalMECStep M h.histLast a) :
    compressHistory M (h.histSnoc a t) = compressHistory M h := by
  classical
  cases h with
  | mk s l =>
    simp only [compressHistory, FiniteHistory.histSnoc_def]
    congr 1
    induction l generalizing s with
    | nil =>
      simp only [FiniteHistory.histLast_def, List.getLast?_nil] at hin
      simp [compressSteps, hin]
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
          | some _ => rfl
      rw [hlast] at hin
      simp only [List.cons_append, compressSteps]
      split_ifs <;> simp [ih t' hin]

/-- Appending a non-internal transition appends `(.act a, M.mecQuotientProj t)` to
`compressHistory`. -/
theorem compressHistory_snoc_of_not_internal (M : EnabledFiniteMDP S A) (h : FiniteHistory S A)
    {a : A} (t : S) (hout : ¬ isInternalMECStep M h.histLast a) :
    compressHistory M (h.histSnoc a t) =
      (compressHistory M h).histSnoc (.act a) (M.mecQuotientProj t) := by
  classical
  cases h with
  | mk s l =>
    simp only [compressHistory, FiniteHistory.histSnoc_def]
    congr 1
    induction l generalizing s with
    | nil =>
      simp only [FiniteHistory.histLast_def, List.getLast?_nil] at hout
      simp [compressSteps, hout]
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
          | some _ => rfl
      rw [hlast] at hout
      simp only [List.cons_append, compressSteps]
      split_ifs <;> simp [ih t' hout]

/-- Along any valid path `h` of `M`, the final state of `M.compressHistory h` equals
`M.mecQuotientProj h.histLast`. -/
theorem compressHistory_last_of_isPath (M : EnabledFiniteMDP S A) {h : FiniteHistory S A}
    (hp : M.IsMDPPath h) : (compressHistory M h).histLast = M.mecQuotientProj h.histLast := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s =>
    simp [compressHistory, compressSteps, FiniteHistory.histSingleton_def,
      FiniteHistory.histLast_def]
  | hsnoc h a t ih =>
    rw [EnabledFiniteMDP.isMDPPath_histSnoc_iff] at hp
    by_cases hin : isInternalMECStep M h.histLast a
    · rw [compressHistory_snoc_of_internal M h t hin, ih hp.1, FiniteHistory.histLast_histSnoc]
      rcases hin with ⟨E, _, hmem⟩
      have htE : t ∈ Prod.fst '' E.1 := E.2.isEndComponent.ec_closed hmem hp.2
      have hpE : h.histLast ∈ Prod.fst '' E.1 := ⟨(h.histLast, a), hmem, rfl⟩
      rw [M.mecQuotientProj_of_mem_ecStates E.2 (by rwa [ecStates_def]),
        M.mecQuotientProj_of_mem_ecStates E.2 (by rwa [ecStates_def])]
    · rw [compressHistory_snoc_of_not_internal M h t hin, FiniteHistory.histLast_histSnoc,
        FiniteHistory.histLast_histSnoc]

private theorem compressHistory_take_isPrefix (M : EnabledFiniteMDP S A) (h : FiniteHistory S A)
    (n : ℕ) :
    ∃ rest, (compressHistory M h).steps = (compressHistory M (h.histTake n)).steps ++ rest := by
  induction h using FiniteHistory.induction_snoc with
  | hsingle s => exact ⟨[], by simp [compressHistory, compressSteps]⟩
  | hsnoc h a t ih =>
    by_cases hn : n ≤ h.histLength
    · rw [FiniteHistory.histTake_histSnoc_of_le h a t hn]
      obtain ⟨rest, hrest⟩ := ih
      by_cases hin : isInternalMECStep M h.histLast a
      · rw [compressHistory_snoc_of_internal M h t hin]; exact ⟨rest, hrest⟩
      · rw [compressHistory_snoc_of_not_internal M h t hin, FiniteHistory.steps_histSnoc, hrest,
          List.append_assoc]
        exact ⟨rest ++ [(.act a, M.mecQuotientProj t)], rfl⟩
    · have hge : (h.histSnoc a t).steps.length ≤ n := by
        rw [← FiniteHistory.histLength_def, FiniteHistory.histLength_histSnoc]; omega
      have ht : (h.histSnoc a t).histTake n = h.histSnoc a t :=
        FiniteHistory.ext (FiniteHistory.head_histTake _ _)
          (by rw [FiniteHistory.steps_histTake, List.take_of_length_le hge])
      rw [ht]; exact ⟨[], by simp⟩

/-- Predicate asserting that `h` is a minimal valid path from `M.init` whose compression equals
`hQ` (an entry history for `hQ`). -/
def IsEntryHist (M : EnabledFiniteMDP S A)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (h : FiniteHistory S A) : Prop :=
  M.IsMDPPath h ∧ h.head = M.init ∧ compressHistory M h = hQ ∧
    (h.steps = [] ∨ ∃ pref a t, h = pref.histSnoc a t ∧ compressHistory M pref ≠ hQ)

/-- Characterization of `EnabledFiniteMDP.IsEntryHist`. -/
theorem isEntryHist_iff (M : EnabledFiniteMDP S A)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (h : FiniteHistory S A) :
    M.IsEntryHist hQ h ↔
      M.IsMDPPath h ∧ h.head = M.init ∧ compressHistory M h = hQ ∧
        (h.steps = [] ∨ ∃ pref a t, h = pref.histSnoc a t ∧ compressHistory M pref ≠ hQ) := by
  exact Iff.rfl

/-- Total probability mass of all entry histories in `M` compressing to `hQ` under `σ`. -/
noncomputable def entryProb (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A)) : ℝ≥0∞ :=
  ∑' h : {h : FiniteHistory S A // IsEntryHist M hQ h}, ENNReal.ofReal (M.pathProb σ h.1)

/-- Definitional characterization of `EnabledFiniteMDP.entryProb`. -/
theorem entryProb_def (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A)) :
    M.entryProb σ hQ =
      ∑' h : {h : FiniteHistory S A // IsEntryHist M hQ h}, ENNReal.ofReal (M.pathProb σ h.1) := by
  rfl

/-- If `τ` matches `entryProb M σ` on all non-bot quotient histories from `init`, then `τ` and `σ`
assign identical probabilities to eventually reaching each terminal state. -/
theorem eventProbInit_eventually_terminal_eq_of_entryProb_eq
    (M : EnabledFiniteMDP S A) (hdisj : M.PairwiseDisjointActions)
    (σ : MDPScheduler M) (τ : MDPScheduler (M.mecQuotient hdisj))
    (hbridge : ∀ hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A),
      hQ.head = (M.mecQuotient hdisj).init → hQ.histLast ≠ .bot →
      ENNReal.ofReal ((M.mecQuotient hdisj).pathProb τ hQ) = entryProb M σ hQ) :
    ∀ t : S, M.IsMDPTerminal t →
      (M.mecQuotient hdisj).eventProbInit τ (eventuallyEvent {M.mecQuotientProj t}) =
        M.eventProbInit σ (eventuallyEvent {t}) := by
  intro t ht
  let Q := M.mecQuotient hdisj
  have htQ : Q.IsMDPTerminal (M.mecQuotientProj t) :=
    (M.mecQuotient_isTerminal_proj_iff hdisj t).mpr ht
  rw [EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.mdpEventProb_def,
    ← Q.expectedFreqState_eq_pathMeasure_eventually_of_isTerminal τ htQ,
    Q.expectedFreqState_eq_tsum_pathProb τ (M.mecQuotientProj t),
    EnabledFiniteMDP.eventProbInit_def, EnabledFiniteMDP.mdpEventProb_def,
    ← M.expectedFreqState_eq_pathMeasure_eventually_of_isTerminal σ ht,
    M.expectedFreqState_eq_tsum_pathProb σ t]
  congr 1
  have hsupp : Function.support
      (fun h : {h : FiniteHistory S A // h.head = M.init ∧ h.histLast = t} ↦
        ENNReal.ofReal (M.pathProb σ h.1)) ⊆
      {h : {h : FiniteHistory S A // h.head = M.init ∧ h.histLast = t} | M.IsMDPPath h.1} := by
    intro h hh
    rw [Function.mem_support] at hh
    rw [Set.mem_ofPred_eq]
    by_contra hnot
    have hle : M.pathProb σ h.1 ≤ 0 := by
      by_contra hlt
      have hsp := (M.pathProb_pos_iff_isSchedPath σ h.1).mp (not_le.mp hlt)
      exact hnot (σ.isMDPPath_of_isSchedPath hsp)
    exact hh (by rw [le_antisymm hle (M.pathProb_nonneg σ h.1), ENNReal.ofReal_zero])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let HPath := {h : FiniteHistory S A // M.IsMDPPath h ∧ h.head = M.init ∧ h.histLast = t}
  let HQ := {hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A) //
    hQ.head = Q.init ∧ hQ.histLast = M.mecQuotientProj t}
  let eSub : (↑{h : {h : FiniteHistory S A // h.head = M.init ∧
    h.histLast = t} | M.IsMDPPath h.1}) ≃
      HPath :=
    { toFun := fun h ↦ ⟨h.1.1, h.2, h.1.2.1, h.1.2.2⟩
      invFun := fun h ↦ ⟨⟨h.1, h.2.2.1, h.2.2.2⟩, h.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  trans (∑' h : HPath, ENNReal.ofReal (M.pathProb σ h.1))
  swap
  · exact (Equiv.tsum_eq eSub (fun h : HPath ↦ ENNReal.ofReal (M.pathProb σ h.1))).symm
  have hEntryOfPath : ∀ h : HPath, IsEntryHist M (compressHistory M h.1) h.1 := by
    intro ⟨h, hp, hhead, hlast⟩
    refine ⟨hp, hhead, rfl, ?_⟩
    cases h using FiniteHistory.induction_snoc with
    | hsingle s => exact Or.inl (FiniteHistory.steps_histSingleton s)
    | hsnoc pref a t' _ =>
      right
      simp only [FiniteHistory.histLast_histSnoc] at hlast
      subst hlast
      have hout : ¬ isInternalMECStep M pref.histLast a := by
        rintro ⟨E, _, hmem⟩
        rw [EnabledFiniteMDP.isMDPPath_histSnoc_iff] at hp
        exact E.2.isEndComponent.ec_not_isMDPTerminal
          (E.2.isEndComponent.ec_closed hmem hp.2) ht
      refine ⟨pref, a, t', rfl, fun hEq ↦ ?_⟩
      rw [compressHistory_snoc_of_not_internal M pref t' hout] at hEq
      have hlen := congrArg FiniteHistory.histLength hEq
      simp at hlen
  let e : HPath ≃ Σ hQ : HQ, {h : FiniteHistory S A // IsEntryHist M hQ.1 h} :=
    { toFun := fun h ↦
        ⟨⟨compressHistory M h.1,
            by change M.mecQuotientProj h.1.head = M.mecQuotientProj M.init; rw [h.2.2.1],
            by rw [compressHistory_last_of_isPath M h.2.1, h.2.2.2]⟩,
          ⟨h.1, hEntryOfPath h⟩⟩
      invFun := fun p ↦
        ⟨p.2.1, p.2.2.1, p.2.2.2.1, by
          have hproj : M.mecQuotientProj p.2.1.histLast = M.mecQuotientProj t :=
            ((compressHistory_last_of_isPath M p.2.2.1).symm.trans
              (congrArg FiniteHistory.histLast p.2.2.2.2.1)).trans p.1.2.2
          exact (M.mecQuotientProj_eq_state_iff p.2.1.histLast
            ⟨t, M.not_inSomeMEC_of_isTerminal ht⟩).mp
            (hproj.trans (M.mecQuotientProj_of_not_inSomeMEC (M.not_inSomeMEC_of_isTerminal ht)))⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := by
        rintro ⟨⟨hQ, hheadQ, hlastQ⟩, ⟨h, hp, hhead, hcomp, hent⟩⟩
        have hsub : (⟨compressHistory M h,
            by change M.mecQuotientProj h.head = M.mecQuotientProj M.init; rw [hhead],
            by rw [compressHistory_last_of_isPath M hp]
               exact ((compressHistory_last_of_isPath M hp).symm.trans
                 (congrArg FiniteHistory.histLast hcomp)).trans hlastQ⟩ : HQ) =
            ⟨hQ, hheadQ, hlastQ⟩ := Subtype.ext hcomp
        refine Sigma.ext hsub ?_
        have hP : ∀ (x : HQ) (hx : x.1 = hQ),
            (⟨h, hp, hhead, hx ▸ hcomp, hx ▸ hent⟩ :
              {h' : FiniteHistory S A // IsEntryHist M x.1 h'}) ≍
            (⟨h, hp, hhead, hcomp, hent⟩ :
              {h' : FiniteHistory S A // IsEntryHist M hQ h'}) := by
          rintro ⟨x, x1, x2⟩ rfl
          exact HEq.rfl
        exact hP _ hcomp }
  trans (∑' p : Σ hQ : HQ, {h : FiniteHistory S A // IsEntryHist M hQ.1 h},
      ENNReal.ofReal (M.pathProb σ p.2.1))
  swap
  · exact Equiv.tsum_eq e.symm (fun h : HPath ↦ ENNReal.ofReal (M.pathProb σ h.1))
  rw [tsum_sigma']
  refine tsum_congr fun hQ ↦ ?_
  have hneBot : hQ.1.histLast ≠ .bot := by rw [hQ.2.2]; exact M.mecQuotientProj_ne_bot t
  rw [hbridge hQ.1 hQ.2.1 hneBot, entryProb]

/-- Predicate asserting that `h` is a valid path from `M.init` whose compression equals `hQ` and
whose final state lies in maximal end component `E`. -/
def InMECWith (M : EnabledFiniteMDP S A)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (E : {E : Set (S × A) // M.IsMEC E}) (h : FiniteHistory S A) : Prop :=
  M.IsMDPPath h ∧ h.head = M.init ∧ compressHistory M h = hQ ∧ h.histLast ∈ ecStates E.1

/-- Characterization of `EnabledFiniteMDP.InMECWith`. -/
theorem inMECWith_iff (M : EnabledFiniteMDP S A)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (E : {E : Set (S × A) // M.IsMEC E}) (h : FiniteHistory S A) :
    M.InMECWith hQ E h ↔
      M.IsMDPPath h ∧ h.head = M.init ∧ compressHistory M h = hQ ∧ h.histLast ∈ ecStates E.1 := by
  exact Iff.rfl

private theorem isEntryHist_prefix_free (M : EnabledFiniteMDP S A)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    {h₁ h₂ : FiniteHistory S A}
    (h₁Ent : IsEntryHist M hQ h₁) (h₂Ent : IsEntryHist M hQ h₂)
    (hpref : ∃ rest, h₂.steps = h₁.steps ++ rest) : h₁ = h₂ := by
  rcases h₁Ent with ⟨_, hh1, hc1, _⟩
  rcases h₂Ent with ⟨_, hh2, hc2, hent2⟩
  rcases hpref with ⟨rest, hsteps⟩
  rcases hent2 with hnil | ⟨pref, a, t, rfl, hne⟩
  · have hlen1 : h₁.steps.length = 0 := by
      have hlen := congrArg List.length hsteps
      rw [hnil, List.length_nil, List.length_append] at hlen
      omega
    exact FiniteHistory.ext (hh1.trans hh2.symm) (by rw [List.length_eq_zero_iff.mp hlen1, hnil])
  · by_cases hlenEq : h₁.steps.length = (pref.histSnoc a t).steps.length
    · have hnil : rest = [] := by
        have hlen := congrArg List.length hsteps
        rw [List.length_append, hlenEq] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      rw [hnil, List.append_nil] at hsteps
      exact FiniteHistory.ext (hh1.trans hh2.symm) hsteps.symm
    · have hle : h₁.steps.length ≤ pref.steps.length := by
        rw [FiniteHistory.steps_histSnoc] at hsteps
        have hlen := congrArg List.length hsteps
        rw [FiniteHistory.steps_histSnoc] at hlenEq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen hlenEq
        omega
      have hpHead : h₁.head = pref.head := by
        rw [FiniteHistory.head_histSnoc] at hh2
        exact hh1.trans hh2.symm
      have htake : h₁ = pref.histTake h₁.steps.length := by
        have h12 : (pref.histSnoc a t).histTake h₁.steps.length = h₁ := by
          refine FiniteHistory.ext (by rw [FiniteHistory.head_histTake, hh2, hh1]) ?_
          rw [FiniteHistory.steps_histTake, hsteps, List.take_left]
        have h12s := congrArg FiniteHistory.steps h12
        rw [FiniteHistory.histTake_histSnoc_of_le pref a t
            (by rw [FiniteHistory.histLength_def]; exact hle),
          FiniteHistory.steps_histTake] at h12s
        have hhead1 : h₁.head = (pref.histTake h₁.steps.length).head := by
          rw [FiniteHistory.head_histTake, hpHead]
        refine FiniteHistory.ext hhead1 ?_
        rw [FiniteHistory.steps_histTake]
        exact h12s.symm
      have hprefSub := compressHistory_take_isPrefix M pref h₁.steps.length
      rw [← htake, hc1] at hprefSub
      obtain ⟨r2, hr2⟩ := hprefSub
      have hsnocSub : ∃ r3, (compressHistory M (pref.histSnoc a t)).steps =
          hQ.steps ++ (r2 ++ r3) := by
        by_cases hin : isInternalMECStep M pref.histLast a
        · rw [compressHistory_snoc_of_internal M pref t hin]; exact ⟨[], by simp [hr2]⟩
        · rw [compressHistory_snoc_of_not_internal M pref t hin, FiniteHistory.steps_histSnoc, hr2,
            List.append_assoc]
          exact ⟨[(.act a, M.mecQuotientProj t)], rfl⟩
      rw [hc2] at hsnocSub
      obtain ⟨r3, hr3⟩ := hsnocSub
      have hlenQ := congrArg List.length hr3
      simp only [List.length_append] at hlenQ
      have hr2nil : r2 = [] := List.length_eq_zero_iff.mp (by omega)
      exfalso
      apply hne
      have hheadComp : (compressHistory M pref).head = hQ.head := by
        rw [← hc1]
        change M.mecQuotientProj pref.head = M.mecQuotientProj h₁.head
        rw [hpHead]
      refine FiniteHistory.ext hheadComp ?_
      rw [hr2, hr2nil, List.append_nil]

/-- The entry probability `M.entryProb σ hQ` is bounded above by `1`. -/
theorem entryProb_le_one (M : EnabledFiniteMDP S A) (σ : MDPScheduler M)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A)) :
    entryProb M σ hQ ≤ 1 := by
  let V : Set (ℕ → FiniteHistory S A) :=
    {ω | ∀ n m : ℕ, n ≤ m → (ω m).histLength = m → ω n = (ω m).histTake n}
  have hVm : MeasurableSet V := by
    have hEq : V = ⋂ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n ≤ m),
        (fun ω : ℕ → FiniteHistory S A ↦ (ω n, ω m)) ⁻¹'
          {p : FiniteHistory S A × FiniteHistory S A |
            p.2.histLength = m → p.1 = p.2.histTake n} := by
      ext ω; simp [V]
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      ((measurable_pi_apply n).prodMk (measurable_pi_apply m)) MeasurableSet.of_discrete
  have hVae : ∀ᵐ ω ∂(M.mdpPathMeasure σ M.init), ω ∈ V := by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ M.init] with ω ⟨h0, hstep⟩ n m hnm hlen
    have haux : ∀ k : ℕ, (ω k).histLength = k → ∀ j ≤ k, ω j = (ω k).histTake j := by
      intro k
      induction k with
      | zero =>
        intro _ j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        rw [FiniteHistory.histTake_zero, h0, FiniteHistory.head_histSingleton]
      | succ k ih =>
        intro hk j hj
        have hle_k : ∀ r : ℕ, (ω r).histLength ≤ r := by
          intro r; induction r with
          | zero => rw [h0, FiniteHistory.histLength_histSingleton]
          | succ r ihr =>
            rcases hstep r with ⟨_, heq⟩ | ⟨_, _, _, heq, _⟩
            · rw [heq]; omega
            · rw [heq, FiniteHistory.histLength_histSnoc]; omega
        rcases hstep k with ⟨_, heq⟩ | ⟨a, t, _, heq, _⟩
        · have := hle_k k; rw [heq] at hk; omega
        · have hk' : (ω k).histLength = k := by
            rw [heq, FiniteHistory.histLength_histSnoc] at hk; omega
          rcases Nat.eq_or_lt_of_le hj with rfl | hlt
          · conv_rhs => arg 2; rw [← hk]
            exact (FiniteHistory.histTake_histLength (ω (k + 1))).symm
          · rw [heq, FiniteHistory.histTake_histSnoc_of_le _ _ _ (by omega)]
            exact ih hk' j (Nat.lt_succ_iff.mp hlt)
    exact haux m hlen n hnm
  have hdisjCyl :
      Pairwise (Function.onFun Disjoint fun h : {h : FiniteHistory S A // IsEntryHist M hQ h} ↦
        mdpCylinderEvent h.1 ∩ V) := by
    intro h₁ h₂ hne
    change Disjoint (mdpCylinderEvent h₁.1 ∩ V) (mdpCylinderEvent h₂.1 ∩ V)
    rw [Set.disjoint_left]
    rintro ω ⟨hω1, hV⟩ ⟨hω2, _⟩
    rw [mem_mdpCylinderEvent_iff] at hω1 hω2
    have hpref_of_le : ∀ (x y : FiniteHistory S A),
        x.histLength ≤ y.histLength → ω x.histLength = x → ω y.histLength = y →
        ∃ rest, y.steps = x.steps ++ rest := by
      intro x y hle hx hy
      have hyLen : (ω y.histLength).histLength = y.histLength := by rw [hy]
      have htake : x = y.histTake x.histLength := by
        calc
          x = ω x.histLength := hx.symm
          _ = (ω y.histLength).histTake x.histLength := hV x.histLength y.histLength hle hyLen
          _ = y.histTake x.histLength := by rw [hy]
      have hstepsX : x.steps = y.steps.take x.histLength := by
        have hs := congrArg FiniteHistory.steps htake
        rwa [FiniteHistory.steps_histTake] at hs
      refine ⟨y.steps.drop x.histLength, ?_⟩
      rw [hstepsX, List.take_append_drop]
    have hEq : h₁.1 = h₂.1 := by
      rcases le_total h₁.1.histLength h₂.1.histLength with hle | hle
      · exact isEntryHist_prefix_free M hQ h₁.2 h₂.2 (hpref_of_le h₁.1 h₂.1 hle hω1 hω2)
      · exact (isEntryHist_prefix_free M hQ h₂.2 h₁.2 (hpref_of_le h₂.1 h₁.1 hle hω2 hω1)).symm
    exact hne (Subtype.ext hEq)
  have hterm : ∀ h : {h : FiniteHistory S A // IsEntryHist M hQ h},
      ENNReal.ofReal (M.pathProb σ h.1) =
        M.mdpPathMeasure σ M.init (mdpCylinderEvent h.1 ∩ V) := by
    intro h
    have hae :
        (mdpCylinderEvent h.1 ∩ V : Set _) =ᵐ[M.mdpPathMeasure σ M.init] mdpCylinderEvent h.1 := by
      filter_upwards [hVae] with ω hVω
      exact ⟨And.left, fun hc ↦ ⟨hc, hVω⟩⟩
    rw [measure_congr hae, ← h.2.2.1, M.mdpPathMeasure_mdpCylinderEvent σ h.1]
  simp_rw [entryProb, hterm]
  rw [← measure_iUnion hdisjCyl (fun h ↦ (measurableSet_mdpCylinderEvent h.1).inter hVm)]
  exact prob_le_one

/-- For a quotient history ending at `.mec E`, the total outgoing exit probability mass across all
in-MEC histories compressing to `hQ` is at most `M.entryProb σ hQ`. -/
theorem entryProb_inMEC_le (M : EnabledFiniteMDP S A)
    (hdisj : M.PairwiseDisjointActions) (σ : MDPScheduler M)
    (hQ : FiniteHistory (MECQuotientState M) (MECQuotientAction A))
    (E : {E : Set (S × A) // M.IsMEC E}) (hlastQ : hQ.histLast = .mec E)
    [DecidablePred (fun a ↦ M.IsMECOutgoingAction E.1 a)] :
    (∑' h : {h : FiniteHistory S A // InMECWith M hQ E h},
      ENNReal.ofReal (M.pathProb σ h.1) *
        ∑ a ∈ Finset.univ.filter (fun a ↦ M.IsMECOutgoingAction E.1 a), σ.choose h.1 a) ≤
    entryProb M σ hQ := by
  let H_in := {h : FiniteHistory S A // InMECWith M hQ E h}
  let H_ent := {h : FiniteHistory S A // IsEntryHist M hQ h}
  have hfirst : ∀ h : FiniteHistory S A, InMECWith M hQ E h →
      ∃! h₀ : H_ent, ∃ l : List (A × S),
        h = ⟨h₀.1.head, h₀.1.steps ++ l⟩ ∧
        (∀ i ≤ l.length, InMECWith M hQ E ⟨h₀.1.head, h₀.1.steps ++ l.take i⟩) := by
    intro h ⟨hp, hhead, hcomp, hlast⟩
    have hex : ∃ (h₀ : H_ent) (l : List (A × S)),
        h = ⟨h₀.1.head, h₀.1.steps ++ l⟩ ∧
        (∀ i ≤ l.length, InMECWith M hQ E ⟨h₀.1.head, h₀.1.steps ++ l.take i⟩) := by
      induction h using FiniteHistory.induction_snoc with
      | hsingle s =>
        have hEq0 : (⟨(FiniteHistory.histSingleton s : FiniteHistory S A).head,
            (FiniteHistory.histSingleton s : FiniteHistory S A).steps ++ []⟩ :
            FiniteHistory S A) = FiniteHistory.histSingleton s := by
          ext <;> simp [FiniteHistory.histSingleton_def]
        refine ⟨⟨FiniteHistory.histSingleton s, hp, hhead, hcomp,
          Or.inl (FiniteHistory.steps_histSingleton s)⟩, [], hEq0.symm, ?_⟩
        intro i hi
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
        rw [List.take_zero, hEq0]
        exact ⟨hp, hhead, hcomp, hlast⟩
      | hsnoc pref a t ih =>
        rw [EnabledFiniteMDP.isMDPPath_histSnoc_iff] at hp
        by_cases hcompPref : compressHistory M pref = hQ
        · have hlastPref : pref.histLast ∈ ecStates E.1 := by
            have hproj : M.mecQuotientProj pref.histLast = .mec E := by
              rw [← compressHistory_last_of_isPath M hp.1, hcompPref, hlastQ]
            exact (M.mecQuotientProj_eq_mec_iff pref.histLast E).mp hproj
          obtain ⟨h₀, l, hprefEq, hprefInv⟩ := ih hp.1 (by simpa using hhead) hcompPref hlastPref
          refine ⟨h₀, l ++ [(a, t)], ?_, ?_⟩
          · rw [FiniteHistory.histSnoc_def, hprefEq, List.append_assoc]
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            rcases Nat.eq_or_lt_of_le hi with rfl | hlt
            · have hEq : (⟨h₀.1.head, h₀.1.steps ++ (l ++ [(a, t)]).take (l.length + 1)⟩ :
                  FiniteHistory S A) = pref.histSnoc a t := by
                rw [List.take_of_length_le (by simp), ← List.append_assoc]
                refine FiniteHistory.ext (by simp [hprefEq]) ?_
                rw [FiniteHistory.steps_histSnoc, hprefEq]
              rw [hEq]
              exact ⟨(M.isMDPPath_histSnoc_iff pref a t).mpr hp, hhead, hcomp, hlast⟩
            · have hile : i ≤ l.length := Nat.lt_succ_iff.mp hlt
              rw [List.take_append_of_le_length hile]
              exact hprefInv i hile
        · have hEq0 : pref.histSnoc a t =
              ⟨(pref.histSnoc a t).head, (pref.histSnoc a t).steps ++ []⟩ := by
            ext <;> simp
          refine ⟨⟨pref.histSnoc a t, (M.isMDPPath_histSnoc_iff pref a t).mpr hp, hhead, hcomp,
            Or.inr ⟨pref, a, t, rfl, hcompPref⟩⟩, [], hEq0, ?_⟩
          intro i hi
          obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
          rw [List.take_zero, ← hEq0]
          exact ⟨(M.isMDPPath_histSnoc_iff pref a t).mpr hp, hhead, hcomp, hlast⟩
    rcases hex with ⟨h₀, l, hEq, hInv⟩
    refine ⟨h₀, ⟨l, hEq, hInv⟩, ?_⟩
    rintro h₁ ⟨l₁, hEq₁, hInv₁⟩
    have huniq : ∀ (x y : H_ent) (lx ly : List (A × S)),
        (⟨x.1.head, x.1.steps ++ lx⟩ : FiniteHistory S A) = ⟨y.1.head, y.1.steps ++ ly⟩ →
        (∀ i ≤ ly.length, InMECWith M hQ E ⟨y.1.head, y.1.steps ++ ly.take i⟩) →
        y.1.steps.length ≤ x.1.steps.length →
        x = y := by
      intro x y lx ly hxy hyInv hyx
      rcases x.2.2.2.2 with hnil | ⟨pref, a, t, hsnoc, hne⟩
      · have hyl : y.1.steps.length = 0 := by rw [hnil, List.length_nil] at hyx; omega
        exact Subtype.ext (FiniteHistory.ext (x.2.2.1.trans y.2.2.1.symm)
          (hnil.trans (List.length_eq_zero_iff.mp hyl).symm))
      · by_cases hlt : y.1.steps.length < x.1.steps.length
        · have hlePref : y.1.steps.length ≤ pref.steps.length := by
            rw [hsnoc, FiniteHistory.steps_histSnoc, List.length_append,
              List.length_singleton] at hlt
            omega
          let d := pref.steps.length - y.1.steps.length
          have hlenSteps : x.1.steps.length + lx.length = y.1.steps.length + ly.length := by
            have := congrArg (fun z : FiniteHistory S A ↦ z.steps.length) hxy
            simpa using this
          have hprefLt : pref.steps.length < x.1.steps.length := by
            rw [hsnoc, FiniteHistory.steps_histSnoc, List.length_append,
              List.length_singleton]; omega
          have hdLe : d ≤ ly.length := by omega
          have hyInvD := hyInv d hdLe
          have hprefEq : pref = ⟨y.1.head, y.1.steps ++ ly.take d⟩ := by
            have hstepsXY : x.1.steps ++ lx = y.1.steps ++ ly :=
              congrArg FiniteHistory.steps hxy
            have htakeXY := congrArg (List.take pref.steps.length) hstepsXY
            have hleft : (x.1.steps ++ lx).take pref.steps.length = pref.steps := by
              rw [hsnoc, FiniteHistory.steps_histSnoc, List.append_assoc,
                List.take_append_of_le_length le_rfl, List.take_length]
            have hright : (y.1.steps ++ ly).take pref.steps.length =
                y.1.steps ++ ly.take d := by
              rw [List.take_append, List.take_of_length_le hlePref]
            have hpHead : pref.head = y.1.head := by
              have hhx := x.2.2.1
              rw [hsnoc, FiniteHistory.head_histSnoc] at hhx
              exact hhx.trans y.2.2.1.symm
            exact FiniteHistory.ext hpHead (hleft.symm.trans (htakeXY.trans hright))
          rw [← hprefEq] at hyInvD
          exact absurd hyInvD.2.2.1 hne
        · have hEqLen : y.1.steps.length = x.1.steps.length := by omega
          have hstepsXY := congrArg (List.take x.1.steps.length) (congrArg FiniteHistory.steps hxy)
          rw [List.take_left, ← hEqLen, List.take_left] at hstepsXY
          exact Subtype.ext (FiniteHistory.ext (x.2.2.1.trans y.2.2.1.symm) hstepsXY)
    rcases le_total h₁.1.steps.length h₀.1.steps.length with hle | hle
    · exact (huniq h₀ h₁ l l₁ (hEq.symm.trans hEq₁) hInv₁ hle).symm
    · exact huniq h₁ h₀ l₁ l (hEq₁.symm.trans hEq) hInv hle
  let OutA : Finset A := Finset.univ.filter (fun a ↦ M.IsMECOutgoingAction E.1 a)
  have houtNotInt : ∀ (h : H_in) (a : A), a ∈ OutA → ¬ isInternalMECStep M h.1.histLast a := by
    intro h a ha ⟨E', _, hmemE'⟩
    rcases (Finset.mem_filter.mp ha).2 with ⟨u, _, haEn, houtE⟩
    have hlastEn : a ∈ M.enabled h.1.histLast := E'.2.isEndComponent.enabled_of_mem hmemE'
    have huEq : u = h.1.histLast := IsMECOutgoingAction.unique_state hdisj haEn hlastEn
    subst huEq
    have hEE' : E.1 = E'.1 := E.2.eq_of_state_mem E'.2
      (by rw [← ecStates_def]; exact h.2.2.2.2) ⟨(h.1.histLast, a), hmemE', rfl⟩
    exact houtE (hEE' ▸ hmemE')
  let V : Set (ℕ → FiniteHistory S A) :=
    {ω | ∀ n m : ℕ, n ≤ m → (ω m).histLength = m → ω n = (ω m).histTake n}
  have hVm : MeasurableSet V := by
    have hEq : V = ⋂ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n ≤ m),
        (fun ω : ℕ → FiniteHistory S A ↦ (ω n, ω m)) ⁻¹'
          {p : FiniteHistory S A × FiniteHistory S A |
            p.2.histLength = m → p.1 = p.2.histTake n} := by
      ext ω; simp [V]
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      ((measurable_pi_apply n).prodMk (measurable_pi_apply m)) MeasurableSet.of_discrete
  have hVae : ∀ᵐ ω ∂(M.mdpPathMeasure σ M.init), ω ∈ V := by
    filter_upwards [M.pathMeasure_ae_prefix_chain σ M.init] with ω ⟨h0, hstep⟩ n m hnm hlen
    have haux : ∀ k : ℕ, (ω k).histLength = k → ∀ j ≤ k, ω j = (ω k).histTake j := by
      intro k
      induction k with
      | zero =>
        intro _ j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        rw [FiniteHistory.histTake_zero, h0, FiniteHistory.head_histSingleton]
      | succ k ih =>
        intro hk j hj
        have hle_k : ∀ r : ℕ, (ω r).histLength ≤ r := by
          intro r; induction r with
          | zero => rw [h0, FiniteHistory.histLength_histSingleton]
          | succ r ihr =>
            rcases hstep r with ⟨_, heq⟩ | ⟨_, _, _, heq, _⟩
            · rw [heq]; omega
            · rw [heq, FiniteHistory.histLength_histSnoc]; omega
        rcases hstep k with ⟨_, heq⟩ | ⟨a, t, _, heq, _⟩
        · have := hle_k k; rw [heq] at hk; omega
        · have hk' : (ω k).histLength = k := by
            rw [heq, FiniteHistory.histLength_histSnoc] at hk; omega
          rcases Nat.eq_or_lt_of_le hj with rfl | hlt
          · conv_rhs => arg 2; rw [← hk]
            exact (FiniteHistory.histTake_histLength (ω (k + 1))).symm
          · rw [heq, FiniteHistory.histTake_histSnoc_of_le _ _ _ (by omega)]
            exact ih hk' j (Nat.lt_succ_iff.mp hlt)
    exact haux m hlen n hnm
  let rootOf (h : H_in) : H_ent := Classical.choose (hfirst h.1 h.2)
  have hrootSpec (h : H_in) : ∃ l : List (A × S),
      h.1 = ⟨(rootOf h).1.head, (rootOf h).1.steps ++ l⟩ ∧
      (∀ i ≤ l.length, InMECWith M hQ E ⟨(rootOf h).1.head, (rootOf h).1.steps ++ l.take i⟩) :=
    (Classical.choose_spec (hfirst h.1 h.2)).1
  have hnoPref : ∀ (h₁ h₂ : H_in) (a₁ a₂ : A) (t₁ t₂ : S),
      a₁ ∈ OutA → a₂ ∈ OutA →
      (∃ rest, (h₂.1.histSnoc a₂ t₂).steps = (h₁.1.histSnoc a₁ t₁).steps ++ rest) →
      h₁ = h₂ ∧ a₁ = a₂ ∧ t₁ = t₂ := by
    intro h₁ h₂ a₁ a₂ t₁ t₂ ha₁ ha₂ ⟨rest, hsteps⟩
    cases rest with
    | nil =>
      rw [List.append_nil] at hsteps
      have hheadEq : (h₁.1.histSnoc a₁ t₁).head = (h₂.1.histSnoc a₂ t₂).head := by
        simp [h₁.2.2.1, h₂.2.2.1]
      have hEq := FiniteHistory.histSnoc_inj.mp (FiniteHistory.ext hheadEq hsteps.symm)
      exact ⟨Subtype.ext hEq.1, hEq.2.1, hEq.2.2⟩
    | cons p rest' =>
      exfalso
      have hle : (h₁.1.histSnoc a₁ t₁).steps.length ≤ h₂.1.steps.length := by
        have hlen := congrArg List.length hsteps
        simp only [FiniteHistory.steps_histSnoc, List.length_append, List.length_cons,
          List.length_nil] at hlen ⊢
        omega
      have htake : h₁.1.histSnoc a₁ t₁ = h₂.1.histTake (h₁.1.histSnoc a₁ t₁).steps.length := by
        have hheadEq : (h₁.1.histSnoc a₁ t₁).head =
          (h₂.1.histTake (h₁.1.histSnoc a₁ t₁).steps.length).head := by
          rw [FiniteHistory.head_histTake, FiniteHistory.head_histSnoc, h₁.2.2.1, h₂.2.2.1]
        refine FiniteHistory.ext hheadEq ?_
        rw [FiniteHistory.steps_histTake]
        have h12 : (h₂.1.histSnoc a₂ t₂).histTake (h₁.1.histSnoc a₁ t₁).steps.length =
          h₁.1.histSnoc a₁ t₁ := by
          refine FiniteHistory.ext (by rw [FiniteHistory.head_histTake, FiniteHistory.head_histSnoc,
            FiniteHistory.head_histSnoc, h₂.2.2.1, h₁.2.2.1]) ?_
          rw [FiniteHistory.steps_histTake, hsteps, List.take_left]
        have h12s := congrArg FiniteHistory.steps h12
        rw [FiniteHistory.histTake_histSnoc_of_le h₂.1 a₂ t₂
            (by rw [FiniteHistory.histLength_def]; exact hle),
          FiniteHistory.steps_histTake] at h12s
        exact h12s.symm
      have hprefSub := compressHistory_take_isPrefix M h₂.1 (h₁.1.histSnoc a₁ t₁).steps.length
      rw [← htake, compressHistory_snoc_of_not_internal M h₁.1 t₁ (houtNotInt h₁ a₁ ha₁),
        h₁.2.2.2.1, h₂.2.2.2.1, FiniteHistory.steps_histSnoc] at hprefSub
      obtain ⟨r2, hr2⟩ := hprefSub
      have hlen := congrArg List.length hr2
      simp only [List.length_append, List.length_singleton] at hlen
      omega
  let ExitTriple := Σ h : H_in, Σ _ : {a : A // a ∈ OutA}, S
  have hdisjExit : Pairwise (Function.onFun Disjoint fun x : ExitTriple ↦
      mdpCylinderEvent (x.1.1.histSnoc x.2.1.1 x.2.2) ∩ V) := by
    rintro ⟨h₁, ⟨a₁, ha₁⟩, t₁⟩ ⟨h₂, ⟨a₂, ha₂⟩, t₂⟩ hne
    change Disjoint (mdpCylinderEvent (h₁.1.histSnoc a₁ t₁) ∩ V)
      (mdpCylinderEvent (h₂.1.histSnoc a₂ t₂) ∩ V)
    rw [Set.disjoint_left]
    rintro ω ⟨hω1, hV⟩ ⟨hω2, _⟩
    rw [mem_mdpCylinderEvent_iff] at hω1 hω2
    have hpref_of_le : ∀ (x y : FiniteHistory S A),
        x.histLength ≤ y.histLength → ω x.histLength = x → ω y.histLength = y →
        ∃ rest, y.steps = x.steps ++ rest := by
      intro x y hle hx hy
      have hyLen : (ω y.histLength).histLength = y.histLength := by rw [hy]
      have htake : x = y.histTake x.histLength := by
        calc
          x = ω x.histLength := hx.symm
          _ = (ω y.histLength).histTake x.histLength := hV x.histLength y.histLength hle hyLen
          _ = y.histTake x.histLength := by rw [hy]
      have hstepsX : x.steps = y.steps.take x.histLength := by
        have hs := congrArg FiniteHistory.steps htake
        rwa [FiniteHistory.steps_histTake] at hs
      refine ⟨y.steps.drop x.histLength, ?_⟩
      rw [hstepsX, List.take_append_drop]
    have hres : h₁ = h₂ ∧ a₁ = a₂ ∧ t₁ = t₂ := by
      rcases le_total (h₁.1.histSnoc a₁ t₁).histLength
          (h₂.1.histSnoc a₂ t₂).histLength with hle | hle
      · exact hnoPref h₁ h₂ a₁ a₂ t₁ t₂ ha₁ ha₂
          (hpref_of_le (h₁.1.histSnoc a₁ t₁) (h₂.1.histSnoc a₂ t₂) hle hω1 hω2)
      · have hsym := hnoPref h₂ h₁ a₂ a₁ t₂ t₁ ha₂ ha₁
          (hpref_of_le (h₂.1.histSnoc a₂ t₂) (h₁.1.histSnoc a₁ t₁) hle hω2 hω1)
        exact ⟨hsym.1.symm, hsym.2.1.symm, hsym.2.2.symm⟩
    rcases hres with ⟨rfl, rfl, rfl⟩
    exact hne rfl
  have htermExit : ∀ x : ExitTriple,
      ENNReal.ofReal (M.pathProb σ (x.1.1.histSnoc x.2.1.1 x.2.2)) =
        M.mdpPathMeasure σ M.init (mdpCylinderEvent (x.1.1.histSnoc x.2.1.1 x.2.2) ∩ V) := by
    rintro ⟨h, ⟨a, _⟩, t⟩
    have hae : (mdpCylinderEvent (h.1.histSnoc a t) ∩ V : Set _) =ᵐ[M.mdpPathMeasure σ M.init]
        mdpCylinderEvent (h.1.histSnoc a t) := by
      filter_upwards [hVae] with ω hVω
      exact ⟨And.left, fun hc ↦ ⟨hc, hVω⟩⟩
    rw [measure_congr hae]
    have hhead : (h.1.histSnoc a t).head = M.init := by simp [h.2.2.1]
    exact (hhead ▸ M.mdpPathMeasure_mdpCylinderEvent σ (h.1.histSnoc a t)).symm
  have hsubRoot : ∀ (h₀ : H_ent) (x : ExitTriple), rootOf x.1 = h₀ →
      mdpCylinderEvent (x.1.1.histSnoc x.2.1.1 x.2.2) ∩ V ⊆ mdpCylinderEvent h₀.1 ∩ V := by
    rintro h₀ ⟨h, ⟨a, _⟩, t⟩ rfl
    rintro ω ⟨hω, hV⟩
    refine ⟨?_, hV⟩
    rw [mem_mdpCylinderEvent_iff] at hω ⊢
    obtain ⟨l, hEq, _⟩ := hrootSpec h
    have hle : (rootOf h).1.histLength ≤ (h.1.histSnoc a t).histLength := by
      rw [FiniteHistory.histLength_histSnoc, FiniteHistory.histLength_def,
        FiniteHistory.histLength_def, hEq,
        List.length_append]
      omega
    have htake : (ω (h.1.histSnoc a t).histLength).histTake (rootOf h).1.histLength =
      ω (rootOf h).1.histLength :=
      (hV (rootOf h).1.histLength (h.1.histSnoc a t).histLength hle (by rw [hω])).symm
    rw [hω] at htake
    rw [← htake]
    refine FiniteHistory.ext (by simp [hEq, (rootOf h).2.2.1]) ?_
    rw [FiniteHistory.steps_histTake, FiniteHistory.steps_histSnoc, hEq, List.append_assoc,
      FiniteHistory.histLength_def, List.take_left]
  have hfiberRoot : ∀ h₀ : H_ent,
      (∑' x : {x : ExitTriple // rootOf x.1 = h₀},
        ENNReal.ofReal (M.pathProb σ (x.1.1.1.histSnoc x.1.2.1.1 x.1.2.2))) ≤
      ENNReal.ofReal (M.pathProb σ h₀.1) := by
    intro h₀
    have hdisjSub : Pairwise (Function.onFun Disjoint fun x : {x : ExitTriple // rootOf x.1 = h₀} ↦
        mdpCylinderEvent (x.1.1.1.histSnoc x.1.2.1.1 x.1.2.2) ∩ V) := by
      intro x₁ x₂ hne
      exact hdisjExit (fun hEq ↦ hne (Subtype.ext hEq))
    have hmeasSub : ∀ x : {x : ExitTriple // rootOf x.1 = h₀},
        MeasurableSet (mdpCylinderEvent (x.1.1.1.histSnoc x.1.2.1.1 x.1.2.2) ∩ V) :=
      fun x ↦ (measurableSet_mdpCylinderEvent _).inter hVm
    simp_rw [htermExit]
    rw [← measure_iUnion hdisjSub hmeasSub]
    have hunionSub : (⋃ x : {x : ExitTriple // rootOf x.1 = h₀},
        mdpCylinderEvent (x.1.1.1.histSnoc x.1.2.1.1 x.1.2.2) ∩ V) ⊆ mdpCylinderEvent h₀.1 ∩ V :=
      Set.iUnion_subset fun x ↦ hsubRoot h₀ x.1 x.2
    have hleMeas := measure_mono (μ := M.mdpPathMeasure σ M.init) hunionSub
    have hae0 :
        (mdpCylinderEvent h₀.1 ∩ V : Set _) =ᵐ[M.mdpPathMeasure σ M.init]
          mdpCylinderEvent h₀.1 := by
      filter_upwards [hVae] with ω hVω
      exact ⟨And.left, fun hc ↦ ⟨hc, hVω⟩⟩
    have hc0 : M.mdpPathMeasure σ M.init (mdpCylinderEvent h₀.1 ∩ V) =
        ENNReal.ofReal (M.pathProb σ h₀.1) := by
      rw [measure_congr hae0]
      exact h₀.2.2.1 ▸ M.mdpPathMeasure_mdpCylinderEvent σ h₀.1
    exact hleMeas.trans_eq hc0
  have hrewrite :
      (∑' h : H_in, ENNReal.ofReal (M.pathProb σ h.1) * ∑ a ∈ OutA, σ.choose h.1 a) =
      ∑' x : ExitTriple, ENNReal.ofReal (M.pathProb σ (x.1.1.histSnoc x.2.1.1 x.2.2)) := by
    have htermH : ∀ h : H_in,
        ENNReal.ofReal (M.pathProb σ h.1) * ∑ a ∈ OutA, σ.choose h.1 a =
        ∑' (a : {a : A // a ∈ OutA}) (t : S),
          ENNReal.ofReal (M.pathProb σ (h.1.histSnoc a.1 t)) := by
      intro h
      rw [tsum_fintype, ← Finset.sum_coe_sort OutA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [tsum_fintype]
      have hneTop : σ.choose h.1 a.1 ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
      have htermT : ∀ t : S,
          ENNReal.ofReal (M.pathProb σ (h.1.histSnoc a.1 t)) =
            ENNReal.ofReal (M.pathProb σ h.1) * σ.choose h.1 a.1 *
              ENNReal.ofReal (M.trans h.1.histLast a.1 t) := by
        intro t
        rw [pathProb_snoc,
          ENNReal.ofReal_mul (mul_nonneg (M.pathProb_nonneg σ h.1) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (M.pathProb_nonneg σ h.1), ENNReal.ofReal_toReal hneTop]
      simp_rw [htermT, ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ M.trans_nonneg h.1.histLast a.1 t)]
      by_cases haEn : a.1 ∈ M.enabled h.1.histLast
      · rw [(M.mem_enabled_iff).mp haEn, ENNReal.ofReal_one, mul_one]
      · have hnt : ¬ M.IsMDPTerminal h.1.histLast := by
          intro ht
          exact E.2.isEndComponent.ec_not_isMDPTerminal
            (by rw [← ecStates_def]; exact h.2.2.2.2) ht
        have hz : σ.choose h.1 a.1 = 0 := by
          by_contra hne
          exact haEn (σ.choose_support h.1 hnt a.1 (pos_iff_ne_zero.mpr hne))
        rw [hz, mul_zero, zero_mul]
    simp_rw [htermH]
    rw [tsum_sigma']
    refine tsum_congr fun h ↦ ?_
    rw [tsum_sigma']
  rw [hrewrite]
  let eRoot : ExitTriple ≃ Σ h₀ : H_ent, {x : ExitTriple // rootOf x.1 = h₀} :=
    { toFun := fun x ↦ ⟨rootOf x.1, ⟨x, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨h₀, ⟨x, rfl⟩⟩; rfl }
  rw [← Equiv.tsum_eq eRoot.symm, tsum_sigma']
  exact tsum_le_tsum hfiberRoot

end TerminalReachability

end EnabledFiniteMDP

end

end ProbabilityTheory
