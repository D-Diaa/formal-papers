module

public import PaperLib.Computability.TypeTheory.TimedSession.Syntax
public import Mathlib.Logic.Relation

/-!
# Operational Semantics, Well-Formedness, Compatibility, and Progress of Timed Session Types

This module formalizes the three-layer labelled transition system (configurations, configurations
with FIFO queues, and binary systems), future-enabledness, liveness, syntactic well-formedness
rules with safe mixed-choice, compatibility, and system progress for asynchronous binary timed
session types.

## Main declarations

- `TimedSession.ActionLabel`, `TimedSession.Config`, `TimedSession.QueuedConfig`,
  `TimedSession.BinarySession`: transition labels and three-layer state carriers.
- `TimedSession.CfgStep`, `TimedSession.QueuedStep`, `TimedSession.BinarySessionStep`,
  `TimedSession.BinarySessionReach`: the three-layer LTS and multi-step binary session reachability.
- `TimedSession.CfgDelayAct`, `TimedSession.FutureEnabledDir`, `TimedSession.FutureEnabled`,
  `TimedSession.LatestEnabled`, `TimedSession.LiveConfig`: future-enabled, latest-enabled, and
  live configurations.
- `TimedSession.RecTypeEnv`, `TimedSession.WellFormed`, `TimedSession.ConfigWellFormed`,
  `TimedSession.TypeWellFormed`: well-formedness judgement $A; \gamma \vdash S$ enforcing
  feasibility, safe mixed-choice, and delegation well-formedness.
- `TimedSession.QueuedConfig.IsFinal`, `TimedSession.BinarySession.SatisfiesProgress`: final
  configurations and binary session progress.
- `TimedSession.Compatible`, `TimedSession.CompatibleStrict`: compatibility of paired queued
  configurations (both up to unfold equivalence and with strict syntactic duality), with
  symmetry and dual reflexivity theorems.
-/

public section

open scoped NNReal
open TimedAutomata

namespace TimedSession

universe u v w z

variable {Clock : Type u} {Label : Type v} {Var : Type w} {BaseType : Type z}

/-! ### Three-Layer LTS State Carriers -/

/-- Transition labels $\ell ::= \square m \mid \tau \mid t$ of the timed session LTS. -/
inductive ActionLabel (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z)
  /-- Communication action $\square m$ (send or receive of a typed message). -/
  | comm (dir : Direction) (msg : Message Clock Label Var BaseType) :
      ActionLabel Clock Label Var BaseType
  /-- Internal silent action $\tau$. -/
  | tau : ActionLabel Clock Label Var BaseType
  /-- Time-passing transition $t \in \mathbb{R}_{\ge 0}$. -/
  | delay (t : ℝ≥0) : ActionLabel Clock Label Var BaseType

/-- A timed session configuration $(\nu, S)$ pairing a clock valuation with a session type. -/
structure Config (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z) where
  /-- Current clock valuation $\nu$. -/
  val : ClockValuation Clock
  /-- Current session type $S$. -/
  stype : SessionType Clock Label Var BaseType

namespace Config

/-- Advance the clock valuation of a configuration by $t \in \mathbb{R}_{\ge 0}$. -/
def delay (c : Config Clock Label Var BaseType) (t : ℝ≥0) :
    Config Clock Label Var BaseType :=
  ⟨c.val.delay t, c.stype⟩

lemma delay_def (c : Config Clock Label Var BaseType) (t : ℝ≥0) :
    c.delay t = ⟨c.val.delay t, c.stype⟩ := by rfl

@[simp]
lemma delay_val (c : Config Clock Label Var BaseType) (t : ℝ≥0) :
    (c.delay t).val = c.val.delay t := by rfl

@[simp]
lemma delay_stype (c : Config Clock Label Var BaseType) (t : ℝ≥0) :
    (c.delay t).stype = c.stype := by rfl

@[simp]
lemma delay_zero (c : Config Clock Label Var BaseType) : c.delay 0 = c := by
  cases c; simp [delay]

@[simp]
lemma delay_add (c : Config Clock Label Var BaseType) (t₁ t₂ : ℝ≥0) :
    (c.delay t₁).delay t₂ = c.delay (t₁ + t₂) := by
  cases c; simp [delay]

end Config

/-- A configuration with FIFO inbound message queue $(\nu, S, M)$. -/
structure QueuedConfig (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z) where
  /-- Current clock valuation $\nu$. -/
  val : ClockValuation Clock
  /-- Current session type $S$. -/
  stype : SessionType Clock Label Var BaseType
  /-- FIFO queue $M$ of received-but-unprocessed messages. -/
  queue : MessageQueue Clock Label Var BaseType

namespace QueuedConfig

/-- Forget the message queue of a queued configuration, yielding its underlying configuration. -/
def toConfig (q : QueuedConfig Clock Label Var BaseType) :
    Config Clock Label Var BaseType :=
  ⟨q.val, q.stype⟩

lemma toConfig_def (q : QueuedConfig Clock Label Var BaseType) :
    q.toConfig = ⟨q.val, q.stype⟩ := by rfl

@[simp]
lemma toConfig_val (q : QueuedConfig Clock Label Var BaseType) :
    q.toConfig.val = q.val := by rfl

@[simp]
lemma toConfig_stype (q : QueuedConfig Clock Label Var BaseType) :
    q.toConfig.stype = q.stype := by rfl

/-- A queued configuration $(\nu, S, M)$ is final if $S \equiv_{\mathrm{unfold}} \mathrm{end}$
and its queue is empty. -/
@[expose]
def IsFinal [DecidableEq Var] (q : QueuedConfig Clock Label Var BaseType) : Prop :=
  SessionType.UnfoldEquiv q.stype .end ∧ q.queue = []

lemma isFinal_def [DecidableEq Var] (q : QueuedConfig Clock Label Var BaseType) :
    q.IsFinal = (SessionType.UnfoldEquiv q.stype .end ∧ q.queue = []) := by rfl

lemma isFinal_iff [DecidableEq Var] {q : QueuedConfig Clock Label Var BaseType} :
    q.IsFinal ↔ SessionType.UnfoldEquiv q.stype .end ∧ q.queue = [] := Iff.rfl

end QueuedConfig

/-- A binary timed session $S_1 \mid S_2$ composed of two queued configurations. -/
structure BinarySession (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z) where
  /-- Left endpoint queued configuration. -/
  left : QueuedConfig Clock Label Var BaseType
  /-- Right endpoint queued configuration. -/
  right : QueuedConfig Clock Label Var BaseType

/-! ### Configuration LTS -/

/-- Labelled transition system on configurations $(\nu, S) \xrightarrow{\ell} (\nu', S')$. -/
inductive CfgStep [DecidableEq Clock] [DecidableEq Var] :
    Config Clock Label Var BaseType →
    ActionLabel Clock Label Var BaseType →
    Config Clock Label Var BaseType → Prop
  | act {ν : ClockValuation Clock} {opts : List (ChoiceOption Clock Label Var BaseType)}
      {opt : ChoiceOption Clock Label Var BaseType} :
      opt ∈ opts →
      opt.guard.Satisfies ν →
      CfgStep ⟨ν, .choice opts⟩ (.comm opt.dir opt.message) ⟨ν.reset opt.resets, opt.cont⟩
  | unfold {ν : ClockValuation Clock} {α : Var}
      {body : SessionType Clock Label Var BaseType}
      {ℓ : ActionLabel Clock Label Var BaseType}
      {c' : Config Clock Label Var BaseType} :
      body.CaptureAvoidingSubst (.mu α body) α →
      CfgStep ⟨ν, body.subst (.mu α body) α⟩ ℓ c' →
      CfgStep ⟨ν, .mu α body⟩ ℓ c'
  | tick (ν : ClockValuation Clock) (S : SessionType Clock Label Var BaseType) (t : ℝ≥0) :
      CfgStep ⟨ν, S⟩ (.delay t) ⟨ν.delay t, S⟩

/-- Two-step delayed communication transition
$(\nu, S) \xrightarrow{t} c_{\mathrm{mid}} \xrightarrow{\square m} c'$. -/
@[expose]
def CfgDelayAct [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) (t : ℝ≥0) (d : Direction)
    (m : Message Clock Label Var BaseType) (c' : Config Clock Label Var BaseType) : Prop :=
  ∃ cMid, CfgStep c (.delay t) cMid ∧ CfgStep cMid (.comm d m) c'

lemma cfgDelayAct_def [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) (t : ℝ≥0) (d : Direction)
    (m : Message Clock Label Var BaseType) (c' : Config Clock Label Var BaseType) :
    CfgDelayAct c t d m c' =
      (∃ cMid, CfgStep c (.delay t) cMid ∧ CfgStep cMid (.comm d m) c') := by rfl

lemma cfgDelayAct_iff [DecidableEq Clock] [DecidableEq Var]
    {c c' : Config Clock Label Var BaseType} {t : ℝ≥0} {d : Direction}
    {m : Message Clock Label Var BaseType} :
    CfgDelayAct c t d m c' ↔
      ∃ cMid, CfgStep c (.delay t) cMid ∧ CfgStep cMid (.comm d m) c' := Iff.rfl

/-- Future-enabledness in a specific direction: $c \searrow \square$ iff there exists
$t \in \mathbb{R}_{\ge 0}$ and $m$ such that $c \xrightarrow{t, \square m}$. -/
@[expose]
def FutureEnabledDir [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) (d : Direction) : Prop :=
  ∃ (t : ℝ≥0) (m : Message Clock Label Var BaseType) (c' : Config Clock Label Var BaseType),
    CfgDelayAct c t d m c'

lemma futureEnabledDir_def [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) (d : Direction) :
    FutureEnabledDir c d =
      (∃ (t : ℝ≥0) (m : Message Clock Label Var BaseType)
        (c' : Config Clock Label Var BaseType), CfgDelayAct c t d m c') := by rfl

lemma futureEnabledDir_iff [DecidableEq Clock] [DecidableEq Var]
    {c : Config Clock Label Var BaseType} {d : Direction} :
    FutureEnabledDir c d ↔
      ∃ (t : ℝ≥0) (m : Message Clock Label Var BaseType)
        (c' : Config Clock Label Var BaseType), CfgDelayAct c t d m c' := Iff.rfl

/-- Future-enabledness $c \searrow$: the configuration can perform some communication action
after some non-negative delay. -/
@[expose]
def FutureEnabled [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) : Prop :=
  ∃ d : Direction, FutureEnabledDir c d

lemma futureEnabled_def [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) :
    FutureEnabled c = ∃ d : Direction, FutureEnabledDir c d := by rfl

lemma futureEnabled_iff [DecidableEq Clock] [DecidableEq Var]
    {c : Config Clock Label Var BaseType} :
    FutureEnabled c ↔ ∃ d : Direction, FutureEnabledDir c d := Iff.rfl

/-- Latest-enabled configuration: future-enabled in one direction $\square$ and not in the
opposite direction $\square'$. -/
@[expose]
def LatestEnabled [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) : Prop :=
  ∃ d d' : Direction, d ≠ d' ∧ FutureEnabledDir c d ∧ ¬ FutureEnabledDir c d'

lemma latestEnabled_def [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) :
    LatestEnabled c =
      (∃ d d' : Direction, d ≠ d' ∧ FutureEnabledDir c d ∧ ¬ FutureEnabledDir c d') := by rfl

lemma latestEnabled_iff [DecidableEq Clock] [DecidableEq Var]
    {c : Config Clock Label Var BaseType} :
    LatestEnabled c ↔
      ∃ d d' : Direction, d ≠ d' ∧ FutureEnabledDir c d ∧ ¬ FutureEnabledDir c d' := Iff.rfl

/-- A configuration $(\nu, S)$ is live if $S = \mathrm{end}$ or $(\nu, S)$ is future-enabled. -/
@[expose]
def LiveConfig [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) : Prop :=
  c.stype = .end ∨ FutureEnabled c

lemma liveConfig_def [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) :
    LiveConfig c = (c.stype = .end ∨ FutureEnabled c) := by rfl

lemma liveConfig_iff [DecidableEq Clock] [DecidableEq Var]
    {c : Config Clock Label Var BaseType} :
    LiveConfig c ↔ c.stype = .end ∨ FutureEnabled c := Iff.rfl

/-! ### Queued Configuration LTS -/

/-- Auxiliary positive predicate characterizing immediate $\tau$-reception on a queued
configuration: the queue has a head message $m$ receivable by the underlying configuration. -/
@[expose]
def QueuedCanRecv [DecidableEq Clock] [DecidableEq Var]
    (q : QueuedConfig Clock Label Var BaseType) : Prop :=
  ∃ (m : Message Clock Label Var BaseType) (M' : MessageQueue Clock Label Var BaseType)
    (c' : Config Clock Label Var BaseType),
      q.queue = m :: M' ∧ CfgStep q.toConfig (.comm .recv m) c'

lemma queuedCanRecv_def [DecidableEq Clock] [DecidableEq Var]
    (q : QueuedConfig Clock Label Var BaseType) :
    QueuedCanRecv q =
      (∃ (m : Message Clock Label Var BaseType) (M' : MessageQueue Clock Label Var BaseType)
        (c' : Config Clock Label Var BaseType),
          q.queue = m :: M' ∧ CfgStep q.toConfig (.comm .recv m) c') := by rfl

lemma queuedCanRecv_iff [DecidableEq Clock] [DecidableEq Var]
    {q : QueuedConfig Clock Label Var BaseType} :
    QueuedCanRecv q ↔
      ∃ (m : Message Clock Label Var BaseType) (M' : MessageQueue Clock Label Var BaseType)
        (c' : Config Clock Label Var BaseType),
          q.queue = m :: M' ∧ CfgStep q.toConfig (.comm .recv m) c' := Iff.rfl

/-- Labelled transition system on queued configurations
$(\nu, S, M) \xrightarrow{\ell} (\nu', S', M')$ with weak persistency and receive urgency. -/
inductive QueuedStep [DecidableEq Clock] [DecidableEq Var] :
    QueuedConfig Clock Label Var BaseType →
    ActionLabel Clock Label Var BaseType →
    QueuedConfig Clock Label Var BaseType → Prop
  | send {ν ν' : ClockValuation Clock} {S S' : SessionType Clock Label Var BaseType}
      {M : MessageQueue Clock Label Var BaseType} {m : Message Clock Label Var BaseType} :
      CfgStep ⟨ν, S⟩ (.comm .send m) ⟨ν', S'⟩ →
      QueuedStep ⟨ν, S, M⟩ (.comm .send m) ⟨ν', S', M⟩
  | recv {ν ν' : ClockValuation Clock} {S S' : SessionType Clock Label Var BaseType}
      {m : Message Clock Label Var BaseType} {M : MessageQueue Clock Label Var BaseType} :
      CfgStep ⟨ν, S⟩ (.comm .recv m) ⟨ν', S'⟩ →
      QueuedStep ⟨ν, S, m :: M⟩ .tau ⟨ν', S', M⟩
  | que (ν : ClockValuation Clock) (S : SessionType Clock Label Var BaseType)
      (M : MessageQueue Clock Label Var BaseType) (m : Message Clock Label Var BaseType) :
      QueuedStep ⟨ν, S, M⟩ (.comm .recv m) ⟨ν, S, M ++ [m]⟩
  | time {ν ν' : ClockValuation Clock} {S S' : SessionType Clock Label Var BaseType}
      {M : MessageQueue Clock Label Var BaseType} {t : ℝ≥0} :
      CfgStep ⟨ν, S⟩ (.delay t) ⟨ν', S'⟩ →
      (FutureEnabled ⟨ν, S⟩ → FutureEnabled ⟨ν', S'⟩) →
      (∀ t' : ℝ≥0, t' < t → ¬ QueuedCanRecv ⟨ν.delay t', S, M⟩) →
      QueuedStep ⟨ν, S, M⟩ (.delay t) ⟨ν', S', M⟩

/-- A queued configuration can take a $\tau$-transition if and only if `QueuedCanRecv` holds,
showing that the urgency premise of `QueuedStep.time` is exactly
$\forall t' < t,\, (\nu + t', S, M) \not\xrightarrow{\tau}$. -/
theorem queuedStep_tau_iff [DecidableEq Clock] [DecidableEq Var]
    {q : QueuedConfig Clock Label Var BaseType} :
    (∃ q', QueuedStep q .tau q') ↔ QueuedCanRecv q := by
  constructor
  · rintro ⟨q', hstep⟩
    cases hstep with
    | recv hcfg => exact ⟨_, _, _, rfl, hcfg⟩
  · rintro ⟨m, M', ⟨ν', S'⟩, hq, hcfg⟩
    cases q with
    | mk ν S M =>
      dsimp at hq hcfg
      subst hq
      exact ⟨⟨ν', S', M'⟩, .recv hcfg⟩

/-! ### Binary Session LTS and Progress -/

/-- Labelled transition system on binary sessions
$S_1 \mid S_2 \xrightarrow{\ell} S_1' \mid S_2'$. -/
inductive BinarySessionStep [DecidableEq Clock] [DecidableEq Var] :
    BinarySession Clock Label Var BaseType →
    ActionLabel Clock Label Var BaseType →
    BinarySession Clock Label Var BaseType → Prop
  | comL {s₁ s₁' s₂ s₂' : QueuedConfig Clock Label Var BaseType}
      {m : Message Clock Label Var BaseType} :
      QueuedStep s₁ (.comm .send m) s₁' →
      QueuedStep s₂ (.comm .recv m) s₂' →
      BinarySessionStep ⟨s₁, s₂⟩ .tau ⟨s₁', s₂'⟩
  | comR {s₁ s₁' s₂ s₂' : QueuedConfig Clock Label Var BaseType}
      {m : Message Clock Label Var BaseType} :
      QueuedStep s₂ (.comm .send m) s₂' →
      QueuedStep s₁ (.comm .recv m) s₁' →
      BinarySessionStep ⟨s₁, s₂⟩ .tau ⟨s₁', s₂'⟩
  | parL {s₁ s₁' s₂ : QueuedConfig Clock Label Var BaseType} :
      QueuedStep s₁ .tau s₁' →
      BinarySessionStep ⟨s₁, s₂⟩ .tau ⟨s₁', s₂⟩
  | parR {s₁ s₂ s₂' : QueuedConfig Clock Label Var BaseType} :
      QueuedStep s₂ .tau s₂' →
      BinarySessionStep ⟨s₁, s₂⟩ .tau ⟨s₁, s₂'⟩
  | wait {s₁ s₁' s₂ s₂' : QueuedConfig Clock Label Var BaseType} {t : ℝ≥0} :
      QueuedStep s₁ (.delay t) s₁' →
      QueuedStep s₂ (.delay t) s₂' →
      BinarySessionStep ⟨s₁, s₂⟩ (.delay t) ⟨s₁', s₂'⟩

/-- Multi-step reachability on binary sessions (reflexive-transitive closure of single transitions
with arbitrary labels). -/
@[expose]
def BinarySessionReach [DecidableEq Clock] [DecidableEq Var] :
    BinarySession Clock Label Var BaseType → BinarySession Clock Label Var BaseType → Prop :=
  Relation.ReflTransGen (fun sys₁ sys₂ ↦ ∃ ℓ, BinarySessionStep sys₁ ℓ sys₂)

lemma binarySessionReach_def [DecidableEq Clock] [DecidableEq Var] :
    (BinarySessionReach :
      BinarySession Clock Label Var BaseType → BinarySession Clock Label Var BaseType → Prop) =
      Relation.ReflTransGen (fun sys₁ sys₂ ↦ ∃ ℓ, BinarySessionStep sys₁ ℓ sys₂) := by rfl

lemma binarySessionReach_refl [DecidableEq Clock] [DecidableEq Var]
    (sys : BinarySession Clock Label Var BaseType) : BinarySessionReach sys sys :=
  Relation.ReflTransGen.refl

lemma binarySessionReach_step [DecidableEq Clock] [DecidableEq Var]
    {sys₁ sys₂ : BinarySession Clock Label Var BaseType}
    {ℓ : ActionLabel Clock Label Var BaseType}
    (h : BinarySessionStep sys₁ ℓ sys₂) : BinarySessionReach sys₁ sys₂ :=
  Relation.ReflTransGen.single ⟨ℓ, h⟩

lemma binarySessionReach_trans [DecidableEq Clock] [DecidableEq Var]
    {sys₁ sys₂ sys₃ : BinarySession Clock Label Var BaseType}
    (h₁₂ : BinarySessionReach sys₁ sys₂) (h₂₃ : BinarySessionReach sys₂ sys₃) :
    BinarySessionReach sys₁ sys₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Binary session progress: every reachable binary session is either final on both sides, or
can delay by some $t \in \mathbb{R}_{\ge 0}$ and then perform a $\tau$-transition. -/
@[expose]
def BinarySession.SatisfiesProgress [DecidableEq Clock] [DecidableEq Var]
    (sys : BinarySession Clock Label Var BaseType) : Prop :=
  ∀ sys', BinarySessionReach sys sys' →
    (sys'.left.IsFinal ∧ sys'.right.IsFinal) ∨
      ∃ (t : ℝ≥0) (sysMid sys'' : BinarySession Clock Label Var BaseType),
        BinarySessionStep sys' (.delay t) sysMid ∧ BinarySessionStep sysMid .tau sys''

lemma BinarySession.satisfiesProgress_def [DecidableEq Clock] [DecidableEq Var]
    (sys : BinarySession Clock Label Var BaseType) :
    sys.SatisfiesProgress =
      (∀ sys', BinarySessionReach sys sys' →
        (sys'.left.IsFinal ∧ sys'.right.IsFinal) ∨
          ∃ (t : ℝ≥0) (sysMid sys'' : BinarySession Clock Label Var BaseType),
            BinarySessionStep sys' (.delay t) sysMid ∧
              BinarySessionStep sysMid .tau sys'') := by rfl

lemma BinarySession.satisfiesProgress_iff [DecidableEq Clock] [DecidableEq Var]
    {sys : BinarySession Clock Label Var BaseType} :
    sys.SatisfiesProgress ↔
      ∀ sys', BinarySessionReach sys sys' →
        (sys'.left.IsFinal ∧ sys'.right.IsFinal) ∨
          ∃ (t : ℝ≥0) (sysMid sys'' : BinarySession Clock Label Var BaseType),
            BinarySessionStep sys' (.delay t) sysMid ∧
              BinarySessionStep sysMid .tau sys'' := Iff.rfl

/-! ### Well-Formedness Rules -/

/-- Recursion-variable invariant environment $A : V \rightharpoonup \mathrm{ClockZone}(X)$ mapping
bound recursion variables to their clock-zone invariants. -/
abbrev RecTypeEnv (Clock : Type u) (Var : Type w) : Type (max u w) :=
  Var → Option (ClockZone Clock)

/-- Well-formedness judgement $A; \gamma \vdash S$ enforcing feasibility, safe mixed-choice,
and delegation well-formedness. -/
inductive WellFormed [DecidableEq Clock] [DecidableEq Var] :
    RecTypeEnv Clock Var → ClockZone Clock →
    SessionType Clock Label Var BaseType → Prop
  | end (A : RecTypeEnv Clock Var) :
      WellFormed A Set.univ .end
  | mu {A : RecTypeEnv Clock Var} {γ : ClockZone Clock} {α : Var}
      {body : SessionType Clock Label Var BaseType} :
      A α = none →
      WellFormed (Function.update A α (some γ)) γ body →
      WellFormed A γ (.mu α body)
  | var {A : RecTypeEnv Clock Var} {γ : ClockZone Clock} {α : Var} :
      A α = some γ →
      WellFormed A γ (.var α)
  | choice {A : RecTypeEnv Clock Var}
      {opts : List (ChoiceOption Clock Label Var BaseType)}
      (γOpt : ChoiceOption Clock Label Var BaseType → ClockZone Clock)
      (γDel : ChoiceOption Clock Label Var BaseType → ClockZone Clock) :
      (∀ opt ∈ opts, WellFormed A (γOpt opt) opt.cont) →
      (∀ opt ∈ opts, ClockZone.resetImage opt.resets opt.guard.toZone ⊆ γOpt opt) →
      (∀ (i j : ℕ) (hi : i < opts.length) (hj : j < opts.length),
        i ≠ j →
        (∀ ν : ClockValuation Clock,
          ¬ ((opts[i]).guard.Satisfies ν ∧ (opts[j]).guard.Satisfies ν)) ∨
          (opts[i]).dir = (opts[j]).dir) →
      (∀ opt ∈ opts, ∀ (δ' : ClockConstraint Clock)
        (S' : SessionType Clock Label Var BaseType),
        opt.payload = .delegation δ' S' →
        WellFormed (fun _ ↦ none) (γDel opt) S') →
      (∀ opt ∈ opts, ∀ (δ' : ClockConstraint Clock)
        (S' : SessionType Clock Label Var BaseType),
        opt.payload = .delegation δ' S' →
        δ'.toZone ⊆ γDel opt) →
      WellFormed A
        (ClockZone.weakPast (⋃ opt ∈ opts, opt.guard.toZone))
        (.choice opts)

/-- Construct `WellFormed.choice` directly from existential feasibility and delegation zone
premises. -/
theorem WellFormed.choice_of_exists [DecidableEq Clock] [DecidableEq Var]
    {A : RecTypeEnv Clock Var}
    {opts : List (ChoiceOption Clock Label Var BaseType)}
    (hFeas : ∀ opt ∈ opts, ∃ γOpt : ClockZone Clock,
      WellFormed A γOpt opt.cont ∧
      ClockZone.resetImage opt.resets opt.guard.toZone ⊆ γOpt)
    (hMixed : ∀ (i j : ℕ) (hi : i < opts.length) (hj : j < opts.length),
      i ≠ j →
      (∀ ν : ClockValuation Clock,
        ¬ ((opts[i]).guard.Satisfies ν ∧ (opts[j]).guard.Satisfies ν)) ∨
        (opts[i]).dir = (opts[j]).dir)
    (hDel : ∀ opt ∈ opts, ∀ (δ' : ClockConstraint Clock)
      (S' : SessionType Clock Label Var BaseType),
      opt.payload = .delegation δ' S' →
      ∃ γ' : ClockZone Clock,
        WellFormed (fun _ ↦ none) γ' S' ∧ δ'.toZone ⊆ γ') :
    WellFormed A
      (ClockZone.weakPast (⋃ opt ∈ opts, opt.guard.toZone))
      (.choice opts) := by
  classical
  let γOpt : ChoiceOption Clock Label Var BaseType → ClockZone Clock := fun opt ↦
    if h : opt ∈ opts then (hFeas opt h).choose else ∅
  let γDel : ChoiceOption Clock Label Var BaseType → ClockZone Clock := fun opt ↦
    if h : opt ∈ opts then
      match hP : opt.payload with
      | .base _ => ∅
      | .delegation δ' S' => (hDel opt h δ' S' hP).choose
    else ∅
  refine WellFormed.choice γOpt γDel ?_ ?_ hMixed ?_ ?_
  · intro opt hmem
    simpa [γOpt, hmem] using (hFeas opt hmem).choose_spec.1
  · intro opt hmem
    simpa [γOpt, hmem] using (hFeas opt hmem).choose_spec.2
  · intro opt hmem δ' S' hP
    have hspec := (hDel opt hmem δ' S' hP).choose_spec.1
    simp only [γDel, hmem, ↓reduceDIte]
    split
    · next hbase => rw [hP] at hbase; cases hbase
    · next δ'' S'' hdel =>
      rw [hP] at hdel
      cases hdel
      exact hspec
  · intro opt hmem δ' S' hP
    have hspec := (hDel opt hmem δ' S' hP).choose_spec.2
    simp only [γDel, hmem, ↓reduceDIte]
    split
    · next hbase => rw [hP] at hbase; cases hbase
    · next δ'' S'' hdel =>
      rw [hP] at hdel
      cases hdel
      exact hspec

/-- A configuration $(\nu, S)$ is well-formed if there exists a zone $\gamma$ such that
$\emptyset; \gamma \vdash S$ and $\nu \in \gamma$. -/
@[expose]
def ConfigWellFormed [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) : Prop :=
  ∃ γ : ClockZone Clock, WellFormed (fun _ ↦ none) γ c.stype ∧ c.val ∈ γ

lemma configWellFormed_def [DecidableEq Clock] [DecidableEq Var]
    (c : Config Clock Label Var BaseType) :
    ConfigWellFormed c =
      ∃ γ : ClockZone Clock, WellFormed (fun _ ↦ none) γ c.stype ∧ c.val ∈ γ := by rfl

lemma configWellFormed_iff [DecidableEq Clock] [DecidableEq Var]
    {c : Config Clock Label Var BaseType} :
    ConfigWellFormed c ↔
      ∃ γ : ClockZone Clock, WellFormed (fun _ ↦ none) γ c.stype ∧ c.val ∈ γ := Iff.rfl

/-- A session type $S$ is well-formed if $(\nu_0, S)$ is well-formed against the initial
valuation $\nu_0$. -/
@[expose]
def TypeWellFormed [DecidableEq Clock] [DecidableEq Var]
    (S : SessionType Clock Label Var BaseType) : Prop :=
  ConfigWellFormed ⟨ClockValuation.zero, S⟩

lemma typeWellFormed_def [DecidableEq Clock] [DecidableEq Var]
    (S : SessionType Clock Label Var BaseType) :
    TypeWellFormed S = ConfigWellFormed ⟨ClockValuation.zero, S⟩ := by rfl

lemma typeWellFormed_iff [DecidableEq Clock] [DecidableEq Var]
    {S : SessionType Clock Label Var BaseType} :
    TypeWellFormed S ↔ ConfigWellFormed ⟨ClockValuation.zero, S⟩ := Iff.rfl

/-! ### Compatibility of Queued Configurations -/

/-- Compatibility $S_1 \bot S_2$ of two queued configurations (with equi-recursive base condition
$S_1 \equiv_{\mathrm{unfold}} \overline{S_2}$ when both queues are empty, ensuring preservation
under `Rule{wait}` when one side unfolds). -/
inductive Compatible [DecidableEq Clock] [DecidableEq Var] :
    QueuedConfig Clock Label Var BaseType →
    QueuedConfig Clock Label Var BaseType → Prop
  | empty {ν : ClockValuation Clock}
      {S₁ S₂ : SessionType Clock Label Var BaseType} :
      SessionType.UnfoldEquiv S₁ S₂.dual →
      Compatible ⟨ν, S₁, []⟩ ⟨ν, S₂, []⟩
  | consLeft {ν₁ ν₁' ν₂ : ClockValuation Clock}
      {S₁ S₁' S₂ : SessionType Clock Label Var BaseType}
      {m : Message Clock Label Var BaseType}
      {M₁ : MessageQueue Clock Label Var BaseType} :
      CfgStep ⟨ν₁, S₁⟩ (.comm .recv m) ⟨ν₁', S₁'⟩ →
      Compatible ⟨ν₁', S₁', M₁⟩ ⟨ν₂, S₂, []⟩ →
      Compatible ⟨ν₁, S₁, m :: M₁⟩ ⟨ν₂, S₂, []⟩
  | consRight {ν₁ ν₂ ν₂' : ClockValuation Clock}
      {S₁ S₂ S₂' : SessionType Clock Label Var BaseType}
      {m : Message Clock Label Var BaseType}
      {M₂ : MessageQueue Clock Label Var BaseType} :
      CfgStep ⟨ν₂, S₂⟩ (.comm .recv m) ⟨ν₂', S₂'⟩ →
      Compatible ⟨ν₁, S₁, []⟩ ⟨ν₂', S₂', M₂⟩ →
      Compatible ⟨ν₁, S₁, []⟩ ⟨ν₂, S₂, m :: M₂⟩

/-- Strict syntactic compatibility variant requiring literal syntactic equality
$S_1 = \overline{S_2}$ when both queues are empty. -/
inductive CompatibleStrict [DecidableEq Clock] [DecidableEq Var] :
    QueuedConfig Clock Label Var BaseType →
    QueuedConfig Clock Label Var BaseType → Prop
  | empty {ν : ClockValuation Clock}
      {S₁ S₂ : SessionType Clock Label Var BaseType} :
      S₁ = S₂.dual →
      CompatibleStrict ⟨ν, S₁, []⟩ ⟨ν, S₂, []⟩
  | consLeft {ν₁ ν₁' ν₂ : ClockValuation Clock}
      {S₁ S₁' S₂ : SessionType Clock Label Var BaseType}
      {m : Message Clock Label Var BaseType}
      {M₁ : MessageQueue Clock Label Var BaseType} :
      CfgStep ⟨ν₁, S₁⟩ (.comm .recv m) ⟨ν₁', S₁'⟩ →
      CompatibleStrict ⟨ν₁', S₁', M₁⟩ ⟨ν₂, S₂, []⟩ →
      CompatibleStrict ⟨ν₁, S₁, m :: M₁⟩ ⟨ν₂, S₂, []⟩
  | consRight {ν₁ ν₂ ν₂' : ClockValuation Clock}
      {S₁ S₂ S₂' : SessionType Clock Label Var BaseType}
      {m : Message Clock Label Var BaseType}
      {M₂ : MessageQueue Clock Label Var BaseType} :
      CfgStep ⟨ν₂, S₂⟩ (.comm .recv m) ⟨ν₂', S₂'⟩ →
      CompatibleStrict ⟨ν₁, S₁, []⟩ ⟨ν₂', S₂', M₂⟩ →
      CompatibleStrict ⟨ν₁, S₁, []⟩ ⟨ν₂, S₂, m :: M₂⟩

namespace Compatible

/-- In any compatible pair of queued configurations, at least one queue is empty (half-duplex). -/
theorem empty_queue_or [DecidableEq Clock] [DecidableEq Var]
    {q₁ q₂ : QueuedConfig Clock Label Var BaseType}
    (h : Compatible q₁ q₂) : q₁.queue = [] ∨ q₂.queue = [] := by
  cases h with
  | empty _ => exact Or.inl rfl
  | consLeft _ _ => exact Or.inr rfl
  | consRight _ _ => exact Or.inl rfl

/-- Compatibility is symmetric. -/
theorem symm [DecidableEq Clock] [DecidableEq Var]
    {q₁ q₂ : QueuedConfig Clock Label Var BaseType}
    (h : Compatible q₁ q₂) : Compatible q₂ q₁ := by
  induction h with
  | empty hutu =>
      apply Compatible.empty
      have hd := hutu.dual
      simpa using hd.symm
  | consLeft hstep _ ih => exact .consRight hstep ih
  | consRight hstep _ ih => exact .consLeft hstep ih

/-- Any configuration with empty queue is compatible with its dual at the same valuation. -/
theorem of_dual [DecidableEq Clock] [DecidableEq Var]
    (ν : ClockValuation Clock) (S : SessionType Clock Label Var BaseType) :
    Compatible ⟨ν, S, []⟩ ⟨ν, S.dual, []⟩ :=
  .empty (by simp [SessionType.UnfoldEquiv.refl])

end Compatible

/-- Strict compatibility implies unfold-equivalence compatibility. -/
theorem CompatibleStrict.toCompatible [DecidableEq Clock] [DecidableEq Var]
    {q₁ q₂ : QueuedConfig Clock Label Var BaseType}
    (h : CompatibleStrict q₁ q₂) : Compatible q₁ q₂ := by
  induction h with
  | empty hEq =>
      subst hEq
      exact .empty (.refl _)
  | consLeft hstep _ ih => exact .consLeft hstep ih
  | consRight hstep _ ih => exact .consRight hstep ih

end TimedSession
