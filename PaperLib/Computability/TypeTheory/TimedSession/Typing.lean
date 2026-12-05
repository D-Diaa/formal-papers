/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.TimedSession.Semantics
public import PaperLib.Computability.TypeTheory.TimedSession.Process

/-!
# Type-Checking System and Session Environments for Timed Session Processes

This module formalizes variable environments $\Gamma$, session environments $\Delta$, reading,
well-formed, live, delayable, balanced, and fully-balanced session environments, session
environment reduction $\Delta \to \Delta'$, and the typing judgement
$\Gamma, \theta \vdash P \triangleright \Delta$ for asynchronous timed session processes with
safe mixed-choice, timers, deadlines, timeouts, recursion, and session delegation.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `TimedSession.SessionEnv`: session environments $\Delta$ mapping roles to timed configurations
  and directed endpoint pairs to FIFO message queues, with `empty`, `singletonRole`,
  `singletonQueue`, `updateRole`, `eraseRole`, `updateQueue`, `eraseQueue`, `Disjoint`, `union`,
  `delay`, `ofRoleConfigs`, `pairEnv`, and `IsEnd`.
- `TimedSession.SessionEnv.IsTReading`, `TimedSession.SessionEnv.IsBoundReading`,
  `TimedSession.SessionEnv.WellFormed`, `TimedSession.SessionEnv.IsLive`,
  `TimedSession.SessionEnv.IsDelayable`: reading, well-formedness, liveness, and delayability
  predicates on session environments.
- `TimedSession.SessionEnv.BalancedClosed`, `TimedSession.SessionEnv.Balanced`,
  `TimedSession.SessionEnv.FullyBalanced`: coinductive balanced and fully-balanced session
  environments.
- `TimedSession.SessionEnvStep`, `TimedSession.SessionEnvReach`: single-step and multi-step
  session environment reduction.
- `TimedSession.RecSignature`, `TimedSession.VarEnv`, `TimedSession.VarEnv.HasBaseType`,
  `TimedSession.VarEnv.HasDataType`: variable environments mapping base values to base sorts and
  recursion variables to trace signatures.
- `TimedSession.HasType`: inductive typing judgement
  $\Gamma, \theta \vdash P \triangleright \Delta$ covering standard, time-sensitive, sending,
  branching, timeout, reception, and queue rules.

## Main results

- `TimedSession.SessionEnv.delay_zero`, `TimedSession.SessionEnv.delay_add`,
  `TimedSession.SessionEnv.delay_union`, `TimedSession.SessionEnv.union_comm_of_disjoint`,
  `TimedSession.SessionEnv.union_assoc`: monoidal delay and partial-commutative-monoid union laws
  on `SessionEnv`.
- `TimedSession.SessionEnv.Balanced.coind`, `TimedSession.SessionEnv.Balanced.closed`,
  `TimedSession.SessionEnv.Balanced.recv`, `TimedSession.SessionEnv.Balanced.missing_queue`,
  `TimedSession.SessionEnv.Balanced.compat`, `TimedSession.SessionEnv.balanced_empty`,
  `TimedSession.SessionEnv.fullyBalanced_empty`,
  `TimedSession.SessionEnv.fullyBalanced_pair_of_compat`: coinduction, elimination rules, and
  compatibility-pair construction for balanced and fully-balanced environments.
- `TimedSession.VarEnv.isBase_of_hasDataType`: base-sort property of value typing.
- `TimedSession.HasType.branch_of_exists`, `TimedSession.hasType_nil_empty`: existential branch
  matching and empty-environment typing of the terminated process.

## References

- L. Bocchi, M. Murgia, V. T. Vasconcelos, and N. Yoshida, *Asynchronous timed session types.
  From duality to time-sensitive processes*, Programming Languages and Systems (ESOP 2019),
  Lecture Notes in Computer Science, Springer, Cham, 2019,
  `doi:10.1007/978-3-030-17184-1_21`, Zbl `1524.68210`.
- L. Bocchi, W. Yang, and N. Yoshida, *Timed multiparty session types*, CONCUR 2014 – Concurrency
  Theory, Lecture Notes in Computer Science, Springer, Berlin, 2014,
  `doi:10.1007/978-3-662-44584-6_29`, Zbl `1417.68117`.
- D. Sangiorgi and D. Walker, *The $\pi$-calculus: A theory of mobile processes*, Cambridge
  University Press, Cambridge, 2001, ISBN `0-521-78177-9`, Zbl `0981.68116`.
-/

public section

open scoped NNReal
open TimedAutomata

namespace TimedSession

universe u v w z r t a p

/-! ### Session Environments -/

/-- A session environment $\Delta$ mapping roles $p$ to timed session configurations $(\nu, S)$
and directed channel endpoints $(q, p)$ to FIFO message queues $M$. -/
structure SessionEnv (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z)
    (Role : Type r) : Type (max u v w z r) where
  /-- Role assignments $p : (\nu, S)$. -/
  roles : Role → Option (Config Clock Label Var BaseType)
  /-- Directed queue assignments $qp : M$. -/
  queues : Role × Role → Option (MessageQueue Clock Label Var BaseType)

namespace SessionEnv

section Core
variable {C : Type u} {L : Type v} {V : Type w} {B : Type z} {R : Type r}

/-- Extensionality for session environments. -/
@[ext]
theorem ext {Δ₁ Δ₂ : SessionEnv C L V B R}
    (hr : ∀ x, Δ₁.roles x = Δ₂.roles x) (hq : ∀ e, Δ₁.queues e = Δ₂.queues e) : Δ₁ = Δ₂ := by
  cases Δ₁; cases Δ₂; congr 1 <;> funext x <;> [exact hr x; exact hq x]

/-- The empty session environment $\emptyset$. -/
@[expose]
def empty : SessionEnv C L V B R := ⟨fun _ ↦ none, fun _ ↦ none⟩

lemma empty_def : (empty : SessionEnv C L V B R) = ⟨fun _ ↦ none, fun _ ↦ none⟩ := by rfl

@[simp] lemma empty_roles (x : R) : (empty : SessionEnv C L V B R).roles x = none := by rfl

@[simp] lemma empty_queues (e : R × R) : (empty : SessionEnv C L V B R).queues e = none := by rfl

/-- Singleton session environment containing only $p : c$. -/
@[expose]
def singletonRole [DecidableEq R] (x : R) (c : Config C L V B) : SessionEnv C L V B R :=
  ⟨fun y ↦ if y = x then some c else none, fun _ ↦ none⟩

lemma singletonRole_def [DecidableEq R] (x : R) (c : Config C L V B) :
    singletonRole x c = ⟨fun y ↦ if y = x then some c else none, fun _ ↦ none⟩ := by rfl

@[simp] lemma singletonRole_roles [DecidableEq R] (x y : R) (c : Config C L V B) :
    (singletonRole x c).roles y = if y = x then some c else none := by rfl

@[simp] lemma singletonRole_queues [DecidableEq R] (x : R) (c : Config C L V B) (e : R × R) :
    (singletonRole x c).queues e = none := by rfl

/-- Singleton session environment containing only $qp : M$. -/
@[expose]
def singletonQueue [DecidableEq R] (q x : R) (M : MessageQueue C L V B) : SessionEnv C L V B R :=
  ⟨fun _ ↦ none, fun e ↦ if e = (q, x) then some M else none⟩

lemma singletonQueue_def [DecidableEq R] (q x : R) (M : MessageQueue C L V B) :
    singletonQueue q x M = ⟨fun _ ↦ none, fun e ↦ if e = (q, x) then some M else none⟩ := by rfl

@[simp] lemma singletonQueue_roles [DecidableEq R] (q x y : R) (M : MessageQueue C L V B) :
    (singletonQueue q x M).roles y = none := by rfl

@[simp] lemma singletonQueue_queues [DecidableEq R] (q x : R) (M : MessageQueue C L V B)
    (e : R × R) :
    (singletonQueue q x M).queues e = if e = (q, x) then some M else none := by rfl

/-- Update (or insert) role assignment $x \mapsto c$ in $\Delta$. -/
@[expose]
def updateRole [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R) (c : Config C L V B) :
    SessionEnv C L V B R :=
  ⟨Function.update Δ.roles x (some c), Δ.queues⟩

lemma updateRole_def [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R) (c : Config C L V B) :
    Δ.updateRole x c = ⟨Function.update Δ.roles x (some c), Δ.queues⟩ := by rfl

@[simp] lemma updateRole_roles_same [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R)
    (c : Config C L V B) : (Δ.updateRole x c).roles x = some c := by simp [updateRole]

@[simp] lemma updateRole_roles_ne [DecidableEq R] (Δ : SessionEnv C L V B R) {x y : R}
    (c : Config C L V B) (h : y ≠ x) : (Δ.updateRole x c).roles y = Δ.roles y := by
  simp [updateRole, h]

@[simp] lemma updateRole_queues [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R)
    (c : Config C L V B) (e : R × R) : (Δ.updateRole x c).queues e = Δ.queues e := by rfl

/-- Erase role $x$ from $\Delta$. -/
@[expose]
def eraseRole [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R) : SessionEnv C L V B R :=
  ⟨Function.update Δ.roles x none, Δ.queues⟩

lemma eraseRole_def [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R) :
    Δ.eraseRole x = ⟨Function.update Δ.roles x none, Δ.queues⟩ := by rfl

@[simp] lemma eraseRole_roles_same [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R) :
    (Δ.eraseRole x).roles x = none := by simp [eraseRole]

@[simp] lemma eraseRole_roles_ne [DecidableEq R] (Δ : SessionEnv C L V B R) {x y : R}
    (h : y ≠ x) : (Δ.eraseRole x).roles y = Δ.roles y := by simp [eraseRole, h]

@[simp] lemma eraseRole_queues [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R) (e : R × R) :
    (Δ.eraseRole x).queues e = Δ.queues e := by rfl

/-- Update (or insert) queue assignment $(q, x) \mapsto M$ in $\Delta$. -/
@[expose]
def updateQueue [DecidableEq R] (Δ : SessionEnv C L V B R) (q x : R) (M : MessageQueue C L V B) :
    SessionEnv C L V B R :=
  ⟨Δ.roles, Function.update Δ.queues (q, x) (some M)⟩

lemma updateQueue_def [DecidableEq R] (Δ : SessionEnv C L V B R) (q x : R)
    (M : MessageQueue C L V B) :
    Δ.updateQueue q x M = ⟨Δ.roles, Function.update Δ.queues (q, x) (some M)⟩ := by rfl

@[simp] lemma updateQueue_roles [DecidableEq R] (Δ : SessionEnv C L V B R) (q x y : R)
    (M : MessageQueue C L V B) : (Δ.updateQueue q x M).roles y = Δ.roles y := by rfl

@[simp] lemma updateQueue_queues_same [DecidableEq R] (Δ : SessionEnv C L V B R) (q x : R)
    (M : MessageQueue C L V B) : (Δ.updateQueue q x M).queues (q, x) = some M := by
  simp [updateQueue]

@[simp] lemma updateQueue_queues_ne [DecidableEq R] (Δ : SessionEnv C L V B R) {q x : R}
    {e : R × R} (M : MessageQueue C L V B) (h : e ≠ (q, x)) :
    (Δ.updateQueue q x M).queues e = Δ.queues e := by simp [updateQueue, h]

/-- Erase queue $(q, x)$ from $\Delta$. -/
@[expose]
def eraseQueue [DecidableEq R] (Δ : SessionEnv C L V B R) (q x : R) : SessionEnv C L V B R :=
  ⟨Δ.roles, Function.update Δ.queues (q, x) none⟩

lemma eraseQueue_def [DecidableEq R] (Δ : SessionEnv C L V B R) (q x : R) :
    Δ.eraseQueue q x = ⟨Δ.roles, Function.update Δ.queues (q, x) none⟩ := by rfl

@[simp] lemma eraseQueue_roles [DecidableEq R] (Δ : SessionEnv C L V B R) (q x y : R) :
    (Δ.eraseQueue q x).roles y = Δ.roles y := by rfl

@[simp] lemma eraseQueue_queues_same [DecidableEq R] (Δ : SessionEnv C L V B R) (q x : R) :
    (Δ.eraseQueue q x).queues (q, x) = none := by simp [eraseQueue]

@[simp] lemma eraseQueue_queues_ne [DecidableEq R] (Δ : SessionEnv C L V B R) {q x : R}
    {e : R × R} (h : e ≠ (q, x)) : (Δ.eraseQueue q x).queues e = Δ.queues e := by
  simp [eraseQueue, h]

/-- Disjointness of two session environments on both roles and directed queues. -/
def Disjoint (Δ₁ Δ₂ : SessionEnv C L V B R) : Prop :=
  (∀ x : R, Δ₁.roles x = none ∨ Δ₂.roles x = none) ∧
    (∀ e : R × R, Δ₁.queues e = none ∨ Δ₂.queues e = none)

lemma disjoint_def (Δ₁ Δ₂ : SessionEnv C L V B R) :
    Disjoint Δ₁ Δ₂ = ((∀ x : R, Δ₁.roles x = none ∨ Δ₂.roles x = none) ∧
      (∀ e : R × R, Δ₁.queues e = none ∨ Δ₂.queues e = none)) := by rfl

lemma disjoint_iff {Δ₁ Δ₂ : SessionEnv C L V B R} :
    Disjoint Δ₁ Δ₂ ↔ (∀ x : R, Δ₁.roles x = none ∨ Δ₂.roles x = none) ∧
      (∀ e : R × R, Δ₁.queues e = none ∨ Δ₂.queues e = none) := Iff.rfl

/-- Symmetry of session environment disjointness. -/
theorem disjoint_symm {Δ₁ Δ₂ : SessionEnv C L V B R} (h : Disjoint Δ₁ Δ₂) : Disjoint Δ₂ Δ₁ :=
  ⟨fun x ↦ (h.1 x).symm, fun e ↦ (h.2 e).symm⟩

/-- The empty session environment is disjoint from every session environment on the left. -/
theorem disjoint_empty_left (Δ : SessionEnv C L V B R) : Disjoint empty Δ :=
  ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩

/-- The empty session environment is disjoint from every session environment on the right. -/
theorem disjoint_empty_right (Δ : SessionEnv C L V B R) : Disjoint Δ empty :=
  ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr rfl⟩

/-- Left-biased union $\Delta_1, \Delta_2$ of session environments (disjoint union on disjoint
domains). -/
@[expose]
def union (Δ₁ Δ₂ : SessionEnv C L V B R) : SessionEnv C L V B R :=
  ⟨fun x ↦ (Δ₁.roles x).or (Δ₂.roles x), fun e ↦ (Δ₁.queues e).or (Δ₂.queues e)⟩

lemma union_def (Δ₁ Δ₂ : SessionEnv C L V B R) :
    union Δ₁ Δ₂ =
      ⟨fun x ↦ (Δ₁.roles x).or (Δ₂.roles x), fun e ↦ (Δ₁.queues e).or (Δ₂.queues e)⟩ := by rfl

@[simp] lemma union_roles (Δ₁ Δ₂ : SessionEnv C L V B R) (x : R) :
    (union Δ₁ Δ₂).roles x = (Δ₁.roles x).or (Δ₂.roles x) := by rfl

@[simp] lemma union_queues (Δ₁ Δ₂ : SessionEnv C L V B R) (e : R × R) :
    (union Δ₁ Δ₂).queues e = (Δ₁.queues e).or (Δ₂.queues e) := by rfl

/-- The empty session environment is a left identity for `union`. -/
@[simp]
theorem union_empty_left (Δ : SessionEnv C L V B R) : union empty Δ = Δ := by
  ext x <;> simp

/-- The empty session environment is a right identity for `union`. -/
@[simp]
theorem union_empty_right (Δ : SessionEnv C L V B R) : union Δ empty = Δ := by
  ext x
  · cases h : Δ.roles x <;> simp [h]
  · cases h : Δ.queues x <;> simp [h]

/-- Union of disjoint session environments is commutative. -/
theorem union_comm_of_disjoint {Δ₁ Δ₂ : SessionEnv C L V B R} (h : Disjoint Δ₁ Δ₂) :
    union Δ₁ Δ₂ = union Δ₂ Δ₁ := by
  ext x
  · rcases h.1 x with hx | hx <;> simp [hx]
  · rcases h.2 x with hx | hx <;> simp [hx]

/-- Union of session environments is associative. -/
theorem union_assoc (Δ₁ Δ₂ Δ₃ : SessionEnv C L V B R) :
    union (union Δ₁ Δ₂) Δ₃ = union Δ₁ (union Δ₂ Δ₃) := by
  ext x
  · cases h : Δ₁.roles x <;> simp [h]
  · cases h : Δ₁.queues x <;> simp [h]

/-- Advance every role configuration in $\Delta$ by $t \in \mathbb{R}_{\ge 0}$, leaving queues
unchanged: $\Delta + t$. -/
@[expose]
def delay (Δ : SessionEnv C L V B R) (d : ℝ≥0) : SessionEnv C L V B R :=
  ⟨fun x ↦ (Δ.roles x).map (·.delay d), Δ.queues⟩

lemma delay_def (Δ : SessionEnv C L V B R) (d : ℝ≥0) :
    Δ.delay d = ⟨fun x ↦ (Δ.roles x).map (·.delay d), Δ.queues⟩ := by rfl

@[simp] lemma delay_roles (Δ : SessionEnv C L V B R) (d : ℝ≥0) (x : R) :
    (Δ.delay d).roles x = (Δ.roles x).map (·.delay d) := by rfl

@[simp] lemma delay_queues (Δ : SessionEnv C L V B R) (d : ℝ≥0) (e : R × R) :
    (Δ.delay d).queues e = Δ.queues e := by rfl

/-- Delaying a session environment by `0` leaves it unchanged. -/
@[simp]
theorem delay_zero (Δ : SessionEnv C L V B R) : Δ.delay 0 = Δ := by
  ext x
  · cases h : Δ.roles x <;> simp [h]
  · rfl

/-- Successive delays on a session environment add. -/
@[simp]
theorem delay_add (Δ : SessionEnv C L V B R) (d₁ d₂ : ℝ≥0) :
    (Δ.delay d₁).delay d₂ = Δ.delay (d₁ + d₂) := by
  ext x
  · cases h : Δ.roles x <;> simp [h]
  · rfl

/-- Delaying the empty session environment yields the empty session environment. -/
@[simp]
theorem delay_empty (d : ℝ≥0) : (empty : SessionEnv C L V B R).delay d = empty := by
  ext x <;> simp

/-- Time delay distributes over session environment union. -/
theorem delay_union (Δ₁ Δ₂ : SessionEnv C L V B R) (d : ℝ≥0) :
    (union Δ₁ Δ₂).delay d = union (Δ₁.delay d) (Δ₂.delay d) := by
  ext x
  · cases h : Δ₁.roles x <;> simp [h]
  · rfl

/-- Time delay preserves disjointness of session environments. -/
theorem disjoint_delay {Δ₁ Δ₂ : SessionEnv C L V B R} (h : Disjoint Δ₁ Δ₂) (d : ℝ≥0) :
    Disjoint (Δ₁.delay d) (Δ₂.delay d) := by
  refine ⟨fun x ↦ ?_, h.2⟩
  rcases h.1 x with hx | hx
  · exact Or.inl (by simp [hx])
  · exact Or.inr (by simp [hx])

/-- Time delay commutes with updating a role assignment. -/
theorem delay_updateRole [DecidableEq R] (Δ : SessionEnv C L V B R) (x : R)
    (c : Config C L V B) (d : ℝ≥0) :
    (Δ.updateRole x c).delay d = (Δ.delay d).updateRole x (c.delay d) := by
  ext y
  · by_cases h : y = x
    · subst h; simp
    · simp [h]
  · rfl

/-- Time delay commutes with updating a queue assignment. -/
theorem delay_updateQueue [DecidableEq R] (Δ : SessionEnv C L V B R) (q x : R)
    (M : MessageQueue C L V B) (d : ℝ≥0) :
    (Δ.updateQueue q x M).delay d = (Δ.delay d).updateQueue q x M := by
  ext y <;> rfl

/-- Build a queue-free session environment $\vec{r} : (\vec{\nu}, \vec{S})$ from parallel lists
of roles and configurations. -/
@[expose]
def ofRoleConfigs [DecidableEq R] : List R → List (Config C L V B) → SessionEnv C L V B R
  | x :: xs, c :: cs => (ofRoleConfigs xs cs).updateRole x c
  | _, _ => empty

@[simp] lemma ofRoleConfigs_nil_left [DecidableEq R] (cs : List (Config C L V B)) :
    ofRoleConfigs ([] : List R) cs = empty := by cases cs <;> rfl

@[simp] lemma ofRoleConfigs_nil_right [DecidableEq R] (xs : List R) :
    ofRoleConfigs xs ([] : List (Config C L V B)) = empty := by cases xs <;> rfl

@[simp] lemma ofRoleConfigs_cons [DecidableEq R] (x : R) (xs : List R)
    (c : Config C L V B) (cs : List (Config C L V B)) :
    ofRoleConfigs (x :: xs) (c :: cs) = (ofRoleConfigs xs cs).updateRole x c := by rfl

@[simp] lemma ofRoleConfigs_queues [DecidableEq R] (xs : List R) (cs : List (Config C L V B))
    (e : R × R) : (ofRoleConfigs xs cs).queues e = none := by
  induction xs generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp
    | cons c cs => simp [ih]

/-- Predicate asserting that $\Delta$ contains no queues and every active role has type
equivalent (up to unfolding) to $\mathrm{end}$. -/
def IsEnd [DecidableEq V] (Δ : SessionEnv C L V B R) : Prop :=
  (∀ x c, Δ.roles x = some c → SessionType.UnfoldEquiv c.stype .end) ∧
    (∀ e, Δ.queues e = none)

lemma isEnd_def [DecidableEq V] (Δ : SessionEnv C L V B R) :
    Δ.IsEnd = ((∀ x c, Δ.roles x = some c → SessionType.UnfoldEquiv c.stype .end) ∧
      (∀ e, Δ.queues e = none)) := by rfl

lemma isEnd_iff [DecidableEq V] {Δ : SessionEnv C L V B R} :
    Δ.IsEnd ↔ (∀ x c, Δ.roles x = some c → SessionType.UnfoldEquiv c.stype .end) ∧
      (∀ e, Δ.queues e = none) := Iff.rfl

/-- The empty session environment satisfies `IsEnd`. -/
@[simp]
theorem isEnd_empty [DecidableEq V] : (empty : SessionEnv C L V B R).IsEnd :=
  ⟨fun _ _ h ↦ by simp at h, fun _ ↦ rfl⟩

/-- Time delay preserves `IsEnd`. -/
@[simp]
theorem isEnd_delay_iff [DecidableEq V] (Δ : SessionEnv C L V B R) (d : ℝ≥0) :
    (Δ.delay d).IsEnd ↔ Δ.IsEnd := by
  constructor
  · intro ⟨hr, hq⟩
    refine ⟨fun x c hx ↦ ?_, hq⟩
    have := hr x (c.delay d) (by simp [hx])
    simpa using this
  · intro ⟨hr, hq⟩
    refine ⟨fun x c hx ↦ ?_, hq⟩
    simp only [delay_roles, Option.map_eq_some_iff] at hx
    rcases hx with ⟨c₀, hc₀, rfl⟩
    simpa using hr x c₀ hc₀

/-! ### Semantic Predicates on Session Environments -/

/-- $\Delta$ is $d$-reading if some role in $\Delta$ can perform a receive action after a strict
delay $d' < d$. -/
def IsTReading [DecidableEq C] [DecidableEq V] (Δ : SessionEnv C L V B R) (d : ℝ≥0) : Prop :=
  ∃ (d' : ℝ≥0) (x : R) (c : Config C L V B) (m : Message C L V B) (c' : Config C L V B),
    d' < d ∧ Δ.roles x = some c ∧ CfgStep (c.delay d') (.comm .recv m) c'

lemma isTReading_def [DecidableEq C] [DecidableEq V] (Δ : SessionEnv C L V B R) (d : ℝ≥0) :
    Δ.IsTReading d = ∃ (d' : ℝ≥0) (x : R) (c : Config C L V B) (m : Message C L V B)
      (c' : Config C L V B),
      d' < d ∧ Δ.roles x = some c ∧ CfgStep (c.delay d') (.comm .recv m) c' := by rfl

lemma isTReading_iff [DecidableEq C] [DecidableEq V] {Δ : SessionEnv C L V B R} {d : ℝ≥0} :
    Δ.IsTReading d ↔ ∃ (d' : ℝ≥0) (x : R) (c : Config C L V B) (m : Message C L V B)
      (c' : Config C L V B),
      d' < d ∧ Δ.roles x = some c ∧ CfgStep (c.delay d') (.comm .recv m) c' := Iff.rfl

/-- $\Delta$ is $e$-reading (generalizing $\diamond n$-reading and $\infty$-reading) if some role
in $\Delta$ can perform a receive action at a delay $d'$ satisfying deadline $e$. -/
def IsBoundReading [DecidableEq C] [DecidableEq V] (Δ : SessionEnv C L V B R)
    (e : WaitBound) : Prop :=
  ∃ (d' : ℝ≥0) (x : R) (c : Config C L V B) (m : Message C L V B) (c' : Config C L V B),
    e.Mem d' ∧ Δ.roles x = some c ∧ CfgStep (c.delay d') (.comm .recv m) c'

lemma isBoundReading_def [DecidableEq C] [DecidableEq V] (Δ : SessionEnv C L V B R)
    (e : WaitBound) :
    Δ.IsBoundReading e = ∃ (d' : ℝ≥0) (x : R) (c : Config C L V B) (m : Message C L V B)
      (c' : Config C L V B),
      e.Mem d' ∧ Δ.roles x = some c ∧ CfgStep (c.delay d') (.comm .recv m) c' := by rfl

lemma isBoundReading_iff [DecidableEq C] [DecidableEq V] {Δ : SessionEnv C L V B R}
    {e : WaitBound} :
    Δ.IsBoundReading e ↔ ∃ (d' : ℝ≥0) (x : R) (c : Config C L V B) (m : Message C L V B)
      (c' : Config C L V B),
      e.Mem d' ∧ Δ.roles x = some c ∧ CfgStep (c.delay d') (.comm .recv m) c' := Iff.rfl

/-- A strict finite deadline `IsBoundReading (.finite .lt d)` coincides with `IsTReading d`. -/
@[simp]
theorem isBoundReading_finite_lt_iff_isTReading [DecidableEq C] [DecidableEq V]
    (Δ : SessionEnv C L V B R) (d : ℝ≥0) :
    Δ.IsBoundReading (.finite .lt d) ↔ Δ.IsTReading d := by
  simp [IsBoundReading, IsTReading]

/-- The empty session environment is never $d$-reading. -/
@[simp]
theorem not_isTReading_empty [DecidableEq C] [DecidableEq V] (d : ℝ≥0) :
    ¬ (empty : SessionEnv C L V B R).IsTReading d := by
  rintro ⟨_, _, _, _, _, _, hx, _⟩; simp at hx

/-- The empty session environment is never $e$-reading. -/
@[simp]
theorem not_isBoundReading_empty [DecidableEq C] [DecidableEq V] (e : WaitBound) :
    ¬ (empty : SessionEnv C L V B R).IsBoundReading e := by
  rintro ⟨_, _, _, _, _, _, hx, _⟩; simp at hx

/-- A session environment $\Delta$ is well-formed if every role configuration in $\Delta$ is
well-formed. -/
def WellFormed [DecidableEq C] [DecidableEq V] (Δ : SessionEnv C L V B R) : Prop :=
  ∀ x c, Δ.roles x = some c → ConfigWellFormed c

lemma wellFormed_def [DecidableEq C] [DecidableEq V] (Δ : SessionEnv C L V B R) :
    Δ.WellFormed = ∀ x c, Δ.roles x = some c → ConfigWellFormed c := by rfl

lemma wellFormed_iff [DecidableEq C] [DecidableEq V] {Δ : SessionEnv C L V B R} :
    Δ.WellFormed ↔ ∀ x c, Δ.roles x = some c → ConfigWellFormed c := Iff.rfl

/-- The empty session environment is well-formed. -/
@[simp]
theorem wellFormed_empty [DecidableEq C] [DecidableEq V] :
    (empty : SessionEnv C L V B R).WellFormed :=
  fun _ _ h ↦ by simp at h

/-- A disjoint union of session environments is well-formed iff both components are. -/
theorem wellFormed_union_iff [DecidableEq C] [DecidableEq V] {Δ₁ Δ₂ : SessionEnv C L V B R}
    (hdisj : Disjoint Δ₁ Δ₂) :
    (union Δ₁ Δ₂).WellFormed ↔ Δ₁.WellFormed ∧ Δ₂.WellFormed := by
  constructor
  · intro h
    refine ⟨fun x c hx ↦ h x c (by simp [hx]), fun x c hx ↦ h x c ?_⟩
    rcases hdisj.1 x with h₁ | h₂
    · simp [h₁, hx]
    · simp [hx] at h₂
  · rintro ⟨h₁, h₂⟩ x c hx
    simp only [union_roles] at hx
    cases h1 : Δ₁.roles x with
    | some c₁ =>
      simp only [h1, Option.some_or, Option.some.injEq] at hx
      subst hx; exact h₁ x c₁ h1
    | none =>
      simp only [h1, Option.none_or] at hx
      exact h₂ x c hx

/-- A session environment $\Delta$ is live if every role configuration in $\Delta$ is live. -/
def IsLive [DecidableEq C] [DecidableEq V] (Δ : SessionEnv C L V B R) : Prop :=
  ∀ x c, Δ.roles x = some c → LiveConfig c

lemma isLive_def [DecidableEq C] [DecidableEq V] (Δ : SessionEnv C L V B R) :
    Δ.IsLive = ∀ x c, Δ.roles x = some c → LiveConfig c := by rfl

lemma isLive_iff [DecidableEq C] [DecidableEq V] {Δ : SessionEnv C L V B R} :
    Δ.IsLive ↔ ∀ x c, Δ.roles x = some c → LiveConfig c := Iff.rfl

/-- The empty session environment is live. -/
@[simp]
theorem isLive_empty [DecidableEq C] [DecidableEq V] : (empty : SessionEnv C L V B R).IsLive :=
  fun _ _ h ↦ by simp at h

/-- A session environment $\Delta$ is delayable if no role present in $\Delta$ has a non-empty
inbound queue in $\Delta$. -/
def IsDelayable (Δ : SessionEnv C L V B R) : Prop :=
  ∀ q x M, Δ.queues (q, x) = some M → M ≠ [] → Δ.roles x = none

lemma isDelayable_def (Δ : SessionEnv C L V B R) :
    Δ.IsDelayable = ∀ q x M, Δ.queues (q, x) = some M → M ≠ [] → Δ.roles x = none := by rfl

lemma isDelayable_iff {Δ : SessionEnv C L V B R} :
    Δ.IsDelayable ↔ ∀ q x M, Δ.queues (q, x) = some M → M ≠ [] → Δ.roles x = none := Iff.rfl

/-- The empty session environment is delayable. -/
@[simp]
theorem isDelayable_empty : (empty : SessionEnv C L V B R).IsDelayable :=
  fun _ _ _ h _ ↦ by simp at h

/-- Time delay preserves delayability of a session environment. -/
@[simp]
theorem isDelayable_delay_iff (Δ : SessionEnv C L V B R) (d : ℝ≥0) :
    (Δ.delay d).IsDelayable ↔ Δ.IsDelayable := by
  simp only [isDelayable_iff, delay_queues, delay_roles, Option.map_eq_none_iff]

/-! ### Balanced and Fully-Balanced Session Environments -/

/-- Closure condition defining the coinductive family of balanced session environments:
1. any non-empty queue $qp : m :: M$ paired with role $p : c$ can be consumed by
   $c \xrightarrow{?m} c'$ yielding a balanced environment;
2. any triple $p : c_1, qp : M_1, q : c_2$ ($p \neq q$) extends by some $M_2$ to a compatible pair;
3. any quadruple $p : c_1, qp : M_1, q : c_2, pq : M_2$ ($p \neq q$) is compatible. -/
def BalancedClosed [DecidableEq C] [DecidableEq V] [DecidableEq R]
    (S : SessionEnv C L V B R → Prop) : Prop :=
  ∀ Δ, S Δ →
    (∀ x q c m M, Δ.roles x = some c → Δ.queues (q, x) = some (m :: M) →
      ∃ c', CfgStep c (.comm .recv m) c' ∧ S ((Δ.updateRole x c').updateQueue q x M)) ∧
    (∀ x q c₁ c₂ M₁, x ≠ q → Δ.roles x = some c₁ → Δ.queues (q, x) = some M₁ →
      Δ.roles q = some c₂ →
      ∃ M₂, Compatible ⟨c₁.val, c₁.stype, M₁⟩ ⟨c₂.val, c₂.stype, M₂⟩) ∧
    (∀ x q c₁ c₂ M₁ M₂, x ≠ q → Δ.roles x = some c₁ → Δ.queues (q, x) = some M₁ →
      Δ.roles q = some c₂ → Δ.queues (x, q) = some M₂ →
      Compatible ⟨c₁.val, c₁.stype, M₁⟩ ⟨c₂.val, c₂.stype, M₂⟩)

lemma balancedClosed_def [DecidableEq C] [DecidableEq V] [DecidableEq R]
    (S : SessionEnv C L V B R → Prop) :
    BalancedClosed S =
      ∀ Δ, S Δ →
        (∀ x q c m M, Δ.roles x = some c → Δ.queues (q, x) = some (m :: M) →
          ∃ c', CfgStep c (.comm .recv m) c' ∧ S ((Δ.updateRole x c').updateQueue q x M)) ∧
        (∀ x q c₁ c₂ M₁, x ≠ q → Δ.roles x = some c₁ → Δ.queues (q, x) = some M₁ →
          Δ.roles q = some c₂ →
          ∃ M₂, Compatible ⟨c₁.val, c₁.stype, M₁⟩ ⟨c₂.val, c₂.stype, M₂⟩) ∧
        (∀ x q c₁ c₂ M₁ M₂, x ≠ q → Δ.roles x = some c₁ → Δ.queues (q, x) = some M₁ →
          Δ.roles q = some c₂ → Δ.queues (x, q) = some M₂ →
          Compatible ⟨c₁.val, c₁.stype, M₁⟩ ⟨c₂.val, c₂.stype, M₂⟩) := by rfl

/-- A session environment $\Delta$ is balanced ($\Delta \in \mathcal{B}$) if it belongs to some
`BalancedClosed` family (greatest fixed point). -/
def Balanced [DecidableEq C] [DecidableEq V] [DecidableEq R] (Δ : SessionEnv C L V B R) : Prop :=
  ∃ S, BalancedClosed S ∧ S Δ

lemma balanced_def [DecidableEq C] [DecidableEq V] [DecidableEq R] (Δ : SessionEnv C L V B R) :
    Δ.Balanced = ∃ S, BalancedClosed S ∧ S Δ := by rfl

lemma balanced_iff [DecidableEq C] [DecidableEq V] [DecidableEq R] {Δ : SessionEnv C L V B R} :
    Δ.Balanced ↔ ∃ S, BalancedClosed S ∧ S Δ := Iff.rfl

/-- Coinduction principle for `Balanced`. -/
theorem Balanced.coind [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {S : SessionEnv C L V B R → Prop} (hclosed : BalancedClosed S)
    {Δ : SessionEnv C L V B R} (hS : S Δ) : Δ.Balanced :=
  ⟨S, hclosed, hS⟩

/-- `Balanced` itself is `BalancedClosed`. -/
theorem Balanced.closed [DecidableEq C] [DecidableEq V] [DecidableEq R] :
    BalancedClosed (Balanced : SessionEnv C L V B R → Prop) := by
  rintro Δ ⟨S, hS, hΔ⟩
  obtain ⟨h1, h2, h3⟩ := hS Δ hΔ
  refine ⟨fun x q c m M hx hq ↦ ?_, h2, h3⟩
  rcases h1 x q c m M hx hq with ⟨c', hstep, hnext⟩
  exact ⟨c', hstep, ⟨S, hS, hnext⟩⟩

/-- Queue-head consumption property of a balanced session environment. -/
theorem Balanced.recv [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {Δ : SessionEnv C L V B R} (hbal : Δ.Balanced) {x q : R} {c : Config C L V B}
    {m : Message C L V B} {M : MessageQueue C L V B}
    (hx : Δ.roles x = some c) (hq : Δ.queues (q, x) = some (m :: M)) :
    ∃ c', CfgStep c (.comm .recv m) c' ∧ ((Δ.updateRole x c').updateQueue q x M).Balanced :=
  (Balanced.closed Δ hbal).1 x q c m M hx hq

/-- Missing-queue compatibility property of a balanced session environment. -/
theorem Balanced.missing_queue [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {Δ : SessionEnv C L V B R} (hbal : Δ.Balanced) {x q : R} {c₁ c₂ : Config C L V B}
    {M₁ : MessageQueue C L V B} (hne : x ≠ q) (hx : Δ.roles x = some c₁)
    (hqx : Δ.queues (q, x) = some M₁) (hq : Δ.roles q = some c₂) :
    ∃ M₂, Compatible ⟨c₁.val, c₁.stype, M₁⟩ ⟨c₂.val, c₂.stype, M₂⟩ :=
  (Balanced.closed Δ hbal).2.1 x q c₁ c₂ M₁ hne hx hqx hq

/-- Full-pair compatibility property of a balanced session environment. -/
theorem Balanced.compat [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {Δ : SessionEnv C L V B R} (hbal : Δ.Balanced) {x q : R} {c₁ c₂ : Config C L V B}
    {M₁ M₂ : MessageQueue C L V B} (hne : x ≠ q) (hx : Δ.roles x = some c₁)
    (hqx : Δ.queues (q, x) = some M₁) (hq : Δ.roles q = some c₂)
    (hxq : Δ.queues (x, q) = some M₂) :
    Compatible ⟨c₁.val, c₁.stype, M₁⟩ ⟨c₂.val, c₂.stype, M₂⟩ :=
  (Balanced.closed Δ hbal).2.2 x q c₁ c₂ M₁ M₂ hne hx hqx hq hxq

/-- The empty session environment is balanced. -/
@[simp]
theorem balanced_empty [DecidableEq C] [DecidableEq V] [DecidableEq R] :
    (empty : SessionEnv C L V B R).Balanced := by
  refine Balanced.coind (S := fun Δ ↦ Δ = empty) ?_ rfl
  rintro _ rfl
  exact ⟨fun _ _ _ _ _ h _ ↦ by simp at h, fun _ _ _ _ _ _ h _ _ ↦ by simp at h,
    fun _ _ _ _ _ _ _ h _ _ _ ↦ by simp at h⟩

/-- A balanced session environment $\Delta$ is fully-balanced if every active role and every
active queue belongs to a complete dual binary session quadruple
$p : c_1, qp : M_1, q : c_2, pq : M_2$ with $p \neq q$. -/
def FullyBalanced [DecidableEq C] [DecidableEq V] [DecidableEq R]
    (Δ : SessionEnv C L V B R) : Prop :=
  Δ.Balanced ∧
    (∀ x c₁, Δ.roles x = some c₁ →
      ∃ q c₂ M₁ M₂, x ≠ q ∧ Δ.queues (q, x) = some M₁ ∧
        Δ.roles q = some c₂ ∧ Δ.queues (x, q) = some M₂) ∧
    (∀ q x M₁, Δ.queues (q, x) = some M₁ →
      ∃ c₁ c₂ M₂, x ≠ q ∧ Δ.roles x = some c₁ ∧
        Δ.roles q = some c₂ ∧ Δ.queues (x, q) = some M₂)

lemma fullyBalanced_def [DecidableEq C] [DecidableEq V] [DecidableEq R]
    (Δ : SessionEnv C L V B R) :
    Δ.FullyBalanced =
      (Δ.Balanced ∧
        (∀ x c₁, Δ.roles x = some c₁ →
          ∃ q c₂ M₁ M₂, x ≠ q ∧ Δ.queues (q, x) = some M₁ ∧
            Δ.roles q = some c₂ ∧ Δ.queues (x, q) = some M₂) ∧
        (∀ q x M₁, Δ.queues (q, x) = some M₁ →
          ∃ c₁ c₂ M₂, x ≠ q ∧ Δ.roles x = some c₁ ∧
            Δ.roles q = some c₂ ∧ Δ.queues (x, q) = some M₂)) := by rfl

lemma fullyBalanced_iff [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {Δ : SessionEnv C L V B R} :
    Δ.FullyBalanced ↔
      Δ.Balanced ∧
        (∀ x c₁, Δ.roles x = some c₁ →
          ∃ q c₂ M₁ M₂, x ≠ q ∧ Δ.queues (q, x) = some M₁ ∧
            Δ.roles q = some c₂ ∧ Δ.queues (x, q) = some M₂) ∧
        (∀ q x M₁, Δ.queues (q, x) = some M₁ →
          ∃ c₁ c₂ M₂, x ≠ q ∧ Δ.roles x = some c₁ ∧
            Δ.roles q = some c₂ ∧ Δ.queues (x, q) = some M₂) := Iff.rfl

/-- Forget full-balance witness projections, retaining `Balanced`. -/
theorem FullyBalanced.toBalanced [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {Δ : SessionEnv C L V B R} (h : Δ.FullyBalanced) : Δ.Balanced := h.1

/-- The empty session environment is fully-balanced. -/
@[simp]
theorem fullyBalanced_empty [DecidableEq C] [DecidableEq V] [DecidableEq R] :
    (empty : SessionEnv C L V B R).FullyBalanced :=
  ⟨balanced_empty, fun _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩

private lemma compatible_consLeft_inv [DecidableEq C] [DecidableEq V]
    {ν₁ ν₂ : ClockValuation C} {S₁ S₂ : SessionType C L V B}
    {m : Message C L V B} {M₁ M₂ : MessageQueue C L V B}
    (h : Compatible ⟨ν₁, S₁, m :: M₁⟩ ⟨ν₂, S₂, M₂⟩) :
    ∃ ν₁' S₁', CfgStep ⟨ν₁, S₁⟩ (.comm .recv m) ⟨ν₁', S₁'⟩ ∧
      Compatible ⟨ν₁', S₁', M₁⟩ ⟨ν₂, S₂, M₂⟩ := by
  generalize hq₁ : (⟨ν₁, S₁, m :: M₁⟩ : QueuedConfig C L V B) = q₁ at h
  generalize hq₂ : (⟨ν₂, S₂, M₂⟩ : QueuedConfig C L V B) = q₂ at h
  cases h with
  | empty _ => cases hq₁
  | consLeft hstep hnext => cases hq₁; cases hq₂; exact ⟨_, _, hstep, hnext⟩
  | consRight _ _ => cases hq₁

private lemma compatible_consRight_inv [DecidableEq C] [DecidableEq V]
    {ν₁ ν₂ : ClockValuation C} {S₁ S₂ : SessionType C L V B}
    {m : Message C L V B} {M₁ M₂ : MessageQueue C L V B}
    (h : Compatible ⟨ν₁, S₁, M₁⟩ ⟨ν₂, S₂, m :: M₂⟩) :
    ∃ ν₂' S₂', CfgStep ⟨ν₂, S₂⟩ (.comm .recv m) ⟨ν₂', S₂'⟩ ∧
      Compatible ⟨ν₁, S₁, M₁⟩ ⟨ν₂', S₂', M₂⟩ := by
  rcases compatible_consLeft_inv h.symm with ⟨ν₂', S₂', hstep, hnext⟩
  exact ⟨ν₂', S₂', hstep, hnext.symm⟩

/-- Environment for a single binary session quadruple
$x : c_1, qx : M_1, q : c_2, xq : M_2$. -/
@[expose]
def pairEnv [DecidableEq R] (x q : R) (c₁ c₂ : Config C L V B)
    (M₁ M₂ : MessageQueue C L V B) : SessionEnv C L V B R :=
  ((((empty.updateRole x c₁).updateQueue q x M₁).updateRole q c₂).updateQueue x q M₂)

lemma pairEnv_def [DecidableEq R] (x q : R) (c₁ c₂ : Config C L V B)
    (M₁ M₂ : MessageQueue C L V B) :
    pairEnv x q c₁ c₂ M₁ M₂ =
      ((((empty.updateRole x c₁).updateQueue q x M₁).updateRole q c₂).updateQueue x q M₂) := by rfl

private lemma pairEnv_roles [DecidableEq R] (x q : R) (a₁ a₂ : Config C L V B)
    (N₁ N₂ : MessageQueue C L V B) (y : R) :
    (pairEnv x q a₁ a₂ N₁ N₂).roles y =
      if y = q then some a₂ else if y = x then some a₁ else none := by
  simp [pairEnv, updateRole, Function.update]

private lemma pairEnv_queues [DecidableEq R] (x q : R) (a₁ a₂ : Config C L V B)
    (N₁ N₂ : MessageQueue C L V B) (e : R × R) :
    (pairEnv x q a₁ a₂ N₁ N₂).queues e =
      if e = (x, q) then some N₂ else if e = (q, x) then some N₁ else none := by
  simp [pairEnv, updateQueue, Function.update]

private lemma pairEnv_update_right [DecidableEq R] {x q : R} (hne : x ≠ q)
    (a₁ a₂ a₂' : Config C L V B) (N₁ N₂ N₂' : MessageQueue C L V B) :
    ((pairEnv x q a₁ a₂ N₁ N₂).updateRole q a₂').updateQueue x q N₂' =
      pairEnv x q a₁ a₂' N₁ N₂' := by
  have hpair_ne : (q, x) ≠ (x, q) := fun h ↦ hne (Prod.mk.inj h).1.symm
  ext y
  · rw [updateQueue_roles]
    by_cases hq : y = q
    · subst hq; simp [pairEnv_roles]
    · by_cases hx : y = x
      · subst hx; simp [pairEnv_roles, hq]
      · simp [pairEnv_roles, hq, hx]
  · by_cases h₁ : y = (x, q)
    · subst h₁; simp [pairEnv_queues]
    · by_cases h₂ : y = (q, x)
      · subst h₂; simp [pairEnv_queues, hpair_ne]
      · simp [pairEnv_queues, h₁, h₂]

private lemma pairEnv_update_left [DecidableEq R] {x q : R} (hne : x ≠ q)
    (a₁ a₁' a₂ : Config C L V B) (N₁ N₁' N₂ : MessageQueue C L V B) :
    ((pairEnv x q a₁ a₂ N₁ N₂).updateRole x a₁').updateQueue q x N₁' =
      pairEnv x q a₁' a₂ N₁' N₂ := by
  have hpair_ne : (q, x) ≠ (x, q) := fun h ↦ hne (Prod.mk.inj h).1.symm
  ext y
  · rw [updateQueue_roles]
    by_cases hq : y = q
    · subst hq; simp [pairEnv_roles, hne.symm]
    · by_cases hx : y = x
      · subst hx; simp [pairEnv_roles, hq]
      · simp [pairEnv_roles, hq, hx]
  · by_cases h₁ : y = (x, q)
    · subst h₁; simp [pairEnv_queues, hpair_ne.symm]
    · by_cases h₂ : y = (q, x)
      · subst h₂; simp [pairEnv_queues, hpair_ne]
      · simp [pairEnv_queues, h₁, h₂]

private lemma pairEnv_entry_cases [DecidableEq R] {x q : R} (hne : x ≠ q)
    {a₁ a₂ : Config C L V B} {N₁ N₂ : MessageQueue C L V B}
    {y s : R} {b : Config C L V B} {L₁ : MessageQueue C L V B}
    (hy : (pairEnv x q a₁ a₂ N₁ N₂).roles y = some b)
    (hsy : (pairEnv x q a₁ a₂ N₁ N₂).queues (s, y) = some L₁) :
    (s = x ∧ y = q ∧ b = a₂ ∧ L₁ = N₂) ∨ (s = q ∧ y = x ∧ b = a₁ ∧ L₁ = N₁) := by
  have hpair_ne : (q, x) ≠ (x, q) := fun h ↦ hne (Prod.mk.inj h).1.symm
  rw [pairEnv_queues] at hsy
  rw [pairEnv_roles] at hy
  by_cases h₁ : (s, y) = (x, q)
  · rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩
    simp only [ite_true, Option.some.injEq] at hsy hy
    exact Or.inl ⟨rfl, rfl, hy.symm, hsy.symm⟩
  · by_cases h₂ : (s, y) = (q, x)
    · rcases Prod.mk.inj h₂ with ⟨rfl, rfl⟩
      simp only [hpair_ne, hne, ite_false, ite_true, Option.some.injEq] at hsy hy
      exact Or.inr ⟨rfl, rfl, hy.symm, hsy.symm⟩
    · simp [h₁, h₂] at hsy

/-- Any compatible binary pair of queued configurations forms a fully-balanced session
environment on distinct roles $x \neq q$. -/
theorem fullyBalanced_pair_of_compat [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {x q : R} (hne : x ≠ q) {c₁ c₂ : Config C L V B} {M₁ M₂ : MessageQueue C L V B}
    (hcompat : Compatible ⟨c₁.val, c₁.stype, M₁⟩ ⟨c₂.val, c₂.stype, M₂⟩) :
    (pairEnv x q c₁ c₂ M₁ M₂).FullyBalanced := by
  have hpair_ne : (q, x) ≠ (x, q) := fun h ↦ hne (Prod.mk.inj h).1.symm
  -- Step 1: establish `Balanced` by coinduction over compatible binary pairs.
  have hbal : (pairEnv x q c₁ c₂ M₁ M₂).Balanced := by
    refine Balanced.coind
      (S := fun Δ ↦ ∃ a₁ a₂ N₁ N₂,
        Δ = pairEnv x q a₁ a₂ N₁ N₂ ∧ Compatible ⟨a₁.val, a₁.stype, N₁⟩ ⟨a₂.val, a₂.stype, N₂⟩)
      ?_ ⟨c₁, c₂, M₁, M₂, rfl, hcompat⟩
    rintro _ ⟨a₁, a₂, N₁, N₂, rfl, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y s c m M hy hsy
      rcases pairEnv_entry_cases hne hy hsy with ⟨rfl, rfl, hc_eq, hM⟩ | ⟨rfl, rfl, hc_eq, hM⟩
      · subst hM
        rcases compatible_consRight_inv hc with ⟨ν', S', hstep, hnext⟩
        rw [hc_eq]
        exact ⟨⟨ν', S'⟩, hstep, a₁, ⟨ν', S'⟩, N₁, M,
          pairEnv_update_right hne a₁ a₂ ⟨ν', S'⟩ N₁ (m :: M) M, hnext⟩
      · subst hM
        rcases compatible_consLeft_inv hc with ⟨ν', S', hstep, hnext⟩
        rw [hc_eq]
        exact ⟨⟨ν', S'⟩, hstep, ⟨ν', S'⟩, a₂, M, N₂,
          pairEnv_update_left hne a₁ ⟨ν', S'⟩ a₂ (m :: M) M N₂, hnext⟩
    · intro y s b₁ b₂ L₁ _ hy hsy hs
      rcases pairEnv_entry_cases hne hy hsy with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [pairEnv_roles] at hs; simp only [hne, ite_false, ite_true, Option.some.injEq] at hs
        subst hs; exact ⟨N₁, hc.symm⟩
      · rw [pairEnv_roles] at hs; simp only [ite_true, Option.some.injEq] at hs
        subst hs; exact ⟨N₂, hc⟩
    · intro y s b₁ b₂ L₁ L₂ _ hy hsy hs hysq
      rcases pairEnv_entry_cases hne hy hsy with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [pairEnv_roles] at hs; rw [pairEnv_queues] at hysq
        simp only [hne, ite_false, ite_true, hpair_ne, Option.some.injEq] at hs hysq
        subst hs; subst hysq; exact hc.symm
      · rw [pairEnv_roles] at hs; rw [pairEnv_queues] at hysq
        simp only [ite_true, Option.some.injEq] at hs hysq
        subst hs; subst hysq; exact hc
  -- Step 2: verify every active role and queue belongs to the binary quadruple.
  refine ⟨hbal, ?_, ?_⟩
  · intro y b₁ hy
    rw [pairEnv_roles] at hy
    by_cases hyq : y = q
    · subst hyq
      exact ⟨x, c₁, M₂, M₁, hne.symm, by simp [pairEnv_queues], by simp [pairEnv_roles, hne],
        by simp [pairEnv_queues, hpair_ne]⟩
    · by_cases hyx : y = x
      · subst hyx
        exact ⟨q, c₂, M₁, M₂, hne, by simp [pairEnv_queues, hpair_ne], by simp [pairEnv_roles],
          by simp [pairEnv_queues]⟩
      · simp [hyq, hyx] at hy
  · intro s y L₁ hsy
    rw [pairEnv_queues] at hsy
    by_cases he : (s, y) = (x, q)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      exact ⟨c₂, c₁, M₁, hne.symm, by simp [pairEnv_roles], by simp [pairEnv_roles, hne],
        by simp [pairEnv_queues, hpair_ne]⟩
    · by_cases he' : (s, y) = (q, x)
      · rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
        exact ⟨c₁, c₂, M₂, hne, by simp [pairEnv_roles, hne], by simp [pairEnv_roles],
          by simp [pairEnv_queues]⟩
      · simp [he, he'] at hsy

end Core
end SessionEnv

/-! ### Session Environment Reduction -/

section SessionReduction
variable {C : Type u} {L : Type v} {V : Type w} {B : Type z} {R : Type r}

/-- Single-step session environment reduction $\Delta \to \Delta'$. -/
inductive SessionEnvStep [DecidableEq C] [DecidableEq V] [DecidableEq R] :
    SessionEnv C L V B R → SessionEnv C L V B R → Prop
  /-- Left congruence under disjoint union of session environments. -/
  | left {Δ₁ Δ₁' Δ₂ : SessionEnv C L V B R} :
      SessionEnv.Disjoint Δ₁ Δ₂ → SessionEnv.Disjoint Δ₁' Δ₂ →
      SessionEnvStep Δ₁ Δ₁' →
      SessionEnvStep (SessionEnv.union Δ₁ Δ₂) (SessionEnv.union Δ₁' Δ₂)
  /-- Right congruence under disjoint union of session environments. -/
  | right {Δ₁ Δ₂ Δ₂' : SessionEnv C L V B R} :
      SessionEnv.Disjoint Δ₁ Δ₂ → SessionEnv.Disjoint Δ₁ Δ₂' →
      SessionEnvStep Δ₂ Δ₂' →
      SessionEnvStep (SessionEnv.union Δ₁ Δ₂) (SessionEnv.union Δ₁ Δ₂')
  /-- Local message consumption from queue $qx$ by role $x$ via a silent queued step. -/
  | recv {x q : R} {c c' : Config C L V B} {m : Message C L V B} {M : MessageQueue C L V B} :
      QueuedStep ⟨c.val, c.stype, m :: M⟩ .tau ⟨c'.val, c'.stype, M⟩ →
      SessionEnvStep
        (SessionEnv.union (SessionEnv.singletonRole x c) (SessionEnv.singletonQueue q x (m :: M)))
        (SessionEnv.union (SessionEnv.singletonRole x c') (SessionEnv.singletonQueue q x M))
  /-- Asynchronous send appending message $m$ to queue $xq$ upon $c \xrightarrow{!m} c'$. -/
  | send {x q : R} {c c' : Config C L V B} {m : Message C L V B} {M : MessageQueue C L V B} :
      CfgStep c (.comm .send m) c' →
      SessionEnvStep
        (SessionEnv.union (SessionEnv.singletonRole x c) (SessionEnv.singletonQueue x q M))
        (SessionEnv.union (SessionEnv.singletonRole x c')
          (SessionEnv.singletonQueue x q (M ++ [m])))

/-- Multi-step session environment reduction $\Delta \to^* \Delta'$. -/
def SessionEnvReach [DecidableEq C] [DecidableEq V] [DecidableEq R] :
    SessionEnv C L V B R → SessionEnv C L V B R → Prop :=
  Relation.ReflTransGen SessionEnvStep

lemma sessionEnvReach_def [DecidableEq C] [DecidableEq V] [DecidableEq R] :
    (SessionEnvReach : SessionEnv C L V B R → SessionEnv C L V B R → Prop) =
      Relation.ReflTransGen SessionEnvStep := by rfl

/-- Reflexivity of multi-step session environment reduction. -/
lemma sessionEnvReach_refl [DecidableEq C] [DecidableEq V] [DecidableEq R]
    (Δ : SessionEnv C L V B R) : SessionEnvReach Δ Δ := Relation.ReflTransGen.refl

/-- Every single-step session environment reduction yields a multi-step reachability relation. -/
lemma sessionEnvReach_single [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {Δ₁ Δ₂ : SessionEnv C L V B R} (h : SessionEnvStep Δ₁ Δ₂) : SessionEnvReach Δ₁ Δ₂ :=
  Relation.ReflTransGen.single h

/-- Transitivity of multi-step session environment reduction. -/
lemma sessionEnvReach_trans [DecidableEq C] [DecidableEq V] [DecidableEq R]
    {Δ₁ Δ₂ Δ₃ : SessionEnv C L V B R}
    (h₁₂ : SessionEnvReach Δ₁ Δ₂) (h₂₃ : SessionEnvReach Δ₂ Δ₃) : SessionEnvReach Δ₁ Δ₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

end SessionReduction

/-! ### Variable Environments -/

/-- Recursive process typing signature $(\vec{T}; \Theta; \mathcal{D})$ storing the vector of
base-value parameter types together with sets of valid timer environments and role-configuration
vectors. -/
structure RecSignature (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z)
    (Timer : Type t) : Type (max u v w z t) where
  /-- Base types $\vec{T}$ of value parameters. -/
  valTypes : List BaseType
  /-- Set of valid timer environments at recursion call sites. -/
  timerSet : Set (TimerEnv Timer)
  /-- Set of valid vectors of role configurations $(\vec{\nu}, \vec{S})$ at call sites. -/
  sessionSet : Set (List (Config Clock Label Var BaseType))

/-- Variable environment $\Gamma$ mapping base values to base sorts and recursion variables to
`RecSignature`s. -/
structure VarEnv (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z)
    (Timer : Type t) (Val : Type a) (RecVar : Type p) : Type (max u v w z t a p) where
  /-- Base value bindings $v : B$. -/
  vals : Val → Option BaseType
  /-- Recursion variable bindings $X : (\vec{T}; \Theta; \mathcal{D})$. -/
  recs : RecVar → Option (RecSignature Clock Label Var BaseType Timer)

namespace VarEnv
variable {C : Type u} {L : Type v} {V : Type w} {B : Type z}
  {T : Type t} {A : Type a} {K : Type p}

/-- Extensionality for variable environments. -/
@[ext]
theorem ext {Γ₁ Γ₂ : VarEnv C L V B T A K}
    (hv : ∀ v, Γ₁.vals v = Γ₂.vals v) (hr : ∀ X, Γ₁.recs X = Γ₂.recs X) : Γ₁ = Γ₂ := by
  cases Γ₁; cases Γ₂; congr 1 <;> funext x <;> [exact hv x; exact hr x]

/-- The empty variable environment $\emptyset$. -/
@[expose]
def empty : VarEnv C L V B T A K := ⟨fun _ ↦ none, fun _ ↦ none⟩

lemma empty_def : (empty : VarEnv C L V B T A K) = ⟨fun _ ↦ none, fun _ ↦ none⟩ := by rfl

@[simp] lemma empty_vals (v : A) : (empty : VarEnv C L V B T A K).vals v = none := by rfl

@[simp] lemma empty_recs (X : K) : (empty : VarEnv C L V B T A K).recs X = none := by rfl

/-- Update a base-value binding $v : b$ in $\Gamma$. -/
@[expose]
def updateVal [DecidableEq A] (Γ : VarEnv C L V B T A K) (v : A) (b : B) :
    VarEnv C L V B T A K :=
  ⟨Function.update Γ.vals v (some b), Γ.recs⟩

lemma updateVal_def [DecidableEq A] (Γ : VarEnv C L V B T A K) (v : A) (b : B) :
    Γ.updateVal v b = ⟨Function.update Γ.vals v (some b), Γ.recs⟩ := by rfl

@[simp] lemma updateVal_vals_same [DecidableEq A] (Γ : VarEnv C L V B T A K) (v : A) (b : B) :
    (Γ.updateVal v b).vals v = some b := by simp [updateVal]

@[simp] lemma updateVal_vals_ne [DecidableEq A] (Γ : VarEnv C L V B T A K) {v w : A} (b : B)
    (h : w ≠ v) : (Γ.updateVal v b).vals w = Γ.vals w := by simp [updateVal, h]

@[simp] lemma updateVal_recs [DecidableEq A] (Γ : VarEnv C L V B T A K) (v : A) (b : B) (X : K) :
    (Γ.updateVal v b).recs X = Γ.recs X := by rfl

/-- Simultaneously bind a list of value parameters $\vec{v} : \vec{b}$ in $\Gamma$. -/
@[expose]
def updateVals [DecidableEq A] : List A → List B → VarEnv C L V B T A K → VarEnv C L V B T A K
  | v :: vs, b :: bs, Γ => (updateVals vs bs Γ).updateVal v b
  | _, _, Γ => Γ

@[simp] lemma updateVals_nil_left [DecidableEq A] (bs : List B) (Γ : VarEnv C L V B T A K) :
    updateVals ([] : List A) bs Γ = Γ := by cases bs <;> rfl

@[simp] lemma updateVals_nil_right [DecidableEq A] (vs : List A) (Γ : VarEnv C L V B T A K) :
    updateVals vs ([] : List B) Γ = Γ := by cases vs <;> rfl

@[simp] lemma updateVals_cons [DecidableEq A] (v : A) (vs : List A) (b : B) (bs : List B)
    (Γ : VarEnv C L V B T A K) :
    updateVals (v :: vs) (b :: bs) Γ = (updateVals vs bs Γ).updateVal v b := by rfl

@[simp] lemma updateVals_recs [DecidableEq A] (vs : List A) (bs : List B)
    (Γ : VarEnv C L V B T A K) (X : K) : (updateVals vs bs Γ).recs X = Γ.recs X := by
  induction vs generalizing bs with
  | nil => simp
  | cons v vs ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [ih]

/-- Update a recursion-variable binding $X : \sigma$ in $\Gamma$. -/
@[expose]
def updateRec [DecidableEq K] (Γ : VarEnv C L V B T A K) (X : K)
    (sig : RecSignature C L V B T) : VarEnv C L V B T A K :=
  ⟨Γ.vals, Function.update Γ.recs X (some sig)⟩

lemma updateRec_def [DecidableEq K] (Γ : VarEnv C L V B T A K) (X : K)
    (sig : RecSignature C L V B T) :
    Γ.updateRec X sig = ⟨Γ.vals, Function.update Γ.recs X (some sig)⟩ := by rfl

@[simp] lemma updateRec_vals [DecidableEq K] (Γ : VarEnv C L V B T A K) (X : K)
    (sig : RecSignature C L V B T) (v : A) : (Γ.updateRec X sig).vals v = Γ.vals v := by rfl

@[simp] lemma updateRec_recs_same [DecidableEq K] (Γ : VarEnv C L V B T A K) (X : K)
    (sig : RecSignature C L V B T) : (Γ.updateRec X sig).recs X = some sig := by simp [updateRec]

@[simp] lemma updateRec_recs_ne [DecidableEq K] (Γ : VarEnv C L V B T A K) {X Y : K}
    (sig : RecSignature C L V B T) (h : Y ≠ X) : (Γ.updateRec X sig).recs Y = Γ.recs Y := by
  simp [updateRec, h]

/-- Judgement $\Gamma \vdash v : b$ that value $v$ has base sort $b$. -/
def HasBaseType (Γ : VarEnv C L V B T A K) (v : A) (b : B) : Prop :=
  Γ.vals v = some b

lemma hasBaseType_def (Γ : VarEnv C L V B T A K) (v : A) (b : B) :
    Γ.HasBaseType v b = (Γ.vals v = some b) := by rfl

@[simp] lemma hasBaseType_iff {Γ : VarEnv C L V B T A K} {v : A} {b : B} :
    Γ.HasBaseType v b ↔ Γ.vals v = some b := Iff.rfl

/-- Judgement $\Gamma \vdash v : D$ for a payload data type $D$ (satisfied iff $D$ is a base sort
matching $\Gamma(v)$). -/
@[expose]
def HasDataType (Γ : VarEnv C L V B T A K) (v : A) : DataType C L V B → Prop
  | .base b => Γ.HasBaseType v b
  | .delegation _ _ => False

@[simp] lemma hasDataType_base (Γ : VarEnv C L V B T A K) (v : A) (b : B) :
    Γ.HasDataType v (.base b) ↔ Γ.HasBaseType v b := Iff.rfl

@[simp] lemma hasDataType_delegation (Γ : VarEnv C L V B T A K) (v : A)
    (δ : ClockConstraint C) (S : SessionType C L V B) :
    Γ.HasDataType v (.delegation δ S) ↔ False := Iff.rfl

/-- Any data type derivable for a value in $\Gamma$ is a base sort. -/
theorem isBase_of_hasDataType {Γ : VarEnv C L V B T A K} {v : A} {D : DataType C L V B}
    (h : Γ.HasDataType v D) : D.IsBase := by
  cases D with
  | base _ => simp
  | delegation _ _ => exact False.elim (by simp at h)

/-- Disjointness of two variable environments. -/
def Disjoint (Γ₁ Γ₂ : VarEnv C L V B T A K) : Prop :=
  (∀ v : A, Γ₁.vals v = none ∨ Γ₂.vals v = none) ∧
    (∀ X : K, Γ₁.recs X = none ∨ Γ₂.recs X = none)

lemma disjoint_def (Γ₁ Γ₂ : VarEnv C L V B T A K) :
    Disjoint Γ₁ Γ₂ = ((∀ v : A, Γ₁.vals v = none ∨ Γ₂.vals v = none) ∧
      (∀ X : K, Γ₁.recs X = none ∨ Γ₂.recs X = none)) := by rfl

/-- Left-biased union of variable environments. -/
@[expose]
def union (Γ₁ Γ₂ : VarEnv C L V B T A K) : VarEnv C L V B T A K :=
  ⟨fun v ↦ (Γ₁.vals v).or (Γ₂.vals v), fun X ↦ (Γ₁.recs X).or (Γ₂.recs X)⟩

lemma union_def (Γ₁ Γ₂ : VarEnv C L V B T A K) :
    union Γ₁ Γ₂ =
      ⟨fun v ↦ (Γ₁.vals v).or (Γ₂.vals v), fun X ↦ (Γ₁.recs X).or (Γ₂.recs X)⟩ := by rfl

@[simp] lemma union_vals (Γ₁ Γ₂ : VarEnv C L V B T A K) (v : A) :
    (union Γ₁ Γ₂).vals v = (Γ₁.vals v).or (Γ₂.vals v) := by rfl

@[simp] lemma union_recs (Γ₁ Γ₂ : VarEnv C L V B T A K) (X : K) :
    (union Γ₁ Γ₂).recs X = (Γ₁.recs X).or (Γ₂.recs X) := by rfl

end VarEnv

/-! ### Typing Judgement for Timed Session Processes -/

section TypingJudgement
variable {C : Type u} {L : Type v} {V : Type w} {B : Type z}
  {R : Type r} {T : Type t} {A : Type a} {K : Type p}

/-- Typing judgement $\Gamma, \theta \vdash P \triangleright \Delta$ validating a timed session
process $P$ under variable environment $\Gamma$ and virtual timer environment $\theta$ against
session environment $\Delta$. -/
inductive HasType [DecidableEq C] [DecidableEq V] [DecidableEq R]
    [DecidableEq T] [DecidableEq A] [DecidableEq K] :
    VarEnv C L V B T A K → TimerEnv T → Process T R L A K → SessionEnv C L V B R → Prop
  /-- Rule `End`: $\Gamma, \theta \vdash 0 \triangleright \Delta$ when $\Delta$ is `end`. -/
  | end_ {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R} :
      Δ.IsEnd → HasType Γ θ .nil Δ
  /-- Rule `Weak`: weaken $\Delta$ by a fresh terminated role $x : (\nu, \mathrm{end})$. -/
  | weak {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {P : Process T R L A K}
      {Δ : SessionEnv C L V B R} {x : R} {ν : ClockValuation C} :
      Δ.roles x = none → HasType Γ θ P Δ → HasType Γ θ P (Δ.updateRole x ⟨ν, .end⟩)
  /-- Rule `Empty`: $\Gamma, \theta \vdash xy : \emptyset \triangleright xy : \emptyset$. -/
  | empty (Γ : VarEnv C L V B T A K) (θ : TimerEnv T) (x y : R) :
      HasType Γ θ (.queue x y []) (SessionEnv.singletonQueue x y [])
  /-- Rule `Par`: split disjoint timer and session environments across $P \mid Q$. -/
  | par {Γ : VarEnv C L V B T A K} {θ₁ θ₂ : TimerEnv T} {P Q : Process T R L A K}
      {Δ₁ Δ₂ : SessionEnv C L V B R} :
      TimerEnv.Disjoint θ₁ θ₂ → SessionEnv.Disjoint Δ₁ Δ₂ →
      HasType Γ θ₁ P Δ₁ → HasType Γ θ₂ Q Δ₂ →
      HasType Γ (TimerEnv.union θ₁ θ₂) (.par P Q) (SessionEnv.union Δ₁ Δ₂)
  /-- Rule `Res`: bind a compatible, well-formed binary session $(x, y)$ in $(\nu xy) P$. -/
  | res {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {P : Process T R L A K}
      {Δ : SessionEnv C L V B R} {x y : R} {c₁ c₂ : Config C L V B}
      {M₁ M₂ : MessageQueue C L V B} :
      x ≠ y → Δ.roles x = none → Δ.roles y = none →
      Δ.queues (y, x) = none → Δ.queues (x, y) = none →
      Compatible ⟨c₁.val, c₁.stype, M₁⟩ ⟨c₂.val, c₂.stype, M₂⟩ →
      ConfigWellFormed c₁ → ConfigWellFormed c₂ →
      HasType Γ θ P
        ((((Δ.updateRole x c₁).updateQueue y x M₁).updateRole y c₂).updateQueue x y M₂) →
      HasType Γ θ (.scope x y P) Δ
  /-- Rule `VQue`: type a head base-value message on buffer $yx$. -/
  | vQue {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
      {y x : R} {l : L} {v : A} {b : B}
      {h : ChannelBuffer L A R} {M : MessageQueue C L V B} :
      Γ.HasBaseType v b → Δ.queues (y, x) = none →
      HasType Γ θ (.queue y x h) (Δ.updateQueue y x M) →
      HasType Γ θ (.queue y x (⟨l, .val v⟩ :: h))
        (Δ.updateQueue y x (⟨l, .base b⟩ :: M))
  /-- Rule `DQue`: type a head delegated-role message on buffer $yx$. -/
  | dQue {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
      {y x q : R} {l : L} {δ : ClockConstraint C} {c : Config C L V B}
      {h : ChannelBuffer L A R} {M : MessageQueue C L V B} :
      Δ.queues (y, x) = none → Δ.roles q = none → δ.Satisfies c.val →
      HasType Γ θ (.queue y x h) (Δ.updateQueue y x M) →
      HasType Γ θ (.queue y x (⟨l, .role q⟩ :: h))
        ((Δ.updateQueue y x (⟨l, .delegation δ c.stype⟩ :: M)).updateRole q c)
  /-- Rule `Timer`: reset an existing active timer $z \in \mathrm{dom}(\theta)$ to $0$. -/
  | timer {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {z : T} {d : ℝ≥0}
      {P : Process T R L A K} {Δ : SessionEnv C L V B R} :
      θ z = some d → HasType Γ (θ.reset z) P Δ → HasType Γ θ (.setTimer z P) Δ
  /-- Rule `Del[δ]`: non-deterministic delay guard verified for all solutions $d \models \delta$. -/
  | delDelta {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {δ : ClockConstraint T}
      {P : Process T R L A K} {Δ : SessionEnv C L V B R} :
      (∀ d : ℝ≥0, δ.Satisfies (ClockValuation.const d) → HasType Γ θ (.delay d P) Δ) →
      HasType Γ θ (.delayGuard δ P) Δ
  /-- Rule `Del[t]`: deterministic delay $d$ preserving receive urgency
  ($\Delta$ not $d$-reading). -/
  | delT {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {d : ℝ≥0}
      {P : Process T R L A K} {Δ : SessionEnv C L V B R} :
      ¬ Δ.IsTReading d → HasType Γ (θ.delay d) P (Δ.delay d) → HasType Γ θ (.delay d P) Δ
  /-- Rule `IfTrue`: time-sensitive conditional when $\theta \models \delta$. -/
  | ifTrue {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {δ : ClockConstraint T}
      {P Q : Process T R L A K} {Δ : SessionEnv C L V B R} :
      θ.Satisfies δ → HasType Γ θ P Δ → HasType Γ θ (.ite δ P Q) Δ
  /-- Rule `IfFalse`: symmetric time-sensitive conditional when $\theta \not\models \delta$. -/
  | ifFalse {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {δ : ClockConstraint T}
      {P Q : Process T R L A K} {Δ : SessionEnv C L V B R} :
      ¬ θ.Satisfies δ → HasType Γ θ Q Δ → HasType Γ θ (.ite δ P Q) Δ
  /-- Rule `VSend`: send a base-typed value along an enabled send option of $x$'s choice type. -/
  | vSend {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
      {x : R} {ν : ClockValuation C} {opts : List (ChoiceOption C L V B)}
      {opt : ChoiceOption C L V B} {l : L} {v : A} {b : B} {P : Process T R L A K} :
      Δ.roles x = none → opt ∈ opts → opt.dir = .send → opt.label = l →
      opt.guard.Satisfies ν → opt.payload = .base b → Γ.HasBaseType v b →
      HasType Γ θ P (Δ.updateRole x ⟨ν.reset opt.resets, opt.cont⟩) →
      HasType Γ θ (.send x l (.val v) P) (Δ.updateRole x ⟨ν, .choice opts⟩)
  /-- Rule `DSend`: send a delegated role $q$ along an enabled delegation send option. -/
  | dSend {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
      {x q : R} {ν ν' : ClockValuation C} {opts : List (ChoiceOption C L V B)}
      {opt : ChoiceOption C L V B} {l : L} {δ' : ClockConstraint C} {S' : SessionType C L V B}
      {P : Process T R L A K} :
      Δ.roles x = none → Δ.roles q = none → x ≠ q → opt ∈ opts →
      opt.dir = .send → opt.label = l → opt.guard.Satisfies ν →
      opt.payload = .delegation δ' S' → δ'.Satisfies ν' →
      HasType Γ θ P (Δ.updateRole x ⟨ν.reset opt.resets, opt.cont⟩) →
      HasType Γ θ (.send x l (.role q) P)
        ((Δ.updateRole x ⟨ν, .choice opts⟩).updateRole q ⟨ν', S'⟩)
  /-- Rule `Timeout`: decompose a timeout receive into its receive prefix and fallback $Q$ at
  shifted time $+n$. -/
  | timeout {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
      {x : R} {k : BoundKind} {n : ℝ≥0} {bs : List (RecvBranch T R L A K)}
      {Q : Process T R L A K} {ν : ClockValuation C} {opts : List (ChoiceOption C L V B)} :
      Δ.roles x = none →
      HasType Γ θ (.recv x (.finite k n) bs) (Δ.updateRole x ⟨ν, .choice opts⟩) →
      HasType Γ (θ.delay n) Q ((Δ.delay n).updateRole x ⟨ν.delay n, .choice opts⟩) →
      HasType Γ θ (.timeout x k n bs Q) (Δ.updateRole x ⟨ν, .choice opts⟩)
  /-- Rule `Branch`: check multi-branch reception against all currently enabled receive options. -/
  | branch {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
      {x : R} {e : WaitBound} {bs : List (RecvBranch T R L A K)}
      {ν : ClockValuation C} {opts : List (ChoiceOption C L V B)}
      (brOf : ChoiceOption C L V B → RecvBranch T R L A K) :
      Δ.roles x = none → ¬ (opts.length = 1 ∧ bs.length = 1) →
      (∀ opt ∈ opts, opt.guard.Satisfies ν → opt.dir = .recv) →
      (∀ opt ∈ opts, opt.guard.Satisfies ν → brOf opt ∈ bs) →
      (∀ opt ∈ opts, opt.guard.Satisfies ν → (brOf opt).label = opt.label) →
      (∀ opt ∈ opts, opt.guard.Satisfies ν →
        HasType Γ θ (.recv x e [brOf opt]) (Δ.updateRole x ⟨ν, .choice [opt]⟩)) →
      HasType Γ θ (.recv x e bs) (Δ.updateRole x ⟨ν, .choice opts⟩)
  /-- Rule `VRecv`: check a singleton base-value reception against a singleton receive option. -/
  | vRecv {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
      {x : R} {e : WaitBound} {l : L} {v : A} {b : B} {P : Process T R L A K}
      {ν : ClockValuation C} {δ : ClockConstraint C} {lam : Finset C} {S : SessionType C L V B} :
      Δ.roles x = none → ¬ Δ.IsBoundReading e →
      (∀ d : ℝ≥0, δ.Satisfies (ν.delay d) ↔ e.Mem d) →
      (∀ d : ℝ≥0, e.Mem d →
        HasType (Γ.updateVal v b) (θ.delay d) P
          ((Δ.delay d).updateRole x ⟨(ν.delay d).reset lam, S⟩)) →
      HasType Γ θ (.recv x e [⟨l, .val v, P⟩])
        (Δ.updateRole x ⟨ν, .choice [⟨.recv, l, .base b, δ, lam, S⟩]⟩)
  /-- Rule `DRecv`: check a singleton delegation reception against a singleton receive option,
  universally over all delegated clock valuations $\nu' \models \delta'$. -/
  | dRecv {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
      {x q : R} {e : WaitBound} {l : L} {P : Process T R L A K}
      {ν : ClockValuation C} {δ δ' : ClockConstraint C} {lam : Finset C}
      {S S' : SessionType C L V B} :
      Δ.roles x = none → Δ.roles q = none → x ≠ q → ¬ Δ.IsBoundReading e →
      (∀ d : ℝ≥0, δ.Satisfies (ν.delay d) ↔ e.Mem d) →
      (∀ ν' : ClockValuation C, δ'.Satisfies ν' → ∀ d : ℝ≥0, e.Mem d →
        HasType Γ (θ.delay d) P
          (((Δ.delay d).updateRole x ⟨(ν.delay d).reset lam, S⟩).updateRole q ⟨ν', S'⟩)) →
      HasType Γ θ (.recv x e [⟨l, .role q, P⟩])
        (Δ.updateRole x ⟨ν, .choice [⟨.recv, l, .delegation δ' S', δ, lam, S⟩]⟩)
  /-- Rule `Var`: check a recursive process call against its signature in $\Gamma$. -/
  | var {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {X : K}
      {sig : RecSignature C L V B T} {vArgs : List A} {rArgs : List R}
      {cs : List (Config C L V B)} :
      Γ.recs X = some sig → vArgs.length = sig.valTypes.length →
      rArgs.length = cs.length → rArgs.Nodup →
      cs ∈ sig.sessionSet → θ ∈ sig.timerSet →
      List.Forall₂ (fun v b ↦ Γ.HasBaseType v b) vArgs sig.valTypes →
      HasType Γ θ (.recCall X vArgs rArgs) (SessionEnv.ofRoleConfigs rArgs cs)
  /-- Rule `Rec`: check a recursive process definition against all valid call-site traces. -/
  | rec_ {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {X : K}
      {sig : RecSignature C L V B T} {vParams : List A} {rParams : List R}
      {body Q : Process T R L A K} {Δ : SessionEnv C L V B R} :
      vParams.length = sig.valTypes.length → rParams.Nodup →
      (∀ cs ∈ sig.sessionSet, ∀ θ' ∈ sig.timerSet, rParams.length = cs.length →
        HasType ((VarEnv.updateVals vParams sig.valTypes Γ).updateRec X sig) θ' body
          (SessionEnv.ofRoleConfigs rParams cs)) →
      HasType (Γ.updateRec X sig) θ Q Δ →
      HasType Γ θ (.recDef X vParams rParams body Q) Δ

/-- Construct `HasType.branch` directly from an existential branch-matching premise. -/
theorem HasType.branch_of_exists [DecidableEq C] [DecidableEq V] [DecidableEq R]
    [DecidableEq T] [DecidableEq A] [DecidableEq K]
    {Γ : VarEnv C L V B T A K} {θ : TimerEnv T} {Δ : SessionEnv C L V B R}
    {x : R} {e : WaitBound} {bs : List (RecvBranch T R L A K)}
    {ν : ClockValuation C} {opts : List (ChoiceOption C L V B)}
    (hx : Δ.roles x = none) (hns : ¬ (opts.length = 1 ∧ bs.length = 1))
    (hmatch : ∀ opt ∈ opts, opt.guard.Satisfies ν →
      opt.dir = .recv ∧
      ∃ br ∈ bs, br.label = opt.label ∧
        HasType Γ θ (.recv x e [br]) (Δ.updateRole x ⟨ν, .choice [opt]⟩)) :
    HasType Γ θ (.recv x e bs) (Δ.updateRole x ⟨ν, .choice opts⟩) := by
  classical
  by_cases hne : ∃ opt ∈ opts, opt.guard.Satisfies ν
  · rcases hne with ⟨opt₀, hopt₀, hsat₀⟩
    obtain ⟨_, br₀, _, _, _⟩ := hmatch opt₀ hopt₀ hsat₀
    let brOf : ChoiceOption C L V B → RecvBranch T R L A K := fun opt ↦
      if h : opt ∈ opts ∧ opt.guard.Satisfies ν then
        (hmatch opt h.1 h.2).2.choose
      else br₀
    have hspec : ∀ opt, opt ∈ opts → opt.guard.Satisfies ν →
        brOf opt ∈ bs ∧ (brOf opt).label = opt.label ∧
          HasType Γ θ (.recv x e [brOf opt]) (Δ.updateRole x ⟨ν, .choice [opt]⟩) := by
      intro opt hm hs
      simp only [brOf, hm, hs, and_self, ↓reduceDIte]
      exact (hmatch opt hm hs).2.choose_spec
    exact HasType.branch brOf hx hns
      (fun opt hm hs ↦ (hmatch opt hm hs).1)
      (fun opt hm hs ↦ (hspec opt hm hs).1)
      (fun opt hm hs ↦ (hspec opt hm hs).2.1)
      (fun opt hm hs ↦ (hspec opt hm hs).2.2)
  · push Not at hne
    refine HasType.branch (fun opt ↦ ⟨opt.label, .role x, .nil⟩) hx hns
      (fun opt hm hs ↦ False.elim (hne opt hm hs))
      (fun opt hm hs ↦ False.elim (hne opt hm hs))
      (fun opt hm hs ↦ False.elim (hne opt hm hs))
      (fun opt hm hs ↦ False.elim (hne opt hm hs))

/-- The terminated process $0$ is well-typed in the empty session environment. -/
theorem hasType_nil_empty [DecidableEq C] [DecidableEq V] [DecidableEq R]
    [DecidableEq T] [DecidableEq A] [DecidableEq K]
    (Γ : VarEnv C L V B T A K) (θ : TimerEnv T) :
    HasType Γ θ (.nil : Process T R L A K) (SessionEnv.empty : SessionEnv C L V B R) :=
  HasType.end_ (Γ := Γ) (θ := θ) SessionEnv.isEnd_empty

end TypingJudgement

end TimedSession
