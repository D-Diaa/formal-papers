module

public import PaperLib.Computability.Automata.ClockConstraint

/-!
# Syntax, Duality, Substitution, and Unfold Equivalence of Timed Session Types

This module formalizes the syntax of asynchronous binary timed session types with mixed-choice
and session delegation, together with communication directions, type duality $\overline{S}$,
free recursion variables $\mathrm{fn}(S)$, capture-avoiding substitution $S[S'/\alpha]$,
guardedness and contractivity, pairwise distinct branch labels, and unfold equivalence
$\equiv_{\mathrm{unfold}}$.

## Main declarations

- `TimedSession.Direction`, `TimedSession.Direction.dual`: send (`!`) and receive (`?`)
  directions with involutive duality.
- `TimedSession.SessionType`, `TimedSession.DataType`, `TimedSession.ChoiceOption`,
  `TimedSession.Message`, `TimedSession.MessageQueue`: mutual inductive syntax of timed
  session types (choices, recursive types $\mu\alpha. S$, recursion variables $\alpha$, and
  termination $\mathrm{end}$), payload data types (base sorts or delegations $(\delta, S)$),
  choice options, messages $l\langle T\rangle$, and FIFO message queues.
- `TimedSession.SessionType.dual`, `TimedSession.SessionType.dual_dual`: structural type
  duality $\overline{S}$ and its involution theorem.
- `TimedSession.SessionType.freeVars`, `TimedSession.SessionType.CaptureAvoidingSubst`,
  `TimedSession.SessionType.subst`: free recursion variables $\mathrm{fn}(S)$, capture-avoidance
  predicate, and variable substitution $S[S'/\alpha]$, with duality commutation laws.
- `TimedSession.SessionType.IsGuarded`, `TimedSession.SessionType.IsContractive`,
  `TimedSession.SessionType.HasDistinctLabels`: contractivity and pairwise distinct choice
  label predicates.
- `TimedSession.SessionType.UnfoldEquiv`: inductive unfold-equivalence relation
  $\equiv_{\mathrm{unfold}}$, closed under duality.
-/

public section

open TimedAutomata

namespace TimedSession

universe u v w z

/-! ### Communication Directions -/

/-- Communication direction of a session action: send (`!`) or receive (`?`). -/
inductive Direction : Type
  /-- Output / selection action (`!`). -/
  | send : Direction
  /-- Input / branching action (`?`). -/
  | recv : Direction
  deriving DecidableEq, Repr, Inhabited

namespace Direction

/-- Dual communication direction: swaps `!` and `?`. -/
def dual : Direction → Direction
  | .send => .recv
  | .recv => .send

@[simp]
lemma dual_send : Direction.send.dual = .recv := by rfl

@[simp]
lemma dual_recv : Direction.recv.dual = .send := by rfl

/-- Direction duality is an involution. -/
@[simp]
theorem dual_dual (d : Direction) : d.dual.dual = d := by
  cases d <;> rfl

theorem dual_ne_self (d : Direction) : d.dual ≠ d := by
  cases d <;> decide

theorem dual_injective : Function.Injective Direction.dual := by
  intro d₁ d₂ h
  have := congrArg Direction.dual h
  simpa using this

@[simp]
lemma dual_inj {d₁ d₂ : Direction} : d₁.dual = d₂.dual ↔ d₁ = d₂ :=
  dual_injective.eq_iff

end Direction

/-! ### Mutual Inductive Syntax of Timed Session Types -/

mutual

/-- Syntax of binary asynchronous timed session types with mixed-choice and delegation. -/
inductive SessionType (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z)
  /-- A timed choice among a list of guarded options. -/
  | choice (opts : List (ChoiceOption Clock Label Var BaseType)) :
      SessionType Clock Label Var BaseType
  /-- Recursive session type $\mu \alpha. S$. -/
  | mu (α : Var) (body : SessionType Clock Label Var BaseType) :
      SessionType Clock Label Var BaseType
  /-- Recursion variable $\alpha$. -/
  | var (α : Var) : SessionType Clock Label Var BaseType
  /-- Terminated session type $\mathrm{end}$. -/
  | end : SessionType Clock Label Var BaseType

/-- Payload data types exchanged on session channels: either a base sort or a delegated timed
session $(\delta, S)$. -/
inductive DataType (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z)
  /-- A base data sort (such as $\mathrm{Nat}$, $\mathrm{Bool}$, $\mathrm{String}$, or
  $\mathrm{None}$). -/
  | base (b : BaseType) : DataType Clock Label Var BaseType
  /-- Higher-order session delegation $(\delta, S)$ with entry constraint $\delta$ and delegated
  session type $S$. -/
  | delegation (guard : ClockConstraint Clock)
      (stype : SessionType Clock Label Var BaseType) : DataType Clock Label Var BaseType

/-- A single branch option $\square\, l\langle T\rangle(\delta, \lambda). S$ in a timed choice. -/
inductive ChoiceOption (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z)
  /-- Construct a choice option with direction, label, payload type, clock guard, finite reset
  set, and continuation session type. -/
  | mk (dir : Direction) (label : Label) (payload : DataType Clock Label Var BaseType)
      (guard : ClockConstraint Clock) (resets : Finset Clock)
      (cont : SessionType Clock Label Var BaseType) : ChoiceOption Clock Label Var BaseType

end

variable {Clock : Type u} {Label : Type v} {Var : Type w} {BaseType : Type z}

/-- A typed message $l\langle T\rangle$ carried in transitions and session queues. -/
structure Message (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z) where
  /-- Message branch label $l$. -/
  label : Label
  /-- Payload data type $T$. -/
  payload : DataType Clock Label Var BaseType

/-- A FIFO queue of pending typed messages (head of list = front of queue). -/
abbrev MessageQueue (Clock : Type u) (Label : Type v) (Var : Type w) (BaseType : Type z) :
    Type (max u v w z) :=
  List (Message Clock Label Var BaseType)

namespace DataType

/-- Predicate asserting that a data type is a base sort (not a delegation). -/
def IsBase : DataType Clock Label Var BaseType → Prop
  | .base _ => True
  | .delegation _ _ => False

@[simp]
lemma isBase_base (b : BaseType) :
    (DataType.base b : DataType Clock Label Var BaseType).IsBase ↔ True := Iff.rfl

@[simp]
lemma isBase_delegation (δ : ClockConstraint Clock)
    (S : SessionType Clock Label Var BaseType) :
    (DataType.delegation δ S : DataType Clock Label Var BaseType).IsBase ↔ False := Iff.rfl

end DataType

namespace ChoiceOption

/-- Direction field of a choice option. -/
def dir : ChoiceOption Clock Label Var BaseType → Direction
  | .mk d _ _ _ _ _ => d

/-- Label field of a choice option. -/
def label : ChoiceOption Clock Label Var BaseType → Label
  | .mk _ l _ _ _ _ => l

/-- Payload data type field of a choice option. -/
def payload : ChoiceOption Clock Label Var BaseType → DataType Clock Label Var BaseType
  | .mk _ _ T _ _ _ => T

/-- Clock constraint guard field of a choice option. -/
def guard : ChoiceOption Clock Label Var BaseType → ClockConstraint Clock
  | .mk _ _ _ δ _ _ => δ

/-- Clock reset set field of a choice option. -/
def resets : ChoiceOption Clock Label Var BaseType → Finset Clock
  | .mk _ _ _ _ lam _ => lam

/-- Continuation session type field of a choice option. -/
def cont : ChoiceOption Clock Label Var BaseType → SessionType Clock Label Var BaseType
  | .mk _ _ _ _ _ S => S

/-- The typed message $l\langle T\rangle$ transmitted by a choice option. -/
def message (opt : ChoiceOption Clock Label Var BaseType) :
    Message Clock Label Var BaseType :=
  ⟨opt.label, opt.payload⟩

@[simp] lemma dir_mk (d : Direction) (l : Label) (T : DataType Clock Label Var BaseType)
    (δ : ClockConstraint Clock) (lam : Finset Clock) (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).dir = d := by rfl

@[simp] lemma label_mk (d : Direction) (l : Label) (T : DataType Clock Label Var BaseType)
    (δ : ClockConstraint Clock) (lam : Finset Clock) (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).label = l := by rfl

@[simp] lemma payload_mk (d : Direction) (l : Label) (T : DataType Clock Label Var BaseType)
    (δ : ClockConstraint Clock) (lam : Finset Clock) (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).payload = T := by rfl

@[simp] lemma guard_mk (d : Direction) (l : Label) (T : DataType Clock Label Var BaseType)
    (δ : ClockConstraint Clock) (lam : Finset Clock) (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).guard = δ := by rfl

@[simp] lemma resets_mk (d : Direction) (l : Label) (T : DataType Clock Label Var BaseType)
    (δ : ClockConstraint Clock) (lam : Finset Clock) (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).resets = lam := by rfl

@[simp] lemma cont_mk (d : Direction) (l : Label) (T : DataType Clock Label Var BaseType)
    (δ : ClockConstraint Clock) (lam : Finset Clock) (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).cont = S := by rfl

lemma message_def (opt : ChoiceOption Clock Label Var BaseType) :
    opt.message = ⟨opt.label, opt.payload⟩ := by rfl

@[simp]
lemma message_mk (d : Direction) (l : Label) (T : DataType Clock Label Var BaseType)
    (δ : ClockConstraint Clock) (lam : Finset Clock) (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).message = ⟨l, T⟩ := by rfl

/-- Eta reconstruction of a choice option from its projections. -/
theorem eta (opt : ChoiceOption Clock Label Var BaseType) :
    ChoiceOption.mk opt.dir opt.label opt.payload opt.guard opt.resets opt.cont = opt := by
  cases opt
  rfl

end ChoiceOption

/-! ### Type Duality -/

mutual

/-- Structural duality $\overline{S}$ of a timed session type: swaps send and receive directions
and recurses into continuations, leaving delegated payload types unchanged. -/
def SessionType.dual : SessionType Clock Label Var BaseType →
    SessionType Clock Label Var BaseType
  | .choice opts => .choice (dualList opts)
  | .mu α body => .mu α body.dual
  | .var α => .var α
  | .end => .end

/-- Dual of a single choice option: flips its direction and dualizes its continuation. -/
def ChoiceOption.dual : ChoiceOption Clock Label Var BaseType →
    ChoiceOption Clock Label Var BaseType
  | .mk d l T δ lam S => .mk d.dual l T δ lam S.dual

/-- Elementwise dual of a list of choice options. -/
private def dualList : List (ChoiceOption Clock Label Var BaseType) →
    List (ChoiceOption Clock Label Var BaseType)
  | [] => []
  | opt :: opts => opt.dual :: dualList opts

end

private lemma dualList_eq_map (opts : List (ChoiceOption Clock Label Var BaseType)) :
    dualList opts = opts.map ChoiceOption.dual := by
  induction opts with
  | nil => rfl
  | cons opt opts ih => simp [dualList, ih]

@[simp]
lemma SessionType.dual_choice (opts : List (ChoiceOption Clock Label Var BaseType)) :
    (SessionType.choice opts).dual = .choice (opts.map ChoiceOption.dual) := by
  simp [SessionType.dual, dualList_eq_map]

@[simp]
lemma SessionType.dual_mu (α : Var) (body : SessionType Clock Label Var BaseType) :
    (SessionType.mu α body).dual = .mu α body.dual := by rfl

@[simp]
lemma SessionType.dual_var (α : Var) :
    (SessionType.var α : SessionType Clock Label Var BaseType).dual = .var α := by rfl

@[simp]
lemma SessionType.dual_end :
    (SessionType.end : SessionType Clock Label Var BaseType).dual = .end := by rfl

@[simp]
lemma ChoiceOption.dual_mk (d : Direction) (l : Label)
    (T : DataType Clock Label Var BaseType) (δ : ClockConstraint Clock)
    (lam : Finset Clock) (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).dual = .mk d.dual l T δ lam S.dual := by rfl

@[simp]
lemma ChoiceOption.dir_dual (opt : ChoiceOption Clock Label Var BaseType) :
    opt.dual.dir = opt.dir.dual := by
  cases opt; rfl

@[simp]
lemma ChoiceOption.label_dual (opt : ChoiceOption Clock Label Var BaseType) :
    opt.dual.label = opt.label := by
  cases opt; rfl

@[simp]
lemma ChoiceOption.payload_dual (opt : ChoiceOption Clock Label Var BaseType) :
    opt.dual.payload = opt.payload := by
  cases opt; rfl

@[simp]
lemma ChoiceOption.guard_dual (opt : ChoiceOption Clock Label Var BaseType) :
    opt.dual.guard = opt.guard := by
  cases opt; rfl

@[simp]
lemma ChoiceOption.resets_dual (opt : ChoiceOption Clock Label Var BaseType) :
    opt.dual.resets = opt.resets := by
  cases opt; rfl

@[simp]
lemma ChoiceOption.cont_dual (opt : ChoiceOption Clock Label Var BaseType) :
    opt.dual.cont = opt.cont.dual := by
  cases opt; rfl

@[simp]
lemma ChoiceOption.message_dual (opt : ChoiceOption Clock Label Var BaseType) :
    opt.dual.message = opt.message := by
  cases opt; rfl

mutual

/-- Type duality is an involution: $\overline{\overline{S}} = S$. -/
theorem SessionType.dual_dual :
    ∀ S : SessionType Clock Label Var BaseType, S.dual.dual = S
  | .choice opts => by
      simp only [SessionType.dual_choice, List.map_map]
      congr 1
      exact dualList_dual opts
  | .mu α body => by
      simp [SessionType.dual_dual body]
  | .var α => by rfl
  | .end => by rfl

/-- Choice-option duality is an involution. -/
theorem ChoiceOption.dual_dual :
    ∀ opt : ChoiceOption Clock Label Var BaseType, opt.dual.dual = opt
  | .mk d l T δ lam S => by
      simp [SessionType.dual_dual S]

private theorem dualList_dual :
    ∀ opts : List (ChoiceOption Clock Label Var BaseType),
      opts.map (ChoiceOption.dual ∘ ChoiceOption.dual) = opts
  | [] => rfl
  | opt :: opts => by
      simp [Function.comp_apply, ChoiceOption.dual_dual opt, dualList_dual opts]

end

attribute [simp] SessionType.dual_dual ChoiceOption.dual_dual

theorem SessionType.dual_injective :
    Function.Injective (SessionType.dual :
      SessionType Clock Label Var BaseType → SessionType Clock Label Var BaseType) := by
  intro S₁ S₂ h
  have := congrArg SessionType.dual h
  simpa using this

@[simp]
lemma SessionType.dual_inj {S₁ S₂ : SessionType Clock Label Var BaseType} :
    S₁.dual = S₂.dual ↔ S₁ = S₂ :=
  SessionType.dual_injective.eq_iff

/-! ### Free Recursion Variables, Capture Avoidance, and Substitution -/

mutual

/-- Free recursion variables $\mathrm{fn}(S)$ of a timed session type. -/
def SessionType.freeVars [DecidableEq Var] :
    SessionType Clock Label Var BaseType → Finset Var
  | .choice opts => freeVarsList opts
  | .mu α body => body.freeVars.erase α
  | .var α => {α}
  | .end => ∅

private def freeVarsList [DecidableEq Var] :
    List (ChoiceOption Clock Label Var BaseType) → Finset Var
  | [] => ∅
  | .mk _ _ _ _ _ S :: opts => S.freeVars ∪ freeVarsList opts

end

@[simp]
lemma SessionType.freeVars_end [DecidableEq Var] :
    (SessionType.end : SessionType Clock Label Var BaseType).freeVars = ∅ := by rfl

@[simp]
lemma SessionType.freeVars_var [DecidableEq Var] (α : Var) :
    (SessionType.var α : SessionType Clock Label Var BaseType).freeVars = {α} := by rfl

@[simp]
lemma SessionType.freeVars_mu [DecidableEq Var] (α : Var)
    (body : SessionType Clock Label Var BaseType) :
    (SessionType.mu α body).freeVars = body.freeVars.erase α := by rfl

private lemma mem_freeVarsList_iff [DecidableEq Var] (β : Var) :
    ∀ opts : List (ChoiceOption Clock Label Var BaseType),
      β ∈ freeVarsList opts ↔ ∃ opt ∈ opts, β ∈ opt.cont.freeVars
  | [] => by simp [freeVarsList]
  | .mk d l T δ lam S :: opts => by
      simp only [freeVarsList, Finset.mem_union, List.mem_cons, mem_freeVarsList_iff β opts]
      constructor
      · rintro (h | ⟨opt, hmem, hfv⟩)
        · exact ⟨.mk d l T δ lam S, Or.inl rfl, h⟩
        · exact ⟨opt, Or.inr hmem, hfv⟩
      · rintro ⟨opt, rfl | hmem, hfv⟩
        · exact Or.inl hfv
        · exact Or.inr ⟨opt, hmem, hfv⟩

@[simp]
theorem SessionType.mem_freeVars_choice_iff [DecidableEq Var] (β : Var)
    (opts : List (ChoiceOption Clock Label Var BaseType)) :
    β ∈ (SessionType.choice opts).freeVars ↔ ∃ opt ∈ opts, β ∈ opt.cont.freeVars :=
  mem_freeVarsList_iff β opts

mutual

/-- Type duality preserves free recursion variables:
$\mathrm{fn}(\overline{S}) = \mathrm{fn}(S)$. -/
theorem SessionType.freeVars_dual [DecidableEq Var] :
    ∀ S : SessionType Clock Label Var BaseType, S.dual.freeVars = S.freeVars
  | .choice opts => by
      ext β
      simp only [SessionType.dual_choice, SessionType.mem_freeVars_choice_iff, List.mem_map]
      constructor
      · rintro ⟨_, ⟨opt, hmem, rfl⟩, hfv⟩
        rw [ChoiceOption.cont_dual, freeVarsList_dual opts opt hmem] at hfv
        exact ⟨opt, hmem, hfv⟩
      · rintro ⟨opt, hmem, hfv⟩
        refine ⟨opt.dual, ⟨opt, hmem, rfl⟩, ?_⟩
        rw [ChoiceOption.cont_dual, freeVarsList_dual opts opt hmem]
        exact hfv
  | .mu α body => by
      simp [SessionType.freeVars_dual body]
  | .var α => by rfl
  | .end => by rfl

private theorem freeVarsList_dual [DecidableEq Var] :
    ∀ opts : List (ChoiceOption Clock Label Var BaseType),
      ∀ opt ∈ opts, opt.cont.dual.freeVars = opt.cont.freeVars
  | [], _, h => nomatch h
  | .mk _ _ _ _ _ S :: opts, opt, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact SessionType.freeVars_dual S
      · exact freeVarsList_dual opts opt hmem

end

attribute [simp] SessionType.freeVars_dual

mutual

/-- Predicate stating that substituting `S'` for `α` in `S` is capture-avoiding. -/
def SessionType.CaptureAvoidingSubst [DecidableEq Var] :
    SessionType Clock Label Var BaseType →
    SessionType Clock Label Var BaseType → Var → Prop
  | .choice opts, S', α => captureAvoidingSubstList opts S' α
  | .mu β body, S', α => α ≠ β → β ∉ S'.freeVars ∧ body.CaptureAvoidingSubst S' α
  | .var _, _, _ => True
  | .end, _, _ => True

private def captureAvoidingSubstList [DecidableEq Var] :
    List (ChoiceOption Clock Label Var BaseType) →
    SessionType Clock Label Var BaseType → Var → Prop
  | [], _, _ => True
  | .mk _ _ _ _ _ S :: opts, S', α =>
      S.CaptureAvoidingSubst S' α ∧ captureAvoidingSubstList opts S' α

end

@[simp]
lemma SessionType.captureAvoidingSubst_end [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var) :
    (SessionType.end : SessionType Clock Label Var BaseType).CaptureAvoidingSubst S' α ↔
      True := Iff.rfl

@[simp]
lemma SessionType.captureAvoidingSubst_var [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α β : Var) :
    (SessionType.var β : SessionType Clock Label Var BaseType).CaptureAvoidingSubst S' α ↔
      True := Iff.rfl

@[simp]
lemma SessionType.captureAvoidingSubst_mu [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α β : Var)
    (body : SessionType Clock Label Var BaseType) :
    (SessionType.mu β body).CaptureAvoidingSubst S' α ↔
      (α ≠ β → β ∉ S'.freeVars ∧ body.CaptureAvoidingSubst S' α) := Iff.rfl

private lemma captureAvoidingSubstList_iff [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var) :
    ∀ opts : List (ChoiceOption Clock Label Var BaseType),
      captureAvoidingSubstList opts S' α ↔
        ∀ opt ∈ opts, opt.cont.CaptureAvoidingSubst S' α
  | [] => by simp [captureAvoidingSubstList]
  | .mk d l T δ lam S :: opts => by
      simp [captureAvoidingSubstList, captureAvoidingSubstList_iff S' α opts]

@[simp]
theorem SessionType.captureAvoidingSubst_choice [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var)
    (opts : List (ChoiceOption Clock Label Var BaseType)) :
    (SessionType.choice opts).CaptureAvoidingSubst S' α ↔
      ∀ opt ∈ opts, opt.cont.CaptureAvoidingSubst S' α :=
  captureAvoidingSubstList_iff S' α opts

mutual

/-- Capture-avoidance of substitution is preserved by duality. -/
theorem SessionType.captureAvoidingSubst_dual_iff [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var) :
    ∀ S : SessionType Clock Label Var BaseType,
      S.dual.CaptureAvoidingSubst S'.dual α ↔ S.CaptureAvoidingSubst S' α
  | .choice opts => by
      simp only [SessionType.dual_choice, SessionType.captureAvoidingSubst_choice, List.mem_map]
      constructor
      · intro h opt hmem
        have hopt := h opt.dual ⟨opt, hmem, rfl⟩
        rw [ChoiceOption.cont_dual] at hopt
        exact (captureAvoidingSubstList_dual_iff S' α opts opt hmem).mp hopt
      · rintro h _ ⟨opt, hmem, rfl⟩
        rw [ChoiceOption.cont_dual]
        exact (captureAvoidingSubstList_dual_iff S' α opts opt hmem).mpr (h opt hmem)
  | .mu β body => by
      simp [SessionType.captureAvoidingSubst_dual_iff S' α body]
  | .var _ => Iff.rfl
  | .end => Iff.rfl

private theorem captureAvoidingSubstList_dual_iff [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var) :
    ∀ opts : List (ChoiceOption Clock Label Var BaseType),
      ∀ opt ∈ opts,
        opt.cont.dual.CaptureAvoidingSubst S'.dual α ↔ opt.cont.CaptureAvoidingSubst S' α
  | [], _, h => nomatch h
  | .mk _ _ _ _ _ S :: opts, opt, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact SessionType.captureAvoidingSubst_dual_iff S' α S
      · exact captureAvoidingSubstList_dual_iff S' α opts opt hmem

end

mutual

/-- Substitution $S[S'/\alpha]$ of a session type `S'` for free occurrences of recursion
variable `α` in `S`. -/
def SessionType.subst [DecidableEq Var] :
    SessionType Clock Label Var BaseType →
    SessionType Clock Label Var BaseType → Var → SessionType Clock Label Var BaseType
  | .choice opts, S', α => .choice (substList opts S' α)
  | .mu β body, S', α => if β = α then .mu β body else .mu β (body.subst S' α)
  | .var β, S', α => if β = α then S' else .var β
  | .end, _, _ => .end

/-- Substitution applied to the continuation of a single choice option. -/
def ChoiceOption.subst [DecidableEq Var] :
    ChoiceOption Clock Label Var BaseType →
    SessionType Clock Label Var BaseType → Var → ChoiceOption Clock Label Var BaseType
  | .mk d l T δ lam S, S', α => .mk d l T δ lam (S.subst S' α)

private def substList [DecidableEq Var] :
    List (ChoiceOption Clock Label Var BaseType) →
    SessionType Clock Label Var BaseType → Var →
    List (ChoiceOption Clock Label Var BaseType)
  | [], _, _ => []
  | opt :: opts, S', α => opt.subst S' α :: substList opts S' α

end

private lemma substList_eq_map [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var)
    (opts : List (ChoiceOption Clock Label Var BaseType)) :
    substList opts S' α = opts.map (fun opt ↦ opt.subst S' α) := by
  induction opts with
  | nil => rfl
  | cons opt opts ih => simp [substList, ih]

@[simp]
lemma SessionType.subst_choice [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var)
    (opts : List (ChoiceOption Clock Label Var BaseType)) :
    (SessionType.choice opts).subst S' α =
      .choice (opts.map (fun opt ↦ opt.subst S' α)) := by
  simp [SessionType.subst, substList_eq_map]

@[simp]
lemma SessionType.subst_mu [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α β : Var)
    (body : SessionType Clock Label Var BaseType) :
    (SessionType.mu β body).subst S' α =
      if β = α then .mu β body else .mu β (body.subst S' α) := by rfl

@[simp]
lemma SessionType.subst_var [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α β : Var) :
    (SessionType.var β : SessionType Clock Label Var BaseType).subst S' α =
      if β = α then S' else .var β := by rfl

@[simp]
lemma SessionType.subst_end [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var) :
    (SessionType.end : SessionType Clock Label Var BaseType).subst S' α = .end := by rfl

@[simp]
lemma ChoiceOption.subst_mk [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var)
    (d : Direction) (l : Label) (T : DataType Clock Label Var BaseType)
    (δ : ClockConstraint Clock) (lam : Finset Clock)
    (S : SessionType Clock Label Var BaseType) :
    (ChoiceOption.mk d l T δ lam S).subst S' α = .mk d l T δ lam (S.subst S' α) := by rfl

mutual

/-- Duality commutes with variable substitution:
$\overline{S[S'/\alpha]} = \overline{S}[\overline{S'}/\alpha]$. -/
theorem SessionType.subst_dual [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var) :
    ∀ S : SessionType Clock Label Var BaseType,
      (S.subst S' α).dual = S.dual.subst S'.dual α
  | .choice opts => by
      simp only [SessionType.subst_choice, SessionType.dual_choice, List.map_map]
      congr 1
      exact substList_dual S' α opts
  | .mu β body => by
      by_cases h : β = α <;> simp [h, SessionType.subst_dual S' α body]
  | .var β => by
      by_cases h : β = α <;> simp [h]
  | .end => by rfl

private theorem substList_dual [DecidableEq Var]
    (S' : SessionType Clock Label Var BaseType) (α : Var) :
    ∀ opts : List (ChoiceOption Clock Label Var BaseType),
      opts.map (ChoiceOption.dual ∘ fun opt ↦ opt.subst S' α) =
        opts.map ((fun opt ↦ opt.subst S'.dual α) ∘ ChoiceOption.dual)
  | [] => rfl
  | .mk d l T δ lam S :: opts => by
      simp [Function.comp_apply, SessionType.subst_dual S' α S, substList_dual S' α opts]

end

/-! ### Guardedness, Contractivity, and Pairwise Distinct Labels -/

/-- A recursion variable `α` is guarded in `S` if `α` does not appear unguarded at top level
under recursion binders without passing through a choice prefix. -/
def SessionType.IsGuarded [DecidableEq Var] (α : Var) :
    SessionType Clock Label Var BaseType → Prop
  | .choice _ => True
  | .mu β body => α = β ∨ body.IsGuarded α
  | .var β => α ≠ β
  | .end => True

@[simp]
lemma SessionType.isGuarded_choice [DecidableEq Var] (α : Var)
    (opts : List (ChoiceOption Clock Label Var BaseType)) :
    (SessionType.choice opts).IsGuarded α ↔ True := Iff.rfl

@[simp]
lemma SessionType.isGuarded_mu [DecidableEq Var] (α β : Var)
    (body : SessionType Clock Label Var BaseType) :
    (SessionType.mu β body).IsGuarded α ↔ α = β ∨ body.IsGuarded α := Iff.rfl

@[simp]
lemma SessionType.isGuarded_var [DecidableEq Var] (α β : Var) :
    (SessionType.var β : SessionType Clock Label Var BaseType).IsGuarded α ↔ α ≠ β := Iff.rfl

@[simp]
lemma SessionType.isGuarded_end [DecidableEq Var] (α : Var) :
    (SessionType.end : SessionType Clock Label Var BaseType).IsGuarded α ↔ True := Iff.rfl

mutual

/-- A timed session type is contractive if every recursion binder $\mu\alpha. S$ guards $\alpha$
in $S$ and every subterm (including delegated types) is contractive. -/
def SessionType.IsContractive [DecidableEq Var] :
    SessionType Clock Label Var BaseType → Prop
  | .choice opts => isContractiveList opts
  | .mu α body => body.IsGuarded α ∧ body.IsContractive
  | .var _ => True
  | .end => True

private def isContractiveList [DecidableEq Var] :
    List (ChoiceOption Clock Label Var BaseType) → Prop
  | [] => True
  | .mk _ _ T _ _ S :: opts =>
      dataTypeContractive T ∧ S.IsContractive ∧ isContractiveList opts

private def dataTypeContractive [DecidableEq Var] :
    DataType Clock Label Var BaseType → Prop
  | .base _ => True
  | .delegation _ S => S.IsContractive

end

@[simp]
lemma SessionType.isContractive_end [DecidableEq Var] :
    (SessionType.end : SessionType Clock Label Var BaseType).IsContractive ↔ True := Iff.rfl

@[simp]
lemma SessionType.isContractive_var [DecidableEq Var] (α : Var) :
    (SessionType.var α : SessionType Clock Label Var BaseType).IsContractive ↔ True := Iff.rfl

@[simp]
lemma SessionType.isContractive_mu [DecidableEq Var] (α : Var)
    (body : SessionType Clock Label Var BaseType) :
    (SessionType.mu α body).IsContractive ↔ body.IsGuarded α ∧ body.IsContractive := Iff.rfl

private lemma isContractiveList_iff [DecidableEq Var] :
    ∀ opts : List (ChoiceOption Clock Label Var BaseType),
      isContractiveList opts ↔
        ∀ opt ∈ opts,
          (∀ δ S', opt.payload = .delegation δ S' → S'.IsContractive) ∧
            opt.cont.IsContractive
  | [] => by simp [isContractiveList]
  | .mk d l T δ lam S :: opts => by
      simp only [isContractiveList, isContractiveList_iff opts, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hT, hS, hrest⟩
        refine ⟨⟨?_, hS⟩, hrest⟩
        intro δ' S' hEq
        subst hEq
        exact hT
      · rintro ⟨⟨hT, hS⟩, hrest⟩
        refine ⟨?_, hS, hrest⟩
        cases T with
        | base _ => trivial
        | delegation δ' S' => exact hT δ' S' rfl

@[simp]
theorem SessionType.isContractive_choice [DecidableEq Var]
    (opts : List (ChoiceOption Clock Label Var BaseType)) :
    (SessionType.choice opts).IsContractive ↔
      ∀ opt ∈ opts,
        (∀ δ S', opt.payload = .delegation δ S' → S'.IsContractive) ∧
          opt.cont.IsContractive :=
  isContractiveList_iff opts

mutual

/-- Predicate asserting that every choice construct in a session type (and its delegated types)
has pairwise distinct branch labels and is non-empty. -/
def SessionType.HasDistinctLabels : SessionType Clock Label Var BaseType → Prop
  | .choice opts => (opts.map ChoiceOption.label).Nodup ∧ hasDistinctLabelsList opts
  | .mu _ body => body.HasDistinctLabels
  | .var _ => True
  | .end => True

private def hasDistinctLabelsList : List (ChoiceOption Clock Label Var BaseType) → Prop
  | [] => True
  | .mk _ _ T _ _ S :: opts =>
      dataTypeDistinctLabels T ∧ S.HasDistinctLabels ∧ hasDistinctLabelsList opts

private def dataTypeDistinctLabels : DataType Clock Label Var BaseType → Prop
  | .base _ => True
  | .delegation _ S => S.HasDistinctLabels

end

@[simp]
lemma SessionType.hasDistinctLabels_end :
    (SessionType.end : SessionType Clock Label Var BaseType).HasDistinctLabels ↔ True := Iff.rfl

@[simp]
lemma SessionType.hasDistinctLabels_var (α : Var) :
    (SessionType.var α : SessionType Clock Label Var BaseType).HasDistinctLabels ↔ True := Iff.rfl

@[simp]
lemma SessionType.hasDistinctLabels_mu (α : Var)
    (body : SessionType Clock Label Var BaseType) :
    (SessionType.mu α body).HasDistinctLabels ↔ body.HasDistinctLabels := Iff.rfl

private lemma hasDistinctLabelsList_iff :
    ∀ opts : List (ChoiceOption Clock Label Var BaseType),
      hasDistinctLabelsList opts ↔
        ∀ opt ∈ opts,
          (∀ δ S', opt.payload = .delegation δ S' → S'.HasDistinctLabels) ∧
            opt.cont.HasDistinctLabels
  | [] => by simp [hasDistinctLabelsList]
  | .mk d l T δ lam S :: opts => by
      simp only [hasDistinctLabelsList, hasDistinctLabelsList_iff opts, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨hT, hS, hrest⟩
        refine ⟨⟨?_, hS⟩, hrest⟩
        intro δ' S' hEq
        subst hEq
        exact hT
      · rintro ⟨⟨hT, hS⟩, hrest⟩
        refine ⟨?_, hS, hrest⟩
        cases T with
        | base _ => trivial
        | delegation δ' S' => exact hT δ' S' rfl

@[simp]
theorem SessionType.hasDistinctLabels_choice
    (opts : List (ChoiceOption Clock Label Var BaseType)) :
    (SessionType.choice opts).HasDistinctLabels ↔
      (opts.map ChoiceOption.label).Nodup ∧
        ∀ opt ∈ opts,
          (∀ δ S', opt.payload = .delegation δ S' → S'.HasDistinctLabels) ∧
            opt.cont.HasDistinctLabels := by
  simp [SessionType.HasDistinctLabels, hasDistinctLabelsList_iff]

/-! ### Unfold Equivalence -/

/-- Unfold equivalence $S_1 \equiv_{\mathrm{unfold}} S_2$: the smallest congruence equivalence
relation identifying recursive types $\mu\alpha. S$ with their capture-avoiding unfoldings
$S[\mu\alpha. S / \alpha]$. -/
inductive SessionType.UnfoldEquiv [DecidableEq Var] :
    SessionType Clock Label Var BaseType → SessionType Clock Label Var BaseType → Prop
  | refl (S : SessionType Clock Label Var BaseType) : SessionType.UnfoldEquiv S S
  | symm {S₁ S₂ : SessionType Clock Label Var BaseType} :
      SessionType.UnfoldEquiv S₁ S₂ → SessionType.UnfoldEquiv S₂ S₁
  | trans {S₁ S₂ S₃ : SessionType Clock Label Var BaseType} :
      SessionType.UnfoldEquiv S₁ S₂ →
      SessionType.UnfoldEquiv S₂ S₃ →
      SessionType.UnfoldEquiv S₁ S₃
  | unfold (α : Var) (body : SessionType Clock Label Var BaseType) :
      body.CaptureAvoidingSubst (.mu α body) α →
      SessionType.UnfoldEquiv (.mu α body) (body.subst (.mu α body) α)
  | muCongr (α : Var) {S₁ S₂ : SessionType Clock Label Var BaseType} :
      SessionType.UnfoldEquiv S₁ S₂ →
      SessionType.UnfoldEquiv (.mu α S₁) (.mu α S₂)
  | choiceCongr {opts₁ opts₂ : List (ChoiceOption Clock Label Var BaseType)} :
      opts₁.length = opts₂.length →
      (∀ (i : ℕ) (h₁ : i < opts₁.length) (h₂ : i < opts₂.length),
        (opts₁[i]).dir = (opts₂[i]).dir ∧
        (opts₁[i]).label = (opts₂[i]).label ∧
        (opts₁[i]).payload = (opts₂[i]).payload ∧
        (opts₁[i]).guard = (opts₂[i]).guard ∧
        (opts₁[i]).resets = (opts₂[i]).resets) →
      (∀ (i : ℕ) (h₁ : i < opts₁.length) (h₂ : i < opts₂.length),
        SessionType.UnfoldEquiv (opts₁[i]).cont (opts₂[i]).cont) →
      SessionType.UnfoldEquiv (.choice opts₁) (.choice opts₂)

/-- Unfold equivalence is preserved by type duality. -/
theorem SessionType.UnfoldEquiv.dual [DecidableEq Var]
    {S₁ S₂ : SessionType Clock Label Var BaseType}
    (h : SessionType.UnfoldEquiv S₁ S₂) :
    SessionType.UnfoldEquiv S₁.dual S₂.dual := by
  induction h with
  | refl S => exact .refl S.dual
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | unfold α body hca =>
      rw [SessionType.dual_mu, SessionType.subst_dual]
      apply SessionType.UnfoldEquiv.unfold
      rw [← SessionType.dual_mu]
      exact (SessionType.captureAvoidingSubst_dual_iff (.mu α body) α body).mpr hca
  | muCongr α _ ih =>
      exact .muCongr α ih
  | @choiceCongr opts₁ opts₂ hlen hfields _ ih =>
      simp only [SessionType.dual_choice]
      apply SessionType.UnfoldEquiv.choiceCongr
      · simpa using hlen
      · intro i h₁ h₂
        have h₁' : i < opts₁.length := by simpa using h₁
        have h₂' : i < opts₂.length := by simpa using h₂
        rcases hfields i h₁' h₂' with ⟨hd, hl, hp, hg, hr⟩
        simp [hd, hl, hp, hg, hr]
      · intro i h₁ h₂
        have h₁' : i < opts₁.length := by simpa using h₁
        have h₂' : i < opts₂.length := by simpa using h₂
        simpa using ih i h₁' h₂'

end TimedSession
