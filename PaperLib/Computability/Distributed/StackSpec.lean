module

public import PaperLib.Computability.Distributed.Linearizability
public import Mathlib.Logic.Relation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Concurrent Stack Specifications

This module formalizes operations, outputs, and four complementary specifications for concurrent
LIFO stacks over concurrent execution histories:

1. **State-based sequential specification**: `StackStep` and `stackSeqSpec`, modeling a stack as
   a `List Val` with deterministic push, non-empty pop, and empty pop transitions.
2. **History-based sequential specification**: `StackSeqHistoryAxioms`, capturing LIFO ordering,
   pop uniqueness, past dependence, and return-value conditions in terms of real-time precedence
   and a push-to-pop visibility relation.
3. **Concurrent visibility-style specification**: `StackVisAxiomsOn` and `StackVisAxioms`,
   formulated via a visibility relation `vis`, a separation relation `sep`, the reflexive closure
   `sepRefl`, and the postcondition predicate `stackPostPred`.
4. **Total-order stack properties**: `StackTotalOrderProps` and `stackPostPredTotal`, expressing
   LIFO ordering, push/pop uniqueness, and return completion relative to a linear order on a
   subset of events.

## Main definitions

* `Distributed.Stack.StackOp`, `Distributed.Stack.StackOut`: stack operations and return values.
* `Distributed.Stack.isPushEvent`, `Distributed.Stack.isPopEvent`,
  `Distributed.Stack.pushInput`: event-level push/pop predicates on concurrent histories.
* `Distributed.Stack.StackStep`, `Distributed.Stack.stackSeqSpec`: state-based sequential stack
  specification.
* `Distributed.Stack.StackSeqHistoryAxioms`: history-based sequential stack axioms.
* `Distributed.Stack.sepRefl`, `Distributed.Stack.stackPostPred`,
  `Distributed.Stack.StackVisAxiomsOn`, `Distributed.Stack.StackVisAxioms`: concurrent
  visibility-style stack specification.
* `Distributed.Stack.stackPostPredTotal`, `Distributed.Stack.StackTotalOrderProps`: total-order
  stack specification properties.

## Main results

* `Distributed.Stack.stackStep_deterministic`: the state-based sequential stack transition
  relation is deterministic.
* `Distributed.Stack.exists_stackVisAxioms_witness`: a concrete three-event history witnessing
  joint satisfiability of `StackSeqHistoryAxioms` and `StackVisAxioms`.
* `Distributed.Stack.exists_stackTotalOrderProps_witness`: a concrete three-event history
  witnessing satisfiability of `StackTotalOrderProps`.
-/

public section

namespace Distributed.Stack

universe u v

/-! ### Stack operations and outputs -/

/-- Operations supported by a LIFO stack carrying elements of type `Val`. -/
inductive StackOp (Val : Type u)
  /-- Push a value onto the top of the stack. -/
  | push (v : Val)
  /-- Pop the top value from the stack. -/
  | pop
  deriving DecidableEq

/-- Return outputs produced by operations on a LIFO stack carrying elements of type `Val`. -/
inductive StackOut (Val : Type u)
  /-- Unit acknowledgement returned by a push operation. -/
  | unit
  /-- Empty-stack indicator returned by a pop on an empty stack. -/
  | empty
  /-- Element returned by a pop on a non-empty stack. -/
  | val (v : Val)
  deriving DecidableEq

namespace StackOp

/-- Predicate asserting that a stack operation is a push. -/
def isPush {Val : Type u} : StackOp Val → Prop
  | .push _ => True
  | .pop => False

/-- Predicate asserting that a stack operation is a pop. -/
def isPop {Val : Type u} : StackOp Val → Prop
  | .push _ => False
  | .pop => True

/-- Optional payload carried by a push operation (`none` for pop). -/
def pushVal {Val : Type u} : StackOp Val → Option Val
  | .push v => some v
  | .pop => none

/-- Definitional unfolding of `StackOp.isPush`. -/
theorem isPush_def {Val : Type u} (o : StackOp Val) :
    o.isPush = match o with | .push _ => True | .pop => False := by
  cases o <;> rfl

/-- Definitional unfolding of `StackOp.isPop`. -/
theorem isPop_def {Val : Type u} (o : StackOp Val) :
    o.isPop = match o with | .push _ => False | .pop => True := by
  cases o <;> rfl

/-- Definitional unfolding of `StackOp.pushVal`. -/
theorem pushVal_def {Val : Type u} (o : StackOp Val) :
    o.pushVal = match o with | .push v => some v | .pop => none := by
  cases o <;> rfl

/-- Every `push` operation satisfies `isPush`. -/
@[simp]
theorem isPush_push {Val : Type u} (v : Val) : (StackOp.push v).isPush :=
  trivial

/-- The `pop` operation does not satisfy `isPush`. -/
@[simp]
theorem isPush_pop {Val : Type u} : ¬ (StackOp.pop : StackOp Val).isPush :=
  id

/-- A `push` operation does not satisfy `isPop`. -/
@[simp]
theorem isPop_push {Val : Type u} (v : Val) : ¬ (StackOp.push v).isPop :=
  id

/-- The `pop` operation satisfies `isPop`. -/
@[simp]
theorem isPop_pop {Val : Type u} : (StackOp.pop : StackOp Val).isPop :=
  trivial

/-- `pushVal` on `StackOp.push v` returns `some v`. -/
@[simp]
theorem pushVal_push {Val : Type u} (v : Val) : (StackOp.push v).pushVal = some v := by
  rfl

/-- `pushVal` on `StackOp.pop` returns `none`. -/
@[simp]
theorem pushVal_pop {Val : Type u} : (StackOp.pop : StackOp Val).pushVal = none := by
  rfl

/-- A stack operation satisfies `isPush` if and only if it equals `StackOp.push v` for some `v`. -/
theorem isPush_iff_exists {Val : Type u} (o : StackOp Val) :
    o.isPush ↔ ∃ v, o = .push v := by
  cases o with
  | push v => exact ⟨fun _ => ⟨v, rfl⟩, fun _ => trivial⟩
  | pop => exact ⟨False.elim, fun ⟨_, h⟩ => by cases h⟩

/-- A stack operation satisfies `isPop` if and only if it equals `StackOp.pop`. -/
theorem isPop_iff_eq {Val : Type u} (o : StackOp Val) :
    o.isPop ↔ o = .pop := by
  cases o with
  | push _ => exact ⟨False.elim, fun h => by cases h⟩
  | pop => exact ⟨fun _ => rfl, fun _ => trivial⟩

/-- Every stack operation is either a push or a pop. -/
theorem isPush_or_isPop {Val : Type u} (o : StackOp Val) : o.isPush ∨ o.isPop := by
  cases o with
  | push _ => exact Or.inl trivial
  | pop => exact Or.inr trivial

/-- No stack operation is simultaneously a push and a pop. -/
theorem not_isPush_and_isPop {Val : Type u} (o : StackOp Val) : ¬ (o.isPush ∧ o.isPop) := by
  cases o with
  | push _ => rintro ⟨_, h⟩; exact h
  | pop => rintro ⟨h, _⟩; exact h

end StackOp

/-! ### Event-level stack predicates -/

section EventPredicates

variable {Ev : Type u} {Val : Type v}

/-- Event `e` in history `H` invokes a stack push operation. -/
def isPushEvent (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (e : Ev) : Prop :=
  (H.op e).isPush

/-- Event `e` in history `H` invokes a stack pop operation. -/
def isPopEvent (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (e : Ev) : Prop :=
  (H.op e).isPop

/-- Optional pushed value of event `e` in history `H` (`none` if `e` is a pop). -/
def pushInput (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (e : Ev) : Option Val :=
  (H.op e).pushVal

/-- Definitional unfolding of `isPushEvent`. -/
theorem isPushEvent_def (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (e : Ev) :
    isPushEvent H e = (H.op e).isPush := by
  rfl

/-- Definitional unfolding of `isPopEvent`. -/
theorem isPopEvent_def (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (e : Ev) :
    isPopEvent H e = (H.op e).isPop := by
  rfl

/-- Definitional unfolding of `pushInput`. -/
theorem pushInput_def (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (e : Ev) :
    pushInput H e = (H.op e).pushVal := by
  rfl

/-- Event `e` is a push event if and only if its operation is `StackOp.push v` for some `v`. -/
theorem isPushEvent_iff_exists (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (e : Ev) :
    isPushEvent H e ↔ ∃ v, H.op e = .push v :=
  StackOp.isPush_iff_exists (H.op e)

/-- Event `e` is a pop event if and only if its operation is `StackOp.pop`. -/
theorem isPopEvent_iff (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (e : Ev) :
    isPopEvent H e ↔ H.op e = .pop :=
  StackOp.isPop_iff_eq (H.op e)

/-- An event with operation `StackOp.push v` is a push event. -/
theorem isPushEvent_of_op {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {e : Ev} {v : Val}
    (h : H.op e = .push v) : isPushEvent H e := by
  rw [isPushEvent_def, h]
  exact StackOp.isPush_push v

/-- An event with operation `StackOp.pop` is a pop event. -/
theorem isPopEvent_of_op {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {e : Ev}
    (h : H.op e = .pop) : isPopEvent H e := by
  rw [isPopEvent_def, h]
  exact StackOp.isPop_pop

/-- An event with operation `StackOp.push v` has `pushInput` equal to `some v`. -/
theorem pushInput_of_op_push {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {e : Ev}
    {v : Val} (h : H.op e = .push v) : pushInput H e = some v := by
  rw [pushInput_def, h]
  rfl

/-- An event with operation `StackOp.pop` has `pushInput` equal to `none`. -/
theorem pushInput_of_op_pop {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {e : Ev}
    (h : H.op e = .pop) : pushInput H e = none := by
  rw [pushInput_def, h]
  rfl

/-- Every event in a stack history is either a push event or a pop event. -/
theorem isPushEvent_or_isPopEvent (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (e : Ev) : isPushEvent H e ∨ isPopEvent H e :=
  StackOp.isPush_or_isPop (H.op e)

/-- No event in a stack history is simultaneously a push event and a pop event. -/
theorem not_isPushEvent_and_isPopEvent (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (e : Ev) : ¬ (isPushEvent H e ∧ isPopEvent H e) :=
  StackOp.not_isPush_and_isPop (H.op e)

end EventPredicates

/-! ### State-based sequential stack specification -/

/-- State-transition relation for a sequential LIFO stack represented as a `List Val` with the
top of the stack at the head of the list. -/
inductive StackStep {Val : Type u} : List Val → StackOp Val → StackOut Val → List Val → Prop
  /-- Popping a non-empty stack `v :: s` returns `StackOut.val v` and leaves `s`. -/
  | popVal (v : Val) (s : List Val) : StackStep (v :: s) .pop (.val v) s
  /-- Popping an empty stack returns `StackOut.empty` and leaves the stack empty. -/
  | popEmpty : StackStep [] .pop .empty []
  /-- Pushing `v` onto `s` returns `StackOut.unit` and produces `v :: s`. -/
  | push (v : Val) (s : List Val) : StackStep s (.push v) .unit (v :: s)

/-- State-based sequential specification of a LIFO stack starting from the empty list `[]`. -/
def stackSeqSpec (Val : Type u) : SequentialSpec (List Val) (StackOp Val) (StackOut Val) where
  init := []
  step := StackStep

/-- Definitional unfolding of `stackSeqSpec`. -/
theorem stackSeqSpec_def (Val : Type u) :
    stackSeqSpec Val = ⟨[], StackStep⟩ := by
  rfl

/-- The initial state of `stackSeqSpec` is the empty list. -/
@[simp]
theorem stackSeqSpec_init (Val : Type u) : (stackSeqSpec Val).init = [] := by
  rfl

/-- The transition relation of `stackSeqSpec` is `StackStep`. -/
@[simp]
theorem stackSeqSpec_step (Val : Type u) : (stackSeqSpec Val).step = StackStep := by
  rfl

/-- Characterization of `StackStep` for a `push` operation. -/
theorem stackStep_push_iff {Val : Type u} (s : List Val) (v : Val) (out : StackOut Val)
    (s' : List Val) :
    StackStep s (.push v) out s' ↔ out = .unit ∧ s' = v :: s := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact StackStep.push v s

/-- Characterization of `StackStep` for a `pop` on the empty stack. -/
theorem stackStep_pop_nil_iff {Val : Type u} (out : StackOut Val) (s' : List Val) :
    StackStep [] .pop out s' ↔ out = .empty ∧ s' = [] := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact StackStep.popEmpty

/-- Characterization of `StackStep` for a `pop` on a non-empty stack `v :: s`. -/
theorem stackStep_pop_cons_iff {Val : Type u} (v : Val) (s : List Val) (out : StackOut Val)
    (s' : List Val) :
    StackStep (v :: s) .pop out s' ↔ out = .val v ∧ s' = s := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact StackStep.popVal v s'

/-- The sequential stack transition relation `StackStep` is deterministic in both output and
resulting state. -/
theorem stackStep_deterministic {Val : Type u} {s : List Val} {o : StackOp Val}
    {out₁ out₂ : StackOut Val} {s₁' s₂' : List Val}
    (h₁ : StackStep s o out₁ s₁') (h₂ : StackStep s o out₂ s₂') :
    out₁ = out₂ ∧ s₁' = s₂' := by
  cases h₁ with
  | popVal v s =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | popEmpty =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | push v s =>
    cases h₂
    exact ⟨rfl, rfl⟩

/-! ### History-based sequential stack specification -/

/-- History-based sequential stack axioms for a concurrent history `H` and a visibility relation
`vis` linking push events to the pop events that remove their values. -/
structure StackSeqHistoryAxioms {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (vis : Ev → Ev → Prop) : Prop where
  /-- LIFO ordering: if push `u₂` occurs between push `u₁` and the pop `o₁` removing `u₁`,
  then some pop `o₂` removes `u₂` before `o₁`. -/
  lifo :
    ∀ u₁ u₂ o₁, isPushEvent H u₁ → isPushEvent H u₂ → isPopEvent H o₁ →
      vis u₁ o₁ → H.returnsBefore u₁ u₂ → H.returnsBefore u₂ o₁ →
      ∃ o₂, isPopEvent H o₂ ∧ vis u₂ o₂ ∧ H.returnsBefore o₂ o₁
  /-- Pop uniqueness: each push event is matched by at most one pop event. -/
  pop_uniqueness :
    ∀ u o₁ o₂, isPushEvent H u → isPopEvent H o₁ → isPopEvent H o₂ →
      vis u o₁ → vis u o₂ → o₁ = o₂
  /-- Past dependence: a pop can only remove a push that returned strictly earlier. -/
  past_dependence :
    ∀ u o, isPushEvent H u → isPopEvent H o → vis u o → H.returnsBefore u o
  /-- Non-empty pop: any pop returning `StackOut.val v` is matched to a push of `v`. -/
  nonempty_pop :
    ∀ o v, isPopEvent H o → H.output o = some (.val v) → ∃ u, H.op u = .push v ∧ vis u o
  /-- Empty pop: any push returning before an empty pop must already have been removed by an
  earlier pop. -/
  empty_pop :
    ∀ o₁, isPopEvent H o₁ → H.output o₁ = some .empty →
      ∀ u, isPushEvent H u → H.returnsBefore u o₁ →
      ∃ o₂, isPopEvent H o₂ ∧ vis u o₂ ∧ H.returnsBefore o₂ o₁
  /-- Pop output typing: a pop event never returns `StackOut.unit`. -/
  pop_not_unit :
    ∀ o, isPopEvent H o → H.output o ≠ some .unit
  /-- Push output: any terminated push returns `StackOut.unit`. -/
  push_out :
    ∀ u v, isPushEvent H u → H.output u = some v → v = .unit

/-! ### Concurrent visibility-style stack specification -/

/-- Reflexive closure of a binary separation relation `sep` on events. -/
def sepRefl {Ev : Type u} (sep : Ev → Ev → Prop) (x y : Ev) : Prop :=
  x = y ∨ sep x y

/-- Definitional unfolding of `sepRefl`. -/
theorem sepRefl_def {Ev : Type u} (sep : Ev → Ev → Prop) (x y : Ev) :
    sepRefl sep x y = (x = y ∨ sep x y) := by
  rfl

/-- Characterization of `sepRefl`. -/
@[simp]
theorem sepRefl_iff {Ev : Type u} (sep : Ev → Ev → Prop) (x y : Ev) :
    sepRefl sep x y ↔ x = y ∨ sep x y :=
  Iff.rfl

/-- `sepRefl` is reflexive. -/
theorem sepRefl_refl {Ev : Type u} (sep : Ev → Ev → Prop) (x : Ev) :
    sepRefl sep x x :=
  Or.inl rfl

/-- Postcondition predicate assigning admissible stack return values `v` to an event `x` over
a subset `D` relative to visibility `vis` and separation `sep`. -/
def stackPostPred {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis sep : Ev → Ev → Prop) (x : Ev) (v : StackOut Val) : Prop :=
  match H.op x, v with
  | .push _, .unit => True
  | .push _, _ => False
  | .pop, .val a => ∃ u ∈ D, H.op u = .push a ∧ vis u x
  | .pop, .empty =>
      ∀ u ∈ D, isPushEvent H u → ¬ sepRefl sep x u →
        ∃ o₂ ∈ D, isPopEvent H o₂ ∧ vis u o₂ ∧ sep o₂ x
  | .pop, .unit => False

/-- Definitional unfolding of `stackPostPred`. -/
theorem stackPostPred_def {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis sep : Ev → Ev → Prop) (x : Ev) (v : StackOut Val) :
    stackPostPred H D vis sep x v =
      match H.op x, v with
      | .push _, .unit => True
      | .push _, _ => False
      | .pop, .val a => ∃ u ∈ D, H.op u = .push a ∧ vis u x
      | .pop, .empty =>
          ∀ u ∈ D, isPushEvent H u → ¬ sepRefl sep x u →
            ∃ o₂ ∈ D, isPopEvent H o₂ ∧ vis u o₂ ∧ sep o₂ x
      | .pop, .unit => False := by
  rfl

/-- For a push event `x`, `stackPostPred` holds if and only if the output is `StackOut.unit`. -/
theorem stackPostPred_push_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis sep : Ev → Ev → Prop) {x : Ev} (hx : isPushEvent H x)
    (v : StackOut Val) :
    stackPostPred H D vis sep x v ↔ v = .unit := by
  rcases (isPushEvent_iff_exists H x).mp hx with ⟨a, ha⟩
  rw [stackPostPred_def, ha]
  cases v with
  | unit => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | empty => exact ⟨False.elim, fun h => by cases h⟩
  | val _ => exact ⟨False.elim, fun h => by cases h⟩

/-- For a pop event `x` and value output `StackOut.val a`, `stackPostPred` asserts the existence
of a matching push of `a` in `D` visible to `x`. -/
theorem stackPostPred_pop_val_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis sep : Ev → Ev → Prop) {x : Ev} (hx : isPopEvent H x) (a : Val) :
    stackPostPred H D vis sep x (.val a) ↔ ∃ u ∈ D, H.op u = .push a ∧ vis u x := by
  rw [stackPostPred_def, (isPopEvent_iff H x).mp hx]

/-- For a pop event `x` and output `StackOut.empty`, `stackPostPred` requires every push in `D`
not separated after `x` to be removed by a pop separated before `x`. -/
theorem stackPostPred_pop_empty_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis sep : Ev → Ev → Prop) {x : Ev} (hx : isPopEvent H x) :
    stackPostPred H D vis sep x .empty ↔
      ∀ u ∈ D, isPushEvent H u → ¬ sepRefl sep x u →
        ∃ o₂ ∈ D, isPopEvent H o₂ ∧ vis u o₂ ∧ sep o₂ x := by
  rw [stackPostPred_def, (isPopEvent_iff H x).mp hx]

/-- A pop event never satisfies `stackPostPred` with output `StackOut.unit`. -/
theorem stackPostPred_pop_unit_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis sep : Ev → Ev → Prop) {x : Ev} (hx : isPopEvent H x) :
    stackPostPred H D vis sep x .unit ↔ False := by
  rw [stackPostPred_def, (isPopEvent_iff H x).mp hx]

/-- Concurrent visibility-style stack axioms on a subset `D` of events relative to visibility
`vis` and separation `sep`. -/
structure StackVisAxiomsOn {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis sep : Ev → Ev → Prop) : Prop where
  /-- Concurrent LIFO: if pop `o₁` observes push `u₁` while push `u₂` is neither separated after
  `o₁` nor before `u₁`, then some pop `o₂` in `D` observes `u₂` with `sep o₂ o₁`. -/
  concurrent_lifo :
    ∀ u₁ ∈ D, ∀ u₂ ∈ D, ∀ o₁ ∈ D,
      isPushEvent H u₁ → isPushEvent H u₂ → isPopEvent H o₁ →
      vis u₁ o₁ → ¬ sepRefl sep o₁ u₂ → ¬ sepRefl sep u₂ u₁ →
      ∃ o₂ ∈ D, isPopEvent H o₂ ∧ vis u₂ o₂ ∧ sep o₂ o₁
  /-- Pop uniqueness on `D`: each push event in `D` is observed by at most one pop event in `D`. -/
  pop_uniqueness :
    ∀ u ∈ D, ∀ o₁ ∈ D, ∀ o₂ ∈ D,
      isPushEvent H u → isPopEvent H o₁ → isPopEvent H o₂ →
      vis u o₁ → vis u o₂ → o₁ = o₂
  /-- No future dependence: transitive constraint chains in `D` cannot run opposite to
  reflexive real-time precedence. -/
  no_future_dependence :
    ∀ x y : ↥D,
      Relation.TransGen (fun a b : ↥D => constraintRel vis sep a.1 b.1) x y →
      ¬ H.returnsBeforeEq y.1 x.1
  /-- Return completion: every event in `D` admits a postcondition-valid return value agreeing
  with its observed output whenever it has terminated. -/
  return_completion :
    ∀ x ∈ D, ∃ v : StackOut Val,
      stackPostPred H D vis sep x v ∧ (x ∈ H.terminatedSet → H.output x = some v)

/-- Concurrent visibility-style stack axioms specialized to the downward closure of terminated
events under `constraintRel vis sep`. -/
def StackVisAxioms {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (vis sep : Ev → Ev → Prop) : Prop :=
  StackVisAxiomsOn H (H.closedSet (constraintRel vis sep)) vis sep

/-- Definitional unfolding of `StackVisAxioms`. -/
theorem StackVisAxioms_def {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (vis sep : Ev → Ev → Prop) :
    StackVisAxioms H vis sep =
      StackVisAxiomsOn H (H.closedSet (constraintRel vis sep)) vis sep := by
  rfl

/-- Characterization of `StackVisAxioms`. -/
@[simp]
theorem StackVisAxioms_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (vis sep : Ev → Ev → Prop) :
    StackVisAxioms H vis sep ↔
      StackVisAxiomsOn H (H.closedSet (constraintRel vis sep)) vis sep :=
  Iff.rfl

/-! ### Total-order stack properties -/

/-- Postcondition predicate assigning admissible stack return values `v` to an event `x` in `D`
relative to a visibility relation `vis` and a linear order `L` on `↥D`. -/
def stackPostPredTotal {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis : Ev → Ev → Prop) (L : LinearOrder ↥D)
    (x : ↥D) (v : StackOut Val) : Prop :=
  match H.op x.1, v with
  | .push _, .unit => True
  | .push _, _ => False
  | .pop, .val a => ∃ u : ↥D, H.op u.1 = .push a ∧ vis u.1 x.1
  | .pop, .empty =>
      ∀ u : ↥D, isPushEvent H u.1 → L.lt u x →
        ∃ o₂ : ↥D, isPopEvent H o₂.1 ∧ vis u.1 o₂.1 ∧ L.lt o₂ x
  | .pop, .unit => False

/-- Definitional unfolding of `stackPostPredTotal`. -/
theorem stackPostPredTotal_def {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis : Ev → Ev → Prop) (L : LinearOrder ↥D)
    (x : ↥D) (v : StackOut Val) :
    stackPostPredTotal H D vis L x v =
      match H.op x.1, v with
      | .push _, .unit => True
      | .push _, _ => False
      | .pop, .val a => ∃ u : ↥D, H.op u.1 = .push a ∧ vis u.1 x.1
      | .pop, .empty =>
          ∀ u : ↥D, isPushEvent H u.1 → L.lt u x →
            ∃ o₂ : ↥D, isPopEvent H o₂.1 ∧ vis u.1 o₂.1 ∧ L.lt o₂ x
      | .pop, .unit => False := by
  rfl

/-- For a push event `x` in `↥D`, `stackPostPredTotal` holds if and only if `v = StackOut.unit`. -/
theorem stackPostPredTotal_push_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis : Ev → Ev → Prop) (L : LinearOrder ↥D)
    {x : ↥D} (hx : isPushEvent H x.1) (v : StackOut Val) :
    stackPostPredTotal H D vis L x v ↔ v = .unit := by
  rcases (isPushEvent_iff_exists H x.1).mp hx with ⟨a, ha⟩
  rw [stackPostPredTotal_def, ha]
  cases v with
  | unit => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | empty => exact ⟨False.elim, fun h => by cases h⟩
  | val _ => exact ⟨False.elim, fun h => by cases h⟩

/-- For a pop event `x` in `↥D` and output `StackOut.val a`, `stackPostPredTotal` asserts the
existence of a matching push of `a` in `↥D` visible to `x`. -/
theorem stackPostPredTotal_pop_val_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis : Ev → Ev → Prop) (L : LinearOrder ↥D)
    {x : ↥D} (hx : isPopEvent H x.1) (a : Val) :
    stackPostPredTotal H D vis L x (.val a) ↔ ∃ u : ↥D, H.op u.1 = .push a ∧ vis u.1 x.1 := by
  rw [stackPostPredTotal_def, (isPopEvent_iff H x.1).mp hx]

/-- For a pop event `x` in `↥D` and output `StackOut.empty`, `stackPostPredTotal` requires every
earlier push in `L` to be matched by an earlier pop in `L`. -/
theorem stackPostPredTotal_pop_empty_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis : Ev → Ev → Prop) (L : LinearOrder ↥D)
    {x : ↥D} (hx : isPopEvent H x.1) :
    stackPostPredTotal H D vis L x .empty ↔
      ∀ u : ↥D, isPushEvent H u.1 → L.lt u x →
        ∃ o₂ : ↥D, isPopEvent H o₂.1 ∧ vis u.1 o₂.1 ∧ L.lt o₂ x := by
  rw [stackPostPredTotal_def, (isPopEvent_iff H x.1).mp hx]

/-- A pop event in `↥D` never satisfies `stackPostPredTotal` with output `StackOut.unit`. -/
theorem stackPostPredTotal_pop_unit_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis : Ev → Ev → Prop) (L : LinearOrder ↥D)
    {x : ↥D} (hx : isPopEvent H x.1) :
    stackPostPredTotal H D vis L x .unit ↔ False := by
  rw [stackPostPredTotal_def, (isPopEvent_iff H x.1).mp hx]

/-- Total-order stack properties for a subset `D` of events equipped with a visibility relation
`vis` and a linear order `L` on `↥D`. -/
structure StackTotalOrderProps {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    (D : Set Ev) (vis : Ev → Ev → Prop) (L : LinearOrder ↥D) : Prop where
  /-- Total-order LIFO: if push `u₂` lies strictly between push `u₁` and the pop `o₁` removing
  `u₁`, then some pop `o₂` removes `u₂` strictly before `o₁`. -/
  lifo :
    ∀ u₁ u₂ o₁ : ↥D,
      isPushEvent H u₁.1 → isPushEvent H u₂.1 → isPopEvent H o₁.1 →
      vis u₁.1 o₁.1 → L.lt u₁ u₂ → L.lt u₂ o₁ →
      ∃ o₂ : ↥D, isPopEvent H o₂.1 ∧ vis u₂.1 o₂.1 ∧ L.lt o₂ o₁
  /-- Pop uniqueness: each push event in `↥D` is observed by at most one pop event in `↥D`. -/
  pop_uniqueness :
    ∀ u o₁ o₂ : ↥D,
      isPushEvent H u.1 → isPopEvent H o₁.1 → isPopEvent H o₂.1 →
      vis u.1 o₁.1 → vis u.1 o₂.1 → o₁ = o₂
  /-- Push uniqueness: each pop event in `↥D` observes at most one push event in `↥D`. -/
  push_uniqueness :
    ∀ u₁ u₂ o : ↥D,
      isPushEvent H u₁.1 → isPushEvent H u₂.1 → isPopEvent H o.1 →
      vis u₁.1 o.1 → vis u₂.1 o.1 → u₁ = u₂
  /-- Return completion: every event in `↥D` admits a `stackPostPredTotal`-valid return value
  agreeing with its observed output whenever it has terminated. -/
  return_completion :
    ∀ x : ↥D, ∃ v : StackOut Val,
      stackPostPredTotal H D vis L x v ∧ (x.1 ∈ H.terminatedSet → H.output x.1 = some v)

/-! ### Non-vacuity witnesses -/

/-- Canonical three-event sequential stack history: event `0` pushes `v` during `[0, 1]`,
event `1` pops `val v` during `[2, 3]`, and event `2` pops `empty` during `[4, 5]`. -/
private def witnessHistory {Val : Type u} (v : Val) :
    ConcurrentHistory (Fin 3) (StackOp Val) (StackOut Val) where
  op := ![.push v, .pop, .pop]
  startTime := ![0, 2, 4]
  endTime := ![some 1, some 3, some 5]
  output := ![some .unit, some (.val v), some .empty]
  start_le_end := by
    intro e t ht
    fin_cases e <;> simp at ht ⊢ <;> omega
  output_isSome_iff := by
    intro e
    fin_cases e <;> simp

private def witnessVis : Fin 3 → Fin 3 → Prop :=
  fun a b => a = 0 ∧ b = 1

private def witnessSep : Fin 3 → Fin 3 → Prop :=
  fun a b => a < b

private theorem witness_isPush_eq_zero {Val : Type u} (v : Val) {e : Fin 3}
    (h : isPushEvent (witnessHistory v) e) : e = 0 := by
  fin_cases e
  · rfl
  · exact False.elim h
  · exact False.elim h

private theorem witness_returnsBefore_lt {Val : Type u} (v : Val) {a b : Fin 3}
    (h : (witnessHistory v).returnsBefore a b) : a < b := by
  rw [ConcurrentHistory.returnsBefore_iff] at h
  rcases h with ⟨t, hend, hlt⟩
  fin_cases a <;> fin_cases b <;> simp [witnessHistory] at hend hlt ⊢ <;> omega

private theorem witness_constraint_lt {a b : Fin 3}
    (h : constraintRel witnessVis witnessSep a b) : a < b := by
  rw [constraintRel_iff] at h
  rcases h with ⟨rfl, rfl⟩ | hlt
  · decide
  · exact hlt

private theorem witness_transGen_lt {D : Set (Fin 3)} {x y : ↥D}
    (h : Relation.TransGen (fun a b : ↥D => constraintRel witnessVis witnessSep a.1 b.1) x y) :
    x.1 < y.1 := by
  induction h with
  | single hab => exact witness_constraint_lt hab
  | tail _ hbc ih => exact lt_trans ih (witness_constraint_lt hbc)

private theorem witness_mem_closedSet {Val : Type u} (v : Val) (e : Fin 3) :
    e ∈ (witnessHistory v).closedSet (constraintRel witnessVis witnessSep) := by
  apply (witnessHistory v).terminatedSet_subset_closedSet
  rw [ConcurrentHistory.mem_terminatedSet_iff]
  fin_cases e <;> simp [witnessHistory]

/-- A concrete three-event stack execution (push `v`, non-empty pop returning `v`, empty pop)
jointly satisfies both `StackSeqHistoryAxioms` and `StackVisAxioms`. -/
theorem exists_stackVisAxioms_witness {Val : Type u} (v : Val) :
    ∃ (H : ConcurrentHistory (Fin 3) (StackOp Val) (StackOut Val))
      (vis sep : Fin 3 → Fin 3 → Prop),
      StackSeqHistoryAxioms H vis ∧ StackVisAxioms H vis sep := by
  refine ⟨witnessHistory v, witnessVis, witnessSep, ?_, ?_⟩
  · refine
      { lifo := ?_
        pop_uniqueness := ?_
        past_dependence := ?_
        nonempty_pop := ?_
        empty_pop := ?_
        pop_not_unit := ?_
        push_out := ?_ }
    · intro u₁ u₂ _ hu₁ hu₂ _ _ h₁₂ _
      have h1 : u₁ = 0 := witness_isPush_eq_zero v hu₁
      have h2 : u₂ = 0 := witness_isPush_eq_zero v hu₂
      subst h1; subst h2
      exact ((witnessHistory v).returnsBefore_irrefl 0 h₁₂).elim
    · intro _ o₁ o₂ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩
      exact h1.trans h2.symm
    · intro u o _ _ ⟨hu, ho⟩
      subst hu; subst ho
      exact (ConcurrentHistory.returnsBefore_iff _ _ _).mpr ⟨1, rfl, by simp [witnessHistory]⟩
    · intro o w _ hout
      fin_cases o
      · simp [witnessHistory] at hout
      · have hw : v = w := by simpa [witnessHistory] using hout
        subst hw
        exact ⟨0, rfl, rfl, rfl⟩
      · simp [witnessHistory] at hout
    · intro o₁ _ hout u hu _
      fin_cases o₁
      · simp [witnessHistory] at hout
      · simp [witnessHistory] at hout
      · have hu0 : u = 0 := witness_isPush_eq_zero v hu
        subst hu0
        exact ⟨1, StackOp.isPop_pop, ⟨rfl, rfl⟩,
          (ConcurrentHistory.returnsBefore_iff _ _ _).mpr ⟨3, rfl, by simp [witnessHistory]⟩⟩
    · intro o ho hout
      fin_cases o
      · exact ho
      · simp [witnessHistory] at hout
      · simp [witnessHistory] at hout
    · intro u w hu hout
      have hu0 : u = 0 := witness_isPush_eq_zero v hu
      subst hu0
      simpa [witnessHistory] using hout.symm
  · rw [StackVisAxioms_iff]
    refine
      { concurrent_lifo := ?_
        pop_uniqueness := ?_
        no_future_dependence := ?_
        return_completion := ?_ }
    · intro u₁ _ u₂ _ _ _ hu₁ hu₂ _ _ _ hnot
      have h1 : u₁ = 0 := witness_isPush_eq_zero v hu₁
      have h2 : u₂ = 0 := witness_isPush_eq_zero v hu₂
      subst h1; subst h2
      exact (hnot (sepRefl_refl witnessSep 0)).elim
    · intro _ _ o₁ _ o₂ _ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩
      exact h1.trans h2.symm
    · intro x y hxy hyx
      have hlt : x.1 < y.1 := witness_transGen_lt hxy
      rw [ConcurrentHistory.returnsBeforeEq_iff] at hyx
      rcases hyx with heq | hrb
      · exact (ne_of_lt hlt) heq.symm
      · exact lt_asymm hlt (witness_returnsBefore_lt v hrb)
    · intro x _
      fin_cases x
      · refine ⟨.unit, ?_, fun _ => rfl⟩
        exact (stackPostPred_push_iff _ _ _ _ (isPushEvent_of_op rfl) .unit).mpr rfl
      · refine ⟨.val v, ?_, fun _ => rfl⟩
        exact (stackPostPred_pop_val_iff _ _ _ _ (isPopEvent_of_op rfl) v).mpr
          ⟨0, witness_mem_closedSet v 0, rfl, rfl, rfl⟩
      · refine ⟨.empty, ?_, fun _ => rfl⟩
        refine (stackPostPred_pop_empty_iff _ _ _ _ (isPopEvent_of_op rfl)).mpr ?_
        intro u _ hu _
        have hu0 : u = 0 := witness_isPush_eq_zero v hu
        subst hu0
        exact ⟨1, witness_mem_closedSet v 1, StackOp.isPop_pop, ⟨rfl, rfl⟩,
          by change (1 : Fin 3) < 2; decide⟩

/-- The same three-event stack execution equipped with the standard linear order on `Fin 3`
satisfies `StackTotalOrderProps`. -/
theorem exists_stackTotalOrderProps_witness {Val : Type u} (v : Val) :
    ∃ (H : ConcurrentHistory (Fin 3) (StackOp Val) (StackOut Val))
      (D : Set (Fin 3)) (vis : Fin 3 → Fin 3 → Prop) (L : LinearOrder ↥D),
      StackTotalOrderProps H D vis L := by
  let D : Set (Fin 3) := Set.univ
  let L : LinearOrder ↥D := inferInstance
  refine ⟨witnessHistory v, D, witnessVis, L, ?_⟩
  refine
    { lifo := ?_
      pop_uniqueness := ?_
      push_uniqueness := ?_
      return_completion := ?_ }
  · intro u₁ u₂ _ hu₁ hu₂ _ _ hlt _
    have h1 : u₁.1 = 0 := witness_isPush_eq_zero v hu₁
    have h2 : u₂.1 = 0 := witness_isPush_eq_zero v hu₂
    have heq : u₁ = u₂ := Subtype.ext (h1.trans h2.symm)
    exact (lt_irrefl u₁ (heq ▸ hlt)).elim
  · intro _ o₁ o₂ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩
    exact Subtype.ext (h1.trans h2.symm)
  · intro u₁ u₂ _ _ _ _ ⟨h1, _⟩ ⟨h2, _⟩
    exact Subtype.ext (h1.trans h2.symm)
  · rintro ⟨x, _⟩
    fin_cases x
    · refine ⟨.unit, ?_, fun _ => rfl⟩
      exact (stackPostPredTotal_push_iff _ _ _ _ (isPushEvent_of_op rfl) .unit).mpr rfl
    · refine ⟨.val v, ?_, fun _ => rfl⟩
      exact (stackPostPredTotal_pop_val_iff _ _ _ _ (isPopEvent_of_op rfl) v).mpr
        ⟨⟨0, trivial⟩, rfl, rfl, rfl⟩
    · refine ⟨.empty, ?_, fun _ => rfl⟩
      refine (stackPostPredTotal_pop_empty_iff _ _ _ _ (isPopEvent_of_op rfl)).mpr ?_
      intro u hu _
      have hu0 : u.1 = 0 := witness_isPush_eq_zero v hu
      exact ⟨⟨1, trivial⟩, StackOp.isPop_pop, ⟨hu0, rfl⟩,
        by change (1 : Fin 3) < 2; decide⟩

end Distributed.Stack
