module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Relation

/-!
# Concurrent Execution Histories and Linearizability

This module formalizes concurrent execution histories with partial return observations,
state-based sequential specifications, execution paths, and linearizability relative to
auxiliary causal constraint relations.

## Main definitions

* `Distributed.RelSome`, `Distributed.EqSome`: strict-definedness relation lifting and
  partial equality on `Option`.
* `Distributed.ConcurrentHistory`: a concurrent execution history assigning each event an
  operation, start time, optional end time, and optional output.
* `Distributed.ConcurrentHistory.returnsBefore`, `Distributed.ConcurrentHistory.returnsBeforeEq`:
  strict and reflexive real-time precedence relations induced by execution intervals.
* `Distributed.ConcurrentHistory.terminatedSet`, `Distributed.ConcurrentHistory.closedSet`:
  the set of completed events and its downward closure under a constraint relation.
* `Distributed.ConcurrentHistory.happensBeforeOn`,
  `Distributed.ConcurrentHistory.happensBeforeEqOn`: transitive happens-before relations on
  a subset of events.
* `Distributed.SequentialSpec`, `Distributed.ExecutionPath`: state-transition sequential
  specifications and finite valid execution traces, with `empty`, `snoc`, and `take`.
* `Distributed.MatchesPrefix`, `Distributed.SequentiallySound`,
  `Distributed.HistoryLinearizable`, `Distributed.ConcurrentImpl`,
  `Distributed.ConcurrentImpl.IsLinearizable`: linearizability definitions for concurrent
  histories and implementations.

## Main results

* `Distributed.ConcurrentHistory.returnsBefore_interval_order`: real-time precedence forms
  a $(2 + 2)$-free interval order.
* `Distributed.ConcurrentHistory.transGen_closedSet_iff`: on the downward-closed set
  `H.closedSet C`, the transitive closure of the restricted relation coincides with the
  ambient transitive closure.
* `Distributed.historyLinearizable_of_isEmpty`: any history on an empty event type is
  linearizable for every sequential specification.
-/

public section

namespace Distributed

universe u u' u'' v w

/-! ### Strict-definedness relation lifting on `Option` -/

/-- Strict-definedness lifting of a binary relation `R` to `Option`: both operands must be
`some` and their payloads must satisfy `R`. -/
def RelSome {α : Type u} {β : Type v} (R : α → β → Prop) (a : Option α) (b : Option β) : Prop :=
  ∃ x y, a = some x ∧ b = some y ∧ R x y

/-- Definitional unfolding of `RelSome`. -/
theorem RelSome_def {α : Type u} {β : Type v} (R : α → β → Prop)
    (a : Option α) (b : Option β) :
    RelSome R a b = ∃ x y, a = some x ∧ b = some y ∧ R x y := by
  rfl

/-- Characterization of `RelSome`. -/
theorem RelSome_iff {α : Type u} {β : Type v} (R : α → β → Prop)
    (a : Option α) (b : Option β) :
    RelSome R a b ↔ ∃ x y, a = some x ∧ b = some y ∧ R x y := Iff.rfl

/-- `RelSome` on two `some` values reduces to the underlying relation. -/
@[simp]
theorem RelSome_some_some {α : Type u} {β : Type v} (R : α → β → Prop) (x : α) (y : β) :
    RelSome R (some x) (some y) ↔ R x y := by
  rw [RelSome_iff]
  constructor
  · rintro ⟨x', y', hx, hy, hR⟩
    cases hx
    cases hy
    exact hR
  · intro hR
    exact ⟨x, y, rfl, rfl, hR⟩

/-- `RelSome` is false when the left operand is `none`. -/
@[simp]
theorem RelSome_none_left {α : Type u} {β : Type v} (R : α → β → Prop) (b : Option β) :
    ¬ RelSome R none b := by
  rw [RelSome_iff]
  rintro ⟨_, _, h, _, _⟩
  cases h

/-- `RelSome` is false when the right operand is `none`. -/
@[simp]
theorem RelSome_none_right {α : Type u} {β : Type v} (R : α → β → Prop) (a : Option α) :
    ¬ RelSome R a none := by
  rw [RelSome_iff]
  rintro ⟨_, _, _, h, _⟩
  cases h

/-- If `RelSome R a b` holds, then `a` is defined (`isSome`). -/
theorem RelSome.isSome_left {α : Type u} {β : Type v} {R : α → β → Prop}
    {a : Option α} {b : Option β} (h : RelSome R a b) : a.isSome := by
  rcases (RelSome_iff R a b).mp h with ⟨x, _, rfl, _, _⟩
  rfl

/-- If `RelSome R a b` holds, then `b` is defined (`isSome`). -/
theorem RelSome.isSome_right {α : Type u} {β : Type v} {R : α → β → Prop}
    {a : Option α} {b : Option β} (h : RelSome R a b) : b.isSome := by
  rcases (RelSome_iff R a b).mp h with ⟨_, y, _, rfl, _⟩
  rfl

/-- Monotonicity of `RelSome` in the underlying relation. -/
theorem RelSome.mono {α : Type u} {β : Type v} {R S : α → β → Prop}
    {a : Option α} {b : Option β} (hRS : ∀ x y, R x y → S x y) (h : RelSome R a b) :
    RelSome S a b := by
  rcases (RelSome_iff R a b).mp h with ⟨x, y, ha, hb, hR⟩
  exact (RelSome_iff S a b).mpr ⟨x, y, ha, hb, hRS x y hR⟩

/-- Negation of `RelSome` expressed via universal quantification over `some` payloads. -/
theorem not_relSome_iff {α : Type u} {β : Type v} {R : α → β → Prop}
    {a : Option α} {b : Option β} :
    ¬ RelSome R a b ↔ ∀ x y, a = some x → b = some y → ¬ R x y := by
  rw [RelSome_iff]
  constructor
  · intro h x y ha hb hR
    exact h ⟨x, y, ha, hb, hR⟩
  · rintro h ⟨x, y, ha, hb, hR⟩
    exact h x y ha hb hR

/-- Strict-definedness equality on `Option`: both operands are `some` and equal. -/
def EqSome {α : Type u} (a b : Option α) : Prop :=
  RelSome Eq a b

/-- Definitional unfolding of `EqSome`. -/
theorem EqSome_def {α : Type u} (a b : Option α) :
    EqSome a b = RelSome Eq a b := by
  rfl

/-- Characterization of `EqSome`: both operands equal `some x` for a common `x`. -/
theorem EqSome_iff {α : Type u} (a b : Option α) :
    EqSome a b ↔ ∃ x, a = some x ∧ b = some x := by
  rw [EqSome_def, RelSome_iff]
  constructor
  · rintro ⟨x, y, ha, hb, rfl⟩
    exact ⟨x, ha, hb⟩
  · rintro ⟨x, ha, hb⟩
    exact ⟨x, x, ha, hb, rfl⟩

/-- `EqSome` on two `some` values reduces to equality of their payloads. -/
@[simp]
theorem EqSome_some_some {α : Type u} (x y : α) :
    EqSome (some x) (some y) ↔ x = y := by
  rw [EqSome_def, RelSome_some_some]

/-- `EqSome` is false when the left operand is `none`. -/
@[simp]
theorem EqSome_none_left {α : Type u} (b : Option α) :
    ¬ EqSome none b := by
  rw [EqSome_def]
  exact RelSome_none_left Eq b

/-- `EqSome` is false when the right operand is `none`. -/
@[simp]
theorem EqSome_none_right {α : Type u} (a : Option α) :
    ¬ EqSome a none := by
  rw [EqSome_def]
  exact RelSome_none_right Eq a

/-- Symmetry of `EqSome`. -/
theorem EqSome.symm {α : Type u} {a b : Option α} (h : EqSome a b) : EqSome b a := by
  rcases (EqSome_iff a b).mp h with ⟨x, ha, hb⟩
  exact (EqSome_iff b a).mpr ⟨x, hb, ha⟩

/-- Transitivity of `EqSome`. -/
theorem EqSome.trans {α : Type u} {a b c : Option α}
    (h₁ : EqSome a b) (h₂ : EqSome b c) : EqSome a c := by
  rcases (EqSome_iff a b).mp h₁ with ⟨x, ha, hb₁⟩
  rcases (EqSome_iff b c).mp h₂ with ⟨y, hb₂, hc⟩
  have hxy : x = y := Option.some.inj (hb₁.symm.trans hb₂)
  subst hxy
  exact (EqSome_iff a c).mpr ⟨x, ha, hc⟩

/-- `EqSome` implies equality of the underlying `Option` values. -/
theorem EqSome.eq {α : Type u} {a b : Option α} (h : EqSome a b) : a = b := by
  rcases (EqSome_iff a b).mp h with ⟨x, ha, hb⟩
  exact ha.trans hb.symm

/-- If `EqSome a b` holds, then `a` is defined (`isSome`). -/
theorem EqSome.isSome_left {α : Type u} {a b : Option α} (h : EqSome a b) : a.isSome :=
  RelSome.isSome_left h

/-- If `EqSome a b` holds, then `b` is defined (`isSome`). -/
theorem EqSome.isSome_right {α : Type u} {a b : Option α} (h : EqSome a b) : b.isSome :=
  RelSome.isSome_right h

/-! ### Concurrent execution histories -/

/-- A concurrent execution history assigning each event an invoked operation, a start
timestamp, an optional completion timestamp, and an optional return value. -/
structure ConcurrentHistory (Ev : Type u) (Op : Type v) (Out : Type w) where
  /-- Operation invoked by each event. -/
  op : Ev → Op
  /-- Invocation timestamp of each event. -/
  startTime : Ev → ℕ
  /-- Optional completion timestamp of each event (`none` if pending). -/
  endTime : Ev → Option ℕ
  /-- Optional return output of each event (`none` if pending). -/
  output : Ev → Option Out
  /-- Every completed event finishes no earlier than it started. -/
  start_le_end : ∀ e t, endTime e = some t → startTime e ≤ t
  /-- An event has a return output if and only if it has a completion timestamp. -/
  output_isSome_iff : ∀ e, (output e).isSome ↔ (endTime e).isSome

/-- Disjunction of a visibility relation and a separation relation on events. -/
def constraintRel {Ev : Type u} (vis sep : Ev → Ev → Prop) (x y : Ev) : Prop :=
  vis x y ∨ sep x y

/-- Definitional unfolding of `constraintRel`. -/
theorem constraintRel_def {Ev : Type u} (vis sep : Ev → Ev → Prop) (x y : Ev) :
    constraintRel vis sep x y = (vis x y ∨ sep x y) := by
  rfl

/-- Characterization of `constraintRel`. -/
@[simp]
theorem constraintRel_iff {Ev : Type u} (vis sep : Ev → Ev → Prop) (x y : Ev) :
    constraintRel vis sep x y ↔ vis x y ∨ sep x y := Iff.rfl

namespace ConcurrentHistory

variable {Ev : Type u} {Op : Type v} {Out : Type w}

/-- Event `x` strictly returns before event `y` starts. -/
def returnsBefore (H : ConcurrentHistory Ev Op Out) (x y : Ev) : Prop :=
  ∃ t, H.endTime x = some t ∧ t < H.startTime y

/-- Definitional unfolding of `ConcurrentHistory.returnsBefore`. -/
theorem returnsBefore_def (H : ConcurrentHistory Ev Op Out) (x y : Ev) :
    H.returnsBefore x y = ∃ t, H.endTime x = some t ∧ t < H.startTime y := by
  rfl

/-- Characterization of `ConcurrentHistory.returnsBefore`. -/
@[simp]
theorem returnsBefore_iff (H : ConcurrentHistory Ev Op Out) (x y : Ev) :
    H.returnsBefore x y ↔ ∃ t, H.endTime x = some t ∧ t < H.startTime y := Iff.rfl

/-- Reflexive closure of `ConcurrentHistory.returnsBefore`. -/
def returnsBeforeEq (H : ConcurrentHistory Ev Op Out) (x y : Ev) : Prop :=
  x = y ∨ H.returnsBefore x y

/-- Definitional unfolding of `ConcurrentHistory.returnsBeforeEq`. -/
theorem returnsBeforeEq_def (H : ConcurrentHistory Ev Op Out) (x y : Ev) :
    H.returnsBeforeEq x y = (x = y ∨ H.returnsBefore x y) := by
  rfl

/-- Characterization of `ConcurrentHistory.returnsBeforeEq`. -/
@[simp]
theorem returnsBeforeEq_iff (H : ConcurrentHistory Ev Op Out) (x y : Ev) :
    H.returnsBeforeEq x y ↔ x = y ∨ H.returnsBefore x y := Iff.rfl

/-- The set of events in `H` that have terminated (i.e. possess an end timestamp). -/
def terminatedSet (H : ConcurrentHistory Ev Op Out) : Set Ev :=
  {e | (H.endTime e).isSome}

/-- Definitional unfolding of `ConcurrentHistory.terminatedSet`. -/
theorem terminatedSet_def (H : ConcurrentHistory Ev Op Out) :
    H.terminatedSet = {e | (H.endTime e).isSome} := by
  rfl

/-- Membership characterization for `ConcurrentHistory.terminatedSet`. -/
@[simp]
theorem mem_terminatedSet_iff (H : ConcurrentHistory Ev Op Out) (e : Ev) :
    e ∈ H.terminatedSet ↔ (H.endTime e).isSome := Iff.rfl

/-- Downward closure of `H.terminatedSet` under a constraint relation `C`. -/
def closedSet (H : ConcurrentHistory Ev Op Out) (C : Ev → Ev → Prop) : Set Ev :=
  {e | ∃ t ∈ H.terminatedSet, Relation.ReflTransGen C e t}

/-- Definitional unfolding of `ConcurrentHistory.closedSet`. -/
theorem closedSet_def (H : ConcurrentHistory Ev Op Out) (C : Ev → Ev → Prop) :
    H.closedSet C = {e | ∃ t ∈ H.terminatedSet, Relation.ReflTransGen C e t} := by
  rfl

/-- Membership characterization for `ConcurrentHistory.closedSet`. -/
@[simp]
theorem mem_closedSet_iff (H : ConcurrentHistory Ev Op Out) (C : Ev → Ev → Prop) (e : Ev) :
    e ∈ H.closedSet C ↔ ∃ t ∈ H.terminatedSet, Relation.ReflTransGen C e t := Iff.rfl

/-- Transitive happens-before relation on a subset `D` of events generated by a constraint
relation `C` and real-time precedence `H.returnsBefore`. -/
def happensBeforeOn (H : ConcurrentHistory Ev Op Out) (D : Set Ev) (C : Ev → Ev → Prop) :
    ↥D → ↥D → Prop :=
  Relation.TransGen (fun x y : ↥D => C x.1 y.1 ∨ H.returnsBefore x.1 y.1)

/-- Definitional unfolding of `ConcurrentHistory.happensBeforeOn`. -/
theorem happensBeforeOn_def (H : ConcurrentHistory Ev Op Out) (D : Set Ev)
    (C : Ev → Ev → Prop) :
    H.happensBeforeOn D C =
      Relation.TransGen (fun x y : ↥D => C x.1 y.1 ∨ H.returnsBefore x.1 y.1) := by
  rfl

/-- Characterization of `ConcurrentHistory.happensBeforeOn`. -/
@[simp]
theorem happensBeforeOn_iff (H : ConcurrentHistory Ev Op Out) (D : Set Ev)
    (C : Ev → Ev → Prop) (x y : ↥D) :
    H.happensBeforeOn D C x y ↔
      Relation.TransGen (fun a b : ↥D => C a.1 b.1 ∨ H.returnsBefore a.1 b.1) x y := Iff.rfl

/-- Reflexive closure of `ConcurrentHistory.happensBeforeOn`. -/
def happensBeforeEqOn (H : ConcurrentHistory Ev Op Out) (D : Set Ev)
    (C : Ev → Ev → Prop) (x y : ↥D) : Prop :=
  x = y ∨ H.happensBeforeOn D C x y

/-- Definitional unfolding of `ConcurrentHistory.happensBeforeEqOn`. -/
theorem happensBeforeEqOn_def (H : ConcurrentHistory Ev Op Out) (D : Set Ev)
    (C : Ev → Ev → Prop) (x y : ↥D) :
    H.happensBeforeEqOn D C x y = (x = y ∨ H.happensBeforeOn D C x y) := by
  rfl

/-- Characterization of `ConcurrentHistory.happensBeforeEqOn`. -/
@[simp]
theorem happensBeforeEqOn_iff (H : ConcurrentHistory Ev Op Out) (D : Set Ev)
    (C : Ev → Ev → Prop) (x y : ↥D) :
    H.happensBeforeEqOn D C x y ↔ x = y ∨ H.happensBeforeOn D C x y := Iff.rfl

/-- Real-time precedence is irreflexive. -/
theorem returnsBefore_irrefl (H : ConcurrentHistory Ev Op Out) (x : Ev) :
    ¬ H.returnsBefore x x := by
  rintro ⟨t, hend, hlt⟩
  have hle := H.start_le_end x t hend
  omega

/-- Real-time precedence is transitive. -/
theorem returnsBefore_trans (H : ConcurrentHistory Ev Op Out) {x y z : Ev}
    (hxy : H.returnsBefore x y) (hyz : H.returnsBefore y z) : H.returnsBefore x z := by
  rcases hxy with ⟨tx, hx, htx⟩
  rcases hyz with ⟨ty, hy, hty⟩
  have hle := H.start_le_end y ty hy
  exact ⟨tx, hx, by omega⟩

/-- Real-time precedence is asymmetric. -/
theorem returnsBefore_asymm (H : ConcurrentHistory Ev Op Out) {x y : Ev}
    (hxy : H.returnsBefore x y) : ¬ H.returnsBefore y x :=
  fun hyx => H.returnsBefore_irrefl x (H.returnsBefore_trans hxy hyx)

/-- Real-time precedence satisfies the $(2 + 2)$-free interval-order property. -/
theorem returnsBefore_interval_order (H : ConcurrentHistory Ev Op Out) {w x y z : Ev}
    (hwx : H.returnsBefore w x) (hyz : H.returnsBefore y z) :
    H.returnsBefore w z ∨ H.returnsBefore y x := by
  rcases hwx with ⟨tw, hw, htw⟩
  rcases hyz with ⟨ty, hy, hty⟩
  by_cases h : tw ≤ ty
  · exact Or.inl ⟨tw, hw, by omega⟩
  · exact Or.inr ⟨ty, hy, by omega⟩

/-- Reflexive real-time precedence is reflexive. -/
theorem returnsBeforeEq_refl (H : ConcurrentHistory Ev Op Out) (x : Ev) :
    H.returnsBeforeEq x x :=
  Or.inl rfl

/-- Reflexive real-time precedence is transitive. -/
theorem returnsBeforeEq_trans (H : ConcurrentHistory Ev Op Out) {x y z : Ev}
    (hxy : H.returnsBeforeEq x y) (hyz : H.returnsBeforeEq y z) : H.returnsBeforeEq x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (H.returnsBefore_trans hxy hyz)

/-- Reflexive real-time precedence is antisymmetric. -/
theorem returnsBeforeEq_antisymm (H : ConcurrentHistory Ev Op Out) {x y : Ev}
    (hxy : H.returnsBeforeEq x y) (hyx : H.returnsBeforeEq y x) : x = y := by
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · exact (H.returnsBefore_asymm hxy hyx).elim

/-- An event belongs to `H.terminatedSet` if and only if it has a return output. -/
theorem mem_terminatedSet_iff_output_isSome (H : ConcurrentHistory Ev Op Out) (e : Ev) :
    e ∈ H.terminatedSet ↔ (H.output e).isSome :=
  (H.output_isSome_iff e).symm

/-- Every terminated event lies in `H.closedSet C`. -/
theorem terminatedSet_subset_closedSet (H : ConcurrentHistory Ev Op Out)
    (C : Ev → Ev → Prop) : H.terminatedSet ⊆ H.closedSet C :=
  fun e he => ⟨e, he, Relation.ReflTransGen.refl⟩

/-- `H.closedSet C` is downward closed under single `C`-steps. -/
theorem closedSet_downward_closed (H : ConcurrentHistory Ev Op Out) {C : Ev → Ev → Prop}
    {x y : Ev} (hx : x ∈ H.closedSet C) (hC : C y x) : y ∈ H.closedSet C := by
  rcases hx with ⟨t, ht, hxt⟩
  exact ⟨t, ht, Relation.ReflTransGen.head hC hxt⟩

/-- `H.closedSet C` is downward closed under `Relation.ReflTransGen C`. -/
theorem closedSet_downward_closed_reflTransGen (H : ConcurrentHistory Ev Op Out)
    {C : Ev → Ev → Prop} {x y : Ev} (hx : x ∈ H.closedSet C)
    (hC : Relation.ReflTransGen C y x) : y ∈ H.closedSet C := by
  rcases hx with ⟨t, ht, hxt⟩
  exact ⟨t, ht, hC.trans hxt⟩

/-- On the downward-closed set `H.closedSet C`, the transitive closure of the restricted
relation coincides with the ambient transitive closure of `C`. -/
theorem transGen_closedSet_iff (H : ConcurrentHistory Ev Op Out) (C : Ev → Ev → Prop)
    (x y : ↥(H.closedSet C)) :
    Relation.TransGen (fun a b : ↥(H.closedSet C) => C a.1 b.1) x y ↔
      Relation.TransGen C x.1 y.1 := by
  constructor
  · intro h
    induction h with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.tail ih hbc
  · intro h
    rcases x with ⟨u, hu⟩
    rcases y with ⟨v, hv⟩
    dsimp only at h
    induction h with
    | single huv => exact Relation.TransGen.single huv
    | tail hab hbc ih =>
      have hb : _ ∈ H.closedSet C := H.closedSet_downward_closed hv hbc
      exact Relation.TransGen.tail (ih hb) hbc

/-- `H.happensBeforeOn D C` is transitive. -/
theorem happensBeforeOn_trans (H : ConcurrentHistory Ev Op Out) {D : Set Ev}
    {C : Ev → Ev → Prop} {x y z : ↥D}
    (hxy : H.happensBeforeOn D C x y) (hyz : H.happensBeforeOn D C y z) :
    H.happensBeforeOn D C x z :=
  Relation.TransGen.trans hxy hyz

/-- `H.happensBeforeEqOn D C` is reflexive. -/
theorem happensBeforeEqOn_refl (H : ConcurrentHistory Ev Op Out) (D : Set Ev)
    (C : Ev → Ev → Prop) (x : ↥D) : H.happensBeforeEqOn D C x x :=
  Or.inl rfl

/-- `H.happensBeforeEqOn D C` is transitive. -/
theorem happensBeforeEqOn_trans (H : ConcurrentHistory Ev Op Out) {D : Set Ev}
    {C : Ev → Ev → Prop} {x y z : ↥D}
    (hxy : H.happensBeforeEqOn D C x y) (hyz : H.happensBeforeEqOn D C y z) :
    H.happensBeforeEqOn D C x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (H.happensBeforeOn_trans hxy hyz)

end ConcurrentHistory

/-! ### State-based sequential specifications and execution paths -/

/-- A state-based sequential specification with an initial state and a labeled transition
relation. -/
structure SequentialSpec (State : Type u) (Op : Type v) (Out : Type w) where
  /-- Initial state of the sequential object. -/
  init : State
  /-- Valid transition relation `step s o v s'` from state `s` to `s'` on operation `o`
  returning output `v`. -/
  step : State → Op → Out → State → Prop

/-- A valid finite sequential execution path of length `n` for a `SequentialSpec`. -/
structure ExecutionPath {State : Type u} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (n : ℕ) where
  /-- Sequence of `n + 1` states traversed by the execution. -/
  states : Fin (n + 1) → State
  /-- Sequence of `n` invoked operations. -/
  op : Fin n → Op
  /-- Sequence of `n` returned outputs. -/
  output : Fin n → Out
  /-- The execution starts in `spec.init`. -/
  init_eq : states 0 = spec.init
  /-- Every step satisfies `spec.step`. -/
  step_ok : ∀ i : Fin n, spec.step (states i.castSucc) (op i) (output i) (states i.succ)

namespace ExecutionPath

variable {State : Type u} {Op : Type v} {Out : Type w} {spec : SequentialSpec State Op Out}

/-- The empty execution path of length `0` staying at `spec.init`. -/
def empty (spec : SequentialSpec State Op Out) : ExecutionPath spec 0 where
  states := fun _ => spec.init
  op := Fin.elim0
  output := Fin.elim0
  init_eq := rfl
  step_ok := fun i => Fin.elim0 i

/-- Definitional unfolding of `ExecutionPath.empty`. -/
theorem empty_def (spec : SequentialSpec State Op Out) :
    ExecutionPath.empty spec =
      ⟨fun _ => spec.init, Fin.elim0, Fin.elim0, rfl, fun i => Fin.elim0 i⟩ := by
  rfl

/-- The sole state of the empty execution path is `spec.init`. -/
@[simp]
theorem empty_states (spec : SequentialSpec State Op Out) (i : Fin 1) :
    (ExecutionPath.empty spec).states i = spec.init := by
  rfl

/-- Append a single valid transition `(o, v, s')` to the end of an execution path. -/
def snoc {n : ℕ} (P : ExecutionPath spec n) (o : Op) (v : Out) (s' : State)
    (hstep : spec.step (P.states (Fin.last n)) o v s') : ExecutionPath spec (n + 1) where
  states := Fin.snoc P.states s'
  op := Fin.snoc P.op o
  output := Fin.snoc P.output v
  init_eq := by
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, P.init_eq]
  step_ok := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hsucc : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, hsucc, Fin.snoc_last]
      exact hstep
    · have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc]
      exact P.step_ok j

/-- Definitional unfolding of `ExecutionPath.snoc` on its fields. -/
theorem snoc_def {n : ℕ} (P : ExecutionPath spec n) (o : Op) (v : Out) (s' : State)
    (hstep : spec.step (P.states (Fin.last n)) o v s') :
    (P.snoc o v s' hstep).states = Fin.snoc P.states s' ∧
      (P.snoc o v s' hstep).op = Fin.snoc P.op o ∧
      (P.snoc o v s' hstep).output = Fin.snoc P.output v :=
  ⟨rfl, rfl, rfl⟩

/-- States of `P.snoc` on indices in the prefix agree with `P.states`. -/
@[simp]
theorem snoc_states_castSucc {n : ℕ} (P : ExecutionPath spec n) (o : Op) (v : Out) (s' : State)
    (hstep : spec.step (P.states (Fin.last n)) o v s') (i : Fin (n + 1)) :
    (P.snoc o v s' hstep).states i.castSucc = P.states i := by
  rw [(snoc_def P o v s' hstep).1, Fin.snoc_castSucc]

/-- The final state of `P.snoc` is the appended state `s'`. -/
@[simp]
theorem snoc_states_last {n : ℕ} (P : ExecutionPath spec n) (o : Op) (v : Out) (s' : State)
    (hstep : spec.step (P.states (Fin.last n)) o v s') :
    (P.snoc o v s' hstep).states (Fin.last (n + 1)) = s' := by
  rw [(snoc_def P o v s' hstep).1, Fin.snoc_last]

/-- Operations of `P.snoc` on indices in the prefix agree with `P.op`. -/
@[simp]
theorem snoc_op_castSucc {n : ℕ} (P : ExecutionPath spec n) (o : Op) (v : Out) (s' : State)
    (hstep : spec.step (P.states (Fin.last n)) o v s') (i : Fin n) :
    (P.snoc o v s' hstep).op i.castSucc = P.op i := by
  rw [(snoc_def P o v s' hstep).2.1, Fin.snoc_castSucc]

/-- The final operation of `P.snoc` is `o`. -/
@[simp]
theorem snoc_op_last {n : ℕ} (P : ExecutionPath spec n) (o : Op) (v : Out) (s' : State)
    (hstep : spec.step (P.states (Fin.last n)) o v s') :
    (P.snoc o v s' hstep).op (Fin.last n) = o := by
  rw [(snoc_def P o v s' hstep).2.1, Fin.snoc_last]

/-- Outputs of `P.snoc` on indices in the prefix agree with `P.output`. -/
@[simp]
theorem snoc_output_castSucc {n : ℕ} (P : ExecutionPath spec n) (o : Op) (v : Out) (s' : State)
    (hstep : spec.step (P.states (Fin.last n)) o v s') (i : Fin n) :
    (P.snoc o v s' hstep).output i.castSucc = P.output i := by
  rw [(snoc_def P o v s' hstep).2.2, Fin.snoc_castSucc]

/-- The final output of `P.snoc` is `v`. -/
@[simp]
theorem snoc_output_last {n : ℕ} (P : ExecutionPath spec n) (o : Op) (v : Out) (s' : State)
    (hstep : spec.step (P.states (Fin.last n)) o v s') :
    (P.snoc o v s' hstep).output (Fin.last n) = v := by
  rw [(snoc_def P o v s' hstep).2.2, Fin.snoc_last]

/-- Truncate an execution path of length `n` to a prefix of length `m ≤ n`. -/
def take {n : ℕ} (P : ExecutionPath spec n) (m : ℕ) (hm : m ≤ n) : ExecutionPath spec m where
  states := fun i => P.states (Fin.castLE (Nat.add_le_add_right hm 1) i)
  op := fun i => P.op (Fin.castLE hm i)
  output := fun i => P.output (Fin.castLE hm i)
  init_eq := by
    have h0 : Fin.castLE (Nat.add_le_add_right hm 1) (0 : Fin (m + 1)) = (0 : Fin (n + 1)) := rfl
    rw [h0, P.init_eq]
  step_ok := fun i => P.step_ok (Fin.castLE hm i)

/-- Definitional unfolding of `ExecutionPath.take` on its fields. -/
theorem take_def {n : ℕ} (P : ExecutionPath spec n) (m : ℕ) (hm : m ≤ n) :
    (P.take m hm).states = (fun i => P.states (Fin.castLE (Nat.add_le_add_right hm 1) i)) ∧
      (P.take m hm).op = (fun i => P.op (Fin.castLE hm i)) ∧
      (P.take m hm).output = (fun i => P.output (Fin.castLE hm i)) :=
  ⟨rfl, rfl, rfl⟩

/-- States of `P.take m hm` restrict `P.states` along `Fin.castLE`. -/
@[simp]
theorem take_states {n : ℕ} (P : ExecutionPath spec n) (m : ℕ) (hm : m ≤ n)
    (i : Fin (m + 1)) :
    (P.take m hm).states i = P.states (Fin.castLE (Nat.add_le_add_right hm 1) i) := by
  rfl

/-- Operations of `P.take m hm` restrict `P.op` along `Fin.castLE`. -/
@[simp]
theorem take_op {n : ℕ} (P : ExecutionPath spec n) (m : ℕ) (hm : m ≤ n) (i : Fin m) :
    (P.take m hm).op i = P.op (Fin.castLE hm i) := by
  rfl

/-- Outputs of `P.take m hm` restrict `P.output` along `Fin.castLE`. -/
@[simp]
theorem take_output {n : ℕ} (P : ExecutionPath spec n) (m : ℕ) (hm : m ≤ n) (i : Fin m) :
    (P.take m hm).output i = P.output (Fin.castLE hm i) := by
  rfl

end ExecutionPath

/-! ### Prefix matching, sequential soundness, and linearizability -/

/-- A length-`n` execution path matches the length-`n` prefix of an ordered enumeration `ord`
of `D` when every index has matching operation and agrees with every defined return value. -/
def MatchesPrefix {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    {spec : SequentialSpec State Op Out} (H : ConcurrentHistory Ev Op Out)
    {D : Set Ev} {N : ℕ} (ord : Fin N ≃ ↥D) {n : ℕ} (hn : n ≤ N)
    (P : ExecutionPath spec n) : Prop :=
  ∀ i : Fin n,
    let e := (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1
    P.op i = H.op e ∧ ∀ v, H.output e = some v → P.output i = v

/-- Definitional unfolding of `MatchesPrefix`. -/
theorem MatchesPrefix_def {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    {spec : SequentialSpec State Op Out} (H : ConcurrentHistory Ev Op Out)
    {D : Set Ev} {N : ℕ} (ord : Fin N ≃ ↥D) {n : ℕ} (hn : n ≤ N)
    (P : ExecutionPath spec n) :
    MatchesPrefix H ord hn P =
      ∀ i : Fin n,
        let e := (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1
        P.op i = H.op e ∧ ∀ v, H.output e = some v → P.output i = v := by
  rfl

/-- Characterization of `MatchesPrefix`. -/
@[simp]
theorem MatchesPrefix_iff {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    {spec : SequentialSpec State Op Out} (H : ConcurrentHistory Ev Op Out)
    {D : Set Ev} {N : ℕ} (ord : Fin N ≃ ↥D) {n : ℕ} (hn : n ≤ N)
    (P : ExecutionPath spec n) :
    MatchesPrefix H ord hn P ↔
      ∀ i : Fin n,
        let e := (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1
        P.op i = H.op e ∧ ∀ v, H.output e = some v → P.output i = v := Iff.rfl

/-- A linear order `L` on a finite subset `D` of events is sequentially sound with respect
to `spec` if there exists a valid execution path matching the sorted enumeration of `D`. -/
def SequentiallySound {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (H : ConcurrentHistory Ev Op Out)
    {D : Set Ev} [Fintype ↥D] (L : LinearOrder ↥D) : Prop :=
  ∃ P : ExecutionPath spec (Fintype.card ↥D),
    MatchesPrefix H (@Fintype.orderIsoFinOfCardEq ↥D L _ _ rfl).toEquiv le_rfl P

/-- Definitional unfolding of `SequentiallySound`. -/
theorem SequentiallySound_def {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (H : ConcurrentHistory Ev Op Out)
    {D : Set Ev} [Fintype ↥D] (L : LinearOrder ↥D) :
    SequentiallySound spec H L =
      ∃ P : ExecutionPath spec (Fintype.card ↥D),
        MatchesPrefix H (@Fintype.orderIsoFinOfCardEq ↥D L _ _ rfl).toEquiv le_rfl P := by
  rfl

/-- Characterization of `SequentiallySound`. -/
theorem SequentiallySound_iff {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (H : ConcurrentHistory Ev Op Out)
    {D : Set Ev} [Fintype ↥D] (L : LinearOrder ↥D) :
    SequentiallySound spec H L ↔
      ∃ P : ExecutionPath spec (Fintype.card ↥D),
        MatchesPrefix H (@Fintype.orderIsoFinOfCardEq ↥D L _ _ rfl).toEquiv le_rfl P := Iff.rfl

/-- A finite concurrent history `H` is linearizable with respect to `spec` if there exist
a constraint relation `C` and a sequentially sound linear order `L` on `H.closedSet C`
extending both real-time precedence `H.returnsBefore` and `C`. -/
def HistoryLinearizable {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (H : ConcurrentHistory Ev Op Out) [Finite Ev] : Prop :=
  ∃ (C : Ev → Ev → Prop) (L : LinearOrder ↥(H.closedSet C)),
    (∀ x y : ↥(H.closedSet C), H.returnsBefore x.1 y.1 → L.le x y) ∧
    (∀ x y : ↥(H.closedSet C), C x.1 y.1 → L.le x y) ∧
    @SequentiallySound _ _ _ _ spec H _ (Fintype.ofFinite _) L

/-- Definitional unfolding of `HistoryLinearizable`. -/
theorem HistoryLinearizable_def {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (H : ConcurrentHistory Ev Op Out) [Finite Ev] :
    HistoryLinearizable spec H =
      ∃ (C : Ev → Ev → Prop) (L : LinearOrder ↥(H.closedSet C)),
        (∀ x y : ↥(H.closedSet C), H.returnsBefore x.1 y.1 → L.le x y) ∧
        (∀ x y : ↥(H.closedSet C), C x.1 y.1 → L.le x y) ∧
        @SequentiallySound _ _ _ _ spec H _ (Fintype.ofFinite _) L := by
  rfl

/-- Characterization of `HistoryLinearizable`. -/
theorem HistoryLinearizable_iff {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (H : ConcurrentHistory Ev Op Out) [Finite Ev] :
    HistoryLinearizable spec H ↔
      ∃ (C : Ev → Ev → Prop) (L : LinearOrder ↥(H.closedSet C)),
        (∀ x y : ↥(H.closedSet C), H.returnsBefore x.1 y.1 → L.le x y) ∧
        (∀ x y : ↥(H.closedSet C), C x.1 y.1 → L.le x y) ∧
        @SequentiallySound _ _ _ _ spec H _ (Fintype.ofFinite _) L := Iff.rfl

/-- A concurrent implementation represented by its family of finite execution histories. -/
structure ConcurrentImpl (Op : Type v) (Out : Type w) where
  /-- Type of executions produced by the implementation. -/
  Exec : Type u
  /-- Type of events occurring in each execution. -/
  Ev : Exec → Type u'
  /-- Every execution has finitely many events. -/
  finiteEv : ∀ e, Finite (Ev e)
  /-- Concurrent execution history associated with each execution. -/
  history : (e : Exec) → ConcurrentHistory (Ev e) Op Out

/-- A concurrent implementation is linearizable with respect to `spec` if every execution
history it produces is linearizable. -/
def ConcurrentImpl.IsLinearizable {State : Type u''} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (D : ConcurrentImpl.{u, u'} Op Out) : Prop :=
  ∀ exec, @HistoryLinearizable _ _ _ _ spec (D.history exec) (D.finiteEv exec)

/-- Definitional unfolding of `ConcurrentImpl.IsLinearizable`. -/
theorem ConcurrentImpl.IsLinearizable_def {State : Type u''} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (D : ConcurrentImpl.{u, u'} Op Out) :
    D.IsLinearizable spec =
      ∀ exec, @HistoryLinearizable _ _ _ _ spec (D.history exec) (D.finiteEv exec) := by
  rfl

/-- Characterization of `ConcurrentImpl.IsLinearizable`. -/
theorem ConcurrentImpl.IsLinearizable_iff {State : Type u''} {Op : Type v} {Out : Type w}
    (spec : SequentialSpec State Op Out) (D : ConcurrentImpl.{u, u'} Op Out) :
    D.IsLinearizable spec ↔
      ∀ exec, @HistoryLinearizable _ _ _ _ spec (D.history exec) (D.finiteEv exec) := Iff.rfl

/-- Any concurrent history on an empty event type is linearizable for every sequential
specification. -/
theorem historyLinearizable_of_isEmpty {Ev : Type u} {State : Type u'} {Op : Type v}
    {Out : Type w} (spec : SequentialSpec State Op Out) (H : ConcurrentHistory Ev Op Out)
    [IsEmpty Ev] : HistoryLinearizable spec H := by
  let C : Ev → Ev → Prop := fun _ _ => False
  have : IsEmpty ↥(H.closedSet C) := ⟨fun x => isEmptyElim x.1⟩
  let L : LinearOrder ↥(H.closedSet C) :=
    { le := fun _ _ => True
      lt := fun _ _ => False
      le_refl := fun _ => trivial
      le_trans := fun _ _ _ _ _ => trivial
      lt_iff_le_not_ge := fun x => isEmptyElim x
      le_antisymm := fun x => isEmptyElim x
      le_total := fun x => isEmptyElim x
      toDecidableLE := fun _ _ => isTrue trivial
      toDecidableEq := fun x => isEmptyElim x
      toDecidableLT := fun _ _ => isFalse id }
  refine ⟨C, L, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_⟩
  let _ : Fintype ↥(H.closedSet C) := Fintype.ofFinite _
  have hcard : Fintype.card ↥(H.closedSet C) = 0 := Fintype.card_eq_zero
  refine ⟨hcard ▸ ExecutionPath.empty spec, ?_⟩
  intro i
  exact isEmptyElim ((@Fintype.orderIsoFinOfCardEq ↥(H.closedSet C) L _ _ rfl).toEquiv i).1

end Distributed
