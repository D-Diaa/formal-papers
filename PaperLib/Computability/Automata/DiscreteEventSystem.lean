/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA

import Mathlib.Data.Fintype.Option

/-!
# Untimed Discrete Event System Automata

This module develops the foundational theory of untimed discrete event system (DES) automata with
partial transition functions, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.DESAutomaton`: untimed discrete event system automaton over state space
  `X` and event alphabet `E` with partial transition function `step : X → E → Option X`, initial
  state `init : X`, and marked state set `marked : Set X`.
* `PaperLib.Computability.DESAutomaton.activeEvents`: set of events enabled at a state `x`.
* `PaperLib.Computability.DESAutomaton.evalFrom`, `PaperLib.Computability.DESAutomaton.eval`:
  multi-step partial transition evaluation along finite event traces `List E`.
* `PaperLib.Computability.DESAutomaton.generatedLanguage`,
  `PaperLib.Computability.DESAutomaton.markedLanguage`: generated and marked formal languages over
  `Language E`.
* `PaperLib.Computability.DESAutomaton.toNFA`, `PaperLib.Computability.DESAutomaton.toTotalDFA`:
  conversion to `NFA E X` and totalized sink-state `DFA E (Option X)`.
* `PaperLib.Computability.DESAutomaton.IsAccessible`,
  `PaperLib.Computability.DESAutomaton.accessibleSet`,
  `PaperLib.Computability.DESAutomaton.ac`: reachability from `init` and the accessible
  sub-automaton $\mathrm{Ac}(A)$.
* `PaperLib.Computability.DESAutomaton.Iso`: isomorphism of DES automata over a shared event
  alphabet.
* `PaperLib.Computability.DESAutomaton.parallelComp`,
  `PaperLib.Computability.DESAutomaton.piParallelComp`: binary and indexed synchronous parallel
  composition of DES automata.

## Main results

* `PaperLib.Computability.DESAutomaton.generatedLanguage_prefix_closed`,
  `PaperLib.Computability.DESAutomaton.markedLanguage_le_generatedLanguage`: nonemptiness and
  prefix-closure of the generated language and inclusion of the marked language.
* `PaperLib.Computability.DESAutomaton.toTotalDFA_accepts`,
  `PaperLib.Computability.DESAutomaton.toNFA_accepts`,
  `PaperLib.Computability.DESAutomaton.isRegular_markedLanguage`,
  `PaperLib.Computability.DESAutomaton.isRegular_generatedLanguage`: language equivalence with
  `NFA`/`DFA` embeddings and regularity over finite state spaces.
* `PaperLib.Computability.DESAutomaton.isAccessible_ac`,
  `PaperLib.Computability.DESAutomaton.generatedLanguage_ac`,
  `PaperLib.Computability.DESAutomaton.markedLanguage_ac`: accessibility and language invariance of
  $\mathrm{Ac}(A)$.
* `PaperLib.Computability.DESAutomaton.Iso.generatedLanguage_eq`,
  `PaperLib.Computability.DESAutomaton.Iso.markedLanguage_eq`,
  `PaperLib.Computability.DESAutomaton.Iso.isAccessible_iff`: isomorphism invariance of languages
  and accessibility.
* `PaperLib.Computability.DESAutomaton.accessibleSet_parallelComp_subset`,
  `PaperLib.Computability.DESAutomaton.mem_generatedLanguage_parallelComp_iff`,
  `PaperLib.Computability.DESAutomaton.mem_markedLanguage_parallelComp_iff`,
  `PaperLib.Computability.DESAutomaton.generatedLanguage_parallelComp_univ`,
  `PaperLib.Computability.DESAutomaton.markedLanguage_parallelComp_univ`,
  `PaperLib.Computability.DESAutomaton.generatedLanguage_piParallelComp`,
  `PaperLib.Computability.DESAutomaton.markedLanguage_piParallelComp`: accessibility projection
  and inverse-projection / intersection language characterizations for synchronous parallel
  compositions.

## References

* C. G. Cassandras and S. Lafortune, *Introduction to Discrete Event Systems*, 3rd ed., Springer,
  2021 (`doi:10.1007/978-3-030-72274-6`, `ISBN 978-3-030-72272-2`).
* P. J. Ramadge and W. M. Wonham, "Supervisory Control of a Class of Discrete Event Processes,"
  *SIAM Journal on Control and Optimization* 25(1), 206–230, 1987 (`doi:10.1137/0325013`).
-/

public section

namespace PaperLib.Computability

open Set

/-- An untimed discrete event system (DES) automaton over state space `X` and event alphabet `E`,
equipped with a partial transition function `step : X → E → Option X`, an initial state `init : X`,
and a set of marked states `marked : Set X` (defaulting to `Set.univ`). -/
@[ext]
structure DESAutomaton (X E : Type*) where
  /-- Partial transition function mapping a state and an event to the next state when defined. -/
  step : X → E → Option X
  /-- Initial state of the discrete event system. -/
  init : X
  /-- Set of marked states of the discrete event system. -/
  marked : Set X := Set.univ

namespace DESAutomaton

variable {X Y Z E : Type*}

/-! ### Active events and multi-step transition evaluation -/

/-- The set of active (enabled) events at state `x` in a DES automaton `A`. -/
def activeEvents (A : DESAutomaton X E) (x : X) : Set E :=
  {e | (A.step x e).isSome}

/-- Unfolding lemma for `DESAutomaton.activeEvents`. -/
theorem activeEvents_def (A : DESAutomaton X E) (x : X) :
    A.activeEvents x = {e | (A.step x e).isSome} := by
  rfl

/-- An event `e` belongs to `A.activeEvents x` iff `A.step x e` is defined (`isSome`). -/
@[simp]
theorem mem_activeEvents_iff (A : DESAutomaton X E) (x : X) (e : E) :
    e ∈ A.activeEvents x ↔ (A.step x e).isSome := by
  rfl

/-- Multi-step partial transition function evaluating an event trace `w : List E` from state `x`. -/
@[expose]
def evalFrom (A : DESAutomaton X E) : X → List E → Option X
  | x, [] => some x
  | x, e :: w => (A.step x e).bind (fun x' ↦ A.evalFrom x' w)

/-- Evaluating the empty trace from `x` returns `some x`. -/
@[simp]
theorem evalFrom_nil (A : DESAutomaton X E) (x : X) :
    A.evalFrom x [] = some x :=
  rfl

/-- Evaluating `e :: w` from `x` steps along `e` and binds into `A.evalFrom · w`. -/
@[simp]
theorem evalFrom_cons (A : DESAutomaton X E) (x : X) (e : E) (w : List E) :
    A.evalFrom x (e :: w) = (A.step x e).bind (fun x' ↦ A.evalFrom x' w) :=
  rfl

/-- Evaluating a single-event trace `[e]` from `x` equals `A.step x e`. -/
theorem evalFrom_singleton (A : DESAutomaton X E) (x : X) (e : E) :
    A.evalFrom x [e] = A.step x e := by
  simp

/-- Evaluating a concatenated trace `u ++ v` from `x` binds `A.evalFrom x u` into
`A.evalFrom · v`. -/
@[simp]
theorem evalFrom_append (A : DESAutomaton X E) (x : X) (u v : List E) :
    A.evalFrom x (u ++ v) = (A.evalFrom x u).bind (fun x' ↦ A.evalFrom x' v) := by
  induction u generalizing x with
  | nil => rfl
  | cons e u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases A.step x e with
    | none => rfl
    | some x' => exact ih x'

/-- Evaluating `w ++ [e]` from `x` evaluates `w` and then applies `A.step · e`. -/
theorem evalFrom_append_singleton (A : DESAutomaton X E) (x : X) (w : List E) (e : E) :
    A.evalFrom x (w ++ [e]) = (A.evalFrom x w).bind (fun x' ↦ A.step x' e) := by
  simp

/-- Characterization of `A.evalFrom x (e :: w) = some y` via an intermediate state `x'`. -/
theorem evalFrom_eq_some_iff (A : DESAutomaton X E) (x y : X) (e : E) (w : List E) :
    A.evalFrom x (e :: w) = some y ↔ ∃ x', A.step x e = some x' ∧ A.evalFrom x' w = some y :=
  Option.bind_eq_some_iff

/-- Multi-step partial evaluation of `w : List E` starting from `A.init`. -/
@[expose]
def eval (A : DESAutomaton X E) (w : List E) : Option X :=
  A.evalFrom A.init w

/-- Unfolding lemma for `DESAutomaton.eval`. -/
theorem eval_def (A : DESAutomaton X E) (w : List E) :
    A.eval w = A.evalFrom A.init w :=
  rfl

/-- Evaluating the empty trace from `A.init` returns `some A.init`. -/
@[simp]
theorem eval_nil (A : DESAutomaton X E) :
    A.eval [] = some A.init :=
  rfl

/-- Evaluating `e :: w` from `A.init` steps along `e` and continues along `w`. -/
@[simp]
theorem eval_cons (A : DESAutomaton X E) (e : E) (w : List E) :
    A.eval (e :: w) = (A.step A.init e).bind (fun x' ↦ A.evalFrom x' w) :=
  rfl

/-- Evaluating a single-event trace `[e]` from `A.init` equals `A.step A.init e`. -/
theorem eval_singleton (A : DESAutomaton X E) (e : E) :
    A.eval [e] = A.step A.init e := by
  simp [eval]

/-- Evaluating `u ++ v` from `A.init` binds `A.eval u` into `A.evalFrom · v`. -/
@[simp]
theorem eval_append (A : DESAutomaton X E) (u v : List E) :
    A.eval (u ++ v) = (A.eval u).bind (fun x' ↦ A.evalFrom x' v) :=
  A.evalFrom_append A.init u v

/-- Evaluating `w ++ [e]` from `A.init` binds `A.eval w` into `A.step · e`. -/
theorem eval_append_singleton (A : DESAutomaton X E) (w : List E) (e : E) :
    A.eval (w ++ [e]) = (A.eval w).bind (fun x' ↦ A.step x' e) := by
  simp

/-! ### Generated and marked languages, conversions, and regularity -/

/-- The language generated by a DES automaton `A`: all traces `w` with `(A.eval w).isSome`. -/
def generatedLanguage (A : DESAutomaton X E) : Language E :=
  {w | (A.eval w).isSome}

/-- The marked language of a DES automaton `A`: all traces reaching a state in `A.marked`. -/
def markedLanguage (A : DESAutomaton X E) : Language E :=
  {w | ∃ x ∈ A.marked, A.eval w = some x}

/-- Unfolding lemma for `DESAutomaton.generatedLanguage`. -/
theorem generatedLanguage_def (A : DESAutomaton X E) :
    A.generatedLanguage = {w | (A.eval w).isSome} := by
  rfl

/-- Unfolding lemma for `DESAutomaton.markedLanguage`. -/
theorem markedLanguage_def (A : DESAutomaton X E) :
    A.markedLanguage = {w | ∃ x ∈ A.marked, A.eval w = some x} := by
  rfl

/-- Membership in `A.generatedLanguage`. -/
@[simp]
theorem mem_generatedLanguage_iff (A : DESAutomaton X E) (w : List E) :
    w ∈ A.generatedLanguage ↔ (A.eval w).isSome := by
  rfl

/-- Membership in `A.markedLanguage`. -/
theorem mem_markedLanguage_iff (A : DESAutomaton X E) (w : List E) :
    w ∈ A.markedLanguage ↔ ∃ x ∈ A.marked, A.eval w = some x := by
  rfl

/-- The empty trace `[]` always belongs to `A.generatedLanguage`. -/
theorem nil_mem_generatedLanguage (A : DESAutomaton X E) :
    [] ∈ A.generatedLanguage := by
  simp [mem_generatedLanguage_iff]

/-- The generated language of a DES automaton is prefix-closed. -/
theorem generatedLanguage_prefix_closed (A : DESAutomaton X E) {u v : List E}
    (h : u ++ v ∈ A.generatedLanguage) :
    u ∈ A.generatedLanguage := by
  rw [mem_generatedLanguage_iff, eval_append] at h
  rw [mem_generatedLanguage_iff]
  cases h_eval : A.eval u with
  | none => simp [h_eval] at h
  | some _ => rfl

/-- The marked language of a DES automaton is always a sublanguage of its generated language. -/
theorem markedLanguage_le_generatedLanguage (A : DESAutomaton X E) :
    A.markedLanguage ≤ A.generatedLanguage := by
  intro w hw
  rcases (A.mem_markedLanguage_iff w).mp hw with ⟨x, _, hx⟩
  exact (A.mem_generatedLanguage_iff w).mpr (by simp [hx])

/-- When `A.marked = Set.univ`, the marked language of `A` equals its generated language. -/
theorem markedLanguage_eq_generatedLanguage_of_marked_univ (A : DESAutomaton X E)
    (h : A.marked = Set.univ) :
    A.markedLanguage = A.generatedLanguage := by
  ext w
  simp only [mem_markedLanguage_iff, mem_generatedLanguage_iff, h, mem_univ, true_and,
    Option.isSome_iff_exists]

/-- Multi-step evaluation `evalFrom` is independent of the marked state set `marked`. -/
theorem evalFrom_mk_marked (step : X → E → Option X) (init : X) (marked₁ marked₂ : Set X)
    (x : X) (w : List E) :
    (DESAutomaton.mk step init marked₁).evalFrom x w =
      (DESAutomaton.mk step init marked₂).evalFrom x w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    simp only [evalFrom_cons]
    cases step x e with
    | none => rfl
    | some x' => exact ih x'

/-- Monotonicity of `evalFrom` under inclusion of transition relations. -/
theorem evalFrom_eq_some_of_step_imp {A₁ A₂ : DESAutomaton X E}
    (hstep : ∀ x e x', A₁.step x e = some x' → A₂.step x e = some x')
    {x y : X} {w : List E} (hw : A₁.evalFrom x w = some y) :
    A₂.evalFrom x w = some y := by
  induction w generalizing x with
  | nil => exact hw
  | cons e w ih =>
    rw [evalFrom_cons, Option.bind_eq_some_iff] at hw ⊢
    rcases hw with ⟨x', hx', hw'⟩
    exact ⟨x', hstep x e x' hx', ih hw'⟩

/-- Nondeterministic finite automaton (`NFA E X`) associated with a DES automaton `A`. -/
def toNFA (A : DESAutomaton X E) : NFA E X where
  step x e := {x' | A.step x e = some x'}
  start := {A.init}
  accept := A.marked

/-- Unfolding lemma for `DESAutomaton.toNFA`. -/
theorem toNFA_def (A : DESAutomaton X E) :
    A.toNFA = ⟨fun x e ↦ {x' | A.step x e = some x'}, {A.init}, A.marked⟩ := by
  rfl

/-- The single-step transition set of `A.toNFA`. -/
@[simp]
theorem toNFA_step (A : DESAutomaton X E) (x : X) (e : E) :
    A.toNFA.step x e = {x' | A.step x e = some x'} := by
  rfl

/-- The start state set of `A.toNFA` is `{A.init}`. -/
@[simp]
theorem toNFA_start (A : DESAutomaton X E) : A.toNFA.start = {A.init} := by rfl

/-- The accepting state set of `A.toNFA` is `A.marked`. -/
@[simp]
theorem toNFA_accept (A : DESAutomaton X E) : A.toNFA.accept = A.marked := by rfl

/-- Totalized deterministic finite automaton (`DFA E (Option X)`) obtained by adjoining sink `none`.
-/
@[expose]
def toTotalDFA (A : DESAutomaton X E) : DFA E (Option X) where
  step
    | some x, e => A.step x e
    | none, _ => none
  start := some A.init
  accept := some '' A.marked

/-- Transition of `A.toTotalDFA` on a live state `some x`. -/
@[simp]
theorem toTotalDFA_step_some (A : DESAutomaton X E) (x : X) (e : E) :
    A.toTotalDFA.step (some x) e = A.step x e := by
  rfl

/-- Transition of `A.toTotalDFA` on the sink state `none`. -/
@[simp]
theorem toTotalDFA_step_none (A : DESAutomaton X E) (e : E) :
    A.toTotalDFA.step none e = none := by
  rfl

/-- The initial state of `A.toTotalDFA` is `some A.init`. -/
@[simp]
theorem toTotalDFA_start (A : DESAutomaton X E) : A.toTotalDFA.start = some A.init := by rfl

/-- The accepting state set of `A.toTotalDFA` is `some '' A.marked`. -/
@[simp]
theorem toTotalDFA_accept (A : DESAutomaton X E) : A.toTotalDFA.accept = some '' A.marked := by rfl

/-- Evaluating `A.toTotalDFA` from the sink state `none` always remains at `none`. -/
@[simp]
theorem evalFrom_toTotalDFA_none (A : DESAutomaton X E) (w : List E) :
    A.toTotalDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Evaluating `A.toTotalDFA` from `some x` coincides with `A.evalFrom x w`. -/
@[simp]
theorem evalFrom_toTotalDFA (A : DESAutomaton X E) (x : X) (w : List E) :
    A.toTotalDFA.evalFrom (some x) w = A.evalFrom x w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    simp only [DFA.evalFrom_cons, evalFrom_cons, toTotalDFA]
    cases A.step x e with
    | none => exact A.evalFrom_toTotalDFA_none w
    | some x' => exact ih x'

/-- Evaluating `A.toTotalDFA` from its initial state coincides with `A.eval w`. -/
@[simp]
theorem eval_toTotalDFA (A : DESAutomaton X E) (w : List E) :
    A.toTotalDFA.eval w = A.eval w :=
  A.evalFrom_toTotalDFA A.init w

/-- The language accepted by `A.toTotalDFA` equals `A.markedLanguage`. -/
@[simp]
theorem toTotalDFA_accepts (A : DESAutomaton X E) :
    A.toTotalDFA.accepts = A.markedLanguage := by
  ext w
  simp only [DFA.mem_accepts, eval_toTotalDFA, toTotalDFA_accept, mem_image,
    mem_markedLanguage_iff]
  exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨x, hx, hw.symm⟩, fun ⟨x, hx, hw⟩ ↦ ⟨x, hx, hw.symm⟩⟩

private theorem evalFrom_toNFA_empty (A : DESAutomaton X E) (w : List E) :
    A.toNFA.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_empty]
    exact ih

/-- Evaluating `A.toNFA` from `{x}` yields `{y | A.evalFrom x w = some y}`. -/
@[simp]
theorem evalFrom_toNFA_singleton (A : DESAutomaton X E) (x : X) (w : List E) :
    A.toNFA.evalFrom {x} w = {y | A.evalFrom x w = some y} := by
  induction w generalizing x with
  | nil =>
    ext y
    simp [eq_comm]
  | cons e w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton]
    change A.toNFA.evalFrom {x' | A.step x e = some x'} w =
      {y | ((A.step x e).bind (fun x' ↦ A.evalFrom x' w)) = some y}
    cases h : A.step x e with
    | none =>
      have hemp : {x' : X | (none : Option X) = some x'} = ∅ := by ext; simp
      rw [hemp, A.evalFrom_toNFA_empty w]
      ext; simp
    | some x' =>
      have hsing : {z : X | some x' = some z} = {x'} := by ext; simp [eq_comm]
      rw [hsing, ih x']
      rfl

/-- The language accepted by `A.toNFA` equals `A.markedLanguage`. -/
@[simp]
theorem toNFA_accepts (A : DESAutomaton X E) :
    A.toNFA.accepts = A.markedLanguage := by
  ext w
  simp only [NFA.mem_accepts, toNFA_accept, toNFA_start, evalFrom_toNFA_singleton,
    mem_ofPred_eq, mem_markedLanguage_iff, eval]

/-- Over a finite state space `X`, the marked language of any DES automaton is regular. -/
theorem isRegular_markedLanguage [Finite X] (A : DESAutomaton X E) :
    A.markedLanguage.IsRegular := by
  classical
  have := Fintype.ofFinite X
  rw [Language.isRegular_iff]
  exact ⟨Option X, inferInstance, A.toTotalDFA, A.toTotalDFA_accepts⟩

/-- Over a finite state space `X`, the generated language of any DES automaton is regular. -/
theorem isRegular_generatedLanguage [Finite X] (A : DESAutomaton X E) :
    A.generatedLanguage.IsRegular := by
  let A' : DESAutomaton X E := ⟨A.step, A.init, Set.univ⟩
  have hgen : A'.generatedLanguage = A.generatedLanguage := by
    ext w
    simp only [mem_generatedLanguage_iff, eval]
    rw [evalFrom_mk_marked A.step A.init Set.univ A.marked A.init w]
  rw [← hgen, ← A'.markedLanguage_eq_generatedLanguage_of_marked_univ rfl]
  exact A'.isRegular_markedLanguage

/-! ### Accessibility and the accessible sub-automaton $\mathrm{Ac}(A)$ -/

/-- Single-step transition relation of a DES automaton `A`. -/
def ReachesStep (A : DESAutomaton X E) (x y : X) : Prop :=
  ∃ e : E, A.step x e = some y

/-- Unfolding lemma for `DESAutomaton.ReachesStep`. -/
theorem reachesStep_def (A : DESAutomaton X E) (x y : X) :
    A.ReachesStep x y ↔ ∃ e : E, A.step x e = some y :=
  Iff.rfl

/-- A state `x` is accessible in `A` if some finite trace `w : List E` drives `A.init` to `x`. -/
def IsAccessible (A : DESAutomaton X E) (x : X) : Prop :=
  ∃ w : List E, A.eval w = some x

/-- Unfolding lemma for `DESAutomaton.IsAccessible`. -/
theorem isAccessible_def (A : DESAutomaton X E) (x : X) :
    A.IsAccessible x ↔ ∃ w : List E, A.eval w = some x :=
  Iff.rfl

/-- The set of all accessible states of `A`. -/
def accessibleSet (A : DESAutomaton X E) : Set X :=
  {x | A.IsAccessible x}

/-- Membership in `A.accessibleSet`. -/
@[simp]
theorem mem_accessibleSet_iff (A : DESAutomaton X E) (x : X) :
    x ∈ A.accessibleSet ↔ A.IsAccessible x :=
  Iff.rfl

/-- The initial state `A.init` is always accessible. -/
theorem isAccessible_init (A : DESAutomaton X E) : A.IsAccessible A.init :=
  ⟨[], rfl⟩

/-- Accessibility is closed under defined transitions. -/
theorem IsAccessible.step {A : DESAutomaton X E} {x y : X} {e : E}
    (hx : A.IsAccessible x) (hstep : A.step x e = some y) :
    A.IsAccessible y := by
  rcases hx with ⟨w, hw⟩
  exact ⟨w ++ [e], by simp [hw, hstep]⟩

/-- Multi-step reachability coincides with `Relation.ReflTransGen A.ReachesStep`. -/
theorem exists_evalFrom_eq_some_iff_reflTransGen (A : DESAutomaton X E) (x y : X) :
    (∃ w : List E, A.evalFrom x w = some y) ↔ Relation.ReflTransGen A.ReachesStep x y := by
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing x with
    | nil =>
      simp only [evalFrom_nil, Option.some.injEq] at hw
      subst hw
      exact Relation.ReflTransGen.refl
    | cons e w ih =>
      rw [evalFrom_cons, Option.bind_eq_some_iff] at hw
      rcases hw with ⟨x', hx', hw'⟩
      exact Relation.ReflTransGen.head ⟨e, hx'⟩ (ih x' hw')
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨w, hw⟩
      rcases hstep with ⟨e, he⟩
      exact ⟨w ++ [e], by simp [hw, he]⟩

/-- A state `x` is accessible iff it is reachable from `A.init` in `ReflTransGen A.ReachesStep`. -/
theorem isAccessible_iff_reflTransGen (A : DESAutomaton X E) (x : X) :
    A.IsAccessible x ↔ Relation.ReflTransGen A.ReachesStep A.init x :=
  A.exists_evalFrom_eq_some_iff_reflTransGen A.init x

/-- The subtype of accessible states of a DES automaton `A`. -/
abbrev AccessibleState (A : DESAutomaton X E) : Type _ :=
  {x : X // A.IsAccessible x}

/-- The accessible sub-automaton $\mathrm{Ac}(A)$ restricting `A` to `A.AccessibleState`. -/
def ac (A : DESAutomaton X E) : DESAutomaton A.AccessibleState E where
  step q e :=
    match h : A.step q.1 e with
    | some x' => some ⟨x', q.2.step h⟩
    | none => none
  init := ⟨A.init, A.isAccessible_init⟩
  marked := {q | q.1 ∈ A.marked}

/-- Unfolding lemma for a single transition step of `A.ac`. -/
theorem step_ac (A : DESAutomaton X E) (q : A.AccessibleState) (e : E) :
    A.ac.step q e =
      match h : A.step q.1 e with
      | some x' => some ⟨x', q.2.step h⟩
      | none => none := by
  rfl

/-- The initial state of `A.ac` is `⟨A.init, A.isAccessible_init⟩`. -/
@[simp]
theorem ac_init (A : DESAutomaton X E) : A.ac.init = ⟨A.init, A.isAccessible_init⟩ := by rfl

/-- The marked set of `A.ac` is `{q | q.1 ∈ A.marked}`. -/
@[simp]
theorem ac_marked (A : DESAutomaton X E) : A.ac.marked = {q | q.1 ∈ A.marked} := by rfl

/-- Projecting a single step of `A.ac` to `X` recovers `A.step q.1 e`. -/
theorem val_step_ac (A : DESAutomaton X E) (q : A.AccessibleState) (e : E) :
    (A.ac.step q e).map Subtype.val = A.step q.1 e := by
  rw [step_ac]
  split <;> simp_all

/-- Projecting multi-step evaluation of `A.ac` to `X` recovers `A.evalFrom q.1 w`. -/
theorem val_evalFrom_ac (A : DESAutomaton X E) (q : A.AccessibleState) (w : List E) :
    (A.ac.evalFrom q w).map Subtype.val = A.evalFrom q.1 w := by
  induction w generalizing q with
  | nil => rfl
  | cons e w ih =>
    rw [evalFrom_cons, evalFrom_cons, step_ac]
    split
    · rename_i x' hstep
      simpa [hstep] using ih ⟨x', q.2.step hstep⟩
    · rename_i hstep
      simp [hstep]

/-- Projecting `A.ac.eval w` to `X` recovers `A.eval w`. -/
theorem val_eval_ac (A : DESAutomaton X E) (w : List E) :
    (A.ac.eval w).map Subtype.val = A.eval w :=
  A.val_evalFrom_ac A.ac.init w

/-- Every state of `A.ac` is accessible in `A.ac`. -/
theorem isAccessible_ac (A : DESAutomaton X E) (q : A.AccessibleState) :
    A.ac.IsAccessible q := by
  rcases q.2 with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  have hval := A.val_eval_ac w
  rw [hw] at hval
  cases h : A.ac.eval w with
  | none => simp [h] at hval
  | some q' =>
    simp only [h, Option.map_some, Option.some.injEq] at hval
    exact congrArg some (Subtype.ext hval)

/-- Restricting `A` to `A.ac` preserves the generated language. -/
@[simp]
theorem generatedLanguage_ac (A : DESAutomaton X E) :
    A.ac.generatedLanguage = A.generatedLanguage := by
  ext w
  simp [mem_generatedLanguage_iff, ← A.val_eval_ac w]

/-- Restricting `A` to `A.ac` preserves the marked language. -/
@[simp]
theorem markedLanguage_ac (A : DESAutomaton X E) :
    A.ac.markedLanguage = A.markedLanguage := by
  ext w
  simp only [mem_markedLanguage_iff]
  constructor
  · rintro ⟨q, hq, hw⟩
    exact ⟨q.1, hq, by rw [← A.val_eval_ac w, hw, Option.map_some]⟩
  · rintro ⟨x, hx, hw⟩
    refine ⟨⟨x, ⟨w, hw⟩⟩, hx, ?_⟩
    have hval := A.val_eval_ac w
    rw [hw] at hval
    cases h : A.ac.eval w with
    | none => simp [h] at hval
    | some q' =>
      simp only [h, Option.map_some, Option.some.injEq] at hval
      exact congrArg some (Subtype.ext hval)

/-! ### Isomorphisms of DES automata -/

/-- An isomorphism between two DES automata over the same event alphabet `E`: a bijection on states
preserving initial state, marked states, and partial transitions. -/
@[ext]
structure Iso (A : DESAutomaton X E) (B : DESAutomaton Y E) where
  /-- Underlying bijection between state spaces. -/
  toEquiv : X ≃ Y
  /-- Preservation of the initial state. -/
  map_init : toEquiv A.init = B.init
  /-- Preservation of marked states. -/
  map_marked : ∀ x : X, toEquiv x ∈ B.marked ↔ x ∈ A.marked
  /-- Preservation of the partial transition function. -/
  map_step : ∀ (x : X) (e : E), (A.step x e).map toEquiv = B.step (toEquiv x) e

namespace Iso

/-- Identity isomorphism of a DES automaton. -/
@[expose, simps toEquiv]
def refl (A : DESAutomaton X E) : A.Iso A where
  toEquiv := Equiv.refl X
  map_init := rfl
  map_marked _ := Iff.rfl
  map_step x e := by simp

/-- Inverse of a DES automaton isomorphism. -/
@[expose, simps toEquiv]
def symm {A : DESAutomaton X E} {B : DESAutomaton Y E} (e : A.Iso B) : B.Iso A where
  toEquiv := e.toEquiv.symm
  map_init := by rw [← e.map_init, Equiv.symm_apply_apply]
  map_marked y := by
    have h := e.map_marked (e.toEquiv.symm y)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  map_step y a := by
    have h := e.map_step (e.toEquiv.symm y) a
    rw [Equiv.apply_symm_apply] at h
    rw [← h, Option.map_map]
    simp

/-- Double inversion of a DES automaton isomorphism is the identity. -/
@[simp]
theorem symm_symm {A : DESAutomaton X E} {B : DESAutomaton Y E} (φ : A.Iso B) :
    φ.symm.symm = φ := by
  ext x
  rfl

/-- Composition of two DES automaton isomorphisms. -/
@[expose, simps toEquiv]
def trans {A : DESAutomaton X E} {B : DESAutomaton Y E} {C : DESAutomaton Z E}
    (φ : A.Iso B) (ψ : B.Iso C) : A.Iso C where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_init := by simp [φ.map_init, ψ.map_init]
  map_marked x := by simp [ψ.map_marked, φ.map_marked]
  map_step x e := by
    rw [Equiv.coe_trans, ← Option.map_map, φ.map_step, ψ.map_step]
    rfl

/-- A DES automaton isomorphism preserves active events. -/
theorem mem_activeEvents_iff {A : DESAutomaton X E} {B : DESAutomaton Y E} (φ : A.Iso B)
    (x : X) (e : E) :
    e ∈ B.activeEvents (φ.toEquiv x) ↔ e ∈ A.activeEvents x := by
  simp only [DESAutomaton.mem_activeEvents_iff, ← φ.map_step x e, Option.isSome_map]

/-- A DES automaton isomorphism intertwines multi-step evaluation `evalFrom`. -/
theorem map_evalFrom {A : DESAutomaton X E} {B : DESAutomaton Y E} (φ : A.Iso B)
    (x : X) (w : List E) :
    (A.evalFrom x w).map φ.toEquiv = B.evalFrom (φ.toEquiv x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom_cons, evalFrom_cons, ← φ.map_step x a]
    cases A.step x a with
    | none => rfl
    | some x' => exact ih x'

/-- A DES automaton isomorphism intertwines evaluation `eval` from the initial state. -/
theorem map_eval {A : DESAutomaton X E} {B : DESAutomaton Y E} (φ : A.Iso B) (w : List E) :
    (A.eval w).map φ.toEquiv = B.eval w := by
  rw [eval_def, eval_def, ← φ.map_init]
  exact φ.map_evalFrom A.init w

/-- Isomorphic DES automata have the same generated language. -/
theorem generatedLanguage_eq {A : DESAutomaton X E} {B : DESAutomaton Y E} (φ : A.Iso B) :
    A.generatedLanguage = B.generatedLanguage := by
  ext w
  simp [mem_generatedLanguage_iff, ← φ.map_eval w]

/-- Isomorphic DES automata have the same marked language. -/
theorem markedLanguage_eq {A : DESAutomaton X E} {B : DESAutomaton Y E} (φ : A.Iso B) :
    A.markedLanguage = B.markedLanguage := by
  ext w
  simp only [mem_markedLanguage_iff]
  constructor
  · rintro ⟨x, hx, hw⟩
    exact ⟨φ.toEquiv x, (φ.map_marked x).mpr hx, by rw [← φ.map_eval w, hw]; rfl⟩
  · rintro ⟨y, hy, hw⟩
    refine ⟨φ.toEquiv.symm y, (φ.symm.map_marked y).mpr hy, ?_⟩
    have h := φ.map_eval w
    rw [hw] at h
    cases hA : A.eval w with
    | none => simp [hA] at h
    | some x =>
      simp only [hA, Option.map_some, Option.some.injEq] at h
      exact congrArg some (by rw [← h, Equiv.symm_apply_apply])

/-- A DES automaton isomorphism preserves accessibility. -/
theorem isAccessible_iff {A : DESAutomaton X E} {B : DESAutomaton Y E} (φ : A.Iso B) (x : X) :
    B.IsAccessible (φ.toEquiv x) ↔ A.IsAccessible x := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have h := φ.map_eval w
    rw [hw] at h
    cases hA : A.eval w with
    | none => simp [hA] at h
    | some x' =>
      simp only [hA, Option.map_some, Option.some.injEq] at h
      exact congrArg some (φ.toEquiv.injective h)
  · rintro ⟨w, hw⟩
    exact ⟨w, by rw [← φ.map_eval w, hw]; rfl⟩

end Iso

/-! ### Synchronous parallel composition $A \parallel B$ -/

/-- Partial transition function for synchronous parallel composition over alphabets `EA` and `EB`.
-/
@[expose]
def parallelStep (EA EB : Set E) [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (stepA : X → E → Option X) (stepB : Y → E → Option Y) (p : X × Y) (e : E) :
    Option (X × Y) :=
  if e ∈ EA ∧ e ∈ EB then
    match stepA p.1 e, stepB p.2 e with
    | some x', some y' => some (x', y')
    | _, _ => none
  else if e ∈ EA then
    (stepA p.1 e).map (fun x' ↦ (x', p.2))
  else if e ∈ EB then
    (stepB p.2 e).map (fun y' ↦ (p.1, y'))
  else
    none

/-- Synchronous parallel composition $A \parallel B$ of two DES automata with active event sets
`EA` and `EB`. -/
@[expose]
def parallelComp (EA EB : Set E) [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) : DESAutomaton (X × Y) E where
  step := parallelStep EA EB A.step B.step
  init := (A.init, B.init)
  marked := A.marked ×ˢ B.marked

/-- The initial state of `A.parallelComp EA EB B` is `(A.init, B.init)`. -/
@[simp]
theorem parallelComp_init (EA EB : Set E) [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) :
    (A.parallelComp EA EB B).init = (A.init, B.init) :=
  rfl

/-- The marked state set of `A.parallelComp EA EB B` is `A.marked ×ˢ B.marked`. -/
@[simp]
theorem parallelComp_marked (EA EB : Set E) [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) :
    (A.parallelComp EA EB B).marked = A.marked ×ˢ B.marked :=
  rfl

/-- On a shared event `e ∈ EA` and `e ∈ EB`, `parallelComp` synchronizes `A.step` and `B.step`. -/
@[simp]
theorem parallelComp_step_of_shared (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) (p : X × Y) {e : E}
    (heA : e ∈ EA) (heB : e ∈ EB) :
    (A.parallelComp EA EB B).step p e =
      match A.step p.1 e, B.step p.2 e with
      | some x', some y' => some (x', y')
      | _, _ => none := by
  dsimp [parallelComp, parallelStep]
  split_ifs <;> tauto

/-- On a private event of `A` (`e ∈ EA`, `e ∉ EB`), `parallelComp` steps only the first component.
-/
@[simp]
theorem parallelComp_step_of_left_private (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) (p : X × Y) {e : E}
    (heA : e ∈ EA) (heB : e ∉ EB) :
    (A.parallelComp EA EB B).step p e = (A.step p.1 e).map (fun x' ↦ (x', p.2)) := by
  dsimp [parallelComp, parallelStep]
  split_ifs <;> tauto

/-- On a private event of `B` (`e ∉ EA`, `e ∈ EB`), `parallelComp` steps only the second component.
-/
@[simp]
theorem parallelComp_step_of_right_private (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) (p : X × Y) {e : E}
    (heA : e ∉ EA) (heB : e ∈ EB) :
    (A.parallelComp EA EB B).step p e = (B.step p.2 e).map (fun y' ↦ (p.1, y')) := by
  dsimp [parallelComp, parallelStep]
  split_ifs <;> tauto

/-- On an event in neither `EA` nor `EB`, `parallelComp` is undefined (`none`). -/
@[simp]
theorem parallelComp_step_of_not_mem (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) (p : X × Y) {e : E}
    (heA : e ∉ EA) (heB : e ∉ EB) :
    (A.parallelComp EA EB B).step p e = none := by
  dsimp [parallelComp, parallelStep]
  split_ifs <;> tauto

private theorem reachesStep_fst_of_parallelComp_step (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) {p q : X × Y} {e : E}
    (h : (A.parallelComp EA EB B).step p e = some q) :
    Relation.ReflTransGen A.ReachesStep p.1 q.1 := by
  by_cases heA : e ∈ EA <;> by_cases heB : e ∈ EB
  · rw [parallelComp_step_of_shared EA EB A B p heA heB] at h
    cases hA : A.step p.1 e with
    | none => simp [hA] at h
    | some x' =>
      cases hB : B.step p.2 e with
      | none => simp [hA, hB] at h
      | some y' =>
        simp only [hA, hB, Option.some.injEq] at h
        subst h
        exact Relation.ReflTransGen.single ⟨e, hA⟩
  · rw [parallelComp_step_of_left_private EA EB A B p heA heB, Option.map_eq_some_iff] at h
    rcases h with ⟨x', hx', rfl⟩
    exact Relation.ReflTransGen.single ⟨e, hx'⟩
  · rw [parallelComp_step_of_right_private EA EB A B p heA heB, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, rfl⟩
    exact Relation.ReflTransGen.refl
  · rw [parallelComp_step_of_not_mem EA EB A B p heA heB] at h
    simp at h

private theorem reachesStep_snd_of_parallelComp_step (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) {p q : X × Y} {e : E}
    (h : (A.parallelComp EA EB B).step p e = some q) :
    Relation.ReflTransGen B.ReachesStep p.2 q.2 := by
  by_cases heA : e ∈ EA <;> by_cases heB : e ∈ EB
  · rw [parallelComp_step_of_shared EA EB A B p heA heB] at h
    cases hA : A.step p.1 e with
    | none => simp [hA] at h
    | some x' =>
      cases hB : B.step p.2 e with
      | none => simp [hA, hB] at h
      | some y' =>
        simp only [hA, hB, Option.some.injEq] at h
        subst h
        exact Relation.ReflTransGen.single ⟨e, hB⟩
  · rw [parallelComp_step_of_left_private EA EB A B p heA heB, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, rfl⟩
    exact Relation.ReflTransGen.refl
  · rw [parallelComp_step_of_right_private EA EB A B p heA heB, Option.map_eq_some_iff] at h
    rcases h with ⟨y', hy', rfl⟩
    exact Relation.ReflTransGen.single ⟨e, hy'⟩
  · rw [parallelComp_step_of_not_mem EA EB A B p heA heB] at h
    simp at h

/-- If `(x, y)` is accessible in `A.parallelComp EA EB B`, then `x` is accessible in `A`. -/
theorem IsAccessible.fst_of_parallelComp {EA EB : Set E}
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    {A : DESAutomaton X E} {B : DESAutomaton Y E} {p : X × Y}
    (hp : (A.parallelComp EA EB B).IsAccessible p) :
    A.IsAccessible p.1 := by
  rw [isAccessible_iff_reflTransGen] at hp ⊢
  change Relation.ReflTransGen A.ReachesStep (A.parallelComp EA EB B).init.1 p.1
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, he⟩
    exact ih.trans (reachesStep_fst_of_parallelComp_step EA EB A B he)

/-- If `(x, y)` is accessible in `A.parallelComp EA EB B`, then `y` is accessible in `B`. -/
theorem IsAccessible.snd_of_parallelComp {EA EB : Set E}
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    {A : DESAutomaton X E} {B : DESAutomaton Y E} {p : X × Y}
    (hp : (A.parallelComp EA EB B).IsAccessible p) :
    B.IsAccessible p.2 := by
  rw [isAccessible_iff_reflTransGen] at hp ⊢
  change Relation.ReflTransGen B.ReachesStep (A.parallelComp EA EB B).init.2 p.2
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, he⟩
    exact ih.trans (reachesStep_snd_of_parallelComp_step EA EB A B he)

/-- The accessible state set of `A.parallelComp EA EB B` is contained in
`A.accessibleSet ×ˢ B.accessibleSet`. -/
theorem accessibleSet_parallelComp_subset (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) :
    (A.parallelComp EA EB B).accessibleSet ⊆ A.accessibleSet ×ˢ B.accessibleSet :=
  fun _ hp ↦ ⟨hp.fst_of_parallelComp, hp.snd_of_parallelComp⟩

/-- General natural-projection characterization of multi-step evaluation in
`A.parallelComp EA EB B`: for any trace `w` whose events lie in `EA ∪ EB`, evaluation pairs the
evaluations of `A` and `B` on the natural projections `w.filter (· ∈ EA)` and `w.filter (· ∈ EB)`.
-/
theorem evalFrom_parallelComp (EA EB : Set E) [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) (p : X × Y) (w : List E)
    (hw : ∀ e ∈ w, e ∈ EA ∨ e ∈ EB) :
    (A.parallelComp EA EB B).evalFrom p w =
      match A.evalFrom p.1 (w.filter (fun e ↦ decide (e ∈ EA))),
            B.evalFrom p.2 (w.filter (fun e ↦ decide (e ∈ EB))) with
      | some x', some y' => some (x', y')
      | _, _ => none := by
  induction w generalizing p with
  | nil => rfl
  | cons e w ih =>
    have he : e ∈ EA ∨ e ∈ EB := hw e List.mem_cons_self
    have hw' : ∀ a ∈ w, a ∈ EA ∨ a ∈ EB := fun a ha ↦ hw a (List.mem_cons_of_mem e ha)
    by_cases heA : e ∈ EA <;> by_cases heB : e ∈ EB
    · simp only [evalFrom_cons, parallelComp_step_of_shared EA EB A B p heA heB,
        List.filter_cons, decide_eq_true_eq, heA, heB, ↓reduceIte]
      cases hA : A.step p.1 e with
      | none => simp
      | some x' =>
        cases hB : B.step p.2 e with
        | none => simp
        | some y' => simpa using ih (x', y') hw'
    · simp only [evalFrom_cons, parallelComp_step_of_left_private EA EB A B p heA heB,
        List.filter_cons, decide_eq_true_eq, heA, heB, ↓reduceIte]
      cases hA : A.step p.1 e with
      | none => simp
      | some x' => simpa using ih (x', p.2) hw'
    · simp only [evalFrom_cons, parallelComp_step_of_right_private EA EB A B p heA heB,
        List.filter_cons, decide_eq_true_eq, heA, heB, ↓reduceIte]
      cases hB : B.step p.2 e with
      | none => simp
      | some y' => simpa using ih (p.1, y') hw'
    · exact False.elim (he.elim heA heB)

private theorem mem_union_of_evalFrom_parallelComp_eq_some (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) {p q : X × Y} {w : List E}
    (h : (A.parallelComp EA EB B).evalFrom p w = some q) :
    ∀ e ∈ w, e ∈ EA ∨ e ∈ EB := by
  induction w generalizing p with
  | nil => intro _ ha; exact False.elim (List.not_mem_nil ha)
  | cons e w ih =>
    rw [evalFrom_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨p', hp', hw'⟩
    have he : e ∈ EA ∨ e ∈ EB := by
      by_contra hnot
      push Not at hnot
      rw [parallelComp_step_of_not_mem EA EB A B p hnot.1 hnot.2] at hp'
      simp at hp'
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact he
    · exact ih hw' a ha'

/-- General inverse-projection characterization of the generated language of
`A.parallelComp EA EB B`: a trace `w` is generated iff all its events lie in `EA ∪ EB` and its
natural projections belong to `A.generatedLanguage` and `B.generatedLanguage`. -/
theorem mem_generatedLanguage_parallelComp_iff (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) (w : List E) :
    w ∈ (A.parallelComp EA EB B).generatedLanguage ↔
      (∀ e ∈ w, e ∈ EA ∨ e ∈ EB) ∧
        w.filter (fun e ↦ decide (e ∈ EA)) ∈ A.generatedLanguage ∧
        w.filter (fun e ↦ decide (e ∈ EB)) ∈ B.generatedLanguage := by
  rw [mem_generatedLanguage_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, hq⟩
    have hw := mem_union_of_evalFrom_parallelComp_eq_some EA EB A B hq
    refine ⟨hw, ?_⟩
    rw [eval_def, parallelComp_init, evalFrom_parallelComp EA EB A B (A.init, B.init) w hw] at hq
    cases hA : A.evalFrom A.init (w.filter (fun e ↦ decide (e ∈ EA))) <;>
      cases hB : B.evalFrom B.init (w.filter (fun e ↦ decide (e ∈ EB))) <;>
      simp [hA, hB, mem_generatedLanguage_iff, eval_def] at hq ⊢
  · rintro ⟨hw, hA, hB⟩
    rw [mem_generatedLanguage_iff, eval_def, Option.isSome_iff_exists] at hA hB
    rcases hA with ⟨x', hx'⟩
    rcases hB with ⟨y', hy'⟩
    refine ⟨(x', y'), ?_⟩
    rw [eval_def, parallelComp_init, evalFrom_parallelComp EA EB A B (A.init, B.init) w hw,
      hx', hy']

/-- General inverse-projection characterization of the marked language of `A.parallelComp EA EB B`.
-/
theorem mem_markedLanguage_parallelComp_iff (EA EB : Set E)
    [DecidablePred (· ∈ EA)] [DecidablePred (· ∈ EB)]
    (A : DESAutomaton X E) (B : DESAutomaton Y E) (w : List E) :
    w ∈ (A.parallelComp EA EB B).markedLanguage ↔
      (∀ e ∈ w, e ∈ EA ∨ e ∈ EB) ∧
        w.filter (fun e ↦ decide (e ∈ EA)) ∈ A.markedLanguage ∧
        w.filter (fun e ↦ decide (e ∈ EB)) ∈ B.markedLanguage := by
  rw [mem_markedLanguage_iff]
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hq⟩
    have hw := mem_union_of_evalFrom_parallelComp_eq_some EA EB A B hq
    refine ⟨hw, ?_⟩
    rw [eval_def, parallelComp_init, evalFrom_parallelComp EA EB A B (A.init, B.init) w hw] at hq
    cases hA : A.evalFrom A.init (w.filter (fun e ↦ decide (e ∈ EA))) with
    | none => simp [hA] at hq
    | some x'' =>
      cases hB : B.evalFrom B.init (w.filter (fun e ↦ decide (e ∈ EB))) with
      | none => simp [hA, hB] at hq
      | some y'' =>
        simp only [hA, hB, Option.some.injEq, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩
        exact ⟨⟨x'', hx', hA⟩, ⟨y'', hy', hB⟩⟩
  · rintro ⟨hw, ⟨x', hx', hA⟩, ⟨y', hy', hB⟩⟩
    rw [eval_def] at hA hB
    refine ⟨(x', y'), ⟨hx', hy'⟩, ?_⟩
    rw [eval_def, parallelComp_init, evalFrom_parallelComp EA EB A B (A.init, B.init) w hw,
      hA, hB]

/-- Under full synchronization (`EA = Set.univ`, `EB = Set.univ`), evaluation pairs `A.evalFrom` and
`B.evalFrom`. -/
theorem evalFrom_parallelComp_univ (A : DESAutomaton X E) (B : DESAutomaton Y E)
    (p : X × Y) (w : List E) :
    (A.parallelComp Set.univ Set.univ B).evalFrom p w =
      match A.evalFrom p.1 w, B.evalFrom p.2 w with
      | some x', some y' => some (x', y')
      | _, _ => none := by
  simpa using evalFrom_parallelComp Set.univ Set.univ A B p w (fun _ _ ↦ Or.inl trivial)

/-- Under full synchronization, evaluation from the initial state pairs `A.eval` and `B.eval`. -/
theorem eval_parallelComp_univ (A : DESAutomaton X E) (B : DESAutomaton Y E) (w : List E) :
    (A.parallelComp Set.univ Set.univ B).eval w =
      match A.eval w, B.eval w with
      | some x', some y' => some (x', y')
      | _, _ => none :=
  A.evalFrom_parallelComp_univ B (A.init, B.init) w

/-- Under full synchronization, the generated language of `A.parallelComp Set.univ Set.univ B` is
the lattice meet (intersection) `A.generatedLanguage ⊓ B.generatedLanguage`. -/
@[simp]
theorem generatedLanguage_parallelComp_univ (A : DESAutomaton X E) (B : DESAutomaton Y E) :
    (A.parallelComp Set.univ Set.univ B).generatedLanguage =
      A.generatedLanguage ⊓ B.generatedLanguage := by
  ext w
  rw [mem_generatedLanguage_parallelComp_iff, Language.mem_inf]
  simp

/-- Under full synchronization, the marked language of `A.parallelComp Set.univ Set.univ B` is the
lattice meet (intersection) `A.markedLanguage ⊓ B.markedLanguage`. -/
@[simp]
theorem markedLanguage_parallelComp_univ (A : DESAutomaton X E) (B : DESAutomaton Y E) :
    (A.parallelComp Set.univ Set.univ B).markedLanguage =
      A.markedLanguage ⊓ B.markedLanguage := by
  ext w
  rw [mem_markedLanguage_parallelComp_iff, Language.mem_inf]
  simp

/-! ### Indexed synchronous parallel composition -/

/-- Synchronized transition step of an indexed family `(A k)` of DES automata over a shared event
alphabet `E`: an event `e` is enabled at configuration `c : ∀ k, X k` iff every component `A k`
enables `e` at `c k`. -/
noncomputable def piParallelStep {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) (c : ∀ k : ι, X k) (e : E) :
    Option (∀ k : ι, X k) := by
  classical
  exact if h : ∀ k : ι, ((A k).step (c k) e).isSome then
    some (fun k ↦ ((A k).step (c k) e).get (h k))
  else
    none

/-- Characterization of `piParallelStep`: a step from `c` to `c'` via `e` succeeds iff every
component `A k` transitions `c k` to `c' k` via `e`. -/
theorem piParallelStep_eq_some_iff {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) (c c' : ∀ k : ι, X k) (e : E) :
    piParallelStep A c e = some c' ↔ ∀ k : ι, (A k).step (c k) e = some (c' k) := by
  classical
  dsimp [piParallelStep]
  split_ifs with h
  · constructor
    · intro heq k
      have hk := congrFun (Option.some.inj heq) k
      rw [← hk, Option.some_get]
    · intro hk
      congr 1
      funext k
      rw [← Option.some_inj, Option.some_get, hk k]
  · constructor
    · intro heq; simp at heq
    · intro hk
      exact False.elim (h fun k ↦ by simp [hk k])

/-- Indexed synchronous parallel composition $\parallel_{k \in \iota} A_k$ of a family of DES
automata over a shared event alphabet `E`. -/
@[expose]
noncomputable def piParallelComp {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) : DESAutomaton (∀ k : ι, X k) E where
  step := piParallelStep A
  init k := (A k).init
  marked := {c | ∀ k, c k ∈ (A k).marked}

/-- The step function of `piParallelComp A` is `piParallelStep A`. -/
@[simp]
theorem piParallelComp_step {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) :
    (piParallelComp A).step = piParallelStep A := by
  rfl

/-- The initial configuration of `piParallelComp A` is `fun k ↦ (A k).init`. -/
@[simp]
theorem piParallelComp_init {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) :
    (piParallelComp A).init = fun k ↦ (A k).init := by
  rfl

/-- The marked set of `piParallelComp A` is `{c | ∀ k, c k ∈ (A k).marked}`. -/
@[simp]
theorem piParallelComp_marked {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) :
    (piParallelComp A).marked = {c | ∀ k, c k ∈ (A k).marked} := by
  rfl

/-- Characterization of a single step in `piParallelComp A`: transitioning `c` to `c'` via `e`
holds iff every component `A k` transitions `c k` to `c' k` via `e`. -/
theorem piParallelComp_step_eq_some_iff {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) (c c' : ∀ k : ι, X k) (e : E) :
    (piParallelComp A).step c e = some c' ↔ ∀ k : ι, (A k).step (c k) e = some (c' k) :=
  piParallelStep_eq_some_iff A c c' e

/-- Multi-step evaluation characterization for `piParallelComp A`: evaluating `w` from `c` reaches
`c'` iff every component `A k` evaluates `w` from `c k` to `c' k`. -/
theorem piParallelComp_evalFrom_eq_some_iff {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) (c c' : ∀ k : ι, X k) (w : List E) :
    (piParallelComp A).evalFrom c w = some c' ↔
      ∀ k : ι, (A k).evalFrom (c k) w = some (c' k) := by
  induction w generalizing c with
  | nil =>
    simp only [evalFrom_nil, Option.some.injEq, funext_iff]
  | cons e w ih =>
    rw [evalFrom_cons, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨c₁, hc₁, hw⟩ k
      rw [evalFrom_cons, (piParallelComp_step_eq_some_iff A c c₁ e).mp hc₁ k, Option.bind_some]
      exact (ih c₁).mp hw k
    · intro hk
      have hstep : ∀ k, ∃ x', (A k).step (c k) e = some x' ∧
          (A k).evalFrom x' w = some (c' k) :=
        fun k ↦ (Option.bind_eq_some_iff).mp (hk k)
      choose c₁ hc₁ hw₁ using hstep
      exact ⟨c₁, (piParallelComp_step_eq_some_iff A c c₁ e).mpr hc₁, (ih c₁).mpr hw₁⟩

/-- A configuration `c` is accessible in `piParallelComp A` iff some single trace `w` drives every
component `(A k).init` simultaneously to `c k`. -/
theorem piParallelComp_eval_eq_some_iff {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) (c : ∀ k : ι, X k) (w : List E) :
    (piParallelComp A).eval w = some c ↔ ∀ k : ι, (A k).eval w = some (c k) :=
  piParallelComp_evalFrom_eq_some_iff A (fun k ↦ (A k).init) c w

/-- Membership in the generated language of `piParallelComp A`. -/
theorem mem_generatedLanguage_piParallelComp_iff {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) (w : List E) :
    w ∈ (piParallelComp A).generatedLanguage ↔ ∀ k : ι, w ∈ (A k).generatedLanguage := by
  simp only [mem_generatedLanguage_iff, Option.isSome_iff_exists,
    piParallelComp_eval_eq_some_iff]
  exact ⟨fun ⟨c, hc⟩ k ↦ ⟨c k, hc k⟩, fun h ↦ by
    choose c hc using h
    exact ⟨c, hc⟩⟩

/-- The generated language of `piParallelComp A` is the indexed intersection
`⨅ k, (A k).generatedLanguage`. -/
theorem generatedLanguage_piParallelComp {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) :
    (piParallelComp A).generatedLanguage = ⨅ k, (A k).generatedLanguage := by
  ext w
  rw [mem_generatedLanguage_piParallelComp_iff]
  exact Set.mem_iInter.symm

/-- Membership in the marked language of `piParallelComp A`. -/
theorem mem_markedLanguage_piParallelComp_iff {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) (w : List E) :
    w ∈ (piParallelComp A).markedLanguage ↔ ∀ k : ι, w ∈ (A k).markedLanguage := by
  simp only [mem_markedLanguage_iff, piParallelComp_marked, mem_ofPred_eq,
    piParallelComp_eval_eq_some_iff]
  constructor
  · rintro ⟨c, hcm, hce⟩ k
    exact ⟨c k, hcm k, hce k⟩
  · intro h
    choose c hcm hce using h
    exact ⟨c, hcm, hce⟩

/-- The marked language of `piParallelComp A` is the indexed intersection
`⨅ k, (A k).markedLanguage`. -/
theorem markedLanguage_piParallelComp {ι : Type*} {X : ι → Type*}
    (A : ∀ k : ι, DESAutomaton (X k) E) :
    (piParallelComp A).markedLanguage = ⨅ k, (A k).markedLanguage := by
  ext w
  rw [mem_markedLanguage_piParallelComp_iff]
  exact Set.mem_iInter.symm

/-! ### Sanity example -/

example :
    let A : DESAutomaton Bool (Fin 2) :=
      { step := fun b e ↦ if b = false ∧ e = 0 then some true else none
        init := false
        marked := {true} }
    [0] ∈ A.markedLanguage ∧ [] ∉ A.markedLanguage ∧ [0] ∈ A.generatedLanguage ∧
      A.IsAccessible true := by
  intro A
  refine ⟨⟨true, rfl, rfl⟩, ?_, rfl, ⟨[0], rfl⟩⟩
  rintro ⟨x, hx, h⟩
  simp only [DESAutomaton.eval, DESAutomaton.evalFrom, Option.some.injEq] at h
  subst h
  exact Bool.false_ne_true hx

end DESAutomaton

end PaperLib.Computability
