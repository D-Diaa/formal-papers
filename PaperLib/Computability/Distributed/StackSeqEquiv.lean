/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Distributed.StackLinearizability

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Equivalence of Sequential Stack Specifications

This module formalizes the correspondence between the state-based sequential stack specification
(`StackStep` / `stackSeqSpec`), the history-based sequential stack axioms
(`StackSeqHistoryAxioms`), and the concurrent visibility-style stack axioms (`StackVisAxioms`)
on sequential concurrent histories. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Distributed.Stack.IsSequentialHistory`: predicate characterizing concurrent histories in which
  every event has terminated and `ConcurrentHistory.returnsBefore` is total on distinct events.
* `Distributed.Stack.IsSequentialHistory.returnsBeforeEqLinearOrder`: the linear order on events
  induced by real-time precedence in a sequential history.
* `Distributed.Stack.indexStack`: inductively maintained stack of unpopped push indices along an
  ordered enumeration of events.
* `Distributed.Stack.executionVis`: canonical push-to-pop visibility relation induced by a
  sequential execution path matching an ordered enumeration of events.

## Main results

* `Distributed.Stack.IsSequentialHistory.closedSet_eq_univ`: for any sequential history `H` and
  constraint relation `C`, the downward closure `H.closedSet C` equals `Set.univ`.
* `Distributed.Stack.stackVisAxioms_of_stackSeqHistoryAxioms`: on a sequential history `H` with
  typed visibility `vis`, `StackSeqHistoryAxioms H vis` implies
  `StackVisAxioms H vis H.returnsBefore`.
* `Distributed.Stack.stackSeqHistoryAxioms_of_stackVisAxioms`: on a sequential history `H`,
  `StackVisAxioms H vis H.returnsBefore` implies `StackSeqHistoryAxioms H vis`.
* `Distributed.Stack.stackSeqHistoryAxioms_iff_stackVisAxioms`: on a sequential history `H` with
  typed visibility `vis`, `StackSeqHistoryAxioms H vis ↔ StackVisAxioms H vis H.returnsBefore`.
* `Distributed.Stack.exists_executionPath_of_stackSeqHistoryAxioms`: every finite sequential
  history satisfying `StackSeqHistoryAxioms H vis` admits a valid execution path of
  `stackSeqSpec Val` matching its real-time order.
* `Distributed.Stack.historyLinearizable_of_stackSeqHistoryAxioms`: every finite sequential
  history satisfying `StackSeqHistoryAxioms H vis` is linearizable with respect to
  `stackSeqSpec Val`.
* `Distributed.Stack.stackSeqHistoryAxioms_of_executionPath`: conversely, if a sequential history
  `H` admits a valid execution path of `stackSeqSpec Val` matching its real-time order, then
  `executionVis` satisfies `StackSeqHistoryAxioms H`.
* `Distributed.Stack.exists_sequentialHistory_witness`: unconditional non-vacuity witness of a
  three-event sequential history satisfying `IsSequentialHistory`, `StackSeqHistoryAxioms`, and
  `StackVisAxioms`.

## Implementation notes

Public declarations remain in `namespace Distributed.Stack` inside a plain `public section` for
downstream API compatibility.

## References

* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, ISBN 1-55860-348-4.
* M. Herlihy, D. Kozlov, and S. Rajsbaum, *Distributed Computing Through Combinatorial Topology*,
  Morgan Kaufmann, 2014, ISBN 978-0-12-404578-1.
* A. Bouajjani, M. Emmi, C. Enea, and J. Hamza, *Verifying concurrent programs against sequential
  specifications*, in *Programming Languages and Systems (ESOP 2013)*, Lecture Notes in Computer
  Science **7792**, Springer, 2013, pp. 290–309, doi:10.1007/978-3-642-37036-6_17.
* M. Dodds, A. Haas, and C. M. Kirsch, *A scalable, correct time-stamped stack*, in *Proceedings of
  the 42nd ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2015)*,
  pp. 633–646, doi:10.1145/2676726.2676963.
* S. Chakraborty, T. A. Henzinger, A. Sezgin, and V. Vafeiadis, *Aspect-oriented linearizability
  proofs*, Logical Methods in Computer Science **11** (2015), no. 1,
  doi:10.2168/lmcs-11(1:20)2015.

## Tags

linearizability, concurrent stack, sequential history, visibility axioms, LIFO
-/

public section

namespace Distributed.Stack

open Distributed

universe u v

/-! ### Sequential histories and their order-theoretic properties -/

/-- A concurrent history `H` is sequential if every event has terminated and `H.returnsBefore`
orders every pair of distinct events. -/
structure IsSequentialHistory {Ev : Type u} {Op : Type v} {Out : Type*}
    (H : ConcurrentHistory Ev Op Out) : Prop where
  /-- Every event in `H` has terminated. -/
  terminated : ∀ x : Ev, x ∈ H.terminatedSet
  /-- Distinct events in `H` do not overlap in real time. -/
  total_returnsBefore : ∀ x y : Ev, x ≠ y → H.returnsBefore x y ∨ H.returnsBefore y x

/-- Propositional unfolding of `IsSequentialHistory`. -/
theorem IsSequentialHistory_def {Ev : Type u} {Op : Type v} {Out : Type*}
    (H : ConcurrentHistory Ev Op Out) :
    IsSequentialHistory H =
      ((∀ x : Ev, x ∈ H.terminatedSet) ∧
        (∀ x y : Ev, x ≠ y → H.returnsBefore x y ∨ H.returnsBefore y x)) := by
  ext
  exact ⟨fun h ↦ ⟨h.terminated, h.total_returnsBefore⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of `IsSequentialHistory`. -/
@[simp]
theorem IsSequentialHistory_iff {Ev : Type u} {Op : Type v} {Out : Type*}
    (H : ConcurrentHistory Ev Op Out) :
    IsSequentialHistory H ↔
      (∀ x : Ev, x ∈ H.terminatedSet) ∧
        (∀ x y : Ev, x ≠ y → H.returnsBefore x y ∨ H.returnsBefore y x) :=
  ⟨fun h ↦ ⟨h.terminated, h.total_returnsBefore⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsSequentialHistory

variable {Ev : Type u} {Op : Type v} {Out : Type*}
  {H : ConcurrentHistory Ev Op Out}

/-- In a sequential history `H`, every event belongs to `H.closedSet C` for any relation `C`. -/
theorem mem_closedSet (hseq : IsSequentialHistory H) (C : Ev → Ev → Prop) (x : Ev) :
    x ∈ H.closedSet C :=
  H.terminatedSet_subset_closedSet C (hseq.terminated x)

/-- In a sequential history `H`, the downward closure `H.closedSet C` equals `Set.univ`. -/
theorem closedSet_eq_univ (hseq : IsSequentialHistory H) (C : Ev → Ev → Prop) :
    H.closedSet C = Set.univ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ hseq.mem_closedSet C x⟩

/-- In a sequential history `H`, distinct events `x` and `y` with `¬ H.returnsBefore x y` satisfy
`H.returnsBefore y x`. -/
theorem returnsBefore_of_not_returnsBefore (hseq : IsSequentialHistory H) {x y : Ev}
    (hne : x ≠ y) (hnot : ¬ H.returnsBefore x y) : H.returnsBefore y x :=
  (hseq.total_returnsBefore x y hne).resolve_left hnot

/-- In a sequential history `H`, `¬ H.returnsBeforeEq x y` implies `H.returnsBefore y x`. -/
theorem returnsBefore_of_not_returnsBeforeEq (hseq : IsSequentialHistory H) {x y : Ev}
    (hnot : ¬ H.returnsBeforeEq x y) : H.returnsBefore y x := by
  rw [ConcurrentHistory.returnsBeforeEq_iff, not_or] at hnot
  exact hseq.returnsBefore_of_not_returnsBefore hnot.1 hnot.2

/-- In a sequential history `H`, `H.returnsBefore y x` implies `¬ H.returnsBeforeEq x y`. -/
theorem not_returnsBeforeEq_of_returnsBefore {Ev : Type u} {Op : Type v} {Out : Type*}
    {H : ConcurrentHistory Ev Op Out} {a b : Ev}
    (h : H.returnsBefore b a) : ¬ H.returnsBeforeEq a b := by
  rw [ConcurrentHistory.returnsBeforeEq_iff]
  rintro (rfl | hba)
  · exact H.returnsBefore_irrefl _ h
  · exact H.returnsBefore_asymm h hba

/-- In a sequential history `H`, reflexive real-time precedence `H.returnsBeforeEq` is total. -/
theorem returnsBeforeEq_total (hseq : IsSequentialHistory H) (a b : Ev) :
    H.returnsBeforeEq a b ∨ H.returnsBeforeEq b a := by
  by_cases hab : a = b
  · exact Or.inl ((ConcurrentHistory.returnsBeforeEq_iff H a b).mpr (Or.inl hab))
  · rcases hseq.total_returnsBefore a b hab with h1 | h2
    · exact Or.inl ((ConcurrentHistory.returnsBeforeEq_iff H a b).mpr (Or.inr h1))
    · exact Or.inr ((ConcurrentHistory.returnsBeforeEq_iff H b a).mpr (Or.inr h2))

/-- The `LinearOrder` induced by real-time precedence on the event type of a sequential history. -/
@[instance_reducible]
noncomputable def returnsBeforeEqLinearOrder (hseq : IsSequentialHistory H) :
    LinearOrder Ev :=
  let _ := Classical.decRel H.returnsBeforeEq
  let _ := Classical.decEq Ev
  let _ := Classical.decRel H.returnsBefore
  { le := H.returnsBeforeEq
    lt := H.returnsBefore
    le_refl := H.returnsBeforeEq_refl
    le_trans := fun _ _ _ ↦ H.returnsBeforeEq_trans
    lt_iff_le_not_ge := fun a b ↦
      ⟨fun hab ↦ ⟨(ConcurrentHistory.returnsBeforeEq_iff H a b).mpr (Or.inr hab),
          not_returnsBeforeEq_of_returnsBefore hab⟩,
        fun ⟨hle, hnot⟩ ↦ by
          rcases (ConcurrentHistory.returnsBeforeEq_iff H a b).mp hle with rfl | hab
          · exact (hnot (H.returnsBeforeEq_refl a)).elim
          · exact hab⟩
    le_antisymm := fun _ _ ↦ H.returnsBeforeEq_antisymm
    le_total := hseq.returnsBeforeEq_total
    toDecidableLE := Classical.decRel H.returnsBeforeEq
    toDecidableEq := Classical.decEq Ev
    toDecidableLT := Classical.decRel H.returnsBefore }

/-- Propositional unfolding of `IsSequentialHistory.returnsBeforeEqLinearOrder`. -/
theorem returnsBeforeEqLinearOrder_def (hseq : IsSequentialHistory H) :
    hseq.returnsBeforeEqLinearOrder =
      (let _ := Classical.decRel H.returnsBeforeEq
      let _ := Classical.decEq Ev
      let _ := Classical.decRel H.returnsBefore
      { le := H.returnsBeforeEq
        lt := H.returnsBefore
        le_refl := H.returnsBeforeEq_refl
        le_trans := fun _ _ _ ↦ H.returnsBeforeEq_trans
        lt_iff_le_not_ge := fun a b ↦ by
          rw [ConcurrentHistory.returnsBeforeEq_iff, ConcurrentHistory.returnsBeforeEq_iff]
          constructor
          · intro hab
            refine ⟨Or.inr hab, ?_⟩
            rintro (rfl | hba)
            · exact H.returnsBefore_irrefl _ hab
            · exact H.returnsBefore_asymm hab hba
          · rintro ⟨rfl | hab, hnot⟩
            · exact (hnot (Or.inl rfl)).elim
            · exact hab
        le_antisymm := fun _ _ ↦ H.returnsBeforeEq_antisymm
        le_total := hseq.returnsBeforeEq_total
        toDecidableLE := Classical.decRel H.returnsBeforeEq
        toDecidableEq := Classical.decEq Ev
        toDecidableLT := Classical.decRel H.returnsBefore }) := by
  rfl

/-- Characterization of `≤` in `IsSequentialHistory.returnsBeforeEqLinearOrder`. -/
@[simp]
theorem returnsBeforeEqLinearOrder_le_iff (hseq : IsSequentialHistory H) (a b : Ev) :
    hseq.returnsBeforeEqLinearOrder.le a b ↔ H.returnsBeforeEq a b :=
  Iff.rfl

/-- Characterization of `<` in `IsSequentialHistory.returnsBeforeEqLinearOrder`. -/
@[simp]
theorem returnsBeforeEqLinearOrder_lt_iff (hseq : IsSequentialHistory H) (a b : Ev) :
    hseq.returnsBeforeEqLinearOrder.lt a b ↔ H.returnsBefore a b :=
  Iff.rfl

end IsSequentialHistory

/-! ### Equivalence between sequential history axioms and visibility axioms -/

private theorem not_sepRefl_returnsBefore_iff {Ev : Type u} {Op : Type v} {Out : Type*}
    {H : ConcurrentHistory Ev Op Out} (hseq : IsSequentialHistory H) (x y : Ev) :
    ¬ sepRefl H.returnsBefore x y ↔ H.returnsBefore y x := by
  rw [sepRefl_iff, not_or]
  constructor
  · rintro ⟨hne, hnot⟩
    exact hseq.returnsBefore_of_not_returnsBefore hne hnot
  · intro hyx
    refine ⟨?_, H.returnsBefore_asymm hyx⟩
    rintro rfl
    exact H.returnsBefore_irrefl x hyx

private theorem transGen_constraintRel_returnsBefore {Ev : Type u} {Op : Type v} {Out : Type*}
    {H : ConcurrentHistory Ev Op Out} {vis : Ev → Ev → Prop}
    (hstep : ∀ a b, vis a b → H.returnsBefore a b) {x y : Ev}
    (htrans : Relation.TransGen (constraintRel vis H.returnsBefore) x y) :
    H.returnsBefore x y := by
  induction htrans with
  | single hab =>
    rw [constraintRel_iff] at hab
    exact hab.elim (hstep _ _) id
  | tail _ hbc ih =>
    rw [constraintRel_iff] at hbc
    exact H.returnsBefore_trans ih (hbc.elim (hstep _ _) id)

private theorem stackPostPred_of_return_completion {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {vis : Ev → Ev → Prop}
    (hseq : IsSequentialHistory H)
    (hvis : StackVisAxiomsOn H
      (H.closedSet (constraintRel vis H.returnsBefore)) vis H.returnsBefore)
    {x : Ev} {v : StackOut Val} (hx : H.output x = some v) :
    stackPostPred H (H.closedSet (constraintRel vis H.returnsBefore)) vis H.returnsBefore x v := by
  rcases hvis.return_completion x (hseq.mem_closedSet _ x) with ⟨w, hpost, hterm⟩
  have hw : v = w := Option.some.inj (hx.symm.trans (hterm (hseq.terminated x)))
  exact hw ▸ hpost

/-- On a sequential history `H`, if `vis` is typed (only relating push events to pop events), then
`StackSeqHistoryAxioms H vis` implies `StackVisAxioms H vis H.returnsBefore`. -/
theorem stackVisAxioms_of_stackSeqHistoryAxioms {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {vis : Ev → Ev → Prop}
    (hseq : IsSequentialHistory H) (hax : StackSeqHistoryAxioms H vis)
    (htyped : ∀ u o, vis u o → isPushEvent H u ∧ isPopEvent H o) :
    StackVisAxioms H vis H.returnsBefore := by
  rw [StackVisAxioms_iff]
  refine
    { concurrent_lifo := ?_
      pop_uniqueness := ?_
      no_future_dependence := ?_
      return_completion := ?_ }
  · intro u₁ _ u₂ _ o₁ _ hu₁ hu₂ ho₁ hvis hnot₁ hnot₂
    have h12 : H.returnsBefore u₁ u₂ := (not_sepRefl_returnsBefore_iff hseq u₂ u₁).mp hnot₂
    have h2o : H.returnsBefore u₂ o₁ := (not_sepRefl_returnsBefore_iff hseq o₁ u₂).mp hnot₁
    rcases hax.lifo u₁ u₂ o₁ hu₁ hu₂ ho₁ hvis h12 h2o with ⟨o₂, ho₂pop, hvis₂, hrb₂⟩
    exact ⟨o₂, hseq.mem_closedSet _ o₂, ho₂pop, hvis₂, hrb₂⟩
  · intro u _ o₁ _ o₂ _ hu ho₁ ho₂ h₁ h₂
    exact hax.pop_uniqueness u o₁ o₂ hu ho₁ ho₂ h₁ h₂
  · intro x y htrans
    rw [H.transGen_closedSet_iff] at htrans
    have hrb : H.returnsBefore x.1 y.1 :=
      transGen_constraintRel_returnsBefore
        (fun a b hab ↦ let ⟨ha, hb⟩ := htyped a b hab; hax.past_dependence a b ha hb hab)
        htrans
    exact IsSequentialHistory.not_returnsBeforeEq_of_returnsBefore hrb
  · intro x _
    have hterm : x ∈ H.terminatedSet := hseq.terminated x
    rcases Option.isSome_iff_exists.mp ((H.mem_terminatedSet_iff_output_isSome x).mp hterm) with
      ⟨v, hv⟩
    refine ⟨v, ?_, fun _ ↦ hv⟩
    rcases isPushEvent_or_isPopEvent H x with hxpush | hxpop
    · have hvunit : v = .unit := hax.push_out x v hxpush hv
      exact (stackPostPred_push_iff H _ vis H.returnsBefore hxpush v).mpr hvunit
    · cases v with
      | unit =>
        exact (hax.pop_not_unit x hxpop hv).elim
      | val a =>
        rcases hax.nonempty_pop x a hxpop hv with ⟨u, hopu, hvisu⟩
        exact (stackPostPred_pop_val_iff H _ vis H.returnsBefore hxpop a).mpr
          ⟨u, hseq.mem_closedSet _ u, hopu, hvisu⟩
      | empty =>
        refine (stackPostPred_pop_empty_iff H _ vis H.returnsBefore hxpop).mpr ?_
        intro u _ hupush hnot
        have hrb : H.returnsBefore u x := (not_sepRefl_returnsBefore_iff hseq x u).mp hnot
        rcases hax.empty_pop x hxpop hv u hupush hrb with ⟨o₂, ho₂pop, ho₂vis, ho₂rb⟩
        exact ⟨o₂, hseq.mem_closedSet _ o₂, ho₂pop, ho₂vis, ho₂rb⟩

/-- On a sequential history `H`, `StackVisAxioms H vis H.returnsBefore` implies
`StackSeqHistoryAxioms H vis`. -/
theorem stackSeqHistoryAxioms_of_stackVisAxioms {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {vis : Ev → Ev → Prop}
    (hseq : IsSequentialHistory H) (hvis : StackVisAxioms H vis H.returnsBefore) :
    StackSeqHistoryAxioms H vis := by
  rw [StackVisAxioms_iff] at hvis
  refine
    { lifo := ?_
      pop_uniqueness := ?_
      past_dependence := ?_
      nonempty_pop := ?_
      empty_pop := ?_
      pop_not_unit := ?_
      push_out := ?_ }
  · intro u₁ u₂ o₁ hu₁ hu₂ ho₁ hvis₁ h12 h2o
    have hnot₁ : ¬ sepRefl H.returnsBefore o₁ u₂ :=
      (not_sepRefl_returnsBefore_iff hseq o₁ u₂).mpr h2o
    have hnot₂ : ¬ sepRefl H.returnsBefore u₂ u₁ :=
      (not_sepRefl_returnsBefore_iff hseq u₂ u₁).mpr h12
    rcases hvis.concurrent_lifo u₁ (hseq.mem_closedSet _ u₁) u₂ (hseq.mem_closedSet _ u₂)
        o₁ (hseq.mem_closedSet _ o₁) hu₁ hu₂ ho₁ hvis₁ hnot₁ hnot₂ with
      ⟨o₂, _, ho₂pop, ho₂vis, ho₂rb⟩
    exact ⟨o₂, ho₂pop, ho₂vis, ho₂rb⟩
  · intro u o₁ o₂ hu ho₁ ho₂ h₁ h₂
    exact hvis.pop_uniqueness u (hseq.mem_closedSet _ u) o₁ (hseq.mem_closedSet _ o₁)
      o₂ (hseq.mem_closedSet _ o₂) hu ho₁ ho₂ h₁ h₂
  · intro u o _ _ huo
    let xu : ↥(H.closedSet (constraintRel vis H.returnsBefore)) := ⟨u, hseq.mem_closedSet _ u⟩
    let xo : ↥(H.closedSet (constraintRel vis H.returnsBefore)) := ⟨o, hseq.mem_closedSet _ o⟩
    have htrans : Relation.TransGen
        (fun a b : ↥(H.closedSet (constraintRel vis H.returnsBefore)) ↦
          constraintRel vis H.returnsBefore a.1 b.1) xu xo :=
      Relation.TransGen.single ((constraintRel_iff vis H.returnsBefore u o).mpr (Or.inl huo))
    exact hseq.returnsBefore_of_not_returnsBeforeEq (hvis.no_future_dependence xu xo htrans)
  · intro o v hopop hout
    have hpost := stackPostPred_of_return_completion hseq hvis hout
    rcases (stackPostPred_pop_val_iff H _ vis H.returnsBefore hopop v).mp hpost with
      ⟨u, _, hopu, hvisu⟩
    exact ⟨u, hopu, hvisu⟩
  · intro o₁ ho₁pop ho₁out u hupush hrb
    have hpost := stackPostPred_of_return_completion hseq hvis ho₁out
    have hempty := (stackPostPred_pop_empty_iff H _ vis H.returnsBefore ho₁pop).mp hpost
    have hnot : ¬ sepRefl H.returnsBefore o₁ u :=
      (not_sepRefl_returnsBefore_iff hseq o₁ u).mpr hrb
    rcases hempty u (hseq.mem_closedSet _ u) hupush hnot with ⟨o₂, _, ho₂pop, ho₂vis, ho₂rb⟩
    exact ⟨o₂, ho₂pop, ho₂vis, ho₂rb⟩
  · intro o hopop hout
    exact (stackPostPred_pop_unit_iff H _ vis H.returnsBefore hopop).mp
      (stackPostPred_of_return_completion hseq hvis hout)
  · intro u v hupush hout
    exact (stackPostPred_push_iff H _ vis H.returnsBefore hupush v).mp
      (stackPostPred_of_return_completion hseq hvis hout)

/-- On a sequential history `H` with typed visibility `vis` (relating only pushes to pops),
the history-based sequential stack axioms `StackSeqHistoryAxioms H vis` are equivalent to the
concurrent visibility-style stack axioms `StackVisAxioms H vis H.returnsBefore`. -/
theorem stackSeqHistoryAxioms_iff_stackVisAxioms {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {vis : Ev → Ev → Prop}
    (hseq : IsSequentialHistory H)
    (htyped : ∀ u o, vis u o → isPushEvent H u ∧ isPopEvent H o) :
    StackSeqHistoryAxioms H vis ↔ StackVisAxioms H vis H.returnsBefore :=
  ⟨fun hax ↦ stackVisAxioms_of_stackSeqHistoryAxioms hseq hax htyped,
   fun hvis ↦ stackSeqHistoryAxioms_of_stackVisAxioms hseq hvis⟩

/-! ### Correspondence with sequential execution paths -/

private noncomputable def subtypeUnivOrderIso {Ev : Type u} {Op : Type v} {Out : Type*}
    {H : ConcurrentHistory Ev Op Out} (hseq : IsSequentialHistory H)
    (C : Ev → Ev → Prop) :
    let _ : LinearOrder Ev := hseq.returnsBeforeEqLinearOrder
    ↥(H.closedSet C) ≃o Ev :=
  let _ : LinearOrder Ev := hseq.returnsBeforeEqLinearOrder
  { toFun := fun x ↦ x.1
    invFun := fun x ↦ ⟨x, hseq.mem_closedSet C x⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {_ _} ↦ Iff.rfl }

private theorem card_closedSet_eq_card {Ev : Type u} [Fintype Ev]
    {Op : Type v} {Out : Type*} {H : ConcurrentHistory Ev Op Out}
    (hseq : IsSequentialHistory H) (C : Ev → Ev → Prop)
    [Fintype ↥(H.closedSet C)] :
    Fintype.card ↥(H.closedSet C) = Fintype.card Ev := by
  refine Fintype.card_of_subtype Finset.univ ?_
  intro x
  simp [hseq.mem_closedSet C x]

private def castExecutionPath {State : Type u} {Op : Type v} {Out : Type*}
    (spec : SequentialSpec State Op Out) {n m : ℕ} (h : n = m)
    (P : ExecutionPath spec n) : ExecutionPath spec m :=
  h ▸ P

@[simp]
private theorem castExecutionPath_op {State : Type u} {Op : Type v} {Out : Type*}
    (spec : SequentialSpec State Op Out) {n m : ℕ} (h : n = m)
    (P : ExecutionPath spec n) (i : Fin m) :
    (castExecutionPath spec h P).op i = P.op (Fin.cast h.symm i) := by
  subst h
  rfl

@[simp]
private theorem castExecutionPath_output {State : Type u} {Op : Type v} {Out : Type*}
    (spec : SequentialSpec State Op Out) {n m : ℕ} (h : n = m)
    (P : ExecutionPath spec n) (i : Fin m) :
    (castExecutionPath spec h P).output i = P.output (Fin.cast h.symm i) := by
  subst h
  rfl

private theorem happensBeforeOn_returnsBefore {Ev : Type u} {Op : Type v} {Out : Type*}
    {H : ConcurrentHistory Ev Op Out} {D : Set Ev} {vis : Ev → Ev → Prop}
    (hstep : ∀ a b, vis a b → H.returnsBefore a b) {x y : ↥D}
    (hhb : H.happensBeforeOn D (constraintRel vis H.returnsBefore) x y) :
    H.returnsBefore x.1 y.1 := by
  rw [H.happensBeforeOn_iff] at hhb
  induction hhb with
  | single hab =>
    rcases hab with hC | hrb
    · exact ((constraintRel_iff vis H.returnsBefore _ _).mp hC).elim (hstep _ _) id
    · exact hrb
  | tail _ hbc ih =>
    rcases hbc with hC | hrb
    · exact H.returnsBefore_trans ih
        (((constraintRel_iff vis H.returnsBefore _ _).mp hC).elim (hstep _ _) id)
    · exact H.returnsBefore_trans ih hrb

/-- Every finite sequential history `H` satisfying `StackSeqHistoryAxioms H vis` admits a valid
execution path of `stackSeqSpec Val` matching the real-time linear order of `H`. -/
theorem exists_executionPath_of_stackSeqHistoryAxioms {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} [Fintype Ev]
    {vis : Ev → Ev → Prop} (hseq : IsSequentialHistory H)
    (hax : StackSeqHistoryAxioms H vis) :
    let _ : LinearOrder Ev := hseq.returnsBeforeEqLinearOrder
    let ord := Fintype.orderIsoFinOfCardEq Ev rfl
    ∃ P : ExecutionPath (stackSeqSpec Val) (Fintype.card Ev),
      ∀ i : Fin (Fintype.card Ev),
        P.op i = H.op (ord i) ∧ ∀ v, H.output (ord i) = some v → P.output i = v := by
  classical
  -- Step 1: Restrict `vis` to typed push-to-pop pairs and lift to `StackVisAxioms`.
  let vis' : Ev → Ev → Prop := fun u o ↦ isPushEvent H u ∧ isPopEvent H o ∧ vis u o
  have htyped' : ∀ u o, vis' u o → isPushEvent H u ∧ isPopEvent H o :=
    fun _ _ h ↦ ⟨h.1, h.2.1⟩
  have hax' : StackSeqHistoryAxioms H vis' :=
    { lifo := fun u₁ u₂ o₁ hu₁ hu₂ ho₁ h1 h12 h2o ↦ by
        rcases hax.lifo u₁ u₂ o₁ hu₁ hu₂ ho₁ h1.2.2 h12 h2o with ⟨o₂, ho₂pop, ho₂vis, ho₂rb⟩
        exact ⟨o₂, ho₂pop, ⟨hu₂, ho₂pop, ho₂vis⟩, ho₂rb⟩
      pop_uniqueness := fun u o₁ o₂ hu ho₁ ho₂ h1 h2 ↦
        hax.pop_uniqueness u o₁ o₂ hu ho₁ ho₂ h1.2.2 h2.2.2
      past_dependence := fun u o hu ho h ↦ hax.past_dependence u o hu ho h.2.2
      nonempty_pop := fun o v hopop hout ↦ by
        rcases hax.nonempty_pop o v hopop hout with ⟨u, hopu, hvisu⟩
        exact ⟨u, hopu, ⟨isPushEvent_of_op hopu, hopop, hvisu⟩⟩
      empty_pop := fun o₁ ho₁pop ho₁out u hupush hrb ↦ by
        rcases hax.empty_pop o₁ ho₁pop ho₁out u hupush hrb with ⟨o₂, ho₂pop, ho₂vis, ho₂rb⟩
        exact ⟨o₂, ho₂pop, ⟨hupush, ho₂pop, ho₂vis⟩, ho₂rb⟩
      pop_not_unit := hax.pop_not_unit
      push_out := hax.push_out }
  have hvis : StackVisAxioms H vis' H.returnsBefore :=
    stackVisAxioms_of_stackSeqHistoryAxioms hseq hax' htyped'
  rw [StackVisAxioms_iff] at hvis
  -- Step 2: Verify `H.returnsBeforeEq` linearly extends `happensBeforeEqOn` on `D`.
  let D : Set Ev := H.closedSet (constraintRel vis' H.returnsBefore)
  let _ : LinearOrder Ev := hseq.returnsBeforeEqLinearOrder
  let L : LinearOrder ↥D := inferInstance
  have hpast' : ∀ u o, vis' u o → H.returnsBefore u o :=
    fun u o h ↦ hax.past_dependence u o h.1 h.2.1 h.2.2
  have hext : ∀ x y : ↥D, H.happensBeforeEqOn D (constraintRel vis' H.returnsBefore) x y →
      L.le x y := by
    intro x y hxy
    rcases (H.happensBeforeEqOn_iff D (constraintRel vis' H.returnsBefore) x y).mp hxy with
      rfl | hhb
    · exact L.le_refl x
    · exact (ConcurrentHistory.returnsBeforeEq_iff H x.1 y.1).mpr
        (Or.inr (happensBeforeOn_returnsBefore hpast' hhb))
  -- Step 3: Build the matching `ExecutionPath` along `returnsBeforeEqLinearOrder`.
  have htot : StackTotalOrderProps H D vis' L :=
    stackTotalOrderProps_of_linearExtension hvis L hext
  have hvisL : ∀ x y : ↥D, vis' x.1 y.1 → L.le x y := fun x y h ↦
    (ConcurrentHistory.returnsBeforeEq_iff H x.1 y.1).mpr (Or.inr (hpast' x.1 y.1 h))
  let ordEv : Fin (Fintype.card Ev) ≃o Ev := Fintype.orderIsoFinOfCardEq Ev rfl
  let ordD : Fin (Fintype.card Ev) ≃o ↥D :=
    ordEv.trans (subtypeUnivOrderIso hseq (constraintRel vis' H.returnsBefore)).symm
  rcases exists_matching_executionPath htot hvisL ordD le_rfl with ⟨P, hP⟩
  rw [MatchesPrefix_iff] at hP
  refine ⟨P, fun i ↦ ?_⟩
  simpa [ordD, subtypeUnivOrderIso] using hP i

/-- Every finite sequential history `H` satisfying `StackSeqHistoryAxioms H vis` is linearizable
with respect to `stackSeqSpec Val`. -/
theorem historyLinearizable_of_stackSeqHistoryAxioms {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} [Finite Ev]
    {vis : Ev → Ev → Prop} (hseq : IsSequentialHistory H)
    (hax : StackSeqHistoryAxioms H vis) :
    HistoryLinearizable (stackSeqSpec Val) H := by
  classical
  let _ : Fintype Ev := Fintype.ofFinite Ev
  rcases exists_executionPath_of_stackSeqHistoryAxioms hseq hax with ⟨P, hP⟩
  let C : Ev → Ev → Prop := H.returnsBefore
  let D : Set Ev := H.closedSet C
  let _ : LinearOrder Ev := hseq.returnsBeforeEqLinearOrder
  let L : LinearOrder ↥D := inferInstance
  let _ : Fintype ↥D := Fintype.ofFinite ↥D
  have hcard : Fintype.card ↥D = Fintype.card Ev := card_closedSet_eq_card hseq C
  rw [HistoryLinearizable_iff]
  refine ⟨C, L,
    fun _ _ h ↦ (ConcurrentHistory.returnsBeforeEq_iff H _ _).mpr (Or.inr h),
    fun _ _ h ↦ (ConcurrentHistory.returnsBeforeEq_iff H _ _).mpr (Or.inr h), ?_⟩
  rw [SequentiallySound_iff]
  let ordEv : Fin (Fintype.card Ev) ≃o Ev := Fintype.orderIsoFinOfCardEq Ev rfl
  let ordD : Fin (Fintype.card ↥D) ≃o ↥D := Fintype.orderIsoFinOfCardEq ↥D rfl
  let iso : Fin (Fintype.card ↥D) ≃o Fin (Fintype.card Ev) :=
    (ordD.trans (subtypeUnivOrderIso hseq C)).trans ordEv.symm
  have hiso_eq : iso = Fin.castOrderIso hcard := Subsingleton.elim _ _
  refine ⟨castExecutionPath (stackSeqSpec Val) hcard.symm P, ?_⟩
  rw [MatchesPrefix_iff]
  intro i
  have hord_eq : (ordD.toEquiv ⟨i.val, Nat.lt_of_lt_of_le i.isLt le_rfl⟩).1 =
      ordEv (Fin.cast hcard i) := by
    have h1 : ordEv (iso i) = (ordD i).1 := by
      simp only [iso, OrderIso.trans_apply, OrderIso.apply_symm_apply]
      rfl
    rw [hiso_eq, Fin.castOrderIso_apply] at h1
    exact h1.symm
  rcases hP (Fin.cast hcard i) with ⟨hop, hout⟩
  have hcast_eq : Fin.cast hcard.symm.symm i = Fin.cast hcard i := rfl
  refine ⟨?_, ?_⟩
  · rw [castExecutionPath_op, hcast_eq, hord_eq]
    exact hop
  · intro v hv
    have hv' : H.output (ordEv (Fin.cast hcard i)) = some v := by
      rw [← hord_eq]
      exact hv
    rw [castExecutionPath_output, hcast_eq]
    exact hout v hv'

/-! ### Converse: from sequential execution paths to history-based stack axioms -/

/-- Inductively maintained stack of unpopped push indices after `k` steps of an ordered
enumeration `ord` of events. -/
noncomputable def indexStack {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) : (k : ℕ) → k ≤ N → List (Fin N)
  | 0, _ => []
  | k + 1, hk =>
    let _ := Classical.decPred (isPushEvent H)
    let idx : Fin N := ⟨k, hk⟩
    let prev := indexStack H ord k (Nat.le_of_succ_le hk)
    if isPushEvent H (ord idx) then idx :: prev else prev.tail

/-- Base case unfolding of `indexStack` at `0`. -/
@[simp]
theorem indexStack_zero {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) (h0 : 0 ≤ N) :
    indexStack H ord 0 h0 = [] := by
  simp [indexStack]

/-- Push-step unfolding of `indexStack`. -/
theorem indexStack_step_push {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) {k : ℕ} (hk : k + 1 ≤ N)
    (hpush : isPushEvent H (ord ⟨k, hk⟩)) :
    indexStack H ord (k + 1) hk = ⟨k, hk⟩ :: indexStack H ord k (Nat.le_of_succ_le hk) := by
  simp [indexStack, hpush]

/-- Pop-step unfolding of `indexStack`. -/
theorem indexStack_step_pop {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) {k : ℕ} (hk : k + 1 ≤ N)
    (hpop : isPopEvent H (ord ⟨k, hk⟩)) :
    indexStack H ord (k + 1) hk = (indexStack H ord k (Nat.le_of_succ_le hk)).tail := by
  have hnot : ¬ isPushEvent H (ord ⟨k, hk⟩) :=
    fun hp ↦ not_isPushEvent_and_isPopEvent H _ ⟨hp, hpop⟩
  simp [indexStack, hnot]

private theorem head?_eq_some_mem {α : Type*} {l : List α} {a : α} (h : l.head? = some a) :
    a ∈ l :=
  List.mem_of_mem_head? (Option.mem_def.mpr h)

private theorem indexStack_lt {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) :
    ∀ (k : ℕ) (hk : k ≤ N) (i : Fin N),
      i ∈ indexStack H ord k hk → i.val < k ∧ isPushEvent H (ord i)
  | 0, _, i, hi => by simp at hi
  | k + 1, hk, i, hi => by
    have ih := indexStack_lt H ord k (Nat.le_of_succ_le hk) i
    by_cases hpush : isPushEvent H (ord ⟨k, hk⟩)
    · rw [indexStack_step_push H ord hk hpush, List.mem_cons] at hi
      rcases hi with rfl | hi'
      · exact ⟨Nat.lt_succ_self k, hpush⟩
      · rcases ih hi' with ⟨hlt, hp⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
    · have hpop : isPopEvent H (ord ⟨k, hk⟩) :=
        (isPushEvent_or_isPopEvent H _).resolve_left hpush
      rw [indexStack_step_pop H ord hk hpop] at hi
      rcases ih (List.mem_of_mem_tail hi) with ⟨hlt, hp⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hp⟩

private theorem indexStack_pairwise_gt {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) :
    ∀ (k : ℕ) (hk : k ≤ N),
      List.Pairwise (fun a b : Fin N ↦ b < a) (indexStack H ord k hk)
  | 0, _ => List.Pairwise.nil
  | k + 1, hk => by
    have ih := indexStack_pairwise_gt H ord k (Nat.le_of_succ_le hk)
    by_cases hpush : isPushEvent H (ord ⟨k, hk⟩)
    · rw [indexStack_step_push H ord hk hpush]
      refine List.Pairwise.cons (fun b hb ↦ ?_) ih
      exact Fin.lt_def.mpr (indexStack_lt H ord k (Nat.le_of_succ_le hk) b hb).1
    · have hpop : isPopEvent H (ord ⟨k, hk⟩) :=
        (isPushEvent_or_isPopEvent H _).resolve_left hpush
      rw [indexStack_step_pop H ord hk hpop]
      exact ih.tail

private theorem indexStack_nodup {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) (k : ℕ) (hk : k ≤ N) :
    (indexStack H ord k hk).Nodup :=
  (indexStack_pairwise_gt H ord k hk).imp fun h ↦ ne_of_gt h

private theorem indexStack_push_mem_or_popped {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) :
    ∀ (k : ℕ) (hk : k ≤ N) (i : Fin N),
      i.val < k → isPushEvent H (ord i) →
      i ∈ indexStack H ord k hk ∨
        ∃ j : Fin N, ∃ hj : j.val + 1 ≤ N,
          i < j ∧ j.val < k ∧ isPopEvent H (ord j) ∧
          (indexStack H ord j.val (Nat.le_of_succ_le hj)).head? = some i
  | 0, _, i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hik, hipush => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik' | rfl
    · rcases indexStack_push_mem_or_popped H ord k (Nat.le_of_succ_le hk) i hik' hipush with
        hmem | ⟨j, hj, hij, hjk, hjpop, hjhead⟩
      · by_cases hkpush : isPushEvent H (ord ⟨k, hk⟩)
        · left
          rw [indexStack_step_push H ord hk hkpush]
          exact List.mem_cons_of_mem _ hmem
        · have hkpop : isPopEvent H (ord ⟨k, hk⟩) :=
            (isPushEvent_or_isPopEvent H _).resolve_left hkpush
          cases hst : indexStack H ord k (Nat.le_of_succ_le hk) with
          | nil =>
            rw [hst] at hmem
            cases hmem
          | cons hd tl =>
            rw [hst, List.mem_cons] at hmem
            rcases hmem with rfl | htl
            · right
              exact ⟨⟨k, hk⟩, hk, Fin.lt_def.mpr hik', Nat.lt_succ_self k, hkpop,
                by rw [hst, List.head?_cons]⟩
            · left
              rw [indexStack_step_pop H ord hk hkpop, hst, List.tail_cons]
              exact htl
      · right
        exact ⟨j, hj, hij, Nat.lt_succ_of_lt hjk, hjpop, hjhead⟩
    · left
      have heq : (⟨i.val, hk⟩ : Fin N) = i := Fin.ext rfl
      rw [indexStack_step_push H ord hk (by simpa [heq] using hipush), heq]
      exact List.mem_cons_self

private theorem not_mem_indexStack_of_head?_eq_some {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) {i j : Fin N} (hj : j.val + 1 ≤ N)
    (hjpop : isPopEvent H (ord j))
    (hjhead : (indexStack H ord j.val (Nat.le_of_succ_le hj)).head? = some i) :
    ∀ m : ℕ, (hm : m ≤ N) → j.val < m → i ∉ indexStack H ord m hm := by
  intro m hm hjm
  induction m with
  | zero => exact absurd hjm (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hjm' | rfl
    · by_cases hmpush : isPushEvent H (ord ⟨m, hm⟩)
      · rw [indexStack_step_push H ord hm hmpush, List.mem_cons]
        rintro (rfl | him)
        · have hij : m < j.val :=
            (indexStack_lt H ord j.val (Nat.le_of_succ_le hj) ⟨m, hm⟩
              (head?_eq_some_mem hjhead)).1
          omega
        · exact ih (Nat.le_of_succ_le hm) hjm' him
      · have hmpop : isPopEvent H (ord ⟨m, hm⟩) :=
          (isPushEvent_or_isPopEvent H _).resolve_left hmpush
        rw [indexStack_step_pop H ord hm hmpop]
        intro him
        exact ih (Nat.le_of_succ_le hm) hjm' (List.mem_of_mem_tail him)
    · have heq : (⟨j.val, hm⟩ : Fin N) = j := Fin.ext rfl
      have hstep := indexStack_step_pop H ord hm (by simpa [heq] using hjpop)
      rw [List.head?_eq_some_iff] at hjhead
      rcases hjhead with ⟨tl, hst⟩
      have hst' : indexStack H ord j.val (Nat.le_of_succ_le hm) = i :: tl := hst
      have hnd : (i :: tl).Nodup := by
        rw [← hst']
        exact indexStack_nodup H ord j.val (Nat.le_of_succ_le hm)
      rw [hstep, hst', List.tail_cons]
      exact (List.nodup_cons.mp hnd).1

private theorem indexStack_head_unique {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) {j₁ j₂ : Fin N} (hj₁ : j₁.val + 1 ≤ N)
    (hj₂ : j₂.val + 1 ≤ N) {i : Fin N}
    (hpop₁ : isPopEvent H (ord j₁)) (hpop₂ : isPopEvent H (ord j₂))
    (h1 : (indexStack H ord j₁.val (Nat.le_of_succ_le hj₁)).head? = some i)
    (h2 : (indexStack H ord j₂.val (Nat.le_of_succ_le hj₂)).head? = some i) :
    j₁ = j₂ := by
  have hlt_contra : ∀ (a b : Fin N) (ha : a.val + 1 ≤ N) (hb : b.val + 1 ≤ N),
      isPopEvent H (ord a) →
      (indexStack H ord a.val (Nat.le_of_succ_le ha)).head? = some i →
      (indexStack H ord b.val (Nat.le_of_succ_le hb)).head? = some i →
      a < b → False := fun a b ha hb hapop hahead hbhead hab ↦
    not_mem_indexStack_of_head?_eq_some H ord ha hapop hahead b.val (Nat.le_of_succ_le hb) hab
      (head?_eq_some_mem hbhead)
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact (hlt_contra j₁ j₂ hj₁ hj₂ hpop₁ h1 h2 hlt).elim
  · rfl
  · exact (hlt_contra j₂ j₁ hj₂ hj₁ hpop₂ h2 h1 hgt).elim

private theorem exists_push_filterMap_indexStack_cons {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {N : ℕ} {ord : Fin N ≃ Ev} {k : ℕ} {hk : k ≤ N} {hd : Fin N} {tl : List (Fin N)}
    (hidx : indexStack H ord k hk = hd :: tl) :
    ∃ a : Val, H.op (ord hd) = .push a ∧
      (indexStack H ord k hk).filterMap (fun i ↦ pushInput H (ord i)) =
        a :: tl.filterMap (fun i ↦ pushInput H (ord i)) := by
  have hhd_push : isPushEvent H (ord hd) :=
    (indexStack_lt H ord k hk hd (by rw [hidx]; exact List.mem_cons_self)).2
  rcases (isPushEvent_iff_exists H (ord hd)).mp hhd_push with ⟨a, ha⟩
  refine ⟨a, ha, ?_⟩
  rw [hidx, List.filterMap_cons, pushInput_of_op_push ha]

private theorem stack_state_eq_map_indexStack {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) (P : ExecutionPath (stackSeqSpec Val) N)
    (hP : ∀ i : Fin N, P.op i = H.op (ord i) ∧ ∀ v, H.output (ord i) = some v → P.output i = v) :
    ∀ (k : ℕ) (hk : k ≤ N),
      P.states ⟨k, Nat.lt_succ_of_le hk⟩ =
        (indexStack H ord k hk).filterMap (fun i ↦ pushInput H (ord i))
  | 0, hk => by
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = 0 := Fin.ext rfl
    rw [h0, P.init_eq, stackSeqSpec_init]
    rfl
  | k + 1, hk => by
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    have ih := stack_state_eq_map_indexStack H ord P hP k hk'
    let idx : Fin N := ⟨k, hk⟩
    have hstep : StackStep (P.states idx.castSucc) (H.op (ord idx))
        (P.output idx) (P.states idx.succ) := by
      have hs := P.step_ok idx
      rw [stackSeqSpec_step, (hP idx).1] at hs
      exact hs
    have hcast : idx.castSucc = ⟨k, Nat.lt_succ_of_le hk'⟩ := Fin.ext rfl
    have hsucc : idx.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext rfl
    rw [hcast, ih] at hstep
    rw [← hsucc]
    cases hop : H.op (ord idx) with
    | push v =>
      have hpush : isPushEvent H (ord idx) := isPushEvent_of_op hop
      rw [hop, stackStep_push_iff] at hstep
      rw [hstep.2, indexStack_step_push H ord hk hpush, List.filterMap_cons,
        pushInput_of_op_push hop]
    | pop =>
      have hpop : isPopEvent H (ord idx) := isPopEvent_of_op hop
      rw [indexStack_step_pop H ord hk hpop]
      cases hst : indexStack H ord k hk' with
      | nil =>
        rw [hst, List.filterMap_nil, hop, stackStep_pop_nil_iff] at hstep
        rw [hstep.2, List.tail_nil, List.filterMap_nil]
      | cons hd tl =>
        rcases exists_push_filterMap_indexStack_cons hst with ⟨a, _, hmap⟩
        rw [hmap, hop, stackStep_pop_cons_iff] at hstep
        rw [hstep.2, List.tail_cons]

/-- Canonical push-to-pop visibility relation induced by an ordered enumeration `ord` of `Ev`:
`executionVis H ord u o` holds when `u` occurs at index `i`, `o` is a pop at index `j > i`, and
`i` is at the top of the unpopped-push stack immediately before step `j`. -/
def executionVis {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) (u o : Ev) : Prop :=
  ∃ i j : Fin N, ∃ hj : j.val + 1 ≤ N,
    ord i = u ∧ ord j = o ∧ isPopEvent H o ∧
    (indexStack H ord j.val (Nat.le_of_succ_le hj)).head? = some i

/-- Definitional unfolding of `executionVis`. -/
theorem executionVis_def {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) (u o : Ev) :
    executionVis H ord u o =
      ∃ i j : Fin N, ∃ hj : j.val + 1 ≤ N,
        ord i = u ∧ ord j = o ∧ isPopEvent H o ∧
        (indexStack H ord j.val (Nat.le_of_succ_le hj)).head? = some i := by
  rfl

/-- Characterization of `executionVis`. -/
@[simp]
theorem executionVis_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) (u o : Ev) :
    executionVis H ord u o ↔
      ∃ i j : Fin N, ∃ hj : j.val + 1 ≤ N,
        ord i = u ∧ ord j = o ∧ isPopEvent H o ∧
        (indexStack H ord j.val (Nat.le_of_succ_le hj)).head? = some i :=
  Iff.rfl

/-- Every pair `(u, o)` related by `executionVis H ord` consists of a push event `u` and a pop
event `o`. -/
theorem executionVis_typed {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {N : ℕ} (ord : Fin N ≃ Ev) {u o : Ev} (h : executionVis H ord u o) :
    isPushEvent H u ∧ isPopEvent H o := by
  rcases h with ⟨i, j, hj, rfl, rfl, hopop, hjhead⟩
  have hipush : isPushEvent H (ord i) :=
    (indexStack_lt H ord j.val (Nat.le_of_succ_le hj) i (head?_eq_some_mem hjhead)).2
  exact ⟨hipush, hopop⟩

private theorem step_pop_indexStack {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {N : ℕ} (ord : Fin N ≃ Ev) (P : ExecutionPath (stackSeqSpec Val) N)
    (hP : ∀ i : Fin N, P.op i = H.op (ord i) ∧ ∀ v, H.output (ord i) = some v → P.output i = v)
    {j : Fin N} (hj : j.val + 1 ≤ N)
    (hpop : isPopEvent H (ord j)) {out : StackOut Val} (hout : H.output (ord j) = some out) :
    StackStep ((indexStack H ord j.val (Nat.le_of_succ_le hj)).filterMap
      (fun i ↦ pushInput H (ord i))) .pop out (P.states j.succ) := by
  have hst := stack_state_eq_map_indexStack H ord P hP j.val (Nat.le_of_succ_le hj)
  have hs := P.step_ok j
  have hcast : j.castSucc = ⟨j.val, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ := Fin.ext rfl
  rw [stackSeqSpec_step, (hP j).1, (isPopEvent_iff H (ord j)).mp hpop,
    (hP j).2 out hout, hcast, hst] at hs
  exact hs

private theorem executionVis_lifo {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} [LinearOrder Ev]
    {N : ℕ} (ord : Fin N ≃o Ev)
    (hord_iff : ∀ a b : Fin N, a < b ↔ H.returnsBefore (ord a) (ord b))
    (u₁ u₂ o₁ : Ev) (_hu₁ : isPushEvent H u₁) (hu₂ : isPushEvent H u₂) (_ho₁ : isPopEvent H o₁)
    (hvis₁ : executionVis H ord.toEquiv u₁ o₁)
    (h12 : H.returnsBefore u₁ u₂) (h2o : H.returnsBefore u₂ o₁) :
    ∃ o₂, isPopEvent H o₂ ∧ executionVis H ord.toEquiv u₂ o₂ ∧ H.returnsBefore o₂ o₁ := by
  rcases hvis₁ with ⟨i₁, j₁, hj₁, rfl, rfl, _, hj₁head⟩
  let i₂ : Fin N := ord.symm u₂
  have hi₂ : ord i₂ = u₂ := ord.apply_symm_apply u₂
  have hlt₁₂ : i₁ < i₂ := (hord_iff i₁ i₂).mpr (by rw [hi₂]; exact h12)
  have hlt₂₁ : i₂ < j₁ := (hord_iff i₂ j₁).mpr (by rw [hi₂]; exact h2o)
  have hi₂push : isPushEvent H (ord.toEquiv i₂) := by simpa [hi₂] using hu₂
  rcases indexStack_push_mem_or_popped H ord.toEquiv j₁.val (Nat.le_of_succ_le hj₁) i₂
      hlt₂₁ hi₂push with hmem | ⟨j₂, hj₂, _, hj₂lt, hj₂pop, hj₂head⟩
  · rw [List.head?_eq_some_iff] at hj₁head
    rcases hj₁head with ⟨tl, hst⟩
    have hpw := indexStack_pairwise_gt H ord.toEquiv j₁.val (Nat.le_of_succ_le hj₁)
    rw [hst, List.pairwise_cons] at hpw
    rw [hst, List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · exact absurd hlt₁₂ (lt_irrefl _)
    · exact absurd (lt_trans hlt₁₂ (hpw.1 i₂ htl)) (lt_irrefl _)
  · exact ⟨ord j₂, hj₂pop, ⟨i₂, j₂, hj₂, hi₂, rfl, hj₂pop, hj₂head⟩, (hord_iff j₂ j₁).mp hj₂lt⟩

private theorem executionVis_nonempty_pop {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {N : ℕ} (ord : Fin N ≃ Ev) (P : ExecutionPath (stackSeqSpec Val) N)
    (hP : ∀ i : Fin N, P.op i = H.op (ord i) ∧ ∀ v, H.output (ord i) = some v → P.output i = v)
    (o : Ev) (v : Val) (hopop : isPopEvent H o) (hout : H.output o = some (.val v)) :
    ∃ u, H.op u = .push v ∧ executionVis H ord u o := by
  let j : Fin N := ord.symm o
  have hj_eq : ord j = o := ord.apply_symm_apply o
  have hj : j.val + 1 ≤ N := j.isLt
  have hstep := step_pop_indexStack ord P hP hj
    (by simpa [hj_eq] using hopop) (by simpa [hj_eq] using hout)
  cases hidx : indexStack H ord j.val (Nat.le_of_succ_le hj) with
  | nil =>
    rw [hidx, List.filterMap_nil, stackStep_pop_nil_iff] at hstep
    cases hstep.1
  | cons hd tl =>
    rcases exists_push_filterMap_indexStack_cons hidx with ⟨a, ha, hmap⟩
    rw [hmap, stackStep_pop_cons_iff] at hstep
    have hav : a = v := StackOut.val.inj hstep.1.symm
    subst hav
    exact ⟨ord hd, ha, ⟨hd, j, hj, rfl, hj_eq, hopop, by rw [hidx, List.head?_cons]⟩⟩

private theorem executionVis_empty_pop {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} [LinearOrder Ev]
    {N : ℕ} (ord : Fin N ≃o Ev) (P : ExecutionPath (stackSeqSpec Val) N)
    (hP : ∀ i : Fin N, P.op i = H.op (ord i) ∧ ∀ v, H.output (ord i) = some v → P.output i = v)
    (hord_iff : ∀ a b : Fin N, a < b ↔ H.returnsBefore (ord a) (ord b))
    (o₁ : Ev) (ho₁pop : isPopEvent H o₁) (ho₁out : H.output o₁ = some .empty)
    (u : Ev) (hupush : isPushEvent H u) (hrb : H.returnsBefore u o₁) :
    ∃ o₂, isPopEvent H o₂ ∧ executionVis H ord.toEquiv u o₂ ∧ H.returnsBefore o₂ o₁ := by
  let j₁ : Fin N := ord.symm o₁
  have hj₁_eq : ord j₁ = o₁ := ord.apply_symm_apply o₁
  have hj₁ : j₁.val + 1 ≤ N := j₁.isLt
  let i : Fin N := ord.symm u
  have hi_eq : ord i = u := ord.apply_symm_apply u
  have hij₁ : i < j₁ := (hord_iff i j₁).mpr (by rw [hi_eq, hj₁_eq]; exact hrb)
  rcases indexStack_push_mem_or_popped H ord.toEquiv j₁.val (Nat.le_of_succ_le hj₁) i hij₁
      (by simpa [hi_eq] using hupush) with hmem | ⟨j₂, hj₂, _, hj₂lt, hj₂pop, hj₂head⟩
  · have hstep := step_pop_indexStack ord.toEquiv P hP hj₁
      (by simpa [hj₁_eq] using ho₁pop) (by simpa [hj₁_eq] using ho₁out)
    cases hidx : indexStack H ord.toEquiv j₁.val (Nat.le_of_succ_le hj₁) with
    | nil =>
      rw [hidx] at hmem
      cases hmem
    | cons hd tl =>
      rcases exists_push_filterMap_indexStack_cons hidx with ⟨a, _, hmap⟩
      rw [hmap, stackStep_pop_cons_iff] at hstep
      cases hstep.1
  · exact ⟨ord j₂, hj₂pop, ⟨i, j₂, hj₂, hi_eq, rfl, hj₂pop, hj₂head⟩,
      by rw [← hj₁_eq]; exact (hord_iff j₂ j₁).mp hj₂lt⟩

private theorem executionVis_pop_not_unit {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {N : ℕ} (ord : Fin N ≃ Ev) (P : ExecutionPath (stackSeqSpec Val) N)
    (hP : ∀ i : Fin N, P.op i = H.op (ord i) ∧ ∀ v, H.output (ord i) = some v → P.output i = v)
    (o : Ev) (hopop : isPopEvent H o) (hout : H.output o = some .unit) : False := by
  let j : Fin N := ord.symm o
  have hj_eq : ord j = o := ord.apply_symm_apply o
  have hstep := P.step_ok j
  have hop_j : H.op (ord j) = .pop := (isPopEvent_iff H (ord j)).mp (by simpa [hj_eq] using hopop)
  have hout_j : H.output (ord j) = some .unit := by simpa [hj_eq] using hout
  rw [stackSeqSpec_step, (hP j).1, hop_j, (hP j).2 .unit hout_j] at hstep
  cases hst : P.states j.castSucc with
  | nil =>
    rw [hst, stackStep_pop_nil_iff] at hstep
    cases hstep.1
  | cons a s =>
    rw [hst, stackStep_pop_cons_iff] at hstep
    cases hstep.1

private theorem executionVis_push_out {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {N : ℕ} (ord : Fin N ≃ Ev) (P : ExecutionPath (stackSeqSpec Val) N)
    (hP : ∀ i : Fin N, P.op i = H.op (ord i) ∧ ∀ v, H.output (ord i) = some v → P.output i = v)
    (u : Ev) (v : StackOut Val) (hupush : isPushEvent H u) (hout : H.output u = some v) :
    v = .unit := by
  let i : Fin N := ord.symm u
  have hi_eq : ord i = u := ord.apply_symm_apply u
  rcases (isPushEvent_iff_exists H (ord i)).mp (by simpa [hi_eq] using hupush) with ⟨a, ha⟩
  have hstep := P.step_ok i
  have hout_i : H.output (ord i) = some v := by simpa [hi_eq] using hout
  rw [stackSeqSpec_step, (hP i).1, ha, (hP i).2 v hout_i, stackStep_push_iff] at hstep
  exact hstep.1

/-- Conversely, if a sequential history `H` admits a valid execution path `P` of `stackSeqSpec Val`
matching its real-time linear order, then the canonical visibility relation `executionVis` satisfies
all history-based sequential stack axioms `StackSeqHistoryAxioms H`. -/
theorem stackSeqHistoryAxioms_of_executionPath {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} [Fintype Ev]
    (hseq : IsSequentialHistory H)
    (P : ExecutionPath (stackSeqSpec Val) (Fintype.card Ev))
    (hP : let _ : LinearOrder Ev := hseq.returnsBeforeEqLinearOrder
      let ord := Fintype.orderIsoFinOfCardEq Ev rfl
      ∀ i : Fin (Fintype.card Ev),
        P.op i = H.op (ord i) ∧ ∀ v, H.output (ord i) = some v → P.output i = v) :
    let _ : LinearOrder Ev := hseq.returnsBeforeEqLinearOrder
    let ord := Fintype.orderIsoFinOfCardEq Ev rfl
    StackSeqHistoryAxioms H (executionVis H ord.toEquiv) := by
  let _ : LinearOrder Ev := hseq.returnsBeforeEqLinearOrder
  let ord : Fin (Fintype.card Ev) ≃o Ev := Fintype.orderIsoFinOfCardEq Ev rfl
  have hord_iff : ∀ a b : Fin (Fintype.card Ev), a < b ↔ H.returnsBefore (ord a) (ord b) :=
    fun a b ↦ ord.lt_iff_lt.symm.trans (hseq.returnsBeforeEqLinearOrder_lt_iff (ord a) (ord b))
  refine
    { lifo := executionVis_lifo ord hord_iff
      pop_uniqueness := fun u o₁ o₂ _ ho₁ ho₂ h₁ h₂ ↦ by
        rcases h₁ with ⟨i₁, j₁, hj₁, rfl, rfl, _, hj₁head⟩
        rcases h₂ with ⟨i₂, j₂, hj₂, hi₂, rfl, _, hj₂head⟩
        have hi_eq : i₁ = i₂ := ord.injective hi₂.symm
        subst hi_eq
        exact congrArg ord
          (indexStack_head_unique H ord.toEquiv hj₁ hj₂ ho₁ ho₂ hj₁head hj₂head)
      past_dependence := fun u o _ _ huo ↦ by
        rcases huo with ⟨i, j, hj, rfl, rfl, _, hjhead⟩
        exact (hord_iff i j).mp
          (indexStack_lt H ord.toEquiv j.val (Nat.le_of_succ_le hj) i (head?_eq_some_mem hjhead)).1
      nonempty_pop := executionVis_nonempty_pop ord.toEquiv P hP
      empty_pop := executionVis_empty_pop ord P hP hord_iff
      pop_not_unit := executionVis_pop_not_unit ord.toEquiv P hP
      push_out := executionVis_push_out ord.toEquiv P hP }

/-! ### Non-vacuity witness -/

private def seqWitnessHistory {Val : Type u} (v : Val) :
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

private def seqWitnessVis : Fin 3 → Fin 3 → Prop :=
  fun a b ↦ a = 0 ∧ b = 1

private theorem seqWitness_isSequential {Val : Type u} (v : Val) :
    IsSequentialHistory (seqWitnessHistory v) where
  terminated := fun e ↦ by
    rw [ConcurrentHistory.mem_terminatedSet_iff]
    fin_cases e <;> simp [seqWitnessHistory]
  total_returnsBefore := by
    intro x y hne
    rw [ConcurrentHistory.returnsBefore_iff, ConcurrentHistory.returnsBefore_iff]
    fin_cases x <;> fin_cases y <;> simp_all [seqWitnessHistory]

private theorem seqWitness_isPush_eq_zero {Val : Type u} (v : Val) {e : Fin 3}
    (h : isPushEvent (seqWitnessHistory v) e) : e = 0 := by
  rw [isPushEvent_iff_exists] at h
  rcases h with ⟨w, hw⟩
  fin_cases e
  · rfl
  · simp [seqWitnessHistory] at hw
  · simp [seqWitnessHistory] at hw

/-- Unconditional non-vacuity witness: for every value `v : Val`, there exists a three-event
sequential stack history `H` (push `v`, non-empty pop returning `v`, empty pop) and a typed
visibility relation `vis` satisfying `IsSequentialHistory H`, `StackSeqHistoryAxioms H vis`,
`StackVisAxioms H vis H.returnsBefore`, and `HistoryLinearizable (stackSeqSpec Val) H`. -/
theorem exists_sequentialHistory_witness {Val : Type u} (v : Val) :
    ∃ (H : ConcurrentHistory (Fin 3) (StackOp Val) (StackOut Val))
      (vis : Fin 3 → Fin 3 → Prop),
      IsSequentialHistory H ∧
      (∀ u o, vis u o → isPushEvent H u ∧ isPopEvent H o) ∧
      StackSeqHistoryAxioms H vis ∧
      StackVisAxioms H vis H.returnsBefore ∧
      HistoryLinearizable (stackSeqSpec Val) H := by
  have hseq : IsSequentialHistory (seqWitnessHistory v) := seqWitness_isSequential v
  have htyped : ∀ u o, seqWitnessVis u o →
      isPushEvent (seqWitnessHistory v) u ∧ isPopEvent (seqWitnessHistory v) o := by
    rintro u o ⟨rfl, rfl⟩
    exact ⟨isPushEvent_of_op rfl, isPopEvent_of_op rfl⟩
  have hax : StackSeqHistoryAxioms (seqWitnessHistory v) seqWitnessVis :=
    { lifo := fun u₁ u₂ _ hu₁ hu₂ _ _ h₁₂ _ ↦ by
        have h1 : u₁ = 0 := seqWitness_isPush_eq_zero v hu₁
        have h2 : u₂ = 0 := seqWitness_isPush_eq_zero v hu₂
        subst h1; subst h2
        exact ((seqWitnessHistory v).returnsBefore_irrefl 0 h₁₂).elim
      pop_uniqueness := fun _ _ _ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h1.trans h2.symm
      past_dependence := fun _ _ _ _ ⟨hu, ho⟩ ↦ by
        subst hu; subst ho
        exact (ConcurrentHistory.returnsBefore_iff _ _ _).mpr ⟨1, rfl, by simp [seqWitnessHistory]⟩
      nonempty_pop := fun o w _ hout ↦ by
        fin_cases o
        · simp [seqWitnessHistory] at hout
        · have hw : v = w := by simpa [seqWitnessHistory] using hout
          subst hw
          exact ⟨0, rfl, rfl, rfl⟩
        · simp [seqWitnessHistory] at hout
      empty_pop := fun o₁ _ hout u hu _ ↦ by
        fin_cases o₁
        · simp [seqWitnessHistory] at hout
        · simp [seqWitnessHistory] at hout
        · have hu0 : u = 0 := seqWitness_isPush_eq_zero v hu
          subst hu0
          exact ⟨1, isPopEvent_of_op rfl, ⟨rfl, rfl⟩,
            (ConcurrentHistory.returnsBefore_iff _ _ _).mpr ⟨3, rfl, by simp [seqWitnessHistory]⟩⟩
      pop_not_unit := fun o ho hout ↦ by
        fin_cases o
        · exact absurd ⟨isPushEvent_of_op rfl, ho⟩
            (not_isPushEvent_and_isPopEvent (seqWitnessHistory v) 0)
        · simp [seqWitnessHistory] at hout
        · simp [seqWitnessHistory] at hout
      push_out := fun u w hu hout ↦ by
        have hu0 : u = 0 := seqWitness_isPush_eq_zero v hu
        subst hu0
        simpa [seqWitnessHistory] using hout.symm }
  exact ⟨seqWitnessHistory v, seqWitnessVis, hseq, htyped, hax,
    stackVisAxioms_of_stackSeqHistoryAxioms hseq hax htyped,
    historyLinearizable_of_stackSeqHistoryAxioms hseq hax⟩

end Distributed.Stack
