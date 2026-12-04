/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.PolynomialTime.Combinators

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Abstract Streaming-Oracle Controller Interface and Binary Packet Codec

This module defines a generic, universe-polymorphic interface for deterministic streaming
controllers interacting with a Boolean oracle subroutine, together with a self-delimiting binary
packet codec for finite-alphabet Turing-machine controllers. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.CtrlAction`: abstract streaming-controller packet over controller state
  type `σ` and stream-symbol alphabet `α` (`halt`, `emit chunk nextState`, or `call nextState`).
- `PaperLib.Computability.CtrlExec`: inductive execution certificate parameterized by an abstract
  state type `σ`, stream alphabet `α`, state invariant `inv : σ → Prop`, partial transition map
  `step : σ → Option (CtrlAction σ α)`, Boolean oracle, valid-query predicate, and per-call cost.
- `PaperLib.Computability.CtrlTranscript`: inductive query-transcript relation recording the exact
  ordered list of oracle queries issued during a streaming execution.
- `PaperLib.Computability.packCtrlPacket`, `PaperLib.Computability.unpackCtrlPacket`, and
  `PaperLib.Computability.BitCtrlExec`: bijective self-delimiting bit-string packet codec and
  length-bounded binary specialization of `CtrlExec`.

## Main results

- `PaperLib.Computability.CtrlExec.rounds_pos`, `PaperLib.Computability.CtrlExec.deterministic`,
  `PaperLib.Computability.CtrlExec.mono_inv`, `PaperLib.Computability.CtrlExec.mono_validQuery`,
  `PaperLib.Computability.CtrlExec.congr_oracle`, `PaperLib.Computability.CtrlExec.map_state`,
  `PaperLib.Computability.CtrlTranscript.ans_eq_true_iff`, and
  `PaperLib.Computability.CtrlExec.exists_transcript`: abstract execution and transcript semantics.
- `PaperLib.Computability.unpackCtrlPacket_packCtrlPacket`,
  `PaperLib.Computability.unpackCtrlPacket_eq_some_iff`, and
  `PaperLib.Computability.packCtrlPacket_injective`: exact binary packet round-trip theorems.
- `PaperLib.Computability.polyPackCtrlEmit` and `PaperLib.Computability.polyPackCtrlCall`:
  polynomial-time computability combinators for binary packet construction.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Chapters 1–2, DOI `10.1017/CBO9780511804090`, ISBN 978-0-521-42426-4.
- R. Williams, *A new algorithm for optimal 2-constraint satisfaction and its implications*,
  Theoretical Computer Science **348** (2005), 357–365, doi:10.1016/j.tcs.2005.09.023.
- J. Alman, T. M. Chan, and R. Williams, *Polynomial representations of threshold functions and
  algorithmic applications*, FOCS 2016, doi:10.1109/focs.2016.57.

## Tags

complexity theory, streaming oracle, Turing reduction, polynomial time, packet codec
-/

public section

open Computability

namespace PaperLib.Computability

universe u v u₁ u₂

/-! ### 1. Abstract Streaming-Oracle Actions, Execution Certificates, and Transcripts -/

/-- Abstract action returned by one round of a streaming oracle controller over state type `σ`
and query-stream alphabet `α`. -/
inductive CtrlAction (σ : Type u) (α : Type v) : Type (max u v) where
  /-- Exhaustion halt signaling that all queries were answered `false`. -/
  | halt : CtrlAction σ α
  /-- Append `chunk` to the current query stream and transition to `nextState`. -/
  | emit (chunk : List α) (nextState : σ) : CtrlAction σ α
  /-- Invoke the oracle on the accumulated query buffer, resuming from `nextState` if the oracle
  returns `false`. -/
  | call (nextState : σ) : CtrlAction σ α
  deriving DecidableEq

/-- Push a `CtrlAction` forward along a state map `f : σ₁ → σ₂`. -/
@[expose] def CtrlAction.mapState {σ₁ : Type u₁} {σ₂ : Type u₂} {α : Type v} (f : σ₁ → σ₂) :
    CtrlAction σ₁ α → CtrlAction σ₂ α
  | .halt => .halt
  | .emit chunk nextState => .emit chunk (f nextState)
  | .call nextState => .call (f nextState)

/-- Mapping states preserves `.halt`. -/
@[simp] theorem CtrlAction.mapState_halt {σ₁ : Type u₁} {σ₂ : Type u₂} {α : Type v}
    (f : σ₁ → σ₂) : CtrlAction.mapState (α := α) f .halt = .halt := by rfl

/-- Mapping states preserves `.emit` chunks and transforms the successor state. -/
@[simp] theorem CtrlAction.mapState_emit {σ₁ : Type u₁} {σ₂ : Type u₂} {α : Type v}
    (f : σ₁ → σ₂) (chunk : List α) (s : σ₁) :
    CtrlAction.mapState f (.emit chunk s) = .emit chunk (f s) := by rfl

/-- Mapping states transforms the successor state of `.call`. -/
@[simp] theorem CtrlAction.mapState_call {σ₁ : Type u₁} {σ₂ : Type u₂} {α : Type v}
    (f : σ₁ → σ₂) (s : σ₁) :
    CtrlAction.mapState (α := α) f (.call s) = .call (f s) := by rfl

/-- Mapping states by `id` is the identity on `CtrlAction`. -/
@[simp] theorem CtrlAction.mapState_id {σ : Type u} {α : Type v} (a : CtrlAction σ α) :
    CtrlAction.mapState id a = a := by
  cases a <;> rfl

/-- Inductive execution certificate for an abstract streaming controller `step` interacting with a
Boolean subroutine `oracle` of per-query cost `callCost`, keeping every visited controller state
inside the invariant `inv`:
`CtrlExec step oracle validQuery callCost inv s qRev ans R C_cost` certifies that starting from
state `s` and reversed query buffer `qRev`, execution halts with Boolean answer `ans` in `R`
controller rounds and cumulative query-transfer plus oracle cost `C_cost`, querying `oracle` only
on strings satisfying `validQuery`. -/
inductive CtrlExec {σ : Type u} {α : Type v}
    (step : σ → Option (CtrlAction σ α)) (oracle : List α → Bool)
    (validQuery : List α → Prop) (callCost : List α → ℕ) (inv : σ → Prop) :
    σ → List α → Bool → ℕ → ℕ → Prop where
  /-- Exhaustion halt when `step s = some .halt` and the query buffer is empty. -/
  | halt {s : σ} :
      inv s →
      step s = some .halt →
      CtrlExec step oracle validQuery callCost inv s [] false 1 0
  /-- Streaming chunk emission prepending `chunk.reverse` onto `qRev`. -/
  | emit {s nextState : σ} {chunk qRev : List α} {ans : Bool} {R C_cost : ℕ} :
      inv s →
      step s = some (.emit chunk nextState) →
      CtrlExec step oracle validQuery callCost inv
        nextState (chunk.reverse ++ qRev) ans R C_cost →
      CtrlExec step oracle validQuery callCost inv
        s qRev ans (R + 1) (chunk.length + C_cost)
  /-- Positive oracle call (`oracle qRev.reverse = true`), halting immediately with `true`. -/
  | call_true {s nextState : σ} {qRev : List α} :
      inv s →
      inv nextState →
      step s = some (.call nextState) →
      validQuery qRev.reverse →
      oracle qRev.reverse = true →
      CtrlExec step oracle validQuery callCost inv
        s qRev true 1 (qRev.length + callCost qRev.reverse)
  /-- Negative oracle call (`oracle qRev.reverse = false`), clearing `qRev` and resuming from
  `nextState`. -/
  | call_false {s nextState : σ} {qRev : List α} {ans : Bool} {R C_cost : ℕ} :
      inv s →
      step s = some (.call nextState) →
      validQuery qRev.reverse →
      oracle qRev.reverse = false →
      CtrlExec step oracle validQuery callCost inv nextState [] ans R C_cost →
      CtrlExec step oracle validQuery callCost inv
        s qRev ans (R + 1) (qRev.length + callCost qRev.reverse + C_cost)

/-- Inductive query-transcript semantics recording the ordered list `qs : List (List α)` of oracle
queries issued during a streaming execution from `(s, qRev)` to final answer `ans`. -/
inductive CtrlTranscript {σ : Type u} {α : Type v}
    (step : σ → Option (CtrlAction σ α)) (oracle : List α → Bool) (inv : σ → Prop) :
    σ → List α → List (List α) → Bool → Prop where
  /-- Exhaustion halt emits no further queries and returns `false`. -/
  | halt {s : σ} :
      inv s →
      step s = some .halt →
      CtrlTranscript step oracle inv s [] [] false
  /-- Chunk emission preserves the emitted query list. -/
  | emit {s nextState : σ} {chunk qRev : List α} {qs : List (List α)} {ans : Bool} :
      inv s →
      step s = some (.emit chunk nextState) →
      CtrlTranscript step oracle inv nextState (chunk.reverse ++ qRev) qs ans →
      CtrlTranscript step oracle inv s qRev qs ans
  /-- Accepting oracle call terminates the transcript with `[qRev.reverse]` and returns `true`. -/
  | call_true {s nextState : σ} {qRev : List α} :
      inv s →
      inv nextState →
      step s = some (.call nextState) →
      oracle qRev.reverse = true →
      CtrlTranscript step oracle inv s qRev [qRev.reverse] true
  /-- Rejecting oracle call records `qRev.reverse` and continues from `(nextState, [])`. -/
  | call_false {s nextState : σ} {qRev : List α} {qs : List (List α)} {ans : Bool} :
      inv s →
      step s = some (.call nextState) →
      oracle qRev.reverse = false →
      CtrlTranscript step oracle inv nextState [] qs ans →
      CtrlTranscript step oracle inv s qRev (qRev.reverse :: qs) ans

/-- Every certified streaming execution performs at least one controller round. -/
theorem CtrlExec.rounds_pos {σ : Type u} {α : Type v}
    {step : σ → Option (CtrlAction σ α)} {oracle : List α → Bool}
    {validQuery : List α → Prop} {callCost : List α → ℕ} {inv : σ → Prop}
    {s : σ} {qRev : List α} {ans : Bool} {R C_cost : ℕ}
    (h : CtrlExec step oracle validQuery callCost inv s qRev ans R C_cost) :
    1 ≤ R := by
  cases h <;> exact Nat.succ_le_succ (Nat.zero_le _)

/-- Determinism of `CtrlExec`: from a fixed state and buffer `(s, qRev)`, the final answer,
round count, and cumulative cost are uniquely determined. -/
theorem CtrlExec.deterministic {σ : Type u} {α : Type v}
    {step : σ → Option (CtrlAction σ α)} {oracle : List α → Bool}
    {validQuery : List α → Prop} {callCost : List α → ℕ} {inv : σ → Prop}
    {s : σ} {qRev : List α} {ans₁ ans₂ : Bool} {R₁ R₂ C₁ C₂ : ℕ}
    (h₁ : CtrlExec step oracle validQuery callCost inv s qRev ans₁ R₁ C₁)
    (h₂ : CtrlExec step oracle validQuery callCost inv s qRev ans₂ R₂ C₂) :
    ans₁ = ans₂ ∧ R₁ = R₂ ∧ C₁ = C₂ := by
  induction h₁ generalizing ans₂ R₂ C₂ with
  | halt _ hstep₁ =>
    cases h₂ with
    | halt _ _ => exact ⟨rfl, rfl, rfl⟩
    | emit _ hstep₂ _ => simp [hstep₁] at hstep₂
    | call_true _ _ hstep₂ _ _ => simp [hstep₁] at hstep₂
    | call_false _ hstep₂ _ _ _ => simp [hstep₁] at hstep₂
  | emit _ hstep₁ _ ih =>
    cases h₂ with
    | halt _ hstep₂ => simp [hstep₁] at hstep₂
    | emit _ hstep₂ hnext₂ =>
      rw [hstep₁] at hstep₂
      injection hstep₂ with hact
      injection hact with hchunk hns
      subst hchunk; subst hns
      obtain ⟨rfl, rfl, rfl⟩ := ih hnext₂
      exact ⟨rfl, rfl, rfl⟩
    | call_true _ _ hstep₂ _ _ => simp [hstep₁] at hstep₂
    | call_false _ hstep₂ _ _ _ => simp [hstep₁] at hstep₂
  | call_true _ _ hstep₁ _ hor₁ =>
    cases h₂ with
    | halt _ hstep₂ => simp [hstep₁] at hstep₂
    | emit _ hstep₂ _ => simp [hstep₁] at hstep₂
    | call_true _ _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
    | call_false _ _ _ hor₂ _ => rw [hor₁] at hor₂; exact Bool.noConfusion hor₂
  | call_false _ hstep₁ _ hor₁ _ ih =>
    cases h₂ with
    | halt _ hstep₂ => simp [hstep₁] at hstep₂
    | emit _ hstep₂ _ => simp [hstep₁] at hstep₂
    | call_true _ _ _ _ hor₂ => rw [hor₁] at hor₂; exact Bool.noConfusion hor₂
    | call_false _ hstep₂ _ _ hnext₂ =>
      rw [hstep₁] at hstep₂
      injection hstep₂ with hact
      injection hact with hns
      subst hns
      obtain ⟨rfl, rfl, rfl⟩ := ih hnext₂
      exact ⟨rfl, rfl, rfl⟩

/-- Weakening the state invariant preserves `CtrlExec`. -/
theorem CtrlExec.mono_inv {σ : Type u} {α : Type v}
    {step : σ → Option (CtrlAction σ α)} {oracle : List α → Bool}
    {validQuery : List α → Prop} {callCost : List α → ℕ} {inv₁ inv₂ : σ → Prop}
    (hinv : ∀ s, inv₁ s → inv₂ s) {s : σ} {qRev : List α} {ans : Bool} {R C_cost : ℕ}
    (h : CtrlExec step oracle validQuery callCost inv₁ s qRev ans R C_cost) :
    CtrlExec step oracle validQuery callCost inv₂ s qRev ans R C_cost := by
  induction h with
  | halt hs hstep => exact .halt (hinv _ hs) hstep
  | emit hs hstep _ ih => exact .emit (hinv _ hs) hstep ih
  | call_true hs hns hstep hv ho => exact .call_true (hinv _ hs) (hinv _ hns) hstep hv ho
  | call_false hs hstep hv ho _ ih => exact .call_false (hinv _ hs) hstep hv ho ih

/-- Weakening the valid-query predicate preserves `CtrlExec`. -/
theorem CtrlExec.mono_validQuery {σ : Type u} {α : Type v}
    {step : σ → Option (CtrlAction σ α)} {oracle : List α → Bool}
    {valid₁ valid₂ : List α → Prop} {callCost : List α → ℕ} {inv : σ → Prop}
    (hval : ∀ q, valid₁ q → valid₂ q) {s : σ} {qRev : List α} {ans : Bool} {R C_cost : ℕ}
    (h : CtrlExec step oracle valid₁ callCost inv s qRev ans R C_cost) :
    CtrlExec step oracle valid₂ callCost inv s qRev ans R C_cost := by
  induction h with
  | halt hs hstep => exact .halt hs hstep
  | emit hs hstep _ ih => exact .emit hs hstep ih
  | call_true hs hns hstep hv ho => exact .call_true hs hns hstep (hval _ hv) ho
  | call_false hs hstep hv ho _ ih => exact .call_false hs hstep (hval _ hv) ho ih

/-- Extensionality in `oracle` and `callCost` on queries satisfying `validQuery`. -/
theorem CtrlExec.congr_oracle {σ : Type u} {α : Type v}
    {step : σ → Option (CtrlAction σ α)}
    {oracle₁ oracle₂ : List α → Bool} {validQuery : List α → Prop}
    {callCost₁ callCost₂ : List α → ℕ} {inv : σ → Prop}
    (hor : ∀ q, validQuery q → oracle₁ q = oracle₂ q)
    (hcost : ∀ q, validQuery q → callCost₁ q = callCost₂ q)
    {s : σ} {qRev : List α} {ans : Bool} {R C_cost : ℕ}
    (h : CtrlExec step oracle₁ validQuery callCost₁ inv s qRev ans R C_cost) :
    CtrlExec step oracle₂ validQuery callCost₂ inv s qRev ans R C_cost := by
  induction h with
  | halt hs hstep => exact .halt hs hstep
  | emit hs hstep _ ih => exact .emit hs hstep ih
  | call_true hs hns hstep hv ho =>
    rw [hcost _ hv]
    exact .call_true hs hns hstep hv ((hor _ hv).symm.trans ho)
  | call_false hs hstep hv ho _ ih =>
    rw [hcost _ hv]
    exact .call_false hs hstep hv ((hor _ hv).symm.trans ho) ih

/-- State-abstraction simulation: pushing states forward along `φ : σ₁ → σ₂` transfers `CtrlExec`
whenever `φ` intertwines the step functions and preserves the state invariant. -/
theorem CtrlExec.map_state {σ₁ : Type u₁} {σ₂ : Type u₂} {α : Type v}
    {step₁ : σ₁ → Option (CtrlAction σ₁ α)} {step₂ : σ₂ → Option (CtrlAction σ₂ α)}
    {oracle : List α → Bool} {validQuery : List α → Prop} {callCost : List α → ℕ}
    {inv₁ : σ₁ → Prop} {inv₂ : σ₂ → Prop} (φ : σ₁ → σ₂)
    (hinv : ∀ s, inv₁ s → inv₂ (φ s))
    (hstep : ∀ s a, inv₁ s → step₁ s = some a → step₂ (φ s) = some (a.mapState φ))
    {s : σ₁} {qRev : List α} {ans : Bool} {R C_cost : ℕ}
    (h : CtrlExec step₁ oracle validQuery callCost inv₁ s qRev ans R C_cost) :
    CtrlExec step₂ oracle validQuery callCost inv₂ (φ s) qRev ans R C_cost := by
  induction h with
  | halt hs hst => exact .halt (hinv _ hs) (hstep _ _ hs hst)
  | emit hs hst _ ih => exact .emit (hinv _ hs) (hstep _ _ hs hst) ih
  | call_true hs hns hst hv ho =>
    exact .call_true (hinv _ hs) (hinv _ hns) (hstep _ _ hs hst) hv ho
  | call_false hs hst hv ho _ ih =>
    exact .call_false (hinv _ hs) (hstep _ _ hs hst) hv ho ih

/-- A streaming transcript returns `true` if and only if at least one issued query is accepted by
`oracle`. -/
theorem CtrlTranscript.ans_eq_true_iff {σ : Type u} {α : Type v}
    {step : σ → Option (CtrlAction σ α)} {oracle : List α → Bool} {inv : σ → Prop}
    {s : σ} {qRev : List α} {qs : List (List α)} {ans : Bool}
    (h : CtrlTranscript step oracle inv s qRev qs ans) :
    ans = true ↔ ∃ q ∈ qs, oracle q = true := by
  induction h with
  | halt _ _ => simp
  | emit _ _ _ ih => exact ih
  | call_true _ _ _ ho => simp [ho]
  | call_false _ _ ho _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp, ho, Bool.false_eq_true, false_or]
    exact ih

/-- Every `CtrlExec` execution induces a query transcript whose queries all satisfy `validQuery`
and whose disjunction under `oracle` equals the final Boolean answer `ans`. -/
theorem CtrlExec.exists_transcript {σ : Type u} {α : Type v}
    {step : σ → Option (CtrlAction σ α)} {oracle : List α → Bool}
    {validQuery : List α → Prop} {callCost : List α → ℕ} {inv : σ → Prop}
    {s : σ} {qRev : List α} {ans : Bool} {R C_cost : ℕ}
    (h : CtrlExec step oracle validQuery callCost inv s qRev ans R C_cost) :
    ∃ qs : List (List α),
      CtrlTranscript step oracle inv s qRev qs ans ∧
      (∀ q ∈ qs, validQuery q) ∧
      (ans = true ↔ ∃ q ∈ qs, oracle q = true) := by
  induction h with
  | halt hs hst =>
    exact ⟨[], .halt hs hst, by simp, by simp⟩
  | emit hs hst _ ih =>
    obtain ⟨qs, htr, hval, hans⟩ := ih
    exact ⟨qs, .emit hs hst htr, hval, hans⟩
  | call_true hs hns hst hv ho =>
    exact ⟨[_], .call_true hs hns hst ho, by simpa using hv, by simp [ho]⟩
  | call_false hs hst hv ho _ ih =>
    obtain ⟨qs, htr, hval, _⟩ := ih
    have htr' := CtrlTranscript.call_false hs hst ho htr
    refine ⟨_ :: qs, htr', ?_, htr'.ans_eq_true_iff⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact hv
    · exact hval q hmem

/-! ### 2. Self-Delimiting Binary Packet Codec and `BitCtrlExec` -/

/-- Self-delimiting bit-string encoding of a binary streaming-controller packet:
- `.halt ↦ [true]`
- `.call nextState ↦ false :: true :: nextState`
- `.emit chunk nextState ↦ false :: false :: (chunk.flatMap [true, ·]) ++ (false :: nextState)`. -/
@[expose] def packCtrlPacket : CtrlAction (List Bool) Bool → List Bool
  | .halt => [true]
  | .call nextState => false :: true :: nextState
  | .emit chunk nextState =>
    false :: false :: ((chunk.flatMap fun b ↦ [true, b]) ++ (false :: nextState))

/-- Encoding `.halt` produces `[true]`. -/
@[simp] theorem packCtrlPacket_halt : packCtrlPacket .halt = [true] := rfl

/-- Encoding `.call nextState` produces `false :: true :: nextState`. -/
@[simp] theorem packCtrlPacket_call (nextState : List Bool) :
    packCtrlPacket (.call nextState) = false :: true :: nextState := rfl

/-- Encoding `.emit chunk nextState` produces the pair-escaped chunk followed by
`false :: nextState`. -/
@[simp] theorem packCtrlPacket_emit (chunk nextState : List Bool) :
    packCtrlPacket (.emit chunk nextState) =
      false :: false :: ((chunk.flatMap fun b ↦ [true, b]) ++ (false :: nextState)) := rfl

/-- Emitting an empty chunk encodes to `false :: false :: false :: nextState`. -/
theorem packCtrlPacket_emit_nil (nextState : List Bool) :
    packCtrlPacket (.emit [] nextState) = false :: false :: false :: nextState := rfl

private def unpackEmitPayload : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (unpackEmitPayload rest).map fun p ↦ (b :: p.1, p.2)
  | _ => none

private lemma unpackEmitPayload_flatMap (chunk nextState : List Bool) :
    unpackEmitPayload ((chunk.flatMap fun b ↦ [true, b]) ++ (false :: nextState)) =
      some (chunk, nextState) := by
  induction chunk with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, unpackEmitPayload, ih,
      Option.map_some]

private lemma unpackEmitPayload_eq_some_iff :
    ∀ (L chunk nextState : List Bool),
      unpackEmitPayload L = some (chunk, nextState) ↔
        L = (chunk.flatMap fun b ↦ [true, b]) ++ (false :: nextState)
  | [], chunk, nextState => by
    cases chunk <;> simp [unpackEmitPayload]
  | false :: rest, chunk, nextState => by
    cases chunk <;> simp [unpackEmitPayload]
  | [true], chunk, nextState => by
    cases chunk <;> simp [unpackEmitPayload]
  | true :: b :: rest, chunk, nextState => by
    constructor
    · intro h
      simp only [unpackEmitPayload, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨bs, ns⟩, hrec, hpair⟩
      injection hpair with h1 h2
      subst h1; subst h2
      have hrest := (unpackEmitPayload_eq_some_iff rest bs ns).mp hrec
      simp [hrest]
    · intro h
      cases chunk with
      | nil => simp at h
      | cons c cs =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩
        exact unpackEmitPayload_flatMap (b :: cs) nextState

/-- Partial decoder inverse to `packCtrlPacket`, returning `none` on malformed bit strings. -/
def unpackCtrlPacket : List Bool → Option (CtrlAction (List Bool) Bool)
  | [true] => some .halt
  | false :: true :: rest => some (.call rest)
  | false :: false :: rest => (unpackEmitPayload rest).map fun p ↦ .emit p.1 p.2
  | _ => none

/-- Round-trip identity: `unpackCtrlPacket` recovers every packed `CtrlAction`. -/
@[simp] theorem unpackCtrlPacket_packCtrlPacket (a : CtrlAction (List Bool) Bool) :
    unpackCtrlPacket (packCtrlPacket a) = some a := by
  cases a with
  | halt => rfl
  | call nextState => rfl
  | emit chunk nextState =>
    simp only [packCtrlPacket, unpackCtrlPacket, unpackEmitPayload_flatMap, Option.map_some]

/-- Exact characterization of `unpackCtrlPacket L = some a`: a bit string decodes to `a` if and
only if it equals `packCtrlPacket a`. -/
theorem unpackCtrlPacket_eq_some_iff {L : List Bool} {a : CtrlAction (List Bool) Bool} :
    unpackCtrlPacket L = some a ↔ L = packCtrlPacket a := by
  constructor
  · intro h
    cases L with
    | nil => simp [unpackCtrlPacket] at h
    | cons b₁ t₁ =>
      cases b₁ with
      | true =>
        cases t₁ with
        | nil =>
          simp only [unpackCtrlPacket, Option.some.injEq] at h
          subst h; rfl
        | cons _ _ => simp [unpackCtrlPacket] at h
      | false =>
        cases t₁ with
        | nil => simp [unpackCtrlPacket] at h
        | cons b₂ t₂ =>
          cases b₂ with
          | true =>
            simp only [unpackCtrlPacket, Option.some.injEq] at h
            subst h; rfl
          | false =>
            simp only [unpackCtrlPacket, Option.map_eq_some_iff] at h
            rcases h with ⟨⟨chunk, nextState⟩, hpay, rfl⟩
            rw [(unpackEmitPayload_eq_some_iff t₂ chunk nextState).mp hpay]
            rfl
  · rintro rfl
    exact unpackCtrlPacket_packCtrlPacket a

/-- `packCtrlPacket` is injective. -/
theorem packCtrlPacket_injective : Function.Injective packCtrlPacket := by
  intro a₁ a₂ h
  have h1 := congrArg unpackCtrlPacket h
  simpa using h1

/-- Specialization of `CtrlExec` to bit-string controllers `ctrl : List Bool → List Bool` decoded
via `unpackCtrlPacket` under the length invariant `fun s ↦ s.length ≤ maxStateLen`. -/
abbrev BitCtrlExec (ctrl : List Bool → List Bool) (oracle : List Bool → Bool)
    (validQuery : List Bool → Prop) (callCost : List Bool → ℕ) (maxStateLen : ℕ) :
    List Bool → List Bool → Bool → ℕ → ℕ → Prop :=
  CtrlExec (fun s ↦ unpackCtrlPacket (ctrl s)) oracle validQuery callCost
    (fun s ↦ s.length ≤ maxStateLen)

/-- Exhaustion halt constructor for `BitCtrlExec`. -/
theorem BitCtrlExec.halt {ctrl : List Bool → List Bool} {oracle : List Bool → Bool}
    {validQuery : List Bool → Prop} {callCost : List Bool → ℕ} {maxStateLen : ℕ}
    {s : List Bool} (hs : s.length ≤ maxStateLen) (hstep : ctrl s = packCtrlPacket .halt) :
    BitCtrlExec ctrl oracle validQuery callCost maxStateLen s [] false 1 0 :=
  CtrlExec.halt hs (unpackCtrlPacket_eq_some_iff.mpr hstep)

/-- Streaming chunk-emission constructor for `BitCtrlExec`. -/
theorem BitCtrlExec.emit {ctrl : List Bool → List Bool} {oracle : List Bool → Bool}
    {validQuery : List Bool → Prop} {callCost : List Bool → ℕ} {maxStateLen : ℕ}
    {s chunk nextState qRev : List Bool} {ans : Bool} {R C_cost : ℕ}
    (hs : s.length ≤ maxStateLen) (hstep : ctrl s = packCtrlPacket (.emit chunk nextState))
    (hnext : BitCtrlExec ctrl oracle validQuery callCost maxStateLen
      nextState (chunk.reverse ++ qRev) ans R C_cost) :
    BitCtrlExec ctrl oracle validQuery callCost maxStateLen
      s qRev ans (R + 1) (chunk.length + C_cost) :=
  CtrlExec.emit hs (unpackCtrlPacket_eq_some_iff.mpr hstep) hnext

/-- Positive oracle-call constructor for `BitCtrlExec`. -/
theorem BitCtrlExec.call_true {ctrl : List Bool → List Bool} {oracle : List Bool → Bool}
    {validQuery : List Bool → Prop} {callCost : List Bool → ℕ} {maxStateLen : ℕ}
    {s nextState qRev : List Bool}
    (hs : s.length ≤ maxStateLen) (hns : nextState.length ≤ maxStateLen)
    (hstep : ctrl s = packCtrlPacket (.call nextState))
    (hvalid : validQuery qRev.reverse) (hor : oracle qRev.reverse = true) :
    BitCtrlExec ctrl oracle validQuery callCost maxStateLen
      s qRev true 1 (qRev.length + callCost qRev.reverse) :=
  CtrlExec.call_true hs hns (unpackCtrlPacket_eq_some_iff.mpr hstep) hvalid hor

/-- Negative oracle-call constructor for `BitCtrlExec`. -/
theorem BitCtrlExec.call_false {ctrl : List Bool → List Bool} {oracle : List Bool → Bool}
    {validQuery : List Bool → Prop} {callCost : List Bool → ℕ} {maxStateLen : ℕ}
    {s nextState qRev : List Bool} {ans : Bool} {R C_cost : ℕ}
    (hs : s.length ≤ maxStateLen) (hstep : ctrl s = packCtrlPacket (.call nextState))
    (hvalid : validQuery qRev.reverse) (hor : oracle qRev.reverse = false)
    (hnext : BitCtrlExec ctrl oracle validQuery callCost maxStateLen nextState [] ans R C_cost) :
    BitCtrlExec ctrl oracle validQuery callCost maxStateLen
      s qRev ans (R + 1) (qRev.length + callCost qRev.reverse + C_cost) :=
  CtrlExec.call_false hs (unpackCtrlPacket_eq_some_iff.mpr hstep) hvalid hor hnext

private lemma flatMap_true_pair_eq (L : List Bool) :
    (List.range L.length).flatMap (fun i ↦ [true, L.getD i false]) =
      L.flatMap (fun b ↦ [true, b]) := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons]
    simp only [List.getD_cons_zero, List.flatMap_map, List.getD_cons_succ]
    rw [ih]

/-- Packing `.emit (fChunk x) (fNext x)` preserves `ComputableInPolyTime`. -/
theorem polyPackCtrlEmit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fChunk fNext : α → List Bool}
    (hChunk : ComputableInPolyTime ea (id : List Bool → List Bool) fChunk)
    (hNext : ComputableInPolyTime ea (id : List Bool → List Bool) fNext) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ packCtrlPacket (.emit (fChunk x) (fNext x))) := by
  have hlen : ComputableInPolyTime ea unaryUnit (fun x ↦ (fChunk x).length) :=
    hChunk.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have htrue : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun _ : α × ℕ ↦ true) :=
    (computableInPolyTime_snd ea unaryUnit).comp
      (computableInPolyTime_const unaryUnit encodeBool true)
  have hpair : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ [true, (fChunk p.1).getD p.2 false]) :=
    polyTime_list_cons htrue
      ((polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hChunk)
        (computableInPolyTime_snd ea unaryUnit)).comp computableInPolyTime_list_encodeBool_to_list)
  have hflat : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (fChunk x).flatMap fun b ↦ [true, b]) :=
    (hlen.build_flatMap_bool hpair).of_eq fun x ↦ flatMap_true_pair_eq (fChunk x)
  exact polyTime_list_cons (computableInPolyTime_const ea encodeBool false)
    (polyTime_list_cons (computableInPolyTime_const ea encodeBool false)
      (polyTime_list_append hflat
        (polyTime_list_cons (computableInPolyTime_const ea encodeBool false) hNext)))

/-- Packing `.call (fNext x)` preserves `ComputableInPolyTime`. -/
theorem polyPackCtrlCall {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fNext : α → List Bool}
    (hNext : ComputableInPolyTime ea (id : List Bool → List Bool) fNext) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ packCtrlPacket (.call (fNext x))) :=
  polyTime_list_cons (computableInPolyTime_const ea encodeBool false)
    (polyTime_list_cons (computableInPolyTime_const ea encodeBool true) hNext)

/-! ### 3. Non-Vacuity Witness -/

/-- Non-vacuity witness: a concrete 2-round `BitCtrlExec` execution emitting `[true]` and halting
with `true` on an accepting oracle. -/
example :
    BitCtrlExec
      (fun s ↦ if s = [] then packCtrlPacket (.emit [true] [false]) else packCtrlPacket (.call []))
      (fun q ↦ q == [true]) (fun q ↦ q = [true]) (fun _ ↦ 3) 1 [] [] true 2 5 := by
  change CtrlExec _ _ _ _ _ [] [] true (1 + 1) ([true].length + ([true].length + 3))
  apply CtrlExec.emit (chunk := [true]) (nextState := [false])
  · decide
  · simp; rfl
  · apply CtrlExec.call_true (nextState := [])
    · decide
    · decide
    · simp; rfl
    · rfl
    · rfl

end PaperLib.Computability
