/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import PaperLib.Computability.Complexity.ConstantFreeBSS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Constant-Free BSS Simulator for `PosSLP`-Oracle Turing Machines

This module constructs the universal constant-free real Blum–Shub–Smale machine
`PaperLib.Computability.posSLPBSSMachine` that simulates a deterministic polynomial-time oracle
Turing machine with a `PosSLP` oracle, together with its tape invariants (`HasContigSupport`,
`HoldsWord`), generic scan/erase lemmas, and the clock-generation and parser-sentinel phases.

## Main definitions

* `PaperLib.Computability.PosSLPBSSMode`: control modes of the simulator.
* `PaperLib.Computability.posSLPBSSMachine`: the constant-free real BSS machine embedding the clock
  generator, base oracle Turing machine, bytecode compiler, and 3-bit bytecode interpreter.
* `PaperLib.Computability.HasContigSupport`: contiguous non-blank interval invariant on scratch
  tapes.
* `PaperLib.Computability.HoldsWord`: sentinel-delimited Boolean word invariant on a work tape.

## Main results

* `PaperLib.Computability.posSLPBSS_runClock_phase`: exact simulation of the unary clock generator.
* `PaperLib.Computability.posSLPBSS_rewindClockAndInput_phase`: clock and input-head rewind phase.
* `PaperLib.Computability.posSLPBSS_markBlankPrs_expand`: sentinel expansion on parser tapes.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, Proposition 1.1,
  `doi:10.1137/070697926`.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Circuits Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeTM

/-! ### Constant-free BSS master machine simulating `MultiTapePTM` with a `PosSLP` oracle -/

/-- Control modes of the universal constant-free real BSS machine simulating a deterministic
polynomial-time oracle Turing machine with a `PosSLP` oracle. -/
inductive PosSLPBSSMode (m : ℕ) (State_c State_p : Type) (k_p : ℕ) : Type
  /-- Write `0` and `1` into the constant registers. -/
  | init0
  /-- Initialize `-1` sentinels on the negative-one, clock, query, and answer tapes. -/
  | init1
  /-- Execute the clock-generating Turing machine in state `qc`. -/
  | runClock (qc : State_c)
  /-- Rewind the unary clock tape back to its `-1` sentinel. -/
  | rewindClock
  /-- Step left once on the input tape before rewinding to the left boundary. -/
  | rewindInput0
  /-- Rewind the input tape back to the left boundary and enter `runTM`. -/
  | rewindInput
  /-- Simulate the base deterministic oracle Turing machine in state `q`. -/
  | runTM (q : Fin m)
  /-- Rewind the query tape before invoking the bytecode compiler. -/
  | qRewind (next : Fin m)
  /-- Execute the `compilePosSLP` Turing machine in state `qp`. -/
  | runParse (next : Fin m) (qp : State_p)
  /-- Mark any newly visited blank cells on parser tapes before rewinding bytecode. -/
  | parseHalt (next : Fin m)
  /-- Rewind the compiled bytecode tape to its left sentinel. -/
  | codeRewind (next : Fin m)
  /-- Read bit 0 of the next 3-bit bytecode instruction. -/
  | execB0 (next : Fin m)
  /-- Read bit 1 of the current 3-bit bytecode instruction. -/
  | execB1 (next : Fin m) (b0 : Bool)
  /-- Read bit 2 and execute the decoded 3-bit bytecode instruction. -/
  | execB2 (next : Fin m) (b0 b1 : Bool)
  /-- Scan right to the end of the previous answer tape interval. -/
  | ansSeekR (next : Fin m)
  /-- Erase the previous answer tape leftwards and write the new oracle answer bit. -/
  | ansEraseL (next : Fin m)
  /-- Step left onto the end of the compiled bytecode tape for erasure. -/
  | codeEraseL (next : Fin m)
  /-- Erase the compiled bytecode tape leftwards back to blank. -/
  | codeEraseLoop (next : Fin m)
  /-- Scan right to the end of the query tape. -/
  | qSeekR (next : Fin m)
  /-- Erase the query tape leftwards back to its `-1` sentinel. -/
  | qEraseL (next : Fin m)
  /-- Scan right to the end of parser scratch tape `j`. -/
  | pSeekR (next : Fin m) (j : Fin (k_p + 1))
  /-- Erase parser scratch tape `j` leftwards back to blank. -/
  | pEraseL (next : Fin m) (j : Fin (k_p + 1))

/-- `PosSLPBSSMode` is finite whenever `State_c` and `State_p` are finite. -/
instance instFinitePosSLPBSSMode {m : ℕ} {State_c State_p : Type} {k_p : ℕ}
    [Finite State_c] [Finite State_p] : Finite (PosSLPBSSMode m State_c State_p k_p) := by
  let S :=
    (Unit ⊕ Unit ⊕ State_c ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin m) ⊕
    (Fin m ⊕ (Fin m × State_p) ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ (Fin m × Bool) ⊕ (Fin m × Bool × Bool)) ⊕
    (Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕
      (Fin m × Fin (k_p + 1)) ⊕ (Fin m × Fin (k_p + 1)))
  have : Finite S := inferInstance
  let f : PosSLPBSSMode m State_c State_p k_p → S
    | .init0 => .inl (.inl ())
    | .init1 => .inl (.inr (.inl ()))
    | .runClock q => .inl (.inr (.inr (.inl q)))
    | .rewindClock => .inl (.inr (.inr (.inr (.inl ()))))
    | .rewindInput0 => .inl (.inr (.inr (.inr (.inr (.inl ())))))
    | .rewindInput => .inl (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | .runTM q => .inl (.inr (.inr (.inr (.inr (.inr (.inr q))))))
    | .qRewind n => .inr (.inl (.inl n))
    | .runParse n q => .inr (.inl (.inr (.inl (n, q))))
    | .parseHalt n => .inr (.inl (.inr (.inr (.inl n))))
    | .codeRewind n => .inr (.inl (.inr (.inr (.inr (.inl n)))))
    | .execB0 n => .inr (.inl (.inr (.inr (.inr (.inr (.inl n))))))
    | .execB1 n b0 => .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl (n, b0))))))))
    | .execB2 n b0 b1 => .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (n, b0, b1))))))))
    | .ansSeekR n => .inr (.inr (.inl n))
    | .ansEraseL n => .inr (.inr (.inr (.inl n)))
    | .codeEraseL n => .inr (.inr (.inr (.inr (.inl n))))
    | .codeEraseLoop n => .inr (.inr (.inr (.inr (.inr (.inl n)))))
    | .qSeekR n => .inr (.inr (.inr (.inr (.inr (.inr (.inl n))))))
    | .qEraseL n => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl n)))))))
    | .pSeekR n j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (n, j)))))))))
    | .pEraseL n j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (n, j)))))))))
  let g : S → PosSLPBSSMode m State_c State_p k_p
    | .inl (.inl ()) => .init0
    | .inl (.inr (.inl ())) => .init1
    | .inl (.inr (.inr (.inl q))) => .runClock q
    | .inl (.inr (.inr (.inr (.inl ())))) => .rewindClock
    | .inl (.inr (.inr (.inr (.inr (.inl ()))))) => .rewindInput0
    | .inl (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .rewindInput
    | .inl (.inr (.inr (.inr (.inr (.inr (.inr q)))))) => .runTM q
    | .inr (.inl (.inl n)) => .qRewind n
    | .inr (.inl (.inr (.inl (n, q)))) => .runParse n q
    | .inr (.inl (.inr (.inr (.inl n)))) => .parseHalt n
    | .inr (.inl (.inr (.inr (.inr (.inl n))))) => .codeRewind n
    | .inr (.inl (.inr (.inr (.inr (.inr (.inl n)))))) => .execB0 n
    | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl (n, b0)))))))) => .execB1 n b0
    | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (n, b0, b1)))))))) => .execB2 n b0 b1
    | .inr (.inr (.inl n)) => .ansSeekR n
    | .inr (.inr (.inr (.inl n))) => .ansEraseL n
    | .inr (.inr (.inr (.inr (.inl n)))) => .codeEraseL n
    | .inr (.inr (.inr (.inr (.inr (.inl n))))) => .codeEraseLoop n
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl n)))))) => .qSeekR n
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl n))))))) => .qEraseL n
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (n, j))))))))) => .pSeekR n j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (n, j))))))))) => .pEraseL n j
  have hgf : Function.LeftInverse g f := fun a ↦ by cases a <;> rfl
  exact Finite.of_injective f hgf.injective

section MasterSim

variable {k m k_c k_p : ℕ} {State_c State_p : Type}
variable (tm : MultiTapePTM k Bool (Fin m) Unit)
variable (tm_c : MultiTapeTM k_c Bool State_c)
variable (tm_p : MultiTapeTM k_p Bool State_p)

/-- Total number of work tapes (`8 + k + k_c + k_p`) of `posSLPBSSMachine`. -/
abbrev posSLPBSSNumTapes (k k_c k_p : ℕ) : ℕ := 8 + k + k_c + k_p

/-- Explicit value of `posSLPBSSNumTapes k k_c k_p`. -/
theorem posSLPBSSNumTapes_eq (k k_c k_p : ℕ) : posSLPBSSNumTapes k k_c k_p = 8 + k + k_c + k_p :=
  rfl

/-- Work-tape index holding the constant `-1` sentinel. -/
@[expose] def bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨0, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index holding the unary step clock. -/
@[expose] def bssTapeClock : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨1, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index holding the oracle query buffer. -/
@[expose] def bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨2, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index holding the oracle answer tape. -/
@[expose] def bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨3, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index holding the compiled 3-bit SLP bytecode. -/
@[expose] def bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨4, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index holding real wire values during bytecode evaluation. -/
@[expose] def bssTapeVal : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨5, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index for accumulator register A. -/
@[expose] def bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨6, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index for accumulator register B. -/
@[expose] def bssTapeRegB : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨7, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index for work tape `i` of the simulated oracle Turing machine. -/
@[expose] def bssTapeTM (i : Fin k) : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨8 + i.val, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index for work tape `i` of the clock-generating Turing machine. -/
@[expose] def bssTapeClk (i : Fin k_c) : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨8 + k + i.val, by unfold posSLPBSSNumTapes; omega⟩

/-- Work-tape index for work tape `i` of the bytecode compiler Turing machine. -/
@[expose] def bssTapePrs (i : Fin k_p) : Fin (posSLPBSSNumTapes k k_c k_p) :=
  ⟨8 + k + k_c + i.val, by unfold posSLPBSSNumTapes; omega⟩

/-- Numeric index of `bssTapeNegOne` is `0`. -/
@[simp] theorem bssTapeNegOne_val :
    (bssTapeNegOne (k := k) (k_c := k_c) (k_p := k_p)).val = 0 := rfl

/-- Numeric index of `bssTapeClock` is `1`. -/
@[simp] theorem bssTapeClock_val :
    (bssTapeClock (k := k) (k_c := k_c) (k_p := k_p)).val = 1 := rfl

/-- Numeric index of `bssTapeQuery` is `2`. -/
@[simp] theorem bssTapeQuery_val :
    (bssTapeQuery (k := k) (k_c := k_c) (k_p := k_p)).val = 2 := rfl

/-- Numeric index of `bssTapeAns` is `3`. -/
@[simp] theorem bssTapeAns_val :
    (bssTapeAns (k := k) (k_c := k_c) (k_p := k_p)).val = 3 := rfl

/-- Numeric index of `bssTapeCode` is `4`. -/
@[simp] theorem bssTapeCode_val :
    (bssTapeCode (k := k) (k_c := k_c) (k_p := k_p)).val = 4 := rfl

/-- Numeric index of `bssTapeVal` is `5`. -/
@[simp] theorem bssTapeVal_val :
    (bssTapeVal (k := k) (k_c := k_c) (k_p := k_p)).val = 5 := rfl

/-- Numeric index of `bssTapeRegA` is `6`. -/
@[simp] theorem bssTapeRegA_val :
    (bssTapeRegA (k := k) (k_c := k_c) (k_p := k_p)).val = 6 := rfl

/-- Numeric index of `bssTapeRegB` is `7`. -/
@[simp] theorem bssTapeRegB_val :
    (bssTapeRegB (k := k) (k_c := k_c) (k_p := k_p)).val = 7 := rfl

/-- Numeric index of `bssTapeTM i` is `8 + i.val`. -/
@[simp] theorem bssTapeTM_val (i : Fin k) :
    (bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i).val = 8 + i.val := rfl

/-- Numeric index of `bssTapeClk i` is `8 + k + i.val`. -/
@[simp] theorem bssTapeClk_val (i : Fin k_c) :
    (bssTapeClk (k := k) (k_c := k_c) (k_p := k_p) i).val = 8 + k + i.val := rfl

/-- Numeric index of `bssTapePrs i` is `8 + k + k_c + i.val`. -/
@[simp] theorem bssTapePrs_val (i : Fin k_p) :
    (bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i).val = 8 + k + k_c + i.val := rfl

/-- Decode a cell sign on the input tape or an unsentinelized Boolean work tape (`r > 0 ↦ true`,
`r ≤ 0 ↦ false`, `blank ↦ none`). -/
@[expose] def bssSignToOptBool : CellSign → Option Bool
  | .pos => some true
  | .zero | .neg => some false
  | .blank => none

/-- Decode a cell sign on a sentinel-marked scratch tape (`1 ↦ some true`, `0 ↦ some false`,
`-1` or `blank ↦ none`). -/
@[expose] def bssSentSignToOptBool : CellSign → Option Bool
  | .pos => some true
  | .zero => some false
  | .blank | .neg => none

/-- `bssSentSignToOptBool .pos = some true`. -/
@[simp] theorem bssSentSignToOptBool_pos : bssSentSignToOptBool .pos = some true := rfl

/-- `bssSentSignToOptBool .zero = some false`. -/
@[simp] theorem bssSentSignToOptBool_zero : bssSentSignToOptBool .zero = some false := rfl

/-- `bssSentSignToOptBool .blank = none`. -/
@[simp] theorem bssSentSignToOptBool_blank : bssSentSignToOptBool .blank = none := rfl

/-- `bssSentSignToOptBool .neg = none`. -/
@[simp] theorem bssSentSignToOptBool_neg : bssSentSignToOptBool .neg = none := rfl

/-- Encode a Boolean bit `b` as the constant-free BSS write operation `.one` or `.zero`. -/
@[expose] def bssBoolToWriteOp (b : Bool) : BSSWriteOp (posSLPBSSNumTapes k k_c k_p) :=
  if b then .one else .zero

/-- Encode an optional Boolean tape write as a constant-free BSS write operation. -/
@[expose] def bssOptBoolToWriteOp : Option (Option Bool) → BSSWriteOp (posSLPBSSNumTapes k k_c k_p)
  | none => .keep
  | some none => .blank
  | some (some false) => .zero
  | some (some true) => .one

/-- Encode an optional Boolean tape write on a `-1`-sentinelized scratch tape. -/
@[expose] def bssOptBoolToSentinelOp (sCur : CellSign) :
    Option (Option Bool) → BSSWriteOp (posSLPBSSNumTapes k k_c k_p)
  | none => if sCur = .blank then .copyWork bssTapeNegOne else .keep
  | some none => .copyWork bssTapeNegOne
  | some (some false) => .zero
  | some (some true) => .one

/-- Encode an optional Boolean output symbol as a constant-free BSS write operation. -/
@[expose] def bssOptBoolToOutOp : Option Bool → BSSWriteOp (posSLPBSSNumTapes k k_c k_p)
  | none => .keep
  | some false => .zero
  | some true => .one

/-- `bssOptBoolToOutOp none = .keep`. -/
@[simp] theorem bssOptBoolToOutOp_none :
    bssOptBoolToOutOp (k := k) (k_c := k_c) (k_p := k_p) none = .keep := rfl

/-- `bssOptBoolToOutOp (some false) = .zero`. -/
@[simp] theorem bssOptBoolToOutOp_some_false :
    bssOptBoolToOutOp (k := k) (k_c := k_c) (k_p := k_p) (some false) = .zero := rfl

/-- `bssOptBoolToOutOp (some true) = .one`. -/
@[simp] theorem bssOptBoolToOutOp_some_true :
    bssOptBoolToOutOp (k := k) (k_c := k_c) (k_p := k_p) (some true) = .one := rfl

/-- Clamp a Turing-machine input-head move between the `-1` left sentinel and right blank. -/
@[expose] def bssClampTapeMove (sCur : CellSign) (d : SignType) : SignType :=
  match d with
  | .neg => if sCur = .neg then 0 else -1
  | .pos => if sCur = .blank then 0 else 1
  | .zero => 0

/-- `bssClampTapeMove sCur 0 = 0`. -/
@[simp] theorem bssClampTapeMove_zero (sCur : CellSign) : bssClampTapeMove sCur 0 = 0 := rfl

/-- `bssClampTapeMove sCur .neg` clamps left movement at the `-1` sentinel. -/
theorem bssClampTapeMove_neg (sCur : CellSign) :
    bssClampTapeMove sCur .neg = if sCur = .neg then 0 else -1 := rfl

/-- `bssClampTapeMove sCur .pos` clamps right movement at `.blank`. -/
theorem bssClampTapeMove_pos (sCur : CellSign) :
    bssClampTapeMove sCur .pos = if sCur = .blank then 0 else 1 := rfl

/-- Test whether any parser scratch tape head currently sits on a blank cell. -/
@[expose] def bssAnyBlankPrs (sW : Fin (posSLPBSSNumTapes k k_c k_p) → CellSign) : Bool :=
  (List.finRange k_p).any fun j ↦ decide (sW (bssTapePrs j) = .blank)

/-- Explicit list-any formula for `bssAnyBlankPrs`. -/
theorem bssAnyBlankPrs_eq (sW : Fin (posSLPBSSNumTapes k k_c k_p) → CellSign) :
    bssAnyBlankPrs (k := k) (k_c := k_c) (k_p := k_p) sW =
      (List.finRange k_p).any fun j ↦ decide (sW (bssTapePrs j) = .blank) := rfl

/-- Universal constant-free real BSS machine embedding the clock generator `tm_c`, the
deterministic oracle Turing machine `tm`, the bytecode compiler `tm_p`, and a 3-bit SLP
bytecode interpreter. -/
@[expose, simps -isSimp] noncomputable def posSLPBSSMachine :
    ConstFreeBSSMachine (posSLPBSSNumTapes k k_c k_p) (PosSLPBSSMode m State_c State_p k_p) where
  q₀ := .init0
  inputMove st sI sW :=
    match st with
    | .runClock qc =>
      (tm_c.tr qc (bssSignToOptBool sI) (fun i ↦ bssSignToOptBool (sW (bssTapeClk i)))).inputTape
    | .rewindInput0 => -1
    | .rewindInput => if sI = .blank then 1 else -1
    | .runTM q =>
      if sW bssTapeClock = .blank then 0
      else if sW bssTapeAns = .blank then 0
      else match tm.tr q (bssSignToOptBool sI) (fun i ↦ bssSignToOptBool (sW (bssTapeTM i)))
            (fun _ ↦ bssSentSignToOptBool (sW bssTapeAns)) false with
        | .step act _ _ => act.inputTape
        | .query _ _ => 0
    | _ => 0
  workAction st sI sW idx :=
    match st with
    | .init0 =>
      if idx = bssTapeRegA then (.zero, 0)
      else if idx = bssTapeRegB then (.one, 0)
      else (.keep, 0)
    | .init1 =>
      if idx = bssTapeNegOne then (.sub bssTapeRegA bssTapeRegB, 0)
      else if idx = bssTapeClock then (.sub bssTapeRegA bssTapeRegB, 1)
      else if idx = bssTapeQuery then (.sub bssTapeRegA bssTapeRegB, 1)
      else if idx = bssTapeAns then (.sub bssTapeRegA bssTapeRegB, 0)
      else (.keep, 0)
    | .runClock qc =>
      let act := tm_c.tr qc (bssSignToOptBool sI) (fun i ↦ bssSignToOptBool (sW (bssTapeClk i)))
      if idx = bssTapeClock then
        match act.output with
        | none => (.keep, 0)
        | some b => (bssBoolToWriteOp b, 1)
      else if h : 8 + k ≤ idx.val ∧ idx.val < 8 + k + k_c then
        let j : Fin k_c := ⟨idx.val - (8 + k), by omega⟩
        let wa := act.workTapes j
        (bssOptBoolToWriteOp wa.1, wa.2)
      else (.keep, 0)
    | .rewindClock =>
      if idx = bssTapeClock then (.keep, if sW bssTapeClock = .neg then 1 else -1)
      else (.keep, 0)
    | .rewindInput0 | .rewindInput => (.keep, 0)
    | .runTM q =>
      if sW bssTapeClock = .blank then (.keep, 0)
      else if sW bssTapeAns = .blank then
        if idx = bssTapeAns then (.copyWork bssTapeNegOne, 0) else (.keep, 0)
      else
        match tm.tr q (bssSignToOptBool sI) (fun i ↦ bssSignToOptBool (sW (bssTapeTM i)))
            (fun _ ↦ bssSentSignToOptBool (sW bssTapeAns)) false with
        | .step act qSym aMove =>
          if idx = bssTapeClock then (.keep, 1)
          else if idx = bssTapeQuery then
            match qSym () with
            | none => (.keep, 0)
            | some b => (bssBoolToWriteOp b, 1)
          else if idx = bssTapeAns then (.keep, aMove ())
          else if h : 8 ≤ idx.val ∧ idx.val < 8 + k then
            let j : Fin k := ⟨idx.val - 8, by omega⟩
            let wa := act.workTapes j
            (bssOptBoolToWriteOp wa.1, wa.2)
          else (.keep, 0)
        | .query _ _ =>
          if idx = bssTapeClock then (.keep, 1) else (.keep, 0)
    | .qRewind _ =>
      if sW bssTapeQuery = .neg then
        if idx = bssTapeQuery then (.keep, 1)
        else if idx = bssTapeCode then (.copyWork bssTapeNegOne, 1)
        else if 8 + k + k_c ≤ idx.val then (.copyWork bssTapeNegOne, 0)
        else (.keep, 0)
      else
        if idx = bssTapeQuery then (.keep, -1) else (.keep, 0)
    | .runParse _ qp =>
      if bssAnyBlankPrs (k := k) (k_c := k_c) (k_p := k_p) sW then
        if 8 + k + k_c ≤ idx.val then
          if sW idx = .blank then (.copyWork bssTapeNegOne, 0) else (.keep, 0)
        else (.keep, 0)
      else
        let act := tm_p.tr qp (bssSentSignToOptBool (sW bssTapeQuery))
          (fun i ↦ bssSentSignToOptBool (sW (bssTapePrs i)))
        if idx = bssTapeQuery then (.keep, bssClampTapeMove (sW bssTapeQuery) act.inputTape)
        else if idx = bssTapeCode then
          match act.output with
          | none => (.keep, 0)
          | some b => (bssBoolToWriteOp b, 1)
        else if h : 8 + k + k_c ≤ idx.val then
          let j : Fin k_p :=
            ⟨idx.val - (8 + k + k_c), by have := idx.isLt; unfold posSLPBSSNumTapes at this; omega⟩
          let wa := act.workTapes j
          (bssOptBoolToSentinelOp (sW idx) wa.1, wa.2)
        else (.keep, 0)
    | .parseHalt _ =>
      if 8 + k + k_c ≤ idx.val then
        if sW idx = .blank then (.copyWork bssTapeNegOne, 0) else (.keep, 0)
      else (.keep, 0)
    | .codeRewind _ =>
      if sW bssTapeCode = .neg then
        if idx = bssTapeCode then (.keep, 1)
        else if idx = bssTapeRegA then (.zero, 0)
        else if idx = bssTapeRegB then (.zero, 0)
        else (.keep, 0)
      else
        if idx = bssTapeCode then (.keep, -1) else (.keep, 0)
    | .execB0 _ =>
      if sW bssTapeCode = .blank then (.keep, 0)
      else if idx = bssTapeCode then (.keep, 1) else (.keep, 0)
    | .execB1 _ _ =>
      if idx = bssTapeCode then (.keep, 1) else (.keep, 0)
    | .execB2 _ b0 b1 =>
      let b2 := decide (sW bssTapeCode = .pos)
      if idx = bssTapeCode then (.keep, 1)
      else if idx = bssTapeVal then
        match b0, b1, b2 with
        | false, false, false => (.keep, 1)
        | false, false, true => (.keep, -1)
        | true, false, false => (.one, 0)
        | true, false, true => (.add bssTapeRegA bssTapeRegB, 0)
        | true, true, false => (.sub bssTapeRegA bssTapeRegB, 0)
        | true, true, true => (.mul bssTapeRegA bssTapeRegB, 0)
        | _, _, _ => (.keep, 0)
      else if idx = bssTapeRegA then
        match b0, b1, b2 with
        | false, true, false => (.copyWork bssTapeVal, 0)
        | _, _, _ => (.keep, 0)
      else if idx = bssTapeRegB then
        match b0, b1, b2 with
        | false, true, true => (.copyWork bssTapeVal, 0)
        | _, _, _ => (.keep, 0)
      else (.keep, 0)
    | .ansSeekR _ =>
      if idx = bssTapeAns then (.keep, if sW bssTapeAns = .blank then -1 else 1) else (.keep, 0)
    | .ansEraseL _ =>
      if idx = bssTapeAns then
        if sW bssTapeAns = .blank then (if sW bssTapeRegA = .pos then .one else .zero, 0)
        else (.blank, -1)
      else (.keep, 0)
    | .codeEraseL _ =>
      if idx = bssTapeCode then (.keep, -1) else (.keep, 0)
    | .codeEraseLoop _ =>
      if idx = bssTapeCode then
        if sW bssTapeCode = .blank then (.keep, 0) else (.blank, -1)
      else (.keep, 0)
    | .qSeekR _ =>
      if idx = bssTapeQuery then (.keep, if sW bssTapeQuery = .blank then -1 else 1) else (.keep, 0)
    | .qEraseL _ =>
      if idx = bssTapeQuery then
        if sW bssTapeQuery = .neg then (.keep, 1) else (.blank, -1)
      else (.keep, 0)
    | .pSeekR _ j =>
      if h : j.val < k_p then
        let tJ : Fin (posSLPBSSNumTapes k k_c k_p) := bssTapePrs ⟨j.val, h⟩
        if idx = tJ then (.keep, if sW tJ = .blank then -1 else 1) else (.keep, 0)
      else (.keep, 0)
    | .pEraseL _ j =>
      if h : j.val < k_p then
        let tJ : Fin (posSLPBSSNumTapes k k_c k_p) := bssTapePrs ⟨j.val, h⟩
        if idx = tJ then
          if sW tJ = .blank then (.keep, 0) else (.blank, -1)
        else (.keep, 0)
      else (.keep, 0)
  outputOp st sI sW :=
    match st with
    | .runTM q =>
      if sW bssTapeClock = .blank then .keep
      else if sW bssTapeAns = .blank then .keep
      else match tm.tr q (bssSignToOptBool sI) (fun i ↦ bssSignToOptBool (sW (bssTapeTM i)))
            (fun _ ↦ bssSentSignToOptBool (sW bssTapeAns)) false with
        | .step act _ _ => bssOptBoolToOutOp act.output
        | .query _ _ => .keep
    | _ => .keep
  nextState st sI sW :=
    match st with
    | .init0 => some .init1
    | .init1 => some (.runClock tm_c.q₀)
    | .runClock qc =>
      match (tm_c.tr qc (bssSignToOptBool sI)
        (fun i ↦ bssSignToOptBool (sW (bssTapeClk i)))).state with
      | none => some .rewindClock
      | some qc' => some (.runClock qc')
    | .rewindClock =>
      if sW bssTapeClock = .neg then some .rewindInput0 else some .rewindClock
    | .rewindInput0 => some .rewindInput
    | .rewindInput =>
      if sI = .blank then some (.runTM tm.initial) else some .rewindInput
    | .runTM q =>
      if sW bssTapeClock = .blank then none
      else if sW bssTapeAns = .blank then some (.runTM q)
      else match tm.tr q (bssSignToOptBool sI) (fun i ↦ bssSignToOptBool (sW (bssTapeTM i)))
            (fun _ ↦ bssSentSignToOptBool (sW bssTapeAns)) false with
        | .step act _ _ => act.state.map .runTM
        | .query _ next => some (.qRewind next)
    | .qRewind next =>
      if sW bssTapeQuery = .neg then some (.runParse next tm_p.q₀) else some (.qRewind next)
    | .runParse next qp =>
      if bssAnyBlankPrs (k := k) (k_c := k_c) (k_p := k_p) sW then some (.runParse next qp)
      else match (tm_p.tr qp (bssSentSignToOptBool (sW bssTapeQuery))
          (fun i ↦ bssSentSignToOptBool (sW (bssTapePrs i)))).state with
        | none => some (.parseHalt next)
        | some qp' => some (.runParse next qp')
    | .parseHalt next => some (.codeRewind next)
    | .codeRewind next =>
      if sW bssTapeCode = .neg then some (.execB0 next) else some (.codeRewind next)
    | .execB0 next =>
      if sW bssTapeCode = .blank then some (.ansSeekR next)
      else some (.execB1 next (decide (sW bssTapeCode = .pos)))
    | .execB1 next b0 => some (.execB2 next b0 (decide (sW bssTapeCode = .pos)))
    | .execB2 next _ _ => some (.execB0 next)
    | .ansSeekR next =>
      if sW bssTapeAns = .blank then some (.ansEraseL next) else some (.ansSeekR next)
    | .ansEraseL next =>
      if sW bssTapeAns = .blank then some (.codeEraseL next) else some (.ansEraseL next)
    | .codeEraseL next => some (.codeEraseLoop next)
    | .codeEraseLoop next =>
      if sW bssTapeCode = .blank then some (.qSeekR next) else some (.codeEraseLoop next)
    | .qSeekR next =>
      if sW bssTapeQuery = .blank then some (.qEraseL next) else some (.qSeekR next)
    | .qEraseL next =>
      if sW bssTapeQuery =
        .neg then some (.pSeekR next ⟨0, Nat.zero_lt_succ k_p⟩) else some (.qEraseL next)
    | .pSeekR next j =>
      if h : j.val < k_p then
        if sW (bssTapePrs ⟨j.val, h⟩) =
          .blank then some (.pEraseL next j) else some (.pSeekR next j)
      else some (.runTM next)
    | .pEraseL next j =>
      if h : j.val < k_p then
        if sW (bssTapePrs ⟨j.val, h⟩) = .blank then
          some (.pSeekR next ⟨j.val + 1, by omega⟩)
        else some (.pEraseL next j)
      else some (.runTM next)

/-! ### Helper lemmas for step-by-step phase simulation -/

/-- Configuration of `posSLPBSSMachine` on real input `x`. -/
abbrev PosSLPBSSCfg (x : List ℝ) :=
  Cfg (posSLPBSSNumTapes k k_c k_p) ℝ (PosSLPBSSMode m State_c State_p k_p) x

/-- Extensionality for `PosSLPBSSCfg` configurations. -/
theorem posSLPBSSCfg_ext {x : List ℝ}
    {c₁ c₂ : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x}
    (hs : c₁.state = c₂.state) (hi : c₁.inputPos = c₂.inputPos)
    (hw : ∀ i z, c₁.workTapes i z = c₂.workTapes i z)
    (hp : ∀ i, c₁.workTapePos i = c₂.workTapePos i) (ho : c₁.output = c₂.output) :
    c₁ = c₂ := by
  cases c₁; cases c₂
  simp only [Cfg.mk.injEq]
  exact ⟨hs, hi, funext fun i ↦ funext (hw i), funext hp, ho⟩

/-- Work-tape symbol projection for a real-valued `Cfg`. -/
theorem bssCfg_workTapeSymbols {S : Type*} {k' : ℕ} {x : List ℝ} (cfg : Cfg k' ℝ S x)
    (i : Fin k') : cfg.workTapeSymbols i = cfg.workTapes i (cfg.workTapePos i) := rfl

/-- Map a real cell value `r` to the Boolean bit `decide (0 < r)`. -/
@[expose] noncomputable def bssRealToBool (r : ℝ) : Bool := decide (0 < r)

/-- Embed a Boolean bit `b` into $\mathbb{R}$ (`true ↦ 1`, `false ↦ 0`). -/
@[expose] def bssBoolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- `bssBoolToReal false = 0`. -/
@[simp] theorem bssBoolToReal_false : bssBoolToReal false = 0 := rfl

/-- `bssBoolToReal true = 1`. -/
@[simp] theorem bssBoolToReal_true : bssBoolToReal true = 1 := rfl

/-- `bssRealToBool` is a left inverse to `bssBoolToReal`. -/
@[simp] theorem bssRealToBool_bssBoolToReal (b : Bool) :
    bssRealToBool (bssBoolToReal b) = b := by
  cases b <;> simp [bssRealToBool]

/-- `bssSignToOptBool (cellSign o)` agrees with `o.map bssRealToBool` for all real cells. -/
theorem bssSignToOptBool_cellSign (o : Option ℝ) :
    bssSignToOptBool (cellSign o) = o.map bssRealToBool := by
  rcases o with _ | r
  · simp [bssSignToOptBool]
  · by_cases hn : r < 0
    · have hnp : ¬ 0 < r := by linarith
      rw [cellSign_some_of_neg hn]; simp [bssSignToOptBool, bssRealToBool, hnp]
    · by_cases hp : 0 < r
      · rw [cellSign_some_of_pos hp]; simp [bssSignToOptBool, bssRealToBool, hp]
      · have hz : r = 0 := by linarith
        rw [hz, cellSign_some_zero]; simp [bssSignToOptBool, bssRealToBool]

/-- `bssSignToOptBool` recovers `o : Option Bool` from `o.map bssBoolToReal`. -/
theorem bssSignToOptBool_bssBoolToReal (o : Option Bool) :
    bssSignToOptBool (cellSign (o.map bssBoolToReal)) = o := by
  rcases o with _ | (_ | _) <;> simp [bssSignToOptBool]

/-- `bssSentSignToOptBool` recovers `o : Option Bool` from its `-1`-sentinel encoding. -/
theorem bssSentSignToOptBool_sentinel (o : Option Bool) :
    bssSentSignToOptBool (cellSign (some (o.elim (-1 : ℝ) bssBoolToReal))) = o := by
  rcases o with _ | (_ | _) <;> simp

/-- A populated real cell never has sign `.blank`. -/
theorem bssCellSign_ne_blank_of_some (r : ℝ) : cellSign (some r) ≠ .blank := by
  intro hbl
  by_cases hn : r < 0
  · rw [cellSign_some_of_neg hn] at hbl; cases hbl
  · by_cases hp : 0 < r
    · rw [cellSign_some_of_pos hp] at hbl; cases hbl
    · have hz : r = 0 := by linarith
      rw [hz, cellSign_some_zero] at hbl; cases hbl

/-- `cellSign o = .blank` if and only if `o = none`. -/
theorem bssCellSign_eq_blank_iff (o : Option ℝ) : cellSign o = .blank ↔ o = none := by
  rcases o with _ | r
  · simp
  · simp [bssCellSign_ne_blank_of_some]

/-- Reading the sign of a real input tape matches reading `x.map bssRealToBool`. -/
theorem inputSymbol_map_bssRealToBool {S : Type*} {k' : ℕ} {x : List ℝ}
    (cfg : Cfg k' ℝ S x) :
    bssSignToOptBool (cellSign cfg.inputSymbol) =
      inputAt (x.map bssRealToBool) cfg.inputPos.val := by
  rw [bssSignToOptBool_cellSign, Cfg.inputSymbol_eq_inputAt]
  unfold inputAt
  by_cases h0 : cfg.inputPos.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, List.getElem?_map]

/-- Evaluation semantics of `bssOptBoolToWriteOp`. -/
theorem eval_bssOptBoolToWriteOp {inp : Option ℝ} {work : Fin (posSLPBSSNumTapes k k_c k_p) →
    Option ℝ}
    (w : Option (Option Bool)) :
    evalBSSWriteOp inp work (bssOptBoolToWriteOp (k := k) (k_c := k_c) (k_p := k_p) w) =
      (w.map (Option.map bssBoolToReal), true) := by
  rcases w with _ | (_ | (_ | _)) <;> simp [bssOptBoolToWriteOp]

/-- Evaluation semantics of `bssOptBoolToSentinelOp` when `bssTapeNegOne` holds `-1`. -/
theorem eval_bssOptBoolToSentinelOp {inp : Option ℝ} {work : Fin (posSLPBSSNumTapes k k_c k_p) →
    Option ℝ}
    (hneg : work bssTapeNegOne = some (-1)) (sCur : CellSign) (w : Option (Option Bool)) :
    (evalBSSWriteOp inp work
      (bssOptBoolToSentinelOp (k := k) (k_c := k_c) (k_p := k_p) sCur w)).2 = true ∧
    (evalBSSWriteOp inp work
      (bssOptBoolToSentinelOp (k := k) (k_c := k_c) (k_p := k_p) sCur w)).1 =
      match w with
      | none => if sCur = .blank then some (some (-1)) else none
      | some o => some (some (o.elim (-1 : ℝ) bssBoolToReal)) := by
  rcases w with _ | (_ | (_ | _))
  · by_cases hb : sCur = .blank <;> simp [bssOptBoolToSentinelOp, hb, hneg]
  · simp [bssOptBoolToSentinelOp, hneg]
  · simp [bssOptBoolToSentinelOp]
  · simp [bssOptBoolToSentinelOp]

/-- Evaluation semantics of `bssBoolToWriteOp`. -/
theorem eval_bssBoolToWriteOp {inp : Option ℝ} {work : Fin (posSLPBSSNumTapes k k_c k_p) → Option ℝ}
    (b : Bool) :
    evalBSSWriteOp inp work (bssBoolToWriteOp (k := k) (k_c := k_c) (k_p := k_p) b) =
      (some (some (bssBoolToReal b)), true) := by
  cases b <;> simp [bssBoolToWriteOp]

/-- Evaluation semantics of `bssOptBoolToOutOp`. -/
theorem eval_bssOptBoolToOutOp {inp : Option ℝ} {work : Fin (posSLPBSSNumTapes k k_c k_p) →
    Option ℝ}
    (o : Option Bool) :
    evalBSSWriteOp inp work (bssOptBoolToOutOp (k := k) (k_c := k_c) (k_p := k_p) o) =
      (o.map (fun b ↦ some (bssBoolToReal b)), true) := by
  rcases o with _ | (_ | _) <;> simp

/-- A `MultiTapeTM` appends at most `t` output bits in `t` steps. -/
theorem length_output_runFrom_le {k' : ℕ} {S : Type*} {w : List Bool}
    (M : MultiTapeTM k' Bool S) (c : Cfg k' Bool S w) (t : ℕ) :
    (M.runFrom c t).output.length ≤ c.output.length + t := by
  induction t generalizing c with
  | zero => simp [MultiTapeTM.runFrom]
  | succ t ih =>
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply]
    rcases hq : c.state with _ | q
    · rw [MultiTapeTM.step_of_halt hq]
      exact (ih c).trans (by omega)
    · rw [MultiTapeTM.step_of_state hq]
      have hlen : ((M.tr q c.inputSymbol c.workTapeSymbols).apply c).output.length ≤
          c.output.length + 1 := by
        cases (M.tr q c.inputSymbol c.workTapeSymbols).output <;> simp [Action.apply_output]
      exact (ih _).trans (by omega)

/-- A tape `T : ℤ → Option ℝ` has contiguous non-blank support `[L, R]` containing `pos`. -/
@[expose] def HasContigSupport (T : ℤ → Option ℝ) (pos L R : ℤ) : Prop :=
  L ≤ pos ∧ pos ≤ R ∧ ∀ z : ℤ, T z ≠ none ↔ L ≤ z ∧ z ≤ R

/-- A tape `T` stores word `w : List Bool` with left sentinel `-1` at `off`, bits
`bssBoolToReal w[i]` at `off + 1 + i`, and blanks everywhere else. -/
@[expose] def HoldsWord (T : ℤ → Option ℝ) (off : ℤ) (w : List Bool) : Prop :=
  T off = some (-1) ∧
  (∀ i (hi : i < w.length), T (off + 1 + i) = some (bssBoolToReal w[i])) ∧
  (∀ z : ℤ, z < off ∨ off + w.length < z → T z = none)

/-- Appending bit `b` at `off + 1 + w.length` extends `HoldsWord T off w` to `w ++ [b]`. -/
theorem holdsWord_append {T : ℤ → Option ℝ} {off : ℤ} {w : List Bool}
    (hw : HoldsWord T off w) (b : Bool) :
    HoldsWord (Function.update T (off + 1 + w.length) (some (bssBoolToReal b))) off (w ++ [b]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hw.1
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [Function.update_of_ne (by omega), List.getElem_append_left hlt]; exact hw.2.1 i hlt
    · have hget : (w ++ [b])[w.length] = b := by simp
      rw [Function.update_self, hget]
  · intro z hz
    simp only [List.length_append, List.length_singleton] at hz
    rw [Function.update_of_ne (by omega)]
    exact hw.2.2 z (by omega)

/-- Generic walk-right-to-blank + erase-left-to-blank lemma on a single work tape `tIdx`, writing
`finalWrite` (if `some v`) at `L - 1` on the final step. -/
theorem walk_seekR_eraseL {x : List ℝ} (M : ConstFreeBSSMachine (posSLPBSSNumTapes k k_c k_p)
    (PosSLPBSSMode m State_c State_p k_p))
    (qSeek qErase qDone : PosSLPBSSMode m State_c State_p k_p)
    (tIdx : Fin (posSLPBSSNumTapes k k_c k_p)) (finalWrite : Option ℝ)
    (hSeek : ∀ (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
        (State_c := State_c) (State_p := State_p) x),
      cfg.state = some qSeek →
      M.step cfg =
        { cfg with
          state := if cfg.workTapes tIdx (cfg.workTapePos tIdx) = none then some qErase
                   else some qSeek
          workTapePos := Function.update cfg.workTapePos tIdx
            (cfg.workTapePos tIdx + if cfg.workTapes tIdx (cfg.workTapePos tIdx) = none
              then -1 else 1) })
    (hErase : ∀ (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
        (State_c := State_c) (State_p := State_p) x),
      cfg.state = some qErase →
      M.step cfg =
        if cfg.workTapes tIdx (cfg.workTapePos tIdx) = none then
          { cfg with
            state := some qDone
            workTapes := match finalWrite with
              | none => cfg.workTapes
              | some v => Function.update cfg.workTapes tIdx
                  (Function.update (cfg.workTapes tIdx) (cfg.workTapePos tIdx) (some v)) }
        else
          { cfg with
            state := some qErase
            workTapes := Function.update cfg.workTapes tIdx
              (Function.update (cfg.workTapes tIdx) (cfg.workTapePos tIdx) none)
            workTapePos := Function.update cfg.workTapePos tIdx (cfg.workTapePos tIdx - 1) })
    {cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x}
    {L R : ℤ} (hq : cfg.state = some qSeek)
    (hsup : HasContigSupport (cfg.workTapes tIdx) (cfg.workTapePos tIdx) L R) :
    ∃ d ≤ 2 * (R - L).toNat + 4,
      M.step^[d] cfg =
        { cfg with
          state := some qDone
          workTapes := Function.update cfg.workTapes tIdx
            (match finalWrite with
              | none => fun _ ↦ none
              | some v => Function.update (fun _ ↦ none) (L - 1) (some v))
          workTapePos := Function.update cfg.workTapePos tIdx (L - 1) } := by
  obtain ⟨hLpos, hposR, hsupp⟩ := hsup
  have hwalkR : ∀ (r : ℕ) (c : PosSLPBSSCfg x), c.state = some qSeek →
      c.workTapes tIdx = cfg.workTapes tIdx →
      L ≤ c.workTapePos tIdx → c.workTapePos tIdx + r = R + 1 →
      M.step^[r + 1] c =
        { c with
          state := some qErase
          workTapePos := Function.update c.workTapePos tIdx R } := by
    intro r
    induction r with
    | zero =>
      intro c hc hT _ hpos
      have hp : c.workTapePos tIdx = R + 1 := by omega
      have hnone : c.workTapes tIdx (c.workTapePos tIdx) = none := by
        rw [hT, hp]; by_contra hne; have := (hsupp (R + 1)).mp hne; omega
      rw [Function.iterate_one, hSeek c hc]
      simp only [hnone, ↓reduceIte]
      refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl) (fun j ↦ ?_) rfl
      by_cases hj : j = tIdx <;> simp [hj, hp]
    | succ r ih =>
      intro c hc hT hLc hpos
      have hne : c.workTapes tIdx (c.workTapePos tIdx) ≠ none := by
        rw [hT]; exact (hsupp _).mpr ⟨hLc, by omega⟩
      rw [Function.iterate_succ_apply, hSeek c hc]
      simp only [hne, ↓reduceIte]
      have h1 := ih { c with
          state := some qSeek,
          workTapePos := Function.update c.workTapePos tIdx (c.workTapePos tIdx + 1) }
        rfl hT (by simp; omega) (by simp; omega)
      rw [h1]
      refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ by simp [Function.update_idem]) rfl
  have hmid := hwalkR (R + 1 - cfg.workTapePos tIdx).toNat cfg hq rfl hLpos (by omega)
  have hwalkL : ∀ (r : ℕ) (c : PosSLPBSSCfg x), c.state = some qErase →
      c.workTapePos tIdx = L + r - 1 →
      (∀ z : ℤ, c.workTapes tIdx z ≠ none ↔ L ≤ z ∧ z ≤ L + r - 1) →
      M.step^[r + 1] c =
        { c with
          state := some qDone
          workTapes := Function.update c.workTapes tIdx
            (match finalWrite with
              | none => fun _ ↦ none
              | some v => Function.update (fun _ ↦ none) (L - 1) (some v))
          workTapePos := Function.update c.workTapePos tIdx (L - 1) } := by
    intro r
    induction r with
    | zero =>
      intro c hc hp hsup_c
      have hnone : c.workTapes tIdx (c.workTapePos tIdx) = none := by
        by_contra hne; have := (hsup_c _).mp hne; omega
      have hall : c.workTapes tIdx = fun _ ↦ none := by
        funext z; by_contra hne; have := (hsup_c z).mp hne; omega
      rw [Function.iterate_one, hErase c hc]
      simp only [hnone, ↓reduceIte]
      have hp' : c.workTapePos tIdx = L - 1 := by omega
      cases finalWrite with
      | none =>
        refine posSLPBSSCfg_ext rfl rfl
          (fun i z ↦ by by_cases hi : i = tIdx <;> simp [hi, hall])
          (fun i ↦ by by_cases hi : i = tIdx <;> simp [hi, hp']) rfl
      | some v =>
        refine posSLPBSSCfg_ext rfl rfl (fun i z ↦ ?_) (fun i ↦ ?_) rfl
        · by_cases hi : i = tIdx
          · subst hi; simp [hall, hp']
          · simp [hi]
        · by_cases hi : i = tIdx
          · subst hi; simp [hp']
          · simp [hi]
    | succ r ih =>
      intro c hc hp hsup_c
      have hne : c.workTapes tIdx (c.workTapePos tIdx) ≠ none :=
        (hsup_c _).mpr ⟨by omega, by omega⟩
      rw [Function.iterate_succ_apply, hErase c hc]
      simp only [hne, ↓reduceIte]
      have h1 := ih
        { c with
          state := some qErase
          workTapes := Function.update c.workTapes tIdx
            (Function.update (c.workTapes tIdx) (c.workTapePos tIdx) none)
          workTapePos := Function.update c.workTapePos tIdx (c.workTapePos tIdx - 1) }
        rfl (by simp; omega) (fun z ↦ by
          simp only [Function.update_self]
          by_cases hz : z = c.workTapePos tIdx
          · subst hz; simp; omega
          · rw [Function.update_of_ne hz, hsup_c z]; omega)
      rw [h1]
      refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ by simp [Function.update_idem])
        (fun _ ↦ by simp [Function.update_idem]) rfl
  set r1 := (R + 1 - cfg.workTapePos tIdx).toNat
  set r2 := (R + 1 - L).toNat
  refine ⟨(r1 + 1) + (r2 + 1), by dsimp only [r1, r2]; omega, ?_⟩
  rw [add_comm (r1 + 1), Function.iterate_add_apply, hmid]
  have h2 := hwalkL r2 { cfg with
      state := some qErase,
      workTapePos := Function.update cfg.workTapePos tIdx R } rfl (by simp; omega)
    (fun z ↦ by simpa [show L + (r2 : ℤ) - 1 = R by omega] using hsupp z)
  rw [h2]
  refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl)
    (fun _ ↦ by simp [Function.update_idem]) rfl

/-- Generic rewind-left-to-sentinel lemma on a tape holding `HoldsWord T off w`. -/
theorem walk_rewind_word {x : List ℝ}
    (M : ConstFreeBSSMachine (posSLPBSSNumTapes k k_c k_p) (PosSLPBSSMode m State_c State_p k_p))
    (qRew : PosSLPBSSMode m State_c State_p k_p)
    (tIdx : Fin (posSLPBSSNumTapes k k_c k_p))
    (hStep : ∀ (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
        (State_c := State_c) (State_p := State_p) x),
      cfg.state = some qRew → cellSign (cfg.workTapes tIdx (cfg.workTapePos tIdx)) ≠ .neg →
      M.step cfg =
        { cfg with
          state := some qRew
          workTapePos := Function.update cfg.workTapePos tIdx (cfg.workTapePos tIdx - 1) })
    {cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x}
    {off : ℤ} {w : List Bool} (hq : cfg.state = some qRew)
    (hw : HoldsWord (cfg.workTapes tIdx) off w)
    (hpos : cfg.workTapePos tIdx = off + 1 + w.length) :
    M.step^[w.length + 1] cfg =
      { cfg with
        state := some qRew
        workTapePos := Function.update cfg.workTapePos tIdx off } := by
  have haux : ∀ (r : ℕ) (c : PosSLPBSSCfg x), c.state = some qRew →
      c.workTapes tIdx = cfg.workTapes tIdx →
      c.workTapePos tIdx = off + r → r ≤ w.length + 1 →
      M.step^[r] c =
        { c with
          state := some qRew
          workTapePos := Function.update c.workTapePos tIdx off } := by
    intro r
    induction r with
    | zero =>
      intro c hc _ hp _
      simp only [Nat.cast_zero, add_zero] at hp
      refine posSLPBSSCfg_ext hc rfl (fun _ _ ↦ rfl)
        (fun i ↦ by by_cases hi : i = tIdx <;> simp [hi, hp]) rfl
    | succ r ih =>
      intro c hc hT hp hr
      have hne_neg : cellSign (c.workTapes tIdx (c.workTapePos tIdx)) ≠ .neg := by
        rw [hT, hp]
        rcases Nat.lt_or_eq_of_le (by omega : r ≤ w.length) with hlt | rfl
        · rw [show off + ((r + 1 : ℕ) : ℤ) = off + 1 + r by omega, hw.2.1 r hlt]
          cases w[r] <;> simp
        · rw [hw.2.2 _ (Or.inr (by omega)), cellSign_none]; decide
      rw [Function.iterate_succ_apply, hStep c hc hne_neg]
      have h1 := ih { c with
          state := some qRew,
          workTapePos := Function.update c.workTapePos tIdx (c.workTapePos tIdx - 1) }
        rfl hT (by simp [hp]; omega) (by omega)
      rw [h1]
      refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ by simp [Function.update_idem]) rfl
  exact haux (w.length + 1) cfg hq rfl (by omega) le_rfl

/-- Once `M.step^[a] cfg` has halted, every later iterate `b ≥ a` stays at that configuration. -/
theorem posSLPBSS_step_of_halted {x : List ℝ}
    (M : ConstFreeBSSMachine (posSLPBSSNumTapes k k_c k_p) (PosSLPBSSMode m State_c State_p k_p))
    {cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x}
    {a b : ℕ} (hab : a ≤ b) (hh : (M.step^[a] cfg).Halted) :
    M.step^[b] cfg = M.step^[a] cfg := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply', ih (Nat.le_add_right a r),
      M.step_of_state_none hh]

/-! ### Phase 1: Clock generation (`runClock` + `rewindClock` + `rewindInput`) -/

/-- Phase 1a: `posSLPBSSMachine` faithfully simulates `tm_c` to write the unary clock tape. -/
theorem posSLPBSS_runClock_phase {x : List ℝ} (t_c : ℕ) (T : ℕ)
    (ht : (tm_c.runFrom (tm_c.initCfg (x.map bssRealToBool)) t_c).Halted)
    (hout : (tm_c.runFrom (tm_c.initCfg (x.map bssRealToBool)) t_c).output = List.replicate T true)
    (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x)
    (hq : cfg.state = some (.runClock tm_c.q₀)) (hinp : cfg.inputPos = 1)
    (hclkW : HoldsWord (cfg.workTapes bssTapeClock) 0 []) (hclkP : cfg.workTapePos bssTapeClock = 1)
    (hclkT : ∀ i : Fin k_c, (cfg.workTapes (bssTapeClk i) = fun _ ↦ none) ∧
      cfg.workTapePos (bssTapeClk i) = 0) :
    ∃ d ≤ t_c, ∃ c' : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x,
      (posSLPBSSMachine tm tm_c tm_p).step^[d] cfg = c' ∧
      c'.state = some .rewindClock ∧
      HoldsWord (c'.workTapes bssTapeClock) 0 (List.replicate T true) ∧
      c'.workTapePos bssTapeClock = 1 + T ∧ c'.output = cfg.output ∧
      (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeClock →
        ¬ (8 + k ≤ idx.val ∧ idx.val < 8 + k + k_c) →
        c'.workTapes idx = cfg.workTapes idx ∧ c'.workTapePos idx = cfg.workTapePos idx) := by
  classical
  set w := x.map bssRealToBool
  have hex : ∃ u, (tm_c.runFrom (tm_c.initCfg w) u).Halted := ⟨t_c, ht⟩
  set u := Nat.find hex
  have hu_le : u ≤ t_c := Nat.find_min' hex ht
  have hu_halt : (tm_c.runFrom (tm_c.initCfg w) u).Halted := Nat.find_spec hex
  have hu_out : (tm_c.runFrom (tm_c.initCfg w) u).output = List.replicate T true := by
    rw [← hout, MultiTapeTM.runFrom_eq_of_halt tm_c (tm_c.initCfg w) hu_le hu_halt]
  have hsim : ∀ r ≤ u,
      let tcfg := tm_c.runFrom (tm_c.initCfg w) r
      let bcfg := (posSLPBSSMachine tm tm_c tm_p).step^[r] cfg
      bcfg.state = (match tcfg.state with
        | none => some .rewindClock | some q => some (.runClock q)) ∧
      bcfg.inputPos.val = tcfg.inputPos.val ∧
      HoldsWord (bcfg.workTapes bssTapeClock) 0 tcfg.output ∧
      bcfg.workTapePos bssTapeClock = 1 + tcfg.output.length ∧
      (∀ i : Fin k_c, (∀ z, bcfg.workTapes (bssTapeClk i) z =
        (tcfg.workTapes i z).map bssBoolToReal) ∧
        bcfg.workTapePos (bssTapeClk i) = tcfg.workTapePos i) ∧
      bcfg.output = cfg.output ∧
      (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeClock →
        ¬ (8 + k ≤ idx.val ∧ idx.val < 8 + k + k_c) →
        bcfg.workTapes idx = cfg.workTapes idx ∧ bcfg.workTapePos idx = cfg.workTapePos idx) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simpa [MultiTapeTM.runFrom, MultiTapeNTM.initCfg] using hq,
        by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, hinp],
        by simpa [MultiTapeTM.runFrom, MultiTapeNTM.initCfg] using hclkW,
        by simpa [MultiTapeTM.runFrom, MultiTapeNTM.initCfg] using hclkP,
        fun i ↦ ⟨fun z ↦ by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, (hclkT i).1],
          by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, (hclkT i).2]⟩,
        rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
    | succ r ih =>
      intro hr
      have hr_lt : r < u := by omega
      have hlive : (tm_c.runFrom (tm_c.initCfg w) r).state ≠ none := Nat.find_min hex hr_lt
      rcases hq_r : (tm_c.runFrom (tm_c.initCfg w) r).state with _ | qc
      · exact absurd hq_r hlive
      obtain ⟨hs_r, hinp_r, hcw_r, hcp_r, hct_r, hout_r, hother_r⟩ := ih hr_lt.le
      rw [hq_r] at hs_r
      set tcfg := tm_c.runFrom (tm_c.initCfg w) r
      set bcfg := (posSLPBSSMachine tm tm_c tm_p).step^[r] cfg
      have ht_succ : tm_c.runFrom (tm_c.initCfg w) (r + 1) =
          (tm_c.tr qc tcfg.inputSymbol tcfg.workTapeSymbols).apply tcfg := by
        rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hq_r]
      have hsI : bssSignToOptBool (cellSign bcfg.inputSymbol) = tcfg.inputSymbol := by
        rw [inputSymbol_map_bssRealToBool, hinp_r, ← Cfg.inputSymbol_eq_inputAt]
      have hsW : (fun i : Fin k_c ↦
          bssSignToOptBool (cellSign (bcfg.workTapeSymbols (bssTapeClk i)))) =
          tcfg.workTapeSymbols := by
        funext i
        change bssSignToOptBool
          (cellSign (bcfg.workTapes (bssTapeClk i) (bcfg.workTapePos (bssTapeClk i)))) = _
        rw [(hct_r i).1, (hct_r i).2, bssSignToOptBool_bssBoolToReal]; rfl
      rw [Function.iterate_succ_apply', (posSLPBSSMachine tm tm_c tm_p).step_of_state_some hs_r]
      dsimp only [posSLPBSSMachine]
      rw [hsI, hsW]
      set act := tm_c.tr qc tcfg.inputSymbol tcfg.workTapeSymbols
      have hw_ok : ∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp bcfg.inputSymbol bcfg.workTapeSymbols
            (if idx = bssTapeClock then
              match act.output with | none => (.keep, 0) | some b => (bssBoolToWriteOp b, 1)
            else if h : 8 + k ≤ idx.val ∧ idx.val < 8 + k + k_c then
              let j : Fin k_c := ⟨idx.val - (8 + k), by omega⟩
              (bssOptBoolToWriteOp (act.workTapes j).1, (act.workTapes j).2)
            else (.keep, 0)).1).2 = true := by
        intro idx
        split_ifs
        · cases act.output with | none => simp | some b => rw [eval_bssBoolToWriteOp]
        · rw [eval_bssOptBoolToWriteOp]
        · simp
      have hcond : (∀ idx, _) ∧ (evalBSSWriteOp bcfg.inputSymbol bcfg.workTapeSymbols .keep).2 =
          true := ⟨hw_ok, by simp⟩
      simp only [hcond, implies_true, and_self, ↓reduceIte, ht_succ]
      refine ⟨by rw [Action.apply_state, Action.apply_state], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat, hinp_r]
        exact congrArg (fun n ↦ moveInputPosNat n tcfg.inputPos.val act.inputTape)
          (List.length_map _).symm
      · simp only [Action.apply_workTapes, ↓reduceIte]
        rcases ho : act.output with _ | b
        · simpa [Action.apply_output, ho] using hcw_r
        · simp only [Action.apply_output, ho, Option.toList_some, eval_bssBoolToWriteOp, hcp_r]
          simpa [add_assoc] using holdsWord_append hcw_r b
      · simp only [Action.apply_workTapePos, ↓reduceIte, hcp_r]
        rcases ho : act.output with _ | b <;> simp [Action.apply_output, ho]; omega
      · intro i
        have hneC : bssTapeClk (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeClock := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hrange : 8 + k ≤ (bssTapeClk (k := k) (k_c := k_c) (k_p := k_p) i).val ∧
            (bssTapeClk (k := k) (k_c := k_c) (k_p := k_p) i).val < 8 + k + k_c := by
              simp
        have hj : (⟨(bssTapeClk (k := k) (k_c := k_c) (k_p := k_p) i).val - (8 + k), by omega⟩ :
            Fin k_c) = i := Fin.ext (by simp)
        refine ⟨fun z ↦ ?_, ?_⟩
        · simp only [hneC, ↓reduceIte, hrange, and_self, ↓reduceDIte, hj,
            eval_bssOptBoolToWriteOp, Action.apply_workTapes_eq_ite]
          rw [(hct_r i).2]
          rcases (act.workTapes i).1 with _ | s
          · simp [(hct_r i).1 z]
          · by_cases hz : z = tcfg.workTapePos i <;> simp [hz, (hct_r i).1 z]
        · simp only [Action.apply_workTapePos, hneC, ↓reduceIte, hrange, and_self, ↓reduceDIte,
            hj, (hct_r i).2]
      · simp [Action.apply_output, hout_r]
      · intro idx hne1 hne2
        simp only [Action.apply_workTapes, Action.apply_workTapePos, hne1, ↓reduceIte, hne2,
          ↓reduceDIte, evalBSSWriteOp_keep, SignType.coe_zero, add_zero]
        exact hother_r idx hne1 hne2
  obtain ⟨hs, _, hcw, hcp, _, hout_c, hother⟩ := hsim u le_rfl
  rw [hu_halt] at hs
  rw [hu_out] at hcw hcp
  exact ⟨u, hu_le, (posSLPBSSMachine tm tm_c tm_p).step^[u] cfg, rfl, hs, hcw, by simpa using hcp,
    hout_c, hother⟩

/-- Phase 1b: `posSLPBSSMachine` rewinds both the clock tape and the input head to position 1. -/
theorem posSLPBSS_rewindClockAndInput_phase {x : List ℝ} {T : ℕ}
    (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x)
    (hq : cfg.state = some .rewindClock)
    (hclkW : HoldsWord (cfg.workTapes bssTapeClock) 0 (List.replicate T true))
    (hclkP : cfg.workTapePos bssTapeClock = 1 + T) :
    ∃ d ≤ T + x.length + 5,
      (posSLPBSSMachine tm tm_c tm_p).step^[d] cfg =
        { cfg with
          state := some (.runTM tm.initial)
          inputPos := 1
          workTapePos := Function.update cfg.workTapePos bssTapeClock 1 } := by
  have hrew : (posSLPBSSMachine tm tm_c tm_p).step^[T + 1] cfg =
      { cfg with
        state := some .rewindClock,
        workTapePos := Function.update cfg.workTapePos bssTapeClock 0 } := by
    have h := walk_rewind_word (posSLPBSSMachine tm tm_c tm_p) .rewindClock bssTapeClock
      (fun c hc hne ↦ by
        rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
        dsimp only [posSLPBSSMachine]
        simp only [apply_ite Prod.fst, ite_self, evalBSSWriteOp_keep, implies_true, and_self,
          ↓reduceIte, bssCfg_workTapeSymbols]
        apply posSLPBSSCfg_ext
        · simp [hne]
        · simp
        · intro i z; by_cases hi : i = bssTapeClock <;> simp [hi]
        · intro i; by_cases hi : i = bssTapeClock
          · subst hi; simp [hne]; ring
          · simp [hi]
        · simp)
      hq hclkW (by simpa using hclkP)
    simpa using h
  set c1 : PosSLPBSSCfg x := { cfg with
    state := some .rewindClock,
    workTapePos := Function.update cfg.workTapePos bssTapeClock 0 }
  have hc1_step : (posSLPBSSMachine tm tm_c tm_p).step c1 =
      { cfg with
        state := some .rewindInput0,
        workTapePos := Function.update cfg.workTapePos bssTapeClock 1 } := by
    rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some (q := .rewindClock) rfl]
    dsimp only [posSLPBSSMachine]
    have hneg : cellSign (c1.workTapeSymbols bssTapeClock) = .neg := by
      simp [c1, bssCfg_workTapeSymbols, hclkW.1]
    simp only [apply_ite Prod.fst, ite_self, evalBSSWriteOp_keep, implies_true, and_self,
      ↓reduceIte, hneg]
    apply posSLPBSSCfg_ext
    · rfl
    · simp [c1]
    · intro i z; by_cases hi : i = bssTapeClock <;> simp [c1, hi]
    · intro i; by_cases hi : i = bssTapeClock
      · subst hi; simp [c1]
      · simp [c1, hi]
    · simp [c1]
  set c2 : PosSLPBSSCfg x := { cfg with
    state := some .rewindInput0,
    workTapePos := Function.update cfg.workTapePos bssTapeClock 1 }
  have hc2_step : (posSLPBSSMachine tm tm_c tm_p).step c2 =
      { c2 with state := some .rewindInput, inputPos := moveInputPos cfg.inputPos (-1) } := by
    rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some (q := .rewindInput0) rfl]
    dsimp only [posSLPBSSMachine]
    have hok : (∀ _ : Fin (posSLPBSSNumTapes k k_c k_p),
      (evalBSSWriteOp c2.inputSymbol c2.workTapeSymbols
        .keep).2 = true) ∧ (evalBSSWriteOp c2.inputSymbol c2.workTapeSymbols .keep).2 = true :=
      ⟨fun _ ↦ by simp, by simp⟩
    simp only [hok, implies_true, and_self, ↓reduceIte]
    refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ by simp [c2]) (fun _ ↦ by simp [c2]) (by simp [c2])
  have hwalkI : ∀ (p : ℕ) (c : PosSLPBSSCfg x), c.state = some .rewindInput →
      c.inputPos.val = p → p ≤ x.length →
      (posSLPBSSMachine tm tm_c tm_p).step^[p + 1] c =
        { c with state := some (.runTM tm.initial), inputPos := 1 } := by
    intro p
    induction p with
    | zero =>
      intro c hc hp _
      have hbl : cellSign c.inputSymbol = .blank := by
        rw [Cfg.inputSymbol_eq_inputAt, hp, inputAt]; simp
      rw [Function.iterate_one, (posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
      dsimp only [posSLPBSSMachine]
      have hok : (∀ _ : Fin (posSLPBSSNumTapes k k_c k_p),
        (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
          .keep).2 = true) ∧ (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
        ⟨fun _ ↦ by simp, by simp⟩
      simp only [hok, implies_true, and_self, ↓reduceIte]
      simp only [hbl, ↓reduceIte]
      apply posSLPBSSCfg_ext
      · rfl
      · exact Fin.ext (by simp [val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hp])
      · intro _ _; simp
      · intro _; simp
      · simp
    | succ p ih =>
      intro c hc hp hple
      have hne : cellSign c.inputSymbol ≠ .blank := by
        rw [ne_eq, bssCellSign_eq_blank_iff, Cfg.inputSymbol_eq_inputAt, inputAt]
        simp [hp, List.getElem?_eq_getElem (by omega : p < x.length)]
      have hstep_c : (posSLPBSSMachine tm tm_c tm_p).step c =
          { c with state := some .rewindInput, inputPos := moveInputPos c.inputPos (-1) } := by
        rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
        dsimp only [posSLPBSSMachine]
        have hok : (∀ _ : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
            .keep).2 = true) ∧ (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
          ⟨fun _ ↦ by simp, by simp⟩
        simp only [hok, implies_true, and_self, ↓reduceIte]
        simp only [hne, ↓reduceIte]
        refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ by simp) (fun _ ↦ by simp) (by simp)
      rw [Function.iterate_succ_apply, hstep_c]
      have hp' : (moveInputPos c.inputPos (-1)).val = p := by
        simp only [val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hp,
          SignType.coe_neg_one]
        omega
      have h1 := ih { c with state := some .rewindInput, inputPos := moveInputPos c.inputPos (-1) }
        rfl hp' (by omega)
      exact h1
  set pos0 := (moveInputPos cfg.inputPos (-1)).val
  have hpos0_le : pos0 ≤ x.length := by
    have := cfg.inputPos.isLt
    simp only [pos0, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat,
      SignType.coe_neg_one]; omega
  refine ⟨(T + 1) + 1 + 1 + (pos0 + 1), by omega, ?_⟩
  rw [show (T + 1) + 1 + 1 + (pos0 + 1) = (pos0 + 1) + (1 + (1 + (T + 1))) by omega,
    Function.iterate_add_apply _ (pos0 + 1), Function.iterate_add_apply _ 1,
    Function.iterate_add_apply _ 1,
    hrew, Function.iterate_one, hc1_step, hc2_step,
    hwalkI pos0 _ rfl rfl hpos0_le]

/-! ### Phase 2: Parsing (`runParse` + `parseHalt`) -/

/-- Marking newly visited blank parser cells with `-1` restores `HasContigSupport`. -/
theorem posSLPBSS_markBlankPrs_expand {x : List ℝ} {w : List Bool} {pOff : Fin k_p → ℤ} {r : ℕ}
    (tcfg' : Cfg k_p Bool State_p w)
    (b1 b2 : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x)
    (hstep : b2 = { b1 with
      state := b2.state
      workTapes := fun idx ↦
        if 8 + k + k_c ≤ idx.val then
          if cellSign (b1.workTapeSymbols idx) = .blank then
            Function.update (b1.workTapes idx) (b1.workTapePos idx) (some (-1))
          else b1.workTapes idx
        else b1.workTapes idx })
    (hp1 : ∀ i : Fin k_p, ∃ L R : ℤ,
      L ≤ b1.workTapePos (bssTapePrs i) + 1 ∧ b1.workTapePos (bssTapePrs i) ≤ R + 1 ∧
      (∀ z : ℤ, b1.workTapes (bssTapePrs i) z ≠ none ↔ L ≤ z ∧ z ≤ R) ∧
      R - L ≤ 2 * r ∧
      b1.workTapePos (bssTapePrs i) = pOff i + tcfg'.workTapePos i ∧
      (∀ z : ℤ, L ≤ z → z ≤ R →
        b1.workTapes (bssTapePrs i) z =
          some ((tcfg'.workTapes i (z - pOff i)).elim (-1 : ℝ) bssBoolToReal)) ∧
      (∀ z : ℤ, z < L ∨ R < z → tcfg'.workTapes i (z - pOff i) = none)) :
    (∀ i : Fin k_p, ∃ L R : ℤ,
      HasContigSupport (b2.workTapes (bssTapePrs i)) (b2.workTapePos (bssTapePrs i)) L R ∧
      R - L ≤ 2 * (r + 1) ∧
      b2.workTapePos (bssTapePrs i) = pOff i + tcfg'.workTapePos i ∧
      (∀ z : ℤ, L ≤ z → z ≤ R →
        b2.workTapes (bssTapePrs i) z =
          some ((tcfg'.workTapes i (z - pOff i)).elim (-1 : ℝ) bssBoolToReal)) ∧
      (∀ z : ℤ, z < L ∨ R < z → tcfg'.workTapes i (z - pOff i) = none)) := by
  intro i
  obtain ⟨L, R, hLp1, hpR1, hsupp, hRL, hpos_i, hin_i, hout_i⟩ := hp1 i
  have hb2_pos : b2.workTapePos (bssTapePrs i) = b1.workTapePos (bssTapePrs i) := by rw [hstep]
  have hb2_tape : b2.workTapes (bssTapePrs i) =
      if cellSign (b1.workTapeSymbols (bssTapePrs i)) = .blank then
        Function.update (b1.workTapes (bssTapePrs i)) (b1.workTapePos (bssTapePrs i)) (some (-1))
      else b1.workTapes (bssTapePrs i) := by rw [hstep]; simp
  by_cases hbl : cellSign (b1.workTapeSymbols (bssTapePrs i)) = .blank
  · have hnone : b1.workTapes (bssTapePrs i) (b1.workTapePos (bssTapePrs i)) = none :=
      (bssCellSign_eq_blank_iff _).mp hbl
    have hout_pos : b1.workTapePos (bssTapePrs i) < L ∨ R < b1.workTapePos (bssTapePrs i) := by
      by_contra hnot; exact (hsupp _).mpr ⟨by omega, by omega⟩ hnone
    let L' := min L (b1.workTapePos (bssTapePrs i))
    let R' := max R (b1.workTapePos (bssTapePrs i))
    refine ⟨L', R', ⟨?_, ?_, ?_⟩, ?_, by rw [hb2_pos, hpos_i], ?_, ?_⟩
    · rw [hb2_pos]; exact min_le_right _ _
    · rw [hb2_pos]; exact le_max_right _ _
    · intro z
      rw [hb2_tape]; simp only [hbl, ↓reduceIte]
      by_cases hz : z = b1.workTapePos (bssTapePrs i)
      · subst hz; simp [L', R']
      · rw [Function.update_of_ne hz, hsupp z]; simp only [L', R']; omega
    · simp only [L', R']; omega
    · intro z hLz hzR
      rw [hb2_tape]; simp only [hbl, ↓reduceIte]
      by_cases hz : z = b1.workTapePos (bssTapePrs i)
      · subst hz; rw [Function.update_self, hout_i _ hout_pos]; rfl
      · rw [Function.update_of_ne hz]
        exact hin_i z (by simp only [L', R'] at hLz hzR; omega)
          (by simp only [L', R'] at hLz hzR; omega)
    · intro z hz
      exact hout_i z (by simp only [L', R'] at hz; omega)
  · have hne : b1.workTapes (bssTapePrs i) (b1.workTapePos (bssTapePrs i)) ≠ none :=
      mt (bssCellSign_eq_blank_iff _).mpr hbl
    have hin_pos : L ≤ b1.workTapePos (bssTapePrs i) ∧ b1.workTapePos (bssTapePrs i) ≤ R :=
      (hsupp _).mp hne
    refine ⟨L, R, ⟨by rw [hb2_pos]; exact hin_pos.1, by rw [hb2_pos]; exact hin_pos.2, ?_⟩,
      by omega, by rw [hb2_pos, hpos_i], ?_, hout_i⟩
    · intro z; rw [hb2_tape]; simp only [hbl, ↓reduceIte]; exact hsupp z
    · intro z hLz hzR; rw [hb2_tape]; simp only [hbl, ↓reduceIte]; exact hin_i z hLz hzR


end MasterSim

end PaperLib.Computability
