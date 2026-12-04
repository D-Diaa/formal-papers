/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

/-!
# Concrete Unit-Cost Bounded-Word Random Access Machine

This module defines a self-contained unit-cost bounded-word Random Access Machine (Word RAM) over
natural-number registers and memory cells, verified under standard Lean axioms. Every register
write, stored memory value, indirect memory address, and jump target is guarded by an explicit
word-size bound `wordBound : ℕ`, while shift widths are bounded by `max 1 (Nat.clog 2 wordBound)`
and arithmetic traps on underflow or division/modulo by zero.

## Main definitions

* `PaperLib.Computability.WordRAM.Instr`: 18-instruction bounded-word RAM instruction set.
* `PaperLib.Computability.WordRAM.Program`: program pairing register count `numRegs` with `code`.
* `PaperLib.Computability.WordRAM.State`: instantaneous configuration `(pc, regs, mem)`.
* `PaperLib.Computability.WordRAM.initState`: initial state loading `input` at memory `0..`.
* `PaperLib.Computability.WordRAM.Program.IsHalted`: halting predicate at `Instr.halt`.
* `PaperLib.Computability.WordRAM.putReg`, `PaperLib.Computability.WordRAM.step?`,
  `PaperLib.Computability.WordRAM.runSteps`: guarded single-step and multi-step execution.
* `PaperLib.Computability.WordRAM.Program.OutputsWithin`: input-bounded halting output predicate.
* `PaperLib.Computability.WordRAM.stepReadAddr?`,
  `PaperLib.Computability.WordRAM.readAddresses`: indirect memory cell-probe read tracking.

## Main results

* `PaperLib.Computability.WordRAM.runSteps_mono_of_isHalted`: halting persists under larger step
  budgets.
* `PaperLib.Computability.WordRAM.step?_mono_wordBound`,
  `PaperLib.Computability.WordRAM.runSteps_mono_wordBound`: execution monotonicity in `wordBound`.
* `PaperLib.Computability.WordRAM.Program.OutputsWithin.mono_steps`,
  `PaperLib.Computability.WordRAM.Program.OutputsWithin.mono_wordBound`: step and word-bound
  monotonicity for `OutputsWithin`.
* `PaperLib.Computability.WordRAM.card_readAddresses_le`: at most `t` memory cells are read in
  `t` steps.
* `PaperLib.Computability.WordRAM.runSteps_congr_of_eq_on_readAddresses`: cell-probe execution
  invariance outside `readAddresses`.

## References

* D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*, 3rd ed.,
  Addison-Wesley, 1997, ISBN 0-201-89683-4.
* S. A. Cook and R. A. Reckhow, "Time bounded random access machines", *J. Comput. System Sci.*
  7(4):354-375, 1973.
* A. C.-C. Yao, "Should tables be sorted?", *J. Assoc. Comput. Mach.* 28(3):615-628, 1981,
  doi:10.1145/322261.322274.
* G. S. Boolos, J. P. Burgess, and R. C. Jeffrey, *Computability and Logic*, Cambridge University
  Press, 2002, doi:10.1017/cbo9781139164931.
-/

public section

namespace PaperLib.Computability.WordRAM

/-- Instruction set of the unit-cost bounded-word random access machine. -/
inductive Instr : Type where
  /-- Load immediate constant `val` into register `dst`. -/
  | loadConst (dst val : ℕ)
  /-- Copy register `src` into register `dst`. -/
  | move (dst src : ℕ)
  /-- Guarded addition `regs r1 + regs r2` into register `dst`. -/
  | add (dst r1 r2 : ℕ)
  /-- Guarded subtraction `regs r1 - regs r2` (`regs r2 ≤ regs r1`) into register `dst`. -/
  | sub (dst r1 r2 : ℕ)
  /-- Guarded multiplication `regs r1 * regs r2` into register `dst`. -/
  | mul (dst r1 r2 : ℕ)
  /-- Guarded quotient `regs r1 / regs r2` (`0 < regs r2`) into register `dst`. -/
  | div (dst r1 r2 : ℕ)
  /-- Guarded remainder `regs r1 % regs r2` (`0 < regs r2`) into register `dst`. -/
  | mod (dst r1 r2 : ℕ)
  /-- Bitwise AND `regs r1 &&& regs r2` into register `dst`. -/
  | bitAnd (dst r1 r2 : ℕ)
  /-- Bitwise OR `regs r1 ||| regs r2` into register `dst`. -/
  | bitOr (dst r1 r2 : ℕ)
  /-- Bitwise XOR `regs r1 ^^^ regs r2` into register `dst`. -/
  | bitXor (dst r1 r2 : ℕ)
  /-- Guarded left shift `regs r1 <<< regs r2` into register `dst`. -/
  | shl (dst r1 r2 : ℕ)
  /-- Guarded right shift `regs r1 >>> regs r2` into register `dst`. -/
  | shr (dst r1 r2 : ℕ)
  /-- Indirect load `mem (regs addrReg)` into register `dst`. -/
  | loadInd (dst addrReg : ℕ)
  /-- Indirect store `regs valReg` into `mem (regs addrReg)`. -/
  | storeInd (addrReg valReg : ℕ)
  /-- Unconditional jump `pc := target`. -/
  | jump (target : ℕ)
  /-- Conditional jump `pc := target` when `regs condReg = 0`. -/
  | jumpIfZero (condReg target : ℕ)
  /-- Conditional jump `pc := target` when `regs r1 < regs r2`. -/
  | jumpIfLt (r1 r2 target : ℕ)
  /-- Explicit halting instruction. -/
  | halt
  deriving DecidableEq, Repr

/-- Bounded-word RAM program with register count `numRegs` and instruction list `code`. -/
@[ext] structure Program : Type where
  /-- Number of general-purpose registers `0, ..., numRegs - 1`. -/
  numRegs : ℕ
  /-- Zero-indexed list of machine instructions. -/
  code : List Instr
  deriving DecidableEq, Repr

/-- Instantaneous configuration of a Word-RAM execution. -/
@[ext] structure State : Type where
  /-- Zero-indexed program counter into `Program.code`. -/
  pc : ℕ
  /-- Register file mapping each register index to its word value. -/
  regs : ℕ → ℕ
  /-- Memory array mapping each address to its word value. -/
  mem : ℕ → ℕ

/-- Initial machine state for `input`: `pc = 0`, zeroed registers, and `input` at `0..`. -/
@[expose] def initState (input : List ℕ) : State :=
  ⟨0, fun _ ↦ 0, fun addr ↦ (input[addr]?).getD 0⟩

/-- The initial program counter of `initState input` is `0`. -/
@[simp, grind =] theorem initState_pc (input : List ℕ) : (initState input).pc = 0 := rfl

/-- Every register of `initState input` is initialized to `0`. -/
@[simp, grind =] theorem initState_regs (input : List ℕ) (r : ℕ) : (initState input).regs r = 0 :=
  rfl

/-- Memory lookup at `addr` in `initState input` defaults to `0` out of bounds. -/
@[simp, grind =] theorem initState_mem (input : List ℕ) (addr : ℕ) :
    (initState input).mem addr = (input[addr]?).getD 0 := rfl

/-- Within `input.length`, `(initState input).mem addr` equals `input[addr]`. -/
theorem initState_mem_of_lt {input : List ℕ} {addr : ℕ} (h : addr < input.length) :
    (initState input).mem addr = input[addr] := by
  simp [List.getElem?_eq_getElem h]

/-- At or beyond `input.length`, `(initState input).mem addr` vanishes. -/
theorem initState_mem_of_le {input : List ℕ} {addr : ℕ} (h : input.length ≤ addr) :
    (initState input).mem addr = 0 := by
  simp [List.getElem?_eq_none h]

/-- `P.IsHalted st` holds precisely when `st.pc` points to `Instr.halt` in `P.code`. -/
@[expose] def Program.IsHalted (P : Program) (st : State) : Prop :=
  P.code[st.pc]? = some .halt

/-- Characterization of `Program.IsHalted`. -/
@[simp, grind =] theorem Program.isHalted_iff {P : Program} {st : State} :
    P.IsHalted st ↔ P.code[st.pc]? = some .halt := Iff.rfl

/-- Decidability of `Program.IsHalted`. -/
instance Program.instDecidableIsHalted (P : Program) (st : State) : Decidable (P.IsHalted st) :=
  inferInstanceAs (Decidable (P.code[st.pc]? = some .halt))

/-- Guarded register write advancing `pc` by `1` when `dst < numRegs` and `val < wordBound`. -/
@[expose] def putReg (wordBound numRegs : ℕ) (st : State) (dst val : ℕ) : Option State :=
  if dst < numRegs ∧ val < wordBound then
    some { st with pc := st.pc + 1, regs := Function.update st.regs dst val }
  else
    none

/-- Guarded single-step transition of `P` under word bound `wordBound`, trapping out-of-range
registers, word overflow `≥ wordBound`, unsigned subtraction underflow, division/modulo by zero,
shift width `≥ max 1 (Nat.clog 2 wordBound)`, and out-of-bound indirect addresses or jump targets.
-/
@[expose] def step? (wordBound : ℕ) (P : Program) (st : State) : Option State :=
  let R := P.numRegs
  let r := st.regs
  match P.code[st.pc]? with
  | none => none
  | some instr =>
    match instr with
    | .loadConst d val => putReg wordBound R st d val
    | .move d src => if src < R then putReg wordBound R st d (r src) else none
    | .add d r1 r2 => if r1 < R ∧ r2 < R then putReg wordBound R st d (r r1 + r r2) else none
    | .sub d r1 r2 =>
      if r1 < R ∧ r2 < R ∧ r r2 ≤ r r1 then putReg wordBound R st d (r r1 - r r2) else none
    | .mul d r1 r2 => if r1 < R ∧ r2 < R then putReg wordBound R st d (r r1 * r r2) else none
    | .div d r1 r2 =>
      if r1 < R ∧ r2 < R ∧ 0 < r r2 then putReg wordBound R st d (r r1 / r r2) else none
    | .mod d r1 r2 =>
      if r1 < R ∧ r2 < R ∧ 0 < r r2 then putReg wordBound R st d (r r1 % r r2) else none
    | .bitAnd d r1 r2 =>
      if r1 < R ∧ r2 < R then putReg wordBound R st d (r r1 &&& r r2) else none
    | .bitOr d r1 r2 =>
      if r1 < R ∧ r2 < R then putReg wordBound R st d (r r1 ||| r r2) else none
    | .bitXor d r1 r2 =>
      if r1 < R ∧ r2 < R then putReg wordBound R st d (r r1 ^^^ r r2) else none
    | .shl d r1 r2 =>
      if r1 < R ∧ r2 < R ∧ r r2 < max 1 (Nat.clog 2 wordBound) then
        putReg wordBound R st d (r r1 <<< r r2)
      else
        none
    | .shr d r1 r2 =>
      if r1 < R ∧ r2 < R ∧ r r2 < max 1 (Nat.clog 2 wordBound) then
        putReg wordBound R st d (r r1 >>> r r2)
      else
        none
    | .loadInd d a =>
      if a < R ∧ r a < wordBound then putReg wordBound R st d (st.mem (r a)) else none
    | .storeInd a v =>
      if a < R ∧ v < R ∧ r a < wordBound ∧ r v < wordBound then
        some { st with pc := st.pc + 1, mem := Function.update st.mem (r a) (r v) }
      else
        none
    | .jump tgt => if tgt < wordBound then some { st with pc := tgt } else none
    | .jumpIfZero c tgt =>
      if c < R then
        if r c = 0 then (if tgt < wordBound then some { st with pc := tgt } else none)
        else some { st with pc := st.pc + 1 }
      else
        none
    | .jumpIfLt r1 r2 tgt =>
      if r1 < R ∧ r2 < R then
        if r r1 < r r2 then (if tgt < wordBound then some { st with pc := tgt } else none)
        else some { st with pc := st.pc + 1 }
      else
        none
    | .halt => some st

/-- Execute up to `t` steps of `P` under `wordBound`, stopping immediately once `P.IsHalted`. -/
@[expose] def runSteps (wordBound : ℕ) (P : Program) : ℕ → State → Option State
  | 0, st => some st
  | t + 1, st =>
    if P.IsHalted st then some st else (step? wordBound P st).bind (runSteps wordBound P t)

/-- Zero-step execution returns the starting state. -/
@[simp, grind =] theorem runSteps_zero (wordBound : ℕ) (P : Program) (st : State) :
    runSteps wordBound P 0 st = some st := rfl

/-- One-step unfolding equation for `runSteps`. -/
theorem runSteps_succ (wordBound : ℕ) (P : Program) (t : ℕ) (st : State) :
    runSteps wordBound P (t + 1) st =
      if P.IsHalted st then some st else (step? wordBound P st).bind (runSteps wordBound P t) :=
  rfl

/-- Any halted state is a fixed point of `runSteps` for every step budget `t`. -/
theorem runSteps_of_isHalted {wordBound : ℕ} {P : Program} {st : State} (h : P.IsHalted st)
    (t : ℕ) : runSteps wordBound P t st = some st := by
  cases t with
  | zero => rfl
  | succ t => rw [runSteps_succ]; split_ifs; rfl

/-- Unfolding `runSteps (t + 1)` from a non-halted state. -/
theorem runSteps_succ_of_not_isHalted {wordBound : ℕ} {P : Program} {st : State}
    (h : ¬ P.IsHalted st) (t : ℕ) :
    runSteps wordBound P (t + 1) st = (step? wordBound P st).bind (runSteps wordBound P t) := by
  rw [runSteps_succ]; split_ifs; rfl

/-- Reaching a halted state within `t₁` steps implies reaching it within any `t₂ ≥ t₁` steps. -/
theorem runSteps_mono_of_isHalted {wordBound : ℕ} {P : Program} {t₁ t₂ : ℕ} {st st' : State}
    (ht : t₁ ≤ t₂) (hrun : runSteps wordBound P t₁ st = some st') (hhalt : P.IsHalted st') :
    runSteps wordBound P t₂ st = some st' := by
  induction t₁ generalizing st t₂ with
  | zero =>
    injection hrun with hEq
    subst hEq
    exact runSteps_of_isHalted hhalt t₂
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      by_cases hs : P.IsHalted st
      · rw [runSteps_of_isHalted hs] at hrun
        injection hrun with hEq
        subst hEq
        exact runSteps_of_isHalted hs (t₂ + 1)
      · rw [runSteps_succ_of_not_isHalted hs, Option.bind_eq_some_iff] at hrun
        obtain ⟨st₁, hstep, hrun₁⟩ := hrun
        rw [runSteps_succ_of_not_isHalted hs, hstep]
        exact ih (by omega) hrun₁

private theorem putReg_mono_wordBound {W₁ W₂ R : ℕ} {st st' : State} {d val : ℕ} (hW : W₁ ≤ W₂)
    (h : putReg W₁ R st d val = some st') : putReg W₂ R st d val = some st' := by
  simp only [putReg] at h ⊢
  split_ifs at h ⊢ <;> first | exact h | omega

/-- Increasing `wordBound` preserves every non-trapping single-step transition `step?`. -/
theorem step?_mono_wordBound {W₁ W₂ : ℕ} {P : Program} {st st' : State} (hW : W₁ ≤ W₂)
    (hstep : step? W₁ P st = some st') : step? W₂ P st = some st' := by
  have hclog : max 1 (Nat.clog 2 W₁) ≤ max 1 (Nat.clog 2 W₂) :=
    max_le_max_left 1 (Nat.clog_mono_right 2 hW)
  cases hcode : P.code[st.pc]? with
  | none => simp [step?, hcode] at hstep
  | some instr =>
    cases instr with
    | loadConst _ _ =>
      simp only [step?, hcode] at hstep ⊢
      exact putReg_mono_wordBound hW hstep
    | halt =>
      simp only [step?, hcode] at hstep ⊢
      exact hstep
    | storeInd _ _ | jump _ | jumpIfZero _ _ | jumpIfLt _ _ _ =>
      simp only [step?, hcode] at hstep ⊢
      split_ifs at hstep ⊢ <;> first | exact hstep | omega
    | _ =>
      simp only [step?, hcode] at hstep ⊢
      split_ifs at hstep ⊢ <;> first | exact putReg_mono_wordBound hW hstep | omega

/-- Increasing `wordBound` preserves every multi-step execution `runSteps`. -/
theorem runSteps_mono_wordBound {W₁ W₂ : ℕ} {P : Program} {t : ℕ} {st st' : State} (hW : W₁ ≤ W₂)
    (hrun : runSteps W₁ P t st = some st') : runSteps W₂ P t st = some st' := by
  induction t generalizing st with
  | zero => exact hrun
  | succ t ih =>
    by_cases hs : P.IsHalted st
    · rw [runSteps_of_isHalted hs] at hrun ⊢
      exact hrun
    · rw [runSteps_succ_of_not_isHalted hs, Option.bind_eq_some_iff] at hrun
      obtain ⟨st₁, hstep, hrun₁⟩ := hrun
      rw [runSteps_succ_of_not_isHalted hs, step?_mono_wordBound hW hstep]
      exact ih hrun₁

/-- `P.OutputsWithin wordBound input maxSteps outMem` asserts input words `< wordBound`,
`input.length ≤ wordBound`, and halting within `maxSteps` steps with final memory `outMem`. -/
@[expose] def Program.OutputsWithin (P : Program) (wordBound : ℕ) (input : List ℕ) (maxSteps : ℕ)
    (outMem : ℕ → ℕ) : Prop :=
  (∀ x ∈ input, x < wordBound) ∧ input.length ≤ wordBound ∧
    ∃ st, runSteps wordBound P maxSteps (initState input) = some st ∧
      P.IsHalted st ∧ st.mem = outMem

/-- Equivalence unfolding `Program.OutputsWithin`. -/
@[grind =] theorem Program.outputsWithin_iff {P : Program} {wordBound : ℕ} {input : List ℕ}
    {maxSteps : ℕ} {outMem : ℕ → ℕ} :
    P.OutputsWithin wordBound input maxSteps outMem ↔
      (∀ x ∈ input, x < wordBound) ∧ input.length ≤ wordBound ∧
        ∃ st, runSteps wordBound P maxSteps (initState input) = some st ∧
          P.IsHalted st ∧ st.mem = outMem := Iff.rfl

/-- Increasing the step budget preserves `Program.OutputsWithin`. -/
theorem Program.OutputsWithin.mono_steps {P : Program} {wordBound : ℕ} {input : List ℕ}
    {t₁ t₂ : ℕ} {outMem : ℕ → ℕ} (ht : t₁ ≤ t₂)
    (h : P.OutputsWithin wordBound input t₁ outMem) :
    P.OutputsWithin wordBound input t₂ outMem :=
  let ⟨hw, hlen, st, hrun, hhalt, hmem⟩ := h
  ⟨hw, hlen, st, runSteps_mono_of_isHalted ht hrun hhalt, hhalt, hmem⟩

/-- Increasing the word bound preserves `Program.OutputsWithin`. -/
theorem Program.OutputsWithin.mono_wordBound {P : Program} {W₁ W₂ : ℕ} {input : List ℕ}
    {t : ℕ} {outMem : ℕ → ℕ} (hW : W₁ ≤ W₂) (h : P.OutputsWithin W₁ input t outMem) :
    P.OutputsWithin W₂ input t outMem :=
  let ⟨hw, hlen, st, hrun, hhalt, hmem⟩ := h
  ⟨fun x hx ↦ (hw x hx).trans_le hW, hlen.trans hW, st, runSteps_mono_wordBound hW hrun, hhalt,
    hmem⟩

/-- Indirect memory address probed by `st` in one step if `P.code[st.pc]?` is `Instr.loadInd`. -/
@[expose] def stepReadAddr? (P : Program) (st : State) : Option ℕ :=
  match P.code[st.pc]? with
  | some (.loadInd _ addrReg) => some (st.regs addrReg)
  | _ => none

/-- Finite set of indirect memory addresses probed before halting during up to `t` steps of `P`. -/
@[expose] def readAddresses (W : ℕ) (P : Program) : ℕ → State → Finset ℕ
  | 0, _ => ∅
  | t + 1, st =>
    if P.IsHalted st then ∅
    else (match stepReadAddr? P st with | some addr => {addr} | none => ∅) ∪
      match step? W P st with | some st' => readAddresses W P t st' | none => ∅

/-- Zero execution steps probe no memory addresses. -/
@[simp] theorem readAddresses_zero (W : ℕ) (P : Program) (st : State) :
    readAddresses W P 0 st = ∅ := rfl

/-- At most `t` distinct indirect memory addresses can be probed during `t` execution steps. -/
theorem card_readAddresses_le (W : ℕ) (P : Program) (t : ℕ) (st : State) :
    (readAddresses W P t st).card ≤ t := by
  induction t generalizing st with
  | zero => simp
  | succ t ih =>
    rw [readAddresses]
    split_ifs
    · simp
    · refine (Finset.card_union_le _ _).trans ?_
      have h₁ :
          (match stepReadAddr? P st with | some addr => {addr} | none => (∅ : Finset ℕ)).card
            ≤ 1 := by
        cases stepReadAddr? P st <;> simp
      have h₂ :
          (match step? W P st with | some st' => readAddresses W P t st' | none => ∅).card
            ≤ t := by
        cases step? W P st with
        | none => simp
        | some st' => exact ih st'
      omega

private theorem step?_congr_of_mem_eq {W : ℕ} {P : Program} {st₁ st₂ st₁' : State}
    (hpc : st₁.pc = st₂.pc) (hregs : st₁.regs = st₂.regs)
    (hprobe : ∀ addr, stepReadAddr? P st₁ = some addr → st₁.mem addr = st₂.mem addr)
    (hstep : step? W P st₁ = some st₁') :
    ∃ st₂', step? W P st₂ = some st₂' ∧ st₁'.pc = st₂'.pc ∧ st₁'.regs = st₂'.regs ∧
      ∀ a, st₁.mem a = st₂.mem a → st₁'.mem a = st₂'.mem a := by
  rcases st₁ with ⟨pc, regs, mem₁⟩
  rcases st₂ with ⟨_, _, mem₂⟩
  dsimp only at hpc hregs
  subst hpc hregs
  cases hcode : P.code[pc]? with
  | none => simp [step?, hcode] at hstep
  | some instr =>
    cases instr with
    | loadInd d addrReg =>
      have hpr : mem₁ (regs addrReg) = mem₂ (regs addrReg) :=
        hprobe (regs addrReg) (by simp [stepReadAddr?, hcode])
      simp only [step?, putReg, hcode, hpr] at hstep ⊢
      split_ifs at hstep ⊢
      injection hstep with hEq
      subst hEq
      exact ⟨_, rfl, rfl, rfl, fun _ ha ↦ ha⟩
    | storeInd addrReg valReg =>
      simp only [step?, hcode] at hstep ⊢
      split_ifs at hstep ⊢
      injection hstep with hEq
      subst hEq
      refine ⟨_, rfl, rfl, rfl, fun a ha ↦ ?_⟩
      by_cases hEqAddr : a = regs addrReg
      · subst hEqAddr
        simp
      · simp [Function.update_of_ne hEqAddr, ha]
    | halt =>
      simp only [step?, hcode] at hstep ⊢
      injection hstep with hEq
      subst hEq
      exact ⟨_, rfl, rfl, rfl, fun _ ha ↦ ha⟩
    | _ =>
      simp only [step?, putReg, hcode] at hstep ⊢
      split_ifs at hstep ⊢ <;>
        (injection hstep with hEq; subst hEq; exact ⟨_, rfl, rfl, rfl, fun _ ha ↦ ha⟩)

/-- **Cell-probe execution invariance.** If `st₁` and `st₂` share `pc` and `regs`, agree on
`readAddresses W P t st₁`, and `runSteps W P t st₁ = some out₁`, then `runSteps W P t st₂` yields a
state sharing `out₁`'s `pc` and `regs` and agreeing with `out₁.mem` wherever `st₁.mem` and `st₂.mem`
agreed. -/
theorem runSteps_congr_of_eq_on_readAddresses {W : ℕ} {P : Program} {t : ℕ}
    {st₁ st₂ out₁ : State} (hpc : st₁.pc = st₂.pc) (hregs : st₁.regs = st₂.regs)
    (hread : ∀ a ∈ readAddresses W P t st₁, st₁.mem a = st₂.mem a)
    (hrun : runSteps W P t st₁ = some out₁) :
    ∃ out₂, runSteps W P t st₂ = some out₂ ∧ out₁.pc = out₂.pc ∧ out₁.regs = out₂.regs ∧
      ∀ a, st₁.mem a = st₂.mem a → out₁.mem a = out₂.mem a := by
  induction t generalizing st₁ st₂ with
  | zero =>
    injection hrun with hEq
    subst hEq
    exact ⟨st₂, rfl, hpc, hregs, fun _ ha ↦ ha⟩
  | succ t ih =>
    have hhalt_iff : P.IsHalted st₁ ↔ P.IsHalted st₂ := by simp [Program.isHalted_iff, hpc]
    by_cases hs₁ : P.IsHalted st₁
    · rw [runSteps_of_isHalted hs₁] at hrun
      injection hrun with hEq
      subst hEq
      exact ⟨st₂, runSteps_of_isHalted (hhalt_iff.mp hs₁) (t + 1), hpc, hregs, fun _ ha ↦ ha⟩
    · have hs₂ : ¬ P.IsHalted st₂ := fun h ↦ hs₁ (hhalt_iff.mpr h)
      rw [runSteps_succ_of_not_isHalted hs₁, Option.bind_eq_some_iff] at hrun
      obtain ⟨st₁', hstep₁, hrun₁⟩ := hrun
      have hprobe : ∀ addr, stepReadAddr? P st₁ = some addr → st₁.mem addr = st₂.mem addr := by
        intro addr haddr
        apply hread addr
        rw [readAddresses]
        split_ifs
        simp [haddr]
      obtain ⟨st₂', hstep₂, hpc', hregs', hmem'⟩ :=
        step?_congr_of_mem_eq hpc hregs hprobe hstep₁
      have hread' : ∀ a ∈ readAddresses W P t st₁', st₁'.mem a = st₂'.mem a := by
        intro a ha
        apply hmem' a (hread a ?_)
        rw [readAddresses]
        split_ifs
        simp [hstep₁, ha]
      obtain ⟨out₂, hrun₂, hpco, hregso, hmemo⟩ := ih hpc' hregs' hread' hrun₁
      refine ⟨out₂, ?_, hpco, hregso, fun a ha ↦ hmemo a (hmem' a ha)⟩
      rw [runSteps_succ_of_not_isHalted hs₂, hstep₂]
      exact hrun₂

example :
    let P : Program := ⟨1, [.loadInd 0 0, .halt]⟩
    P.OutputsWithin 4 [3] 2 (initState [3]).mem ∧
      readAddresses 4 P 2 (initState [3]) = {0} := by
  refine ⟨⟨?_, ?_, ⟨1, Function.update (fun _ ↦ 0) 0 3, (initState [3]).mem⟩, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    decide
  · decide
  · refine ⟨?_, ?_, rfl⟩
    · simp [runSteps, Program.IsHalted, step?, putReg, initState]
    · simp [Program.IsHalted]
  · simp [readAddresses, Program.IsHalted, stepReadAddr?, step?, putReg, initState]

end PaperLib.Computability.WordRAM

end
