module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalClockContract

import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import Mathlib.Tactic.Linarith

/-!
# Universal Code-Tape Scanners for Normalized Turing Machines

This module defines and verifies the elementary code-tape scanning primitives (`tickActOne`,
`skipUnaryCode`, `readOptBoolCode`, `readHeadMoveCode`, `skipEntryCode`) parameterized by any
local clock-tick contract (`TickContract`) under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.tickActOne`: guarded tick-then-action combinator.
- `PaperLib.Computability.SchaeferHolantKernel.skipUnaryCode`: unary prefix code-tape scanner.
- `PaperLib.Computability.SchaeferHolantKernel.readOptBoolCode`: optional Boolean decoder.
- `PaperLib.Computability.SchaeferHolantKernel.readHeadMoveCode`: two-bit head-move decoder.
- `PaperLib.Computability.SchaeferHolantKernel.skipEntryCode`: complete transition-entry scanner.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_skipUnaryCode`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_readOptBoolCode`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_readHeadMoveCode`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_skipEntryCode`: unconditional termination and
  exact prefix decoding theorems on arbitrary binary strings.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 3, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 4: Code-Tape Scanners (`skipUnaryCode`, `readOptBoolCode`, `readHeadMoveCode`,
`skipEntryCode`) -/

/-- Guarded tick-then-action combinator on a single tape `i`. -/
@[expose] def tickActOne {k : ℕ} (i : Fin k) (tick : RegProg SimReg k Bool SimSym)
    (f : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove) :
    RegProg SimReg k Bool SimSym :=
  RegProg.ite (fun r _ _ ↦ !r.halted)
    (RegProg.seq tick
      (RegProg.ite (fun r _ _ ↦ !r.halted) (.act (stepOne i f)) .skip))
    .skip

/-- Skip one unary-prefixed natural number (`encodeUnaryPref m`) on `codeT`, advancing the head
past the terminating `false` bit. -/
def skipUnaryCode {k : ℕ} (codeT : Fin k) (tick : RegProg SimReg k Bool SimSym) :
    RegProg SimReg k Bool SimSym :=
  RegProg.seq
    (RegProg.whileLoop (fun r _ w ↦ !r.halted && decide (w codeT = some (.bit true)))
      (RegProg.seq tick
        (RegProg.ite (fun r _ _ ↦ !r.halted)
          (.act (stepOne codeT fun r sym ↦ (r, sym, .right))) .skip)))
    (tickActOne codeT tick fun r sym ↦
      if sym = some (.bit false) then (r, sym, .right)
      else ({ r with halted := true, acc := false }, sym, .stay))

/-- Read an `encodeOptBool` symbol from `codeT` into `r.wOut`. -/
def readOptBoolCode {k : ℕ} (codeT : Fin k) (tick : RegProg SimReg k Bool SimSym) :
    RegProg SimReg k Bool SimSym :=
  RegProg.seq
    (tickActOne codeT tick fun r sym ↦
      match sym with
      | some (.bit false) => ({ r with wOut := none, carry := false }, sym, .right)
      | some (.bit true) => ({ r with carry := true }, sym, .right)
      | _ => ({ r with halted := true, acc := false }, sym, .stay))
    (RegProg.ite (fun r _ _ ↦ !r.halted && r.carry)
      (tickActOne codeT tick fun r sym ↦
        match sym with
        | some (.bit b) => ({ r with wOut := some b, carry := false }, sym, .right)
        | _ => ({ r with halted := true, acc := false }, sym, .stay))
      .skip)

/-- Read a two-bit `encodeHeadMove` from `codeT` and store the decoded `HeadMove` via `setMove`. -/
def readHeadMoveCode {k : ℕ} (codeT : Fin k) (tick : RegProg SimReg k Bool SimSym)
    (setMove : SimReg → HeadMove → SimReg) : RegProg SimReg k Bool SimSym :=
  RegProg.seq
    (tickActOne codeT tick fun r sym ↦
      match sym with
      | some (.bit b) => ({ r with carry := b }, sym, .right)
      | _ => ({ r with halted := true, acc := false }, sym, .stay))
    (tickActOne codeT tick fun r sym ↦
      match r.carry, sym with
      | false, some (.bit false) => (setMove r .left, sym, .right)
      | false, some (.bit true) => (setMove r .stay, sym, .right)
      | true, some (.bit false) => (setMove r .right, sym, .right)
      | _, _ => ({ r with halted := true, acc := false }, sym, .stay))

/-- Skip one complete `encodeTransitionEntry` on `codeT`. -/
def skipEntryCode {k : ℕ} (codeT : Fin k) (tick : RegProg SimReg k Bool SimSym) :
    RegProg SimReg k Bool SimSym :=
  RegProg.seq (skipUnaryCode codeT tick)
    (RegProg.seq (readOptBoolCode codeT tick)
      (RegProg.seq (readHeadMoveCode codeT tick fun r d ↦ { r with dIn := d })
        (readHeadMoveCode codeT tick fun r d ↦ { r with dW := d })))

@[simp] lemma tickActOne_entry_isSome {k : ℕ} (i : Fin k) (tick : RegProg SimReg k Bool SimSym)
    (f : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove) :
    (tickActOne i tick f).entry.isSome = true := by rfl

@[simp] lemma skipUnaryCode_entry_isSome {k : ℕ} (codeT : Fin k)
    (tick : RegProg SimReg k Bool SimSym) :
    (skipUnaryCode codeT tick).entry.isSome = true := by rfl

@[simp] lemma readOptBoolCode_entry_isSome {k : ℕ} (codeT : Fin k)
    (tick : RegProg SimReg k Bool SimSym) :
    (readOptBoolCode codeT tick).entry.isSome = true := by rfl

@[simp] lemma readHeadMoveCode_entry_isSome {k : ℕ} (codeT : Fin k)
    (tick : RegProg SimReg k Bool SimSym) (setMove : SimReg → HeadMove → SimReg) :
    (readHeadMoveCode codeT tick setMove).entry.isSome = true := by rfl

@[simp] lemma skipEntryCode_entry_isSome {k : ℕ} (codeT : Fin k)
    (tick : RegProg SimReg k Bool SimSym) :
    (skipEntryCode codeT tick).entry.isSome = true := by rfl

lemma code_get_eq {code : List Bool} {pos : ℕ} (h : pos < code.length) :
    encodeBits code (pos : ℤ) = some (.bit code[pos]) := by
  rw [encodeBits_nat h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

lemma code_drop_cons {code : List Bool} {pos : ℕ} {b : Bool} {rest : List Bool}
    (h : code.drop pos = b :: rest) :
    pos < code.length ∧ code[pos]'(by
      have := congrArg List.length h; simp only [List.length_drop, List.length_cons] at this; omega)
      = b ∧ code.drop (pos + 1) = rest := by
  have hlt : pos < code.length := by
    have := congrArg List.length h; simp only [List.length_drop, List.length_cons] at this; omega
  rw [List.drop_eq_getElem_cons hlt] at h; injection h with hb hr; exact ⟨hlt, hb, hr⟩

/-- Generic execution lemma for `tickActOne codeT tick f` when `f` reads a bit on `codeT`,
advances right on valid bits, and halts on `none`/`.sep` or invalid bits. -/
private lemma exec_tickReadBit {k : ℕ} (codeT : Fin k) {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc) (hnm : ¬ mod codeT)
    (f : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove)
    (hf_sym : ∀ r sym, (f r sym).2.1 = sym ∧ (f r sym).1.symA = r.symA ∧
      (f r sym).1.symW = r.symW)
    (hf_move : ∀ r sym,
      ((f r sym).2.2 = .right ∧ ∃ b, sym = some (.bit b)) ∨
      ((f r sym).2.2 = .stay ∧ (f r sym).1.halted = true))
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos) :
    ∃ r' s' steps pos',
      (tickActOne codeT tick f).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps = 1) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos') ∧
      (3 ≤ tc.C → StepBudget tc r r' s s' steps (tc.C - 3) 3 1) ∧
      (∀ b rest, r.halted = false → code.drop pos = b :: rest → 1 ≤ tc.rem s →
        ∃ r₁ : SimReg,
          r₁.halted = false ∧ r₁.acc = r.acc ∧ r₁.carry = r.carry ∧ r₁.symA = r.symA ∧
          r₁.symW = r.symW ∧ r₁.wOut = r.wOut ∧ r₁.dIn = r.dIn ∧ r₁.dW = r.dW ∧
          r' = (f r₁ (some (.bit b))).1 ∧
          ((f r₁ (some (.bit b))).2.2 = .right → pos' = pos + 1) ∧
          tc.rem s ≤ tc.rem s' + 1) := by
  by_cases hh : r.halted = true
  · refine ⟨r, s, 1, pos, RegProg.Exec.ite_false (tc.inv_space s hInv) (by simp [hh])
      RegProg.Exec.skip, fun _ ↦ ⟨rfl, rfl, rfl⟩,
      rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, hInv, (fun h ↦ by rw [hh] at h; cases h),
      fun _ ↦ by rw [stepBudget_def]; simp [hh]; omega,
      (fun _ _ h ↦ by rw [hh] at h; cases h)⟩
  · have hlive : r.halted = false := Bool.eq_false_iff.mpr hh
    have hc0 := hcode hlive
    rcases tc.exec_live r s hInv hlive with
      ⟨r₁, s₁, st₁, he₁, hcar₁, hsymA₁, hsymW₁, hwO₁, hdI₁, hdW₁, hin₁, hmod₁, hI₁, hlive₁, hzero₁⟩
    have hc₁ : HasCodeAt s₁ codeT code pos :=
      ⟨hc0.1, (hmod₁ codeT hnm).2.trans hc0.2.1, (hmod₁ codeT hnm).1.trans hc0.2.2⟩
    by_cases hr₁ : r₁.halted = true
    · have he : (tickActOne codeT tick f).Exec input (r, s) (r₁, s₁) ((st₁ + 1) + 1) bound :=
        RegProg.Exec.ite_true (tc.inv_space s hInv) (by simp [hlive])
          (he₁.seq (RegProg.Exec.ite_false (tc.inv_space s₁ hI₁) (by simp [hr₁]) RegProg.Exec.skip))
      refine ⟨r₁, s₁, (st₁ + 1) + 1, pos, he, (fun h ↦ by rw [hlive] at h; cases h),
        hsymA₁, hsymW₁, hin₁, fun j _ hnj ↦ hmod₁ j hnj, hI₁,
        (fun h ↦ by rw [hr₁] at h; cases h), fun _ ↦ ?_, fun _ _ _ _ hrem ↦ ?_⟩
      · have hrem0 : tc.rem s = 0 := by
          by_contra hne
          have := (hlive₁ (Nat.pos_of_ne_zero hne)).1; rw [hr₁] at this; cases this
        have hz := (hzero₁ hrem0).2.2.2
        rw [stepBudget_def]; simp only [hlive, hr₁, Bool.false_eq_true, Bool.not_true,
          Bool.and_false, ↓reduceIte]; omega
      · have := (hlive₁ (by omega)).1; rw [hr₁] at this; cases this
    · have hl₁ : r₁.halted = false := Bool.eq_false_iff.mpr hr₁
      have hrem_pos : 0 < tc.rem s := by
        by_contra h0
        have := (hzero₁ (Nat.eq_zero_of_not_pos h0)).1; rw [hl₁] at this; cases this
      rcases hlive₁ hrem_pos with ⟨_, hacc₁, hrem₁, hpot₁⟩
      set sym := s₁.work codeT (s₁.workPos codeT)
      rcases hf_sym r₁ sym with ⟨hwrite, hfa, hfw⟩
      rcases hf_move r₁ sym with ⟨hR, _, hsym0⟩ | ⟨hS, hhalt⟩
      · have hplt : pos < code.length := by
          by_contra hge
          have : sym = none := by
            dsimp only [sym]; rw [hc₁.2.2, hc₁.2.1, encodeBits_ge_len (by omega)]
          rw [this] at hsym0; cases hsym0
        have hact := exec_stepOne codeT (r := r₁) f (tc.inv_space s₁ hI₁) (by
          change |s₁.workPos codeT + (f r₁ sym).2.2.toInt| ≤ (bound : ℤ)
          rw [hR, hc₁.2.1, HeadMove.toInt_right]
          have := le_trans (le_max_right 1 _) hbd; exact abs_le.mpr ⟨by omega, by omega⟩)
        set s₂ := s₁.apply ((stepOne codeT f).toTapeAction r₁)
        have hI₂ := hloc s₁ s₂
          (fun j hj ↦ hact.2.2.2.2.1.2 j (fun heq ↦ hnm (heq ▸ hj))) hact.2.2.2.2.2 hI₁
        have hc₂ : HasCodeAt s₂ codeT code (pos + 1) := by
          refine ⟨by omega, ?_, ?_⟩
          · have := hact.2.2.1
            change s₂.workPos codeT = s₁.workPos codeT + (f r₁ sym).2.2.toInt at this
            rw [hR, hc₁.2.1, HeadMove.toInt_right] at this; omega
          · have := hact.2.2.2.1
            change s₂.work codeT =
              Function.update (s₁.work codeT) (s₁.workPos codeT) (f r₁ sym).2.1 at this
            rw [hwrite, Function.update_eq_self] at this; exact this.trans hc₁.2.2
        have he : (tickActOne codeT tick f).Exec input (r, s) ((f r₁ sym).1, s₂)
            ((st₁ + (1 + 1)) + 1) bound :=
          RegProg.Exec.ite_true (tc.inv_space s hInv) (by simp [hlive])
            (he₁.seq (RegProg.Exec.ite_true (tc.inv_space s₁ hI₁) (by simp [hl₁]) hact.1))
        refine ⟨(f r₁ sym).1, s₂, (st₁ + (1 + 1)) + 1, pos + 1, he,
          (fun h ↦ by rw [hlive] at h; cases h), hfa.trans hsymA₁, hfw.trans hsymW₁,
          hact.2.1.trans hin₁, fun j hjc hnj ↦
            ⟨(hact.2.2.2.2.1.2 j hjc).1.trans (hmod₁ j hnj).1,
             (hact.2.2.2.2.1.2 j hjc).2.trans (hmod₁ j hnj).2⟩,
          hI₂.1, fun _ ↦ ⟨hc₂, by omega⟩, fun hc3 ↦ ?_, fun b rest _ hdrop _ ↦ ?_⟩
        · rw [stepBudget_def]; rw [hI₂.2.1]
          cases hrh : (f r₁ sym).1.halted <;>
            simp only [hlive, Bool.false_eq_true, Bool.not_false, Bool.not_true,
              Bool.and_self, Bool.and_false, ↓reduceIte] <;> omega
        · have hsym_eq : sym = some (.bit b) := by
            have hget := (code_drop_cons hdrop).2.1
            dsimp only [sym]; rw [hc₁.2.2, hc₁.2.1, code_get_eq hplt, hget]
          refine ⟨r₁, hl₁, hacc₁, hcar₁, hsymA₁, hsymW₁, hwO₁, hdI₁, hdW₁,
            by rw [hsym_eq], fun _ ↦ rfl, by rw [hI₂.2.2]; exact hrem₁⟩
      · have hact := exec_stepOne codeT (r := r₁) f (tc.inv_space s₁ hI₁) (by
          change |s₁.workPos codeT + (f r₁ sym).2.2.toInt| ≤ (bound : ℤ)
          rw [hS, HeadMove.toInt_stay, add_zero]; exact (tc.inv_space s₁ hI₁ codeT).1)
        set s₂ := s₁.apply ((stepOne codeT f).toTapeAction r₁)
        have hI₂ := hloc s₁ s₂
          (fun j hj ↦ hact.2.2.2.2.1.2 j (fun heq ↦ hnm (heq ▸ hj))) hact.2.2.2.2.2 hI₁
        have he : (tickActOne codeT tick f).Exec input (r, s) ((f r₁ sym).1, s₂)
            ((st₁ + (1 + 1)) + 1) bound :=
          RegProg.Exec.ite_true (tc.inv_space s hInv) (by simp [hlive])
            (he₁.seq (RegProg.Exec.ite_true (tc.inv_space s₁ hI₁) (by simp [hl₁]) hact.1))
        refine ⟨(f r₁ sym).1, s₂, (st₁ + (1 + 1)) + 1, pos, he,
          (fun h ↦ by rw [hlive] at h; cases h), hfa.trans hsymA₁, hfw.trans hsymW₁,
          hact.2.1.trans hin₁, fun j hjc hnj ↦
            ⟨(hact.2.2.2.2.1.2 j hjc).1.trans (hmod₁ j hnj).1,
             (hact.2.2.2.2.1.2 j hjc).2.trans (hmod₁ j hnj).2⟩,
          hI₂.1, (fun h ↦ by rw [hhalt] at h; cases h), fun hc3 ↦ ?_, fun b rest _ hdrop _ ↦ ?_⟩
        · rw [stepBudget_def]; rw [hI₂.2.1]
          simp only [hlive, hhalt, Bool.false_eq_true, Bool.not_true, Bool.and_false, ↓reduceIte]
          omega
        · rcases code_drop_cons hdrop with ⟨hlt, hget, _⟩
          have hsym_eq : sym = some (.bit b) := by
            dsimp only [sym]; rw [hc₁.2.2, hc₁.2.1, code_get_eq hlt, hget]
          refine ⟨r₁, hl₁, hacc₁, hcar₁, hsymA₁, hsymW₁, hwO₁, hdI₁, hdW₁,
            by rw [hsym_eq], (fun hR' ↦ by rw [← hsym_eq, hS] at hR'; cases hR'),
            by rw [hI₂.2.2]; exact hrem₁⟩

/-- Unified execution theorem for `skipUnaryCode`. -/
theorem exec_skipUnaryCode {k : ℕ} (codeT : Fin k) {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc) (hnm : ¬ mod codeT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos) :
    ∃ r' s' steps pos',
      (skipUnaryCode codeT tick).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 2) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos') ∧
      (4 ≤ tc.C → StepBudget tc r r' s s' steps (tc.C - 4) 4 2) ∧
      (∀ m rest, r.halted = false → code.drop pos = encodeUnaryPref m ++ rest →
        m + 1 ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧ pos' = pos + m + 1 ∧
        tc.rem s ≤ tc.rem s' + (m + 1)) := by
  by_cases hh : r.halted = true
  · have hExec : (skipUnaryCode codeT tick).Exec input (r, s) (r, s) (1 + 1) bound :=
      (RegProg.Exec.while_false (tc.inv_space s hInv) (by simp [hh])).seq
        (RegProg.Exec.ite_false (tc.inv_space s hInv) (by simp [hh]) RegProg.Exec.skip)
    refine ⟨r, s, 1 + 1, pos, hExec, fun _ ↦ ⟨rfl, rfl, le_rfl⟩, rfl, rfl, rfl,
      fun _ _ _ ↦ ⟨rfl, rfl⟩, hInv, (fun h ↦ by rw [hh] at h; cases h),
      fun _ ↦ by rw [stepBudget_def]; simp [hh]; omega,
      (fun _ _ h ↦ by rw [hh] at h; cases h)⟩
  · have hlive : r.halted = false := Bool.eq_false_iff.mpr hh
    have hloop : ∀ d (r₀ : SimReg) (s₀ : TapeState k Bool SimSym input) (p₀ : ℕ),
        code.length - p₀ = d → tc.Inv s₀ → r₀.halted = false → HasCodeAt s₀ codeT code p₀ →
        ∃ r₁ s₁ st₁ p₁,
          (RegProg.whileLoop (fun r _ w ↦ !r.halted && decide (w codeT = some (.bit true)))
            (RegProg.seq tick (RegProg.ite (fun r _ _ ↦ !r.halted)
              (.act (stepOne codeT fun r sym ↦ (r, sym, .right))) .skip))).Exec
            input (r₀, s₀) (r₁, s₁) st₁ bound ∧
          r₁.symA = r₀.symA ∧ r₁.symW = r₀.symW ∧ s₁.inPos = s₀.inPos ∧
          (∀ j, j ≠ codeT → ¬ mod j → s₁.work j = s₀.work j ∧ s₁.workPos j = s₀.workPos j) ∧
          tc.Inv s₁ ∧
          (r₁.halted = false → HasCodeAt s₁ codeT code p₁ ∧ p₀ ≤ p₁ ∧
            s₁.work codeT (s₁.workPos codeT) ≠ some (.bit true)) ∧
          (4 ≤ tc.C → st₁ + tc.Φ s₁ ≤ tc.Φ s₀ + (if r₁.halted then tc.haltCost + 3 else 1)) ∧
          (∀ m rest, code.drop p₀ = encodeUnaryPref m ++ rest → m ≤ tc.rem s₀ →
            r₁.halted = false ∧ r₁.acc = r₀.acc ∧ p₁ = p₀ + m ∧ tc.rem s₀ ≤ tc.rem s₁ + m) := by
      intro d
      induction d with
      | zero =>
        intro r₀ s₀ p₀ hd hI0 hl0 hc0
        have hpeq : p₀ = code.length := by have := hc0.1; omega
        have hnone : s₀.work codeT (s₀.workPos codeT) = none := by
          rw [hc0.2.2, hc0.2.1, encodeBits_ge_len (by omega)]
        refine ⟨r₀, s₀, 1, p₀,
          RegProg.Exec.while_false (tc.inv_space s₀ hI0) (by simp [hl0, hnone]),
          rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, hI0,
          fun _ ↦ ⟨hc0, le_rfl, by simp [hnone]⟩, fun _ ↦ by simp [hl0]; omega,
          fun m rest hdrop _ ↦ ?_⟩
        have hlen := congrArg List.length hdrop
        simp [hpeq, length_encodeUnaryPref] at hlen; omega
      | succ d ih =>
        intro r₀ s₀ p₀ hd hI0 hl0 hc0
        have hplt : p₀ < code.length := by omega
        by_cases hbt : s₀.work codeT (s₀.workPos codeT) = some (.bit true)
        · rcases tc.exec_live r₀ s₀ hI0 hl0 with
            ⟨rA, sA, stA, heA, _, hsymA, hsymW, _, _, _, hinA, hmodA, hIA, hliveA, hzeroA⟩
          have hcA : HasCodeAt sA codeT code p₀ :=
            ⟨hc0.1, (hmodA codeT hnm).2.trans hc0.2.1, (hmodA codeT hnm).1.trans hc0.2.2⟩
          by_cases hrA : rA.halted = true
          · refine ⟨rA, sA, (stA + 1) + 1 + 1, p₀,
              RegProg.Exec.while_true (tc.inv_space s₀ hI0) (by simp [hl0, hbt])
                (heA.seq (RegProg.Exec.ite_false (tc.inv_space sA hIA) (by simp [hrA])
                  RegProg.Exec.skip))
                (RegProg.Exec.while_false (tc.inv_space sA hIA) (by simp [hrA])),
              hsymA, hsymW, hinA, fun j _ hnj ↦ hmodA j hnj, hIA,
              (fun h ↦ by rw [hrA] at h; cases h), fun _ ↦ ?_, fun m rest hdrop hm ↦ ?_⟩
            · have hrem0 : tc.rem s₀ = 0 := by
                by_contra hne
                have := (hliveA (Nat.pos_of_ne_zero hne)).1; rw [hrA] at this; cases this
              have hz := (hzeroA hrem0).2.2.2; simp only [hrA, ↓reduceIte]; omega
            · have hbit : code[p₀] = true := by
                rw [hc0.2.2, hc0.2.1, code_get_eq hplt] at hbt; simpa using hbt
              have hmpos : 0 < m := by
                cases m with
                | zero =>
                  have := (code_drop_cons (by simpa [encodeUnaryPref_def] using hdrop)).2.1
                  rw [hbit] at this; cases this
                | succ _ => omega
              have := (hliveA (by omega)).1; rw [hrA] at this; cases this
          · have hlA : rA.halted = false := Bool.eq_false_iff.mpr hrA
            have hrem_pos : 0 < tc.rem s₀ := by
              by_contra h0
              have := (hzeroA (Nat.eq_zero_of_not_pos h0)).1; rw [hlA] at this; cases this
            rcases hliveA hrem_pos with ⟨_, haccA, hremA, hpotA⟩
            have hstep := exec_stepOne_keep codeT (r := rA) .right (fun r ↦ r) (tc.inv_space sA hIA)
              (by rw [hcA.2.1, HeadMove.toInt_right]
                  have := le_trans (le_max_right 1 _) hbd; exact abs_le.mpr ⟨by omega, by omega⟩)
            set sB := sA.apply ((stepOne codeT fun r sym ↦ (r, sym, .right)).toTapeAction rA)
            have hIB := hloc sA sB
              (fun j hj ↦ hstep.2.2.2.2.1.2 j (fun heq ↦ hnm (heq ▸ hj))) hstep.2.2.2.2.2 hIA
            have hcB : HasCodeAt sB codeT code (p₀ + 1) :=
              ⟨by omega, by rw [hstep.2.2.1, hcA.2.1, HeadMove.toInt_right]; omega,
               hstep.2.2.2.1.trans hcA.2.2⟩
            rcases ih rA sB (p₀ + 1) (by omega) hIB.1 hlA hcB with
              ⟨r₁, s₁, st₁, p₁, he1, hsymA1, hsymW1, hin1, hmod1, hI1, hcode1, hbd1, hex1⟩
            refine ⟨r₁, s₁, (stA + (1 + 1)) + st₁ + 1, p₁,
              RegProg.Exec.while_true (tc.inv_space s₀ hI0) (by simp [hl0, hbt])
                (heA.seq (RegProg.Exec.ite_true (tc.inv_space sA hIA) (by simp [hlA]) hstep.1))
                he1,
              hsymA1.trans hsymA, hsymW1.trans hsymW, hin1.trans (hstep.2.1.trans hinA),
              fun j hjc hnj ↦
                ⟨(hmod1 j hjc hnj).1.trans ((hstep.2.2.2.2.1.2 j hjc).1.trans (hmodA j hnj).1),
                 (hmod1 j hjc hnj).2.trans ((hstep.2.2.2.2.1.2 j hjc).2.trans (hmodA j hnj).2)⟩,
              hI1, fun hl1 ↦ let ⟨hc1, hle1, hne1⟩ := hcode1 hl1; ⟨hc1, by omega, hne1⟩,
              fun hc4 ↦ ?_, fun m rest hdrop hm ↦ ?_⟩
            · have hb1 := hbd1 hc4; rw [hIB.2.1] at hb1
              cases hr1 : r₁.halted <;> simp only [hr1, Bool.false_eq_true, ↓reduceIte] at hb1 ⊢ <;>
                omega
            · have hbit : code[p₀] = true := by
                rw [hc0.2.2, hc0.2.1, code_get_eq hplt] at hbt; simpa using hbt
              cases m with
              | zero =>
                have := (code_drop_cons (by simpa [encodeUnaryPref_def] using hdrop)).2.1
                rw [hbit] at this; cases this
              | succ m' =>
                have hdrop' : code.drop (p₀ + 1) = encodeUnaryPref m' ++ rest :=
                  (code_drop_cons (by
                    rw [encodeUnaryPref_def] at hdrop ⊢
                    simpa [List.replicate_succ, List.cons_append] using hdrop)).2.2
                rcases hex1 m' rest hdrop' (by rw [hIB.2.2]; omega) with ⟨hl1, hacc1, hp1, hrem1⟩
                refine ⟨hl1, hacc1.trans haccA, by omega, ?_⟩; rw [hIB.2.2] at hrem1; omega
        · refine ⟨r₀, s₀, 1, p₀,
            RegProg.Exec.while_false (tc.inv_space s₀ hI0) (by simp [hl0, hbt]),
            rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, hI0,
            fun _ ↦ ⟨hc0, le_rfl, hbt⟩, fun _ ↦ by simp [hl0]; omega,
            fun m rest hdrop _ ↦ ?_⟩
          cases m with
          | zero => exact ⟨hl0, rfl, by omega, by omega⟩
          | succ m' =>
            have hbit := (code_drop_cons (by
              rw [encodeUnaryPref_def] at hdrop
              simpa [List.replicate_succ, List.cons_append] using hdrop)).2.1
            have : s₀.work codeT (s₀.workPos codeT) = some (.bit true) := by
              rw [hc0.2.2, hc0.2.1, code_get_eq hplt, hbit]
            exact absurd this hbt
    rcases hloop (code.length - pos) r s pos rfl hInv hlive (hcode hlive) with
      ⟨r₁, s₁, st₁, p₁, he₁, hsymA₁, hsymW₁, hin₁, hmod₁, hI₁, hcode₁, hbd₁, hex₁⟩
    let fEnd : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove :=
      fun r sym ↦ if sym = some (.bit false) then (r, sym, .right)
        else ({ r with halted := true, acc := false }, sym, .stay)
    rcases exec_tickReadBit codeT tc hloc hnm fEnd
        (fun r sym ↦ by dsimp only [fEnd]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩)
        (fun r sym ↦ by
          dsimp only [fEnd]; split_ifs with h
          · exact Or.inl ⟨rfl, false, h⟩
          · exact Or.inr ⟨rfl, rfl⟩)
        hbd hI₁ (fun h ↦ (hcode₁ h).1) with
      ⟨r₂, s₂, st₂, p₂, he₂, hhalt₂, hsymA₂, hsymW₂, hin₂, hmod₂, hI₂, hcode₂, hbd₂, hex₂⟩
    refine ⟨r₂, s₂, st₁ + st₂, p₂, he₁.seq he₂, (fun h ↦ by rw [hlive] at h; cases h),
      hsymA₂.trans hsymA₁, hsymW₂.trans hsymW₁, hin₂.trans hin₁,
      fun j hjc hnj ↦ ⟨(hmod₂ j hjc hnj).1.trans (hmod₁ j hjc hnj).1,
        (hmod₂ j hjc hnj).2.trans (hmod₁ j hjc hnj).2⟩,
      hI₂, fun hl₂ ↦ ?_, fun hc4 ↦ ?_, fun m rest _ hdrop hm ↦ ?_⟩
    · have hl₁ : r₁.halted = false := by
        by_contra hne
        have h1 := Bool.eq_true_of_not_eq_false hne
        rw [(hhalt₂ h1).1, h1] at hl₂; cases hl₂
      exact ⟨(hcode₂ hl₂).1, le_trans (hcode₁ hl₁).2.1 (hcode₂ hl₂).2⟩
    · have hb1 := hbd₁ hc4; have hb2 := hbd₂ (by omega)
      rw [stepBudget_def] at hb2 ⊢
      cases hr₁ : r₁.halted with
      | true =>
        rcases hhalt₂ hr₁ with ⟨rfl, rfl, hst2⟩
        simp only [hlive, hr₁, Bool.false_eq_true, Bool.not_true, Bool.and_false, ↓reduceIte]
          at hb1 ⊢; omega
      | false =>
        cases hr₂ : r₂.halted <;>
          simp only [hlive, hr₁, hr₂, Bool.false_eq_true, Bool.not_false, Bool.not_true,
            Bool.and_self, Bool.and_false, ↓reduceIte] at hb1 hb2 ⊢ <;> omega
    · rcases hex₁ m rest hdrop (by omega) with ⟨hl₁, hacc₁, hp₁, hrem₁⟩
      have hdrop1 : code.drop p₁ = false :: rest := by
        rw [hp₁, ← List.drop_drop, hdrop, encodeUnaryPref_def, List.append_assoc,
          List.drop_left' (List.length_replicate ..)]; rfl
      rcases hex₂ false rest hl₁ hdrop1 (by omega) with
        ⟨rM, hlM, haccM, _, _, _, _, _, _, hr2_eq, hp2_eq, hrem₂⟩
      have hf_eq : fEnd rM (some (.bit false)) = (rM, some (.bit false), .right) := by
        dsimp only [fEnd]; simp
      have hr2_rM : r₂ = rM := by rw [hr2_eq, hf_eq]
      exact ⟨by rw [hr2_rM]; exact hlM, by rw [hr2_rM]; exact haccM.trans hacc₁,
        by rw [hp2_eq (by rw [hf_eq]), hp₁], by omega⟩

/-- Unified execution theorem for `readOptBoolCode`. -/
theorem exec_readOptBoolCode {k : ℕ} (codeT : Fin k) {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc) (hnm : ¬ mod codeT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos) :
    ∃ r' s' steps pos',
      (readOptBoolCode codeT tick).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 2) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos') ∧
      (4 ≤ tc.C → StepBudget tc r r' s s' steps (tc.C - 4) 4 2) ∧
      (∀ o rest, r.halted = false → code.drop pos = encodeOptBool o ++ rest →
        (encodeOptBool o).length ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧ r'.wOut = o ∧
        pos' = pos + (encodeOptBool o).length ∧
        tc.rem s ≤ tc.rem s' + (encodeOptBool o).length) := by
  let f1 : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove := fun r sym ↦
    match sym with
    | some (.bit false) => ({ r with wOut := none, carry := false }, sym, .right)
    | some (.bit true) => ({ r with carry := true }, sym, .right)
    | _ => ({ r with halted := true, acc := false }, sym, .stay)
  let f2 : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove := fun r sym ↦
    match sym with
    | some (.bit b) => ({ r with wOut := some b, carry := false }, sym, .right)
    | _ => ({ r with halted := true, acc := false }, sym, .stay)
  rcases exec_tickReadBit codeT tc hloc hnm f1
      (fun r sym ↦ by
        rcases sym with _ | (b | _)
        · exact ⟨rfl, rfl, rfl⟩
        · cases b <;> exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩)
      (fun r sym ↦ by
        rcases sym with _ | (b | _)
        · exact Or.inr ⟨rfl, rfl⟩
        · cases b <;> exact Or.inl ⟨rfl, _, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩) hbd hInv hcode with
    ⟨r₁, s₁, st₁, p₁, he₁, hhalt₁, hsymA₁, hsymW₁, hin₁, hmod₁, hI₁, hcode₁, hbd₁, hex₁⟩
  by_cases hcond : (!r₁.halted && r₁.carry) = true
  · have hl₁ : r₁.halted = false := by revert hcond; cases r₁.halted <;> simp
    have hcar₁ : r₁.carry = true := by revert hcond; cases r₁.carry <;> simp
    rcases exec_tickReadBit codeT tc hloc hnm f2
        (fun r sym ↦ by rcases sym with _ | (_ | _) <;> exact ⟨rfl, rfl, rfl⟩)
        (fun r sym ↦ by
          rcases sym with _ | (b | _)
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, b, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩) hbd hI₁ (fun h ↦ (hcode₁ h).1) with
      ⟨r₂, s₂, st₂, p₂, he₂, hhalt₂, hsymA₂, hsymW₂, hin₂, hmod₂, hI₂, hcode₂, hbd₂, hex₂⟩
    have heAll : (readOptBoolCode codeT tick).Exec input (r, s) (r₂, s₂)
        (st₁ + (st₂ + 1)) bound :=
      he₁.seq (RegProg.Exec.ite_true (tc.inv_space s₁ hI₁) hcond he₂)
    refine ⟨r₂, s₂, st₁ + (st₂ + 1), p₂, heAll,
      (fun hh ↦ by rw [(hhalt₁ hh).1, hh] at hl₁; cases hl₁),
      hsymA₂.trans hsymA₁, hsymW₂.trans hsymW₁, hin₂.trans hin₁,
      fun j hjc hnj ↦ ⟨(hmod₂ j hjc hnj).1.trans (hmod₁ j hjc hnj).1,
        (hmod₂ j hjc hnj).2.trans (hmod₁ j hjc hnj).2⟩,
      hI₂, fun hl₂ ↦ ⟨(hcode₂ hl₂).1, le_trans (hcode₁ hl₁).2 (hcode₂ hl₂).2⟩,
      fun hc4 ↦ ?_, fun o rest hlive hdrop hm ↦ ?_⟩
    · have hb1 := hbd₁ (by omega); have hb2 := hbd₂ (by omega)
      have hlive0 : r.halted = false := by
        by_contra hne
        have h1 := Bool.eq_true_of_not_eq_false hne
        rw [(hhalt₁ h1).1, h1] at hl₁; cases hl₁
      rw [stepBudget_def] at hb1 hb2 ⊢
      cases hr₂ : r₂.halted <;>
        simp only [hlive0, hl₁, hr₂, Bool.false_eq_true, Bool.not_false, Bool.not_true,
          Bool.and_self, Bool.and_false, ↓reduceIte] at hb1 hb2 ⊢ <;> omega
    · rcases o with _ | b
      · have hdrop0 : code.drop pos = false :: rest := hdrop
        have hlen0 : (encodeOptBool none).length = 1 := rfl
        rcases hex₁ false rest hlive hdrop0 (by omega) with
          ⟨rM, _, _, _, _, _, _, _, _, hr1_eq, _, _⟩
        rw [hr1_eq] at hcar₁; simp [f1] at hcar₁
      · have hdrop_b : code.drop pos = true :: (b :: rest) := by cases b <;> exact hdrop
        have hlen_b : (encodeOptBool (some b)).length = 2 := by cases b <;> rfl
        rcases hex₁ true (b :: rest) hlive hdrop_b (by omega) with
          ⟨rM, hlM, haccM, _, _, _, _, _, _, hr1_eq, hp1_eq, hrem₁⟩
        have hp1 : p₁ = pos + 1 := hp1_eq rfl
        have hdrop2 : code.drop p₁ = b :: rest := by rw [hp1]; exact (code_drop_cons hdrop_b).2.2
        rcases hex₂ b rest hl₁ hdrop2 (by omega) with
          ⟨rN, hlN, haccN, _, _, _, _, _, _, hr2_eq, hp2_eq, hrem₂⟩
        have hr1_acc : r₁.acc = r.acc := by rw [hr1_eq]; exact haccM
        refine ⟨by rw [hr2_eq]; exact hlN, by rw [hr2_eq]; exact haccN.trans hr1_acc,
          by rw [hr2_eq], by rw [hp2_eq rfl, hp1, hlen_b], by rw [hlen_b]; omega⟩
  · have hcondF : (!r₁.halted && r₁.carry) = false := Bool.eq_false_iff.mpr hcond
    have heAll : (readOptBoolCode codeT tick).Exec input (r, s) (r₁, s₁) (st₁ + 1) bound :=
      he₁.seq (RegProg.Exec.ite_false (tc.inv_space s₁ hI₁) hcondF RegProg.Exec.skip)
    refine ⟨r₁, s₁, st₁ + 1, p₁, heAll,
      fun hh ↦ let ⟨hr, hs, hst⟩ := hhalt₁ hh; ⟨hr, hs, by omega⟩,
      hsymA₁, hsymW₁, hin₁, hmod₁, hI₁, hcode₁, fun hc4 ↦ ?_, fun o rest hlive hdrop hm ↦ ?_⟩
    · have hb1 := hbd₁ (by omega)
      rw [stepBudget_def] at hb1 ⊢
      cases hr0 : r.halted <;> cases hr1 : r₁.halted <;>
        simp only [hr0, hr1, Bool.false_eq_true, Bool.not_false, Bool.not_true,
          Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte] at hb1 ⊢ <;>
        omega
    · rcases o with _ | b
      · have hdrop0 : code.drop pos = false :: rest := hdrop
        have hlen0 : (encodeOptBool none).length = 1 := rfl
        rcases hex₁ false rest hlive hdrop0 (by omega) with
          ⟨rM, hlM, haccM, _, _, _, _, _, _, hr1_eq, hp1_eq, hrem₁⟩
        refine ⟨by rw [hr1_eq]; exact hlM, by rw [hr1_eq]; exact haccM,
          by rw [hr1_eq], by rw [hp1_eq rfl]; rfl, by exact hrem₁⟩
      · have hdrop_b : code.drop pos = true :: (b :: rest) := by cases b <;> exact hdrop
        have hlen_b : (encodeOptBool (some b)).length = 2 := by cases b <;> rfl
        rcases hex₁ true (b :: rest) hlive hdrop_b (by omega) with
          ⟨rM, hlM, _, _, _, _, _, _, _, hr1_eq, _, _⟩
        rw [hr1_eq] at hcondF; simp [f1, hlM] at hcondF

/-- Unified execution theorem for `readHeadMoveCode`. -/
theorem exec_readHeadMoveCode {k : ℕ} (codeT : Fin k) {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc) (hnm : ¬ mod codeT)
    (setMove : SimReg → HeadMove → SimReg)
    (hset : ∀ r d, (setMove r d).symA = r.symA ∧ (setMove r d).symW = r.symW ∧
      (setMove r d).halted = r.halted ∧ (setMove r d).acc = r.acc ∧
      (setMove r d).wOut = r.wOut)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos) :
    ∃ r' s' steps pos',
      (readHeadMoveCode codeT tick setMove).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 2) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos') ∧
      (4 ≤ tc.C → StepBudget tc r r' s s' steps (tc.C - 4) 4 2) ∧
      (∀ d rest, r.halted = false → code.drop pos = encodeHeadMove d ++ rest → 2 ≤ tc.rem s →
        ∃ rM : SimReg,
          rM.halted = false ∧ rM.acc = r.acc ∧ rM.wOut = r.wOut ∧
          rM.dIn = r.dIn ∧ rM.dW = r.dW ∧ r' = setMove rM d ∧
          pos' = pos + 2 ∧ tc.rem s ≤ tc.rem s' + 2) := by
  let f1 : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove := fun r sym ↦
    match sym with
    | some (.bit b) => ({ r with carry := b }, sym, .right)
    | _ => ({ r with halted := true, acc := false }, sym, .stay)
  let f2 : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove := fun r sym ↦
    match r.carry, sym with
    | false, some (.bit false) => (setMove r .left, sym, .right)
    | false, some (.bit true) => (setMove r .stay, sym, .right)
    | true, some (.bit false) => (setMove r .right, sym, .right)
    | _, _ => ({ r with halted := true, acc := false }, sym, .stay)
  rcases exec_tickReadBit codeT tc hloc hnm f1
      (fun r sym ↦ by rcases sym with _ | (_ | _) <;> exact ⟨rfl, rfl, rfl⟩)
      (fun r sym ↦ by
        rcases sym with _ | (b | _)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, b, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩) hbd hInv hcode with
    ⟨r₁, s₁, st₁, p₁, he₁, hhalt₁, hsymA₁, hsymW₁, hin₁, hmod₁, hI₁, hcode₁, hbd₁, hex₁⟩
  rcases exec_tickReadBit codeT tc hloc hnm f2
      (fun r sym ↦ by
        cases hc : r.carry <;> rcases sym with _ | (b | _) <;> dsimp only [f2] <;> rw [hc]
        · exact ⟨rfl, rfl, rfl⟩
        · cases b
          · exact ⟨rfl, (hset r .left).1, (hset r .left).2.1⟩
          · exact ⟨rfl, (hset r .stay).1, (hset r .stay).2.1⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · cases b
          · exact ⟨rfl, (hset r .right).1, (hset r .right).2.1⟩
          · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩)
      (fun r sym ↦ by
        cases hc : r.carry <;> rcases sym with _ | (b | _) <;> dsimp only [f2] <;> rw [hc]
        · exact Or.inr ⟨rfl, rfl⟩
        · cases b <;> exact Or.inl ⟨rfl, _, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · cases b
          · exact Or.inl ⟨rfl, false, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩) hbd hI₁ (fun h ↦ (hcode₁ h).1) with
    ⟨r₂, s₂, st₂, p₂, he₂, hhalt₂, hsymA₂, hsymW₂, hin₂, hmod₂, hI₂, hcode₂, hbd₂, hex₂⟩
  refine ⟨r₂, s₂, st₁ + st₂, p₂, he₁.seq he₂,
    fun hh ↦ let ⟨hr1, hs1, hst1⟩ := hhalt₁ hh
      let ⟨hr2, hs2, hst2⟩ := hhalt₂ (hr1 ▸ hh)
      ⟨hr2.trans hr1, hs2.trans hs1, by omega⟩,
    hsymA₂.trans hsymA₁, hsymW₂.trans hsymW₁, hin₂.trans hin₁,
    fun j hjc hnj ↦ ⟨(hmod₂ j hjc hnj).1.trans (hmod₁ j hjc hnj).1,
      (hmod₂ j hjc hnj).2.trans (hmod₁ j hjc hnj).2⟩,
    hI₂, fun hl₂ ↦ ?_, fun hc4 ↦ ?_, fun d rest hlive hdrop hm ↦ ?_⟩
  · have hl₁ : r₁.halted = false := by
      by_contra hne
      have h1 := Bool.eq_true_of_not_eq_false hne
      rw [(hhalt₂ h1).1, h1] at hl₂; cases hl₂
    exact ⟨(hcode₂ hl₂).1, le_trans (hcode₁ hl₁).2 (hcode₂ hl₂).2⟩
  · have hmono₁ : r.halted = true → r₁.halted = true := fun h ↦ by rw [(hhalt₁ h).1]; exact h
    have hmono₂ : r₁.halted = true → r₂.halted = true := fun h ↦ by rw [(hhalt₂ h).1]; exact h
    exact stepBudget_mono
      (stepBudget_seq hmono₁ hmono₂ (hbd₁ (by omega)) (hbd₂ (by omega)))
      (by omega) (by omega) (by omega)
  · have hpair : ∀ b₁ b₂, encodeHeadMove d = [b₁, b₂] →
        (∀ rB : SimReg, rB.carry = b₁ →
          f2 rB (some (.bit b₂)) = (setMove rB d, some (.bit b₂), .right)) →
        ∃ rM : SimReg, rM.halted = false ∧ rM.acc = r.acc ∧ rM.wOut = r.wOut ∧
          rM.dIn = r.dIn ∧ rM.dW = r.dW ∧ r₂ = setMove rM d ∧
          p₂ = pos + 2 ∧ tc.rem s ≤ tc.rem s₂ + 2 := by
      intro b₁ b₂ hcodeD hf2
      have hdrop1 : code.drop pos = b₁ :: (b₂ :: rest) := by rw [hdrop, hcodeD]; rfl
      rcases hex₁ b₁ (b₂ :: rest) hlive hdrop1 (by omega) with
        ⟨rA, hlA, haccA, _, _, _, hwOA, hdIA, hdWA, hr1_eq, hp1_eq, hrem₁⟩
      have hp1 : p₁ = pos + 1 := hp1_eq rfl
      have hdrop2 : code.drop p₁ = b₂ :: rest := by rw [hp1]; exact (code_drop_cons hdrop1).2.2
      rcases hex₂ b₂ rest (by rw [hr1_eq]; exact hlA) hdrop2 (by omega) with
        ⟨rB, hlB, haccB, hcarB, _, _, hwOB, hdIB, hdWB, hr2_eq, hp2_eq, hrem₂⟩
      have hcarEq : rB.carry = b₁ := by rw [hcarB, hr1_eq]
      refine ⟨rB, hlB, by rw [haccB, hr1_eq]; exact haccA, by rw [hwOB, hr1_eq]; exact hwOA,
        by rw [hdIB, hr1_eq]; exact hdIA, by rw [hdWB, hr1_eq]; exact hdWA,
        by rw [hr2_eq, hf2 rB hcarEq], by rw [hp2_eq (by rw [hf2 rB hcarEq]), hp1], by omega⟩
    cases d with
    | left => exact hpair false false rfl (fun rB hc ↦ by dsimp only [f2]; rw [hc])
    | stay => exact hpair false true rfl (fun rB hc ↦ by dsimp only [f2]; rw [hc])
    | right => exact hpair true false rfl (fun rB hc ↦ by dsimp only [f2]; rw [hc])

/-- Unified execution theorem for `skipEntryCode`: advances past one complete
`encodeTransitionEntry` on valid encodings and releases `4 * (tc.C - 4)` slack when `4 ≤ tc.C`. -/
theorem exec_skipEntryCode {k : ℕ} (codeT : Fin k) {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc) (hnm : ¬ mod codeT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos) :
    ∃ r' s' steps pos',
      (skipEntryCode codeT tick).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 8) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos') ∧
      (4 ≤ tc.C → StepBudget tc r r' s s' steps (4 * (tc.C - 4)) 10 8) ∧
      (∀ n (out : Fin (n + 3) × Option Bool × HeadMove × HeadMove) rest,
        r.halted = false → code.drop pos = encodeTransitionEntry n out ++ rest →
        (encodeTransitionEntry n out).length ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧
        pos' = pos + (encodeTransitionEntry n out).length ∧
        tc.rem s ≤ tc.rem s' + (encodeTransitionEntry n out).length) := by
  rcases exec_skipUnaryCode codeT tc hloc hnm hbd hInv hcode with
    ⟨r₁, s₁, st₁, p₁, he₁, hh₁, hsa₁, hsw₁, hin₁, hm₁, hI₁, hc₁, hbd₁, hex₁⟩
  rcases exec_readOptBoolCode codeT tc hloc hnm hbd hI₁ (fun h ↦ (hc₁ h).1) with
    ⟨r₂, s₂, st₂, p₂, he₂, hh₂, hsa₂, hsw₂, hin₂, hm₂, hI₂, hc₂, hbd₂, hex₂⟩
  rcases exec_readHeadMoveCode codeT tc hloc hnm (fun r d ↦ { r with dIn := d })
      (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩) hbd hI₂ (fun h ↦ (hc₂ h).1) with
    ⟨r₃, s₃, st₃, p₃, he₃, hh₃, hsa₃, hsw₃, hin₃, hm₃, hI₃, hc₃, hbd₃, hex₃⟩
  rcases exec_readHeadMoveCode codeT tc hloc hnm (fun r d ↦ { r with dW := d })
      (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩) hbd hI₃ (fun h ↦ (hc₃ h).1) with
    ⟨r₄, s₄, st₄, p₄, he₄, hh₄, hsa₄, hsw₄, hin₄, hm₄, hI₄, hc₄, hbd₄, hex₄⟩
  have hmono1 : r.halted = true → r₁.halted = true := fun h ↦ by rw [(hh₁ h).1]; exact h
  have hmono2 : r₁.halted = true → r₂.halted = true := fun h ↦ by rw [(hh₂ h).1]; exact h
  have hmono3 : r₂.halted = true → r₃.halted = true := fun h ↦ by rw [(hh₃ h).1]; exact h
  have hmono4 : r₃.halted = true → r₄.halted = true := fun h ↦ by rw [(hh₄ h).1]; exact h
  refine ⟨r₄, s₄, st₁ + (st₂ + (st₃ + st₄)), p₄, he₁.seq (he₂.seq (he₃.seq he₄)),
    fun hh ↦ ?_,
    hsa₄.trans (hsa₃.trans (hsa₂.trans hsa₁)), hsw₄.trans (hsw₃.trans (hsw₂.trans hsw₁)),
    hin₄.trans (hin₃.trans (hin₂.trans hin₁)),
    fun j hjc hnj ↦ ⟨(hm₄ j hjc hnj).1.trans ((hm₃ j hjc hnj).1.trans
        ((hm₂ j hjc hnj).1.trans (hm₁ j hjc hnj).1)),
      (hm₄ j hjc hnj).2.trans ((hm₃ j hjc hnj).2.trans
        ((hm₂ j hjc hnj).2.trans (hm₁ j hjc hnj).2))⟩,
    hI₄, fun hl₄ ↦ ?_, fun hc4 ↦ ?_, fun n out rest hlive hdrop hrem ↦ ?_⟩
  · rcases hh₁ hh with ⟨hr1, hs1, ht1⟩
    rcases hh₂ (hr1 ▸ hh) with ⟨hr2, hs2, ht2⟩
    rcases hh₃ (hr2 ▸ hr1 ▸ hh) with ⟨hr3, hs3, ht3⟩
    rcases hh₄ (hr3 ▸ hr2 ▸ hr1 ▸ hh) with ⟨hr4, hs4, ht4⟩
    exact ⟨hr4.trans (hr3.trans (hr2.trans hr1)), hs4.trans (hs3.trans (hs2.trans hs1)), by omega⟩
  · have hl₃ : r₃.halted = false := by
      by_contra h; exact absurd (hmono4 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₄]; decide)
    have hl₂ : r₂.halted = false := by
      by_contra h; exact absurd (hmono3 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₃]; decide)
    have hl₁ : r₁.halted = false := by
      by_contra h; exact absurd (hmono2 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₂]; decide)
    exact ⟨(hc₄ hl₄).1,
      le_trans (hc₁ hl₁).2 (le_trans (hc₂ hl₂).2 (le_trans (hc₃ hl₃).2 (hc₄ hl₄).2))⟩
  · have hb34 := stepBudget_seq hmono3 hmono4 (hbd₃ hc4) (hbd₄ hc4)
    have hb234 := stepBudget_seq hmono2 (fun h ↦ hmono4 (hmono3 h)) (hbd₂ hc4) hb34
    have hb1234 := stepBudget_seq hmono1 (fun h ↦ hmono4 (hmono3 (hmono2 h))) (hbd₁ hc4) hb234
    exact stepBudget_mono hb1234 (by omega) (by omega) (by omega)
  · rcases out with ⟨q', w', dIn', dW'⟩
    have hlDIn : (encodeHeadMove dIn').length = 2 := by cases dIn' <;> rfl
    have hlDW : (encodeHeadMove dW').length = 2 := by cases dW' <;> rfl
    have hlen_entry : (encodeTransitionEntry n (q', w', dIn', dW')).length =
        (q'.val + 1) + (encodeOptBool w').length + 2 + 2 := by
      change (encodeUnaryPref q'.val ++ encodeOptBool w' ++ encodeHeadMove dIn' ++
        encodeHeadMove dW').length = _
      simp only [List.length_append, length_encodeUnaryPref, hlDIn, hlDW]
    have hdrop1 : code.drop pos = encodeUnaryPref q'.val ++
        (encodeOptBool w' ++ (encodeHeadMove dIn' ++ (encodeHeadMove dW' ++ rest))) := by
      have h' : code.drop pos = encodeUnaryPref q'.val ++ encodeOptBool w' ++
          encodeHeadMove dIn' ++ encodeHeadMove dW' ++ rest := hdrop
      simpa [List.append_assoc] using h'
    rcases hex₁ q'.val _ hlive hdrop1 (by omega) with ⟨hl₁, hacc₁, hp₁, hrem₁⟩
    have hdrop2 : code.drop p₁ = encodeOptBool w' ++
        (encodeHeadMove dIn' ++ (encodeHeadMove dW' ++ rest)) := by
      rw [hp₁, show pos + q'.val + 1 = pos + (q'.val + 1) by omega, ← List.drop_drop, hdrop1,
        List.drop_left' (length_encodeUnaryPref q'.val)]
    rcases hex₂ w' _ hl₁ hdrop2 (by omega) with ⟨hl₂, hacc₂, _, hp₂, hrem₂⟩
    have hdrop3 : code.drop p₂ = encodeHeadMove dIn' ++ (encodeHeadMove dW' ++ rest) := by
      rw [hp₂, ← List.drop_drop, hdrop2, List.drop_left]
    rcases hex₃ dIn' _ hl₂ hdrop3 (by omega) with ⟨rM3, hlM3, haccM3, _, _, _, hr3_eq, hp₃, hrem₃⟩
    have hdrop4 : code.drop p₃ = encodeHeadMove dW' ++ rest := by
      rw [hp₃, ← List.drop_drop, hdrop3, List.drop_left' hlDIn]
    rcases hex₄ dW' _ (by rw [hr3_eq]; exact hlM3) hdrop4 (by omega) with
      ⟨rM4, hlM4, haccM4, _, _, _, hr4_eq, hp₄, hrem₄⟩
    exact ⟨by rw [hr4_eq]; exact hlM4,
      by rw [hr4_eq]; exact haccM4.trans (by rw [hr3_eq]; exact haccM3.trans (hacc₂.trans hacc₁)),
      by rw [hp₄, hp₃, hp₂, hp₁, hlen_entry]; omega, by omega⟩

/-- Non-vacuity witness exercising `encodeNormTM1_split`, `tickSkipContract`,
`exec_checkHaltedState`, and `exec_skipEntryCode` on a concrete normalized machine. -/
private theorem witness_universalCodeScanner :
    let N : NormTM1 := ⟨0, fun q _ _ ↦ (q, none, .stay, .stay)⟩
    let code : List Bool := encodeNormTM1 N
    let input : List Bool := []
    let s : TapeState 2 Bool SimSym input :=
      ⟨0, Nat.zero_le _, fun i ↦ if i = 0 then encodeBits code else encodeUnaryTape 1,
        fun i ↦ if i = 0 then (N.numStates + 1 : ℤ) else 1⟩
    (∃ st : ℕ, (checkHaltedState (k := 2) 1).Exec input (SimReg.init, s)
        ({ SimReg.init with halted := true, acc := true }, s) st (max 1 code.length)) ∧
    (∃ r' s' st p',
      (skipEntryCode (k := 2) 0 RegProg.skip).Exec input (SimReg.init, s) (r', s') st
        (max 1 code.length) ∧ r'.halted = false ∧
      p' = (N.numStates + 1) + (encodeTransitionEntry N.numStates (N.δ 0 none none)).length) := by
  intro N code input s
  have hbd : max 1 code.length ≤ max 1 code.length := le_rfl
  have hcode_len : 1 ≤ code.length := by
    dsimp only [code]; rw [encodeNormTM1_eq_table, List.length_append, length_encodeUnaryPref]
    omega
  have hM1 : (1 : ℕ) ≤ max 1 code.length := le_max_left _ _
  have hMc : code.length ≤ max 1 code.length := le_max_right _ _
  have habs_of : ∀ (M : ℕ) (p : ℤ), (M : ℤ) < |p| → (M : ℤ) < p ∨ p < -(M : ℤ) := fun M p hp ↦ by
    rcases le_or_gt 0 p with h | h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hp)
    · exact Or.inr (by rw [abs_of_neg h] at hp; omega)
  have hs_sp : s.UsesSpace (max 1 code.length) := fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · refine ⟨by simp [s, N], fun p hp ↦ ?_⟩
      simp only [s]; have habs := habs_of (max 1 code.length) p hp
      by_cases hp0 : p < -1; · exact encodeBits_lt_neg_one hp0
      · exact encodeBits_ge_len (by omega)
    · have hne0 : (⟨1, hi⟩ : Fin 2) ≠ 0 := by intro h; cases h
      refine ⟨by simp [s], fun p hp ↦ ?_⟩
      simp only [s, hne0, ↓reduceIte]; have habs := habs_of (max 1 code.length) p hp
      by_cases hp0 : p < -1; · exact encodeUnaryTape_of_lt_neg_one hp0
      · exact encodeUnaryTape_of_ge (by omega)
    · omega
  constructor
  · rcases exec_checkHaltedState (k := 2) 1 (r := SimReg.init) (s := s) (q := 1)
        (by omega) hs_sp (fun _ ↦ ⟨rfl, rfl⟩) with ⟨st, he, _⟩
    exact ⟨st, by simpa [show SimReg.init.halted = false from rfl] using he⟩
  · have hsplit := encodeNormTM1_split N 0 none none []
    simp only [List.append_nil, Fin.val_zero, zero_mul, optBoolIdx_none, add_zero, List.take_zero,
      List.flatMap_nil] at hsplit
    have hdrop : code.drop (N.numStates + 1) =
        encodeTransitionEntry N.numStates (N.δ 0 none none) ++
          ((normTM1TableEntries N).drop 1).flatMap (encodeTransitionEntry N.numStates) := by
      dsimp only [code]; rw [hsplit, List.append_assoc]
      exact List.drop_left' (length_encodeUnaryPref N.numStates)
    have hpos_le : N.numStates + 1 ≤ code.length := by
      have := congrArg List.length hsplit
      simp only [length_encodeUnaryPref, List.length_append] at this; dsimp only [code]; omega
    rcases exec_skipEntryCode (k := 2) 0 (tickSkipContract (max 1 code.length) code.length)
        (tickLocal_skip _ _) (fun h ↦ h) (r := SimReg.init) (s := s) (code := code)
        (pos := N.numStates + 1) hbd hs_sp (fun _ ↦ ⟨hpos_le, rfl, rfl⟩) with
      ⟨r', s', st, p', he, _, _, _, _, _, _, _, _, hex⟩
    have hentry_le : (encodeTransitionEntry N.numStates (N.δ 0 none none)).length ≤
        code.length + 1 := by
      have := congrArg List.length hdrop; simp only [List.length_drop, List.length_append] at this
      omega
    rcases hex N.numStates (N.δ 0 none none) _ rfl hdrop hentry_le with ⟨hl', _, hp', _⟩
    exact ⟨r', s', st, p', he, hl', hp'⟩

end PaperLib.Computability.SchaeferHolantKernel
