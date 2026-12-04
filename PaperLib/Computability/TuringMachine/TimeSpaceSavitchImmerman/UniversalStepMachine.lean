module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalTableLookup
import Mathlib.Tactic.Linarith

/-!
# Universal Single-Step Simulator for Normalized Single-Work-Tape Turing Machines

This module completes the parameterized single-step universal simulator `simStepProg` for
normalized single-work-tape Turing machines (`NormTM1`) by adding `rewindCodeTape` and
`applySimMoves`, and proves the unified execution theorem `exec_simStepProg` covering both
unconditional arbitrary-code termination with potential-decreasing step budgets and exact
single-step simulation in both open (`fenced = false`) and space-fenced (`fenced = true`) modes.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.rewindCodeTape`: tick-metered code-tape rewinder.
- `PaperLib.Computability.SchaeferHolantKernel.applySimMoves`: open/fenced simulated move updater.
- `PaperLib.Computability.SchaeferHolantKernel.simStepProg`: complete single-step universal
  simulator.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_rewindCodeTape`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_applySimMoves`: correctness of rewinding and
  move application.
- `PaperLib.Computability.SchaeferHolantKernel.exec_simStepProg`: unified termination and exact
  single-step simulation theorem.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 3, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

private lemma simSym_toOptBool_map (o : Option Bool) :
    (match o.map SimSym.bit with | some (.bit b) => some b | _ => none) = o := by
  cases o <;> rfl

/-- Rewind `codeT` back to position `0` while charging one `tick` per leftward step. -/
def rewindCodeTape {k : ℕ} (codeT : Fin k) (tick : RegProg SimReg k Bool SimSym) :
    RegProg SimReg k Bool SimSym :=
  RegProg.seq
    (RegProg.ite (fun r _ _ ↦ !r.halted)
      (.act (stepOne codeT fun r sym ↦ (r, sym, .left))) .skip)
    (RegProg.seq
      (RegProg.whileLoop (fun r _ w ↦ !r.halted && decide (w codeT ≠ some .sep))
        (RegProg.seq tick
          (RegProg.ite (fun r _ _ ↦ !r.halted)
            (.act (stepOne codeT fun r sym ↦ (r, sym, .left))) .skip)))
      (RegProg.ite (fun r _ _ ↦ !r.halted)
        (.act (stepOne codeT fun r sym ↦ (r, sym, .right))) .skip))

@[simp] lemma rewindCodeTape_entry_isSome {k : ℕ} (codeT : Fin k)
    (tick : RegProg SimReg k Bool SimSym) :
    (rewindCodeTape codeT tick).entry.isSome = true := by rfl

/-- Unified execution theorem for `rewindCodeTape`. -/
theorem exec_rewindCodeTape {k : ℕ} (codeT : Fin k) {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc) (hnm : ¬ mod codeT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos) :
    ∃ r' s' steps,
      (rewindCodeTape codeT tick).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps = 3) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ r'.wOut = r.wOut ∧
      r'.dIn = r.dIn ∧ r'.dW = r.dW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code 0) ∧
      (4 ≤ tc.C → steps + tc.Φ s' ≤
        tc.Φ s + (if r.halted then 3 else if r'.halted then tc.haltCost + 8 else 5)) ∧
      (r.halted = false → pos ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧ tc.rem s ≤ tc.rem s' + pos) := by
  by_cases hh : r.halted = true
  · have hExec : (rewindCodeTape codeT tick).Exec input (r, s) (r, s) (1 + (1 + 1)) bound :=
      (RegProg.Exec.ite_false (tc.inv_space s hInv) (by simp [hh]) .skip).seq
        ((RegProg.Exec.while_false (tc.inv_space s hInv) (by simp [hh])).seq
          (RegProg.Exec.ite_false (tc.inv_space s hInv) (by simp [hh]) .skip))
    refine ⟨r, s, 1 + (1 + 1), hExec, fun _ ↦ ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ ↦ ⟨rfl, rfl⟩, hInv, (fun h ↦ by rw [hh] at h; cases h),
      fun _ ↦ by simp [hh]; omega, (fun h ↦ by rw [hh] at h; cases h)⟩
  · have hlive : r.halted = false := Bool.eq_false_iff.mpr hh
    have hsp0 := tc.inv_space s hInv
    have hc0 := hcode hlive
    have hb1 : 1 ≤ bound := le_trans (le_max_left 1 _) hbd
    have hL0 := exec_stepOne_keep codeT (r := r) .left (fun r ↦ r) hsp0 (by
      have hpos_le := hc0.1; have hcl := le_trans (le_max_right 1 _) hbd
      rw [hc0.2.1, HeadMove.toInt_left]; exact abs_le.mpr ⟨by omega, by omega⟩)
    set s0 := s.apply ((stepOne codeT fun r sym ↦ (r, sym, .left)).toTapeAction r)
    have hI0 := hloc s s0 (fun j hj ↦ hL0.2.2.2.2.1.2 j (fun heq ↦ hnm (heq ▸ hj)))
      hL0.2.2.2.2.2 hInv
    have hloop : ∀ (p : ℕ) (r₀ : SimReg) (s₀ : TapeState k Bool SimSym input),
        p ≤ code.length → tc.Inv s₀ → r₀.halted = false →
        s₀.workPos codeT = (p : ℤ) - 1 → s₀.work codeT = encodeBits code →
        ∃ r₁ s₁ st₁,
          (RegProg.whileLoop (fun r _ w ↦ !r.halted && decide (w codeT ≠ some .sep))
            (RegProg.seq tick (RegProg.ite (fun r _ _ ↦ !r.halted)
              (.act (stepOne codeT fun r sym ↦ (r, sym, .left))) .skip))).Exec
            input (r₀, s₀) (r₁, s₁) st₁ bound ∧
          r₁.symA = r₀.symA ∧ r₁.symW = r₀.symW ∧ r₁.wOut = r₀.wOut ∧
          r₁.dIn = r₀.dIn ∧ r₁.dW = r₀.dW ∧ s₁.inPos = s₀.inPos ∧
          (∀ j, j ≠ codeT → ¬ mod j → s₁.work j = s₀.work j ∧ s₁.workPos j = s₀.workPos j) ∧
          tc.Inv s₁ ∧
          (r₁.halted = false → s₁.workPos codeT = -1 ∧ s₁.work codeT = encodeBits code) ∧
          (4 ≤ tc.C → st₁ + tc.Φ s₁ ≤ tc.Φ s₀ + (if r₁.halted then tc.haltCost + 3 else 1)) ∧
          (p ≤ tc.rem s₀ → r₁.halted = false ∧ r₁.acc = r₀.acc ∧ tc.rem s₀ ≤ tc.rem s₁ + p) := by
      intro p
      induction p with
      | zero =>
        intro r₀ s₀ _ hIa hl0 hp0 hw0
        have hsep : s₀.work codeT (s₀.workPos codeT) = some .sep := by
          rw [hw0, hp0]; simp [encodeBits_def]
        refine ⟨r₀, s₀, 1,
          RegProg.Exec.while_false (tc.inv_space s₀ hIa) (by simp [hl0, hsep]),
          rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, hIa,
          fun _ ↦ ⟨by simpa using hp0, hw0⟩, fun _ ↦ by simp [hl0]; omega,
          fun _ ↦ ⟨hl0, rfl, by omega⟩⟩
      | succ p ih =>
        intro r₀ s₀ hp_le hIa hl0 hp0 hw0
        have hp_eq : s₀.workPos codeT = (p : ℤ) := by omega
        have hne_sep : s₀.work codeT (s₀.workPos codeT) ≠ some .sep := by
          rw [hw0, hp_eq, code_get_eq (by omega)]; simp
        rcases tc.exec_live r₀ s₀ hIa hl0 with
          ⟨rA, sA, stA, heA, _, hsaA, hswA, hwOA, hdIA, hdWA, hinA, hmA, hIA, hliveA, hzeroA⟩
        have hpA : sA.workPos codeT = (p : ℤ) := (hmA codeT hnm).2.trans hp_eq
        have hwA : sA.work codeT = encodeBits code := (hmA codeT hnm).1.trans hw0
        by_cases hrA : rA.halted = true
        · refine ⟨rA, sA, (stA + 1) + 1 + 1,
            RegProg.Exec.while_true (tc.inv_space s₀ hIa) (by simp [hl0, hne_sep])
              (heA.seq (RegProg.Exec.ite_false (tc.inv_space sA hIA) (by simp [hrA]) .skip))
              (RegProg.Exec.while_false (tc.inv_space sA hIA) (by simp [hrA])),
            hsaA, hswA, hwOA, hdIA, hdWA, hinA, fun j _ hnj ↦ hmA j hnj, hIA,
            (fun h ↦ by rw [hrA] at h; cases h), fun hc4 ↦ ?_, fun hrem ↦ ?_⟩
          · have hz : tc.rem s₀ = 0 := by
              by_contra hnz
              have hl := (hliveA (Nat.pos_of_ne_zero hnz)).1; rw [hrA] at hl; cases hl
            have := (hzeroA hz).2.1; simp only [hrA, ↓reduceIte]; omega
          · have hl := (hliveA (by omega)).1; rw [hrA] at hl; cases hl
        · have hlA : rA.halted = false := Bool.eq_false_iff.mpr hrA
          have hrem_pos : 0 < tc.rem s₀ := by
            by_contra h0
            have := (hzeroA (Nat.eq_zero_of_not_pos h0)).1; rw [hlA] at this; cases this
          rcases hliveA hrem_pos with ⟨_, haccA, hremA, hpotA⟩
          have hL := exec_stepOne_keep codeT (r := rA) .left (fun r ↦ r) (tc.inv_space sA hIA) (by
            rw [hpA, HeadMove.toInt_left]
            have := le_trans (le_max_right 1 _) hbd; exact abs_le.mpr ⟨by omega, by omega⟩)
          set sB := sA.apply ((stepOne codeT fun r sym ↦ (r, sym, .left)).toTapeAction rA)
          have hIB := hloc sA sB (fun j hj ↦ hL.2.2.2.2.1.2 j (fun heq ↦ hnm (heq ▸ hj)))
            hL.2.2.2.2.2 hIA
          rcases ih rA sB (by omega) hIB.1 hlA
              (by rw [hL.2.2.1, hpA, HeadMove.toInt_left]; omega) (hL.2.2.2.1.trans hwA) with
            ⟨r₁, s₁, st₁, he1, hsa1, hsw1, hwO1, hdI1, hdW1, hin1, hm1, hI1, hc1, hbd1, hex1⟩
          refine ⟨r₁, s₁, (stA + (1 + 1)) + st₁ + 1,
            RegProg.Exec.while_true (tc.inv_space s₀ hIa) (by simp [hl0, hne_sep])
              (heA.seq (RegProg.Exec.ite_true (tc.inv_space sA hIA) (by simp [hlA]) hL.1)) he1,
            hsa1.trans hsaA, hsw1.trans hswA, hwO1.trans hwOA, hdI1.trans hdIA, hdW1.trans hdWA,
            hin1.trans (hL.2.1.trans hinA),
            fun j hjc hnj ↦ ⟨(hm1 j hjc hnj).1.trans ((hL.2.2.2.2.1.2 j hjc).1.trans (hmA j hnj).1),
              (hm1 j hjc hnj).2.trans ((hL.2.2.2.2.1.2 j hjc).2.trans (hmA j hnj).2)⟩,
            hI1, hc1, fun hc4 ↦ ?_, fun hrem ↦ ?_⟩
          · have hb1 := hbd1 hc4; rw [hIB.2.1] at hb1
            cases hr1 : r₁.halted <;>
              simp only [hr1, Bool.false_eq_true, ↓reduceIte] at hb1 ⊢ <;> omega
          · rcases hex1 (by rw [hIB.2.2]; omega) with ⟨hl1, hacc1, hrem1⟩
            exact ⟨hl1, hacc1.trans haccA, by rw [hIB.2.2] at hrem1; omega⟩
    rcases hloop pos r s0 hc0.1 hI0.1 hlive
        (by rw [hL0.2.2.1, hc0.2.1, HeadMove.toInt_left]; omega) (hL0.2.2.2.1.trans hc0.2.2) with
      ⟨r₁, s₁, st₁, he₁, hsa₁, hsw₁, hwO₁, hdI₁, hdW₁, hin₁, hm₁, hI₁, hc₁, hbd₁, hex₁⟩
    by_cases hr₁ : r₁.halted = true
    · refine ⟨r₁, s₁, (1 + 1) + (st₁ + 1),
        (RegProg.Exec.ite_true hsp0 (by simp [hlive]) hL0.1).seq
          (he₁.seq (RegProg.Exec.ite_false (tc.inv_space s₁ hI₁) (by simp [hr₁]) .skip)),
        (fun h ↦ by rw [hlive] at h; cases h), hsa₁, hsw₁, hwO₁, hdI₁, hdW₁,
        hin₁.trans hL0.2.1, fun j hjc hnj ↦ ⟨(hm₁ j hjc hnj).1.trans (hL0.2.2.2.2.1.2 j hjc).1,
          (hm₁ j hjc hnj).2.trans (hL0.2.2.2.2.1.2 j hjc).2⟩,
        hI₁, (fun h ↦ by rw [hr₁] at h; cases h), fun hc4 ↦ ?_, fun _ hrem ↦ ?_⟩
      · have hb1 := hbd₁ hc4; rw [hI0.2.1] at hb1; simp [hlive, hr₁] at hb1 ⊢; omega
      · have hl := (hex₁ (by rw [hI0.2.2]; exact hrem)).1; rw [hr₁] at hl; cases hl
    · have hl₁ : r₁.halted = false := Bool.eq_false_iff.mpr hr₁
      rcases hc₁ hl₁ with ⟨hp1, hw1⟩
      have hR1 := exec_stepOne_keep codeT (r := r₁) .right (fun r ↦ r) (tc.inv_space s₁ hI₁) (by
        rw [hp1, HeadMove.toInt_right]; exact abs_le.mpr ⟨by omega, by omega⟩)
      set s₂ := s₁.apply ((stepOne codeT fun r sym ↦ (r, sym, .right)).toTapeAction r₁)
      have hI₂ := hloc s₁ s₂ (fun j hj ↦ hR1.2.2.2.2.1.2 j (fun heq ↦ hnm (heq ▸ hj)))
        hR1.2.2.2.2.2 hI₁
      refine ⟨r₁, s₂, (1 + 1) + (st₁ + (1 + 1)),
        (RegProg.Exec.ite_true hsp0 (by simp [hlive]) hL0.1).seq
          (he₁.seq (RegProg.Exec.ite_true (tc.inv_space s₁ hI₁) (by simp [hl₁]) hR1.1)),
        (fun h ↦ by rw [hlive] at h; cases h), hsa₁, hsw₁, hwO₁, hdI₁, hdW₁,
        hR1.2.1.trans (hin₁.trans hL0.2.1),
        fun j hjc hnj ↦
          ⟨(hR1.2.2.2.2.1.2 j hjc).1.trans ((hm₁ j hjc hnj).1.trans (hL0.2.2.2.2.1.2 j hjc).1),
           (hR1.2.2.2.2.1.2 j hjc).2.trans ((hm₁ j hjc hnj).2.trans (hL0.2.2.2.2.1.2 j hjc).2)⟩,
        hI₂.1, fun _ ↦ ⟨Nat.zero_le _, by rw [hR1.2.2.1, hp1, HeadMove.toInt_right]; omega,
          hR1.2.2.2.1.trans hw1⟩, fun hc4 ↦ ?_, fun _ hrem ↦ ?_⟩
      · have hb1 := hbd₁ hc4; rw [hI0.2.1] at hb1; rw [hI₂.2.1]; simp [hlive, hl₁] at hb1 ⊢; omega
      · rcases hex₁ (by rw [hI0.2.2]; exact hrem) with ⟨_, hacc₁, hrem₁⟩
        exact ⟨hl₁, hacc₁, by rw [hI₂.2.2, ← hI0.2.2]; exact hrem₁⟩

/-- Apply the decoded simulated transition (`wOut`, `dIn`, `dW`) to the input head and `workT`;
when `fenced = true`, immediately halt with `acc = false` if `workT` steps onto a `.sep` fence. -/
def applySimMoves {k : ℕ} (fenced : Bool) (workT : Fin k) : RegProg SimReg k Bool SimSym :=
  RegProg.seq
    (RegProg.ite (fun r _ _ ↦ !r.halted)
      (.act fun r _ w ↦
        (r, fun j ↦ if j = workT then r.wOut.map SimSym.bit else w j,
         r.dIn, fun j ↦ if j = workT then r.dW else .stay))
      .skip)
    (if fenced then
      RegProg.ite (fun r _ w ↦ !r.halted && decide (w workT = some .sep))
        (.act fun r _ w ↦ ({ r with halted := true, acc := false }, w, .stay, fun _ ↦ .stay))
        .skip
    else .skip)

/-- Execution theorem for `applySimMoves`. -/
theorem exec_applySimMoves {k : ℕ} (fenced : Bool) (workT : Fin k) {input : List Bool}
    {r : SimReg} {s : TapeState k Bool SimSym input} {bound : ℕ}
    (hs : s.UsesSpace bound) (hpos : r.halted = false → |s.workPos workT| + 1 ≤ (bound : ℤ)) :
    ∃ r' s' steps,
      (applySimMoves fenced workT).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 2) ∧
      (r.halted = false → steps ≤ 4 ∧
        s'.inPos = r.dIn.moveNat s.inPos input.length ∧
        s'.workPos workT = s.workPos workT + r.dW.toInt ∧
        s'.work workT = Function.update (s.work workT) (s.workPos workT) (r.wOut.map SimSym.bit) ∧
        (∀ j, j ≠ workT → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
        s'.UsesSpace bound ∧
        (fenced = false → r' = r) ∧
        (fenced = true →
          r' = if s'.work workT (s'.workPos workT) = some .sep then
            { r with halted := true, acc := false } else r)) := by
  by_cases hh : r.halted = true
  · cases fenced
    · refine ⟨r, s, 1 + 0,
        (RegProg.Exec.ite_false hs (by simp [hh]) .skip).seq RegProg.Exec.skip,
        fun _ ↦ ⟨rfl, rfl, by omega⟩, (fun h ↦ by rw [hh] at h; cases h)⟩
    · refine ⟨r, s, 1 + 1,
        (RegProg.Exec.ite_false hs (by simp [hh]) .skip).seq
          (RegProg.Exec.ite_false hs (by simp [hh]) .skip),
        fun _ ↦ ⟨rfl, rfl, by omega⟩, (fun h ↦ by rw [hh] at h; cases h)⟩
  · have hlive : r.halted = false := Bool.eq_false_iff.mpr hh
    let fMove : RegTapeAction SimReg k Bool SimSym := fun r _ w ↦
      (r, fun j ↦ if j = workT then r.wOut.map SimSym.bit else w j,
       r.dIn, fun j ↦ if j = workT then r.dW else .stay)
    have hdW_le : |r.dW.toInt| ≤ 1 := by
      cases r.dW
      · rw [HeadMove.toInt_left]; norm_num
      · rw [HeadMove.toInt_stay]; norm_num
      · rw [HeadMove.toInt_right]; norm_num
    have hnew_pos : |s.workPos workT + r.dW.toInt| ≤ (bound : ℤ) := by
      have h1 := hpos hlive
      have h2 := abs_add_le (s.workPos workT) r.dW.toInt; linarith
    have hs1_sp : (s.apply (fMove.toTapeAction r)).UsesSpace bound := by
      intro j
      by_cases hj : j = workT
      · subst hj
        refine ⟨by simpa [fMove, RegTapeAction.toTapeAction_apply] using hnew_pos, fun p hp ↦ ?_⟩
        simp only [TapeState.apply_work, fMove, RegTapeAction.toTapeAction_apply, ↓reduceIte]
        have hne : p ≠ s.workPos j := fun h ↦ absurd (hs j).1 (not_le_of_gt (h ▸ hp))
        rw [Function.update_of_ne hne]; exact (hs j).2 p hp
      · simpa [fMove, RegTapeAction.toTapeAction_apply, hj] using hs j
    set s1 := s.apply (fMove.toTapeAction r)
    have hMove : (RegProg.ite (fun r _ _ ↦ !r.halted) (.act fMove) .skip).Exec
        input (r, s) (r, s1) (1 + 1) bound :=
      RegProg.Exec.ite_true hs (by simp [hlive]) (RegProg.Exec.act hs hs1_sp)
    have hs1_in : s1.inPos = r.dIn.moveNat s.inPos input.length := by
      simp [s1, fMove, RegTapeAction.toTapeAction_apply]
    have hs1_wp : s1.workPos workT = s.workPos workT + r.dW.toInt := by
      simp [s1, fMove, RegTapeAction.toTapeAction_apply]
    have hs1_w : s1.work workT =
        Function.update (s.work workT) (s.workPos workT) (r.wOut.map SimSym.bit) := by
      funext p; simp [s1, fMove, RegTapeAction.toTapeAction_apply]
    have hs1_oth : ∀ j, j ≠ workT → s1.work j = s.work j ∧ s1.workPos j = s.workPos j := fun j hj ↦
      by simp [s1, fMove, RegTapeAction.toTapeAction_apply, hj]
    cases fenced
    · refine ⟨r, s1, (1 + 1) + 0, hMove.seq RegProg.Exec.skip,
        (fun h ↦ by rw [hlive] at h; cases h),
        fun _ ↦ ⟨by omega, hs1_in, hs1_wp, hs1_w, hs1_oth, hs1_sp, fun _ ↦ rfl, fun h ↦ by cases h⟩⟩
    · by_cases hsep : s1.work workT (s1.workPos workT) = some .sep
      · let fHalt : RegTapeAction SimReg k Bool SimSym :=
          fun r _ w ↦ ({ r with halted := true, acc := false }, w, .stay, fun _ ↦ .stay)
        have hs2_eq : s1.apply (fHalt.toTapeAction r) = s1 := by
          apply TapeState.ext
          · simp [fHalt, RegTapeAction.toTapeAction_apply]
          · funext j; simp [fHalt, RegTapeAction.toTapeAction_apply]
          · funext j; simp [fHalt, RegTapeAction.toTapeAction_apply]
        have hH := RegProg.Exec.act (f := fHalt) (r := r) hs1_sp (by rw [hs2_eq]; exact hs1_sp)
        rw [hs2_eq] at hH
        refine ⟨{ r with halted := true, acc := false }, s1, (1 + 1) + (1 + 1),
          hMove.seq (RegProg.Exec.ite_true hs1_sp (by simp [hlive, hsep]) hH),
          (fun h ↦ by rw [hlive] at h; cases h),
          fun _ ↦ ⟨by omega, hs1_in, hs1_wp, hs1_w, hs1_oth, hs1_sp, (fun h ↦ by cases h),
            fun _ ↦ by simp [hsep]⟩⟩
      · refine ⟨r, s1, (1 + 1) + 1,
          hMove.seq (RegProg.Exec.ite_false hs1_sp (by simp [hlive, hsep]) .skip),
          (fun h ↦ by rw [hlive] at h; cases h),
          fun _ ↦ ⟨by omega, hs1_in, hs1_wp, hs1_w, hs1_oth, hs1_sp, (fun h ↦ by cases h),
            fun _ ↦ by simp [hsep]⟩⟩

/-! ### Section 4: Complete Single-Step Universal Simulator `simStepProg` -/

/-- Parameterized single-step universal simulator for normalized single-work-tape Turing
machines. Executes: (0) halted-state check, (1) current-symbol read, (2) header skip,
(3) unary-state erase and `9q`-entry skip, (4) `(a, b)`-offset entry skip, (5) transition-entry
read into `stateT` and registers, (6) code-tape rewind, and (7) simulated tape/head update
(with optional `.sep`-fence space-overflow check when `fenced = true`). -/
def simStepProg {k : ℕ} (fenced : Bool) (workT codeT stateT : Fin k)
    (tick : RegProg SimReg k Bool SimSym) : RegProg SimReg k Bool SimSym :=
  RegProg.seq (checkHaltedState stateT)
    (RegProg.seq (readCurrentSyms workT)
      (RegProg.seq (skipUnaryCode codeT tick)
        (RegProg.seq (eraseStateAndSkip9 codeT stateT tick)
          (RegProg.seq (skipOffsetCode codeT tick)
            (RegProg.seq (readEntryCode codeT stateT tick)
              (RegProg.seq (rewindCodeTape codeT tick)
                (applySimMoves fenced workT)))))))

/-- Unified execution theorem for `simStepProg`, establishing both unconditional arbitrary-code
termination with potential-decreasing step budget (for `12 ≤ tc.C`) and exact single-step
simulation of `normTM1StepCfg` / `normTM1StepSpaceCfg` on valid `encodeNormTM1 N ++ pad`. -/
theorem exec_simStepProg {k : ℕ} (fenced : Bool) (workT codeT stateT : Fin k)
    (hwc : workT ≠ codeT) (hws : workT ≠ stateT) (hcs : codeT ≠ stateT)
    {input : List Bool} {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound L : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc)
    (hnmW : ¬ mod workT) (hnmC : ¬ mod codeT) (hnmS : ¬ mod stateT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {q : ℕ}
    (hbd : max 1 code.length ≤ bound) (hq_bd : q ≤ bound)
    (hInv : tc.Inv s) (hlive : r.halted = false)
    (hcode : HasCodeAt s codeT code 0) (hstate : HasUnaryAt s stateT q)
    (hwork_open : fenced = false → |s.workPos workT| + 1 ≤ (bound : ℤ))
    (hwork_fenced : fenced = true → 1 ≤ L ∧ L + 1 ≤ bound ∧ |s.workPos workT| ≤ (L : ℤ) ∧
      s.work workT (-(L + 1 : ℤ)) = some .sep ∧ s.work workT (L + 1 : ℤ) = some .sep ∧
      (∀ p : ℤ, |p| ≤ (L : ℤ) → s.work workT p ≠ some .sep)) :
    ∃ r' s' steps q',
      (simStepProg fenced workT codeT stateT tick).Exec input (r, s) (r', s') steps bound ∧
      (∀ j, j ≠ workT → j ≠ codeT → j ≠ stateT → ¬ mod j →
        s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      |s'.workPos workT| ≤ |s.workPos workT| + 1 ∧
      (r'.halted = false → HasCodeAt s' codeT code 0 ∧ HasUnaryAt s' stateT q' ∧
        q' ≤ code.length) ∧
      (fenced = true → r'.halted = false → |s'.workPos workT| ≤ (L : ℤ) ∧
        s'.work workT (-(L + 1 : ℤ)) = some .sep ∧ s'.work workT (L + 1 : ℤ) = some .sep ∧
        (∀ p : ℤ, |p| ≤ (L : ℤ) → s'.work workT p ≠ some .sep)) ∧
      (12 ≤ tc.C → steps + tc.Φ s' + (if r'.halted then 0 else 2) ≤
        tc.Φ s + (if r'.halted then tc.haltCost + 225 else 0)) ∧
      (∀ (N : NormTM1) (pad : List Bool) (c : MultiTapeTM.Cfg N.toTM input),
        code = encodeNormTM1 N ++ pad →
        q = (c.q : Fin (N.numStates + 3)).val →
        s.inPos = c.inPos →
        (if fenced then HasFencedWorkAt s workT L (c.work 0) (c.workPos 0)
          else HasWorkAt s workT (c.work 0) (c.workPos 0)) →
        2 * (encodeNormTM1 N).length ≤ tc.rem s →
        let c' := normTM1StepCfg N input c
        ((c.q : Fin (N.numStates + 3)).val = 1 →
          r'.halted = true ∧ r'.acc = true ∧ tc.rem s' = tc.rem s) ∧
        ((c.q : Fin (N.numStates + 3)).val = 2 →
          r'.halted = true ∧ r'.acc = false ∧ tc.rem s' = tc.rem s) ∧
        ((c.q : Fin (N.numStates + 3)).val ≠ 1 → (c.q : Fin (N.numStates + 3)).val ≠ 2 →
          tc.rem s ≤ tc.rem s' + 2 * (encodeNormTM1 N).length ∧
          (fenced = false → r'.halted = false ∧ q' = (c'.q : Fin (N.numStates + 3)).val ∧
            s'.inPos = c'.inPos ∧ HasWorkAt s' workT (c'.work 0) (c'.workPos 0)) ∧
          (fenced = true →
            (|c'.workPos 0| ≤ (L : ℤ) → r'.halted = false ∧
              q' = (c'.q : Fin (N.numStates + 3)).val ∧ s'.inPos = c'.inPos ∧
              HasFencedWorkAt s' workT L (c'.work 0) (c'.workPos 0)) ∧
            (¬ |c'.workPos 0| ≤ (L : ℤ) → r'.halted = true ∧ r'.acc = false)))) := by
  have hb1 : 1 ≤ bound := le_trans (le_max_left 1 _) hbd
  -- Phase 0: checkHaltedState
  rcases exec_checkHaltedState stateT (r := r) (s := s) (q := q) (by omega)
      (tc.inv_space s hInv) (fun _ ↦ hstate) with ⟨st₀, he₀, hst₀⟩
  set r₀ : SimReg := if r.halted then r else
    if q = 1 then { r with halted := true, acc := true }
    else if q = 2 then { r with halted := true, acc := false } else r
  -- Phase 1: readCurrentSyms
  rcases exec_readCurrentSyms workT (r := r₀) (s := s) (tc.inv_space s hInv) with
    ⟨st₁, he₁, hst₁T, hst₁F⟩
  set bW : Option Bool :=
    match s.work workT (s.workPos workT) with | some (.bit x) => some x | _ => none
  set r₁ : SimReg := if r₀.halted then r₀ else { r₀ with symA := input[s.inPos]?, symW := bW }
  -- Phase 2: skipUnaryCode (header)
  rcases exec_skipUnaryCode codeT tc hloc hnmC hbd hInv (fun _ ↦ hcode) (r := r₁) with
    ⟨r₂, s₂, st₂, p₂, he₂, hh₂, hsa₂, hsw₂, hin₂, hm₂, hI₂, hc₂, hbd₂, hex₂⟩
  have hst₂ : r₂.halted = false → HasUnaryAt s₂ stateT q := fun _ ↦
    ⟨(hm₂ stateT hcs.symm hnmS).2.trans hstate.1, (hm₂ stateT hcs.symm hnmS).1.trans hstate.2⟩
  -- Phase 3: eraseStateAndSkip9
  rcases exec_eraseStateAndSkip9 codeT stateT hcs tc hloc hnmC hnmS hbd hq_bd hI₂
      (fun h ↦ (hc₂ h).1) hst₂ with
    ⟨r₃, s₃, st₃, p₃, he₃, hh₃, hsa₃, hsw₃, hin₃, hm₃, hI₃, hc₃, hbd₃, hex₃⟩
  -- Phase 4: skipOffsetCode
  rcases exec_skipOffsetCode codeT tc hloc hnmC hbd hI₃ (fun h ↦ (hc₃ h).1) with
    ⟨r₄, s₄, st₄, p₄, he₄, hh₄, _, _, hin₄, hm₄, hI₄, hc₄, hbd₄, hex₄⟩
  have hst₄ : r₄.halted = false → HasUnaryAt s₄ stateT 0 := fun hl₄ ↦ by
    have hl₃ : r₃.halted = false := by
      by_contra h; have h1 := (hh₄ (Bool.eq_true_of_not_eq_false h)).1
      rw [h1, Bool.eq_true_of_not_eq_false h] at hl₄; cases hl₄
    exact ⟨(hm₄ stateT hcs.symm hnmS).2.trans (hc₃ hl₃).2.2.1,
      (hm₄ stateT hcs.symm hnmS).1.trans (hc₃ hl₃).2.2.2⟩
  -- Phase 5: readEntryCode
  rcases exec_readEntryCode codeT stateT hcs tc hloc hnmC hnmS hbd hI₄
      (fun h ↦ (hc₄ h).1) hst₄ with
    ⟨r₅, s₅, st₅, p₅, q₅, he₅, hh₅, _, _, hin₅, hm₅, hI₅, hc₅, hbd₅, hex₅⟩
  -- Phase 6: rewindCodeTape
  rcases exec_rewindCodeTape codeT tc hloc hnmC hbd hI₅ (fun h ↦ (hc₅ h).1) with
    ⟨r₆, s₆, st₆, he₆, hh₆, _, _, hwO₆, hdI₆, hdW₆, hin₆, hm₆, hI₆, hc₆, hbd₆, hex₆⟩
  -- Track workT unchanged through Phases 2–6
  have hw_eq6 : s₆.work workT = s.work workT ∧ s₆.workPos workT = s.workPos workT := by
    have h2 := hm₂ workT hwc hnmW
    have h3 := hm₃ workT hwc hws hnmW
    have h4 := hm₄ workT hwc hnmW
    have h5 := hm₅ workT hwc hws hnmW
    have h6 := hm₆ workT hwc hnmW
    exact ⟨h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans h2.1))),
      h6.2.trans (h5.2.trans (h4.2.trans (h3.2.trans h2.2)))⟩
  have hpos6 : r₆.halted = false → |s₆.workPos workT| + 1 ≤ (bound : ℤ) := fun _ ↦ by
    rw [hw_eq6.2]
    cases hf : fenced
    · exact hwork_open hf
    · rcases hwork_fenced hf with ⟨_, hLbd, hwp, _, _, _⟩; omega
  -- Phase 7: applySimMoves
  rcases exec_applySimMoves fenced workT (tc.inv_space s₆ hI₆) hpos6 with
    ⟨r₇, s₇, st₇, he₇, hh₇, hl₇⟩
  -- Local tick invariant preserved across Phase 7
  have hI₇ : tc.Inv s₇ ∧ tc.Φ s₇ = tc.Φ s₆ ∧ tc.rem s₇ = tc.rem s₆ := by
    by_cases hr₆ : r₆.halted = true
    · rcases hh₇ hr₆ with ⟨_, hs7, _⟩; rw [hs7]; exact ⟨hI₆, rfl, rfl⟩
    · have hl₆ : r₆.halted = false := Bool.eq_false_iff.mpr hr₆
      rcases hl₇ hl₆ with ⟨_, _, _, _, hoth, hsp7, _, _⟩
      exact hloc s₆ s₇ (fun j hj ↦ hoth j (fun heq ↦ hnmW (heq ▸ hj))) hsp7 hI₆
  -- Monotonicity of `halted` across Phases 0–7
  have hm01 : r₀.halted = true → r₁.halted = true := fun h ↦ by simp [r₁, h]
  have hm12 : r₁.halted = true → r₂.halted = true := fun h ↦ by rw [(hh₂ h).1]; exact h
  have hm23 : r₂.halted = true → r₃.halted = true := fun h ↦ by rw [(hh₃ h).1]; exact h
  have hm34 : r₃.halted = true → r₄.halted = true := fun h ↦ by rw [(hh₄ h).1]; exact h
  have hm45 : r₄.halted = true → r₅.halted = true := fun h ↦ by rw [(hh₅ h).1]; exact h
  have hm56 : r₅.halted = true → r₆.halted = true := fun h ↦ by rw [(hh₆ h).1]; exact h
  have hm67 : r₆.halted = true → r₇.halted = true := fun h ↦ by rw [(hh₇ h).1]; exact h
  have hlive_back : r₇.halted = false →
      r₀.halted = false ∧ r₁.halted = false ∧ r₂.halted = false ∧ r₃.halted = false ∧
      r₄.halted = false ∧ r₅.halted = false ∧ r₆.halted = false := fun hl7 ↦ by
    have h6 : r₆.halted = false := by
      by_contra h; exact absurd (hm67 (Bool.eq_true_of_not_eq_false h)) (by rw [hl7]; decide)
    have h5 : r₅.halted = false := by
      by_contra h; exact absurd (hm56 (Bool.eq_true_of_not_eq_false h)) (by rw [h6]; decide)
    have h4 : r₄.halted = false := by
      by_contra h; exact absurd (hm45 (Bool.eq_true_of_not_eq_false h)) (by rw [h5]; decide)
    have h3 : r₃.halted = false := by
      by_contra h; exact absurd (hm34 (Bool.eq_true_of_not_eq_false h)) (by rw [h4]; decide)
    have h2 : r₂.halted = false := by
      by_contra h; exact absurd (hm23 (Bool.eq_true_of_not_eq_false h)) (by rw [h3]; decide)
    have h1 : r₁.halted = false := by
      by_contra h; exact absurd (hm12 (Bool.eq_true_of_not_eq_false h)) (by rw [h2]; decide)
    have h0 : r₀.halted = false := by
      by_contra h; exact absurd (hm01 (Bool.eq_true_of_not_eq_false h)) (by rw [h1]; decide)
    exact ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨r₇, s₇, st₀ + (st₁ + (st₂ + (st₃ + (st₄ + (st₅ + (st₆ + st₇)))))), q₅,
    he₀.seq (he₁.seq (he₂.seq (he₃.seq (he₄.seq (he₅.seq (he₆.seq he₇)))))),
    fun j hjw hjc hjs hnj ↦ ?_, hI₇.1, ?_, fun hl7 ↦ ?_, fun hf hl7 ↦ ?_, fun hc12 ↦ ?_,
    fun N pad c hcode_eq hq_eq hin_eq hwork_c hrem_c ↦ ?_⟩
  · have h6j : s₆.work j = s.work j ∧ s₆.workPos j = s.workPos j :=
      ⟨(hm₆ j hjc hnj).1.trans ((hm₅ j hjc hjs hnj).1.trans
          ((hm₄ j hjc hnj).1.trans ((hm₃ j hjc hjs hnj).1.trans (hm₂ j hjc hnj).1))),
       (hm₆ j hjc hnj).2.trans ((hm₅ j hjc hjs hnj).2.trans
          ((hm₄ j hjc hnj).2.trans ((hm₃ j hjc hjs hnj).2.trans (hm₂ j hjc hnj).2)))⟩
    by_cases hr₆ : r₆.halted = true
    · rw [(hh₇ hr₆).2.1]; exact h6j
    · have h7j := (hl₇ (Bool.eq_false_iff.mpr hr₆)).2.2.2.2.1 j hjw
      exact ⟨h7j.1.trans h6j.1, h7j.2.trans h6j.2⟩
  · by_cases hr₆ : r₆.halted = true
    · rw [(hh₇ hr₆).2.1, hw_eq6.2]; omega
    · rcases hl₇ (Bool.eq_false_iff.mpr hr₆) with ⟨_, _, hwp, _, _, _, _, _⟩
      rw [hwp, hw_eq6.2]
      have hdW_le : |r₆.dW.toInt| ≤ 1 := by
        cases r₆.dW <;> simp [HeadMove.toInt_left, HeadMove.toInt_stay, HeadMove.toInt_right]
      linarith [abs_add_le (s.workPos workT) r₆.dW.toInt]
  · rcases hlive_back hl7 with ⟨_, _, _, _, _, hl5, hl6⟩
    rcases hl₇ hl6 with ⟨_, _, _, _, hoth, _, _, _⟩
    have hc7 : HasCodeAt s₇ codeT code 0 :=
      ⟨(hc₆ hl6).1, (hoth codeT hwc.symm).2.trans (hc₆ hl6).2.1,
       (hoth codeT hwc.symm).1.trans (hc₆ hl6).2.2⟩
    have hq6 : HasUnaryAt s₆ stateT q₅ :=
      ⟨(hm₆ stateT hcs.symm hnmS).2.trans (hc₅ hl5).2.2.1.1,
       (hm₆ stateT hcs.symm hnmS).1.trans (hc₅ hl5).2.2.1.2⟩
    have hq7 : HasUnaryAt s₇ stateT q₅ :=
      ⟨(hoth stateT hws.symm).2.trans hq6.1, (hoth stateT hws.symm).1.trans hq6.2⟩
    exact ⟨hc7, hq7, (hc₅ hl5).2.2.2⟩
  · rcases hlive_back hl7 with ⟨_, _, _, _, _, _, hl6⟩
    rcases hwork_fenced hf with ⟨hL1, _, hwp0, hfl, hfr, hmid⟩
    rcases hl₇ hl6 with ⟨_, _, hwp7, hw7, _, _, _, hr7_eq⟩
    have hr7f := hr7_eq hf
    have hne_sep : s₇.work workT (s₇.workPos workT) ≠ some .sep := by
      intro hsep; rw [ite_eq_left hsep] at hr7f; rw [hr7f] at hl7; cases hl7
    have hmid7 : ∀ p : ℤ, |p| ≤ (L : ℤ) → s₇.work workT p ≠ some .sep := fun p hp ↦ by
      rw [hw7, hw_eq6.1]
      by_cases hpe : p = s.workPos workT
      · rw [hpe, hw_eq6.2, Function.update_self]; cases r₆.wOut <;> simp
      · rw [hw_eq6.2, Function.update_of_ne hpe]; exact hmid p hp
    have hfl7 : s₇.work workT (-(L + 1 : ℤ)) = some .sep := by
      rw [hw7, hw_eq6.1, hw_eq6.2, Function.update_of_ne (by
        intro heq; rw [← heq] at hwp0; have := abs_le.mp hwp0; omega)]
      exact hfl
    have hfr7 : s₇.work workT (L + 1 : ℤ) = some .sep := by
      rw [hw7, hw_eq6.1, hw_eq6.2, Function.update_of_ne (by
        intro heq; rw [← heq] at hwp0; have := abs_le.mp hwp0; omega)]
      exact hfr
    have hwp7_le : |s₇.workPos workT| ≤ (L : ℤ) := by
      have hdW_le : |r₆.dW.toInt| ≤ 1 := by
        cases r₆.dW <;> simp [HeadMove.toInt_left, HeadMove.toInt_stay, HeadMove.toInt_right]
      have hbd1 : |s₇.workPos workT| ≤ (L : ℤ) + 1 := by
        rw [hwp7, hw_eq6.2]; linarith [abs_add_le (s.workPos workT) r₆.dW.toInt]
      by_contra hgt
      have habs : s₇.workPos workT = (L + 1 : ℤ) ∨ s₇.workPos workT = -(L + 1 : ℤ) := by
        rcases le_or_gt 0 (s₇.workPos workT) with hp | hp
        · left; rw [abs_of_nonneg hp] at hbd1 hgt; omega
        · right; rw [abs_of_neg hp] at hbd1 hgt; omega
      rcases habs with hpos | hneg
      · exact hne_sep (by rw [hpos]; exact hfr7)
      · exact hne_sep (by rw [hneg]; exact hfl7)
    exact ⟨hwp7_le, hfl7, hfr7, hmid7⟩
  · -- Potential / step budget for `12 ≤ tc.C`
    have hb2 := hbd₂ (by omega); rw [stepBudget_def] at hb2
    have hb3 := hbd₃ (by omega)
    have hb4 := hbd₄ (by omega)
    have hb5 := hbd₅ (by omega); rw [stepBudget_def] at hb5
    have hb6 := hbd₆ (by omega)
    have hst1_le : st₁ ≤ 2 := by
      cases h0 : r₀.halted
      · rw [hst₁F h0]
      · rw [hst₁T h0]; omega
    have hst7_le : st₇ ≤ 4 := by
      cases h6 : r₆.halted
      · exact (hl₇ h6).1
      · have := (hh₇ h6).2.2; omega
    have hst7_h : r₆.halted = true → st₇ ≤ 2 := fun h ↦ (hh₇ h).2.2
    rw [hI₇.2.1]
    cases hr0 : r₀.halted
    · have hr1 : r₁.halted = false := by simp [r₁, hr0]
      cases hr2 : r₂.halted
      · cases hr3 : r₃.halted
        · cases hr4 : r₄.halted
          · cases hr5 : r₅.halted
            · cases hr6 : r₆.halted
              · cases hr7 : r₇.halted <;>
                  simp only [hr1, hr2, hr3, hr4, hr5, hr6, Bool.false_eq_true, Bool.not_false,
                    Bool.and_self, ↓reduceIte] at hb2 hb3 hb4 hb5 hb6 ⊢ <;> omega
              · have hr7 := hm67 hr6; have h7 := hst7_h hr6
                simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, Bool.false_eq_true, Bool.not_false,
                  Bool.and_self, ↓reduceIte] at hb2 hb3 hb4 hb5 hb6 ⊢
                omega
            · have hr6 := hm56 hr5; have hr7 := hm67 hr6; have h7 := hst7_h hr6
              simp only [hr1, hr2, hr3, hr4, hr5, hr7, Bool.false_eq_true, Bool.not_false,
                Bool.not_true, Bool.and_self, Bool.and_false, ↓reduceIte] at hb2 hb3 hb4 hb5 hb6 ⊢
              omega
          · have hr5 := hm45 hr4; have hr6 := hm56 hr5; have hr7 := hm67 hr6; have h7 := hst7_h hr6
            simp only [hr1, hr2, hr3, hr4, hr5, hr7, Bool.false_eq_true, Bool.not_false,
              Bool.not_true, Bool.and_self, ↓reduceIte] at hb2 hb3 hb4 hb5 hb6 ⊢
            omega
        · have hr4 := hm34 hr3; have hr5 := hm45 hr4; have hr6 := hm56 hr5
          have hr7 := hm67 hr6; have h7 := hst7_h hr6
          simp only [hr1, hr2, hr3, hr4, hr5, hr7, Bool.false_eq_true, Bool.not_false,
            Bool.not_true, Bool.and_self, ↓reduceIte] at hb2 hb3 hb4 hb5 hb6 ⊢
          omega
      · have hr3 := hm23 hr2; have hr4 := hm34 hr3; have hr5 := hm45 hr4
        have hr6 := hm56 hr5; have hr7 := hm67 hr6; have h7 := hst7_h hr6
        simp only [hr1, hr2, hr3, hr4, hr5, hr7, Bool.false_eq_true, Bool.not_false,
          Bool.not_true, Bool.and_self, Bool.and_false, ↓reduceIte] at hb2 hb3 hb4 hb5 hb6 ⊢
        omega
    · have hr1 := hm01 hr0; have hr2 := hm12 hr1; have hr3 := hm23 hr2
      have hr4 := hm34 hr3; have hr5 := hm45 hr4; have hr6 := hm56 hr5
      have hr7 := hm67 hr6; have h7 := hst7_h hr6
      simp only [hr1, hr2, hr3, hr4, hr5, hr7, Bool.false_eq_true,
        Bool.not_true, Bool.and_self, ↓reduceIte] at hb2 hb3 hb4 hb5 hb6 ⊢
      omega
  · -- Exact simulation on valid `encodeNormTM1 N ++ pad`
    have hhalt_chain : r₀.halted = true → r₇ = r₀ ∧ s₇ = s := fun hr0 ↦ by
      have hr1 : r₁ = r₀ := by simp [r₁, hr0]
      rcases hh₂ (by rw [hr1]; exact hr0) with ⟨hr2, hs2, _⟩
      rcases hh₃ (by rw [hr2, hr1]; exact hr0) with ⟨hr3, hs3, _⟩
      rcases hh₄ (by rw [hr3, hr2, hr1]; exact hr0) with ⟨hr4, hs4, _⟩
      rcases hh₅ (by rw [hr4, hr3, hr2, hr1]; exact hr0) with ⟨hr5, hs5, _⟩
      rcases hh₆ (by rw [hr5, hr4, hr3, hr2, hr1]; exact hr0) with ⟨hr6, hs6, _⟩
      rcases hh₇ (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hr0) with ⟨hr7, hs7, _⟩
      exact ⟨hr7.trans (hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1))))),
        hs7.trans (hs6.trans (hs5.trans (hs4.trans (hs3.trans hs2))))⟩
    refine ⟨fun hq1 ↦ ?_, fun hq2 ↦ ?_, fun hne1 hne2 ↦ ?_⟩
    · have hq_1 : q = 1 := hq_eq.trans hq1
      have hr0_eq : r₀ = { r with halted := true, acc := true } := by simp [r₀, hlive, hq_1]
      rcases hhalt_chain (by rw [hr0_eq]) with ⟨hr7, hs7⟩
      rw [hr7, hr0_eq, hs7]; exact ⟨rfl, rfl, rfl⟩
    · have hq_2 : q = 2 := hq_eq.trans hq2
      have hr0_eq : r₀ = { r with halted := true, acc := false } := by simp [r₀, hlive, hq_2]
      rcases hhalt_chain (by rw [hr0_eq]) with ⟨hr7, hs7⟩
      rw [hr7, hr0_eq, hs7]; exact ⟨rfl, rfl, rfl⟩
    · have hq_ne1 : q ≠ 1 := fun h ↦ hne1 (hq_eq.symm.trans h)
      have hq_ne2 : q ≠ 2 := fun h ↦ hne2 (hq_eq.symm.trans h)
      have hr0_eq : r₀ = r := by simp [r₀, hlive, hq_ne1, hq_ne2]
      have hbW_eq : bW = c.work 0 (c.workPos 0) := by
        dsimp only [bW]
        cases hf : fenced
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hwork_c
          rw [hwork_c.1, hwork_c.2]; exact simSym_toOptBool_map _
        · simp only [hf, ↓reduceIte] at hwork_c
          rw [hwork_c.2.1, hwork_c.2.2.1 (c.workPos 0) hwork_c.1]; exact simSym_toOptBool_map _
      have hr1_eq : r₁ = { r with symA := input[c.inPos]?, symW := c.work 0 (c.workPos 0) } := by
        simp [r₁, hr0_eq, hlive, hin_eq, hbW_eq]
      have hl1 : r₁.halted = false := by rw [hr1_eq]; exact hlive
      -- Split `encodeNormTM1 N ++ pad` at `(c.q, a, b)`
      set a := input[c.inPos]?
      set b := c.work 0 (c.workPos 0)
      set idx := q * 9 + optBoolIdx a * 3 + optBoolIdx b
      have hsplit := encodeNormTM1_split N c.q a b pad
      rw [← hq_eq] at hsplit
      have htbl_len : (encodeNormTM1 N).length =
          (N.numStates + 1) +
          (((normTM1TableEntries N).take idx).flatMap (encodeTransitionEntry N.numStates)).length +
          (encodeTransitionEntry N.numStates (N.δ c.q a b)).length +
          (((normTM1TableEntries N).drop (idx + 1)).flatMap
            (encodeTransitionEntry N.numStates)).length := by
        have hsp0 := encodeNormTM1_split N c.q a b []
        rw [← hq_eq, List.append_nil] at hsp0
        have := congrArg List.length hsp0
        simp only [List.length_append, length_encodeUnaryPref] at this; omega
      have hlen_entries : (normTM1TableEntries N).length = 9 * (N.numStates + 3) := by
        rw [length_normTM1TableEntries]; omega
      have hidx_lt : idx < (normTM1TableEntries N).length := by
        have : q < N.numStates + 3 := by rw [hq_eq]; exact c.q.isLt
        have ha_lt := optBoolIdx_lt a; have hb_lt := optBoolIdx_lt b; omega
      -- Phase 2 exact
      have hdrop2 : code.drop 0 = encodeUnaryPref N.numStates ++
          (((normTM1TableEntries N).take idx).flatMap (encodeTransitionEntry N.numStates) ++
           encodeTransitionEntry N.numStates (N.δ c.q a b) ++
           ((normTM1TableEntries N).drop (idx + 1)).flatMap (encodeTransitionEntry N.numStates) ++
           pad) := by
        rw [List.drop_zero, hcode_eq, hsplit]; simp only [List.append_assoc]; rfl
      rcases hex₂ N.numStates _ hl1 hdrop2 (by omega) with ⟨hl₂, _, hp₂, hrem₂⟩
      -- Phase 3 exact: first `9 * q` entries
      set pre9 := ((normTM1TableEntries N).take idx).take (9 * q)
      set preOff := ((normTM1TableEntries N).take idx).drop (9 * q)
      have hpre_split : (normTM1TableEntries N).take idx = pre9 ++ preOff :=
        (List.take_append_drop (9 * q) _).symm
      have hpre_len : (((normTM1TableEntries N).take idx).flatMap
          (encodeTransitionEntry N.numStates)).length =
          (pre9.flatMap (encodeTransitionEntry N.numStates)).length +
          (preOff.flatMap (encodeTransitionEntry N.numStates)).length := by
        conv_lhs => rw [hpre_split]; rw [List.flatMap_append, List.length_append]
      have hdrop3 : code.drop p₂ = pre9.flatMap (encodeTransitionEntry N.numStates) ++
          (preOff.flatMap (encodeTransitionEntry N.numStates) ++
           encodeTransitionEntry N.numStates (N.δ c.q a b) ++
           ((normTM1TableEntries N).drop (idx + 1)).flatMap (encodeTransitionEntry N.numStates) ++
           pad) := by
        have h' := congrArg (List.drop (N.numStates + 1)) hdrop2
        rw [List.drop_zero, List.drop_left' (length_encodeUnaryPref N.numStates)] at h'
        rw [hp₂, zero_add, h']
        conv_lhs => rw [hpre_split]; rw [List.flatMap_append]
        simp [List.append_assoc]
      rcases hex₃ N.numStates pre9 _
          (by dsimp only [pre9]; rw [List.length_take, List.length_take]; omega)
          hl₂ hdrop3 (by omega) with ⟨hl₃, _, hp₃, hrem₃⟩
      -- Phase 4 exact: next `3 * optBoolIdx a + optBoolIdx b` entries
      have hdrop4 : code.drop p₃ = preOff.flatMap (encodeTransitionEntry N.numStates) ++
          (encodeTransitionEntry N.numStates (N.δ c.q a b) ++
           ((normTM1TableEntries N).drop (idx + 1)).flatMap (encodeTransitionEntry N.numStates) ++
           pad) := by
        rw [hp₃, ← List.drop_drop, hdrop3, List.drop_left]; simp [List.append_assoc]
      have hr3_sym : r₃.symA = a ∧ r₃.symW = b := by
        rw [hsa₃, hsa₂, hr1_eq, hsw₃, hsw₂, hr1_eq]; exact ⟨rfl, rfl⟩
      rcases hex₄ N.numStates preOff _
          (by dsimp only [preOff]
              rw [List.length_drop, List.length_take, hr3_sym.1, hr3_sym.2]; omega)
          hl₃ hdrop4 (by omega) with ⟨hl₄, _, hp₄, hrem₄⟩
      -- Phase 5 exact: transition entry `N.δ c.q a b`
      have hdrop5 : code.drop p₄ = encodeTransitionEntry N.numStates (N.δ c.q a b) ++
          (((normTM1TableEntries N).drop (idx + 1)).flatMap (encodeTransitionEntry N.numStates) ++
           pad) := by
        rw [hp₄, ← List.drop_drop, hdrop4, List.drop_left]; simp [List.append_assoc]
      rcases hex₅ N.numStates (N.δ c.q a b) _ hl₄ hdrop5 (by omega) with
        ⟨hl₅, _, hq₅, hwO₅, hdI₅, hdW₅, hp₅, hrem₅⟩
      -- Phase 6 exact: rewind `p₅` cells back to `0`
      have hp5_le : p₅ ≤ (encodeNormTM1 N).length := by
        rw [hp₅, hp₄, hp₃, hp₂, htbl_len]; omega
      rcases hex₆ hl₅ (by omega) with ⟨hl₆, _, hrem₆⟩
      -- Phase 7 exact
      rcases hl₇ hl₆ with ⟨_, hin₇, hwp₇, hw₇, _, _, hr7_open, hr7_fenced⟩
      have hne_fin : ¬ ((c.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) ∨
          (c.q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3))) := by
        rintro (h | h)
        · exact hne1 (by rw [h]; exact Nat.mod_eq_of_lt (show 1 < N.numStates + 3 by omega))
        · exact hne2 (by rw [h]; exact Nat.mod_eq_of_lt (show 2 < N.numStates + 3 by omega))
      have hstep_eq : normTM1StepCfg N input c =
          ⟨(N.δ c.q a b).1, (N.δ c.q a b).2.2.1.moveNat c.inPos input.length,
            HeadMove.moveNat_le c.inPos_le _,
            fun _ ↦ Function.update (c.work 0) (c.workPos 0) (N.δ c.q a b).2.1,
            fun _ ↦ c.workPos 0 + (N.δ c.q a b).2.2.2.toInt⟩ :=
        ite_eq_right hne_fin
      have hin6_eq : s₆.inPos = c.inPos :=
        hin₆.trans (hin₅.trans (hin₄.trans (hin₃.trans (hin₂.trans hin_eq))))
      have hin7_eq : s₇.inPos = (normTM1StepCfg N input c).inPos := by
        rw [hin₇, hdI₆, hdI₅, hin6_eq, hstep_eq]
      have hrem_tot : tc.rem s ≤ tc.rem s₇ + 2 * (encodeNormTM1 N).length := by
        rw [hI₇.2.2]; omega
      refine ⟨hrem_tot, fun hf0 ↦ ?_, fun hf1 ↦ ?_⟩
      · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hwork_c
        have hr7_eq := hr7_open hf0
        refine ⟨by rw [hr7_eq]; exact hl₆, by rw [hq₅, hstep_eq], hin7_eq, ?_⟩
        refine ⟨by rw [hwp₇, hw_eq6.2, hdW₆, hdW₅, hwork_c.1, hstep_eq], fun p ↦ ?_⟩
        rw [hw₇, hw_eq6.1, hw_eq6.2, hwO₆, hwO₅, hwork_c.1, hstep_eq]
        dsimp only
        by_cases hpe : p = c.workPos 0
        · rw [hpe, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hpe, Function.update_of_ne hpe]; exact hwork_c.2 p
      · simp only [hf1, ↓reduceIte] at hwork_c
        rcases hwork_c with ⟨hcp_le, hcp_eq, hcmid, hcfl, hcfr, hcout⟩
        have hr7_eq := hr7_fenced hf1
        have hwp7_c : s₇.workPos workT = (normTM1StepCfg N input c).workPos 0 := by
          rw [hwp₇, hw_eq6.2, hdW₆, hdW₅, hcp_eq, hstep_eq]
        have hfl7 : s₇.work workT (-(L + 1 : ℤ)) = some .sep := by
          rw [hw₇, hw_eq6.1, hw_eq6.2, hcp_eq, Function.update_of_ne (by
            have := abs_le.mp hcp_le; intro heq; omega)]
          exact hcfl
        have hfr7 : s₇.work workT (L + 1 : ℤ) = some .sep := by
          rw [hw₇, hw_eq6.1, hw_eq6.2, hcp_eq, Function.update_of_ne (by
            have := abs_le.mp hcp_le; intro heq; omega)]
          exact hcfr
        have hmid7 : ∀ p : ℤ, |p| ≤ (L : ℤ) →
            s₇.work workT p = ((normTM1StepCfg N input c).work 0 p).map SimSym.bit := fun p hp ↦ by
          rw [hw₇, hw_eq6.1, hw_eq6.2, hwO₆, hwO₅, hcp_eq, hstep_eq]
          dsimp only
          by_cases hpe : p = c.workPos 0
          · rw [hpe, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hpe, Function.update_of_ne hpe]; exact hcmid p hp
        have hout7 : ∀ p : ℤ, (L + 1 : ℤ) < |p| → s₇.work workT p = none := fun p hp ↦ by
          rw [hw₇, hw_eq6.1, hw_eq6.2, hcp_eq, Function.update_of_ne (by
            intro heq; rw [heq] at hp; omega)]
          exact hcout p hp
        constructor
        · intro hle
          have hne_sep : s₇.work workT (s₇.workPos workT) ≠ some .sep := by
            rw [hmid7 _ (by rw [hwp7_c]; exact hle)]
            cases (normTM1StepCfg N input c).work 0 (s₇.workPos workT) <;> simp
          rw [ite_eq_right hne_sep] at hr7_eq
          exact ⟨by rw [hr7_eq]; exact hl₆, by rw [hq₅, hstep_eq], hin7_eq,
            ⟨hle, hwp7_c, hmid7, hfl7, hfr7, hout7⟩⟩
        · intro hgt
          have hdW_le : |(N.δ c.q a b).2.2.2.toInt| ≤ 1 := by
            cases (N.δ c.q a b).2.2.2 <;>
              simp [HeadMove.toInt_left, HeadMove.toInt_stay, HeadMove.toInt_right]
          have hbd1 : |(normTM1StepCfg N input c).workPos 0| ≤ (L : ℤ) + 1 := by
            rw [hstep_eq]; dsimp only
            linarith [abs_add_le (c.workPos 0) (N.δ c.q a b).2.2.2.toInt, hcp_le]
          have hsep : s₇.work workT (s₇.workPos workT) = some .sep := by
            rw [hwp7_c]
            rcases le_or_gt 0 ((normTM1StepCfg N input c).workPos 0) with hp | hp
            · rw [abs_of_nonneg hp] at hbd1 hgt
              rw [show (normTM1StepCfg N input c).workPos 0 = (L + 1 : ℤ) by omega]; exact hfr7
            · rw [abs_of_neg hp] at hbd1 hgt
              rw [show (normTM1StepCfg N input c).workPos 0 = -(L + 1 : ℤ) by omega]; exact hfl7
          rw [ite_eq_left hsep] at hr7_eq; rw [hr7_eq]; exact ⟨rfl, rfl⟩

/-- Non-vacuity witness exercising `simStepProg` in open mode (`fenced = false`) on a concrete
normalized single-work-tape machine, confirming exact transition to state `1` (accept) and
subsequent halting with `acc = true`. -/
private theorem witness_universalStepMachine :
    let N : NormTM1 := ⟨0, fun _ _ _ ↦ ((1 : Fin 3), some true, .stay, .right)⟩
    let code : List Bool := encodeNormTM1 N
    let input : List Bool := []
    let bound : ℕ := max 2 code.length
    let s₀ : TapeState 3 Bool SimSym input :=
      ⟨0, Nat.zero_le _, fun i ↦
        if i = 0 then fun _ ↦ none
        else if i = 1 then encodeBits code else encodeUnaryTape 0,
        fun _ ↦ 0⟩
    ∃ r₁ s₁ st₁ r₂ s₂ st₂,
      (simStepProg false (k := 3) 0 1 2 RegProg.skip).Exec input (SimReg.init, s₀)
        (r₁, s₁) st₁ bound ∧
      r₁.halted = false ∧ s₁.workPos 0 = 1 ∧ s₁.work 0 0 = some (.bit true) ∧
      (simStepProg false (k := 3) 0 1 2 RegProg.skip).Exec input (r₁, s₁) (r₂, s₂) st₂ bound ∧
      r₂.halted = true ∧ r₂.acc = true := by
  intro N code input bound s₀
  have hcode_len : 1 ≤ code.length := by
    dsimp only [code]
    rw [encodeNormTM1_eq_table, List.length_append, length_encodeUnaryPref]; omega
  have hbd : max 1 code.length ≤ bound := by dsimp only [bound]; omega
  have hb2 : 2 ≤ bound := le_max_left 2 _
  have hMc : code.length ≤ bound := le_max_right 2 _
  have habs_of : ∀ (M : ℕ) (p : ℤ), (M : ℤ) < |p| → (M : ℤ) < p ∨ p < -(M : ℤ) := fun M p hp ↦ by
    rcases le_or_gt 0 p with h | h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hp)
    · exact Or.inr (by rw [abs_of_neg h] at hp; omega)
  have hs0_sp : s₀.UsesSpace bound := fun i ↦ by
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · exact ⟨by simp [s₀], fun _ _ ↦ rfl⟩
    · refine ⟨by simp [s₀], fun p hp ↦ ?_⟩
      simp only [s₀, Fin.mk_eq_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have habs := habs_of bound p hp
      by_cases hp0 : p < -1; · exact encodeBits_lt_neg_one hp0
      · exact encodeBits_ge_len (by omega)
    · have hne0 : (⟨2, hi⟩ : Fin 3) ≠ 0 := by intro h; cases h
      have hne1 : (⟨2, hi⟩ : Fin 3) ≠ 1 := by intro h; cases h
      refine ⟨by simp [s₀], fun p hp ↦ ?_⟩
      simp only [s₀, hne0, hne1, ↓reduceIte]; have habs := habs_of bound p hp
      by_cases hp0 : p < -1; · exact encodeUnaryTape_of_lt_neg_one hp0
      · exact encodeUnaryTape_of_ge (by omega)
    · omega
  let tc := tickSkipContract (k := 3) (input := input) bound (2 * code.length)
  have hhl0 : SimReg.init.halted = false := rfl
  rcases exec_simStepProg false (k := 3) 0 1 2 (by decide) (by decide) (by decide)
      tc (tickLocal_skip _ _) (fun h ↦ h) (fun h ↦ h) (fun h ↦ h) (L := 1)
      hbd (Nat.zero_le _) hs0_sp hhl0 ⟨Nat.zero_le _, rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun _ ↦ by simp [s₀]; omega) (fun h ↦ by cases h) with
    ⟨r₁, s₁, st₁, q₁, he₁, _, hs1_sp, _, hinv₁, _, _, hex₁⟩
  rcases hex₁ N [] (N.toTM.initCfg input) (List.append_nil _).symm rfl rfl
      ⟨rfl, fun _ ↦ rfl⟩ (by change 2 * code.length ≤ 2 * code.length + 1; omega) with
    ⟨_, _, hstep₁⟩
  rcases hstep₁ (by decide) (by decide) with ⟨_, hopen₁, _⟩
  rcases hopen₁ rfl with ⟨hl₁, hq₁, hin₁, hwork₁⟩
  have hq1_eq : q₁ = 1 := by rw [hq₁]; rfl
  rcases hinv₁ hl₁ with ⟨hc₁, hst₁, _⟩
  rcases exec_simStepProg false (k := 3) 0 1 2 (by decide) (by decide) (by decide)
      tc (tickLocal_skip _ _) (fun h ↦ h) (fun h ↦ h) (fun h ↦ h) (L := 1)
      hbd (by omega) hs1_sp hl₁ hc₁ hst₁
      (fun _ ↦ by
        rw [hwork₁.1]
        change |(0 : ℤ) + HeadMove.right.toInt| + 1 ≤ (bound : ℤ)
        rw [HeadMove.toInt_right]; norm_num; omega) (fun h ↦ by cases h) with
    ⟨r₂, s₂, st₂, _, he₂, _, _, _, _, _, _, hex₂⟩
  rcases hex₂ N [] (normTM1StepCfg N input (N.toTM.initCfg input)) (List.append_nil _).symm
      hq₁ hin₁ hwork₁ (by change 2 * code.length ≤ 2 * code.length + 1; omega) with ⟨hacc₂, _, _⟩
  rcases hacc₂ rfl with ⟨hl₂, ha₂, _⟩
  refine ⟨r₁, s₁, st₁, r₂, s₂, st₂, he₁, hl₁, ?_, ?_, he₂, hl₂, ha₂⟩
  · rw [hwork₁.1]; change (0 : ℤ) + HeadMove.right.toInt = 1; rw [HeadMove.toInt_right]; ring
  · rw [hwork₁.2]; rfl

end PaperLib.Computability.SchaeferHolantKernel
