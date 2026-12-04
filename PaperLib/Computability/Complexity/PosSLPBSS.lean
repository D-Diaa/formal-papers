/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import PaperLib.Computability.Complexity.ConstantFreeBSS

import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BSSPosSLP
import PaperLib.Computability.Complexity.PosSLPBSSCleanup
import PaperLib.Computability.Complexity.PosSLPBSSMachine
import PaperLib.Computability.Complexity.PosSLPBytecode

/-!
# Oracle Characterization of Boolean Constant-Free Real Polynomial Time

This module proves the reverse inclusion
$\mathsf{P}^{\mathrm{PosSLP}} \subseteq \mathrm{BP}(\mathsf{P}_{\mathbb{R}}^0)$
(`PaperLib.Computability.PWithPosSLP_subset_BoolPartPR0`) and combines it with
`PaperLib.Computability.BoolPartPR0_subset_PWithPosSLP` to establish the equality
$\mathsf{P}^{\mathrm{PosSLP}} = \mathrm{BP}(\mathsf{P}_{\mathbb{R}}^0)$
(`PaperLib.Computability.PWithPosSLP_eq_BoolPartPR0`) unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Computability.PWithPosSLP_subset_BoolPartPR0`:
  `PWithOracle (encIntSLP '' PosSLP) encBits ⊆ BoolPartPR0`.
* `PaperLib.Computability.PWithPosSLP_eq_BoolPartPR0`:
  `PWithOracle (encIntSLP '' PosSLP) encBits = BoolPartPR0`.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, Proposition 1.1,
  `doi:10.1137/070697926`.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Circuits Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeTM

section MasterSim

variable {k m k_c k_p : ℕ} {State_c State_p : Type}
variable (tm : MultiTapePTM k Bool (Fin m) Unit)
variable (tm_c : MultiTapeTM k_c Bool State_c)
variable (tm_p : MultiTapeTM k_p Bool State_p)

/-! ### Phase 5: Simulating the deterministic oracle `MultiTapePTM` (`runTM_phase`) -/

private lemma runTM_phase {x : List ℝ} (T c_p d_p : ℕ)
    (htmp : ∀ q : List Bool,
      (tm_p.runFrom (tm_p.initCfg q) (c_p * (q.length + 1) ^ d_p)).Halted ∧
      (tm_p.runFrom (tm_p.initCfg q) (c_p * (q.length + 1) ^ d_p)).output = compilePosSLP q)
    (rem : ℕ) (hrem : rem ≤ T)
    (tcfg : MultiTapeMachine.Config k Bool (Fin m) Unit (x.map bssRealToBool))
    (bcfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x)
    (hq_st : bcfg.state = tcfg.tapes.state.map .runTM)
    (hneg : bcfg.workTapes bssTapeNegOne (bcfg.workTapePos bssTapeNegOne) = some (-1))
    (hclkW : HoldsWord (bcfg.workTapes bssTapeClock) 0 (List.replicate T true))
    (hclkP : bcfg.workTapePos bssTapeClock = 1 + (T - rem))
    (hinp : bcfg.inputPos.val = tcfg.tapes.inputPos.val)
    (hout : bcfg.output = tcfg.tapes.output.map bssBoolToReal)
    (hwork : ∀ i : Fin k, (∀ z, bcfg.workTapes (bssTapeTM i) z =
      (tcfg.tapes.workTapes i z).map bssBoolToReal) ∧
      bcfg.workTapePos (bssTapeTM i) = tcfg.tapes.workTapePos i)
    (hqW : HoldsWord (bcfg.workTapes bssTapeQuery) 0 (tcfg.channels ()).queryBuffer)
    (hqP : bcfg.workTapePos bssTapeQuery = 1 + (tcfg.channels ()).queryBuffer.length)
    (hqLen : (tcfg.channels ()).queryBuffer.length + rem ≤ T)
    (hcodeBlank : bcfg.workTapes bssTapeCode = fun _ ↦ none)
    (hpBlank : ∀ i : Fin k_p, bcfg.workTapes (bssTapePrs i) = fun _ ↦ none)
    (ansOff L_a R_a : ℤ)
    (hansSup : L_a ≤ bcfg.workTapePos bssTapeAns + 1 ∧ bcfg.workTapePos bssTapeAns ≤ R_a + 1 ∧
      (∀ z : ℤ, bcfg.workTapes bssTapeAns z ≠ none ↔ L_a ≤ z ∧ z ≤ R_a))
    (hansW : R_a - L_a + rem ≤ T)
    (hansP : bcfg.workTapePos bssTapeAns = ansOff + (tcfg.channels ()).answerPos)
    (hansIn : ∀ z : ℤ, L_a ≤ z → z ≤ R_a →
      bcfg.workTapes bssTapeAns z =
        some ((if 0 ≤ z - ansOff then (tcfg.channels ()).answer[(z - ansOff).toNat]? else none).elim
          (-1 : ℝ) bssBoolToReal))
    (hansOut : ∀ z : ℤ, z < L_a ∨ R_a < z →
      (if 0 ≤ z - ansOff then (tcfg.channels ()).answer[(z - ansOff).toNat]? else none) = none) :
    let Q := 6 * T + (4 * k_p + 6) * (c_p * (T + 1) ^ d_p) + 4 * k_p + 22
    ∃ d ≤ rem * Q + 1,
      ((posSLPBSSMachine tm tm_c tm_p).step^[d] bcfg).Halted ∧
      ((posSLPBSSMachine tm tm_c tm_p).step^[d] bcfg).output =
        (OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
          (tm.runFrom (pure false) (fun op w ↦ OracleComp.query (op,
            w)) rem tcfg)).map bssBoolToReal := by
  classical
  let Q := 6 * T + (4 * k_p + 6) * (c_p * (T + 1) ^ d_p) + 4 * k_p + 22
  induction rem generalizing tcfg bcfg ansOff L_a R_a with
  | zero =>
    rcases hst : tcfg.tapes.state with _ | q
    · rw [hst] at hq_st
      refine ⟨0, by omega, hq_st, ?_⟩
      rw [MultiTapePTM.runFrom_zero, OracleComp.interpret_pure]
      exact hout
    · rw [hst] at hq_st
      have hbl : cellSign (bcfg.workTapeSymbols bssTapeClock) = .blank := by
        rw [bssCfg_workTapeSymbols, hclkP, Nat.cast_zero, sub_zero,
          hclkW.2.2 _ (Or.inr (by simp)), cellSign_none]
      have hstep0 : (posSLPBSSMachine tm tm_c tm_p).step bcfg = { bcfg with state := none } := by
        rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hq_st]
        simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
          posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
        simp only [hbl, ↓reduceIte]
        have hok : (∀ _ : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp bcfg.inputSymbol bcfg.workTapeSymbols
            .keep).2 = true) ∧ (evalBSSWriteOp bcfg.inputSymbol bcfg.workTapeSymbols .keep).2 =
            true := ⟨fun _ ↦ by simp, by simp⟩
        simp only [hok, implies_true, and_self, ↓reduceIte]
        refine posSLPBSSCfg_ext rfl (by simp [moveInputPos_zero]) (fun _ _ ↦ by simp)
          (fun _ ↦ by simp) (by simp)
      refine ⟨1, by omega, by rw [Function.iterate_one, hstep0], ?_⟩
      rw [Function.iterate_one, hstep0, MultiTapePTM.runFrom_zero, OracleComp.interpret_pure]
      exact hout
  | succ rem ih =>
    rcases hst : tcfg.tapes.state with _ | q
    · rw [hst] at hq_st
      refine ⟨0, by omega, hq_st, ?_⟩
      rw [MultiTapePTM.runFrom_succ, hst, OracleComp.interpret_pure]
      exact hout
    · rw [hst] at hq_st
      have hclk_nb : cellSign (bcfg.workTapeSymbols bssTapeClock) ≠ .blank := by
        rw [bssCfg_workTapeSymbols, hclkP, ne_eq, bssCellSign_eq_blank_iff]
        have hi : T - (rem + 1) < (List.replicate T true).length := by simp; omega
        rw [show (1 + ((T : ℤ) - ((rem + 1 : ℕ) : ℤ))) =
          0 + 1 + ((T - (rem + 1) : ℕ) : ℤ) by omega,
          hclkW.2.1 _ hi]; simp
      -- First normalize `bssTapeAns` in `d0 ≤ 1` steps so `HasContigSupport` holds (`cellSign
      -- bssTapeAns ≠ .blank`)
      have hnorm : ∃ (d0 : ℕ) (L' R' : ℤ), d0 ≤ 1 ∧
          let b1 := (posSLPBSSMachine tm tm_c tm_p).step^[d0] bcfg
          b1.state = some (.runTM q) ∧
          HasContigSupport (b1.workTapes bssTapeAns) (b1.workTapePos bssTapeAns) L' R' ∧
          R' - L' + rem ≤ T ∧
          b1.workTapePos bssTapeAns = ansOff + (tcfg.channels ()).answerPos ∧
          (∀ z : ℤ, L' ≤ z → z ≤ R' →
            b1.workTapes bssTapeAns z =
              some ((if 0 ≤ z - ansOff then (tcfg.channels ()).answer[(z - ansOff).toNat]?
                else none).elim (-1 : ℝ) bssBoolToReal)) ∧
          (∀ z : ℤ, z < L' ∨ R' < z →
            (if 0 ≤ z - ansOff then (tcfg.channels ()).answer[(z - ansOff).toNat]?
              else none) = none) ∧
          b1.inputPos = bcfg.inputPos ∧ b1.output = bcfg.output ∧
          (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeAns →
            b1.workTapes idx = bcfg.workTapes idx ∧ b1.workTapePos idx = bcfg.workTapePos idx) := by
        by_cases hbl : cellSign (bcfg.workTapeSymbols bssTapeAns) = .blank
        · have hnone : bcfg.workTapes bssTapeAns (bcfg.workTapePos bssTapeAns) = none :=
            (bssCellSign_eq_blank_iff _).mp hbl
          have hout_pos : bcfg.workTapePos bssTapeAns < L_a ∨
            R_a < bcfg.workTapePos bssTapeAns := by
            by_contra hnot; exact (hansSup.2.2 _).mpr ⟨by omega, by omega⟩ hnone
          have hstep1 : (posSLPBSSMachine tm tm_c tm_p).step bcfg =
              { bcfg with
                  workTapes := Function.update bcfg.workTapes bssTapeAns
                    (Function.update (bcfg.workTapes bssTapeAns) (bcfg.workTapePos bssTapeAns)
                      (some (-1))) } := by
            rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hq_st]
            simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
              posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
            simp only [hclk_nb, hbl, ↓reduceIte]
            have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), (evalBSSWriteOp bcfg.inputSymbol
                bcfg.workTapeSymbols
                (if idx = bssTapeAns then (.copyWork bssTapeNegOne, (0 : SignType))
                  else (.keep, (0 : SignType))).1).2 = true) ∧
                (evalBSSWriteOp bcfg.inputSymbol bcfg.workTapeSymbols .keep).2 = true :=
              ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
            simp only [hok, implies_true, and_self, ↓reduceIte]
            apply posSLPBSSCfg_ext
            · exact hq_st.symm
            · simp [moveInputPos_zero]
            · intro i z; by_cases hi : i = bssTapeAns
              · subst hi; simp [bssCfg_workTapeSymbols, hneg]
              · simp [hi]
            · intro i; by_cases hi : i = bssTapeAns <;> simp [hi]
            · simp
          let L' := min L_a (bcfg.workTapePos bssTapeAns)
          let R' := max R_a (bcfg.workTapePos bssTapeAns)
          refine ⟨1, L', R', le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Function.iterate_one, hstep1]; exact hq_st
          · rw [Function.iterate_one, hstep1]
            refine ⟨min_le_right _ _, le_max_right _ _, fun z ↦ ?_⟩
            simp only [Function.update_self]
            by_cases hz : z = bcfg.workTapePos bssTapeAns
            · subst hz; simp [L', R']
            · rw [Function.update_of_ne hz, hansSup.2.2 z]; simp only [L', R']; omega
          · simp only [L', R']; omega
          · rw [Function.iterate_one, hstep1]; exact hansP
          · intro z hLz hzR
            rw [Function.iterate_one, hstep1]; simp only [Function.update_self]
            by_cases hz : z = bcfg.workTapePos bssTapeAns
            · subst hz; rw [Function.update_self, hansOut _ hout_pos]; rfl
            · rw [Function.update_of_ne hz]
              exact hansIn z (by simp only [L', R'] at hLz hzR; omega)
                (by simp only [L', R'] at hLz hzR; omega)
          · intro z hz; exact hansOut z (by simp only [L', R'] at hz; omega)
          · rw [Function.iterate_one, hstep1]
          · rw [Function.iterate_one, hstep1]
          · intro idx hne; rw [Function.iterate_one, hstep1]; simp [hne]
        · have hne : bcfg.workTapes bssTapeAns (bcfg.workTapePos bssTapeAns) ≠ none :=
            mt (bssCellSign_eq_blank_iff _).mpr hbl
          have hin_p := (hansSup.2.2 _).mp hne
          exact ⟨0, L_a, R_a, Nat.zero_le 1, hq_st, ⟨hin_p.1, hin_p.2, hansSup.2.2⟩, by omega,
            hansP, hansIn, hansOut, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      obtain ⟨d0, L', R', hd0_le, hb1_st, hb1_ansSup, hb1_ansW, hb1_ansP, hb1_ansIn, hb1_ansOut,
        hb1_inp, hb1_out, hb1_oth⟩ := hnorm
      set b1 := (posSLPBSSMachine tm tm_c tm_p).step^[d0] bcfg
      have hb1_clk_nb : cellSign (b1.workTapeSymbols bssTapeClock) ≠ .blank := by
        have ho := hb1_oth bssTapeClock (by intro h; cases congrArg Fin.val h)
        rw [bssCfg_workTapeSymbols, ho.1, ho.2]; exact hclk_nb
      have hb1_ans_nb : cellSign (b1.workTapeSymbols bssTapeAns) ≠ .blank := by
        rw [bssCfg_workTapeSymbols, ne_eq, bssCellSign_eq_blank_iff]
        exact (hb1_ansSup.2.2 _).mpr ⟨hb1_ansSup.1, hb1_ansSup.2.1⟩
      have hb1_sI : bssSignToOptBool (cellSign b1.inputSymbol) = tcfg.tapes.inputSymbol := by
        rw [inputSymbol_map_bssRealToBool, hb1_inp, hinp, ← Cfg.inputSymbol_eq_inputAt]
      have hb1_sW : (fun i : Fin k ↦
          bssSignToOptBool (cellSign (b1.workTapeSymbols (bssTapeTM i)))) =
          tcfg.tapes.workTapeSymbols := by
        funext i
        have hne : bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeAns := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have ho := hb1_oth (bssTapeTM i) hne
        rw [bssCfg_workTapeSymbols, ho.1, ho.2, (hwork i).1, (hwork i).2,
          bssSignToOptBool_bssBoolToReal]; rfl
      have hb1_sA : (fun _ : Unit ↦
          bssSentSignToOptBool (cellSign (b1.workTapeSymbols bssTapeAns))) =
          tcfg.answerSymbols := by
        funext u; cases u
        rw [bssCfg_workTapeSymbols, hb1_ansIn _ hb1_ansSup.1 hb1_ansSup.2.1, hb1_ansP,
          add_sub_cancel_left, bssSentSignToOptBool_sentinel]; rfl
      have hrun_succ : OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
            (tm.runFrom (pure false) (fun op w ↦ OracleComp.query (op, w)) (rem + 1) tcfg) =
          match tm.tr q tcfg.tapes.inputSymbol tcfg.tapes.workTapeSymbols
              tcfg.answerSymbols false with
          | .step act qSym aMove =>
            OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
              (tm.runFrom (pure false) (fun op w ↦ OracleComp.query (op, w)) rem
                (tcfg.step act qSym aMove))
          | .query op next =>
            OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
              (tm.runFrom (pure false) (fun op w ↦ OracleComp.query (op, w)) rem
                (tcfg.receive op next
                  (languageOracle (encIntSLP '' PosSLP) (op,
                    (tcfg.channels op).queryBuffer)))) := by
        rw [MultiTapePTM.runFrom_succ, hst, OracleComp.interpret_bind, OracleComp.interpret_pure,
          pure_bind]
        cases tm.tr q tcfg.tapes.inputSymbol tcfg.tapes.workTapeSymbols
            tcfg.answerSymbols false with
        | step act qSym aMove => rfl
        | query op next =>
          rw [OracleComp.interpret_bind, OracleComp.interpret_query]; rfl
      rcases htr : tm.tr q tcfg.tapes.inputSymbol tcfg.tapes.workTapeSymbols
          tcfg.answerSymbols false with ⟨act, qSym, aMove⟩ | ⟨op, next⟩
      · -- Ordinary step
        set b2 := (posSLPBSSMachine tm tm_c tm_p).step b1
        have hb2_step := (posSLPBSSMachine tm tm_c tm_p).step_of_state_some hb1_st
        change b2 = _ at hb2_step
        simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
          posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState] at hb2_step
        rw [hb1_sI, hb1_sW, hb1_sA, htr] at hb2_step
        simp only [hb1_clk_nb, hb1_ans_nb, ↓reduceIte] at hb2_step
        have hw_ok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp b1.inputSymbol b1.workTapeSymbols
            (if idx = bssTapeClock then (.keep, (1 : SignType))
             else if idx = bssTapeQuery then match qSym () with
               | none => (.keep, (0 : SignType)) | some b => (bssBoolToWriteOp b, 1)
             else if idx = bssTapeAns then (.keep, aMove ())
             else if h : 8 ≤ idx.val ∧ idx.val < 8 + k then
               (bssOptBoolToWriteOp (act.workTapes ⟨idx.val - 8, by omega⟩).1,
                 (act.workTapes ⟨idx.val - 8, by omega⟩).2)
             else (.keep, 0)).1).2 = true) ∧
            (evalBSSWriteOp b1.inputSymbol b1.workTapeSymbols (bssOptBoolToOutOp act.output)).2 =
              true := by
          refine ⟨fun idx ↦ ?_, by rw [eval_bssOptBoolToOutOp]⟩
          split_ifs
          · simp
          · cases qSym () with | none => simp | some b => rw [eval_bssBoolToWriteOp]
          · simp
          · rw [eval_bssOptBoolToWriteOp]
          · simp
        split_ifs at hb2_step with hok_step
        swap
        · exact absurd hw_ok hok_step
        have hne_neg : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock ∧
            (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery ∧
              (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeAns :=
          ⟨(by intro h; cases congrArg Fin.val h), (by intro h; cases congrArg Fin.val h),
            (by intro h; cases congrArg Fin.val h)⟩
        have hne_code : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock ∧
            (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery ∧
              (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeAns :=
          ⟨(by intro h; cases congrArg Fin.val h), (by intro h; cases congrArg Fin.val h),
            (by intro h; cases congrArg Fin.val h)⟩
        have hne_ansC : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
          intro h; cases congrArg Fin.val h
        have hne_ansQ : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
          intro h; cases congrArg Fin.val h
        have hm1 : -1 ≤ (aMove () : ℤ) ∧ (aMove () : ℤ) ≤ 1 := by cases aMove () <;> decide
        obtain ⟨d', hd'_le, hhalt', hout'⟩ := ih (by omega) (tcfg.step act qSym aMove) b2
          (by rw [hb2_step]; rfl)
          (by rw [hb2_step]
              have ho := hb1_oth bssTapeNegOne (by intro h; cases congrArg Fin.val h)
              simp [hne_neg, ho.1, ho.2, hneg])
          (by rw [hb2_step]
              have ho := hb1_oth bssTapeClock (by intro h; cases congrArg Fin.val h)
              simpa [ho.1] using hclkW)
          (by rw [hb2_step]
              have ho := hb1_oth bssTapeClock (by intro h; cases congrArg Fin.val h)
              simp [ho.2, hclkP]; omega)
          (by rw [hb2_step]
              simp only [MultiTapeMachine.Config.step, Action.apply_inputPos,
                val_moveInputPos_eq_moveInputPosNat, hb1_inp, hinp]
              have hlen : x.length = (x.map bssRealToBool).length := (List.length_map _).symm
              exact congrFun (congrFun (congrArg moveInputPosNat hlen) _) _)
          (by rw [hb2_step]
              cases hact : act.output with
              | none =>
                simp [Action.apply_output, MultiTapeMachine.Config.step, hact,
                  hb1_out, hout]
              | some b =>
                cases b <;>
                  simp [Action.apply_output, MultiTapeMachine.Config.step,
                    hact, hb1_out, hout])
          (fun i ↦ by
            have hne1 : bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeClock := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hne2 : bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeQuery := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hne3 : bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeAns := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hrg : 8 ≤ (bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i).val ∧
                (bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i).val < 8 + k := by simp
            have hj : (⟨(bssTapeTM (k := k) (k_c := k_c) (k_p :=
              k_p) i).val - 8, by omega⟩ : Fin k) = i :=
              Fin.ext (by simp)
            have ho := hb1_oth (bssTapeTM i) hne3
            refine ⟨fun z ↦ ?_, ?_⟩
            · rw [hb2_step]
              simp only [Action.apply_workTapes, hne1, hne2, hne3, hrg, and_self, ↓reduceDIte,
                ↓reduceIte, hj, eval_bssOptBoolToWriteOp, MultiTapeMachine.Config.step,
                ho.1, ho.2, (hwork i).2]
              rcases (act.workTapes i).1 with _ | s
              · simp [(hwork i).1 z]
              · by_cases hz : z = tcfg.tapes.workTapePos i <;> simp [hz, (hwork i).1 z]
            · rw [hb2_step]
              simp only [Action.apply_workTapePos, hne1, hne2, hne3, hrg, and_self, ↓reduceDIte,
                ↓reduceIte, hj, MultiTapeMachine.Config.step, ho.2, (hwork i).2])
          (by rw [hb2_step]
              have hne : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
                intro h; cases congrArg Fin.val h
              have ho := hb1_oth bssTapeQuery (by intro h; cases congrArg Fin.val h)
              simp only [Action.apply_workTapes, hne, ↓reduceIte, MultiTapeMachine.Config.step,
                ho.1, ho.2]
              rcases qSym () with _ | b
              · simp [hqW]
              · simp only [Option.toList_some, eval_bssBoolToWriteOp, hqP]
                simpa [add_assoc] using holdsWord_append hqW b)
          (by rw [hb2_step]
              have hne : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
                intro h; cases congrArg Fin.val h
              have ho := hb1_oth bssTapeQuery (by intro h; cases congrArg Fin.val h)
              simp only [Action.apply_workTapePos, hne, ↓reduceIte, MultiTapeMachine.Config.step,
                ho.2, hqP]
              cases qSym () <;> simp; omega)
          (by simp only [MultiTapeMachine.Config.step, List.length_append]
              cases qSym () <;> simp <;> omega)
          (by rw [hb2_step]
              have ho := hb1_oth bssTapeCode (by intro h; cases congrArg Fin.val h)
              simp [hne_code, ho.1, hcodeBlank])
          (fun i ↦ by
            have h1 : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeClock := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have h2 : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeQuery := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have h3 : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeAns := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have h4 : ¬ (8 + k + k_c + i.val < 8 + k) := by omega
            have ho := hb1_oth (bssTapePrs i) h3
            rw [hb2_step]; simp [h1, h2, h3, h4, ho.1, hpBlank i])
          ansOff L' R'
          (by rw [hb2_step]
              simp only [Action.apply_workTapes, Action.apply_workTapePos, hne_ansC, hne_ansQ,
                ↓reduceIte, evalBSSWriteOp_keep]
              exact ⟨by have := hb1_ansSup.1; omega, by have := hb1_ansSup.2.1; omega,
                hb1_ansSup.2.2⟩)
          hb1_ansW
          (by rw [hb2_step]
              simp only [Action.apply_workTapePos, hne_ansC, hne_ansQ, ↓reduceIte,
                MultiTapeMachine.Config.step, hb1_ansP]
              ring)
          (by rw [hb2_step]
              simp only [Action.apply_workTapes, hne_ansC, hne_ansQ, ↓reduceIte,
                evalBSSWriteOp_keep, MultiTapeMachine.Config.step]
              exact hb1_ansIn)
          (by simp only [MultiTapeMachine.Config.step]; exact hb1_ansOut)
        refine ⟨d0 + 1 + d', ?_, ?_, ?_⟩
        · have : (rem + 1) * Q = rem * Q + Q := by ring
          dsimp only [Q] at this ⊢; omega
        · rw [add_comm (d0 + 1), Function.iterate_add_apply, add_comm d0,
            Function.iterate_add_apply, Function.iterate_one]
          exact hhalt'
        · rw [hrun_succ, htr, add_comm (d0 + 1), Function.iterate_add_apply, add_comm d0,
            Function.iterate_add_apply, Function.iterate_one]
          exact hout'
      · -- Oracle query step
        cases op
        set b2 := (posSLPBSSMachine tm tm_c tm_p).step b1
        have hb2_eq : b2 = { b1 with
            state := some (.qRewind next),
            workTapePos := Function.update b1.workTapePos bssTapeClock
              (b1.workTapePos bssTapeClock + 1) } := by
          change (posSLPBSSMachine tm tm_c tm_p).step b1 = _
          rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hb1_st]
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
          rw [hb1_sI, hb1_sW, hb1_sA, htr]
          simp only [hb1_clk_nb, hb1_ans_nb, ↓reduceIte]
          have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
            (evalBSSWriteOp b1.inputSymbol b1.workTapeSymbols
              (if idx = bssTapeClock then (.keep, (1 : SignType))
                else (.keep, (0 : SignType))).1).2 = true) ∧
              (evalBSSWriteOp b1.inputSymbol b1.workTapeSymbols .keep).2 = true :=
            ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
          simp only [hok, implies_true, and_self, ↓reduceIte]
          apply posSLPBSSCfg_ext
          · rfl
          · simp [moveInputPos_zero]
          · intro i z; by_cases hi : i = bssTapeClock <;> simp [hi]
          · intro i; by_cases hi : i = bssTapeClock
            · subst hi; simp
            · simp [hi]
          · simp
        set qW := (tcfg.channels ()).queryBuffer
        have hqW_le : qW.length ≤ T := by omega
        set t_p := c_p * (qW.length + 1) ^ d_p
        have ht_p_le : t_p ≤ c_p * (T + 1) ^ d_p :=
          Nat.mul_le_mul_left c_p (Nat.pow_le_pow_left (by omega) d_p)
        obtain ⟨ht_p_halt, ht_p_out⟩ := htmp qW
        have hne_cA : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
            intro h; cases congrArg Fin.val h
        have hne_cQ : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
            intro h; cases congrArg Fin.val h
        have hne_cN : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
          intro h; cases congrArg Fin.val h
        have hne_cC : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
            intro h; cases congrArg Fin.val h
        obtain ⟨dq, hdq_le, b3, hb3_it, hb3_st, hb3_ansT, hb3_ansP, hb3_codeB, hb3_qW, hb3_qP,
          hb3_pB, hb3_inp, hb3_out, hb3_oth⟩ :=
          posSLPBSS_query_phase tm tm_c tm_p next ht_p_halt ht_p_out b2 (by rw [hb2_eq])
            (by rw [hb2_eq]; have ho := hb1_oth bssTapeNegOne (by intro h; cases congrArg Fin.val h)
                simp [hne_cN, ho.1, ho.2, hneg])
            (by rw [hb2_eq]
                have ho := hb1_oth bssTapeQuery (by intro h; cases congrArg Fin.val h)
                simpa [ho.1] using hqW)
            (by rw [hb2_eq]
                have ho := hb1_oth bssTapeQuery (by intro h; cases congrArg Fin.val h)
                simpa [hne_cQ, ho.2] using hqP)
            (by rw [hb2_eq]
                have ho := hb1_oth bssTapeCode (by intro h; cases congrArg Fin.val h)
                simpa [ho.1] using hcodeBlank)
            (fun i ↦ by
              have hne1 : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeAns := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [hb2_eq]; have ho := hb1_oth (bssTapePrs i) hne1; simpa [ho.1] using hpBlank i)
            (by rw [hb2_eq]; simpa [hne_cA] using hb1_ansSup)
        set ansBit : Bool := decide (qW ∈ encIntSLP '' PosSLP)
        have hdq_bd : dq ≤ Q - 2 := by
          have hRL : (R' - L').toNat ≤ T := by omega
          have h4kp : (4 * k_p + 6) * t_p ≤ (4 * k_p + 6) * (c_p * (T + 1) ^ d_p) :=
            Nat.mul_le_mul_left _ ht_p_le
          have hmul : k_p * (4 * t_p + 4) = 4 * k_p * t_p + 4 * k_p := by ring
          have hmul2 : (4 * k_p + 6) * t_p = 4 * k_p * t_p + 6 * t_p := by ring
          rw [hmul] at hdq_le
          rw [hmul2] at h4kp
          dsimp only [Q]
          omega
        obtain ⟨d', hd'_le, hhalt', hout'⟩ := ih (by omega)
          (tcfg.receive () next [ansBit]) b3
          (by rw [hb3_st]; rfl)
          (by have h3 := hb3_oth bssTapeNegOne
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by simp)
              have h1 := hb1_oth bssTapeNegOne (by intro h; cases congrArg Fin.val h)
              rw [h3.1, h3.2, hb2_eq]; simp [hne_cN, h1.1, h1.2, hneg])
          (by have h3 := hb3_oth bssTapeClock
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by simp; omega)
              have h1 := hb1_oth bssTapeClock (by intro h; cases congrArg Fin.val h)
              rw [h3.1, hb2_eq]; simpa [h1.1] using hclkW)
          (by have h3 := hb3_oth bssTapeClock
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
                (by simp; omega)
              have h1 := hb1_oth bssTapeClock (by intro h; cases congrArg Fin.val h)
              rw [h3.2, hb2_eq]; simp [h1.2, hclkP]; omega)
          (by rw [hb3_inp, hb2_eq, hb1_inp, hinp]; rfl)
          (by rw [hb3_out, hb2_eq, hb1_out, hout]; rfl)
          (fun i ↦ by
            have hne_i (idx : Fin (posSLPBSSNumTapes k k_c k_p)) (hidx : idx.val < 8) :
                bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i ≠ idx := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have h3 := hb3_oth (bssTapeTM i) (hne_i bssTapeAns (by simp))
              (hne_i bssTapeCode (by simp))
                (hne_i bssTapeQuery (by simp))
              (hne_i bssTapeVal (by simp)) (hne_i bssTapeRegA (by simp))
              (hne_i bssTapeRegB (by simp)) (by simp; omega)
            have h1 := hb1_oth (bssTapeTM i) (hne_i bssTapeAns (by simp))
            have hneC := hne_i bssTapeClock (by simp)
            exact ⟨fun z ↦ by rw [h3.1, hb2_eq, h1.1, (hwork i).1]; rfl,
              by rw [h3.2, hb2_eq]; simp [hneC, h1.2, (hwork i).2]; rfl⟩)
          (by simpa [MultiTapeMachine.Config.receive] using hb3_qW)
          (by simpa [MultiTapeMachine.Config.receive] using hb3_qP)
          (by simp [MultiTapeMachine.Config.receive]; omega)
          hb3_codeB hb3_pB
          (L' - 1) (L' - 1) (L' - 1)
          ⟨by rw [hb3_ansP]; omega, by rw [hb3_ansP]; omega, fun z ↦ by
            rw [hb3_ansT]; by_cases hz : z = L' - 1 <;> simp [hz]; omega⟩
          (by omega)
          (by rw [hb3_ansP]; simp [MultiTapeMachine.Config.receive])
          (fun z h1 h2 ↦ by
            have hz : z = L' - 1 := by omega
            subst hz
            rw [hb3_ansT, Function.update_self]
            simp [MultiTapeMachine.Config.receive])
          (fun z hz ↦ by
            simp only [MultiTapeMachine.Config.receive, Function.update_self]
            by_cases h0 : 0 ≤ z - (L' - 1)
            · simp only [h0, ↓reduceIte]
              have hge1 : 1 ≤ (z - (L' - 1)).toNat := by omega
              exact List.getElem?_eq_none hge1
            · simp only [h0, ↓reduceIte])
        refine ⟨d0 + 1 + dq + d', ?_, ?_, ?_⟩
        · have : (rem + 1) * Q = rem * Q + Q := by ring
          dsimp only [Q] at this hdq_bd ⊢
          omega
        · rw [add_comm (d0 + 1 + dq), Function.iterate_add_apply, add_comm (d0 + 1),
            Function.iterate_add_apply, add_comm d0, Function.iterate_add_apply,
            Function.iterate_one, hb3_it]
          exact hhalt'
        · rw [hrun_succ, htr]
          dsimp only
          rw [languageOracle_apply]
          rw [add_comm (d0 + 1 + dq), Function.iterate_add_apply, add_comm (d0 + 1),
            Function.iterate_add_apply, add_comm d0, Function.iterate_add_apply,
            Function.iterate_one, hb3_it]
          exact hout'

end MasterSim

private lemma computableInPolyTime_polyClock (c d : ℕ) :
    ComputableInPolyTime (fun w : List Bool ↦ c * (w.length + 1) ^ d) encBits encUnary := by
  open ComputableInPolyTime in
  exact unary_mul.comp ((const c).prod ((unary_pow d).comp (unary_add.comp (length_bits.prod
    (const 1)))))

private lemma map_realToBool_boolListToReal (w : List Bool) :
    (boolListToReal w).map bssRealToBool = w := by
  rw [boolListToReal_eq_map, List.map_map]
  have hfun : bssRealToBool ∘ (fun b : Bool ↦ if b then (1 : ℝ) else 0) = id := by
    exact funext bssRealToBool_bssBoolToReal
  simp [hfun]

private lemma exists_polyTime_tm {β : Type*} {f : List Bool → β} {encOut : β ↪ List Bool}
    (hf : ComputableInPolyTime f encBits encOut) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (c d : ℕ),
      ∀ w : List Bool,
        (tm.runFrom (tm.initCfg w) (c * (w.length + 1) ^ d)).Halted ∧
        (tm.runFrom (tm.initCfg w) (c * (w.length + 1) ^ d)).output = encOut (f w) := by
  obtain ⟨t, s, ht, _, k, State, hfin, tm, htm⟩ := hf
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨k, State, hfin, tm, c, d, fun w ↦ ?_⟩
  have hw := htm w
  simp only [encBits_apply] at hw
  have hts : tm.ComputesInTimeAndSpace w (encOut (f w)) (c * (w.length + 1) ^ d)
      (s w.length) :=
    ⟨hw.1, hw.2.1.mono (hcd w.length), hw.2.2⟩
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm w (c * (w.length + 1) ^ d)
  have hh : (tm.runFrom (tm.initCfg w) (c * (w.length + 1) ^ d)).Halted := hts.2.1 p le_rfl
  obtain ⟨u, hu, hout⟩ := hts.1
  have heq : tm.runFrom (tm.initCfg w) u = tm.runFrom (tm.initCfg w) (c * (w.length + 1) ^ d) := by
    rcases le_total u (c * (w.length + 1) ^ d) with hle | hle
    · exact (runFrom_eq_of_halt tm _ hle hu).symm
    · exact runFrom_eq_of_halt tm _ hle hh
  exact ⟨hh, heq ▸ hout⟩

/-- Every language in `PWithOracle (encIntSLP '' PosSLP) encBits` belongs to `BoolPartPR0`, proved
unconditionally under standard Lean axioms. -/
theorem PWithPosSLP_subset_BoolPartPR0 :
    PWithOracle (encIntSLP '' PosSLP) encBits ⊆ BoolPartPR0 := by
  intro L hL
  obtain ⟨f, ⟨prog, hppt, hprog⟩, hf_mem⟩ := hL
  obtain ⟨k, m, tm, c, d, htm⟩ := IsOraclePPTOn.exists_fin_run_pure_false hppt
  obtain ⟨k_c, State_c, hfin_c, tm_c, c_c, d_c, htm_c⟩ :=
    exists_polyTime_tm (computableInPolyTime_polyClock c d)
  obtain ⟨k_p, State_p, hfin_p, tm_p, c_p, d_p, htm_p⟩ :=
    exists_polyTime_tm computableInPolyTime_compilePosSLP
  let L_R : Set (List ℝ) := {x : List ℝ | f (x.map bssRealToBool) = true}
  rw [mem_BoolPartPR0_iff]
  refine ⟨L_R, ?_, ?_⟩
  · rw [mem_PR0_iff]
    let M := posSLPBSSMachine tm tm_c tm_p
    let D := d_c + d * (d_p + 2) + 1
    let C := 2 + c_c + 2 * c + 10 + c * (6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p +
      4 * k_p + 25) + 5
    refine ⟨posSLPBSSNumTapes k k_c k_p, PosSLPBSSMode m State_c State_p k_p,
      Fintype.ofFinite _, M, ?_⟩
    rw [M.decidesInPolyTime_iff]
    refine ⟨C, D, fun x ↦ ?_⟩
    set w := x.map bssRealToBool
    have hw_len : w.length = x.length := List.length_map _
    set T := c * (w.length + 1) ^ d
    -- Step 0: `init0` and `init1` (2 steps)
    set s0 := Cfg.init M.q₀ x
    set s1 := M.step s0
    set s2 := M.step s1
    have hs1_eq : s1 = { s0 with
        state := some .init1,
        workTapes := Function.update (Function.update s0.workTapes bssTapeRegA
          (Function.update (fun _ ↦ none) 0 (some 0))) bssTapeRegB
          (Function.update (fun _ ↦ none) 0 (some 1)) } := by
      change M.step s0 = _
      rw [M.step_of_state_some (q := .init0) rfl]
      dsimp only [M]
      simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
        posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
      have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
        (evalBSSWriteOp s0.inputSymbol s0.workTapeSymbols
          (if idx = bssTapeRegA then (.zero, (0 : SignType))
            else if idx = bssTapeRegB then (.one, (0 : SignType))
            else (.keep, (0 : SignType))).1).2 = true) ∧
          (evalBSSWriteOp s0.inputSymbol s0.workTapeSymbols .keep).2 = true :=
        ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
      simp only [hok, implies_true, and_self, ↓reduceIte]
      apply posSLPBSSCfg_ext
      · rfl
      · simp [s0, moveInputPos_zero]
      · intro i z
        by_cases hA : i = bssTapeRegA
        · subst hA
          have hAB : (bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
            intro h; cases congrArg Fin.val h
          simp [s0, hAB]
        · by_cases hB : i = bssTapeRegB
          · subst hB; simp [s0, hA]
          · simp [s0, hA, hB]
      · intro i
        by_cases hA : i = bssTapeRegA
        · simp [hA]
        · by_cases hB : i = bssTapeRegB
          · subst hB; simp [hA]
          · simp [hA, hB]
      · simp [s0]
    have hs2_eq : s2 = { s0 with
        state := some (.runClock tm_c.q₀),
        workTapes := fun idx ↦
          if idx = bssTapeNegOne ∨ idx = bssTapeClock ∨ idx = bssTapeQuery ∨ idx = bssTapeAns then
            Function.update (fun _ ↦ none) 0 (some (-1))
          else s1.workTapes idx,
        workTapePos := Function.update (Function.update s0.workTapePos bssTapeClock 1)
          bssTapeQuery 1 } := by
      change M.step s1 = _
      rw [M.step_of_state_some (by rw [hs1_eq])]
      dsimp only [M]
      simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
        posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
      have hA : s1.workTapeSymbols bssTapeRegA = some 0 := by
        have hAB : (bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
          intro h; cases congrArg Fin.val h
        rw [bssCfg_workTapeSymbols, hs1_eq]; simp [hAB, s0]
      have hB : s1.workTapeSymbols bssTapeRegB = some 1 := by
        rw [bssCfg_workTapeSymbols, hs1_eq]; simp [s0]
      have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
        (evalBSSWriteOp s1.inputSymbol s1.workTapeSymbols
          (if idx = bssTapeNegOne then (.sub bssTapeRegA bssTapeRegB, (0 : SignType))
           else if idx = bssTapeClock then (.sub bssTapeRegA bssTapeRegB, (1 : SignType))
           else if idx = bssTapeQuery then (.sub bssTapeRegA bssTapeRegB, (1 : SignType))
           else if idx = bssTapeAns then (.sub bssTapeRegA bssTapeRegB, (0 : SignType))
           else (.keep, (0 : SignType))).1).2 = true) ∧
          (evalBSSWriteOp s1.inputSymbol s1.workTapeSymbols .keep).2 = true :=
        ⟨fun idx ↦ by split_ifs <;> simp [evalBSSWriteOp_sub, hA, hB], by simp⟩
      simp only [hok, implies_true, and_self, ↓reduceIte]
      have hne_0A : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
        intro h; cases congrArg Fin.val h
      have hne_0B : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
        intro h; cases congrArg Fin.val h
      have hne_cA : (bssTapeClock : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
        intro h; cases congrArg Fin.val h
      have hne_cB : (bssTapeClock : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
        intro h; cases congrArg Fin.val h
      have hne_qA : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
        intro h; cases congrArg Fin.val h
      have hne_qB : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
        intro h; cases congrArg Fin.val h
      have hne_aA : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
        intro h; cases congrArg Fin.val h
      have hne_aB : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
        intro h; cases congrArg Fin.val h
      have hne_cQ : (bssTapeClock : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
        intro h; cases congrArg Fin.val h
      apply posSLPBSSCfg_ext
      · rfl
      · simp [hs1_eq, s0, moveInputPos_zero]
      · intro i z
        by_cases h0 : i = bssTapeNegOne
        · subst h0
          simp only [Action.apply_workTapes, ↓reduceIte]
          rw [evalBSSWriteOp_sub, hA, hB]
          simp [hs1_eq, hne_0A, hne_0B, s0]
        · by_cases hC : i = bssTapeClock
          · subst hC
            simp only [Action.apply_workTapes, h0, ↓reduceIte]
            rw [evalBSSWriteOp_sub, hA, hB]
            simp [hs1_eq, hne_cA, hne_cB, s0]
          · by_cases hQ : i = bssTapeQuery
            · subst hQ
              simp only [Action.apply_workTapes, h0, hC, ↓reduceIte]
              rw [evalBSSWriteOp_sub, hA, hB]
              simp [hs1_eq, hne_qA, hne_qB, s0]
            · by_cases hAn : i = bssTapeAns
              · subst hAn
                simp only [Action.apply_workTapes, h0, hC, hQ, ↓reduceIte]
                rw [evalBSSWriteOp_sub, hA, hB]
                simp [hs1_eq, hne_aA, hne_aB, s0]
              · simp [h0, hC, hQ, hAn]
      · intro i
        by_cases h0 : i = bssTapeNegOne
        · subst h0
          have : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
            intro h; cases congrArg Fin.val h
          have : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
            intro h; cases congrArg Fin.val h
          simp [s0, *]
        · by_cases hC : i = bssTapeClock
          · subst hC; simp [h0, hne_cQ, hs1_eq, s0]
          · by_cases hQ : i = bssTapeQuery
            · subst hQ; simp [h0, hC, hs1_eq, s0]
            · by_cases hAn : i = bssTapeAns
              · subst hAn; simp [h0, hC, hQ, hs1_eq, s0]
              · simp [h0, hC, hQ, hAn, hs1_eq, s0]
      · simp [hs1_eq]
    -- Phase 1: `runClock` + `rewindClockAndInput`
    have hclk_spec := htm_c w
    have ht_c_halt : (tm_c.runFrom (tm_c.initCfg w) (c_c * (w.length + 1) ^ d_c)).Halted :=
      hclk_spec.1
    have ht_c_out : (tm_c.runFrom (tm_c.initCfg w) (c_c * (w.length + 1) ^ d_c)).output =
        List.replicate T true := by
      simpa [encUnary_apply, T] using hclk_spec.2
    obtain ⟨dc1, hdc1_le, s3, hs3_it, hs3_st, hs3_clkW, hs3_clkP, hs3_out, hs3_oth⟩ :=
      posSLPBSS_runClock_phase tm tm_c tm_p (c_c * (w.length + 1) ^ d_c) T ht_c_halt ht_c_out s2
        (by rw [hs2_eq]) (by rw [hs2_eq]; rfl)
        (by rw [hs2_eq]; exact ⟨by simp, fun _ hi ↦ by simp at hi, fun z hz ↦ by
              simp [show z ≠ 0 by simp at hz; omega]⟩)
        (by rw [hs2_eq]
            have : (bssTapeClock : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
              intro h; cases congrArg Fin.val h
            simp [this])
        (fun i ↦ by
          have hlt : 8 ≤ (bssTapeClk (k := k) (k_c := k_c) (k_p := k_p) i).val := by
            simp; omega
          have hne (idx : Fin (posSLPBSSNumTapes k k_c k_p)) (h : idx.val < 8) :
              bssTapeClk (k := k) (k_c := k_c) (k_p := k_p) i ≠ idx := by
            intro heq; have := congrArg Fin.val heq; omega
          rw [hs2_eq]; simp [hne bssTapeNegOne (by simp),
            hne bssTapeClock (by simp),
            hne bssTapeQuery (by simp), hne bssTapeAns (by simp),
              hs1_eq,
            hne bssTapeRegA (by simp), hne bssTapeRegB (by simp), s0])
    obtain ⟨dc2, hdc2_le, hs4_eq⟩ :=
      posSLPBSS_rewindClockAndInput_phase tm tm_c tm_p s3 hs3_st hs3_clkW
      hs3_clkP
    set s4 : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x := { s3 with
      state := some (.runTM tm.initial), inputPos := 1,
      workTapePos := Function.update s3.workTapePos bssTapeClock 1 }
    -- Phase 2: `runTM_phase`
    have htm_p_all : ∀ q : List Bool,
        (tm_p.runFrom (tm_p.initCfg q) (c_p * (q.length + 1) ^ d_p)).Halted ∧
        (tm_p.runFrom (tm_p.initCfg q) (c_p * (q.length + 1) ^ d_p)).output = compilePosSLP q :=
      fun q ↦ ⟨(htm_p q).1, by simpa using (htm_p q).2⟩
    have hs4_oth (idx : Fin (posSLPBSSNumTapes k k_c k_p)) (hC : idx ≠ bssTapeClock)
        (hnot : ¬ (8 + k ≤ idx.val ∧ idx.val < 8 + k + k_c)) :
        s4.workTapes idx = s2.workTapes idx ∧ s4.workTapePos idx = s2.workTapePos idx := by
      have ho := hs3_oth idx hC hnot
      exact ⟨ho.1, by simp [s4, hC, ho.2]⟩
    obtain ⟨dtm, hdtm_le, hhalt_tm, hout_tm⟩ :=
      runTM_phase tm tm_c tm_p T c_p d_p htm_p_all T le_rfl (tm.initialConfig w) s4
        rfl
        (by have ho := hs4_oth bssTapeNegOne
              (by intro h; cases congrArg Fin.val h) (by simp)
            have h1 : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
              intro h; cases congrArg Fin.val h
            have h2 : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
              intro h; cases congrArg Fin.val h
            rw [ho.1, ho.2, hs2_eq]; simp [h1, h2, s0])
        hs3_clkW
        (by simp [s4])
        rfl
        (by simp [s4, hs3_out, hs2_eq, s0, MultiTapeMachine.initialConfig])
        (fun i ↦ by
          have hne (idx : Fin (posSLPBSSNumTapes k k_c k_p)) (h : idx.val < 8) :
              bssTapeTM (k := k) (k_c := k_c) (k_p := k_p) i ≠ idx := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          have ho := hs4_oth (bssTapeTM i) (hne bssTapeClock (by simp))
            (by simp)
          rw [ho.1, ho.2, hs2_eq, hs1_eq]
          simp [hne bssTapeNegOne (by simp),
            hne bssTapeClock (by simp),
            hne bssTapeQuery (by simp), hne bssTapeAns (by simp),
            hne bssTapeRegA (by simp), hne bssTapeRegB (by simp),
            s0, MultiTapeMachine.initialConfig])
        (by have ho := hs4_oth bssTapeQuery
              (by intro h; cases congrArg Fin.val h) (by simp; omega)
            rw [ho.1, hs2_eq]
            exact ⟨by simp, fun _ hi ↦ by simp [MultiTapeMachine.initialConfig] at hi, fun z hz ↦ by
              simp [MultiTapeMachine.initialConfig] at hz; simp [show z ≠ 0 by omega]⟩)
        (by have ho := hs4_oth bssTapeQuery
              (by intro h; cases congrArg Fin.val h) (by simp; omega)
            rw [ho.2, hs2_eq]; simp [MultiTapeMachine.initialConfig])
        (by simp [MultiTapeMachine.initialConfig])
        (by have ho := hs4_oth bssTapeCode
              (by intro h; cases congrArg Fin.val h) (by simp; omega)
            have h1 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeNegOne := by
              intro h; cases congrArg Fin.val h
            have h2 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
              intro h; cases congrArg Fin.val h
            have h3 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
              intro h; cases congrArg Fin.val h
            have h4 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeAns := by
              intro h; cases congrArg Fin.val h
            have h5 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
              intro h; cases congrArg Fin.val h
            have h6 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
              intro h; cases congrArg Fin.val h
            rw [ho.1, hs2_eq, hs1_eq]; simp [h1, h2, h3, h4, h5, h6, s0])
        (fun i ↦ by
          have hne (idx : Fin (posSLPBSSNumTapes k k_c k_p)) (h : idx.val < 8) :
              bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ idx := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          have ho := hs4_oth (bssTapePrs i) (hne bssTapeClock (by simp))
            (by simp)
          rw [ho.1, hs2_eq, hs1_eq]
          simp [hne bssTapeNegOne (by simp),
            hne bssTapeClock (by simp),
            hne bssTapeQuery (by simp), hne bssTapeAns (by simp),
            hne bssTapeRegA (by simp), hne bssTapeRegB (by simp), s0])
        0 0 0
        (by have ho := hs4_oth bssTapeAns
              (by intro h; cases congrArg Fin.val h) (by simp; omega)
            have h1 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
              intro h; cases congrArg Fin.val h
            have h2 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
              intro h; cases congrArg Fin.val h
            rw [ho.1, ho.2, hs2_eq]
            refine ⟨by simp [h1, h2, s0], by simp [h1, h2, s0], fun z ↦ ?_⟩
            by_cases hz : z = 0 <;> simp [h1, h2, hz]; omega)
        (by omega)
        (by have ho := hs4_oth bssTapeAns
              (by intro h; cases congrArg Fin.val h) (by simp; omega)
            have h1 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeClock := by
              intro h; cases congrArg Fin.val h
            have h2 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
              intro h; cases congrArg Fin.val h
            rw [ho.2, hs2_eq]; simp [h1, h2, s0, MultiTapeMachine.initialConfig])
        (fun z h1 h2 ↦ by
          have hz : z = 0 := by omega
          subst hz
          have ho := hs4_oth bssTapeAns
            (by intro h; cases congrArg Fin.val h) (by simp; omega)
          rw [ho.1, hs2_eq]; simp [MultiTapeMachine.initialConfig])
        (fun z _ ↦ by simp [MultiTapeMachine.initialConfig])
    -- Total step bound `d_tot ≤ C * (x.length + 1) ^ D`
    set d_tot := 2 + dc1 + dc2 + dtm
    have hstep_tot : M.step^[d_tot] s0 = M.step^[dtm] s4 := by
      have h2 : M.step^[2] s0 = s2 := rfl
      rw [show d_tot = dtm + (dc2 + (dc1 + 2)) by omega,
        Function.iterate_add_apply _ dtm, Function.iterate_add_apply _ dc2,
        Function.iterate_add_apply _ dc1, h2, hs3_it, hs4_eq]
    have hd_tot_le : d_tot ≤ C * (x.length + 1) ^ D := by
      set N := x.length + 1
      have hN1 : 1 ≤ N := by omega
      have hpow_le (a b : ℕ) (hab : a ≤ b) : N ^ a ≤ N ^ b := Nat.pow_le_pow_right hN1 hab
      have h1 : 1 ≤ N ^ D := Nat.one_le_pow D N hN1
      have hdc1' : dc1 ≤ c_c * N ^ D :=
        hdc1_le.trans (by rw [hw_len]; exact Nat.mul_le_mul_left c_c (hpow_le d_c D (by omega)))
      have hT_le : T ≤ c * N ^ d := by dsimp only [T, N]; rw [hw_len]
      have hT_leD : T ≤ c * N ^ D := hT_le.trans (Nat.mul_le_mul_left c (hpow_le d D (by
        have hd_le : d ≤ d * (d_p + 2) := Nat.le_mul_of_pos_right d (by omega)
        dsimp only [D]; omega)))
      have hx_leD : x.length ≤ N ^ D := (Nat.le_succ _).trans (by
        calc N = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ D := hpow_le 1 D (by omega))
      have hTp1 : (T + 1) ^ d_p ≤ (c + 1) ^ d_p * N ^ (d * d_p) := by
        have hbase : T + 1 ≤ (c + 1) * N ^ d := by
          have : 1 ≤ N ^ d := Nat.one_le_pow d N hN1
          have : (c + 1) * N ^ d = c * N ^ d + N ^ d := by ring
          omega
        calc (T + 1) ^ d_p ≤ ((c + 1) * N ^ d) ^ d_p := Nat.pow_le_pow_left hbase d_p
          _ = (c + 1) ^ d_p * (N ^ d) ^ d_p := Nat.mul_pow _ _ _
          _ = (c + 1) ^ d_p * N ^ (d * d_p) := by rw [← pow_mul]
      have hTQ : T * (6 * T + (4 * k_p + 6) * (c_p * (T + 1) ^ d_p) + 4 * k_p + 22) ≤
          c * (6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p + 4 * k_p + 25) * N ^ D := by
        have h6T : 6 * T ≤ 6 * c * N ^ (d * d_p + d) := by
          calc 6 * T ≤ 6 * (c * N ^ d) := Nat.mul_le_mul_left 6 hT_le
            _ = 6 * c * N ^ d := by ring
            _ ≤ 6 * c * N ^ (d * d_p + d) := Nat.mul_le_mul_left _ (hpow_le d _ (by omega))
        have hcp : (4 * k_p + 6) * (c_p * (T + 1) ^ d_p) ≤
            (4 * k_p + 6) * c_p * (c + 1) ^ d_p * N ^ (d * d_p + d) := by
          calc (4 * k_p + 6) * (c_p * (T + 1) ^ d_p)
              ≤ (4 * k_p + 6) * (c_p * ((c + 1) ^ d_p * N ^ (d * d_p))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hTp1)
            _ = (4 * k_p + 6) * c_p * (c + 1) ^ d_p * N ^ (d * d_p) := by ring
            _ ≤ (4 * k_p + 6) * c_p * (c + 1) ^ d_p * N ^ (d * d_p + d) :=
                Nat.mul_le_mul_left _ (hpow_le _ _ (by omega))
        have hconst : 4 * k_p + 22 ≤ (4 * k_p + 25) * N ^ (d * d_p + d) := by
          have : 1 ≤ N ^ (d * d_p + d) := Nat.one_le_pow _ N hN1
          calc 4 * k_p + 22 ≤ (4 * k_p + 25) * 1 := by omega
            _ ≤ (4 * k_p + 25) * N ^ (d * d_p + d) := Nat.mul_le_mul_left _ this
        have hsum : 6 * T + (4 * k_p + 6) * (c_p * (T + 1) ^ d_p) + 4 * k_p + 22 ≤
            (6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p + 4 * k_p + 25) * N ^ (d * d_p + d) := by
          have hdist : (6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p + 4 * k_p + 25) *
              N ^ (d * d_p + d) =
              6 * c * N ^ (d * d_p + d) +
              (4 * k_p + 6) * c_p * (c + 1) ^ d_p * N ^ (d * d_p + d) +
              (4 * k_p + 25) * N ^ (d * d_p + d) := by ring
          omega
        calc T * (6 * T + (4 * k_p + 6) * (c_p * (T + 1) ^ d_p) + 4 * k_p + 22)
            ≤ (c * N ^ d) * ((6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p + 4 * k_p + 25) *
                N ^ (d * d_p + d)) := Nat.mul_le_mul hT_le hsum
          _ = c * (6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p + 4 * k_p + 25) *
                (N ^ d * N ^ (d * d_p + d)) := by ring
          _ = c * (6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p + 4 * k_p + 25) *
                N ^ (d + (d * d_p + d)) := by rw [← pow_add]
          _ ≤ c * (6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p + 4 * k_p + 25) * N ^ D := by
                exact Nat.mul_le_mul_left _ (hpow_le _ D (by
                  have : d * (d_p + 2) = d * d_p + 2 * d := by ring
                  dsimp only [D]; omega))
      have hC_dist : C * N ^ D =
          (2 + 10 + 5) * N ^ D + c_c * N ^ D + 2 * c * N ^ D +
          c * (6 * c + (4 * k_p + 6) * c_p * (c + 1) ^ d_p + 4 * k_p + 25) * N ^ D := by
        dsimp only [C]; ring
      have h2c : 2 * c * N ^ D = c * N ^ D + c * N ^ D := by ring
      dsimp only [d_tot] at hdtm_le ⊢
      omega
    have hfinal_eq : M.step^[C * (x.length + 1) ^ D] s0 = M.step^[dtm] s4 := by
      rw [← hstep_tot]
      exact posSLPBSS_step_of_halted M hd_tot_le (by rw [hstep_tot]; exact hhalt_tm)
    have htm_out : OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
        (tm.run (pure false) (fun op word ↦ OracleComp.query (op, word)) T w) = [f w] := by
      have h := htm w (languageOracle (encIntSLP '' PosSLP))
      simpa [T, encBits_apply, encBool_apply, hprog w] using h
    refine ⟨by rw [hfinal_eq]; exact hhalt_tm, ?_, ?_⟩
    · rw [hfinal_eq, hout_tm]
      change (OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
        (tm.run (pure false) (fun op word ↦ OracleComp.query (op, word)) T w)).map
          bssBoolToReal = [1] ↔ x ∈ L_R
      rw [htm_out]
      cases hf : f w <;> simp [L_R, w, hf]
    · rw [hfinal_eq, hout_tm]
      change (OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
        (tm.run (pure false) (fun op word ↦ OracleComp.query (op, word)) T w)).map
          bssBoolToReal = [0] ↔ x ∉ L_R
      rw [htm_out]
      cases hf : f w <;> simp [L_R, w, hf]
  · ext w
    rw [mem_booleanPart_iff]
    simp only [Set.mem_ofPred_eq, L_R, map_realToBool_boolListToReal]
    exact (hf_mem w).symm

/-- **Allender–Bürgisser–Kjeldgaard-Pedersen–Miltersen oracle characterization** (2009, Proposition
1.1): $\mathsf{P}^{\mathrm{PosSLP}} = \mathrm{BP}(\mathsf{P}_{\mathbb{R}}^0)$, proved
unconditionally under standard Lean axioms. -/
theorem PWithPosSLP_eq_BoolPartPR0 :
    PWithOracle (encIntSLP '' PosSLP) encBits = BoolPartPR0 :=
  Set.Subset.antisymm PWithPosSLP_subset_BoolPartPR0 BoolPartPR0_subset_PWithPosSLP

end PaperLib.Computability
