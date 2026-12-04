/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.PosSLPBSSMachine
public import PaperLib.Computability.Complexity.PosSLPBytecode

import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Tactic.Ring

/-!
# Parsing and Bytecode Execution Phases of `posSLPBSSMachine`

This module proves correctness and exact step bounds for the query-compilation phase
(`PaperLib.Computability.posSLPBSS_runParse_phase`) and the 3-bit bytecode execution phase
(`PaperLib.Computability.posSLPBSS_execBytecode_phase`) of `posSLPBSSMachine`.

## Main results

* `PaperLib.Computability.posSLPBSS_runParse_phase`: step-bounded simulation of the bytecode
  compiler `tm_p` with contiguous sentinelized scratch intervals.
* `PaperLib.Computability.posSLPBSS_execBytecode_phase`: exact simulation of `execCode` on the
  value tape and accumulator registers.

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

/-- Phase 2: `posSLPBSSMachine` simulates `tm_p` on the query tape to emit `compilePosSLP q`
onto the bytecode tape while maintaining contiguous sentinelized intervals on parser tapes. -/
theorem posSLPBSS_runParse_phase {x : List ℝ} (next : Fin m) (q : List Bool) (t_p : ℕ)
    (ht : (tm_p.runFrom (tm_p.initCfg q) t_p).Halted)
    (hout : (tm_p.runFrom (tm_p.initCfg q) t_p).output = compilePosSLP q)
    (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x)
    (hq : cfg.state = some (.runParse next tm_p.q₀))
    (hneg : cfg.workTapes bssTapeNegOne (cfg.workTapePos bssTapeNegOne) = some (-1))
    (hqW : HoldsWord (cfg.workTapes bssTapeQuery) 0 q) (hqP : cfg.workTapePos bssTapeQuery = 1)
    (hcodeOff : ℤ) (hcodeW : HoldsWord (cfg.workTapes bssTapeCode) hcodeOff [])
    (hcodeP : cfg.workTapePos bssTapeCode = hcodeOff + 1)
    (hpInit : ∀ i : Fin k_p,
      cfg.workTapes (bssTapePrs i) =
        Function.update (fun _ ↦ none) (cfg.workTapePos (bssTapePrs i)) (some (-1))) :
    ∃ d ≤ 2 * t_p, ∃ c' : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x,
      (posSLPBSSMachine tm tm_c tm_p).step^[d] cfg = c' ∧
      c'.state = some (.codeRewind next) ∧
      c'.workTapes bssTapeQuery = cfg.workTapes bssTapeQuery ∧
      0 ≤ c'.workTapePos bssTapeQuery ∧ c'.workTapePos bssTapeQuery ≤ q.length + 1 ∧
      HoldsWord (c'.workTapes bssTapeCode) hcodeOff (compilePosSLP q) ∧
      c'.workTapePos bssTapeCode = hcodeOff + 1 + (compilePosSLP q).length ∧
      (∀ i : Fin k_p, ∃ L R : ℤ,
        HasContigSupport (c'.workTapes (bssTapePrs i)) (c'.workTapePos (bssTapePrs i)) L R ∧
        R - L ≤ 2 * t_p) ∧
      c'.inputPos = cfg.inputPos ∧ c'.output = cfg.output ∧
      (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeQuery → idx ≠ bssTapeCode →
        idx.val < 8 + k + k_c →
        c'.workTapes idx = cfg.workTapes idx ∧ c'.workTapePos idx = cfg.workTapePos idx) := by
  let : DecidablePred (fun u ↦ (tm_p.runFrom (tm_p.initCfg q) u).Halted) := Classical.decPred _
  have hex : ∃ u, (tm_p.runFrom (tm_p.initCfg q) u).Halted := ⟨t_p, ht⟩
  set u := Nat.find hex
  have hu_le : u ≤ t_p := Nat.find_min' hex ht
  have hu_halt : (tm_p.runFrom (tm_p.initCfg q) u).Halted := Nat.find_spec hex
  have hu_out : (tm_p.runFrom (tm_p.initCfg q) u).output = compilePosSLP q := by
    rw [← hout, MultiTapeTM.runFrom_eq_of_halt tm_p (tm_p.initCfg q) hu_le hu_halt]
  let pOff : Fin k_p → ℤ := fun i ↦ cfg.workTapePos (bssTapePrs i)
  have hsim : ∀ r ≤ u, ∃ d ≤ 2 * r,
      let tcfg := tm_p.runFrom (tm_p.initCfg q) r
      let bcfg := (posSLPBSSMachine tm tm_c tm_p).step^[d] cfg
      bcfg.state = (match tcfg.state with
        | none => some (.codeRewind next)
        | some qp => some (.runParse next qp)) ∧
      bcfg.workTapes bssTapeQuery = cfg.workTapes bssTapeQuery ∧
      bcfg.workTapePos bssTapeQuery = (tcfg.inputPos.val : ℤ) ∧
      HoldsWord (bcfg.workTapes bssTapeCode) hcodeOff tcfg.output ∧
      bcfg.workTapePos bssTapeCode = hcodeOff + 1 + tcfg.output.length ∧
      (∀ i : Fin k_p, ∃ L R : ℤ,
        HasContigSupport (bcfg.workTapes (bssTapePrs i)) (bcfg.workTapePos (bssTapePrs i)) L R ∧
        R - L ≤ 2 * r ∧
        bcfg.workTapePos (bssTapePrs i) = pOff i + tcfg.workTapePos i ∧
        (∀ z : ℤ, L ≤ z → z ≤ R →
          bcfg.workTapes (bssTapePrs i) z =
            some ((tcfg.workTapes i (z - pOff i)).elim (-1 : ℝ) bssBoolToReal)) ∧
        (∀ z : ℤ, z < L ∨ R < z → tcfg.workTapes i (z - pOff i) = none)) ∧
      bcfg.inputPos = cfg.inputPos ∧ bcfg.output = cfg.output ∧
      (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeQuery → idx ≠ bssTapeCode →
        idx.val < 8 + k + k_c →
        bcfg.workTapes idx = cfg.workTapes idx ∧ bcfg.workTapePos idx = cfg.workTapePos idx) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨0, le_rfl, by simpa [MultiTapeTM.runFrom, MultiTapeNTM.initCfg] using hq, rfl,
        by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, hqP],
        by simpa [MultiTapeTM.runFrom, MultiTapeNTM.initCfg] using hcodeW,
        by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, hcodeP],
        fun i ↦ ⟨pOff i, pOff i,
          ⟨le_rfl, le_rfl, fun z ↦ by
            simp only [Function.iterate_zero, id_eq, hpInit i, pOff]
            by_cases hz : z = cfg.workTapePos (bssTapePrs i)
            · simp [hz]
            · simp [hz]; omega⟩,
          by omega, by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, pOff],
          fun z h1 h2 ↦ by
            have hz : z = pOff i := by omega
            subst hz; simp [hpInit i, pOff, MultiTapeTM.runFrom, MultiTapeNTM.initCfg],
          fun _ _ ↦ rfl⟩,
        rfl, rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
    | succ r ih =>
      intro hr
      have hr_lt : r < u := by omega
      have hlive : (tm_p.runFrom (tm_p.initCfg q) r).state ≠ none := Nat.find_min hex hr_lt
      rcases hq_r : (tm_p.runFrom (tm_p.initCfg q) r).state with _ | qp
      · exact absurd hq_r hlive
      obtain ⟨d, hd_le, hs_r, hqT_r, hqP_r, hcw_r, hcp_r, hp_r, hinp_r, hout_r, hother_r⟩ :=
        ih hr_lt.le
      rw [hq_r] at hs_r
      set tcfg := tm_p.runFrom (tm_p.initCfg q) r
      set bcfg := (posSLPBSSMachine tm tm_c tm_p).step^[d] cfg
      have hneg_b : bcfg.workTapes bssTapeNegOne (bcfg.workTapePos bssTapeNegOne) = some (-1) := by
        have ho := hother_r bssTapeNegOne (by intro h; cases congrArg Fin.val h)
          (by intro h; cases congrArg Fin.val h) (by simp)
        rw [ho.1, ho.2]; exact hneg
      have hnoBlank : bssAnyBlankPrs (k := k) (k_c := k_c) (k_p := k_p)
          (fun idx ↦ cellSign (bcfg.workTapeSymbols idx)) = false := by
        rw [bssAnyBlankPrs_eq]
        rw [List.any_eq_false]
        intro j _
        obtain ⟨L, R, ⟨hLp, hpR, hsupp⟩, _, _, _, _⟩ := hp_r j
        have hne : bcfg.workTapes (bssTapePrs j) (bcfg.workTapePos (bssTapePrs j)) ≠ none :=
          (hsupp _).mpr ⟨hLp, hpR⟩
        simp only [decide_eq_true_eq, bssCfg_workTapeSymbols, bssCellSign_eq_blank_iff]
        exact hne
      have hqSign : bssSentSignToOptBool (cellSign (bcfg.workTapeSymbols bssTapeQuery)) =
        tcfg.inputSymbol := by
        rw [bssCfg_workTapeSymbols, hqT_r, hqP_r, Cfg.inputSymbol_eq_inputAt]
        unfold inputAt
        by_cases h0 : tcfg.inputPos.val = 0
        · simp [h0, hqW.1]
        · have hlt2 := tcfg.inputPos.isLt
          by_cases hgt : tcfg.inputPos.val = q.length + 1
          · simp only [hgt, Nat.add_sub_cancel, List.getElem?_eq_none le_rfl]
            rw [hqW.2.2 (q.length + 1 : ℕ) (Or.inr (by omega)), cellSign_none]
            simp
          · have hlt : tcfg.inputPos.val - 1 < q.length := by omega
            simp only [h0, ↓reduceIte, List.getElem?_eq_getElem hlt]
            have heq : (tcfg.inputPos.val : ℤ) = 0 + 1 + ((tcfg.inputPos.val - 1 : ℕ) : ℤ) := by
              omega
            rw [heq, hqW.2.1 (tcfg.inputPos.val - 1) hlt]
            cases q[tcfg.inputPos.val - 1] <;> simp
      have hpSign : (fun i : Fin k_p ↦
          bssSentSignToOptBool (cellSign (bcfg.workTapeSymbols (bssTapePrs i)))) =
            tcfg.workTapeSymbols := by
        funext i
        obtain ⟨L, R, ⟨hLp, hpR, _⟩, _, hpos_i, hin_i, _⟩ := hp_r i
        rw [bssCfg_workTapeSymbols, hin_i _ hLp hpR, hpos_i, add_sub_cancel_left,
          bssSentSignToOptBool_sentinel]; rfl
      have ht_succ : tm_p.runFrom (tm_p.initCfg q) (r + 1) =
          (tm_p.tr qp tcfg.inputSymbol tcfg.workTapeSymbols).apply tcfg := by
        rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hq_r]
      set act := tm_p.tr qp tcfg.inputSymbol tcfg.workTapeSymbols
      have hclamp : bcfg.workTapePos bssTapeQuery +
        (bssClampTapeMove (cellSign (bcfg.workTapeSymbols bssTapeQuery))
          act.inputTape : ℤ) = ((moveInputPos tcfg.inputPos act.inputTape).val : ℤ) := by
        rw [val_moveInputPos_eq_moveInputPosNat, hqP_r, bssCfg_workTapeSymbols, hqT_r, hqP_r]
        have hlt2 := tcfg.inputPos.isLt
        cases act.inputTape with
        | zero => simp [moveInputPosNat]; omega
        | neg =>
          simp only [bssClampTapeMove_neg, moveInputPosNat]
          by_cases h0 : tcfg.inputPos.val = 0
          · have hneg_q : cellSign (cfg.workTapes bssTapeQuery 0) = .neg := by
              rw [hqW.1, cellSign_some_neg_one]
            simp [h0, hneg_q]
          · have hne : cellSign (cfg.workTapes bssTapeQuery (tcfg.inputPos.val : ℤ)) ≠ .neg := by
              by_cases hgt : tcfg.inputPos.val = q.length + 1
              · rw [hgt, hqW.2.2 _ (Or.inr (by omega)), cellSign_none]; decide
              · have hlt : tcfg.inputPos.val - 1 < q.length := by omega
                rw [show (tcfg.inputPos.val : ℤ) = 0 + 1 + ((tcfg.inputPos.val - 1 : ℕ) : ℤ) by
                  omega, hqW.2.1 _ hlt]
                cases q[tcfg.inputPos.val - 1] <;> simp
            simp only [hne, ↓reduceIte, SignType.coe_neg_one, SignType.neg_eq_neg_one]; omega
        | pos =>
          simp only [bssClampTapeMove_pos, moveInputPosNat]
          by_cases hgt : tcfg.inputPos.val = q.length + 1
          · have hbl : cellSign (cfg.workTapes bssTapeQuery ((q.length : ℤ) + 1)) = .blank := by
              rw [hqW.2.2 _ (Or.inr (by omega)), cellSign_none]
            simp [hgt, hbl]
          · have hne : cellSign (cfg.workTapes bssTapeQuery (tcfg.inputPos.val : ℤ)) ≠ .blank := by
              by_cases h0 : tcfg.inputPos.val = 0
              · rw [h0, Nat.cast_zero, hqW.1, cellSign_some_neg_one]; decide
              · have hlt : tcfg.inputPos.val - 1 < q.length := by omega
                rw [show (tcfg.inputPos.val : ℤ) = 0 + 1 + ((tcfg.inputPos.val - 1 : ℕ) : ℤ) by
                  omega, hqW.2.1 _ hlt]
                cases q[tcfg.inputPos.val - 1] <;> simp
            simp only [hne, ↓reduceIte, SignType.coe_one, SignType.pos_eq_one]; omega
      set b1 := (posSLPBSSMachine tm tm_c tm_p).step bcfg
      have hneg_sym : bcfg.workTapeSymbols bssTapeNegOne = some (-1) := hneg_b
      have hstep1 :
          b1.state = (match act.state with
            | none => some (.parseHalt next)
            | some qp' => some (.runParse next qp')) ∧
          b1.workTapes bssTapeQuery = cfg.workTapes bssTapeQuery ∧
          b1.workTapePos bssTapeQuery = ((act.apply tcfg).inputPos.val : ℤ) ∧
          HoldsWord (b1.workTapes bssTapeCode) hcodeOff (act.apply tcfg).output ∧
          b1.workTapePos bssTapeCode = hcodeOff + 1 + (act.apply tcfg).output.length ∧
          (∀ i : Fin k_p, ∃ L R : ℤ,
            L ≤ b1.workTapePos (bssTapePrs i) + 1 ∧ b1.workTapePos (bssTapePrs i) ≤ R + 1 ∧
            (∀ z : ℤ, b1.workTapes (bssTapePrs i) z ≠ none ↔ L ≤ z ∧ z ≤ R) ∧
            R - L ≤ 2 * r ∧
            b1.workTapePos (bssTapePrs i) = pOff i + (act.apply tcfg).workTapePos i ∧
            (∀ z : ℤ, L ≤ z → z ≤ R →
              b1.workTapes (bssTapePrs i) z =
                some (((act.apply tcfg).workTapes i (z - pOff i)).elim (-1 : ℝ) bssBoolToReal)) ∧
            (∀ z : ℤ, z < L ∨ R < z → (act.apply tcfg).workTapes i (z - pOff i) = none)) ∧
          b1.inputPos = cfg.inputPos ∧ b1.output = cfg.output ∧
          (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeQuery → idx ≠ bssTapeCode →
            idx.val < 8 + k + k_c →
            b1.workTapes idx = cfg.workTapes idx ∧ b1.workTapePos idx = cfg.workTapePos idx) := by
        have hb1_eq := (posSLPBSSMachine tm tm_c tm_p).step_of_state_some hs_r
        change b1 = _ at hb1_eq
        simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
          posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState] at hb1_eq
        simp only [hnoBlank, Bool.false_eq_true, ↓reduceIte, hqSign, hpSign] at hb1_eq
        rw [show tm_p.tr qp tcfg.inputSymbol tcfg.workTapeSymbols = act from rfl] at hb1_eq
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨fun idx ↦ by
          split_ifs
          · simp
          · cases act.output with | none => simp | some b => rw [eval_bssBoolToWriteOp]
          · exact (eval_bssOptBoolToSentinelOp hneg_sym _ _).1
          · simp, by simp⟩ hn] at hb1_eq
        rw [hb1_eq]
        refine ⟨by rw [Action.apply_state]; cases act.state <;> rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Action.apply_workTapes, hqT_r]
        · simpa [Action.apply_workTapePos, Action.apply_inputPos] using hclamp
        · have hne : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
            intro h; cases congrArg Fin.val h
          simp only [Action.apply_workTapes, hne, ↓reduceIte]
          rcases ho : act.output with _ | b
          · simpa [Action.apply_output, ho] using hcw_r
          · simp only [Action.apply_output, ho, Option.toList_some, eval_bssBoolToWriteOp, hcp_r]
            simpa [add_assoc] using holdsWord_append hcw_r b
        · have hne : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
            intro h; cases congrArg Fin.val h
          simp only [Action.apply_workTapePos, hne, ↓reduceIte, hcp_r]
          rcases ho : act.output with _ | b <;> simp [Action.apply_output, ho]; omega
        · intro i
          obtain ⟨L, R, ⟨hLp, hpR, hsupp⟩, hRL, hpos_i, hin_i, hout_i⟩ := hp_r i
          have hneQ : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeQuery := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hneC : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeCode := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hge : 8 + k + k_c ≤ (bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i).val := by
            simp
          have hj : (⟨(bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i).val - (8 + k + k_c),
              by simp [i.isLt]⟩ : Fin k_p) = i :=
            Fin.ext (by simp)
          have hpos_new : bcfg.workTapePos (bssTapePrs i) + ((act.workTapes i).2 : ℤ) =
              pOff i + (act.apply tcfg).workTapePos i := by
            simp only [Action.apply_workTapePos, hpos_i]; ring
          have hm1 : -1 ≤ ((act.workTapes i).2 : ℤ) ∧ ((act.workTapes i).2 : ℤ) ≤ 1 := by
            cases (act.workTapes i).2 <;> decide
          have hne_bl : cellSign (bcfg.workTapeSymbols (bssTapePrs i)) ≠ .blank := by
            rw [bssCfg_workTapeSymbols, ne_eq, bssCellSign_eq_blank_iff]
            exact (hsupp _).mpr ⟨hLp, hpR⟩
          refine ⟨L, R, ?_, ?_, ?_, hRL, ?_, ?_, ?_⟩
          · simp only [Action.apply_workTapePos, hneQ, hneC, hge, ↓reduceIte, ↓reduceDIte, hj]
            omega
          · simp only [Action.apply_workTapePos, hneQ, hneC, hge, ↓reduceIte, ↓reduceDIte, hj]
            omega
          · intro z
            simp only [Action.apply_workTapes, hneQ, hneC, hge, ↓reduceIte, ↓reduceDIte, hj,
              (eval_bssOptBoolToSentinelOp hneg_sym _ _).2]
            rcases (act.workTapes i).1 with _ | o
            · simp [hne_bl, hsupp z]
            · by_cases hz : z = bcfg.workTapePos (bssTapePrs i)
              · subst hz; simp [hLp, hpR]
              · simp [hz, hsupp z]
          · simp only [Action.apply_workTapePos, hneQ, hneC, hge, ↓reduceIte, ↓reduceDIte, hj,
              hpos_new]
          · intro z hLz hzR
            simp only [hneQ, hneC, hge, ↓reduceIte, ↓reduceDIte, hj,
              (eval_bssOptBoolToSentinelOp hneg_sym _ _).2, Action.apply_workTapes_eq_ite]
            rcases (act.workTapes i).1 with _ | o
            · simp [hne_bl, hin_i z hLz hzR]
            · by_cases hz : z = bcfg.workTapePos (bssTapePrs i)
              · subst hz
                have hz' : bcfg.workTapePos (bssTapePrs i) - pOff i = tcfg.workTapePos i := by omega
                simp [hz']
              · have hz' : z - pOff i ≠ tcfg.workTapePos i := by omega
                simp [hz, hz', hin_i z hLz hzR]
          · intro z hz
            simp only [Action.apply_workTapes_eq_ite]
            have hz' : z - pOff i ≠ tcfg.workTapePos i := by omega
            simp only [hz', ↓reduceIte]; exact hout_i z hz
        · simp [Action.apply_inputPos, hinp_r]
        · simp [Action.apply_output, hout_r]
        · intro idx hneQ hneC hlt
          have hnotge : ¬ 8 + k + k_c ≤ idx.val := by omega
          simp only [Action.apply_workTapes, Action.apply_workTapePos, hneQ, hneC, hnotge,
            ↓reduceIte, ↓reduceDIte, evalBSSWriteOp_keep, SignType.coe_zero, add_zero]
          exact hother_r idx hneQ hneC hlt
      obtain ⟨hs1, hqT1, hqP1, hcw1, hcp1, hp1, hinp1, hout1, hother1⟩ := hstep1
      rw [← ht_succ] at hqP1 hcw1 hcp1 hp1
      have hneg_b1 : b1.workTapes bssTapeNegOne (b1.workTapePos bssTapeNegOne) = some (-1) := by
        have ho := hother1 bssTapeNegOne (by intro h; cases congrArg Fin.val h)
          (by intro h; cases congrArg Fin.val h) (by simp)
        rw [ho.1, ho.2]; exact hneg
      have hb1_it : (posSLPBSSMachine tm tm_c tm_p).step^[d + 1] cfg = b1 := by
        rw [Function.iterate_succ_apply']
      rcases ha_st : act.state with _ | qp'
      · rw [ha_st] at hs1
        set b2 := (posSLPBSSMachine tm tm_c tm_p).step b1
        have hb2_eq : b2 = { b1 with
            state := some (.codeRewind next)
            workTapes := fun idx ↦
              if 8 + k + k_c ≤ idx.val then
                if cellSign (b1.workTapeSymbols idx) = .blank then
                  Function.update (b1.workTapes idx) (b1.workTapePos idx) (some (-1))
                else b1.workTapes idx
              else b1.workTapes idx } := by
          change (posSLPBSSMachine tm tm_c tm_p).step b1 = _
          rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hs1]
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
          have hw_ok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
              (evalBSSWriteOp b1.inputSymbol b1.workTapeSymbols
                (if 8 + k + k_c ≤ idx.val then
                  if cellSign (b1.workTapeSymbols idx) = .blank then
                    (.copyWork bssTapeNegOne, (0 : SignType))
                  else (.keep, (0 : SignType)) else (.keep, (0 : SignType))).1).2 = true) ∧
              (evalBSSWriteOp b1.inputSymbol b1.workTapeSymbols .keep).2 = true :=
            ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
          simp only [hw_ok, implies_true, and_self, ↓reduceIte]
          apply posSLPBSSCfg_ext
          · rfl
          · simp [moveInputPos_zero]
          · intro idx z
            by_cases hge : 8 + k + k_c ≤ idx.val
            · by_cases hbl : cellSign (b1.workTapeSymbols idx) = .blank
              · simp only [Action.apply_workTapes, hge, hbl, ↓reduceIte, evalBSSWriteOp_copyWork]
                simp [bssCfg_workTapeSymbols, hneg_b1]
              · simp [hge, hbl]
            · simp [hge]
          · intro idx
            by_cases hge : 8 + k + k_c ≤ idx.val
            · by_cases hbl : cellSign (b1.workTapeSymbols idx) = .blank <;> simp [hge, hbl]
            · simp [hge]
          · simp
        have hp2 := posSLPBSS_markBlankPrs_expand (tm_p.runFrom (tm_p.initCfg q) (r + 1)) b1 b2
          (by rw [hb2_eq]) hp1
        have hb2_it : (posSLPBSSMachine tm tm_c tm_p).step^[d + 2] cfg = b2 := by
          rw [show d + 2 = (d + 1) + 1 by omega, Function.iterate_succ_apply', hb1_it]
        have hnotQ : ¬ 8 + k + k_c ≤ (bssTapeQuery (k := k) (k_c := k_c) (k_p := k_p)).val := by
          simp; omega
        have hnotC : ¬ 8 + k + k_c ≤ (bssTapeCode (k := k) (k_c := k_c) (k_p := k_p)).val := by
          simp; omega
        refine ⟨d + 2, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hb2_it, ht_succ, Action.apply_state, ha_st, hb2_eq]
        · rw [hb2_it, hb2_eq]; dsimp only; rw [ite_eq_right hnotQ]; exact hqT1
        · rw [hb2_it, hb2_eq]; exact hqP1
        · rw [hb2_it, hb2_eq]; dsimp only; rw [ite_eq_right hnotC]; exact hcw1
        · rw [hb2_it, hb2_eq]; exact hcp1
        · rw [hb2_it]; exact hp2
        · rw [hb2_it, hb2_eq]; exact hinp1
        · rw [hb2_it, hb2_eq]; exact hout1
        · intro idx hneQ hneC hlt
          rw [hb2_it, hb2_eq]
          have hnotge : ¬ 8 + k + k_c ≤ idx.val := by omega
          simpa [hnotge] using hother1 idx hneQ hneC hlt
      · rw [ha_st] at hs1
        by_cases hab : bssAnyBlankPrs (k := k) (k_c := k_c) (k_p := k_p)
            (fun idx ↦ cellSign (b1.workTapeSymbols idx)) = true
        · set b2 := (posSLPBSSMachine tm tm_c tm_p).step b1
          have hb2_eq : b2 = { b1 with
              state := some (.runParse next qp')
              workTapes := fun idx ↦
                if 8 + k + k_c ≤ idx.val then
                  if cellSign (b1.workTapeSymbols idx) = .blank then
                    Function.update (b1.workTapes idx) (b1.workTapePos idx) (some (-1))
                  else b1.workTapes idx
                else b1.workTapes idx } := by
            change (posSLPBSSMachine tm tm_c tm_p).step b1 = _
            rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hs1]
            simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
              posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
            simp only [hab, ↓reduceIte]
            have hw_ok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
                (evalBSSWriteOp b1.inputSymbol b1.workTapeSymbols
                  (if 8 + k + k_c ≤ idx.val then
                    if cellSign (b1.workTapeSymbols idx) = .blank then
                    (.copyWork bssTapeNegOne, (0 : SignType))
                    else (.keep, (0 : SignType)) else (.keep, (0 : SignType))).1).2 = true) ∧
                (evalBSSWriteOp b1.inputSymbol b1.workTapeSymbols .keep).2 = true :=
              ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
            simp only [hw_ok, implies_true, and_self, ↓reduceIte]
            apply posSLPBSSCfg_ext
            · rfl
            · simp [moveInputPos_zero]
            · intro idx z
              by_cases hge : 8 + k + k_c ≤ idx.val
              · by_cases hbl : cellSign (b1.workTapeSymbols idx) = .blank
                · simp only [Action.apply_workTapes, hge, hbl, ↓reduceIte, evalBSSWriteOp_copyWork]
                  simp [bssCfg_workTapeSymbols, hneg_b1]
                · simp [hge, hbl]
              · simp [hge]
            · intro idx
              by_cases hge : 8 + k + k_c ≤ idx.val
              · by_cases hbl : cellSign (b1.workTapeSymbols idx) = .blank <;> simp [hge, hbl]
              · simp [hge]
            · simp
          have hp2 := posSLPBSS_markBlankPrs_expand (tm_p.runFrom (tm_p.initCfg q) (r + 1)) b1 b2
            (by rw [hb2_eq]) hp1
          have hb2_it : (posSLPBSSMachine tm tm_c tm_p).step^[d + 2] cfg = b2 := by
            rw [show d + 2 = (d + 1) + 1 by omega, Function.iterate_succ_apply', hb1_it]
          have hnotQ : ¬ 8 + k + k_c ≤ (bssTapeQuery (k := k) (k_c := k_c) (k_p := k_p)).val := by
            simp; omega
          have hnotC : ¬ 8 + k + k_c ≤ (bssTapeCode (k := k) (k_c := k_c) (k_p := k_p)).val := by
            simp; omega
          refine ⟨d + 2, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hb2_it, ht_succ, Action.apply_state, ha_st, hb2_eq]
          · rw [hb2_it, hb2_eq]; dsimp only; rw [ite_eq_right hnotQ]; exact hqT1
          · rw [hb2_it, hb2_eq]; exact hqP1
          · rw [hb2_it, hb2_eq]; dsimp only; rw [ite_eq_right hnotC]; exact hcw1
          · rw [hb2_it, hb2_eq]; exact hcp1
          · rw [hb2_it]; exact hp2
          · rw [hb2_it, hb2_eq]; exact hinp1
          · rw [hb2_it, hb2_eq]; exact hout1
          · intro idx hneQ hneC hlt
            rw [hb2_it, hb2_eq]
            have hnotge : ¬ 8 + k + k_c ≤ idx.val := by omega
            simpa [hnotge] using hother1 idx hneQ hneC hlt
        · have hall_nb : ∀ j : Fin k_p, cellSign (b1.workTapeSymbols (bssTapePrs j)) ≠ .blank := by
            have hf : bssAnyBlankPrs (k := k) (k_c := k_c) (k_p := k_p)
                (fun idx ↦ cellSign (b1.workTapeSymbols idx)) = false :=
              Bool.eq_false_iff.mpr hab
            rw [bssAnyBlankPrs_eq] at hf
            rw [List.any_eq_false] at hf
            intro j
            have := hf j (List.mem_finRange j)
            simpa using this
          refine ⟨d + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hb1_it, ht_succ, Action.apply_state, ha_st, hs1]
          · rw [hb1_it]; exact hqT1
          · rw [hb1_it]; exact hqP1
          · rw [hb1_it]; exact hcw1
          · rw [hb1_it]; exact hcp1
          · rw [hb1_it]
            intro i
            obtain ⟨L, R, hLp1, hpR1, hsupp, hRL, hpos_i, hin_i, hout_i⟩ := hp1 i
            have hne : b1.workTapes (bssTapePrs i) (b1.workTapePos (bssTapePrs i)) ≠ none :=
              mt (bssCellSign_eq_blank_iff _).mpr (hall_nb i)
            have hin_pos := (hsupp _).mp hne
            exact ⟨L, R, ⟨hin_pos.1, hin_pos.2, hsupp⟩, by omega, hpos_i, hin_i, hout_i⟩
          · rw [hb1_it]; exact hinp1
          · rw [hb1_it]; exact hout1
          · intro idx hneQ hneC hlt; rw [hb1_it]; exact hother1 idx hneQ hneC hlt
  obtain ⟨d, hd_le, hs, hqT, hqP, hcw, hcp, hp, hinp, hout_c, hother⟩ := hsim u le_rfl
  rw [hu_halt] at hs
  rw [hu_out] at hcw hcp
  have hqP_bd : 0 ≤ ((tm_p.runFrom (tm_p.initCfg q) u).inputPos.val : ℤ) ∧
      ((tm_p.runFrom (tm_p.initCfg q) u).inputPos.val : ℤ) ≤ q.length + 1 := by
    have := (tm_p.runFrom (tm_p.initCfg q) u).inputPos.isLt; omega
  exact ⟨d, by omega, (posSLPBSSMachine tm tm_c tm_p).step^[d] cfg, rfl, hs, hqT,
    by rw [hqP]; exact hqP_bd.1, by rw [hqP]; exact hqP_bd.2, hcw, hcp,
    fun i ↦ let ⟨L, R, hs, hRL, _, _, _⟩ := hp i; ⟨L, R, hs, by omega⟩, hinp, hout_c, hother⟩

/-! ### Phase 3: Bytecode execution (`codeRewind` + `execB0`/`execB1`/`execB2`) -/

/-- Phase 3: `posSLPBSSMachine` rewinds the bytecode tape and executes all 3-bit instructions,
reproducing `execCode` on `bssTapeVal`, `bssTapeRegA`, and `bssTapeRegB`. -/
theorem posSLPBSS_execBytecode_phase {x : List ℝ} (next : Fin m) (code : List Bool) (hcodeOff : ℤ)
    (hdvd : 3 ∣ code.length)
    (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x)
    (hq : cfg.state = some (.codeRewind next))
    (hcW : HoldsWord (cfg.workTapes bssTapeCode) hcodeOff code)
    (hcP : cfg.workTapePos bssTapeCode = hcodeOff + 1 + code.length)
    (hok_code : (execCode code ⟨cfg.workTapes bssTapeVal, cfg.workTapePos bssTapeVal, some 0,
      some 0⟩).2 =
      true) :
    let res := (execCode code ⟨cfg.workTapes bssTapeVal, cfg.workTapePos bssTapeVal, some 0,
      some 0⟩).1
    ∃ c' : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x,
      (posSLPBSSMachine tm tm_c tm_p).step^[2 * code.length + 3] cfg = c' ∧
      c'.state = some (.ansSeekR next) ∧
      c'.workTapes bssTapeCode = cfg.workTapes bssTapeCode ∧
      c'.workTapePos bssTapeCode = hcodeOff + 1 + code.length ∧
      c'.workTapes bssTapeVal = res.tape ∧ c'.workTapePos bssTapeVal = res.head ∧
      c'.workTapes bssTapeRegA (c'.workTapePos bssTapeRegA) = res.regA ∧
      c'.inputPos = cfg.inputPos ∧ c'.output = cfg.output ∧
      (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeCode → idx ≠ bssTapeVal →
        idx ≠ bssTapeRegA → idx ≠ bssTapeRegB →
        c'.workTapes idx = cfg.workTapes idx ∧ c'.workTapePos idx = cfg.workTapePos idx) := by
  -- Step 1: rewind `bssTapeCode` from `hcodeOff + 1 + code.length` to `hcodeOff` (`code.length + 1`
  -- steps)
  have hrew : (posSLPBSSMachine tm tm_c tm_p).step^[code.length + 1] cfg =
      { cfg with
        state := some (.codeRewind next),
        workTapePos := Function.update cfg.workTapePos bssTapeCode hcodeOff } :=
    walk_rewind_word (posSLPBSSMachine tm tm_c tm_p) (.codeRewind next) bssTapeCode
      (fun c hc hne ↦ by
        rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
        simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
          posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
        have hne_s : cellSign (c.workTapeSymbols bssTapeCode) ≠ .neg := hne
        simp only [hne_s, ↓reduceIte]
        have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
            (if idx = bssTapeCode then (.keep, (-1 : SignType))
              else (.keep, (0 : SignType))).1).2 = true) ∧
            (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
          ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
        simp only [hok, implies_true, and_self, ↓reduceIte]
        apply posSLPBSSCfg_ext
        · rfl
        · simp [moveInputPos_zero]
        · intro i z; by_cases hi : i = bssTapeCode <;> simp [hi]
        · intro i; by_cases hi : i = bssTapeCode
          · subst hi; simp; ring
          · simp [hi]
        · simp)
      hq hcW hcP
  -- Step 2: step off sentinel `-1` onto `hcodeOff + 1`, zeroing `bssTapeRegA` and `bssTapeRegB`
  set c1 : PosSLPBSSCfg x := { cfg with
    state := some (.codeRewind next),
    workTapePos := Function.update cfg.workTapePos bssTapeCode hcodeOff }
  set c2 := (posSLPBSSMachine tm tm_c tm_p).step c1
  have hc2_eq : c2 = { cfg with
      state := some (.execB0 next)
      workTapes := Function.update
        (Function.update cfg.workTapes bssTapeRegA
          (Function.update (cfg.workTapes bssTapeRegA) (cfg.workTapePos bssTapeRegA) (some 0)))
        bssTapeRegB
          (Function.update (cfg.workTapes bssTapeRegB) (cfg.workTapePos bssTapeRegB) (some 0))
      workTapePos := Function.update cfg.workTapePos bssTapeCode (hcodeOff + 1) } := by
    change (posSLPBSSMachine tm tm_c tm_p).step c1 = _
    rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some (q := .codeRewind next) rfl]
    simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
      posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
    have hneg : cellSign (c1.workTapeSymbols bssTapeCode) = .neg := by
      simp [c1, bssCfg_workTapeSymbols, hcW.1]
    simp only [hneg, ↓reduceIte]
    have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
      (evalBSSWriteOp c1.inputSymbol c1.workTapeSymbols
        (if idx = bssTapeCode then (.keep, (1 : SignType))
         else if idx = bssTapeRegA then (.zero, (0 : SignType))
         else if idx = bssTapeRegB then (.zero, (0 : SignType))
          else (.keep, (0 : SignType))).1).2 = true) ∧
        (evalBSSWriteOp c1.inputSymbol c1.workTapeSymbols .keep).2 = true :=
      ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
    simp only [hok, implies_true, and_self, ↓reduceIte]
    apply posSLPBSSCfg_ext
    · rfl
    · simp [c1, moveInputPos_zero]
    · intro i z
      by_cases hC : i = bssTapeCode
      · subst hC
        have h1 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
          intro h; cases congrArg Fin.val h
        have h2 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
          intro h; cases congrArg Fin.val h
        simp [c1, h1, h2]
      · by_cases hA : i = bssTapeRegA
        · subst hA
          have h2 : (bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
            intro h; cases congrArg Fin.val h
          simp [c1, hC, h2]
        · by_cases hB : i = bssTapeRegB
          · subst hB; simp [c1, hC, hA]
          · simp [c1, hC, hA, hB]
    · intro i
      by_cases hC : i = bssTapeCode
      · subst hC; simp [c1]
      · by_cases hA : i = bssTapeRegA
        · subst hA; simp [c1, hC]
        · by_cases hB : i = bssTapeRegB
          · subst hB; simp [c1, hC, hA]
          · simp [c1, hC, hA, hB]
    · simp [c1]
  -- Step 3: induction on `n` where `c₂.length = 3 * n`
  have hloop : ∀ (n : ℕ) (c₁ c₂ : List Bool) (b : PosSLPBSSCfg x),
      code = c₁ ++ c₂ → c₂.length = 3 * n →
      b.state = some (.execB0 next) →
      b.workTapes bssTapeCode = cfg.workTapes bssTapeCode →
      b.workTapePos bssTapeCode = hcodeOff + 1 + c₁.length →
      let vs : ValState := ⟨b.workTapes bssTapeVal, b.workTapePos bssTapeVal,
        b.workTapes bssTapeRegA (b.workTapePos bssTapeRegA),
          b.workTapes bssTapeRegB (b.workTapePos bssTapeRegB)⟩
      (execCode c₂ vs).2 = true →
      ∃ c' : PosSLPBSSCfg x,
        (posSLPBSSMachine tm tm_c tm_p).step^[3 * n + 1] b = c' ∧
        c'.state = some (.ansSeekR next) ∧
        c'.workTapes bssTapeCode = cfg.workTapes bssTapeCode ∧
        c'.workTapePos bssTapeCode = hcodeOff + 1 + code.length ∧
        c'.workTapes bssTapeVal = (execCode c₂ vs).1.tape ∧
        c'.workTapePos bssTapeVal = (execCode c₂ vs).1.head ∧
        c'.workTapes bssTapeRegA (c'.workTapePos bssTapeRegA) = (execCode c₂ vs).1.regA ∧
        c'.inputPos = b.inputPos ∧ c'.output = b.output ∧
        (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeCode → idx ≠ bssTapeVal →
          idx ≠ bssTapeRegA → idx ≠ bssTapeRegB →
          c'.workTapes idx = b.workTapes idx ∧ c'.workTapePos idx = b.workTapePos idx) := by
    intro n
    induction n with
    | zero =>
      intro c₁ c₂ b hsplit hlen hst hT hP vs hok
      have hc2_nil : c₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hc2_nil
      have hcl : c₁.length = code.length := by rw [hsplit]; simp
      have hbl : cellSign (b.workTapeSymbols bssTapeCode) = .blank := by
        rw [bssCfg_workTapeSymbols, hT, hP, hcl, hcW.2.2 _ (Or.inr (by omega)), cellSign_none]
      refine ⟨{ b with state := some (.ansSeekR next) }, ?_, rfl, hT, by rw [hP, hcl],
        by simp [vs], by simp [vs], by simp [vs], rfl, rfl, fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
      rw [Nat.mul_zero, Nat.zero_add, Function.iterate_one,
        (posSLPBSSMachine tm tm_c tm_p).step_of_state_some hst]
      simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
        posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
      simp only [hbl, ↓reduceIte]
      have hw : (∀ _ : Fin (posSLPBSSNumTapes k k_c k_p),
        (evalBSSWriteOp b.inputSymbol b.workTapeSymbols
          .keep).2 = true) ∧ (evalBSSWriteOp b.inputSymbol b.workTapeSymbols .keep).2 = true :=
        ⟨fun _ ↦ by simp, by simp⟩
      simp only [hw, implies_true, and_self, ↓reduceIte]
      refine posSLPBSSCfg_ext rfl (by simp [moveInputPos_zero]) (fun _ _ ↦ by simp)
        (fun _ ↦ by simp) (by simp)
    | succ n ih =>
      intro c₁ c₂ b hsplit hlen hst hT hP vs hok
      rcases c₂ with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · simp at hlen; omega
      · simp only [List.length_cons] at hlen
        have hread (off : ℕ) (bit : Bool) (hbit : code[c₁.length + off]? = some bit) :
            b.workTapes bssTapeCode (hcodeOff + 1 + (c₁.length + off : ℕ)) =
              some (bssBoolToReal bit) := by
          have hlt : c₁.length + off < code.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hbit; cases hbit
          rw [List.getElem?_eq_getElem hlt] at hbit
          have heq : code[c₁.length + off] = bit := Option.some.inj hbit
          rw [hT, hcW.2.1 _ hlt, heq]
        have hb0_get : code[c₁.length + 0]? = some b0 := by
          rw [hsplit, Nat.add_zero, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hb1_get : code[c₁.length + 1]? = some b1 := by
          rw [hsplit, List.getElem?_append_right (by omega),
            show c₁.length + 1 - c₁.length = 1 by omega]; rfl
        have hb2_get : code[c₁.length + 2]? = some b2 := by
          rw [hsplit, List.getElem?_append_right (by omega),
            show c₁.length + 2 - c₁.length = 2 by omega]; rfl
        have hcs_b2r (bit : Bool) : cellSign (some (bssBoolToReal bit)) ≠ .blank ∧
            decide (cellSign (some (bssBoolToReal bit)) = .pos) = bit := by
          cases bit <;> simp
        -- Step B0: `execB0 → execB1`
        set s1 := (posSLPBSSMachine tm tm_c tm_p).step b
        have hs1_eq : s1 = { b with
            state := some (.execB1 next b0),
            workTapePos := Function.update b.workTapePos bssTapeCode (hcodeOff + 1 + c₁.length +
              1) } := by
          change (posSLPBSSMachine tm tm_c tm_p).step b = _
          rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hst]
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
          have hcell : b.workTapeSymbols bssTapeCode = some (bssBoolToReal b0) := by
            rw [bssCfg_workTapeSymbols, hP]
            simpa using hread 0 b0 hb0_get
          have hcs0 : cellSign (b.workTapeSymbols bssTapeCode) =
              cellSign (some (bssBoolToReal b0)) :=
            congrArg cellSign hcell
          simp only [hcs0, (hcs_b2r b0).1, (hcs_b2r b0).2, ↓reduceIte]
          have hw : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
            (evalBSSWriteOp b.inputSymbol b.workTapeSymbols
              (if idx = bssTapeCode then (.keep, (1 : SignType))
                else (.keep, (0 : SignType))).1).2 = true) ∧
              (evalBSSWriteOp b.inputSymbol b.workTapeSymbols .keep).2 = true :=
            ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
          simp only [hw, implies_true, and_self, ↓reduceIte]
          apply posSLPBSSCfg_ext
          · rfl
          · simp [moveInputPos_zero]
          · intro i z; by_cases hi : i = bssTapeCode <;> simp [hi]
          · intro i; by_cases hi : i = bssTapeCode
            · subst hi; simp [hP]
            · simp [hi]
          · simp
        -- Step B1: `execB1 → execB2`
        set s2 := (posSLPBSSMachine tm tm_c tm_p).step s1
        have hs2_eq : s2 = { b with
            state := some (.execB2 next b0 b1),
            workTapePos := Function.update b.workTapePos bssTapeCode (hcodeOff + 1 + c₁.length +
              2) } := by
          change (posSLPBSSMachine tm tm_c tm_p).step s1 = _
          rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some (by rw [hs1_eq])]
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
          have hcell : s1.workTapeSymbols bssTapeCode = some (bssBoolToReal b1) := by
            rw [bssCfg_workTapeSymbols, hs1_eq]
            simpa [add_assoc] using hread 1 b1 hb1_get
          have hcs1 : cellSign (s1.workTapeSymbols bssTapeCode) =
              cellSign (some (bssBoolToReal b1)) := congrArg cellSign hcell
          simp only [hcs1, (hcs_b2r b1).2]
          have hw : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
            (evalBSSWriteOp s1.inputSymbol s1.workTapeSymbols
              (if idx = bssTapeCode then (.keep, (1 : SignType))
                else (.keep, (0 : SignType))).1).2 = true) ∧
              (evalBSSWriteOp s1.inputSymbol s1.workTapeSymbols .keep).2 = true :=
            ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
          simp only [hw, implies_true, and_self, ↓reduceIte]
          apply posSLPBSSCfg_ext
          · rfl
          · simp [hs1_eq, moveInputPos_zero]
          · intro i z; by_cases hi : i = bssTapeCode <;> simp [hs1_eq, hi]
          · intro i; by_cases hi : i = bssTapeCode
            · subst hi; simp [hs1_eq]; ring
            · simp [hs1_eq, hi]
          · simp [hs1_eq]
        -- Step B2: `execB2 → execB0`, performing `execOp b0 b1 b2`
        rw [execCode_cons3] at hok
        dsimp only at hok
        have hop_ok : (execOp b0 b1 b2 vs).2 = true := by
          by_contra hf
          have hfalse : (execOp b0 b1 b2 vs).2 = false := Bool.eq_false_iff.mpr hf
          simp [hfalse] at hok
        have hrest_ok : (execCode rest (execOp b0 b1 b2 vs).1).2 = true := by
          simpa [hop_ok] using hok
        set s3 := (posSLPBSSMachine tm tm_c tm_p).step s2
        have hs3 :
            s3.state = some (.execB0 next) ∧
            s3.workTapes bssTapeCode = cfg.workTapes bssTapeCode ∧
            s3.workTapePos bssTapeCode = hcodeOff + 1 + (c₁ ++ [b0, b1, b2]).length ∧
            s3.workTapes bssTapeVal = (execOp b0 b1 b2 vs).1.tape ∧
            s3.workTapePos bssTapeVal = (execOp b0 b1 b2 vs).1.head ∧
            s3.workTapes bssTapeRegA (s3.workTapePos bssTapeRegA) = (execOp b0 b1 b2 vs).1.regA ∧
            s3.workTapes bssTapeRegB (s3.workTapePos bssTapeRegB) = (execOp b0 b1 b2 vs).1.regB ∧
            s3.inputPos = b.inputPos ∧ s3.output = b.output ∧
            (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeCode → idx ≠ bssTapeVal →
              idx ≠ bssTapeRegA → idx ≠ bssTapeRegB →
              s3.workTapes idx = b.workTapes idx ∧ s3.workTapePos idx = b.workTapePos idx) := by
          have hcell : s2.workTapeSymbols bssTapeCode = some (bssBoolToReal b2) := by
            rw [bssCfg_workTapeSymbols, hs2_eq]
            simpa [add_assoc] using hread 2 b2 hb2_get
          have hs2_A : s2.workTapeSymbols bssTapeRegA = vs.regA := by
            rw [bssCfg_workTapeSymbols, hs2_eq]; simp [Fin.ext_iff, vs]
          have hs2_B : s2.workTapeSymbols bssTapeRegB = vs.regB := by
            rw [bssCfg_workTapeSymbols, hs2_eq]; simp [Fin.ext_iff, vs]
          have hs2_V : s2.workTapeSymbols bssTapeVal = vs.tape vs.head := by
            rw [bssCfg_workTapeSymbols, hs2_eq]; simp [Fin.ext_iff, vs]
          have hs2_Vt : s2.workTapes bssTapeVal = vs.tape := by rw [hs2_eq]
          have hs2_Vp : s2.workTapePos bssTapeVal = vs.head := by
            rw [hs2_eq]; simp [Fin.ext_iff, vs]
          have hs2_Ap : s2.workTapePos bssTapeRegA = b.workTapePos bssTapeRegA := by
            rw [hs2_eq]; simp [Fin.ext_iff]
          have hs2_Bp : s2.workTapePos bssTapeRegB = b.workTapePos bssTapeRegB := by
            rw [hs2_eq]; simp [Fin.ext_iff]
          have hStepS2 := (posSLPBSSMachine tm tm_c tm_p).step_of_state_some (cfg := s2)
            (q := .execB2 next b0 b1) (by rw [hs2_eq])
          change s3 = _ at hStepS2
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState] at hStepS2
          have hcs2 : cellSign (s2.workTapeSymbols bssTapeCode) =
              cellSign (some (bssBoolToReal b2)) := congrArg cellSign hcell
          simp only [hcs2, (hcs_b2r b2).2] at hStepS2
          have hAB_some : b0 = true → (b1 = false ∧ b2 = true ∨ b1 = true) →
              ∃ ra rb, vs.regA = some ra ∧ vs.regB = some rb := by
            intro hb0 h12
            subst hb0
            rcases h12 with ⟨rfl, rfl⟩ | rfl
            · rw [execOp_tft] at hop_ok
              rcases hA : vs.regA with _ | ra <;> rcases hB : vs.regB with _ | rb <;>
                simp_all
            · cases b2
              · rw [execOp_ttf] at hop_ok
                rcases hA : vs.regA with _ | ra <;> rcases hB : vs.regB with _ | rb <;>
                  simp_all
              · rw [execOp_ttt] at hop_ok
                rcases hA : vs.regA with _ | ra <;> rcases hB : vs.regB with _ | rb <;>
                  simp_all
          have hne_CV : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeVal := by
            intro h; cases congrArg Fin.val h
          have hne_CA : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
            intro h; cases congrArg Fin.val h
          have hne_CB : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
            intro h; cases congrArg Fin.val h
          have hne_VA : (bssTapeVal : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
            intro h; cases congrArg Fin.val h
          have hne_VB : (bssTapeVal : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
            intro h; cases congrArg Fin.val h
          have hne_AB : (bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
            intro h; cases congrArg Fin.val h
          cases b0 <;> cases b1 <;> cases b2 <;> dsimp only at hStepS2
          · -- 000: head + 1
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩ hn]
              at hStepS2
            rw [execOp_fff]
            refine ⟨by rw [hStepS2]; simp, by rw [hStepS2]; simp [hs2_eq, hT],
              by rw [hStepS2]; simp [hs2_eq]; omega,
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vt],
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vp],
              by rw [hStepS2]; simp [hne_CA.symm, hne_VA.symm, hs2_eq, vs],
              by rw [hStepS2]; simp [hne_CB.symm, hne_VB.symm, hs2_eq, vs],
              by rw [hStepS2]; simp [hs2_eq, moveInputPos_zero],
              by rw [hStepS2]; simp [hs2_eq],
              fun idx h1 h2 _ _ ↦ by rw [hStepS2]; simp [h1, h2, hs2_eq]⟩
          · -- 001: head - 1
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩ hn]
              at hStepS2
            rw [execOp_fft]
            refine ⟨by rw [hStepS2]; simp, by rw [hStepS2]; simp [hs2_eq, hT],
              by rw [hStepS2]; simp [hs2_eq]; omega,
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vt],
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vp]; ring,
              by rw [hStepS2]; simp [hne_CA.symm, hne_VA.symm, hs2_eq, vs],
              by rw [hStepS2]; simp [hne_CB.symm, hne_VB.symm, hs2_eq, vs],
              by rw [hStepS2]; simp [hs2_eq, moveInputPos_zero],
              by rw [hStepS2]; simp [hs2_eq],
              fun idx h1 h2 _ _ ↦ by rw [hStepS2]; simp [h1, h2, hs2_eq]⟩
          · -- 010: load regA
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩ hn]
              at hStepS2
            rw [execOp_ftf]
            refine ⟨by rw [hStepS2]; simp, by rw [hStepS2]; simp [hs2_eq, hT],
              by rw [hStepS2]; simp [hs2_eq]; omega,
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vt],
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vp],
              by rw [hStepS2]; simp [hne_CA.symm, hne_VA.symm, hs2_V],
              by rw [hStepS2]; simp [hne_CB.symm, hne_VB.symm, hne_AB.symm, hs2_eq, vs],
              by rw [hStepS2]; simp [hs2_eq, moveInputPos_zero],
              by rw [hStepS2]; simp [hs2_eq],
              fun idx h1 h2 h3 _ ↦ by rw [hStepS2]; simp [h1, h2, h3, hs2_eq]⟩
          · -- 011: load regB
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩ hn]
              at hStepS2
            rw [execOp_ftt]
            refine ⟨by rw [hStepS2]; simp, by rw [hStepS2]; simp [hs2_eq, hT],
              by rw [hStepS2]; simp [hs2_eq]; omega,
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vt],
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vp],
              by rw [hStepS2]; simp [hne_CA.symm, hne_VA.symm, hs2_eq, vs],
              by rw [hStepS2]; simp [hne_CB.symm, hne_VB.symm, hne_AB.symm, hs2_V],
              by rw [hStepS2]; simp [hs2_eq, moveInputPos_zero],
              by rw [hStepS2]; simp [hs2_eq],
              fun idx h1 h2 h3 h4 ↦ by rw [hStepS2]; simp [h1, h2, h3, h4, hs2_eq]⟩
          · -- 100: write 1
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩ hn]
              at hStepS2
            rw [execOp_tff]
            refine ⟨by rw [hStepS2]; simp, by rw [hStepS2]; simp [hs2_eq, hT],
              by rw [hStepS2]; simp [hs2_eq]; omega,
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vt, hs2_Vp],
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vp],
              by rw [hStepS2]; simp [hne_CA.symm, hne_VA.symm, hs2_eq, vs],
              by rw [hStepS2]; simp [hne_CB.symm, hne_VB.symm, hs2_eq, vs],
              by rw [hStepS2]; simp [hs2_eq, moveInputPos_zero],
              by rw [hStepS2]; simp [hs2_eq],
              fun idx h1 h2 _ _ ↦ by rw [hStepS2]; simp [h1, h2, hs2_eq]⟩
          · -- 101: add
            obtain ⟨ra, rb, hA, hB⟩ := hAB_some rfl (Or.inl ⟨rfl, rfl⟩)
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd
                ⟨fun idx ↦ by split_ifs <;> simp [evalBSSWriteOp_add, hs2_A, hs2_B, hA, hB],
                  by simp⟩ hn]
              at hStepS2
            rw [execOp_tft, hA, hB]
            refine ⟨by rw [hStepS2]; simp, by rw [hStepS2]; simp [hs2_eq, hT],
              by rw [hStepS2]; simp [hs2_eq]; omega,
              by rw [hStepS2]; simp [evalBSSWriteOp_add, hne_CV.symm, hs2_A, hs2_B, hA, hB,
                hs2_Vt, hs2_Vp],
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vp],
              by rw [hStepS2]; simpa [hne_CA.symm, hne_VA.symm, hs2_eq] using hA,
              by rw [hStepS2]; simpa [hne_CB.symm, hne_VB.symm, hs2_eq] using hB,
              by rw [hStepS2]; simp [hs2_eq, moveInputPos_zero],
              by rw [hStepS2]; simp [hs2_eq],
              fun idx h1 h2 _ _ ↦ by rw [hStepS2]; simp [h1, h2, hs2_eq]⟩
          · -- 110: sub
            obtain ⟨ra, rb, hA, hB⟩ := hAB_some rfl (Or.inr rfl)
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd
                ⟨fun idx ↦ by split_ifs <;> simp [evalBSSWriteOp_sub, hs2_A, hs2_B, hA, hB],
                  by simp⟩ hn]
              at hStepS2
            rw [execOp_ttf, hA, hB]
            refine ⟨by rw [hStepS2]; simp, by rw [hStepS2]; simp [hs2_eq, hT],
              by rw [hStepS2]; simp [hs2_eq]; omega,
              by rw [hStepS2]; simp [evalBSSWriteOp_sub, hne_CV.symm, hs2_A, hs2_B, hA, hB,
                hs2_Vt, hs2_Vp],
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vp],
              by rw [hStepS2]; simpa [hne_CA.symm, hne_VA.symm, hs2_eq] using hA,
              by rw [hStepS2]; simpa [hne_CB.symm, hne_VB.symm, hs2_eq] using hB,
              by rw [hStepS2]; simp [hs2_eq, moveInputPos_zero],
              by rw [hStepS2]; simp [hs2_eq],
              fun idx h1 h2 _ _ ↦ by rw [hStepS2]; simp [h1, h2, hs2_eq]⟩
          · -- 111: mul
            obtain ⟨ra, rb, hA, hB⟩ := hAB_some rfl (Or.inr rfl)
            rw [ite_eq_left_iff.mpr fun hn ↦ absurd
                ⟨fun idx ↦ by split_ifs <;> simp [evalBSSWriteOp_mul, hs2_A, hs2_B, hA, hB],
                  by simp⟩ hn]
              at hStepS2
            rw [execOp_ttt, hA, hB]
            refine ⟨by rw [hStepS2]; simp, by rw [hStepS2]; simp [hs2_eq, hT],
              by rw [hStepS2]; simp [hs2_eq]; omega,
              by rw [hStepS2]; simp [evalBSSWriteOp_mul, hne_CV.symm, hs2_A, hs2_B, hA, hB,
                hs2_Vt, hs2_Vp],
              by rw [hStepS2]; simp [hne_CV.symm, hs2_Vp],
              by rw [hStepS2]; simpa [hne_CA.symm, hne_VA.symm, hs2_eq] using hA,
              by rw [hStepS2]; simpa [hne_CB.symm, hne_VB.symm, hs2_eq] using hB,
              by rw [hStepS2]; simp [hs2_eq, moveInputPos_zero],
              by rw [hStepS2]; simp [hs2_eq],
              fun idx h1 h2 _ _ ↦ by rw [hStepS2]; simp [h1, h2, hs2_eq]⟩
        obtain ⟨h3_st, h3_cT, h3_cP, h3_vT, h3_vP, h3_A, h3_B, h3_inp, h3_out, h3_oth⟩ := hs3
        have hvs3 : (⟨s3.workTapes bssTapeVal, s3.workTapePos bssTapeVal,
            s3.workTapes bssTapeRegA (s3.workTapePos bssTapeRegA),
            s3.workTapes bssTapeRegB (s3.workTapePos bssTapeRegB)⟩ : ValState) =
              (execOp b0 b1 b2 vs).1 := by
          cases h_op : (execOp b0 b1 b2 vs).1
          simp only [h_op] at h3_vT h3_vP h3_A h3_B
          rw [h3_vT, h3_vP, h3_A, h3_B]
        obtain ⟨c', hc'_it, hc'_st, hc'_cT, hc'_cP, hc'_vT, hc'_vP, hc'_A, hc'_inp, hc'_out,
          hc'_oth⟩ := ih (c₁ ++ [b0, b1, b2]) rest s3
            (by simpa [List.append_assoc] using hsplit) (by omega) h3_st h3_cT h3_cP
            (by rw [hvs3]; exact hrest_ok)
        rw [hvs3] at hc'_vT hc'_vP hc'_A
        have hstep3 : (posSLPBSSMachine tm tm_c tm_p).step^[3] b = s3 := rfl
        have htotal : (posSLPBSSMachine tm tm_c tm_p).step^[3 * (n + 1) + 1] b = c' := by
          rw [show 3 * (n + 1) + 1 = (3 * n + 1) + 3 by omega, Function.iterate_add_apply,
            hstep3, hc'_it]
        refine ⟨c', htotal, hc'_st, hc'_cT, hc'_cP, ?_, ?_, ?_, by rw [hc'_inp, h3_inp],
          by rw [hc'_out, h3_out], fun idx h1 h2 h3 h4 ↦ ?_⟩
        · simpa [execCode_cons3, hop_ok] using hc'_vT
        · simpa [execCode_cons3, hop_ok] using hc'_vP
        · simpa [execCode_cons3, hop_ok] using hc'_A
        · exact ⟨(hc'_oth idx h1 h2 h3 h4).1.trans (h3_oth idx h1 h2 h3 h4).1,
            (hc'_oth idx h1 h2 h3 h4).2.trans (h3_oth idx h1 h2 h3 h4).2⟩
  obtain ⟨n, hn⟩ := hdvd
  have hvs2 : (⟨c2.workTapes bssTapeVal, c2.workTapePos bssTapeVal,
      c2.workTapes bssTapeRegA (c2.workTapePos bssTapeRegA),
      c2.workTapes bssTapeRegB (c2.workTapePos bssTapeRegB)⟩ : ValState) =
      ⟨cfg.workTapes bssTapeVal, cfg.workTapePos bssTapeVal, some 0, some 0⟩ := by
    have hne1 : (bssTapeVal : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
            intro h; cases congrArg Fin.val h
    have hne2 : (bssTapeVal : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
            intro h; cases congrArg Fin.val h
    have hne3 : (bssTapeVal : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
            intro h; cases congrArg Fin.val h
    have hne4 : (bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
            intro h; cases congrArg Fin.val h
    have hne5 : (bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
            intro h; cases congrArg Fin.val h
    have hne6 : (bssTapeRegB : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
            intro h; cases congrArg Fin.val h
    rw [hc2_eq]; ext <;> simp [hne1, hne2, hne3, hne4, hne5, hne6]
  have hc2_cT : c2.workTapes bssTapeCode = cfg.workTapes bssTapeCode := by
    have h1 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegA := by
            intro h; cases congrArg Fin.val h
    have h2 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeRegB := by
            intro h; cases congrArg Fin.val h
    rw [hc2_eq]; simp [h1, h2]
  have hc2_cP : c2.workTapePos bssTapeCode = hcodeOff + 1 + ([] : List Bool).length := by
    rw [hc2_eq]; simp
  obtain ⟨c', hc'_it, hc'_st, hc'_cT, hc'_cP, hc'_vT, hc'_vP, hc'_A, hc'_inp, hc'_out, hc'_oth⟩ :=
    hloop n [] code c2 rfl hn (by rw [hc2_eq]) hc2_cT hc2_cP (by rw [hvs2]; exact hok_code)
  rw [hvs2] at hc'_vT hc'_vP hc'_A
  refine ⟨c', ?_, hc'_st, hc'_cT, hc'_cP, hc'_vT, hc'_vP, hc'_A,
    by rw [hc'_inp, hc2_eq], by rw [hc'_out, hc2_eq], fun idx h1 h2 h3 h4 ↦ ?_⟩
  · rw [show 2 * code.length + 3 = (3 * n + 1) + (1 + (code.length + 1)) by omega,
      Function.iterate_add_apply _ (3 * n + 1), Function.iterate_add_apply _ 1, hrew,
      Function.iterate_one]
    exact hc'_it
  · exact ⟨by rw [(hc'_oth idx h1 h2 h3 h4).1, hc2_eq]; simp [h3, h4],
      by rw [(hc'_oth idx h1 h2 h3 h4).2, hc2_eq]; simp [h1]⟩


end MasterSim

end PaperLib.Computability
