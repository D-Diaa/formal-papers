/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.PosSLPBSSMachine
public import PaperLib.Computability.Complexity.PosSLPBytecode

import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PosSLPBSSParse

/-!
# Scratch Cleanup and Full Oracle-Query Phase of `posSLPBSSMachine`

This module proves correctness and step bounds for erasing all scratch tapes after bytecode
evaluation and combines query rewind, parsing, bytecode execution, and cleanup into the single
oracle-query theorem `PaperLib.Computability.posSLPBSS_query_phase`.

## Main results

* `PaperLib.Computability.posSLPBSS_query_phase`: complete polynomial-step oracle-query evaluation
  for `PosSLP` on `posSLPBSSMachine`.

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

/-! ### Phase 4: Scratch cleanup (`ansSeekR`..`pEraseL`) and full `posSLPBSS_query_phase` -/

private lemma cleanup_phase {x : List ℝ} (next : Fin m)
    {code q : List Bool} {hcodeOff L_a R_a : ℤ} {r : ℝ} {B_p : ℕ}
    (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x)
    (hq : cfg.state = some (.ansSeekR next))
    (hregA : cfg.workTapes bssTapeRegA (cfg.workTapePos bssTapeRegA) = some r)
    (hans : HasContigSupport (cfg.workTapes bssTapeAns) (cfg.workTapePos bssTapeAns) L_a R_a)
    (hcodeW : HoldsWord (cfg.workTapes bssTapeCode) hcodeOff code)
    (hcodeP : cfg.workTapePos bssTapeCode = hcodeOff + 1 + code.length)
    (hqW : HoldsWord (cfg.workTapes bssTapeQuery) 0 q)
    (hqP : 0 ≤ cfg.workTapePos bssTapeQuery ∧ cfg.workTapePos bssTapeQuery ≤ q.length + 1)
    (hpSup : ∀ i : Fin k_p, ∃ L R : ℤ,
      HasContigSupport (cfg.workTapes (bssTapePrs i)) (cfg.workTapePos (bssTapePrs i)) L R ∧
      R - L ≤ B_p) :
    ∃ d ≤ (2 * (R_a - L_a).toNat + 4) + (code.length + 3) + (2 * q.length + 3) +
        (k_p * (2 * B_p + 4) + 1),
      ∃ c' : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
        (State_c := State_c) (State_p := State_p) x,
        (posSLPBSSMachine tm tm_c tm_p).step^[d] cfg = c' ∧
        c'.state = some (.runTM next) ∧
        c'.workTapes bssTapeAns =
          Function.update (fun _ ↦ none) (L_a - 1) (some (bssBoolToReal (decide (0 < r)))) ∧
        c'.workTapePos bssTapeAns = L_a - 1 ∧
        c'.workTapes bssTapeCode = (fun _ ↦ none) ∧
        HoldsWord (c'.workTapes bssTapeQuery) 0 [] ∧
        c'.workTapePos bssTapeQuery = 1 ∧
        (∀ i : Fin k_p, c'.workTapes (bssTapePrs i) = fun _ ↦ none) ∧
        c'.inputPos = cfg.inputPos ∧ c'.output = cfg.output ∧
        (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeAns → idx ≠ bssTapeCode →
          idx ≠ bssTapeQuery → idx.val < 8 + k + k_c →
          c'.workTapes idx = cfg.workTapes idx ∧ c'.workTapePos idx = cfg.workTapePos idx) := by
  -- 1. `ansSeekR` + `ansEraseL`: erase `bssTapeAns` and write `bssBoolToReal (decide (0 < r))` at
  -- `L_a - 1`
  set ansVal : ℝ := bssBoolToReal (decide (0 < r))
  have hpos_iff : cellSign (some r) = .pos ↔ 0 < r := cellSign_some_eq_pos_iff
  have hAnsStep : ∀ (c : PosSLPBSSCfg x), c.workTapes bssTapeRegA (c.workTapePos bssTapeRegA) =
    some r →
      c.state = some (.ansEraseL next) →
      (posSLPBSSMachine tm tm_c tm_p).step c =
        if c.workTapes bssTapeAns (c.workTapePos bssTapeAns) = none then
          { c with
            state := some (.codeEraseL next),
            workTapes := Function.update c.workTapes bssTapeAns
              (Function.update (c.workTapes bssTapeAns) (c.workTapePos bssTapeAns) (some ansVal)) }
        else
          { c with
            state := some (.ansEraseL next),
            workTapes := Function.update c.workTapes bssTapeAns
              (Function.update (c.workTapes bssTapeAns) (c.workTapePos bssTapeAns) none),
            workTapePos := Function.update c.workTapePos bssTapeAns (c.workTapePos bssTapeAns -
              1) } := by
    intro c hA hc
    rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
    simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
      posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
    have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
      (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
        (if idx = bssTapeAns then
          if cellSign (c.workTapeSymbols bssTapeAns) = .blank then
            (if cellSign (c.workTapeSymbols bssTapeRegA) = .pos then .one else .zero, 0)
          else (.blank, (-1 : SignType))
        else (.keep, (0 : SignType))).1).2 = true) ∧
        (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
      ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
    simp only [hok, implies_true, and_self, ↓reduceIte]
    simp only [bssCfg_workTapeSymbols, bssCellSign_eq_blank_iff]
    by_cases hnone : c.workTapes bssTapeAns (c.workTapePos bssTapeAns) = none
    · simp only [hnone, ↓reduceIte, hA]
      apply posSLPBSSCfg_ext
      · rfl
      · simp [moveInputPos_zero]
      · intro i z
        by_cases hi : i = bssTapeAns
        · subst hi
          by_cases hp : 0 < r
          · simp [hpos_iff.mpr hp, ansVal, hp]
          · simp [mt hpos_iff.mp hp, ansVal, hp]
        · simp [hi]
      · intro i; by_cases hi : i = bssTapeAns <;> simp [hi]
      · simp
    · simp only [hnone, ↓reduceIte]
      apply posSLPBSSCfg_ext
      · rfl
      · simp [moveInputPos_zero]
      · intro i z; by_cases hi : i = bssTapeAns <;> simp [hi]
      · intro i; by_cases hi : i = bssTapeAns
        · subst hi; simp; ring
        · simp [hi]
      · simp
  -- Note `walk_seekR_eraseL` needs `hErase` for all `c`, so we apply it directly via `r1`/`r2` or
  -- observe that `bssTapeRegA` never changes during `ansSeekR`/`ansEraseL`! Let's prove it directly
  -- by a 2-step specialization: actually `bssTapeRegA` doesn't matter for `ansSeekR`, only for
  -- `ansEraseL`
  -- on the final blank cell, so let's write a tiny 20-line inline `hwalkAns` using `hAnsStep`!
  have h1 : ∃ d1 ≤ 2 * (R_a - L_a).toNat + 4,
      (posSLPBSSMachine tm tm_c tm_p).step^[d1] cfg =
        { cfg with
          state := some (.codeEraseL next)
          workTapes := Function.update cfg.workTapes bssTapeAns
            (Function.update (fun _ ↦ none) (L_a - 1) (some ansVal))
          workTapePos := Function.update cfg.workTapePos bssTapeAns (L_a - 1) } := by
    obtain ⟨hLpos, hposR, hsupp⟩ := hans
    have hSeekA : ∀ (c : PosSLPBSSCfg x), c.state = some (.ansSeekR next) →
        (posSLPBSSMachine tm tm_c tm_p).step c =
          { c with
            state := if c.workTapes bssTapeAns (c.workTapePos bssTapeAns) =
              none then some (.ansEraseL next)
                     else some (.ansSeekR next)
            workTapePos := Function.update c.workTapePos bssTapeAns
              (c.workTapePos bssTapeAns + if c.workTapes bssTapeAns (c.workTapePos bssTapeAns) =
                none
                then -1 else 1) } := by
      intro c hc
      rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
      simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
        posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
      have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
        (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
          (if idx = bssTapeAns then (.keep, if cellSign (c.workTapeSymbols bssTapeAns) =
            .blank then (-1 : SignType) else 1)
          else (.keep, (0 : SignType))).1).2 = true) ∧
          (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
        ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
      simp only [hok, implies_true, and_self, ↓reduceIte]
      simp only [bssCfg_workTapeSymbols, bssCellSign_eq_blank_iff]
      apply posSLPBSSCfg_ext
      · rfl
      · simp [moveInputPos_zero]
      · intro i z; by_cases hi : i = bssTapeAns <;> simp [hi]
      · intro i; by_cases hi : i = bssTapeAns
        · subst hi; split_ifs <;> simp
        · simp [hi]
      · simp
    have hwalkR : ∀ (t : ℕ) (c : PosSLPBSSCfg x), c.state = some (.ansSeekR next) →
        c.workTapes bssTapeAns = cfg.workTapes bssTapeAns → L_a ≤ c.workTapePos bssTapeAns →
        c.workTapePos bssTapeAns + t = R_a + 1 →
        (posSLPBSSMachine tm tm_c tm_p).step^[t + 1] c =
          { c with
            state := some (.ansEraseL next),
            workTapePos := Function.update c.workTapePos bssTapeAns R_a } := by
      intro t
      induction t with
      | zero =>
        intro c hc hT _ hp
        have hnone : c.workTapes bssTapeAns (c.workTapePos bssTapeAns) = none := by
          rw [hT, show c.workTapePos bssTapeAns = R_a + 1 by omega]
          by_contra hne; have := (hsupp _).mp hne; omega
        rw [Function.iterate_one, hSeekA c hc]
        simp only [hnone, ↓reduceIte]
        refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl) (fun j ↦ ?_) rfl
        by_cases hj : j = bssTapeAns
        · subst hj; simp; omega
        · simp [hj]
      | succ t ih =>
        intro c hc hT hL hp
        have hne : c.workTapes bssTapeAns (c.workTapePos bssTapeAns) ≠ none := by
          rw [hT]; exact (hsupp _).mpr ⟨hL, by omega⟩
        rw [Function.iterate_succ_apply, hSeekA c hc]
        simp only [hne, ↓reduceIte]
        let c' : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x :=
          { c with
            state := some (PosSLPBSSMode.ansSeekR next),
            workTapePos := Function.update c.workTapePos bssTapeAns (c.workTapePos bssTapeAns + 1) }
        change (posSLPBSSMachine tm tm_c tm_p).step^[t + 1] c' = _
        rw [ih c' rfl hT (by simp [c']; omega) (by simp [c']; omega)]
        refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl)
          (fun _ ↦ by simp [c', Function.update_idem]) rfl
    have hwalkL : ∀ (t : ℕ) (c : PosSLPBSSCfg x), c.state = some (.ansEraseL next) →
        c.workTapes bssTapeRegA (c.workTapePos bssTapeRegA) = some r →
        c.workTapePos bssTapeAns = L_a + t - 1 →
        (∀ z : ℤ, c.workTapes bssTapeAns z ≠ none ↔ L_a ≤ z ∧ z ≤ L_a + t - 1) →
        (posSLPBSSMachine tm tm_c tm_p).step^[t + 1] c =
          { c with
            state := some (.codeEraseL next),
            workTapes := Function.update c.workTapes bssTapeAns
              (Function.update (fun _ ↦ none) (L_a - 1) (some ansVal)),
            workTapePos := Function.update c.workTapePos bssTapeAns (L_a - 1) } := by
      intro t
      induction t with
      | zero =>
        intro c hc hA hp hsc
        have hnone : c.workTapes bssTapeAns (c.workTapePos bssTapeAns) = none := by
          by_contra hne; have := (hsc _).mp hne; omega
        have hall : c.workTapes bssTapeAns = fun _ ↦ none := by
          funext z; by_contra hne; have := (hsc z).mp hne; omega
        rw [Function.iterate_one, hAnsStep c hA hc]
        simp only [hnone, ↓reduceIte]
        have hp' : c.workTapePos bssTapeAns = L_a - 1 := by omega
        apply posSLPBSSCfg_ext
        · rfl
        · rfl
        · intro i z; by_cases hi : i = bssTapeAns
          · subst hi; simp [hall, hp']
          · simp [hi]
        · intro i; by_cases hi : i = bssTapeAns
          · subst hi; simp [hp']
          · simp [hi]
        · rfl
      | succ t ih =>
        intro c hc hA hp hsc
        have hne : c.workTapes bssTapeAns (c.workTapePos bssTapeAns) ≠ none :=
          (hsc _).mpr ⟨by omega, by omega⟩
        rw [Function.iterate_succ_apply, hAnsStep c hA hc]
        simp only [hne, ↓reduceIte]
        have hneA : (bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeAns := by
            intro h; cases congrArg Fin.val h
        rw [ih _ rfl (by simpa [hneA] using hA) (by simp; omega) (fun z ↦ by
          simp only [Function.update_self]
          by_cases hz : z = c.workTapePos bssTapeAns
          · subst hz; simp; omega
          · rw [Function.update_of_ne hz, hsc z]; omega)]
        refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ by simp [Function.update_idem])
          (fun _ ↦ by simp [Function.update_idem]) rfl
    set r1 := (R_a + 1 - cfg.workTapePos bssTapeAns).toNat
    set r2 := (R_a + 1 - L_a).toNat
    have hneA : (bssTapeRegA : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeAns := by
            intro h; cases congrArg Fin.val h
    refine ⟨(r1 + 1) + (r2 + 1), by dsimp only [r1, r2]; omega, ?_⟩
    rw [add_comm (r1 + 1), Function.iterate_add_apply,
      hwalkR r1 cfg hq rfl hLpos (by omega),
      hwalkL r2 _ rfl (by simpa [hneA] using hregA) (by simp; omega)
        (fun z ↦ by simpa [show L_a + (r2 : ℤ) - 1 = R_a by omega] using hsupp z)]
    refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl)
      (fun _ ↦ by simp [Function.update_idem]) rfl
  obtain ⟨d1, hd1_le, hc1⟩ := h1
  set c1 : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x := { cfg with
    state := some (.codeEraseL next)
    workTapes := Function.update cfg.workTapes bssTapeAns
      (Function.update (fun _ ↦ none) (L_a - 1) (some ansVal))
    workTapePos := Function.update cfg.workTapePos bssTapeAns (L_a - 1) }
  -- 2. `codeEraseL` + `codeEraseLoop`: erase `bssTapeCode` completely in `code.length + 3` steps
  have h2 : (posSLPBSSMachine tm tm_c tm_p).step^[code.length + 3] c1 =
      { c1 with
        state := some (.qSeekR next),
        workTapes := Function.update c1.workTapes bssTapeCode (fun _ ↦ none),
        workTapePos := Function.update c1.workTapePos bssTapeCode (hcodeOff - 1) } := by
    have hneAC : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeAns := by
            intro h; cases congrArg Fin.val h
    have hstepL : (posSLPBSSMachine tm tm_c tm_p).step c1 =
        { c1 with
          state := some (.codeEraseLoop next),
          workTapePos := Function.update c1.workTapePos bssTapeCode (hcodeOff + code.length) } := by
      rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some (q := .codeEraseL next) rfl]
      simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
        posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
      have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
        (evalBSSWriteOp c1.inputSymbol c1.workTapeSymbols
          (if idx = bssTapeCode then (.keep, (-1 : SignType))
            else (.keep, (0 : SignType))).1).2 = true) ∧
          (evalBSSWriteOp c1.inputSymbol c1.workTapeSymbols .keep).2 = true :=
        ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
      simp only [hok, implies_true, and_self, ↓reduceIte]
      apply posSLPBSSCfg_ext
      · rfl
      · simp [moveInputPos_zero]
      · intro i z; by_cases hi : i = bssTapeCode <;> simp [hi]
      · intro i; by_cases hi : i = bssTapeCode
        · subst hi; simp [c1, hneAC, hcodeP]; ring
        · simp [hi]
      · simp
    have hEraseC : ∀ (t : ℕ) (c : PosSLPBSSCfg x), c.state = some (.codeEraseLoop next) →
        c.workTapePos bssTapeCode = hcodeOff + t - 1 →
        (∀ z : ℤ, c.workTapes bssTapeCode z ≠ none ↔ hcodeOff ≤ z ∧ z ≤ hcodeOff + t - 1) →
        (posSLPBSSMachine tm tm_c tm_p).step^[t + 1] c =
          { c with
            state := some (.qSeekR next),
            workTapes := Function.update c.workTapes bssTapeCode (fun _ ↦ none),
            workTapePos := Function.update c.workTapePos bssTapeCode (hcodeOff - 1) } := by
      intro t
      induction t with
      | zero =>
        intro c hc hp hsc
        have hnone : c.workTapes bssTapeCode (c.workTapePos bssTapeCode) = none := by
          by_contra hne; have := (hsc _).mp hne; omega
        have hall : c.workTapes bssTapeCode = fun _ ↦ none := by
          funext z; by_contra hne; have := (hsc z).mp hne; omega
        rw [Function.iterate_one, (posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
        simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
          posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
        have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
            (if idx = bssTapeCode then
              if cellSign (c.workTapeSymbols bssTapeCode) = .blank then (.keep, (0 : SignType))
              else (.blank, (-1 : SignType))
            else (.keep, (0 : SignType))).1).2 = true) ∧
            (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
          ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
        simp only [hok, implies_true, and_self, ↓reduceIte]
        simp only [bssCfg_workTapeSymbols, bssCellSign_eq_blank_iff, hnone, ↓reduceIte]
        have hp' : c.workTapePos bssTapeCode = hcodeOff - 1 := by omega
        refine posSLPBSSCfg_ext rfl (by simp [moveInputPos_zero])
          (fun i z ↦ by by_cases hi : i = bssTapeCode <;> simp [hi, hall])
          (fun i ↦ by by_cases hi : i = bssTapeCode <;> simp [hi, hp']) (by simp)
      | succ t ih =>
        intro c hc hp hsc
        have hne : c.workTapes bssTapeCode (c.workTapePos bssTapeCode) ≠ none :=
          (hsc _).mpr ⟨by omega, by omega⟩
        have hstep_c : (posSLPBSSMachine tm tm_c tm_p).step c =
            { c with
              state := some (.codeEraseLoop next),
              workTapes := Function.update c.workTapes bssTapeCode
                (Function.update (c.workTapes bssTapeCode) (c.workTapePos bssTapeCode) none),
              workTapePos := Function.update c.workTapePos bssTapeCode (c.workTapePos bssTapeCode -
                1) } := by
          rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
          have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
            (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
              (if idx = bssTapeCode then
                if cellSign (c.workTapeSymbols bssTapeCode) =
                  .blank then (.keep, (0 : SignType)) else (.blank, (-1 : SignType))
              else (.keep, (0 : SignType))).1).2 = true) ∧
              (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
            ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
          simp only [hok, implies_true, and_self, ↓reduceIte]
          simp only [bssCfg_workTapeSymbols, bssCellSign_eq_blank_iff, hne, ↓reduceIte]
          apply posSLPBSSCfg_ext
          · rfl
          · simp [moveInputPos_zero]
          · intro i z; by_cases hi : i = bssTapeCode <;> simp [hi]
          · intro i; by_cases hi : i = bssTapeCode
            · subst hi; simp; ring
            · simp [hi]
          · simp
        rw [Function.iterate_succ_apply, hstep_c, ih _ rfl (by simp; omega) (fun z ↦ by
          simp only [Function.update_self]
          by_cases hz : z = c.workTapePos bssTapeCode
          · subst hz; simp; omega
          · rw [Function.update_of_ne hz, hsc z]; omega)]
        refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ by simp [Function.update_idem])
          (fun _ ↦ by simp [Function.update_idem]) rfl
    have hsup_code : ∀ z : ℤ, c1.workTapes bssTapeCode z ≠ none ↔
        hcodeOff ≤ z ∧ z ≤ hcodeOff + (code.length + 1 : ℕ) - 1 := by
      intro z
      have ht : c1.workTapes bssTapeCode = cfg.workTapes bssTapeCode := by simp [c1, hneAC]
      rw [ht]
      constructor
      · intro hne; by_contra hnot
        exact hne (hcodeW.2.2 z (by omega))
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · rw [hcodeW.1]; simp
        · have hi : (z - hcodeOff - 1).toNat < code.length := by omega
          rw [show z = hcodeOff + 1 + ((z - hcodeOff - 1).toNat : ℤ) by omega,
            hcodeW.2.1 _ hi]; simp
    rw [show code.length + 3 = (code.length + 1 + 1) + 1 by omega, Function.iterate_add_apply,
      Function.iterate_one, hstepL]
    let c1' : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x :=
      { c1 with
        state := some (.codeEraseLoop next),
        workTapePos := Function.update c1.workTapePos bssTapeCode (hcodeOff + code.length) }
    change (posSLPBSSMachine tm tm_c tm_p).step^[code.length + 1 + 1] c1' = _
    rw [hEraseC (code.length + 1) c1' rfl (by simp [c1']; omega) hsup_code]
    refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl)
      (fun _ ↦ by simp [c1', Function.update_idem]) rfl
  set c2 : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x := { c1 with
    state := some (.qSeekR next),
    workTapes := Function.update c1.workTapes bssTapeCode (fun _ ↦ none),
    workTapePos := Function.update c1.workTapePos bssTapeCode (hcodeOff - 1) }
  -- 3. `qSeekR` + `qEraseL`: restore `bssTapeQuery` to `HoldsWord (bssTapeQuery) 0 []` and head at
  -- `1`
  have h3 : ∃ d3 ≤ 2 * q.length + 3,
      (posSLPBSSMachine tm tm_c tm_p).step^[d3] c2 =
        { c2 with
          state := some (.pSeekR next ⟨0, Nat.zero_lt_succ k_p⟩),
          workTapes := Function.update c2.workTapes bssTapeQuery
            (Function.update (fun _ ↦ none) 0 (some (-1))),
          workTapePos := Function.update c2.workTapePos bssTapeQuery 1 } := by
    have hneQA : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeAns := by
            intro h; cases congrArg Fin.val h
    have hneQC : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
            intro h; cases congrArg Fin.val h
    have hc2_qT : c2.workTapes bssTapeQuery = cfg.workTapes bssTapeQuery := by
      simp [c2, c1, hneQA, hneQC]
    have hc2_qP : c2.workTapePos bssTapeQuery = cfg.workTapePos bssTapeQuery := by
      simp [c2, c1, hneQA, hneQC]
    have hSeekQ : ∀ (c : PosSLPBSSCfg x), c.state = some (.qSeekR next) →
        (posSLPBSSMachine tm tm_c tm_p).step c =
          { c with
            state := if c.workTapes bssTapeQuery (c.workTapePos bssTapeQuery) =
              none then some (.qEraseL next)
                     else some (.qSeekR next)
            workTapePos := Function.update c.workTapePos bssTapeQuery
              (c.workTapePos bssTapeQuery +
                if c.workTapes bssTapeQuery (c.workTapePos bssTapeQuery) =
                  none then -1 else 1) } := by
      intro c hc
      rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
      simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
        posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
      have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
        (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
          (if idx = bssTapeQuery then (.keep, if cellSign (c.workTapeSymbols bssTapeQuery) =
            .blank then (-1 : SignType) else 1)
          else (.keep, (0 : SignType))).1).2 = true) ∧
          (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
        ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
      simp only [hok, implies_true, and_self, ↓reduceIte]
      simp only [bssCfg_workTapeSymbols, bssCellSign_eq_blank_iff]
      apply posSLPBSSCfg_ext
      · rfl
      · simp [moveInputPos_zero]
      · intro i z; by_cases hi : i = bssTapeQuery <;> simp [hi]
      · intro i; by_cases hi : i = bssTapeQuery
        · subst hi; split_ifs <;> simp
        · simp [hi]
      · simp
    have hwalkR : ∀ (t : ℕ) (c : PosSLPBSSCfg x), c.state = some (.qSeekR next) →
        c.workTapes bssTapeQuery = cfg.workTapes bssTapeQuery → 0 ≤ c.workTapePos bssTapeQuery →
        c.workTapePos bssTapeQuery + t = q.length + 1 →
        (posSLPBSSMachine tm tm_c tm_p).step^[t + 1] c =
          { c with
            state := some (.qEraseL next),
            workTapePos := Function.update c.workTapePos bssTapeQuery q.length } := by
      intro t
      induction t with
      | zero =>
        intro c hc hT _ hp
        have hnone : c.workTapes bssTapeQuery (c.workTapePos bssTapeQuery) = none := by
          rw [hT, show c.workTapePos bssTapeQuery = q.length + 1 by omega]
          exact hqW.2.2 _ (Or.inr (by omega))
        rw [Function.iterate_one, hSeekQ c hc]
        simp only [hnone, ↓reduceIte]
        refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl) (fun j ↦ ?_) rfl
        by_cases hj : j = bssTapeQuery
        · subst hj; simp; omega
        · simp [hj]
      | succ t ih =>
        intro c hc hT h0 hp
        have hne : c.workTapes bssTapeQuery (c.workTapePos bssTapeQuery) ≠ none := by
          rw [hT]
          rcases eq_or_lt_of_le h0 with h0' | hlt
          · rw [← h0', hqW.1]; simp
          · have hi : (c.workTapePos bssTapeQuery - 1).toNat < q.length := by omega
            rw [show c.workTapePos bssTapeQuery =
              0 + 1 + ((c.workTapePos bssTapeQuery - 1).toNat : ℤ) by omega,
              hqW.2.1 _ hi]; simp
        rw [Function.iterate_succ_apply, hSeekQ c hc]
        simp only [hne, ↓reduceIte]
        let c' : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x :=
          { c with
            state := some (PosSLPBSSMode.qSeekR next),
            workTapePos := Function.update c.workTapePos bssTapeQuery
              (c.workTapePos bssTapeQuery + 1) }
        change (posSLPBSSMachine tm tm_c tm_p).step^[t + 1] c' = _
        rw [ih c' rfl hT (by simp [c']; omega) (by simp [c']; omega)]
        refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl)
          (fun _ ↦ by simp [c', Function.update_idem]) rfl
    have hEraseQ : ∀ (t : ℕ) (c : PosSLPBSSCfg x), c.state = some (.qEraseL next) →
        c.workTapePos bssTapeQuery = t → (ht : t ≤ q.length) →
        c.workTapes bssTapeQuery 0 = some (-1) →
        (∀ i (hi : i < t),
          c.workTapes bssTapeQuery (1 + i) = some (bssBoolToReal (q[i]'(by omega)))) →
        (∀ z : ℤ, z < 0 ∨ (t : ℤ) < z → c.workTapes bssTapeQuery z = none) →
        (posSLPBSSMachine tm tm_c tm_p).step^[t + 1] c =
          { c with
            state := some (.pSeekR next ⟨0, Nat.zero_lt_succ k_p⟩),
            workTapes := Function.update c.workTapes bssTapeQuery
              (Function.update (fun _ ↦ none) 0 (some (-1))),
            workTapePos := Function.update c.workTapePos bssTapeQuery 1 } := by
      intro t
      induction t with
      | zero =>
        intro c hc hp _ h0 _ hall
        have hneg : cellSign (c.workTapeSymbols bssTapeQuery) = .neg := by
          rw [bssCfg_workTapeSymbols, hp, Nat.cast_zero, h0, cellSign_some_neg_one]
        have htQ_eq : c.workTapes bssTapeQuery = Function.update (fun _ ↦ none) 0 (some (-1)) := by
          funext z; by_cases hz : z = 0
          · subst hz; simp [h0]
          · simp [hz, hall z (by omega)]
        rw [Function.iterate_one, (posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
        simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
          posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
        have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
            (if idx = bssTapeQuery then if cellSign (c.workTapeSymbols bssTapeQuery) =
              .neg then (.keep, (1 : SignType))
              else (.blank, (-1 : SignType)) else (.keep, (0 : SignType))).1).2 = true) ∧
            (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
          ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
        simp only [hok, implies_true, and_self, ↓reduceIte]
        simp only [hneg, ↓reduceIte]
        apply posSLPBSSCfg_ext
        · rfl
        · simp [moveInputPos_zero]
        · intro i z; by_cases hi : i = bssTapeQuery
          · subst hi; simp [htQ_eq]
          · simp [hi]
        · intro i; by_cases hi : i = bssTapeQuery
          · subst hi; simp [hp]
          · simp [hi]
        · simp
      | succ t ih =>
        intro c hc hp hle h0 hbits hall
        have hne_neg : cellSign (c.workTapeSymbols bssTapeQuery) ≠ .neg := by
          rw [bssCfg_workTapeSymbols, hp, show ((t + 1 : ℕ) : ℤ) = 1 + t by omega,
            hbits t (Nat.lt_succ_self t)]
          cases q[t] <;> simp
        have hstep_c : (posSLPBSSMachine tm tm_c tm_p).step c =
            { c with
              state := some (.qEraseL next),
              workTapes := Function.update c.workTapes bssTapeQuery
                (Function.update (c.workTapes bssTapeQuery) (t + 1 : ℤ) none),
              workTapePos := Function.update c.workTapePos bssTapeQuery t } := by
          rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
          have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
            (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
              (if idx = bssTapeQuery then if cellSign (c.workTapeSymbols bssTapeQuery) =
                .neg then (.keep, (1 : SignType))
                else (.blank, (-1 : SignType)) else (.keep, (0 : SignType))).1).2 = true) ∧
              (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
            ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
          simp only [hok, implies_true, and_self, ↓reduceIte]
          simp only [hne_neg, ↓reduceIte]
          apply posSLPBSSCfg_ext
          · rfl
          · simp [moveInputPos_zero]
          · intro i z; by_cases hi : i = bssTapeQuery
            · subst hi; simp [hp]
            · simp [hi]
          · intro i; by_cases hi : i = bssTapeQuery
            · subst hi; simp [hp]
            · simp [hi]
          · simp
        rw [Function.iterate_succ_apply, hstep_c, ih _ rfl (by simp) (by omega)
          (by simp [Function.update_of_ne (by omega : (0 : ℤ) ≠ t + 1), h0])
          (fun i hi ↦ by
            simp only [Function.update_self]
            rw [Function.update_of_ne (by omega : (1 + i : ℤ) ≠ t + 1)]
            exact hbits i (by omega))
          (fun z hz ↦ by
            simp only [Function.update_self]
            by_cases hzt : z = (t + 1 : ℤ)
            · subst hzt; simp
            · rw [Function.update_of_ne hzt]; exact hall z (by omega))]
        refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ by simp [Function.update_idem])
          (fun _ ↦ by simp [Function.update_idem]) rfl
    set r1 := (q.length + 1 - c2.workTapePos bssTapeQuery).toNat
    refine ⟨(r1 + 1) + (q.length + 1), by dsimp only [r1]; omega, ?_⟩
    rw [add_comm (r1 + 1), Function.iterate_add_apply,
      hwalkR r1 c2 rfl hc2_qT (by rw [hc2_qP]; exact hqP.1) (by rw [hc2_qP]; omega),
      hEraseQ q.length _ rfl (by simp) le_rfl (by simpa [hc2_qT] using hqW.1)
        (fun i hi ↦ by simpa [hc2_qT] using hqW.2.1 i hi)
        (fun z hz ↦ by simpa [hc2_qT] using hqW.2.2 z (by omega))]
    refine posSLPBSSCfg_ext rfl rfl (fun _ _ ↦ rfl)
      (fun _ ↦ by simp [Function.update_idem]) rfl
  obtain ⟨d3, hd3_le, hc3⟩ := h3
  set c3 : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x := { c2 with
    state := some (.pSeekR next ⟨0, Nat.zero_lt_succ k_p⟩),
    workTapes := Function.update c2.workTapes bssTapeQuery
      (Function.update (fun _ ↦ none) 0 (some (-1))),
    workTapePos := Function.update c2.workTapePos bssTapeQuery 1 }
  -- 4. `pSeekR` + `pEraseL` loop over `j = 0, ..., k_p`
  have h4 : ∀ (rem : ℕ) (hrem : rem ≤ k_p) (b : PosSLPBSSCfg x),
      b.state = some (.pSeekR next ⟨k_p - rem, by omega⟩) →
      (∀ i : Fin k_p, i.val < k_p - rem → b.workTapes (bssTapePrs i) = fun _ ↦ none) →
      (∀ i : Fin k_p, k_p - rem ≤ i.val →
        ∃ L R : ℤ, HasContigSupport (b.workTapes (bssTapePrs i))
          (b.workTapePos (bssTapePrs i)) L R ∧
          R - L ≤ B_p) →
      ∃ d4 ≤ rem * (2 * B_p + 4) + 1, ∃ c' : PosSLPBSSCfg x,
        (posSLPBSSMachine tm tm_c tm_p).step^[d4] b = c' ∧
        c'.state = some (.runTM next) ∧
        (∀ i : Fin k_p, c'.workTapes (bssTapePrs i) = fun _ ↦ none) ∧
        c'.inputPos = b.inputPos ∧ c'.output = b.output ∧
        (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx.val < 8 + k + k_c →
          c'.workTapes idx = b.workTapes idx ∧ c'.workTapePos idx = b.workTapePos idx) := by
    intro rem
    induction rem with
    | zero =>
      intro _ b hst hdone _
      have hfin : (posSLPBSSMachine tm tm_c tm_p).step b = { b with
        state :=
        some (.runTM next) } := by
        rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hst]
        simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
          posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
        have hnotlt : ¬ k_p - 0 < k_p := by omega
        simp only [hnotlt, ↓reduceDIte]
        have hok : (∀ _ : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp b.inputSymbol b.workTapeSymbols
            .keep).2 = true) ∧ (evalBSSWriteOp b.inputSymbol b.workTapeSymbols .keep).2 = true :=
          ⟨fun _ ↦ by simp, by simp⟩
        simp only [hok, implies_true, and_self, ↓reduceIte]
        refine posSLPBSSCfg_ext rfl (by simp [moveInputPos_zero]) (fun _ _ ↦ by simp)
          (fun _ ↦ by simp) (by simp)
      refine ⟨1, by omega, { b with state := some (.runTM next) },
        by rw [Function.iterate_one, hfin], rfl, fun i ↦ hdone i (by omega), rfl, rfl,
        fun _ _ ↦ ⟨rfl, rfl⟩⟩
    | succ rem ih =>
      intro hrem b hst hdone htodo
      set j : Fin (k_p + 1) := ⟨k_p - (rem + 1), by omega⟩
      have hj_lt : j.val < k_p := by dsimp only [j]; omega
      set jF : Fin k_p := ⟨j.val, hj_lt⟩
      obtain ⟨L, R, hsup_j, hRL_j⟩ := htodo jF (by dsimp only [jF, j]; omega)
      have hwalk := walk_seekR_eraseL (posSLPBSSMachine tm tm_c tm_p)
        (.pSeekR next j) (.pEraseL next j) (.pSeekR next ⟨j.val + 1, by omega⟩) (bssTapePrs jF) none
        (fun c hc ↦ by
          rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
          simp only [hj_lt, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩ hn]
          simp only [bssCfg_workTapeSymbols, bssCellSign_eq_blank_iff]
          apply posSLPBSSCfg_ext
          · rfl
          · simp [moveInputPos_zero]
          · intro i z; by_cases hi : i = bssTapePrs jF <;> simp [jF, hi]
          · intro i; by_cases hi : i = bssTapePrs jF
            · subst hi; split_ifs <;> simp [jF]
            · simp [jF, hi]
          · simp)
        (fun c hc ↦ by
          rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
          simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
            posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
          simp only [hj_lt, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩ hn]
          simp only [bssCfg_workTapeSymbols, bssCellSign_eq_blank_iff]
          by_cases hnone : c.workTapes (bssTapePrs jF) (c.workTapePos (bssTapePrs jF)) = none
          · simp only [jF, hnone, ↓reduceIte]
            refine posSLPBSSCfg_ext rfl (by simp [moveInputPos_zero])
              (fun i _ ↦ by by_cases hi : i = bssTapePrs jF <;> simp [jF, hi])
              (fun i ↦ by by_cases hi : i = bssTapePrs jF <;> simp [jF, hi]) (by simp)
          · simp only [jF, hnone, ↓reduceIte]
            apply posSLPBSSCfg_ext
            · rfl
            · simp [moveInputPos_zero]
            · intro i z; by_cases hi : i = bssTapePrs jF <;> simp [jF, hi]
            · intro i; by_cases hi : i = bssTapePrs jF
              · subst hi; simp [jF]; ring
              · simp [jF, hi]
            · simp)
        hst hsup_j
      obtain ⟨dj, hdj_le, hbj⟩ := hwalk
      set b' : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x := { b with
        state := some (.pSeekR next ⟨j.val + 1, by omega⟩),
        workTapes := Function.update b.workTapes (bssTapePrs jF) (fun _ ↦ none),
        workTapePos := Function.update b.workTapePos (bssTapePrs jF) (L - 1) }
      have hj1_eq : (⟨j.val + 1, by omega⟩ : Fin (k_p + 1)) = ⟨k_p - rem, by omega⟩ :=
        Fin.ext (by dsimp only [j]; omega)
      obtain ⟨drest, hdrest_le, c', hc'_it, hc'_st, hc'_p, hc'_inp, hc'_out, hc'_oth⟩ :=
        ih (by omega) b' (by dsimp only [b']; rw [hj1_eq])
          (fun i hi ↦ by
            by_cases hij : i = jF
            · subst hij; simp [b']
            · have hne : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapePrs jF := by
                intro h; apply hij; refine Fin.ext ?_
                have := congrArg Fin.val h; simp at this; omega
              simp only [b', Function.update_of_ne hne]
              exact hdone i (by
                have : i.val ≠ jF.val := fun h ↦ hij (Fin.ext h)
                dsimp only [jF, j] at this; omega))
          (fun i hi ↦ by
            have hne : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapePrs jF := by
              intro h; have := congrArg Fin.val h; simp [jF, j] at this; omega
            simp only [b', Function.update_of_ne hne]
            exact htodo i (by omega))
      refine ⟨dj + drest, ?_, c', ?_, hc'_st, hc'_p, by rw [hc'_inp], by rw [hc'_out],
        fun idx hlt ↦ ?_⟩
      · have : (R - L).toNat ≤ B_p := by omega
        have : (rem + 1) * (2 * B_p + 4) = rem * (2 * B_p + 4) + (2 * B_p + 4) := by ring
        omega
      · rw [add_comm dj, Function.iterate_add_apply, hbj, hc'_it]
      · have hne : idx ≠ bssTapePrs jF := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        exact ⟨by rw [(hc'_oth idx hlt).1]; simp [b', hne],
          by rw [(hc'_oth idx hlt).2]; simp [b', hne]⟩
  obtain ⟨d4, hd4_le, c', hc'_it, hc'_st, hc'_p, hc'_inp, hc'_out, hc'_oth⟩ :=
    h4 k_p le_rfl c3 (by simp [c3]) (fun i hi ↦ by omega) (fun i _ ↦ by
      have hneA : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeAns := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hneC : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeCode := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hneQ : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeQuery := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simpa [c3, c2, c1, hneA, hneC, hneQ] using hpSup i)
  refine ⟨d1 + (code.length + 3) + d3 + d4, by omega, c', ?_, hc'_st, ?_, ?_, ?_, ?_, ?_, hc'_p,
    by rw [hc'_inp], by rw [hc'_out], fun idx h1 h2 h3 hlt ↦ ?_⟩
  · rw [add_comm (d1 + (code.length + 3) + d3), Function.iterate_add_apply,
      add_comm (d1 + (code.length + 3)), Function.iterate_add_apply,
      add_comm d1, Function.iterate_add_apply, hc1, h2, hc3, hc'_it]
  · rw [(hc'_oth bssTapeAns (by simp; omega)).1]
    have h1 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
            intro h; cases congrArg Fin.val h
    have h2 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
            intro h; cases congrArg Fin.val h
    simp [c3, c2, c1, h1, h2]
  · rw [(hc'_oth bssTapeAns (by simp; omega)).2]
    have h1 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
            intro h; cases congrArg Fin.val h
    have h2 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
            intro h; cases congrArg Fin.val h
    simp [c3, c2, c1, h1, h2]
  · rw [(hc'_oth bssTapeCode (by simp; omega)).1]
    have h1 : (bssTapeCode : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
            intro h; cases congrArg Fin.val h
    simp [c3, c2, h1]
  · rw [(hc'_oth bssTapeQuery (by simp; omega)).1]
    simp only [c3, Function.update_self]
    refine ⟨by simp, fun _ hi ↦ by simp at hi, fun z hz ↦ ?_⟩
    simp [show z ≠ 0 by simp at hz; omega]
  · rw [(hc'_oth bssTapeQuery (by simp; omega)).2]; simp [c3]
  · exact ⟨by rw [(hc'_oth idx hlt).1]; simp [c3, c2, c1, h1, h2, h3],
      by rw [(hc'_oth idx hlt).2]; simp [c3, c2, c1, h1, h2, h3]⟩

/-- Full oracle-query phase of `posSLPBSSMachine`: rewinds `bssTapeQuery`, compiles the query
to 3-bit SLP bytecode, evaluates it in $\mathbb{R}$, writes the sign answer bit to
`bssTapeAns`, and erases all scratch tapes back to clean invariants. -/
theorem posSLPBSS_query_phase {x : List ℝ} (next : Fin m) {q : List Bool} {t_p : ℕ}
    (ht_p : (tm_p.runFrom (tm_p.initCfg q) t_p).Halted)
    (hout_p : (tm_p.runFrom (tm_p.initCfg q) t_p).output = compilePosSLP q)
    {L_a R_a : ℤ}
    (cfg : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
      (State_c := State_c) (State_p := State_p) x)
    (hq : cfg.state = some (.qRewind next))
    (hneg : cfg.workTapes bssTapeNegOne (cfg.workTapePos bssTapeNegOne) = some (-1))
    (hqW : HoldsWord (cfg.workTapes bssTapeQuery) 0 q) (hqP : cfg.workTapePos bssTapeQuery =
      1 + q.length)
    (hcodeBlank : cfg.workTapes bssTapeCode = fun _ ↦ none)
    (hpBlank : ∀ i : Fin k_p, cfg.workTapes (bssTapePrs i) = fun _ ↦ none)
    (hans : HasContigSupport (cfg.workTapes bssTapeAns) (cfg.workTapePos bssTapeAns) L_a R_a) :
    let ansBit : Bool := @decide (q ∈ encIntSLP '' PosSLP) (Classical.propDecidable _)
    ∃ d ≤ (q.length + 2) + 2 * t_p + (2 * t_p + 3) + (2 * (R_a - L_a).toNat + 4) +
        (t_p + 3) + (2 * q.length + 3) + (k_p * (4 * t_p + 4) + 1),
      ∃ c' : PosSLPBSSCfg (k := k) (m := m) (k_c := k_c) (k_p := k_p)
        (State_c := State_c) (State_p := State_p) x,
        (posSLPBSSMachine tm tm_c tm_p).step^[d] cfg = c' ∧
        c'.state = some (.runTM next) ∧
        c'.workTapes bssTapeAns =
          Function.update (fun _ ↦ none) (L_a - 1) (some (bssBoolToReal ansBit)) ∧
        c'.workTapePos bssTapeAns = L_a - 1 ∧
        c'.workTapes bssTapeCode = (fun _ ↦ none) ∧
        HoldsWord (c'.workTapes bssTapeQuery) 0 [] ∧ c'.workTapePos bssTapeQuery = 1 ∧
        (∀ i : Fin k_p, c'.workTapes (bssTapePrs i) = fun _ ↦ none) ∧
        c'.inputPos = cfg.inputPos ∧ c'.output = cfg.output ∧
        (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p), idx ≠ bssTapeAns → idx ≠ bssTapeCode →
          idx ≠ bssTapeQuery →
          idx ≠ bssTapeVal → idx ≠ bssTapeRegA → idx ≠ bssTapeRegB → idx.val < 8 + k + k_c →
          c'.workTapes idx = cfg.workTapes idx ∧ c'.workTapePos idx = cfg.workTapePos idx) := by
  classical
  -- Step 1: `qRewind` (`q.length + 2` steps)
  have hrew : (posSLPBSSMachine tm tm_c tm_p).step^[q.length + 1] cfg =
      { cfg with
        state := some (.qRewind next),
        workTapePos := Function.update cfg.workTapePos bssTapeQuery 0 } :=
    walk_rewind_word (posSLPBSSMachine tm tm_c tm_p) (.qRewind next) bssTapeQuery
      (fun c hc hne ↦ by
        rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some hc]
        simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
          posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
        simp only [bssCfg_workTapeSymbols, hne, ↓reduceIte]
        have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
          (evalBSSWriteOp c.inputSymbol c.workTapeSymbols
            (if idx = bssTapeQuery then (.keep, (-1 : SignType))
              else (.keep, (0 : SignType))).1).2 = true) ∧
            (evalBSSWriteOp c.inputSymbol c.workTapeSymbols .keep).2 = true :=
          ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
        simp only [hok, implies_true, and_self, ↓reduceIte]
        apply posSLPBSSCfg_ext
        · rfl
        · simp [moveInputPos_zero]
        · intro i z; by_cases hi : i = bssTapeQuery <;> simp [hi]
        · intro i; by_cases hi : i = bssTapeQuery
          · subst hi; simp; ring
          · simp [hi]
        · simp)
      hq hqW (by simpa using hqP)
  set c0 : PosSLPBSSCfg (State_c := State_c) (State_p := State_p) x := { cfg with
    state := some (.qRewind next),
    workTapePos := Function.update cfg.workTapePos bssTapeQuery 0 }
  set c1 := (posSLPBSSMachine tm tm_c tm_p).step c0
  have hc1_eq : c1 = { cfg with
      state := some (.runParse next tm_p.q₀)
      workTapes := fun idx ↦
        if idx = bssTapeCode then Function.update (fun _ ↦ none) (cfg.workTapePos bssTapeCode)
          (some (-1))
        else if 8 + k + k_c ≤ idx.val then
          Function.update (fun _ ↦ none) (cfg.workTapePos idx) (some (-1))
        else cfg.workTapes idx
      workTapePos := Function.update (Function.update cfg.workTapePos bssTapeQuery 1)
        bssTapeCode (cfg.workTapePos bssTapeCode + 1) } := by
    change (posSLPBSSMachine tm tm_c tm_p).step c0 = _
    rw [(posSLPBSSMachine tm tm_c tm_p).step_of_state_some (q := .qRewind next) rfl]
    simp only [posSLPBSSMachine_inputMove, posSLPBSSMachine_workAction,
      posSLPBSSMachine_outputOp, posSLPBSSMachine_nextState]
    have hnegQ : cellSign (c0.workTapeSymbols bssTapeQuery) = .neg := by
      simp [c0, bssCfg_workTapeSymbols, hqW.1]
    have hneg0 : c0.workTapeSymbols bssTapeNegOne = some (-1) := by
      have hne : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
            intro h; cases congrArg Fin.val h
      simp [c0, bssCfg_workTapeSymbols, hne, hneg]
    simp only [hnegQ, ↓reduceIte]
    have hok : (∀ idx : Fin (posSLPBSSNumTapes k k_c k_p),
      (evalBSSWriteOp c0.inputSymbol c0.workTapeSymbols
        (if idx = bssTapeQuery then (.keep, (1 : SignType))
         else if idx = bssTapeCode then (.copyWork bssTapeNegOne, (1 : SignType))
         else if 8 + k + k_c ≤ idx.val then (.copyWork bssTapeNegOne, (0 : SignType))
         else (.keep, (0 : SignType))).1).2 = true) ∧
        (evalBSSWriteOp c0.inputSymbol c0.workTapeSymbols .keep).2 = true :=
      ⟨fun idx ↦ by split_ifs <;> simp, by simp⟩
    simp only [hok, implies_true, and_self, ↓reduceIte]
    apply posSLPBSSCfg_ext
    · rfl
    · simp [c0, moveInputPos_zero]
    · intro idx z
      by_cases hQ : idx = bssTapeQuery
      · subst hQ
        have h1 : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
          intro h; cases congrArg Fin.val h
        have h2 : ¬ 8 + k + k_c ≤ 2 := by omega
        simp [c0, h1, h2]
      · by_cases hC : idx = bssTapeCode
        · subst hC; simp [c0, hQ, hneg0, hcodeBlank]
        · by_cases hP : 8 + k + k_c ≤ idx.val
          · set i : Fin k_p := ⟨idx.val - (8 + k + k_c),
              by have hlt : idx.val < 8 + k + k_c + k_p := idx.isLt; omega⟩
            have hidx : idx = bssTapePrs i := Fin.ext (by simp [i]; omega)
            have hne_iQ : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeQuery := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [c0, Action.apply_workTapes, hQ, hC, hP, ↓reduceIte, evalBSSWriteOp_copyWork,
              hneg0]
            rw [hidx, hpBlank i]
            simp [hne_iQ]
          · simp [c0, hQ, hC, hP]
    · intro idx
      by_cases hQ : idx = bssTapeQuery
      · subst hQ
        have h1 : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
          intro h; cases congrArg Fin.val h
        simp [c0, h1]
      · by_cases hC : idx = bssTapeCode
        · subst hC; simp [c0, hQ]
        · by_cases hP : 8 + k + k_c ≤ idx.val <;> simp [c0, hQ, hC, hP]
    · simp [c0]
  -- Step 2: `posSLPBSS_runParse_phase`
  have hc1_neg : c1.workTapes bssTapeNegOne (c1.workTapePos bssTapeNegOne) = some (-1) := by
    have h1 : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
      intro h; cases congrArg Fin.val h
    have h2 : (bssTapeNegOne : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
      intro h; cases congrArg Fin.val h
    rw [hc1_eq]; simp [h1, h2, hneg]
  have hc1_qW : HoldsWord (c1.workTapes bssTapeQuery) 0 q := by
    have h1 : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
      intro h; cases congrArg Fin.val h
    have hnotge : ¬ 8 + k + k_c ≤ 2 := by omega
    rw [hc1_eq]; simpa [h1, hnotge] using hqW
  have hc1_qP : c1.workTapePos bssTapeQuery = 1 := by
    have h1 : (bssTapeQuery : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
      intro h; cases congrArg Fin.val h
    rw [hc1_eq]; simp [h1]
  have hc1_cW : HoldsWord (c1.workTapes bssTapeCode) (cfg.workTapePos bssTapeCode) [] := by
    rw [hc1_eq]; simp only [↓reduceIte]
    exact ⟨by simp, fun _ hi ↦ by simp at hi, fun z hz ↦ by simp [show z ≠
      cfg.workTapePos bssTapeCode by
      simp at hz; omega]⟩
  have hc1_cP : c1.workTapePos bssTapeCode = cfg.workTapePos bssTapeCode + 1 := by rw [hc1_eq]; simp
  have hc1_pInit : ∀ i : Fin k_p,
      c1.workTapes (bssTapePrs i) =
        Function.update (fun _ ↦ none) (c1.workTapePos (bssTapePrs i)) (some (-1)) := by
    intro i
    have h1 : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeCode := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h2 : bssTapePrs (k := k) (k_c := k_c) (k_p := k_p) i ≠ bssTapeQuery := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [hc1_eq]; simp [h1, h2]
  obtain ⟨dp, hdp_le, c2, hc2_it, hc2_st, hc2_qT, hc2_qP0, hc2_qP1, hc2_cW, hc2_cP, hc2_pSup,
    hc2_inp, hc2_out, hc2_oth⟩ :=
    posSLPBSS_runParse_phase tm tm_c tm_p next q t_p ht_p hout_p c1 (by rw [hc1_eq]) hc1_neg
      hc1_qW hc1_qP
      (cfg.workTapePos bssTapeCode) hc1_cW hc1_cP hc1_pInit
  -- Step 3: `posSLPBSS_execBytecode_phase`
  have hcode_len : (compilePosSLP q).length ≤ t_p := by
    rw [← hout_p]
    simpa [MultiTapeNTM.initCfg] using length_output_runFrom_le tm_p (tm_p.initCfg q) t_p
  obtain ⟨hok_c, _, hdvd_c, r, hr_regA, hr_iff⟩ :=
    execCode_compilePosSLP q (c2.workTapes bssTapeVal) (c2.workTapePos bssTapeVal)
  obtain ⟨c3, hc3_it, hc3_st, hc3_cT, hc3_cP, _, _, hc3_regA, hc3_inp, hc3_out, hc3_oth⟩ :=
    posSLPBSS_execBytecode_phase tm tm_c tm_p next (compilePosSLP q)
      (cfg.workTapePos bssTapeCode) hdvd_c
      c2 hc2_st hc2_cW hc2_cP hok_c
  -- Step 4: `cleanup_phase`
  have hc3_ans : HasContigSupport (c3.workTapes bssTapeAns)
    (c3.workTapePos bssTapeAns) L_a R_a := by
    have h1 := hc3_oth bssTapeAns
      (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
      (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
    have h2 := hc2_oth bssTapeAns
      (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
      (by simp; omega)
    have hne1 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeCode := by
      intro h; cases congrArg Fin.val h
    have hne2 : (bssTapeAns : Fin (posSLPBSSNumTapes k k_c k_p)) ≠ bssTapeQuery := by
      intro h; cases congrArg Fin.val h
    have hnotge : ¬ 8 + k + k_c ≤ 3 := by omega
    simpa [h1.1, h1.2, h2.1, h2.2, hc1_eq, hne1, hne2, hnotge] using hans
  have hc3_qW : HoldsWord (c3.workTapes bssTapeQuery) 0 q := by
    have h1 := hc3_oth bssTapeQuery
      (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
      (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
    rwa [h1.1, hc2_qT]
  have hc3_qP : 0 ≤ c3.workTapePos bssTapeQuery ∧ c3.workTapePos bssTapeQuery ≤ q.length + 1 := by
    have h1 := hc3_oth bssTapeQuery
      (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
      (by intro h; cases congrArg Fin.val h) (by intro h; cases congrArg Fin.val h)
    rw [h1.2]; exact ⟨hc2_qP0, hc2_qP1⟩
  have hc3_pSup : ∀ i : Fin k_p, ∃ L R : ℤ,
      HasContigSupport (c3.workTapes (bssTapePrs i)) (c3.workTapePos (bssTapePrs i)) L R ∧
      R - L ≤ 2 * t_p := by
    intro i
    have h1 := hc3_oth (bssTapePrs i)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
    simpa [h1.1, h1.2] using hc2_pSup i
  obtain ⟨dc, hdc_le, c4, hc4_it, hc4_st, hc4_ansT, hc4_ansP, hc4_cT, hc4_qW, hc4_qP, hc4_p,
    hc4_inp, hc4_out, hc4_oth⟩ :=
    cleanup_phase tm tm_c tm_p next c3 hc3_st (hc3_regA.trans hr_regA) hc3_ans
      (hc3_cT.symm ▸ hc2_cW) hc3_cP hc3_qW hc3_qP hc3_pSup
  have hansBit_eq : decide (0 < r) = decide (q ∈ encIntSLP '' PosSLP) := decide_eq_decide.mpr hr_iff
  rw [hansBit_eq] at hc4_ansT
  have hk_eq : k_p * (2 * (2 * t_p) + 4) = k_p * (4 * t_p + 4) := by ring
  rw [hk_eq] at hdc_le
  refine ⟨(q.length + 1 + 1) + dp + (2 * (compilePosSLP q).length + 3) + dc, by omega,
    c4, ?_, hc4_st, hc4_ansT, hc4_ansP, hc4_cT, hc4_qW, hc4_qP, hc4_p,
    by rw [hc4_inp, hc3_inp, hc2_inp, hc1_eq], by rw [hc4_out, hc3_out, hc2_out, hc1_eq],
    fun idx hA hC hQ hV hRA hRB hlt ↦ ?_⟩
  · rw [show (q.length + 1 + 1) + dp + (2 * (compilePosSLP q).length + 3) + dc =
        dc + ((2 * (compilePosSLP q).length + 3) + (dp + (1 + (q.length + 1)))) by omega,
      Function.iterate_add_apply _ dc,
      Function.iterate_add_apply _ (2 * (compilePosSLP q).length + 3),
      Function.iterate_add_apply _ dp, Function.iterate_add_apply _ 1, hrew, Function.iterate_one,
      hc2_it, hc3_it, hc4_it]
  · have h4 := hc4_oth idx hA hC hQ hlt
    have h3 := hc3_oth idx hC hV hRA hRB
    have h2 := hc2_oth idx hQ hC hlt
    have hnotge : ¬ 8 + k + k_c ≤ idx.val := by omega
    exact ⟨by rw [h4.1, h3.1, h2.1, hc1_eq]; simp [hC, hnotge],
      by rw [h4.2, h3.2, h2.2, hc1_eq]; simp [hC, hQ]⟩


end MasterSim

end PaperLib.Computability
