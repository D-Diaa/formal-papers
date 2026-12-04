module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import Mathlib.Basic.Countable.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Space Multi-Round Iteration with Read-Only Input

A simultaneous polynomial-time and small-space multi-round iteration combinator for deterministic
multi-tape Turing machines, proved under standard Lean axioms.

Given a read-only encoded input `a` (never copied onto any work tape), a small-space initializer
`initMem a`, a round count `rounds a`, a step time bound `tBound a`, a persistent-memory length
bound `memBound a`, and a step machine computing `step (mem, a)`, the combinator computes the
iterated state `(fun m ↦ step (m, a))^[rounds a] (initMem a)` in work-tape space linear in
`S a + sMax a + memBound a + log |encA a| + log (rounds a + 1) + log (tBound a + 1)` and time
polynomial in `rounds a`, `tBound a`, `|encA a|`, and the space bound.

## Main definitions

This module introduces no new public carrier types; its interface is stated directly on
`Turing.MultiTapeTM.ComputableInTimeAndSpace` and `Turing.MultiTapeTM.ComputableInO`.

## Main results

* `PaperLib.Computability.computableInTimeAndSpace_iterateWithInput`: simultaneous time- and
  space-bounded multi-round iteration with a read-only input tape.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Chapter 4 (`ISBN 978-0-521-42426-4`).
* M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning, 2013,
  Chapter 8 (`ISBN 978-1-133-18779-0`).
-/

public section

noncomputable section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### 1. Countdown Setup Over Framed Persistent Memory -/

private def setupScan (mem : List Bool) (pos : ℕ) : ℕ × ℕ :=
  (Turing.MultiTapeTM.frame mem).foldl bitScan (pos, 0)

private lemma inputSymbol_setupScan (mem w : List Bool) (pos : ℕ) :
    (let p := w.foldl bitScan (setupScan mem pos)
     if pos = 0 ∨ p.1 ≠ 0 then none else some p.2) =
      inputSymbol ((Turing.MultiTapeTM.frame mem ++ w).map eBit) pos := by
  dsimp only [setupScan]
  rw [← List.foldl_append, ← inputSymbol_bitScan]

private abbrev IterSt : Type :=
  (Desc × SCfg) × ((ℕ × ℕ) × (ℕ × ℕ)) × ((List Bool × List Bool) × ℕ) × (ℕ × ℕ)

private abbrev encIterSt : IterSt ↪ List Bool :=
  encPair (encPair eDesc eCfg)
    (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encPair (encPair (encPair encBits encBits) encNat) (encPair encNat encUnary)))

private def iterNext (p : IterSt × Bool) : IterSt :=
  (p.1.1, p.1.2.1, p.1.2.2.1, bitScan p.1.2.2.2 p.2)

private def iterSym (s : IterSt) : Option ℕ :=
  if s.1.2.inputPos = 0 ∨ s.2.2.2.1 ≠ 0 then none else some s.2.2.2.2

private def iterBranchIdle (s : IterSt) : IterSt :=
  ((s.1.1, s.1.2), s.2.1, s.2.2.1, setupScan s.2.2.1.1.1 s.1.2.inputPos)

private def iterBranchStep (s : IterSt) : IterSt :=
  let stp := stepWith s.1.1 s.1.2 (iterSym s)
  let newAcc := match stp.2 with
    | none => s.2.2.1.1.2
    | some sym => if s.2.1.2.2 ≠ 0 then s.2.2.1.1.2 ++ [sym == 1] else s.2.2.1.1.2
  let newCap := match stp.2 with
    | none => s.2.1.2.2
    | some _ => s.2.1.2.2 - 1
  ((s.1.1, stp.1), ((s.2.1.1.1, s.2.1.1.2 - 1), (s.2.1.2.1, newCap)),
    ((s.2.2.1.1.1, newAcc), s.2.2.1.2), setupScan s.2.2.1.1.1 stp.1.inputPos)

private def iterBranchReset (s : IterSt) : IterSt :=
  let initC := Universal.init s.1.1
  ((s.1.1, initC), ((s.2.1.1.1 - 1, s.2.1.2.1), (s.2.1.2.1, s.2.2.1.2)),
    ((s.2.2.1.1.2, []), s.2.2.1.2), setupScan s.2.2.1.1.2 initC.inputPos)

private def iterEnd (s : IterSt) : IterSt :=
  if s.2.1.1.1 = 0 then iterBranchIdle s
  else if s.2.1.1.2 ≠ 0 then iterBranchStep s
  else iterBranchReset s

private def iterCont (s : IterSt) : Bool :=
  decide (0 < s.2.1.1.1)

private def iterFinish (s : IterSt) : List Bool :=
  s.2.2.1.1.1

private lemma pow3_linear_le {x L c : ℕ} (h : x ≤ c * (L + 1)) :
    (x + 1) ^ 3 ≤ (c + 1) ^ 3 * (L + 1) ^ 3 := by
  have h1 : x + 1 ≤ (c + 1) * (L + 1) := by
    calc x + 1 ≤ c * (L + 1) + 1 := Nat.add_le_add_right h 1
      _ ≤ c * (L + 1) + (L + 1) := Nat.add_le_add_left (Nat.succ_pos L) _
      _ = (c + 1) * (L + 1) := by ring
  calc (x + 1) ^ 3 ≤ ((c + 1) * (L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
    _ = (c + 1) ^ 3 * (L + 1) ^ 3 := by ring

private lemma bitScan_inO :
    ComputableInO (fun q : (ℕ × ℕ) × Bool => bitScan q.1 q.2)
      (encPair (encPair encNat encUnary) encBool) (encPair encNat encUnary)
      (fun q => ((encPair (encPair encNat encUnary) encBool q).length + 1) ^ 2)
      (fun q => (encPair (encPair encNat encUnary) encBool q).length + 1) := by
  open ComputableInO in
  have hp := fst (encPair encNat encUnary) encBool
  have hb := snd (encPair encNat encUnary) encBool
  have hk := hp.fst'
  have hcur := hp.snd'
  have hk1 := (ComputableInO.eq encNat).comp (hk.prod (const (encMid := encNat) 1))
  have heBit : ComputableInO eBit encBool encUnary
      (fun b => (encBool b).length) (fun b => (encBool b).length) :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encUnary) eBit).inO_one
  have hpred := ComputableInO.natPred.comp hk
  have hval := hk1.ite (heBit.comp_linear hb) hcur
  refine ((hpred.prod hval).of_enc_eq (g := fun q : (ℕ × ℕ) × Bool => bitScan q.1 q.2)
    fun q => by simp only [bitScan, Function.comp_apply]; split_ifs <;> simp_all).mono 32
    (fun q => ?_) (fun q => ?_)
  all_goals
    have hk_len : (encNat q.1.1).length ≤
        (encPair (encPair encNat encUnary) encBool q).length := by
      simp only [length_encPair]; omega
    have h1 : (encNat 1).length = 1 := rfl
    have hp1 : (encPair encNat encNat (q.1.1, 1)).length = 2 * (encNat q.1.1).length + 2 := by
      simp only [length_encPair, h1]
    dsimp only at *
    rw [hp1] at *
    simp only [h1, encBool_apply, List.length_singleton] at *
    split_ifs <;> nlinarith

private lemma setupScan_inO :
    ComputableInO (fun p : List Bool × ℕ => setupScan p.1 p.2)
      (encPair encBits encNat) (encPair encNat encUnary)
      (fun p => ((encPair encBits encNat p).length + 1) ^ 3)
      (fun p => (encPair encBits encNat p).length + 1) := by
  open ComputableInO in
  have hfr : ComputableInO (fun p : List Bool × ℕ => Turing.MultiTapeTM.frame p.1)
      (encPair encBits encNat) encBits
      (fun p => (encPair encBits encNat p).length)
      (fun p => (encPair encBits encNat p).length) :=
    (of_linear (.of_frame (f := Turing.MultiTapeTM.frame) fun _ => rfl)).comp_linear
      (fst encBits encNat)
  have hinit : ComputableInO (fun p : List Bool × ℕ => (p.2, 0))
      (encPair encBits encNat) (encPair encNat encUnary)
      (fun p => (encPair encBits encNat p).length)
      (fun p => (encPair encBits encNat p).length) :=
    ((snd encBits encNat).prod (constZero (encMid := encUnary) 0)).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hfold := ComputableInO.foldl (encA := encBool) (encL := encBits)
    (list := fun p : List Bool × ℕ => Turing.MultiTapeTM.frame p.1)
    (init := fun p : List Bool × ℕ => (p.2, 0))
    (step := bitScan)
    hfr hinit bitScan_inO
    (R := fun p => (4 * (encPair encBits encNat p).length + 10) ^ 2)
    (Q := fun p => 4 * (encPair encBits encNat p).length + 10)
    (B := fun p => 2 * (encPair encBits encNat p).length + 6)
    (fun p i _ => by
      obtain ⟨h1, h2⟩ := bitScan_le ((Turing.MultiTapeTM.frame p.1).take i) p.2 0 (by omega)
      have hpos_le := length_encNat_mono h1
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_singleton] at *
      exact Nat.pow_le_pow_left (by omega) 2)
    (fun p i _ => by
      obtain ⟨h1, h2⟩ := bitScan_le ((Turing.MultiTapeTM.frame p.1).take i) p.2 0 (by omega)
      have hpos_le := length_encNat_mono h1
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_singleton] at *
      omega)
    (fun p i _ => by
      obtain ⟨h1, h2⟩ := bitScan_le ((Turing.MultiTapeTM.frame p.1).take i) p.2 0 (by omega)
      have hpos_le := length_encNat_mono h1
      simp only [length_encPair, encUnary_apply, List.length_replicate] at *
      omega)
  refine (hfold.of_enc_eq (g := fun p : List Bool × ℕ => setupScan p.1 p.2) fun _ => rfl).mono
    1024 (fun p => ?_) (fun p => ?_)
  · set L := (encPair encBits encNat p).length
    have hfl : (Turing.MultiTapeTM.frame p.1).length ≤ L := by
      simp only [L, length_encPair, encBits_apply, length_frame]; omega
    dsimp only [encBits_apply]
    have h4L : 4 * L + 10 ≤ 14 * (L + 1) := by omega
    have hsq : (4 * L + 10) ^ 2 ≤ 196 * (L + 1) ^ 2 := by
      calc (4 * L + 10) ^ 2 ≤ (14 * (L + 1)) ^ 2 := Nat.pow_le_pow_left h4L 2
        _ = 196 * (L + 1) ^ 2 := by ring
    have hlin : (2 * L + 6) + (Turing.MultiTapeTM.frame p.1).length ≤ 10 * (L + 1) ^ 2 := by
      have h1 : (L + 1) ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
      omega
    have hmid : (4 * L + 10) ^ 2 + (2 * L + 6) + (Turing.MultiTapeTM.frame p.1).length ≤
        206 * (L + 1) ^ 2 := by omega
    have hprod : ((Turing.MultiTapeTM.frame p.1).length + 1) *
        ((4 * L + 10) ^ 2 + (2 * L + 6) + (Turing.MultiTapeTM.frame p.1).length) ≤
        206 * (L + 1) ^ 3 := by
      calc _ ≤ (L + 1) * (206 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) hmid
        _ = 206 * (L + 1) ^ 3 := by ring
    have hL3 : L ≤ (L + 1) ^ 3 :=
      (Nat.le_succ L).trans (Nat.le_self_pow (by decide) _)
    omega
  · set L := (encPair encBits encNat p).length
    have hfl : (Turing.MultiTapeTM.frame p.1).length ≤ L := by
      simp only [L, length_encPair, encBits_apply, length_frame]; omega
    dsimp only [encBits_apply]
    omega

private lemma iterNext_inO :
    ComputableInO iterNext (encPair encIterSt encBool) encIterSt
      (fun p => ((encPair encIterSt encBool p).length + 1) ^ 3)
      (fun p => (encPair encIterSt encBool p).length + 1) := by
  open ComputableInO in
  have hs := fst encIterSt encBool
  have hb := snd encIterSt encBool
  have hscan := bitScan_inO.comp (hs.snd'.snd'.snd'.prod hb)
  refine ((hs.fst'.prod (hs.snd'.fst'.prod (hs.snd'.snd'.fst'.prod hscan))).of_enc_eq
    (g := iterNext) fun _ => congrArg encIterSt rfl).mono 64 (fun p => ?_) (fun p => ?_)
  all_goals
    have hsub : (encPair (encPair encNat encUnary) encBool (p.1.2.2.2, p.2)).length ≤
        2 * (encPair encIterSt encBool p).length + 4 := by
      simp only [length_encPair, encBool_apply, List.length_singleton]; omega
    have hL1 : (encPair encIterSt encBool p).length ≤
        ((encPair encIterSt encBool p).length + 1) ^ 3 :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    have hsq : ((encPair (encPair encNat encUnary) encBool (p.1.2.2.2, p.2)).length + 1) ^ 2 ≤
        25 * ((encPair encIterSt encBool p).length + 1) ^ 3 := by
      have h5 : (encPair (encPair encNat encUnary) encBool (p.1.2.2.2, p.2)).length + 1 ≤
          5 * ((encPair encIterSt encBool p).length + 1) := by omega
      calc ((encPair (encPair encNat encUnary) encBool (p.1.2.2.2, p.2)).length + 1) ^ 2
          ≤ (5 * ((encPair encIterSt encBool p).length + 1)) ^ 2 := Nat.pow_le_pow_left h5 2
        _ = 25 * ((encPair encIterSt encBool p).length + 1) ^ 2 := by ring
        _ ≤ 25 * ((encPair encIterSt encBool p).length + 1) ^ 3 :=
          Nat.mul_le_mul_left 25 (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    omega

private lemma iterFst_inO :
    ComputableInO Prod.fst encIterSt (encPair eDesc eCfg)
      (fun s => (encIterSt s).length) (fun s => (encIterSt s).length) :=
  ComputableInO.fst _ _

private lemma iterSnd_inO :
    ComputableInO Prod.snd encIterSt
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encPair (encPair (encPair encBits encBits) encNat) (encPair encNat encUnary)))
      (fun s => (encIterSt s).length) (fun s => (encIterSt s).length) :=
  ComputableInO.snd _ _

private lemma iterSym_inO :
    ComputableInO iterSym encIterSt eSym
      (fun s => (encIterSt s).length + 1) (fun s => (encIterSt s).length + 1) := by
  open ComputableInO in
  have hcfg := iterFst_inO.snd'
  have hsc := iterSnd_inO.snd'.snd'
  have hcnt := hsc.fst'
  have hcur := hsc.snd'
  have hcurPos : ComputableInO (fun s : IterSt => (s.1.2).inputPos) encIterSt encNat
      (fun s => (encIterSt s).length) (fun s => (encIterSt s).length) :=
    (hcfg.of_enc_eq (encC := eCfgFields)
      (g := fun s : IterSt => ((s.1.2).state, (s.1.2).inputPos, (s.1.2).workTapes))
      fun _ => rfl).snd'.fst'
  have hpos0 := ComputableInO.natIsZero.comp_linear hcurPos
  have hcnt0 := ComputableInO.natIsZero.comp_linear hcnt
  have hsymNoneCond :=
    ((ComputableInDegree.of_finite (encIn := encPair encBool encBool) (encMid := encBool)
      fun b : Bool × Bool => b.1 || !b.2).inO_one).comp_linear (hpos0.prod hcnt0)
  exact (((hsymNoneCond.ite (constZero none)
    (((ComputableInDegree.optionSome (enc₁ := encUnary) (enc := eSym)).inO_one).comp_linear
      hcur)).of_enc_eq (encC := eSym) (g := iterSym) fun s => by
      dsimp only [iterSym, Function.comp_apply]; split_ifs <;> simp_all)).mono 16
    (fun s => by dsimp only [Function.comp_apply]; split_ifs <;> omega)
    (fun s => by dsimp only [Function.comp_apply]; split_ifs <;> omega)

private lemma iterBranchIdle_inO :
    ComputableInO iterBranchIdle encIterSt encIterSt
      (fun s => ((encIterSt s).length + 1) ^ 4)
      (fun s => (encIterSt s).length + 1) := by
  open ComputableInO in
  have hdc := iterFst_inO
  have hd := hdc.fst'
  have hcfg := hdc.snd'
  have hrest := iterSnd_inO
  have hcnts := hrest.fst'
  have hmemBlk := hrest.snd'.fst'
  have hmem := hmemBlk.fst'.fst'
  have hcurPos : ComputableInO (fun s : IterSt => (s.1.2).inputPos) encIterSt encNat
      (fun s => (encIterSt s).length) (fun s => (encIterSt s).length) :=
    (hcfg.of_enc_eq (encC := eCfgFields)
      (g := fun s : IterSt => ((s.1.2).state, (s.1.2).inputPos, (s.1.2).workTapes))
      fun _ => rfl).snd'.fst'
  have hscanIdle := setupScan_inO.comp (hmem.prod hcurPos)
  have hbranch := (hd.prod hcfg).prod (hcnts.prod (hmemBlk.prod hscanIdle))
  refine (hbranch.of_enc_eq (encC := encIterSt) (g := iterBranchIdle)
    fun _ => congrArg encIterSt rfl).mono 128 (fun s => ?_) (fun s => ?_)
  all_goals
    set L := (encIterSt s).length
    have hmem_len : s.2.2.1.1.1.length ≤ L := by
      simp only [L, length_encPair, encBits_apply]; omega
    have hpos_len : (encNat s.1.2.inputPos).length ≤ L := by
      simp only [L, length_encPair, eCfg_apply]; omega
    have hpair_len : (encPair encBits encNat (s.2.2.1.1.1, s.1.2.inputPos)).length ≤
        3 * (L + 1) := by
      rw [length_encPair, encBits_apply]; dsimp only; omega
    have hcube := (pow3_linear_le (c := 3) (L := L) hpair_len).trans
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega : 3 ≤ 4)))
    have hL1 : L + 1 ≤ (L + 1) ^ 4 := Nat.le_self_pow (by decide) _
    dsimp only [Function.comp_apply] at *
    omega

private lemma iterBranchStep_inO :
    ComputableInO iterBranchStep encIterSt encIterSt
      (fun s => ((encIterSt s).length + 1) ^ 4)
      (fun s => (encIterSt s).length + 1) := by
  open ComputableInO in
  have hdc := iterFst_inO
  have hd := hdc.fst'
  have hrest := iterSnd_inO
  have hcnts := hrest.fst'
  have hremR := hcnts.fst'.fst'
  have hremS := hcnts.fst'.snd'
  have htB := hcnts.snd'.fst'
  have hremCap := hcnts.snd'.snd'
  have hmemBlk := hrest.snd'.fst'
  have hmem := hmemBlk.fst'.fst'
  have hacc := hmemBlk.fst'.snd'
  have hmB := hmemBlk.snd'
  have hstp : ComputableInO (fun s : IterSt => stepWith s.1.1 s.1.2 (iterSym s))
      encIterSt (encPair eCfg eSym)
      (fun s => ((encIterSt s).length + 1) ^ 3) (fun s => (encIterSt s).length + 1) := by
    refine (stepWith_inO.comp (hdc.prod iterSym_inO)).mono 512 (fun s => ?_) (fun s => ?_)
    all_goals
      have hw := wTime_le' (s.1, iterSym s)
      have hctx : (eWCtx (s.1, iterSym s)).length ≤
          4 * ((encIterSt s).length + 1) := by
        have hsyml : (eSym (iterSym s)).length ≤ s.2.2.2.2 + 1 := by
          dsimp only [iterSym]; split_ifs <;> simp
        simp only [encIterSt, length_encPair, encUnary_apply, List.length_replicate] at hsyml ⊢
        omega
      have hcube := pow3_linear_le (x := (eWCtx (s.1, iterSym s)).length)
        (c := 4) (L := (encIterSt s).length) hctx
      have hL1 : (encIterSt s).length + 1 ≤ ((encIterSt s).length + 1) ^ 3 :=
        Nat.le_self_pow (by decide) _
      have hw2 := hw.trans (Nat.mul_le_mul_left 2 hcube)
      omega
  have hstpCfg := hstp.fst'
  have hstpOut := hstp.snd'
  have hstpPos : ComputableInO (fun s : IterSt => (stepWith s.1.1 s.1.2 (iterSym s)).1.inputPos)
      encIterSt encNat
      (fun s => ((encIterSt s).length + 1) ^ 3) (fun s => (encIterSt s).length + 1) :=
    (hstpCfg.of_enc_eq (encC := eCfgFields)
      (g := fun s : IterSt =>
        let c := (stepWith s.1.1 s.1.2 (iterSym s)).1
        (c.state, c.inputPos, c.workTapes)) fun _ => rfl).snd'.fst'
  have hhasOut := ((ComputableInDegree.isSome encUnary).inO_one).comp_linear hstpOut
  have houtVal := ((ComputableInDegree.getD (enc₁ := encUnary) (enc := eSym) 0).inO_one).comp_linear
    hstpOut
  let eqOneT : Transducer Bool (Fin 3) :=
    { q₀ := 0
      step := fun q _ => if q = 0 then (1, []) else (2, [])
      final := fun q => [q == 1]
      length_step_le := fun q _ => by split_ifs <;> simp
      length_final_le := fun _ => by simp }
  have heqOne_run : ∀ n : ℕ, eqOneT.run 0 (encUnary n) = encBool (n == 1) := fun n => by
    rcases n with _ | _ | m
    · rfl
    · rfl
    · have h2 : ∀ k, eqOneT.run 2 (List.replicate k true) = [false] := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          have hs : eqOneT.step 2 true = (2, []) := rfl
          rw [List.replicate_succ, Transducer.run_cons, hs, List.nil_append, ih]
      have hs0 : eqOneT.step 0 true = (1, []) := rfl
      have hs1 : eqOneT.step 1 true = (2, []) := rfl
      rw [encUnary_apply, List.replicate_succ, List.replicate_succ,
        Transducer.run_cons, hs0, List.nil_append,
        Transducer.run_cons, hs1, List.nil_append, h2 m]
      rfl
  have heqOne_inO : ComputableInO (fun n : ℕ => n == 1) encUnary encBool
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
    of_linear (.of_transducer eqOneT fun n => (heqOne_run n).symm)
  have houtIsOne : ComputableInO
      (fun s : IterSt => [(stepWith s.1.1 s.1.2 (iterSym s)).2.getD 0 == 1])
      encIterSt encBits
      (fun s => ((encIterSt s).length + 1) ^ 3) (fun s => (encIterSt s).length + 1) :=
    ((heqOne_inO.comp_linear houtVal).of_enc_eq (encC := encBits)
      (g := fun s : IterSt => [(stepWith s.1.1 s.1.2 (iterSym s)).2.getD 0 == 1])
      fun _ => by simp [encBool_apply, encBits_apply])
  have hcapNz :=
    (((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
      Bool.not).inO_one).comp_linear (ComputableInO.natIsZero.comp_linear hremCap))
  have haccApp := ComputableInO.append (encOut := encBits) hacc houtIsOne fun _ => rfl
  let newAccFn : IterSt → List Bool := fun s =>
    match (stepWith s.1.1 s.1.2 (iterSym s)).2 with
    | none => s.2.2.1.1.2
    | some sym => if s.2.1.2.2 ≠ 0 then s.2.2.1.1.2 ++ [sym == 1] else s.2.2.1.1.2
  have hnewAcc : ComputableInO newAccFn encIterSt encBits
      (fun s => ((encIterSt s).length + 1) ^ 3) (fun s => (encIterSt s).length + 1) := by
    have hraw := (hhasOut.ite (hcapNz.ite haccApp hacc) hacc).of_enc_eq (encC := encBits)
      (g := newAccFn) fun s => by
      dsimp only [newAccFn, Function.comp_apply]
      have haux : ∀ o : Option ℕ,
          encBits (match o with
            | none => s.2.2.1.1.2
            | some sym => if s.2.1.2.2 ≠ 0 then s.2.2.1.1.2 ++ [sym == 1] else s.2.2.1.1.2) =
          encBits (if o.isSome = true then
            if (!decide (s.2.1.2.2 = 0)) = true then
              Append.append (encBits s.2.2.1.1.2) (encBits [o.getD 0 == 1])
            else s.2.2.1.1.2
          else s.2.2.1.1.2) := fun o => by
        cases o with
        | none => rfl
        | some sym =>
          dsimp only
          by_cases hc : s.2.1.2.2 = 0
          · simp [hc]
          · simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, Option.isSome_some,
              decide_false, Bool.not_false, Option.getD_some, encBits_apply]
            rfl
      exact haux (stepWith s.1.1 s.1.2 (iterSym s)).2
    refine hraw.mono 16 (fun s => ?_) (fun s => ?_)
    all_goals
      have hL1 : (encIterSt s).length + 1 ≤ ((encIterSt s).length + 1) ^ 3 :=
        Nat.le_self_pow (by decide) _
      dsimp only [Function.comp_apply]
      split_ifs <;> omega
  let newCapFn : IterSt → ℕ := fun s =>
    match (stepWith s.1.1 s.1.2 (iterSym s)).2 with
    | none => s.2.1.2.2
    | some _ => s.2.1.2.2 - 1
  have hnewCap : ComputableInO newCapFn encIterSt encNat
      (fun s => ((encIterSt s).length + 1) ^ 3) (fun s => (encIterSt s).length + 1) := by
    have hraw := (hhasOut.ite (ComputableInO.natPred.comp hremCap) hremCap).of_enc_eq
      (encC := encNat) (g := newCapFn) fun s => by
        dsimp only [newCapFn, Function.comp_apply]
        have haux : ∀ o : Option ℕ,
            encNat (match o with | none => s.2.1.2.2 | some _ => s.2.1.2.2 - 1) =
            encNat (if o.isSome = true then s.2.1.2.2 - 1 else s.2.1.2.2) := fun o => by
          cases o <;> rfl
        exact haux (stepWith s.1.1 s.1.2 (iterSym s)).2
    refine hraw.mono 16 (fun s => ?_) (fun s => ?_)
    all_goals
      have hcap_len : (encNat s.2.1.2.2).length ≤ (encIterSt s).length := by
        simp only [length_encPair]; omega
      have hsq : ((encNat s.2.1.2.2).length + 1) ^ 2 ≤ ((encIterSt s).length + 1) ^ 3 :=
        (Nat.pow_le_pow_left (Nat.add_le_add_right hcap_len 1) 2).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      have hL1 : (encIterSt s).length + 1 ≤ ((encIterSt s).length + 1) ^ 3 :=
        Nat.le_self_pow (by decide) _
      dsimp only [Function.comp_apply]
      split_ifs <;> omega
  have hscanStep := setupScan_inO.comp (hmem.prod hstpPos)
  have hremS_pred : ComputableInO (fun s : IterSt => s.2.1.1.2 - 1) encIterSt encNat
      (fun s => ((encIterSt s).length + 1) ^ 2) (fun s => (encIterSt s).length + 1) :=
    (ComputableInO.natPred.comp hremS).mono 4
      (fun s => by
        have hlen : (encNat s.2.1.1.2).length ≤ (encIterSt s).length := by
          simp only [length_encPair]; omega
        have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 2
        have hL1 : (encIterSt s).length ≤ ((encIterSt s).length + 1) ^ 2 :=
          (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
        omega)
      (fun s => by
        have : (encNat s.2.1.1.2).length ≤ (encIterSt s).length := by
          simp only [length_encPair]; omega
        omega)
  have hbranch :=
    (hd.prod hstpCfg).prod
      ((((hremR.prod hremS_pred).prod (htB.prod hnewCap))).prod
        (((hmem.prod hnewAcc).prod hmB).prod hscanStep))
  have ⟨c_p1, hcp1⟩ := hstpPos.length_le
  let K : ℕ := 2 * c_p1 + 4
  let c_end : ℕ := 2 * (K + 1) ^ 3 + 64
  refine (hbranch.of_enc_eq (g := iterBranchStep) fun _ => congrArg encIterSt rfl).mono c_end
    (fun s => ?_) (fun s => ?_)
  all_goals
    set L := (encIterSt s).length
    have hmem_len : s.2.2.1.1.1.length ≤ L := by
      simp only [L, length_encPair, encBits_apply]; omega
    have hp1 : (encNat (stepWith s.1.1 s.1.2 (iterSym s)).1.inputPos).length ≤
        2 * c_p1 * (L + 1) := (hcp1 s).trans (by
      have : L + 1 + 1 ≤ 2 * (L + 1) := by omega
      calc c_p1 * (L + 1 + 1) ≤ c_p1 * (2 * (L + 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * c_p1 * (L + 1) := by ring)
    have hK1 : (encPair encBits encNat
        (s.2.2.1.1.1, (stepWith s.1.1 s.1.2 (iterSym s)).1.inputPos)).length ≤ K * (L + 1) := by
      rw [length_encPair, encBits_apply]
      dsimp only [K]
      have : (2 * c_p1 + 4) * (L + 1) = 2 * c_p1 * (L + 1) + 4 * (L + 1) := by ring
      omega
    have hL1 : L + 1 ≤ (L + 1) ^ 4 := Nat.le_self_pow (by decide) _
    have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega)
    have hL3 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega)
    have hsc_cube : ((encPair encBits encNat
        (s.2.2.1.1.1, (stepWith s.1.1 s.1.2 (iterSym s)).1.inputPos)).length + 1) ^ 3 ≤
        (K + 1) ^ 3 * (L + 1) ^ 4 :=
      (pow3_linear_le hK1).trans (Nat.mul_le_mul_left _ hL3)
    have hK_le : K + 32 ≤ c_end := by
      have : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by decide) _
      dsimp only [c_end]; omega
    have hsp_rhs : K * (L + 1) + 32 * (L + 1) ≤ c_end * (L + 1 + 1) := by
      calc K * (L + 1) + 32 * (L + 1) = (K + 32) * (L + 1) := by ring
        _ ≤ c_end * (L + 1) := Nat.mul_le_mul_right _ hK_le
        _ ≤ c_end * (L + 1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have htm_rhs : 2 * ((K + 1) ^ 3 * (L + 1) ^ 4) + 64 * (L + 1) ^ 4 ≤
        c_end * ((L + 1) ^ 4 + 1) := by
      calc 2 * ((K + 1) ^ 3 * (L + 1) ^ 4) + 64 * (L + 1) ^ 4
          = c_end * (L + 1) ^ 4 := by dsimp only [c_end]; ring
        _ ≤ c_end * ((L + 1) ^ 4 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    dsimp only [Function.comp_apply] at *
    omega

private lemma iterBranchReset_inO :
    ComputableInO iterBranchReset encIterSt encIterSt
      (fun s => ((encIterSt s).length + 1) ^ 4)
      (fun s => (encIterSt s).length + 1) := by
  open ComputableInO in
  have hd := iterFst_inO.fst'
  have hrest := iterSnd_inO
  have hcnts := hrest.fst'
  have hremR := hcnts.fst'.fst'
  have htB := hcnts.snd'.fst'
  have hmemBlk := hrest.snd'.fst'
  have hacc := hmemBlk.fst'.snd'
  have hmB := hmemBlk.snd'
  have hinitC := init_inO.comp hd
  have hinitPos : ComputableInO (fun s : IterSt => (Universal.init s.1.1).inputPos)
      encIterSt encNat
      (fun s => ((encIterSt s).length + 1) ^ 2) (fun s => (encIterSt s).length + 1) :=
    ((hinitC.of_enc_eq (encC := eCfgFields)
      (g := fun s : IterSt =>
        let c := Universal.init s.1.1
        (c.state, c.inputPos, c.workTapes)) fun _ => rfl).snd'.fst').mono 4
      (fun s => by
        have hd_l : (eDesc s.1.1).length ≤ (encIterSt s).length := by
          simp only [length_encPair]; omega
        have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hd_l 1) 2
        have hlin : (encIterSt s).length ≤ ((encIterSt s).length + 1) ^ 2 :=
          (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
        omega)
      (fun s => by
        have hd_l : (eDesc s.1.1).length ≤ (encIterSt s).length := by
          simp only [length_encPair]; omega
        omega)
  have hremR_pred : ComputableInO (fun s : IterSt => s.2.1.1.1 - 1) encIterSt encNat
      (fun s => ((encIterSt s).length + 1) ^ 2) (fun s => (encIterSt s).length + 1) :=
    (ComputableInO.natPred.comp hremR).mono 4
      (fun s => by
        have hlen : (encNat s.2.1.1.1).length ≤ (encIterSt s).length := by
          simp only [length_encPair]; omega
        have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 2
        have hL1 : (encIterSt s).length ≤ ((encIterSt s).length + 1) ^ 2 :=
          (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
        omega)
      (fun s => by
        have : (encNat s.2.1.1.1).length ≤ (encIterSt s).length := by
          simp only [length_encPair]; omega
        omega)
  have hscanReset := setupScan_inO.comp (hacc.prod hinitPos)
  have hbranch :=
    (hd.prod hinitC).prod
      ((((hremR_pred.prod htB).prod (htB.prod hmB))).prod
        (((hacc.prod (constZero (encMid := encBits) [])).prod hmB).prod hscanReset))
  have ⟨c_p2, hcp2⟩ := hinitPos.length_le
  let K : ℕ := 2 * c_p2 + 4
  let c_end : ℕ := 2 * (K + 1) ^ 3 + 64
  refine (hbranch.of_enc_eq (encC := encIterSt) (g := iterBranchReset)
    fun _ => congrArg encIterSt rfl).mono c_end (fun s => ?_) (fun s => ?_)
  all_goals
    set L := (encIterSt s).length
    have hd_len : (eDesc s.1.1).length ≤ L := by simp only [L, length_encPair]; omega
    have hacc_len : s.2.2.1.1.2.length ≤ L := by
      simp only [L, length_encPair, encBits_apply]; omega
    have hp2 : (encNat (Universal.init s.1.1).inputPos).length ≤ 2 * c_p2 * (L + 1) :=
      (hcp2 s).trans (by
        have : L + 1 + 1 ≤ 2 * (L + 1) := by omega
        calc c_p2 * (L + 1 + 1) ≤ c_p2 * (2 * (L + 1)) := Nat.mul_le_mul_left _ this
          _ = 2 * c_p2 * (L + 1) := by ring)
    have hK2 : (encPair encBits encNat
        (s.2.2.1.1.2, (Universal.init s.1.1).inputPos)).length ≤ K * (L + 1) := by
      rw [length_encPair, encBits_apply]
      dsimp only [K]
      have : (2 * c_p2 + 4) * (L + 1) = 2 * c_p2 * (L + 1) + 4 * (L + 1) := by ring
      omega
    have hL1 : L + 1 ≤ (L + 1) ^ 4 := Nat.le_self_pow (by decide) _
    have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega)
    have hL3 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega : 0 < L + 1) (by omega)
    have hhd_sq : ((eDesc s.1.1).length + 1) ^ 2 ≤ (L + 1) ^ 4 :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right hd_len 1) 2).trans hL2
    have hsc_cube : ((encPair encBits encNat
        (s.2.2.1.1.2, (Universal.init s.1.1).inputPos)).length + 1) ^ 3 ≤
        (K + 1) ^ 3 * (L + 1) ^ 4 :=
      (pow3_linear_le hK2).trans (Nat.mul_le_mul_left _ hL3)
    have hK_le : K + 32 ≤ c_end := by
      have : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by decide) _
      dsimp only [c_end]; omega
    have hsp_rhs : K * (L + 1) + 32 * (L + 1) ≤ c_end * (L + 1 + 1) := by
      calc K * (L + 1) + 32 * (L + 1) = (K + 32) * (L + 1) := by ring
        _ ≤ c_end * (L + 1) := Nat.mul_le_mul_right _ hK_le
        _ ≤ c_end * (L + 1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have htm_rhs : 2 * ((K + 1) ^ 3 * (L + 1) ^ 4) + 64 * (L + 1) ^ 4 ≤
        c_end * ((L + 1) ^ 4 + 1) := by
      calc 2 * ((K + 1) ^ 3 * (L + 1) ^ 4) + 64 * (L + 1) ^ 4
          = c_end * (L + 1) ^ 4 := by dsimp only [c_end]; ring
        _ ≤ c_end * ((L + 1) ^ 4 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    dsimp only [Function.comp_apply] at *
    omega

private lemma iterEnd_inO :
    ComputableInO iterEnd encIterSt encIterSt
      (fun s => ((encIterSt s).length + 1) ^ 4)
      (fun s => (encIterSt s).length + 1) := by
  open ComputableInO in
  have hcnts := iterSnd_inO.fst'
  have hremR := hcnts.fst'.fst'
  have hremS := hcnts.fst'.snd'
  have hremR0 := ComputableInO.natIsZero.comp_linear hremR
  have hremSNz :=
    (((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
      Bool.not).inO_one).comp_linear (ComputableInO.natIsZero.comp_linear hremS))
  have hfull := hremR0.ite iterBranchIdle_inO (hremSNz.ite iterBranchStep_inO iterBranchReset_inO)
  refine (hfull.of_enc_eq (encC := encIterSt) (g := iterEnd) fun s => congrArg encIterSt ?_).mono 8
    (fun s => ?_) (fun s => ?_)
  · dsimp only [iterEnd, Function.comp_apply]
    by_cases hr : s.2.1.1.1 = 0
    · simp [hr]
    · by_cases hs : s.2.1.1.2 = 0 <;> simp [hr, hs]
  all_goals
    have hL1 : (encIterSt s).length + 1 ≤ ((encIterSt s).length + 1) ^ 4 :=
      Nat.le_self_pow (by decide) _
    dsimp only [Function.comp_apply]
    split_ifs <;> omega

private lemma iterCont_inO :
    ComputableInO iterCont encIterSt encBool
      (fun s => (encIterSt s).length + 1) (fun s => (encIterSt s).length + 1) := by
  open ComputableInO in
  have hremR := iterSnd_inO.fst'.fst'.fst'
  have hnz :=
    (((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
      Bool.not).inO_one).comp_linear (ComputableInO.natIsZero.comp_linear hremR))
  refine (hnz.of_enc_eq (encC := encBool) (g := iterCont) fun s => ?_).mono 4
    (fun _ => by omega) (fun _ => by omega)
  dsimp only [iterCont, Function.comp_apply]
  rcases Nat.eq_zero_or_pos s.2.1.1.1 with h0 | hp
  · simp [h0]
  · simp [hp, hp.ne']

private lemma iterFinish_inO :
    ComputableInO iterFinish encIterSt encBits
      (fun s => (encIterSt s).length + 1) (fun s => (encIterSt s).length + 1) :=
  (iterSnd_inO.snd'.fst'.fst'.fst'.of_enc_eq (encC := encBits)
    (g := iterFinish) fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)

private lemma iter_final_time_le (c_fold D_len tInitA lenA SA lMaxA E PA roundsA tBoundA LB : ℕ)
    (hLB_pos : 1 ≤ LB) (hD_pos : 1 ≤ D_len) (hS_le : SA + 1 ≤ 2 * LB)
    (hlMax_eq : lMaxA = 512 * (D_len * LB)) (hlast : E ≤ lMaxA)
    (hP_le : PA - 1 + 1 ≤ roundsA * (tBoundA + 1) + 2) :
    c_fold * ((tInitA + lenA + (SA + 1) ^ 3 + (E + 1)) +
      (PA - 1 + 1) * (lenA + (lenA + 1) * (20 * (lMaxA + 2) ^ 4 + lMaxA + 1))) ≤
    (c_fold * (8192 * D_len) ^ 4 + 1) *
      (tInitA + (roundsA * (tBoundA + 1) + 2) * (lenA + 1) * LB ^ 4) := by
  have hlMax_le : lMaxA + 2 ≤ 1024 * D_len * LB := by
    have : 1 ≤ D_len * LB := Nat.mul_pos hD_pos hLB_pos
    have : 1024 * D_len * LB = 1024 * (D_len * LB) := by ring
    omega
  set M4 : ℕ := (1024 * D_len) ^ 4 * LB ^ 4
  have hM4_pos : 1 ≤ M4 :=
    Nat.mul_pos (Nat.one_le_pow 4 _ (by omega)) (Nat.one_le_pow 4 _ hLB_pos)
  have hpow4 : (lMaxA + 2) ^ 4 ≤ M4 := by
    calc (lMaxA + 2) ^ 4 ≤ (1024 * D_len * LB) ^ 4 := Nat.pow_le_pow_left hlMax_le 4
      _ = M4 := by dsimp [M4]; ring
  have hS3 : (SA + 1) ^ 3 ≤ 8 * M4 := by
    have h1 : (SA + 1) ^ 3 ≤ 8 * LB ^ 4 := by
      calc (SA + 1) ^ 3 ≤ (2 * LB) ^ 3 := Nat.pow_le_pow_left hS_le 3
        _ = 8 * LB ^ 3 := by ring
        _ ≤ 8 * LB ^ 4 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hLB_pos (by omega))
    have h2 : LB ^ 4 ≤ M4 := Nat.le_mul_of_pos_left _ (Nat.one_le_pow 4 _ (by omega))
    exact h1.trans (Nat.mul_le_mul_left 8 h2)
  have hlMax_M4 : lMaxA + 2 ≤ M4 :=
    (Nat.le_self_pow (n := 4) (by decide) (lMaxA + 2)).trans hpow4
  have hlast_M4 : E + 1 ≤ M4 := (by omega : E + 1 ≤ lMaxA + 2).trans hlMax_M4
  have h20 : 20 * (lMaxA + 2) ^ 4 + lMaxA + 1 ≤ 21 * M4 := by
    have := Nat.mul_le_mul_left 20 hpow4
    omega
  set Q_fac := (roundsA * (tBoundA + 1) + 2) * (lenA + 1)
  have hQ_ge2 : 2 ≤ Q_fac := by
    dsimp only [Q_fac]
    calc 2 = 2 * 1 := by omega
      _ ≤ (roundsA * (tBoundA + 1) + 2) * (lenA + 1) :=
        Nat.mul_le_mul (by omega) (Nat.succ_pos _)
  have hpass_term : (PA - 1 + 1) * (lenA + (lenA + 1) * (20 * (lMaxA + 2) ^ 4 + lMaxA + 1)) ≤
      22 * Q_fac * M4 := by
    have h_in : lenA + (lenA + 1) * (20 * (lMaxA + 2) ^ 4 + lMaxA + 1) ≤
        (lenA + 1) * (22 * M4) := by
      calc lenA + (lenA + 1) * (20 * (lMaxA + 2) ^ 4 + lMaxA + 1)
          ≤ (lenA + 1) * 1 + (lenA + 1) * (21 * M4) :=
            Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ h20)
        _ = (lenA + 1) * (1 + 21 * M4) := by ring
        _ ≤ (lenA + 1) * (22 * M4) := Nat.mul_le_mul_left _ (by omega)
    calc _ ≤ (roundsA * (tBoundA + 1) + 2) * ((lenA + 1) * (22 * M4)) :=
          Nat.mul_le_mul hP_le h_in
      _ = 22 * Q_fac * M4 := by dsimp [Q_fac]; ring
  have hinit_extra : lenA + (SA + 1) ^ 3 + (E + 1) ≤ 10 * Q_fac * M4 := by
    have ha_le : lenA ≤ Q_fac * M4 := by
      have h1 : lenA ≤ Q_fac := by
        dsimp only [Q_fac]
        calc lenA ≤ 1 * (lenA + 1) := by omega
          _ ≤ (roundsA * (tBoundA + 1) + 2) * (lenA + 1) := Nat.mul_le_mul_right _ (by omega)
      exact h1.trans (Nat.le_mul_of_pos_right _ hM4_pos)
    have h9 : (SA + 1) ^ 3 + (E + 1) ≤ 9 * Q_fac * M4 := by
      calc _ ≤ 9 * M4 := by omega
        _ = 9 * 1 * M4 := by ring
        _ ≤ 9 * Q_fac * M4 := Nat.mul_le_mul_right M4 (Nat.mul_le_mul_left 9 (by omega))
    nlinarith
  have hK4 : 32 * (1024 * D_len) ^ 4 ≤ (8192 * D_len) ^ 4 := by
    have : (8192 * D_len) ^ 4 = 4096 * (1024 * D_len) ^ 4 := by ring
    omega
  have hmain : (tInitA + lenA + (SA + 1) ^ 3 + (E + 1)) +
      (PA - 1 + 1) * (lenA + (lenA + 1) * (20 * (lMaxA + 2) ^ 4 + lMaxA + 1)) ≤
      (8192 * D_len) ^ 4 * (tInitA + Q_fac * LB ^ 4) := by
    have hK_pos : 1 ≤ (8192 * D_len) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    have ht_scale : tInitA ≤ (8192 * D_len) ^ 4 * tInitA := Nat.le_mul_of_pos_left _ hK_pos
    have h32 : 32 * Q_fac * M4 ≤ (8192 * D_len) ^ 4 * (Q_fac * LB ^ 4) := by
      calc 32 * Q_fac * M4 = (32 * (1024 * D_len) ^ 4) * (Q_fac * LB ^ 4) := by dsimp [M4]; ring
        _ ≤ (8192 * D_len) ^ 4 * (Q_fac * LB ^ 4) := Nat.mul_le_mul_right _ hK4
    have hdistrib : (8192 * D_len) ^ 4 * (tInitA + Q_fac * LB ^ 4) =
        (8192 * D_len) ^ 4 * tInitA + (8192 * D_len) ^ 4 * (Q_fac * LB ^ 4) := by ring
    nlinarith
  calc c_fold * ((tInitA + lenA + (SA + 1) ^ 3 + (E + 1)) +
        (PA - 1 + 1) * (lenA + (lenA + 1) * (20 * (lMaxA + 2) ^ 4 + lMaxA + 1)))
      ≤ c_fold * ((8192 * D_len) ^ 4 * (tInitA + Q_fac * LB ^ 4)) :=
        Nat.mul_le_mul_left c_fold hmain
    _ = (c_fold * (8192 * D_len) ^ 4) * (tInitA + Q_fac * LB ^ 4) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (c_fold * (8192 * D_len) ^ 4 + 1) * (tInitA + Q_fac * LB ^ 4) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)

private lemma iter_final_space_le (c_fold D_len SA lMaxA E LB : ℕ)
    (hLB_pos : 1 ≤ LB) (hD_pos : 1 ≤ D_len) (hS_le : SA + 1 ≤ 2 * LB)
    (hlMax_eq : lMaxA = 512 * (D_len * LB)) (hlast : E ≤ lMaxA) :
    c_fold * (SA + 1 + (E + 1) + 6 * (lMaxA + 2) + lMaxA + 1) ≤
      (c_fold * (8192 * D_len) ^ 4 + 1) * LB := by
  have h1 : 1 ≤ D_len * LB := Nat.mul_pos hD_pos hLB_pos
  have h2 : LB ≤ D_len * LB := Nat.le_mul_of_pos_left _ hD_pos
  have h8192 : (8192 * D_len) * LB = 8192 * (D_len * LB) := by ring
  have hlin : SA + 1 + (E + 1) + 6 * (lMaxA + 2) + lMaxA + 1 ≤ (8192 * D_len) * LB := by omega
  have hD_pow : 8192 * D_len ≤ (8192 * D_len) ^ 4 :=
    Nat.le_self_pow (n := 4) (by decide) (8192 * D_len)
  calc c_fold * (SA + 1 + (E + 1) + 6 * (lMaxA + 2) + lMaxA + 1)
      ≤ c_fold * ((8192 * D_len) * LB) := Nat.mul_le_mul_left c_fold hlin
    _ ≤ c_fold * ((8192 * D_len) ^ 4 * LB) :=
        Nat.mul_le_mul_left c_fold (Nat.mul_le_mul_right LB hD_pow)
    _ = (c_fold * (8192 * D_len) ^ 4) * LB := (Nat.mul_assoc _ _ _).symm
    _ ≤ (c_fold * (8192 * D_len) ^ 4 + 1) * LB := Nat.mul_le_mul_right LB (Nat.le_succ _)

/-- **Small-space multi-round iteration with read-only input**: iterates
`fun mem => step (mem, a)` for `rounds a` rounds from `initMem a` in simultaneous polynomial time
and `O(S a + sMax a + memBound a + log |encA a|)` work-tape space, without ever copying `encA a`. -/
theorem computableInTimeAndSpace_iterateWithInput {α : Type} {encA : α ↪ List Bool}
    {initMem : α → List Bool} {step : List Bool × α → List Bool}
    {rounds tBound memBound tInit S : α → ℕ} {tStep sStep : List Bool × α → ℕ}
    {sMax : α → ℕ}
    (hrounds : ComputableInO rounds encA encNat tInit S)
    (htBound : ComputableInO tBound encA encNat tInit S)
    (hmemBound : ComputableInO memBound encA encNat tInit S)
    (hinit : ComputableInO initMem encA encBits tInit S)
    (hstep : ComputableInTimeAndSpace step (encPair encBits encA) encBits tStep sStep)
    (htBound_ge : ∀ a, ∀ k < rounds a,
      tStep ((fun m => step (m, a))^[k] (initMem a), a) ≤ tBound a)
    (hinit_len : ∀ a, (initMem a).length ≤ memBound a)
    (htraj_len : ∀ a, ∀ k < rounds a,
      (step ((fun m => step (m, a))^[k] (initMem a), a)).length ≤ memBound a)
    (htraj_space : ∀ a, ∀ k < rounds a,
      sStep ((fun m => step (m, a))^[k] (initMem a), a) ≤ sMax a) :
    ∃ c : ℕ,
      ComputableInTimeAndSpace
        (fun a => (fun m => step (m, a))^[rounds a] (initMem a)) encA encBits
        (fun a => c * (tInit a + (rounds a * (tBound a + 1) + 2) * ((encA a).length + 1) *
          (S a + sMax a + memBound a + (encNat (rounds a + 1)).length +
            (encNat (tBound a + 1)).length + (encNat (memBound a + 1)).length +
            (encNat ((encA a).length + 1)).length + 1) ^ 4))
        (fun a => c * (S a + sMax a + memBound a + (encNat (rounds a + 1)).length +
          (encNat (tBound a + 1)).length + (encNat (memBound a + 1)).length +
          (encNat ((encA a).length + 1)).length + 1)) := by
  obtain ⟨k_s, Q_s, hfin_s, tm_s, htm_s⟩ := hstep
  let := Fintype.ofFinite Q_s
  obtain ⟨eQ, heQ⟩ := Countable.exists_injective_nat Q_s
  set d : Desc := Universal.desc ⟨eQ, heQ⟩ eBit tm_s
  let startSt : α → IterSt := fun a =>
    let c0 := Universal.init d
    ((d, c0), ((rounds a, tBound a), (tBound a, memBound a)),
      ((initMem a, []), memBound a), setupScan (initMem a) c0.inputPos)
  have hstart_inO : ComputableInO startSt encA encIterSt
      (fun a => tInit a + (encA a).length + (S a + 1) ^ 3)
      (fun a => S a + 1) := by
    open ComputableInO in
    have hd_c := constZero (encIn := encA) (encMid := eDesc) d
    have hc0 := constZero (encIn := encA) (encMid := eCfg) (Universal.init d)
    have hp0 := constZero (encIn := encA) (encMid := encNat) (Universal.init d).inputPos
    have hnil := constZero (encIn := encA) (encMid := encBits) ([] : List Bool)
    have hsc0 := setupScan_inO.comp (hinit.prod hp0)
    have hall := (hd_c.prod hc0).prod
      (((hrounds.prod htBound).prod (htBound.prod hmemBound)).prod
        (((hinit.prod hnil).prod hmemBound).prod hsc0))
    have ⟨c_i, hci⟩ := hinit.length_le
    let P0 : ℕ := (encNat (Universal.init d).inputPos).length
    let K_i : ℕ := 2 * c_i + P0 + 4
    let c_st : ℕ := (K_i + 1) ^ 3 + 64
    refine (hall.of_enc_eq (encC := encIterSt) (g := startSt)
      fun _ => congrArg encIterSt rfl).mono c_st (fun a => ?_) (fun a => ?_)
    all_goals
      have hi : (initMem a).length ≤ c_i * (S a + 1) := hci a
      have hlin : 2 * (initMem a).length + 1 + P0 ≤ K_i * (S a + 1) := by
        dsimp only [K_i]
        have : (2 * c_i + P0 + 4) * (S a + 1) =
            2 * (c_i * (S a + 1)) + P0 * (S a + 1) + 4 * (S a + 1) := by ring
        have : P0 ≤ P0 * (S a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      have hcube := pow3_linear_le hlin
      have hK_le : K_i + 16 ≤ c_st := by
        have : K_i + 1 ≤ (K_i + 1) ^ 3 := Nat.le_self_pow (by decide) _
        dsimp only [c_st]; omega
      have hsp_le : K_i * (S a + 1) + 16 * (S a + 1) ≤ c_st * (S a + 1 + 1) := by
        calc K_i * (S a + 1) + 16 * (S a + 1) = (K_i + 16) * (S a + 1) := by ring
          _ ≤ c_st * (S a + 1) := Nat.mul_le_mul_right _ hK_le
          _ ≤ c_st * (S a + 1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      have htm_t : 16 * tInit a ≤ c_st * tInit a := Nat.mul_le_mul_right _ (by dsimp [c_st]; omega)
      have htm_a : 16 * (encA a).length ≤ c_st * (encA a).length :=
        Nat.mul_le_mul_right _ (by dsimp [c_st]; omega)
      have htm_s : (K_i + 1) ^ 3 * (S a + 1) ^ 3 ≤ c_st * (S a + 1) ^ 3 :=
        Nat.mul_le_mul_right _ (by dsimp [c_st]; omega)
      have hdistrib : c_st * tInit a + c_st * (encA a).length + c_st * (S a + 1) ^ 3 ≤
          c_st * (tInit a + (encA a).length + (S a + 1) ^ 3 + 1) := by
        calc c_st * tInit a + c_st * (encA a).length + c_st * (S a + 1) ^ 3
            = c_st * (tInit a + (encA a).length + (S a + 1) ^ 3) := by ring
          _ ≤ c_st * (tInit a + (encA a).length + (S a + 1) ^ 3 + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
      rw [length_encPair, encBits_apply]
      dsimp only [P0, Function.comp_apply] at *
      omega
  let memAt (a : α) (k : ℕ) : List Bool := (fun m => step (m, a))^[k] (initMem a)
  have hmemAt_len : ∀ a, ∀ k ≤ rounds a, (memAt a k).length ≤ memBound a := by
    intro a k hk
    induction k with
    | zero => exact hinit_len a
    | succ k ih =>
      dsimp only [memAt]
      rw [Function.iterate_succ_apply']
      exact htraj_len a k (Nat.lt_of_succ_le hk)
  have hstream : ∀ (s : IterSt) (w : List Bool) (j : ℕ),
      streamState s iterNext w j =
        (s.1, s.2.1, s.2.2.1, (w.take j).foldl bitScan s.2.2.2) :=
    fun s w j => List.foldl_hom (fun q => (s.1, s.2.1, s.2.2.1, q)) (fun _ _ => rfl)
  have hd_out : ∀ (a : α) (k : ℕ), k < rounds a →
      let vw := (Turing.MultiTapeTM.frame (memAt a k) ++ encA a).map eBit
      ((List.range (tBound a)).map fun j =>
        (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.map (· == 1) =
          step (memAt a k, a) := by
    intro a k hk vw
    have hcomp_k := htm_s (memAt a k, a)
    have ht_le := htBound_ge a k hk
    have hsim := Universal.simulate_desc ⟨eQ, heQ⟩ eBit tm_s
      (Turing.MultiTapeTM.frame (memAt a k) ++ encA a) (tBound a)
    obtain ⟨⟨u, hu_halt, hu_out⟩, htime, _⟩ := hcomp_k
    have ht_halt := MultiTapeTM.runsInTime_iff_halted.mp htime
    have hpair_eq : Turing.MultiTapeTM.frame (memAt a k) ++ encA a =
        encPair encBits encA (memAt a k, a) := rfl
    have htb_halt : (tm_s.runFrom (tm_s.initCfg (encPair encBits encA (memAt a k, a)))
        (tBound a)).Halted :=
      (MultiTapeTM.runFrom_eq_of_halt tm_s _ ht_le ht_halt) ▸ ht_halt
    have hout_eq : (tm_s.runFrom (tm_s.initCfg (Turing.MultiTapeTM.frame (memAt a k) ++ encA a))
        (tBound a)).output = step (memAt a k, a) := by
      rw [hpair_eq]
      rcases le_total u (tBound a) with hut | htu
      · rw [MultiTapeTM.runFrom_eq_of_halt tm_s _ hut hu_halt, hu_out]; rfl
      · rw [← MultiTapeTM.runFrom_eq_of_halt tm_s _ htu htb_halt, hu_out]; rfl
    have hsim1 : ((List.range (tBound a)).map fun j =>
        (Universal.step d vw (Universal.run d vw j)).2.toList).flatten =
        (tm_s.runFrom (tm_s.initCfg (Turing.MultiTapeTM.frame (memAt a k) ++ encA a))
          (tBound a)).output.map eBit :=
      (congrArg Prod.fst (Universal.simulate_eq d vw (tBound a))).symm.trans
        (congrArg Prod.fst hsim)
    rw [hsim1, hout_eq, List.map_map]
    conv_rhs => rw [← List.map_id (step (memAt a k, a))]
    congr 1; funext b; cases b <;> rfl
  have hround_start : ∀ (a : α) (k : ℕ), k ≤ rounds a →
      passState (startSt a) iterNext iterEnd (encA a) (k * (tBound a + 1)) =
        ((d, Universal.init d),
         ((rounds a - k, tBound a), (tBound a, memBound a)),
         ((memAt a k, []), memBound a),
         setupScan (memAt a k) (Universal.init d).inputPos) ∧
      (k < rounds a → ∀ q ≤ tBound a,
        let vw := (Turing.MultiTapeTM.frame (memAt a k) ++ encA a).map eBit
        let pfx := ((List.range q).map fun j =>
          (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.map (· == 1)
        let curCfg := Universal.run d vw q
        passState (startSt a) iterNext iterEnd (encA a) (k * (tBound a + 1) + q) =
          ((d, curCfg),
           ((rounds a - k, tBound a - q), (tBound a, memBound a - pfx.length)),
           ((memAt a k, pfx), memBound a),
           setupScan (memAt a k) curCfg.inputPos)) := by
    intro a k hk
    have hinner_from : ∀ (k' : ℕ), k' < rounds a →
        passState (startSt a) iterNext iterEnd (encA a) (k' * (tBound a + 1)) =
          ((d, Universal.init d),
           ((rounds a - k', tBound a), (tBound a, memBound a)),
           ((memAt a k', []), memBound a),
           setupScan (memAt a k') (Universal.init d).inputPos) →
        ∀ q ≤ tBound a,
          let vw := (Turing.MultiTapeTM.frame (memAt a k') ++ encA a).map eBit
          let pfx := ((List.range q).map fun j =>
            (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.map (· == 1)
          let curCfg := Universal.run d vw q
          passState (startSt a) iterNext iterEnd (encA a) (k' * (tBound a + 1) + q) =
            ((d, curCfg),
             ((rounds a - k', tBound a - q), (tBound a, memBound a - pfx.length)),
             ((memAt a k', pfx), memBound a),
             setupScan (memAt a k') curCfg.inputPos) := by
      intro k' hk' hstart_k q hq
      set vw := (Turing.MultiTapeTM.frame (memAt a k') ++ encA a).map eBit
      have hpfx_le_all : ∀ q' ≤ tBound a,
          (((List.range q').map fun j =>
            (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.map (· == 1)).length ≤
            memBound a := by
        intro q' hq'
        have hsub : ((List.range q').map fun j =>
            (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.length ≤
            ((List.range (tBound a)).map fun j =>
              (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.length := by
          obtain ⟨r, hr_eq⟩ : ∃ r, tBound a = q' + r := ⟨tBound a - q', by omega⟩
          rw [hr_eq, List.range_add, List.map_append, List.flatten_append, List.length_append]
          omega
        have hfull_len : (((List.range (tBound a)).map fun j =>
            (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.map (· == 1)).length ≤
            memBound a := by
          rw [hd_out a k' hk']
          exact htraj_len a k' hk'
        simp only [List.length_map] at hfull_len ⊢
        exact hsub.trans hfull_len
      induction q with
      | zero =>
        simpa [Universal.run] using hstart_k
      | succ q ihq =>
        rw [← Nat.add_assoc, passState, ihq (Nat.le_of_succ_le hq), hstream, List.take_length]
        set pfx := ((List.range q).map fun j =>
          (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.map (· == 1)
        set curCfg := Universal.run d vw q
        have hremR_ne : rounds a - k' ≠ 0 := by omega
        have hremS_ne : tBound a - q ≠ 0 := by omega
        have hsym_eq : iterSym ((d, curCfg),
            ((rounds a - k', tBound a - q), (tBound a, memBound a - pfx.length)),
            ((memAt a k', pfx), memBound a),
            (encA a).foldl bitScan (setupScan (memAt a k') curCfg.inputPos)) =
            inputSymbol vw curCfg.inputPos := by
          dsimp only [iterSym]
          exact inputSymbol_setupScan (memAt a k') (encA a) curCfg.inputPos
        dsimp only [iterEnd]
        simp only [hremR_ne, hremS_ne, ↓reduceIte, ne_eq, not_false_eq_true]
        dsimp only [iterBranchStep]
        rw [hsym_eq, ← step_eq_stepWith]
        have hpfx_next : (((List.range (q + 1)).map fun j =>
            (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.map (· == 1)).length ≤
            memBound a := hpfx_le_all (q + 1) hq
        have hsub1 : tBound a - q - 1 = tBound a - (q + 1) := by omega
        have hrun_q1 : Universal.run d vw (q + 1) = (Universal.step d vw curCfg).1 := by
          rw [Universal.run_succ]
        have hpfx_q1 : (((List.range (q + 1)).map fun j =>
            (Universal.step d vw (Universal.run d vw j)).2.toList).flatten.map (· == 1)) =
            pfx ++ ((Universal.step d vw curCfg).2.toList.map (· == 1)) := by
          rw [List.range_succ, List.map_append, List.flatten_append, List.map_append,
            List.map_singleton, List.flatten_singleton]
        rw [hrun_q1, hpfx_q1]
        cases h2 : (Universal.step d vw curCfg).2 with
        | none =>
          simp only [Option.toList, List.map_nil, List.append_nil, hsub1]
        | some sym =>
          have hlt_cap : pfx.length < memBound a := by
            rw [hpfx_q1, h2] at hpfx_next
            simp only [Option.toList, List.map_singleton, List.length_append,
              List.length_singleton] at hpfx_next
            omega
          have hcap_ne : memBound a - pfx.length ≠ 0 := by omega
          have hsub2 : memBound a - pfx.length - 1 = memBound a - (pfx ++ [sym == 1]).length := by
            rw [List.length_append, List.length_singleton]; omega
          dsimp only [Option.toList, List.map_singleton]
          simp only [ne_eq, hcap_ne, not_false_eq_true, ↓reduceIte, hsub1, hsub2]
    induction k with
    | zero =>
      have h0 : passState (startSt a) iterNext iterEnd (encA a) 0 =
          ((d, Universal.init d),
           ((rounds a - 0, tBound a), (tBound a, memBound a)),
           ((memAt a 0, []), memBound a),
           setupScan (memAt a 0) (Universal.init d).inputPos) := by
        simp [passState, startSt, memAt]
      exact ⟨by simpa using h0, fun hk0 => hinner_from 0 hk0 (by simpa using h0)⟩
    | succ k ih =>
      obtain ⟨hstart_k, hmid_k⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < rounds a := Nat.lt_of_succ_le hk
      have h_at_tB := hmid_k hk_lt (tBound a) le_rfl
      have hnext_start : passState (startSt a) iterNext iterEnd (encA a)
          ((k + 1) * (tBound a + 1)) =
          ((d, Universal.init d),
           ((rounds a - (k + 1), tBound a), (tBound a, memBound a)),
           ((memAt a (k + 1), []), memBound a),
           setupScan (memAt a (k + 1)) (Universal.init d).inputPos) := by
        rw [show (k + 1) * (tBound a + 1) = (k * (tBound a + 1) + tBound a) + 1 by ring,
          passState, h_at_tB, hstream, List.take_length]
        have hremR_ne : rounds a - k ≠ 0 := by omega
        have hm_succ : memAt a (k + 1) = step (memAt a k, a) := by
          dsimp only [memAt]
          exact Function.iterate_succ_apply' _ _ _
        dsimp only [iterEnd]
        simp only [hremR_ne, Nat.sub_self, ne_eq, not_true_eq_false, ↓reduceIte]
        dsimp only [iterBranchReset]
        simp only [hd_out a k hk_lt, ← hm_succ, show rounds a - k - 1 = rounds a - (k + 1) by omega]
      exact ⟨hnext_start, fun hk1 => hinner_from (k + 1) hk1 hnext_start⟩
  let P (a : α) : ℕ := rounds a * (tBound a + 1)
  have hP_end : ∀ a, passState (startSt a) iterNext iterEnd (encA a) (P a + 1) =
      passState (startSt a) iterNext iterEnd (encA a) (P a) := by
    intro a
    have hend := (hround_start a (rounds a) le_rfl).1
    rw [passState, hend, hstream, List.take_length]
    simp [iterEnd, iterBranchIdle]
  have hpasses' : ∀ a, ∀ i ≤ P a - 1,
      iterCont (passState (startSt a) iterNext iterEnd (bitTr.events (encA a)) (i + 1)) =
        decide (i < P a - 1) := by
    intro a i hi
    rw [bitTr_events]
    rcases Nat.eq_zero_or_pos (P a) with hP0 | hPpos
    · have hi0 : i = 0 := by omega
      subst hi0
      have hr0 : rounds a = 0 := by
        dsimp [P] at hP0
        rcases Nat.mul_eq_zero.mp hP0 with h | h
        · exact h
        · omega
      have h1 := hP_end a
      have h0_eq := (hround_start a 0 (Nat.zero_le _)).1
      rw [Nat.zero_mul] at h0_eq
      rw [hP0] at h1 ⊢
      rw [h1, h0_eq, hr0]
      simp [iterCont]
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [Nat.sub_add_cancel hPpos, (hround_start a (rounds a) le_rfl).1]
        simp [iterCont]
      · set B := tBound a + 1
        have hB_pos : 0 < B := Nat.succ_pos _
        set k := (i + 1) / B
        set q := (i + 1) % B
        have hdiv : k * B + q = i + 1 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (i + 1) B
        have hq_lt : q < B := Nat.mod_lt _ hB_pos
        have hi1_lt : i + 1 < rounds a * B := by dsimp [P, B] at *; omega
        have hklt : k < rounds a := by
          by_contra hge
          have h1 : rounds a * B ≤ k * B := Nat.mul_le_mul_right B (not_lt.mp hge)
          omega
        rw [← hdiv, (hround_start a k hklt.le).2 hklt q (Nat.lt_succ_iff.mp hq_lt)]
        simp only [iterCont, hlt, decide_true, decide_eq_true_eq]
        omega
  have hfinish_eq : ∀ a,
      iterFinish (passState (startSt a) iterNext iterEnd (bitTr.events (encA a)) (P a - 1 + 1)) =
        memAt a (rounds a) := by
    intro a
    rw [bitTr_events]
    rcases Nat.eq_zero_or_pos (P a) with hP0 | hPpos
    · have hr0 : rounds a = 0 := by
        dsimp [P] at hP0
        rcases Nat.mul_eq_zero.mp hP0 with h | h
        · exact h
        · omega
      have h1 := hP_end a
      have h0_eq := (hround_start a 0 (Nat.zero_le _)).1
      rw [Nat.zero_mul] at h0_eq
      rw [hP0] at h1 ⊢
      rw [h1, h0_eq, hr0]
      rfl
    · rw [Nat.sub_add_cancel hPpos, (hround_start a (rounds a) le_rfl).1]
      rfl
  let LBase (a : α) : ℕ :=
    S a + sMax a + memBound a + (encNat (rounds a + 1)).length +
      (encNat (tBound a + 1)).length + (encNat (memBound a + 1)).length +
      (encNat ((encA a).length + 1)).length + 1
  set D_len : ℕ := descLen d + 1
  let lMax (a : α) : ℕ := 512 * D_len * LBase a
  have hstate_bound : ∀ a, ∀ idx ≤ P a + 1, ∀ j ≤ (encA a).length,
      (encIterSt (streamState (passState (startSt a) iterNext iterEnd (encA a) idx)
        iterNext (encA a) j)).length ≤ lMax a := by
    intro a idx hidx j hj
    have hreduce_idx : ∃ idx' ≤ P a,
        passState (startSt a) iterNext iterEnd (encA a) idx =
          passState (startSt a) iterNext iterEnd (encA a) idx' := by
      rcases le_or_gt idx (P a) with hle | hgt
      · exact ⟨idx, hle, rfl⟩
      · have heq : idx = P a + 1 := by omega
        subst heq
        exact ⟨P a, le_rfl, hP_end a⟩
    obtain ⟨idx', hidx', hpeq⟩ := hreduce_idx
    rw [hpeq]
    set B := tBound a + 1
    rcases eq_or_lt_of_le hidx' with rfl | hlt_P
    · rw [(hround_start a (rounds a) le_rfl).1, hstream]
      have hml := hmemAt_len a (rounds a) le_rfl
      have hc0_len : (eCfg (Universal.init d)).length ≤ 12 * D_len :=
        (Universal.length_eCfg_init_le (d := d)).trans (by dsimp [D_len]; omega)
      have hss0 := bitScan_le (Turing.MultiTapeTM.frame (memAt a (rounds a)))
        (Universal.init d).inputPos 0 (by omega)
      obtain ⟨hsc1, hsc2⟩ := bitScan_le ((encA a).take j)
        (setupScan (memAt a (rounds a)) (Universal.init d).inputPos).1
        (setupScan (memAt a (rounds a)) (Universal.init d).inputPos).2 hss0.2
      rw [Prod.mk.eta] at hsc1 hsc2
      have hpos_init : (Universal.init d).inputPos = 1 := rfl
      have hcnt_le : (((encA a).take j).foldl bitScan
          (setupScan (memAt a (rounds a)) (Universal.init d).inputPos)).1 ≤ 1 :=
        hsc1.trans (hpos_init ▸ hss0.1)
      have hzero_enc : (encNat 0).length = 0 := rfl
      have hcnt_enc : (encNat (((encA a).take j).foldl bitScan
          (setupScan (memAt a (rounds a)) (Universal.init d).inputPos)).1).length ≤ 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcnt_le with h0 | h1
        · rw [h0, hzero_enc]; omega
        · rw [h1]; rfl
      have htB_enc := length_encNat_mono (Nat.le_add_right (tBound a) 1)
      have hmB_enc := length_encNat_mono (Nat.le_add_right (memBound a) 1)
      have hed_len : (eDesc d).length + 1 = D_len := rfl
      have hLB_parts : memBound a + (encNat (tBound a + 1)).length +
          (encNat (memBound a + 1)).length + 1 ≤ LBase a := by dsimp [LBase]; omega
      have hD_pos : 1 ≤ D_len := Nat.succ_pos _
      have hmul_D : LBase a ≤ D_len * LBase a := Nat.le_mul_of_pos_left _ hD_pos
      have hmul_L : D_len ≤ D_len * LBase a :=
        Nat.le_mul_of_pos_right _ (by dsimp [LBase]; omega)
      have hlMax_eq : lMax a = 512 * (D_len * LBase a) := by dsimp [lMax]; ring
      rw [hlMax_eq]
      simp only [encIterSt, length_encPair, Nat.sub_self, hzero_enc, encBits_apply,
        List.length_nil, encUnary_apply, List.length_replicate]
      omega
    · set k := idx' / B
      set q := idx' % B
      have hdiv : k * B + q = idx' := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx' B
      have hq_lt : q < B := Nat.mod_lt _ (Nat.succ_pos _)
      have hk_lt : k < rounds a := by
        by_contra hge
        have : rounds a * B ≤ k * B := Nat.mul_le_mul_right B (not_lt.mp hge)
        dsimp [P, B] at *; omega
      rw [← hdiv, (hround_start a k hk_lt.le).2 hk_lt q (Nat.lt_succ_iff.mp hq_lt), hstream]
      set vw := (Turing.MultiTapeTM.frame (memAt a k) ++ encA a).map eBit
      set pfx := ((List.range q).map fun j' =>
        (Universal.step d vw (Universal.run d vw j')).2.toList).flatten.map (· == 1)
      set curCfg := Universal.run d vw q
      have hvw_len : vw.length ≤ 2 * memBound a + 1 + (encA a).length := by
        have := hmemAt_len a k hk_lt.le
        simp only [vw, List.length_map, List.length_append, length_frame]; omega
      have hsim_sp : Universal.simSpace d vw q ≤ sMax a := by
        have h1 : Universal.simSpace d vw q ≤ Universal.simSpace d vw (tBound a) :=
          Universal.simSpace_mono d vw (Nat.lt_succ_iff.mp hq_lt)
        have hcomp_k := htm_s (memAt a k, a)
        have hsp_desc := Universal.simSpace_desc ⟨eQ, heQ⟩ eBit tm_s
          (Turing.MultiTapeTM.frame (memAt a k) ++ encA a) (tBound a)
        have hsp_tm := MultiTapeTM.space_le_of_runsInSpace hcomp_k.2.2 (tBound a)
        exact h1.trans ((hsp_desc.le).trans (hsp_tm.trans (htraj_space a k hk_lt)))
      have hecfg : (eCfg curCfg).length ≤
          48 * (D_len * (sMax a + 1)) + 4 * (encNat (vw.length + 1)).length + 10 := by
        have hcfg := Universal.length_eCfg_le_space (d := d) (x := vw) q
        have htap := Universal.tapes_le d
        have h30 : 3 * (2 * descLen d + 5) * 2 ≤ 30 * D_len := by dsimp [D_len]; omega
        have hterm : 3 * (2 * descLen d + 5) * 2 * Universal.simSpace d vw q ≤
            30 * D_len * sMax a := Nat.mul_le_mul h30 hsim_sp
        have h30_le : 30 * D_len * sMax a + 3 * D_len ≤ 48 * (D_len * (sMax a + 1)) := by
          nlinarith
        dsimp only [curCfg] at *
        have hD_eq : descLen d + 1 = D_len := rfl
        omega
      have hvw_enc : (encNat (vw.length + 1)).length ≤
          (encNat (memBound a + 1)).length + (encNat ((encA a).length + 1)).length + 2 := by
        set Am := (encNat (memBound a + 1)).length
        set Aa := (encNat ((encA a).length + 1)).length
        have hm_pow : memBound a < 2 ^ Am :=
          lt_of_lt_of_le Nat.lt_log2_self
            (Nat.pow_le_pow_right (by decide) (log2_succ_le_length_encNat (memBound a)))
        have ha_pow : (encA a).length < 2 ^ Aa :=
          lt_of_lt_of_le Nat.lt_log2_self
            (Nat.pow_le_pow_right (by decide) (log2_succ_le_length_encNat (encA a).length))
        have h2a_pos : 1 ≤ 2 ^ Aa := Nat.one_le_pow _ _ (by decide)
        have h2m_pos : 1 ≤ 2 ^ Am := Nat.one_le_pow _ _ (by decide)
        have hlt_pow : vw.length + 1 < 2 ^ (Am + Aa + 2) := by
          have h1 : 2 ^ Am ≤ 2 ^ Am * 2 ^ Aa := Nat.le_mul_of_pos_right _ h2a_pos
          have h2 : 2 ^ Aa ≤ 2 ^ Am * 2 ^ Aa := Nat.le_mul_of_pos_left _ h2m_pos
          have h3 : 2 ^ (Am + Aa + 2) = 4 * (2 ^ Am * 2 ^ Aa) := by
            rw [pow_add, pow_add]; ring
          omega
        exact length_encNat_le_of_lt_two_pow hlt_pow
      have hpfx_len : pfx.length ≤ memBound a := by
        have hsub : ((List.range q).map fun j' =>
            (Universal.step d vw (Universal.run d vw j')).2.toList).flatten.length ≤
            ((List.range (tBound a)).map fun j' =>
              (Universal.step d vw (Universal.run d vw j')).2.toList).flatten.length := by
          obtain ⟨r, hr_eq⟩ : ∃ r, tBound a = q + r := ⟨tBound a - q, by omega⟩
          rw [hr_eq, List.range_add, List.map_append, List.flatten_append, List.length_append]
          omega
        have hfull : (((List.range (tBound a)).map fun j' =>
            (Universal.step d vw (Universal.run d vw j')).2.toList).flatten.map (· == 1)).length ≤
            memBound a := by
          rw [hd_out a k hk_lt]; exact htraj_len a k hk_lt
        rw [List.length_map] at hfull
        dsimp only [pfx]
        rw [List.length_map]
        exact hsub.trans hfull
      have hpos_le : curCfg.inputPos ≤ vw.length + 1 := (Universal.inv_iterate d vw q).1.inputPos
      obtain ⟨hss1, hss2⟩ := bitScan_le (Turing.MultiTapeTM.frame (memAt a k))
        curCfg.inputPos 0 (by omega)
      obtain ⟨hsc1, hsc2⟩ := bitScan_le ((encA a).take j)
        (setupScan (memAt a k) curCfg.inputPos).1
        (setupScan (memAt a k) curCfg.inputPos).2 hss2
      rw [Prod.mk.eta] at hsc1 hsc2
      have hcnt_enc : (encNat (((encA a).take j).foldl bitScan
          (setupScan (memAt a k) curCfg.inputPos)).1).length ≤
          (encNat (vw.length + 1)).length :=
        length_encNat_mono (hsc1.trans (hss1.trans hpos_le))
      have hremR_enc := length_encNat_mono ((Nat.sub_le (rounds a) k).trans (Nat.le_add_right _ 1))
      have hremS_enc := length_encNat_mono ((Nat.sub_le (tBound a) q).trans (Nat.le_add_right _ 1))
      have htB_enc := length_encNat_mono (Nat.le_add_right (tBound a) 1)
      have hcap_enc :=
        length_encNat_mono ((Nat.sub_le (memBound a) pfx.length).trans (Nat.le_add_right _ 1))
      have hmB_enc := length_encNat_mono (Nat.le_add_right (memBound a) 1)
      have hmem_k_len := hmemAt_len a k hk_lt.le
      have hed_len : (eDesc d).length + 1 = D_len := rfl
      have hLB_parts : memBound a + (encNat (rounds a + 1)).length +
          (encNat (tBound a + 1)).length + (encNat (memBound a + 1)).length +
          (encNat ((encA a).length + 1)).length + 1 ≤ LBase a := by dsimp [LBase]; omega
      have hD_pos : 1 ≤ D_len := Nat.succ_pos _
      have hsMax_D : D_len * (sMax a + 1) ≤ D_len * LBase a :=
        Nat.mul_le_mul_left _ (by dsimp [LBase]; omega)
      have hLB_D : LBase a ≤ D_len * LBase a := Nat.le_mul_of_pos_left _ hD_pos
      have hD_LB : D_len ≤ D_len * LBase a :=
        Nat.le_mul_of_pos_right _ (by dsimp [LBase]; omega)
      have hlMax_eq : lMax a = 512 * (D_len * LBase a) := by dsimp [lMax]; ring
      rw [hlMax_eq]
      simp only [encIterSt, length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate]
      omega
  let hunitEnc : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  have hpassEmit_inO : ComputableInO (fun _ : IterSt => ()) encIterSt hunitEnc
      (fun s => (encIterSt s).length + 1) (fun s => (encIterSt s).length + 1) :=
    (ComputableInO.constZero (encIn := encIterSt) (encMid := hunitEnc) ()).mono 2
      (fun _ => by omega) (fun _ => by omega)
  obtain ⟨c_fold, hfold⟩ := ComputableTidilyInTimeAndSpace.multiPassFold_translate bitTr
    (encQ := hunitEnc) (encE := encBool) (encS := encIterSt) (encE' := hunitEnc)
    (encF := encBits) (encIn := encA) (encOut := encBits)
    (init := startSt) (next := iterNext) (passEmit := fun _ => ())
    (passEnd := iterEnd) (cont := iterCont) (finish := iterFinish)
    (g := fun a => (fun m => step (m, a))^[rounds a] (initMem a))
    (passes := fun a => P a - 1)
    hstart_inO iterNext_inO hpassEmit_inO iterEnd_inO iterCont_inO iterFinish_inO
    hpasses'
    (fun a => by
      have hemp : ((List.range (P a - 1 + 1)).map fun _ => hunitEnc ()).flatten = [] := by
        induction (P a - 1 + 1) with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.flatten_append, ih]
          rfl
      change encBits (memAt a (rounds a)) = _
      rw [hemp, List.nil_append, ← hfinish_eq a])
    (tMax := fun a => 20 * (lMax a + 2) ^ 4)
    (sMax := fun a => 6 * (lMax a + 2))
    (lMax := lMax)
    (fun a i hi j hj => by
      rw [length_encPair, encBool_apply, List.length_singleton]
      dsimp only
      rw [bitTr_events] at hj ⊢
      have hb := hstate_bound a i (by omega) j hj.le
      generalize (encIterSt
        (streamState (passState (startSt a) iterNext iterEnd (encA a) i) iterNext (encA a)
          j)).length = E at hb ⊢
      have h1 : (2 * E + 1 + 1 + 1) ^ 3 ≤ (2 * lMax a + 3) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have h2 : (2 * lMax a + 3) ^ 3 ≤ 16 * (lMax a + 2) ^ 4 := by
        have h2a : 2 * lMax a + 3 ≤ 2 * (lMax a + 2) := by omega
        calc (2 * lMax a + 3) ^ 3 ≤ (2 * (lMax a + 2)) ^ 3 := Nat.pow_le_pow_left h2a 3
          _ = 8 * (lMax a + 2) ^ 3 := by ring
          _ ≤ 8 * (lMax a + 2) ^ 4 :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega) (by omega))
          _ ≤ 16 * (lMax a + 2) ^ 4 := by omega
      omega)
    (fun a i hi j hj => by
      rw [length_encPair, encBool_apply, List.length_singleton]
      dsimp only
      rw [bitTr_events] at hj ⊢
      have hb := hstate_bound a i (by omega) j hj.le
      generalize (encIterSt
        (streamState (passState (startSt a) iterNext iterEnd (encA a) i) iterNext (encA a)
          j)).length = E at hb ⊢
      omega)
    (fun a i hi => by
      rw [bitTr_events]
      have hb1 := hstate_bound a i (by omega) (encA a).length le_rfl
      have hb2 := hstate_bound a (i + 1) (by omega) 0 (Nat.zero_le _)
      simp only [streamState, List.take_zero, List.foldl_nil] at hb2
      generalize (encIterSt
        (streamState (passState (startSt a) iterNext iterEnd (encA a) i) iterNext (encA a)
          (encA a).length)).length = E1 at hb1 ⊢
      generalize (encIterSt (passState (startSt a) iterNext iterEnd (encA a) (i + 1))).length =
        E2 at hb2 ⊢
      have hp4 : (E1 + 1) ^ 4 ≤ (lMax a + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h1 : lMax a + 2 ≤ (lMax a + 2) ^ 4 :=
        Nat.le_self_pow (n := 4) (by decide) (lMax a + 2)
      omega)
    (fun a i hi => by
      rw [bitTr_events]
      have hb1 := hstate_bound a i (by omega) (encA a).length le_rfl
      have hb2 := hstate_bound a (i + 1) (by omega) 0 (Nat.zero_le _)
      simp only [streamState, List.take_zero, List.foldl_nil] at hb2
      generalize (encIterSt
        (streamState (passState (startSt a) iterNext iterEnd (encA a) i) iterNext (encA a)
          (encA a).length)).length = E1 at hb1 ⊢
      generalize (encIterSt (passState (startSt a) iterNext iterEnd (encA a) (i + 1))).length =
        E2 at hb2 ⊢
      omega)
    (fun a i hi j hj => by
      rw [bitTr_events] at hj ⊢
      exact hstate_bound a i (by omega) j hj)
    (fun a => by
      rw [bitTr_events]
      have hb := hstate_bound a (P a - 1 + 1) (by omega) 0 (Nat.zero_le _)
      simpa only [streamState, List.take_zero, List.foldl_nil] using hb)
  refine ⟨c_fold * (8192 * D_len) ^ 4 + 1,
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hfold).mono
      (fun a => ?_) (fun a => ?_)⟩
  · have hlast := hstate_bound a (P a - 1 + 1) (by omega) 0 (Nat.zero_le _)
    simp only [streamState, List.take_zero, List.foldl_nil] at hlast
    rw [bitTr_events]
    generalize (encIterSt (passState (startSt a) iterNext iterEnd (encA a)
      (P a - 1 + 1))).length = E at hlast ⊢
    exact iter_final_time_le c_fold D_len (tInit a) (encA a).length (S a) (lMax a) E (P a)
      (rounds a) (tBound a) (LBase a)
      (by dsimp [LBase]; omega) (Nat.succ_pos _) (by dsimp [LBase]; omega)
      (by dsimp [lMax]; ring) hlast (by dsimp [P]; omega)
  · have hlast := hstate_bound a (P a - 1 + 1) (by omega) 0 (Nat.zero_le _)
    simp only [streamState, List.take_zero, List.foldl_nil] at hlast
    rw [bitTr_events]
    generalize (encIterSt (passState (startSt a) iterNext iterEnd (encA a)
      (P a - 1 + 1))).length = E at hlast ⊢
    exact iter_final_space_le c_fold D_len (S a) (lMax a) E (LBase a)
      (by dsimp [LBase]; omega) (Nat.succ_pos _) (by dsimp [LBase]; omega)
      (by dsimp [lMax]; ring) hlast

end PaperLib.Computability
