/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import PaperLib.Computability.Complexity.ConstantFreeBSS

import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.SLPRationalSign

/-!
# Simulating Constant-Free Real BSS Machines with a PosSLP Oracle

This module proves the inclusion
$\mathrm{BP}(\mathsf{P}_{\mathbb{R}}^0) \subseteq \mathsf{P}^{\mathrm{PosSLP}}$
(`PaperLib.Computability.BoolPartPR0_subset_PWithPosSLP`) unconditionally under standard Lean
axioms, building on the symbolic rational straight-line program evaluator and `PosSLP` sign queries
of `PaperLib.Computability.Complexity.SLPRationalSign`.

## Main results

* `PaperLib.Computability.BoolPartPR0_subset_PWithPosSLP`:
  `BoolPartPR0 ⊆ PWithOracle (encIntSLP '' PosSLP) encBits`.

## References

* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, Proposition 1.1,
  `doi:10.1137/070697926`.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Circuits Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeTM

/-! ### Simulation state and step-wise BSS simulation -/

private abbrev SimState :=
  (Option ℕ × ℕ) × ((List ℤ × List CellLogEntry) × (GateList × ℕ))

private def encSimState : SimState ↪ List Bool :=
  encPair (encPair (encOption encNat) encNat)
    (encPair (encPair (encList encIntBin) (encList encCellLogEntry))
      (encPair encGateList encNat))

private def encFinCellSign (k : ℕ) : (Fin k → CellSign) ↪ List Bool :=
  (⟨List.ofFn, List.ofFn_injective⟩ : (Fin k → CellSign) ↪ List CellSign).trans
    (encList encCellSign)

private lemma computableInPolyTime_foldlConst {ι α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (l : List ι) {init : α → β} {step : α → β → ι → β}
    (hinit : ComputableInPolyTime init encA encB)
    (hstep : ∀ i ∈ l, ComputableInPolyTime (fun p : α × β ↦ step p.1 p.2 i)
      (encPair encA encB) encB) :
    ComputableInPolyTime (fun a ↦ l.foldl (step a) (init a)) encA encB := by
  induction l generalizing init with
  | nil => simpa using hinit
  | cons i is ih =>
    have hinit' : ComputableInPolyTime (fun a ↦ step a (init a) i) encA encB :=
      (hstep i (by simp)).comp (ComputableInPolyTime.id'.prod hinit)
    simpa only [List.foldl_cons] using ih hinit' (fun j hj ↦ hstep j (by simp [hj]))

/-! ### Full step simulation of a finite-state `ConstFreeBSSMachine k (Fin s)` -/

private def inputOptOf (w : List Bool) (pos : ℕ) : Option RatWire :=
  if pos = 0 then none
  else if w.length < pos then none
  else if w.getD (pos - 1) false then some (0, 0) else some (1, 0)

private def inputSignOf (w : List Bool) (pos : ℕ) : CellSign :=
  if pos = 0 then .blank
  else if w.length < pos then .blank
  else if w.getD (pos - 1) false then .pos else .zero

private lemma inputOptOf_spec {w : List Bool} {pos : ℕ} (hpos : pos < w.length + 2)
    {gates : GateList} (h0 : (evalZCode gates).getD 0 0 = 1)
    (h1 : (evalZCode gates).getD 1 0 = 0) :
    optRatVal gates (inputOptOf w pos) = inputAt (boolListToReal w) pos ∧
      inputSignOf w pos = cellSign (inputAt (boolListToReal w) pos) := by
  unfold inputOptOf inputSignOf inputAt
  by_cases hp0 : pos = 0
  · simp [hp0]
  · simp only [hp0, ↓reduceIte]
    by_cases hgt : w.length < pos
    · have hge : (boolListToReal w).length ≤ pos - 1 := by
        rw [length_boolListToReal]; omega
      simp [hgt, List.getElem?_eq_none hge]
    · have hlt : pos - 1 < w.length := by omega
      have hlt' : pos - 1 < (boolListToReal w).length := by
        rw [length_boolListToReal]; exact hlt
      rw [List.getD_eq_getElem _ _ hlt, List.getElem?_eq_getElem hlt']
      simp only [hgt, ↓reduceIte, boolListToReal_eq_map, List.getElem_map]
      cases w[pos - 1]
      · simp only [Bool.false_eq_true, ↓reduceIte, cellSign_some_zero, and_true]
        rw [optRatVal_some, h1, h0]; simp
      · simp only [↓reduceIte, cellSign_some_one, and_true]
        rw [optRatVal_some, h0]; simp

private def movePosInt (len pos : ℕ) (m : ℤ) : ℕ :=
  let p : ℤ := (pos : ℤ) + m
  if p < 0 then 0
  else if (len : ℤ) + 1 < p then len + 1
  else p.toNat

private lemma movePosInt_eq_moveInputPosNat (len pos : ℕ) (d : SignType) :
    movePosInt len pos (d : ℤ) = moveInputPosNat len pos d := by
  unfold movePosInt moveInputPosNat
  dsimp only
  split_ifs <;> rcases d with _ | _ | _ <;>
    simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one,
      SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] at * <;> omega

private def updateOutStatus (st : SimState) (outRat : Option RatWire) :
    WordQueryComp Unit SimState :=
  if outRat.isSome then
    if st.2.2.2 = 0 then do
      let ab := outRat.getD (0, 0)
      let gates := st.2.2.1
      let q1 ← queryPosWire (gates ++ [(.sub, [ab.1, ab.2])]) gates.length
      let q2 ← queryPosWire (gates ++ [(.sub, [ab.2, ab.1])]) gates.length
      let newStatus := if !q1 && !q2 then 1 else 2
      pure (st.1, (st.2.1, (gates, newStatus)))
    else
      pure (st.1, (st.2.1, (st.2.2.1, 2)))
  else pure st

private lemma isOraclePPTOn_updateOutStatus :
    IsOraclePPTOn (encPair encSimState (encOption encRatWire)) encSimState
      (fun p : SimState × Option RatWire ↦
        OracleComp.interpret ProbOracleComp.query (updateOutStatus p.1 p.2)) := by
  open ComputableInPolyTime in
  let encP := encPair encSimState (encOption encRatWire)
  have hst := fst encSimState (encOption encRatWire)
  have hout := snd encSimState (encOption encRatWire)
  have hgates := hst.snd'.snd'.fst'
  have hstatus := hst.snd'.snd'.snd'
  have hab := optionGetDWithInput hout (const (0, 0))
  have hs := unary_to_binary.comp ((length_list (Circuit.encGate encConstFreeOp)).comp hgates)
  have hg1 : ComputableInPolyTime
      (fun p : SimState × Option RatWire ↦
        p.1.2.2.1 ++ [(.sub, [(p.2.getD (0, 0)).1, (p.2.getD (0, 0)).2])]) encP encGateList :=
    listAppend' hgates
      (((const ConstFreeOp.sub).prod (hab.fst'.cons' (hab.snd'.cons' (const [])))).cons'
        (const []))
  have hg2 : ComputableInPolyTime
      (fun p : SimState × Option RatWire ↦
        p.1.2.2.1 ++ [(.sub, [(p.2.getD (0, 0)).2, (p.2.getD (0, 0)).1])]) encP encGateList :=
    listAppend' hgates
      (((const ConstFreeOp.sub).prod (hab.snd'.cons' (hab.fst'.cons' (const [])))).cons'
        (const []))
  let g1 (p : SimState × Option RatWire) : GateList × ℕ :=
    (p.1.2.2.1 ++ [(.sub, [(p.2.getD (0, 0)).1, (p.2.getD (0, 0)).2])], p.1.2.2.1.length)
  let g2 (p : SimState × Option RatWire) : GateList × ℕ :=
    (p.1.2.2.1 ++ [(.sub, [(p.2.getD (0, 0)).2, (p.2.getD (0, 0)).1])], p.1.2.2.1.length)
  have hq1 : IsOraclePPTOn encP encBool
      (fun p ↦ OracleComp.interpret ProbOracleComp.query (queryPosWire (g1 p).1 (g1 p).2)) :=
    isOraclePPTOn_queryPosWire.preprocess (hg1.prod hs)
  have hq2 : IsOraclePPTOn (encPair encP encBool) encBool
      (fun q ↦ OracleComp.interpret ProbOracleComp.query (queryPosWire (g2 q.1).1 (g2 q.1).2)) :=
    isOraclePPTOn_queryPosWire.preprocess ((hg2.prod hs).comp (fst encP encBool))
  have hbuild : ComputableInPolyTime
      (fun q : ((SimState × Option RatWire) × Bool) × Bool ↦
        (q.1.1.1.1, (q.1.1.1.2.1, (q.1.1.1.2.2.1, if !q.1.2 && !q.2 then 1 else 2))))
      (encPair (encPair encP encBool) encBool) encSimState := by
    have hqst := (fst (encPair encP encBool) encBool).fst'.fst'
    have hns : ComputableInPolyTime
        (fun q : ((SimState × Option RatWire) × Bool) × Bool ↦
          if !q.1.2 && !q.2 then (1 : ℕ) else 2)
        (encPair (encPair encP encBool) encBool) encNat :=
      (bool_and' (bool_not.comp (fst (encPair encP encBool) encBool).snd')
        (bool_not.comp (snd (encPair encP encBool) encBool))).ite' (const 1) (const 2)
    exact hqst.fst'.prod (hqst.snd'.fst'.prod (hqst.snd'.snd'.fst'.prod hns))
  have hbranch0 : IsOraclePPTOn encP encSimState
      (fun p ↦ OracleComp.interpret ProbOracleComp.query (do
        let ab := p.2.getD (0, 0); let gates := p.1.2.2.1
        let q1 ← queryPosWire (gates ++ [(.sub, [ab.1, ab.2])]) gates.length
        let q2 ← queryPosWire (gates ++ [(.sub, [ab.2, ab.1])]) gates.length
        pure (p.1.1, (p.1.2.1, (gates, if !q1 && !q2 then 1 else 2))))) := by
    have hstep2 := IsOraclePPTOn.map_with
      (f := fun (q : (SimState × Option RatWire) × Bool) (b2 : Bool) ↦
        (q.1.1.1, (q.1.1.2.1, (q.1.1.2.2.1, if !q.2 && !b2 then 1 else 2)))) hq2 hbuild
    have h := IsOraclePPTOn.bind_with
      (second := fun (p : SimState × Option RatWire) (b1 : Bool) ↦
        (fun b2 ↦ (p.1.1, (p.1.2.1, (p.1.2.2.1, if !b1 && !b2 then 1 else 2)))) <$>
          OracleComp.interpret ProbOracleComp.query (queryPosWire (g2 p).1 (g2 p).2)) hq1 hstep2
    have heq : (fun p : SimState × Option RatWire ↦ OracleComp.interpret ProbOracleComp.query (do
          let ab := p.2.getD (0, 0); let gates := p.1.2.2.1
          let q1 ← queryPosWire (gates ++ [(.sub, [ab.1, ab.2])]) gates.length
          let q2 ← queryPosWire (gates ++ [(.sub, [ab.2, ab.1])]) gates.length
          pure (p.1.1, (p.1.2.1, (gates, if !q1 && !q2 then 1 else 2))))) =
        (fun p : SimState × Option RatWire ↦ do
          let b1 ← OracleComp.interpret ProbOracleComp.query (queryPosWire (g1 p).1 (g1 p).2)
          (fun b2 ↦ (p.1.1, (p.1.2.1, (p.1.2.2.1, if !b1 && !b2 then 1 else 2)))) <$>
            OracleComp.interpret ProbOracleComp.query (queryPosWire (g2 p).1 (g2 p).2)) := by
      funext p
      simp only [g1, g2, OracleComp.interpret_bind, OracleComp.interpret_pure, map_eq_pure_bind]
    rw [heq]; exact h
  have hbranchNe0 : ComputableInPolyTime
      (fun p : SimState × Option RatWire ↦ (p.1.1, (p.1.2.1, (p.1.2.2.1, 2)))) encP encSimState :=
    hst.fst'.prod (hst.snd'.fst'.prod (hgates.prod (const 2)))
  have houter := IsOraclePPTOn.cond (optionIsSome hout)
    (IsOraclePPTOn.cond (hstatus.decide_eq' (const 0)) hbranch0 hbranchNe0.isOraclePPTOn)
    hst.isOraclePPTOn
  have houter_eq : (fun p : SimState × Option RatWire ↦
        OracleComp.interpret ProbOracleComp.query (updateOutStatus p.1 p.2)) =
      (fun p : SimState × Option RatWire ↦
        if p.2.isSome then
          if decide (p.1.2.2.2 = 0) then
            OracleComp.interpret ProbOracleComp.query (do
              let ab := p.2.getD (0, 0); let gates := p.1.2.2.1
              let q1 ← queryPosWire (gates ++ [(.sub, [ab.1, ab.2])]) gates.length
              let q2 ← queryPosWire (gates ++ [(.sub, [ab.2, ab.1])]) gates.length
              pure (p.1.1, (p.1.2.1, (gates, if !q1 && !q2 then 1 else 2))))
          else pure (p.1.1, (p.1.2.1, (p.1.2.2.1, 2)))
        else pure p.1) := by
    funext p; unfold updateOutStatus
    by_cases h1 : p.2.isSome <;> by_cases h2 : p.1.2.2.2 = 0 <;> simp [h1, h2]
  rw [houter_eq]; exact houter

section FixedMachine

variable {k s : ℕ} (M : ConstFreeBSSMachine k (Fin s))

private def decodeQ (q : ℕ) : Fin s :=
  if h : q < s then ⟨q, h⟩ else M.q₀

private def decodeSWork (l : List CellSign) : Fin k → CellSign :=
  fun i ↦ l.getD i.val .blank

private def simWorkStep (w : List Bool) (q : ℕ) (st : SimState) (sWorkList : List CellSign)
    (acc : GateList × (List (Option (Option RatWire)) × Bool)) (i : Fin k) :
    GateList × (List (Option (Option RatWire)) × Bool) :=
  let workOpts := (List.finRange k).map fun j ↦ lookupCell st.2.1.2 j.val (st.2.1.1.getD j.val 0)
  let res := evalSymOp (inputOptOf w st.1.2) workOpts sWorkList acc.1
    (encodeBSSOp (M.workAction (decodeQ M q) (inputSignOf w st.1.2) (decodeSWork sWorkList) i).1)
  (res.1, (acc.2.1 ++ [res.2.1], acc.2.2 && res.2.2))

private def simWorkFold (w : List Bool) (q : ℕ) (st : SimState) (sWorkList : List CellSign) :
    GateList × (List (Option (Option RatWire)) × Bool) :=
  (List.finRange k).foldl (simWorkStep M w q st sWorkList) (st.2.2.1, ([], true))

private def simOutRes (w : List Bool) (q : ℕ) (st : SimState) (sWorkList : List CellSign) :
    GateList × (Option (Option RatWire) × Bool) :=
  let workOpts := (List.finRange k).map fun j ↦ lookupCell st.2.1.2 j.val (st.2.1.1.getD j.val 0)
  evalSymOp (inputOptOf w st.1.2) workOpts sWorkList (simWorkFold M w q st sWorkList).1
    (encodeBSSOp (M.outputOp (decodeQ M q) (inputSignOf w st.1.2) (decodeSWork sWorkList)))

private def applySymTransition (w : List Bool) (q : ℕ) (st : SimState)
    (sWorkList : List CellSign) : SimState × Option RatWire :=
  let inputPos := st.1.2
  let workPos := st.2.1.1
  let cells := st.2.1.2
  let gates := st.2.2.1
  let outStatus := st.2.2.2
  let sInp := inputSignOf w inputPos
  let qFin := decodeQ M q
  let sWork := decodeSWork sWorkList
  let workFold := simWorkFold M w q st sWorkList
  let outRes := simOutRes M w q st sWorkList
  if workFold.2.2 && outRes.2.2 then
    let nextQ := (M.nextState qFin sInp sWork).map Fin.val
    let nextInputPos := movePosInt w.length inputPos (M.inputMove qFin sInp sWork : ℤ)
    let nextWorkPos := (List.finRange k).map fun i ↦
      workPos.getD i.val 0 + ((M.workAction qFin sInp sWork i).2 : ℤ)
    let nextCells := (List.finRange k).foldl
      (fun (acc : List CellLogEntry) (i : Fin k) ↦
        match workFold.2.1.getD i.val none with
        | none => acc
        | some v => ((i.val, workPos.getD i.val 0), v) :: acc)
      cells
    let outRat : Option RatWire :=
      match outRes.2.1 with
      | some (some ab) => some ab
      | _ => none
    (((nextQ, nextInputPos), ((nextWorkPos, nextCells), (outRes.1, outStatus))), outRat)
  else
    (((none, inputPos), ((workPos, cells), (gates, 2))), none)

private def simStep (w : List Bool) (st : SimState) : WordQueryComp Unit SimState :=
  if st.1.1.isSome then do
    let sWorkList ← queryWorkSigns k st.2.1.2 st.2.1.1 st.2.2.1
    let res := applySymTransition M w (st.1.1.getD 0) st sWorkList
    updateOutStatus res.1 res.2
  else pure st

private def encSimKey (k s : ℕ) : (Fin s × (CellSign × (Fin k → CellSign))) ↪ List Bool :=
  encPair ((⟨Fin.val, Fin.val_injective⟩ : Fin s ↪ ℕ).trans encNat)
    (encPair encCellSign (encFinCellSign k))

private def encSimWF :
    (GateList × (List (Option (Option RatWire)) × Bool)) ↪ List Bool :=
  encPair encGateList (encPair (encList (encOption (encOption encRatWire))) encBool)

private lemma computableInPolyTime_simKeyAndWork :
    ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        ((decodeQ M (p.1.2.1.1.getD 0), (inputSignOf p.1.1 p.1.2.1.2, decodeSWork (k := k) p.2)),
         (simWorkFold M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2,
          simOutRes M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2)))
      (encPair (encPair encBits encSimState) (encList encCellSign))
      (encPair (encSimKey k s)
        (encPair encSimWF
          (encPair encGateList (encPair (encOption (encOption encRatWire)) encBool)))) := by
  open ComputableInPolyTime in
  let encIn := encPair (encPair encBits encSimState) (encList encCellSign)
  have hw := (fst (encPair encBits encSimState) (encList encCellSign)).fst'
  have hst := (fst (encPair encBits encSimState) (encList encCellSign)).snd'
  have hsw := snd (encPair encBits encSimState) (encList encCellSign)
  have hqNat := optionGetDWithInput hst.fst'.fst' (const 0)
  have hpos := hst.fst'.snd'
  have hwp := hst.snd'.fst'.fst'
  have hcells := hst.snd'.fst'.snd'
  have hgates := hst.snd'.snd'.fst'
  have hwlen := unary_to_binary.comp (length_bits.comp hw)
  have hpos0 := hpos.decide_eq' (const 0)
  have hposGt := binary_lt' hwlen hpos
  have hposSub := binary_sub.comp (hpos.prod (const 1))
  have hbit : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦ p.1.1.getD (p.1.2.1.2 - 1) false)
      encIn encBool := by
    have hidx : ComputableInPolyTime
        (fun p : (List Bool × SimState) × List CellSign ↦ min (p.1.2.1.2 - 1) p.1.1.length)
        encIn encUnary := by
      have hlen_u := length_bits.comp hw
      have hmin_b := (binary_lt' hposSub hwlen).ite' hposSub hwlen
      have hmin_eq : ∀ p : (List Bool × SimState) × List CellSign,
          (if decide (p.1.2.1.2 - 1 < p.1.1.length) = true then
            p.1.2.1.2 - 1 else p.1.1.length) = min (p.1.2.1.2 - 1) p.1.1.length := fun p ↦ by
        simp only [decide_eq_true_eq, Nat.min_def]; split_ifs <;> omega
      exact (binary_to_unary_bounded hmin_b hlen_u (fun p ↦ by
        simpa only [Function.comp_apply] using
          (hmin_eq p).trans_le (Nat.min_le_right _ _))).of_enc_eq fun p ↦
            congrArg encUnary (by simpa only [Function.comp_apply] using (hmin_eq p).symm)
    refine (bitsGetDWithInput hw hidx false).of_enc_eq fun p ↦ congrArg encBool ?_
    by_cases hlt : p.1.2.1.2 - 1 < p.1.1.length
    · simp [Nat.min_eq_left hlt.le]
    · have hge : p.1.1.length ≤ p.1.2.1.2 - 1 := by omega
      simp [Nat.min_eq_right hge, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  have hinpOpt : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦ inputOptOf p.1.1 p.1.2.1.2)
      encIn (encOption encRatWire) := by
    have hbitRat : ComputableInPolyTime
        (fun p : (List Bool × SimState) × List CellSign ↦
          if p.1.1.getD (p.1.2.1.2 - 1) false then (some (0, 0) : Option RatWire)
          else some (1, 0)) encIn (encOption encRatWire) :=
      hbit.ite' (const (some (0, 0) : Option RatWire)) (const (some (1, 0) : Option RatWire))
    refine (hpos0.ite' (const (none : Option RatWire))
      (hposGt.ite' (const (none : Option RatWire)) hbitRat)).of_enc_eq fun p ↦ ?_
    unfold inputOptOf; by_cases h1 : p.1.2.1.2 = 0 <;>
      by_cases h2 : p.1.1.length < p.1.2.1.2 <;> simp [h1, h2]
  have hsInp : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦ inputSignOf p.1.1 p.1.2.1.2)
      encIn encCellSign := by
    have hbitSign : ComputableInPolyTime
        (fun p : (List Bool × SimState) × List CellSign ↦
          if p.1.1.getD (p.1.2.1.2 - 1) false then CellSign.pos else CellSign.zero)
        encIn encCellSign := hbit.ite' (const CellSign.pos) (const CellSign.zero)
    refine (hpos0.ite' (const CellSign.blank)
      (hposGt.ite' (const CellSign.blank) hbitSign)).of_enc_eq fun p ↦ ?_
    unfold inputSignOf; by_cases h1 : p.1.2.1.2 = 0 <;>
      by_cases h2 : p.1.1.length < p.1.2.1.2 <;> simp [h1, h2]
  let encFinS : Fin s ↪ List Bool := (⟨Fin.val, Fin.val_injective⟩ : Fin s ↪ ℕ).trans encNat
  have hqFin : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦ decodeQ M (p.1.2.1.1.getD 0))
      encIn encFinS := by
    refine ((binary_lt' hqNat (const s)).ite' hqNat (const M.q₀.val)).of_enc_eq fun p ↦ ?_
    dsimp only [decodeQ, encFinS, Function.Embedding.trans_apply]
    simp only [decide_eq_true_eq]; split_ifs <;> rfl
  have hsWorkFun : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦ decodeSWork (k := k) p.2)
      encIn (encFinCellSign k) := by
    have hmap : ComputableInPolyTime
        (fun p : (List Bool × SimState) × List CellSign ↦
          (List.finRange k).map fun i ↦ p.2.getD i.val .blank) encIn (encList encCellSign) :=
      mapConst (List.finRange k) fun i _ ↦ listGetDWithInput hsw (const i.val) .blank
    refine hmap.of_enc_eq fun p ↦ congrArg (encList encCellSign) ?_
    simp [decodeSWork, List.ofFn_eq_map]
  have hkey : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        (decodeQ M (p.1.2.1.1.getD 0), (inputSignOf p.1.1 p.1.2.1.2, decodeSWork (k := k) p.2)))
      encIn (encSimKey k s) := hqFin.prod (hsInp.prod hsWorkFun)
  have hworkOpts : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        (List.finRange k).map fun i ↦ lookupCell p.1.2.2.1.2 i.val (p.1.2.2.1.1.getD i.val 0))
      encIn (encList (encOption encRatWire)) :=
    mapConst (List.finRange k) fun i _ ↦ computableInPolyTime_lookupCell.comp
      (hcells.prod ((const i.val).prod (listGetDWithInput hwp (const i.val) 0)))
  have hworkStep (i : Fin k) : ComputableInPolyTime
      (fun q : ((List Bool × SimState) × List CellSign) ×
          (GateList × (List (Option (Option RatWire)) × Bool)) ↦
        simWorkStep M q.1.1.1 (q.1.1.2.1.1.getD 0) q.1.1.2 q.1.2 q.2 i)
      (encPair encIn encSimWF) encSimWF := by
    have hp := fst encIn encSimWF; have hacc := snd encIn encSimWF
    have hop_i := ((of_finite (encIn := encSimKey k s) (encOut := encRawOp)
      fun key : Fin s × (CellSign × (Fin k → CellSign)) ↦
        encodeBSSOp (M.workAction key.1 key.2.1 key.2.2 i).1).comp hkey).comp hp
    have hres := computableInPolyTime_evalSymOp.comp
      ((((hinpOpt.comp hp).prod (hworkOpts.comp hp)).prod
        ((hsw.comp hp).prod hacc.fst')).prod hop_i)
    exact (hres.fst'.prod ((listAppend' hacc.snd'.fst' (hres.snd'.fst'.cons' (const []))).prod
      (bool_and' hacc.snd'.snd' hres.snd'.snd'))).of_enc_eq fun _ ↦ rfl
  have hworkFold : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        simWorkFold M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2) encIn encSimWF :=
    computableInPolyTime_foldlConst (encA := encIn) (encB := encSimWF)
      (init := fun p : (List Bool × SimState) × List CellSign ↦ (p.1.2.2.2.1, ([], true)))
      (step := fun p acc i ↦ simWorkStep M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2 acc i)
      (List.finRange k) (hgates.prod ((const []).prod (const true))) (fun i _ ↦ hworkStep i)
  have houtOp := (of_finite (encIn := encSimKey k s) (encOut := encRawOp)
    fun key : Fin s × (CellSign × (Fin k → CellSign)) ↦
      encodeBSSOp (M.outputOp key.1 key.2.1 key.2.2)).comp hkey
  have houtRes : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        simOutRes M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2)
      encIn (encPair encGateList (encPair (encOption (encOption encRatWire)) encBool)) :=
    (computableInPolyTime_evalSymOp.comp
      (((hinpOpt.prod hworkOpts).prod (hsw.prod hworkFold.fst')).prod houtOp)).of_enc_eq
      fun _ ↦ rfl
  exact hkey.prod (hworkFold.prod houtRes)

private lemma computableInPolyTime_applySymTransition :
    ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        applySymTransition M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2)
      (encPair (encPair encBits encSimState) (encList encCellSign))
      (encPair encSimState (encOption encRatWire)) := by
  open ComputableInPolyTime in
  let encIn := encPair (encPair encBits encSimState) (encList encCellSign)
  let encKey := encSimKey k s
  have hw := (fst (encPair encBits encSimState) (encList encCellSign)).fst'
  have hst := (fst (encPair encBits encSimState) (encList encCellSign)).snd'
  have hpos := hst.fst'.snd'; have hwp := hst.snd'.fst'.fst'; have hcells := hst.snd'.fst'.snd'
  have hgates := hst.snd'.snd'.fst'; have host := hst.snd'.snd'.snd'
  have hwlen := unary_to_binary.comp (length_bits.comp hw)
  have hbase := computableInPolyTime_simKeyAndWork M
  have hkey := hbase.fst'; have hworkFold := hbase.snd'.fst'; have houtRes := hbase.snd'.snd'
  have hok := bool_and' hworkFold.snd'.snd' houtRes.snd'.snd'
  have hnextQ : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        (M.nextState (decodeQ M (p.1.2.1.1.getD 0))
          (inputSignOf p.1.1 p.1.2.1.2) (decodeSWork p.2)).map Fin.val)
      encIn (encOption encNat) :=
    (of_finite (encIn := encKey) (encOut := encOption encNat)
      fun key : Fin s × (CellSign × (Fin k → CellSign)) ↦
        (M.nextState key.1 key.2.1 key.2.2).map Fin.val).comp hkey
  have hinpMoveZ : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        (M.inputMove (decodeQ M (p.1.2.1.1.getD 0))
          (inputSignOf p.1.1 p.1.2.1.2) (decodeSWork p.2) : ℤ))
      encIn encIntBin :=
    (of_finite (encIn := encKey) (encOut := encIntBin)
      fun key : Fin s × (CellSign × (Fin k → CellSign)) ↦
        (M.inputMove key.1 key.2.1 key.2.2 : ℤ)).comp hkey
  have hnextInputPos : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        movePosInt p.1.1.length p.1.2.1.2
          (M.inputMove (decodeQ M (p.1.2.1.1.getD 0))
            (inputSignOf p.1.1 p.1.2.1.2) (decodeSWork p.2) : ℤ))
      encIn encNat := by
    have hpZ := intBin_add' (intBin_natCast.comp hpos) hinpMoveZ
    have hlen1 := binary_add' hwlen (const 1)
    have hlen1Z := intBin_add' (intBin_natCast.comp hwlen) (const 1)
    have hres := (intBin_isNeg.comp hpZ).ite' (const 0)
      ((intBin_lt' hlen1Z hpZ).ite' hlen1 (intBin_natAbs.comp hpZ))
    refine hres.of_enc_eq fun p ↦ congrArg encNat ?_
    unfold movePosInt
    dsimp only [Function.comp_apply]
    let z : ℤ := (p.1.2.1.2 : ℤ) + (M.inputMove (decodeQ M (p.1.2.1.1.getD 0))
      (inputSignOf p.1.1 p.1.2.1.2) (decodeSWork p.2) : ℤ)
    change (if z < 0 then 0 else if (p.1.1.length : ℤ) + 1 < z then p.1.1.length + 1
      else z.toNat) = (if decide (z < 0) = true then 0 else
      if decide ((p.1.1.length : ℤ) + 1 < z) = true then p.1.1.length + 1 else z.natAbs)
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  have hnextWorkPos : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        (List.finRange k).map fun i ↦
          p.1.2.2.1.1.getD i.val 0 +
            ((M.workAction (decodeQ M (p.1.2.1.1.getD 0))
              (inputSignOf p.1.1 p.1.2.1.2) (decodeSWork p.2) i).2 : ℤ))
      encIn (encList encIntBin) :=
    mapConst (List.finRange k) fun i _ ↦
      intBin_add' (listGetDWithInput hwp (const i.val) 0)
        ((of_finite (encIn := encKey) (encOut := encIntBin)
          fun key : Fin s × (CellSign × (Fin k → CellSign)) ↦
            ((M.workAction key.1 key.2.1 key.2.2 i).2 : ℤ)).comp hkey)
  have hnextCells : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        (List.finRange k).foldl
          (fun (acc : List CellLogEntry) (i : Fin k) ↦
            match (simWorkFold M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2).2.1.getD i.val none with
            | none => acc
            | some v => ((i.val, p.1.2.2.1.1.getD i.val 0), v) :: acc)
          p.1.2.2.1.2)
      encIn (encList encCellLogEntry) := by
    refine computableInPolyTime_foldlConst (List.finRange k) hcells fun i _ ↦ ?_
    have hp := fst encIn (encList encCellLogEntry)
    have hacc := snd encIn (encList encCellLogEntry)
    have hwi := listGetDWithInput (hworkFold.snd'.fst'.comp hp) (const i.val) none
    have hv := optionGetDWithInput hwi (const (none : Option RatWire))
    have hentry := ((const (encOut := encNat) i.val).prod
      (listGetDWithInput (hwp.comp hp) (const i.val) 0)).prod hv
    have hres := (optionIsSome hwi).ite' (hentry.cons' hacc) hacc
    refine hres.of_enc_eq fun q ↦ congrArg (encList encCellLogEntry) ?_
    dsimp only [Function.comp_apply]
    have hopt : ∀ x : Option (Option RatWire),
        (match x with
          | none => q.2
          | some v => ((i.val, q.1.1.2.2.1.1.getD i.val 0), v) :: q.2) =
        if x.isSome = true then
          ((i.val, q.1.1.2.2.1.1.getD i.val 0), x.getD none) :: q.2
        else q.2 := by rintro (_ | v) <;> rfl
    exact hopt _
  have houtRat : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        match (simOutRes M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2).2.1 with
        | some (some ab) => some ab
        | _ => none)
      encIn (encOption encRatWire) := by
    have hflat := optionGetDWithInput houtRes.snd'.fst' (const none)
    refine hflat.of_enc_eq fun p ↦ congrArg (encOption encRatWire) ?_
    rcases (simOutRes M p.1.1 (p.1.2.1.1.getD 0) p.1.2 p.2).2.1 with _ | (_ | ab) <;> rfl
  have hokBranch := ((hnextQ.prod hnextInputPos).prod
    ((hnextWorkPos.prod hnextCells).prod (houtRes.fst'.prod host))).prod houtRat
  have hfailBranch : ComputableInPolyTime
      (fun p : (List Bool × SimState) × List CellSign ↦
        ((((none : Option ℕ), p.1.2.1.2), ((p.1.2.2.1.1, p.1.2.2.1.2), (p.1.2.2.2.1, 2))),
          (none : Option RatWire))) encIn (encPair encSimState (encOption encRatWire)) :=
    (((const (none : Option ℕ)).prod hpos).prod
      ((hwp.prod hcells).prod (hgates.prod (const 2)))).prod (const (none : Option RatWire))
  refine (hok.ite' hokBranch hfailBranch).of_enc_eq fun p ↦
    congrArg (encPair encSimState (encOption encRatWire)) ?_
  unfold applySymTransition; rfl

private lemma isOraclePPTOn_simStep :
    IsOraclePPTOn (encPair encBits encSimState) encSimState
      (fun p : List Bool × SimState ↦
        OracleComp.interpret ProbOracleComp.query (simStep M p.1 p.2)) := by
  open ComputableInPolyTime in
  have hst := snd encBits encSimState
  have hlive : IsOraclePPTOn (encPair encBits encSimState) encSimState
      (fun p : List Bool × SimState ↦ OracleComp.interpret ProbOracleComp.query (do
        let sWorkList ← queryWorkSigns k p.2.2.1.2 p.2.2.1.1 p.2.2.2.1
        let res := applySymTransition M p.1 (p.2.1.1.getD 0) p.2 sWorkList
        updateOutStatus res.1 res.2)) := by
    have hq := (isOraclePPTOn_queryWorkSigns k).preprocess
      (hst.snd'.fst'.snd'.prod (hst.snd'.fst'.fst'.prod hst.snd'.snd'.fst'))
    have hcont : IsOraclePPTOn (encPair (encPair encBits encSimState) (encList encCellSign))
        encSimState (fun pair : (List Bool × SimState) × List CellSign ↦
          let res := applySymTransition M pair.1.1 (pair.1.2.1.1.getD 0) pair.1.2 pair.2
          OracleComp.interpret ProbOracleComp.query (updateOutStatus res.1 res.2)) :=
      isOraclePPTOn_updateOutStatus.preprocess (computableInPolyTime_applySymTransition M)
    have h := IsOraclePPTOn.bind_with
      (second := fun (p : List Bool × SimState) (sWorkList : List CellSign) ↦
        let res := applySymTransition M p.1 (p.2.1.1.getD 0) p.2 sWorkList
        OracleComp.interpret ProbOracleComp.query (updateOutStatus res.1 res.2)) hq hcont
    have heq : (fun p : List Bool × SimState ↦ OracleComp.interpret ProbOracleComp.query (do
          let sWorkList ← queryWorkSigns k p.2.2.1.2 p.2.2.1.1 p.2.2.2.1
          let res := applySymTransition M p.1 (p.2.1.1.getD 0) p.2 sWorkList
          updateOutStatus res.1 res.2)) =
        (fun p : List Bool × SimState ↦ do
          let sWorkList ← OracleComp.interpret ProbOracleComp.query
            (queryWorkSigns k p.2.2.1.2 p.2.2.1.1 p.2.2.2.1)
          let res := applySymTransition M p.1 (p.2.1.1.getD 0) p.2 sWorkList
          OracleComp.interpret ProbOracleComp.query (updateOutStatus res.1 res.2)) := by
      funext p; simp only [OracleComp.interpret_bind]
    rw [heq]; exact h
  have hcond := IsOraclePPTOn.cond (optionIsSome hst.fst'.fst') hlive hst.isOraclePPTOn
  have hcond_eq : (fun p : List Bool × SimState ↦
        OracleComp.interpret ProbOracleComp.query (simStep M p.1 p.2)) =
      (fun p : List Bool × SimState ↦
        if p.2.1.1.isSome then OracleComp.interpret ProbOracleComp.query (do
          let sWorkList ← queryWorkSigns k p.2.2.1.2 p.2.2.1.1 p.2.2.2.1
          let res := applySymTransition M p.1 (p.2.1.1.getD 0) p.2 sWorkList
          updateOutStatus res.1 res.2)
        else pure p.2) := by
    funext p; unfold simStep; by_cases h : p.2.1.1.isSome <;> simp [h]
  rw [hcond_eq]; exact hcond

/-! ### Step-by-step size invariant and exact simulation invariant -/

private def SimSizeInv (w : List Bool) (t : ℕ) (st : SimState) : Prop :=
  Program.IsCodeFrom constFreeSignature 0 0 st.2.2.1 ∧
  2 ≤ st.2.2.1.length ∧
  st.2.2.1.length ≤ 2 + 4 * (k + 1) * t ∧
  (∀ q, st.1.1 = some q → q < s) ∧
  st.1.2 < w.length + 2 ∧
  st.2.1.1.length = k ∧
  (∀ z ∈ st.2.1.1, z.natAbs ≤ t) ∧
  st.2.1.2.length ≤ k * t ∧
  (∀ e ∈ st.2.1.2, e.1.1 < k ∧ e.1.2.natAbs ≤ t ∧
    ∀ ab, e.2 = some ab → ab.1 < st.2.2.1.length ∧ ab.2 < st.2.2.1.length) ∧
  st.2.2.2 ≤ 2

private lemma simSizeInv_init (w : List Bool) :
    SimSizeInv (k := k) (s := s) w 0
      ((some M.q₀.val, 1), ((List.replicate k 0, []), (initGates, 0))) := by
  refine ⟨isCodeFrom_initGates, by simp, by simp, fun q hq ↦ by cases hq; exact M.q₀.isLt,
    by dsimp only; omega, by simp, fun z hz ↦ by rw [List.mem_replicate] at hz; simp [hz.2],
    by simp, fun _ he ↦ by simp at he, by dsimp only; decide⟩

private lemma simSizeInv_preserve (w : List Bool) (t : ℕ) (st : SimState)
    (hinv : SimSizeInv (k := k) (s := s) w t st)
    (next : SimState)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (simStep M w st))) :
    SimSizeInv (k := k) (s := s) w (t + 1) next := by
  obtain ⟨hc, hlen2, hlen_le, hq_lt, hpos_lt, hwp_len, hwp_abs, hcells_len, hcells_wf, hout_le⟩ :=
    hinv
  unfold simStep at hnext
  split_ifs at hnext with hlive
  · simp only [OracleComp.interpret_bind] at hnext
    obtain ⟨sWorkList, _, hnext2⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
    set res := applySymTransition M w (st.1.1.getD 0) st sWorkList
    have hres_inv : SimSizeInv (k := k) (s := s) w (t + 1) res.1 ∧
        (∀ ab, res.2 = some ab → ab.1 < res.1.2.2.1.length ∧ ab.2 < res.1.2.2.1.length) := by
      unfold res applySymTransition simOutRes simWorkFold simWorkStep; dsimp only
      set inpOpt := inputOptOf w st.1.2
      set workOpts := (List.finRange k).map fun i ↦
        lookupCell st.2.1.2 i.val (st.2.1.1.getD i.val 0)
      have hinp_wf : ∀ ab, inpOpt = some ab → ab.1 < st.2.2.1.length ∧ ab.2 < st.2.2.1.length :=
        fun ab hab ↦ by
          unfold inpOpt inputOptOf at hab; split_ifs at hab <;> cases hab <;>
            exact ⟨by omega, by omega⟩
      have hlookup_wf : ∀ i z ab, lookupCell st.2.1.2 i z = some ab →
          ab.1 < st.2.2.1.length ∧ ab.2 < st.2.2.1.length := fun i z ab hab ↦
        let ⟨e, he, he2⟩ := lookupCell_mem_of_eq_some hab; (hcells_wf e he).2.2 ab he2
      have hwk_wf : ∀ o ∈ workOpts, ∀ ab, o = some ab →
          ab.1 < st.2.2.1.length ∧ ab.2 < st.2.2.1.length := fun o ho ab hab ↦
        let ⟨i, _, hi⟩ := List.mem_map.mp ho; hlookup_wf i.val _ ab (hi ▸ hab)
      have hfold_wf : ∀ l : List (Fin k),
          let wf := l.foldl
            (fun (acc : GateList × (List (Option (Option RatWire)) × Bool)) (i : Fin k) ↦
              let r := evalSymOp inpOpt workOpts sWorkList acc.1
                (encodeBSSOp (M.workAction (decodeQ M (st.1.1.getD 0))
                  (inputSignOf w st.1.2) (decodeSWork sWorkList) i).1)
              (r.1, (acc.2.1 ++ [r.2.1], acc.2.2 && r.2.2)))
            (st.2.2.1, ([], true))
          Program.IsCodeFrom constFreeSignature 0 0 wf.1 ∧
            st.2.2.1.length ≤ wf.1.length ∧
            wf.1.length ≤ st.2.2.1.length + 4 * l.length ∧
            (∀ wOpt ∈ wf.2.1, ∀ v, wOpt = some v → ∀ ab, v = some ab →
              ab.1 < wf.1.length ∧ ab.2 < wf.1.length) := by
        intro l
        induction l using List.reverseRecOn with
        | nil => exact ⟨hc, le_rfl, by simp, fun _ h ↦ by simp at h⟩
        | append_singleton l i ih =>
          dsimp only at ih ⊢
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨hc1, hge1, hle1, hmem1⟩ := ih
          have hstep := evalSymOp_wf (inpOpt := inpOpt) (workOpts := workOpts)
            (sWorkList := sWorkList) (gates := _)
            (op := encodeBSSOp (M.workAction (decodeQ M (st.1.1.getD 0))
              (inputSignOf w st.1.2) (decodeSWork sWorkList) i).1)
            hc1 (by omega)
            (fun ab hab ↦ let ⟨a, b⟩ := hinp_wf ab hab; ⟨by omega, by omega⟩)
            (fun o ho ab hab ↦ let ⟨a, b⟩ := hwk_wf o ho ab hab; ⟨by omega, by omega⟩)
          obtain ⟨hc2, hge2, hle2, _, hr2⟩ := hstep
          refine ⟨hc2, hge1.trans hge2, by simp; omega, fun wOpt hwOpt v hv ab hab ↦ ?_⟩
          rw [List.mem_append, List.mem_singleton] at hwOpt
          rcases hwOpt with hm | rfl
          · obtain ⟨a, b⟩ := hmem1 wOpt hm v hv ab hab
            exact ⟨Nat.lt_of_lt_of_le a hge2, Nat.lt_of_lt_of_le b hge2⟩
          · exact hr2 v hv ab hab
      obtain ⟨hcF, hgeF, hleF, hmemF⟩ := hfold_wf (List.finRange k)
      set wf := (List.finRange k).foldl
        (fun (acc : GateList × (List (Option (Option RatWire)) × Bool)) (i : Fin k) ↦
          let r := evalSymOp inpOpt workOpts sWorkList acc.1
            (encodeBSSOp (M.workAction (decodeQ M (st.1.1.getD 0))
              (inputSignOf w st.1.2) (decodeSWork sWorkList) i).1)
          (r.1, (acc.2.1 ++ [r.2.1], acc.2.2 && r.2.2))) (st.2.2.1, ([], true))
      rw [List.length_finRange] at hleF
      have houtStep := evalSymOp_wf (inpOpt := inpOpt) (workOpts := workOpts)
        (sWorkList := sWorkList) (gates := wf.1)
        (op := encodeBSSOp (M.outputOp (decodeQ M (st.1.1.getD 0))
          (inputSignOf w st.1.2) (decodeSWork sWorkList)))
        hcF (by omega)
        (fun ab hab ↦ let ⟨a, b⟩ := hinp_wf ab hab; ⟨by omega, by omega⟩)
        (fun o ho ab hab ↦ let ⟨a, b⟩ := hwk_wf o ho ab hab; ⟨by omega, by omega⟩)
      obtain ⟨hcO, hgeO, hleO, _, hrO⟩ := houtStep
      set oR := evalSymOp inpOpt workOpts sWorkList wf.1
        (encodeBSSOp (M.outputOp (decodeQ M (st.1.1.getD 0))
          (inputSignOf w st.1.2) (decodeSWork sWorkList)))
      split_ifs
      · refine ⟨⟨hcO, hlen2.trans (hgeF.trans hgeO), ?_, ?_, ?_, by simp, ?_, ?_, ?_, hout_le⟩, ?_⟩
        · have hm : 4 * (k + 1) * (t + 1) = 4 * (k + 1) * t + 4 * k + 4 := by ring
          exact (hleO.trans (Nat.add_le_add_right hleF 4)).trans (by omega)
        · intro q hq
          rcases Option.map_eq_some_iff.mp hq with ⟨qf, _, rfl⟩
          exact qf.isLt
        · rw [movePosInt_eq_moveInputPosNat]
          rw [← val_moveInputPos_eq_moveInputPosNat ⟨st.1.2, hpos_lt⟩]
          exact (moveInputPos ⟨st.1.2, hpos_lt⟩ _).isLt
        · intro z hz
          rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
          have hz0 : (st.2.1.1.getD i.val 0).natAbs ≤ t := by
            rcases List.getD_mem_or st.2.1.1 i.val 0 with hm | h0
            · exact hwp_abs _ hm
            · rw [h0]; simp
          have hm_abs : (((M.workAction (decodeQ M (st.1.1.getD 0)) (inputSignOf w st.1.2)
              (decodeSWork sWorkList) i).2 : ℤ)).natAbs ≤ 1 := by
            cases (M.workAction (decodeQ M (st.1.1.getD 0)) (inputSignOf w st.1.2)
              (decodeSWork sWorkList) i).2 <;> decide
          have := Int.natAbs_add_le (st.2.1.1.getD i.val 0)
            ((M.workAction (decodeQ M (st.1.1.getD 0)) (inputSignOf w st.1.2)
              (decodeSWork sWorkList) i).2 : ℤ)
          omega
        · have hcl : ∀ l : List (Fin k),
              (l.foldl (fun (acc : List CellLogEntry) (i : Fin k) ↦
                match wf.2.1.getD i.val none with
                | none => acc
                | some v => ((i.val, st.2.1.1.getD i.val 0), v) :: acc) st.2.1.2).length ≤
                st.2.1.2.length + l.length := by
            intro l
            induction l using List.reverseRecOn with
            | nil => simp
            | append_singleton l i ih =>
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
              rcases wf.2.1.getD i.val none with _ | _
              · simp only [List.length_append, List.length_singleton]; omega
              · simp only [List.length_cons, List.length_append]; omega
          have h1 := hcl (List.finRange k)
          rw [List.length_finRange] at h1
          nlinarith
        · have hcw : ∀ l : List (Fin k),
              ∀ e ∈ l.foldl (fun (acc : List CellLogEntry) (i : Fin k) ↦
                match wf.2.1.getD i.val none with
                | none => acc
                | some v => ((i.val, st.2.1.1.getD i.val 0), v) :: acc) st.2.1.2,
              e.1.1 < k ∧ e.1.2.natAbs ≤ t + 1 ∧
                ∀ ab, e.2 = some ab → ab.1 < oR.1.length ∧ ab.2 < oR.1.length := by
            intro l
            induction l using List.reverseRecOn with
            | nil =>
              intro e he
              obtain ⟨hi, hz, hab⟩ := hcells_wf e he
              exact ⟨hi, by omega, fun ab h ↦ let ⟨a, b⟩ := hab ab h;
                ⟨Nat.lt_of_lt_of_le a (hgeF.trans hgeO), Nat.lt_of_lt_of_le b (hgeF.trans hgeO)⟩⟩
            | append_singleton l i ih =>
              intro e he
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at he
              rcases hget : wf.2.1.getD i.val none with _ | v
              · rw [hget] at he; exact ih e he
              · rw [hget] at he
                rcases List.mem_cons.mp he with rfl | he'
                · have hz0 : (st.2.1.1.getD i.val 0).natAbs ≤ t := by
                    rcases List.getD_mem_or st.2.1.1 i.val 0 with hm | h0
                    · exact hwp_abs _ hm
                    · rw [h0]; simp
                  refine ⟨i.isLt, hz0.trans (Nat.le_succ t), fun ab hab ↦ ?_⟩
                  rcases List.getD_mem_or wf.2.1 i.val none with hm | hnone
                  · rw [hget] at hm
                    obtain ⟨a, b⟩ := hmemF (some v) hm v rfl ab hab
                    exact ⟨Nat.lt_of_lt_of_le a hgeO, Nat.lt_of_lt_of_le b hgeO⟩
                  · rw [hnone] at hget; cases hget
                · exact ih e he'
          exact hcw (List.finRange k)
        · intro ab hab
          rcases ho : oR.2.1 with _ | (_ | ab') <;> rw [ho] at hab
          · cases hab
          · cases hab
          · cases hab; exact hrO (some ab) ho ab rfl
      · refine ⟨⟨hc, hlen2, by nlinarith, (fun _ h ↦ by cases h), hpos_lt, hwp_len,
          (fun z hz ↦ by have := hwp_abs z hz; omega), by nlinarith,
          (fun e he ↦ let ⟨a, b, c⟩ := hcells_wf e he; ⟨a, by omega, c⟩), le_rfl⟩,
          fun _ h ↦ by cases h⟩
    obtain ⟨⟨hc', hlen2', hlen_le', hq_lt', hpos_lt', hwp_len', hwp_abs',
      hcells_len', hcells_wf', hout_le'⟩, _⟩ := hres_inv
    unfold updateOutStatus at hnext2
    split_ifs at hnext2
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_pure] at hnext2
      obtain ⟨q1, _, hnext3⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext2
      obtain ⟨q2, _, hnext4⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext3
      rw [OracleComp.eq_of_mem_supportWith_pure hnext4]
      exact ⟨hc', hlen2', hlen_le', hq_lt', hpos_lt', hwp_len', hwp_abs',
        hcells_len', hcells_wf', by split_ifs <;> (dsimp only; decide)⟩
    · rw [OracleComp.eq_of_mem_supportWith_pure hnext2]
      exact ⟨hc', hlen2', hlen_le', hq_lt', hpos_lt', hwp_len', hwp_abs',
        hcells_len', hcells_wf', le_rfl⟩
    · rw [OracleComp.eq_of_mem_supportWith_pure hnext2]
      exact ⟨hc', hlen2', hlen_le', hq_lt', hpos_lt', hwp_len', hwp_abs',
        hcells_len', hcells_wf', hout_le'⟩
  · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    exact ⟨hc, hlen2, by nlinarith, hq_lt, hpos_lt, hwp_len,
      fun z hz ↦ by have := hwp_abs z hz; omega, by nlinarith,
      fun e he ↦ let ⟨a, b, c⟩ := hcells_wf e he; ⟨a, by omega, c⟩, hout_le⟩

private lemma encSimState_length_le_of_inv (w : List Bool) {t T : ℕ} (ht : t ≤ T)
    {st : SimState} (hinv : SimSizeInv (k := k) (s := s) w t st) :
    (encSimState st).length ≤
      1000 * (s + k + w.length + T + 4) * (k + 4) * (4 * (k + 1) * T + 10) := by
  obtain ⟨hc, hlen2, hlen_le, hq_lt, hpos_lt, hwp_len, hwp_abs, hcells_len, hcells_wf, hout_le⟩ :=
    hinv
  have hlist_bd {α : Type} (e : α ↪ List Bool) (K : ℕ) :
      ∀ l : List α, (∀ x ∈ l, (e x).length ≤ K) →
        (encList e l).length ≤ l.length * (2 * K + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      have hx := hl x (by simp)
      have hxs := ih (fun u hu ↦ hl u (by simp [hu]))
      rw [length_encList] at hxs ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hxs ⊢
      nlinarith
  have hnat_len (n : ℕ) : (encNat n).length ≤ n := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self n
  have hint_len (z : ℤ) : (encIntBin z).length ≤ z.natAbs + 1 := by
    simp only [encIntBin_apply, List.length_cons, Nat.size_eq_bits_len]
    have := Nat.size_le_self z.natAbs; omega
  have hG : st.2.2.1.length ≤ 4 * (k + 1) * T + 2 := by
    have : 4 * (k + 1) * t ≤ 4 * (k + 1) * T := Nat.mul_le_mul_left _ ht
    omega
  have h1 : (encOption encNat st.1.1).length ≤ s + 2 := by
    rcases h : st.1.1 with _ | q
    · simp [encOption_none]
    · have := hq_lt q h
      have := hnat_len q
      simp only [encOption_some, List.length_cons]; omega
  have h2 : (encNat st.1.2).length ≤ w.length + 2 := (hnat_len _).trans (by omega)
  have h3 : (encList encIntBin st.2.1.1).length ≤ k * (2 * T + 3) := by
    have hb := hlist_bd encIntBin (T + 1) st.2.1.1 fun z hz ↦
      (hint_len z).trans (by have := hwp_abs z hz; omega)
    rw [hwp_len] at hb
    exact hb.trans (Nat.mul_le_mul_left k (by omega))
  have h4 : (encList encCellLogEntry st.2.1.2).length ≤
      (k * T) * (2 * (4 * k + 4 * T + 12 * (k + 1) * T + 24) + 1) := by
    have hb := hlist_bd encCellLogEntry (4 * k + 4 * T + 12 * (k + 1) * T + 24) st.2.1.2
      fun e he ↦ by
        obtain ⟨hi, hz, hab⟩ := hcells_wf e he
        have he1 : (encPair encNat encIntBin e.1).length ≤ 2 * k + 2 * T + 5 := by
          rw [length_encPair]
          have := hnat_len e.1.1; have := hint_len e.1.2; omega
        have he2 : (encOption encRatWire e.2).length ≤ 12 * (k + 1) * T + 10 := by
          rcases h : e.2 with _ | ab
          · simp [encOption_none]
          · obtain ⟨ha, hb'⟩ := hab ab h
            have ha' := hnat_len ab.1; have hb'' := hnat_len ab.2
            have h12 : 12 * (k + 1) * T = 3 * (4 * (k + 1) * T) := by ring
            rw [encOption_some, List.length_cons, length_encRatWire]
            omega
        rw [length_encCellLogEntry]
        omega
    exact hb.trans (Nat.mul_le_mul_right _ (hcells_len.trans (Nat.mul_le_mul_left k ht)))
  have h5 : (encGateList st.2.2.1).length ≤
      (4 * (k + 1) * T + 2) * (2 * (16 * (4 * (k + 1) * T + 2) + 20) + 1) := by
    have hvalid := (Circuit.isSome_ofCode_iff (σ := constFreeSignature) (n := 0) (m := 1)
      (code := (st.2.2.1, [0]))).mpr ⟨hc, rfl, fun w hw ↦ by
        simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega⟩
    have hgate_bd : ∀ g ∈ st.2.2.1,
        (Circuit.encGate encConstFreeOp g).length ≤ 16 * (4 * (k + 1) * T + 2) + 20 := by
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      have hjv := (Circuit.isSome_ofCode_iff.mp hvalid).1.getElem j hj
      have har : st.2.2.1[j].2.length ≤ 2 := by rw [hjv.1]; cases st.2.2.1[j].1 <;> decide
      have hop : (encConstFreeOp st.2.2.1[j].1).length ≤ 4 := by
        cases st.2.2.1[j].1 <;> decide
      have hargs : (encList encNat st.2.2.1[j].2).length ≤
          2 * (2 * (4 * (k + 1) * T + 2) + 1) := by
        have h' := hlist_bd encNat (4 * (k + 1) * T + 2) st.2.2.1[j].2 fun u hu ↦
          (hnat_len u).trans (by have := hjv.2 u hu; omega)
        exact h'.trans (Nat.mul_le_mul_right _ har)
      rw [Circuit.encGate, length_encPair]
      omega
    have hb := hlist_bd (Circuit.encGate encConstFreeOp) (16 * (4 * (k + 1) * T + 2) + 20)
      st.2.2.1 hgate_bd
    exact hb.trans (Nat.mul_le_mul_right _ hG)
  have h6 : (encNat st.2.2.2).length ≤ 2 := (hnat_len _).trans hout_le
  simp only [encSimState, length_encPair]
  set A := s + k + w.length + T + 4
  set B := 4 * (k + 1) * T + 10
  have hA1 : s + 2 ≤ A := by omega
  have hA2 : w.length + 2 ≤ A := by omega
  have hA3 : 2 * T + 3 ≤ 2 * A := by omega
  have hB1 : 4 * (k + 1) * T + 2 ≤ B := by omega
  have hB_le : B ≤ 5 * A * (k + 4) := by
    have hkT : (k + 1) * T ≤ A * (k + 4) :=
      Nat.mul_le_mul (by omega) (by omega) |>.trans_eq (Nat.mul_comm _ _)
    have h4 : 4 * ((k + 1) * T) ≤ 4 * (A * (k + 4)) := Nat.mul_le_mul_left 4 hkT
    have h10 : 10 ≤ A * (k + 4) := (by decide : 10 ≤ 4 * 4).trans
      (Nat.mul_le_mul (show 4 ≤ A by omega) (show 4 ≤ k + 4 by omega))
    have hB_eq : B = 4 * ((k + 1) * T) + 10 := by dsimp only [B]; ring
    have h5A : 5 * A * (k + 4) = 5 * (A * (k + 4)) := by ring
    omega
  set M := A * (k + 4) * B
  have hB_eq : B = 4 * ((k + 1) * T) + 10 := by dsimp only [B]; ring
  have h1' : (encOption encNat st.1.1).length ≤ A := h1.trans hA1
  have h2' : (encNat st.1.2).length ≤ A := h2.trans hA2
  have h3' : (encList encIntBin st.2.1.1).length ≤ 2 * (A * (k + 4)) :=
    h3.trans ((Nat.mul_le_mul (show k ≤ k + 4 by omega) hA3).trans_eq (by ring))
  have h4' : (encList encCellLogEntry st.2.1.2).length ≤ 40 * M := by
    have hkT : k * T ≤ B := by
      have : k * T ≤ (k + 1) * T := Nat.mul_le_mul_right T (by omega)
      omega
    have hmid : 2 * (4 * k + 4 * T + 12 * (k + 1) * T + 24) + 1 ≤ 8 * A + 6 * B := by
      have h12 : 12 * (k + 1) * T = 3 * (4 * ((k + 1) * T)) := by ring
      omega
    have h86 : 8 * A + 6 * B ≤ 40 * (A * (k + 4)) := by
      have hA_le : 8 * A ≤ 8 * (A * (k + 4)) := by
        rw [← mul_assoc]; exact Nat.le_mul_of_pos_right (8 * A) (by omega)
      have hB_le' : B ≤ 5 * (A * (k + 4)) := hB_le.trans_eq (by ring)
      omega
    exact (h4.trans (Nat.mul_le_mul hkT (hmid.trans h86))).trans_eq (by dsimp only [M]; ring)
  have h5' : (encGateList st.2.2.1).length ≤ 200 * M := by
    have hmid : 2 * (16 * (4 * (k + 1) * T + 2) + 20) + 1 ≤ 40 * B := by
      have h1 : 4 * (k + 1) * T = 4 * ((k + 1) * T) := by ring
      omega
    exact (h5.trans (Nat.mul_le_mul hB1 hmid)).trans (by
      calc B * (40 * B) = 40 * B * B := by ring
        _ ≤ 40 * (5 * A * (k + 4)) * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 40 hB_le)
        _ = 200 * M := by dsimp only [M]; ring)
  have hAB : 1 ≤ M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hA_le_AB : A ≤ M := (by ring : A = A * 1 * 1).trans_le
    (Nat.mul_le_mul (Nat.mul_le_mul_left A (by omega)) (by omega))
  have hAk_le_AB : A * (k + 4) ≤ M :=
    (by ring : A * (k + 4) = A * (k + 4) * 1).trans_le (Nat.mul_le_mul_left _ (by omega))
  have hrhs : 1000 * A * (k + 4) * B = 1000 * M := by dsimp only [M]; ring
  omega

private def SimTrack (w : List Bool) (st : SimState)
    (cfg : Cfg k ℝ (Fin s) (boolListToReal w)) : Prop :=
  Program.IsCodeFrom constFreeSignature 0 0 st.2.2.1 ∧
  2 ≤ st.2.2.1.length ∧
  (evalZCode st.2.2.1).getD 0 0 = 1 ∧
  (evalZCode st.2.2.1).getD 1 0 = 0 ∧
  st.1.1 = cfg.state.map Fin.val ∧
  st.1.2 = cfg.inputPos.val ∧
  st.2.1.1.length = k ∧
  (∀ i : Fin k, st.2.1.1.getD i.val 0 = cfg.workTapePos i) ∧
  (∀ e ∈ st.2.1.2, ∀ ab, e.2 = some ab →
    ab.1 < st.2.2.1.length ∧ ab.2 < st.2.2.1.length ∧
    (evalZCode st.2.2.1).getD ab.2 0 ≠ 0) ∧
  (∀ (i : Fin k) (z : ℤ),
    optRatVal st.2.2.1 (lookupCell st.2.1.2 i.val z) = cfg.workTapes i z) ∧
  (st.2.2.2 = 0 ↔ cfg.output = []) ∧
  (st.2.2.2 = 1 ↔ cfg.output = [1]) ∧
  st.2.2.2 ≤ 2

private lemma simTrack_init (w : List Bool) :
    SimTrack (k := k) (s := s) w ((some M.q₀.val, 1), ((List.replicate k 0, []), (initGates, 0)))
      (Cfg.init M.q₀ (boolListToReal w)) := by
  refine ⟨isCodeFrom_initGates, by simp, by rw [evalZCode_initGates]; rfl,
    by rw [evalZCode_initGates]; rfl, rfl, by simp, by simp,
    fun i ↦ by simp,
    fun _ h ↦ by simp at h, fun _ _ ↦ by rw [lookupCell_nil, optRatVal_none]; rfl,
    by simp, by simp, by dsimp only; decide⟩

private lemma simTrack_step (w : List Bool) (st : SimState)
    (cfg : Cfg k ℝ (Fin s) (boolListToReal w)) (htr : SimTrack (k := k) (s := s) w st cfg) :
    SimTrack (k := k) (s := s) w
      (OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP)) (simStep M w st))
      (M.step cfg) := by
  obtain ⟨hc, hlen2, h0, h1, hq_eq, hpos_eq, hwp_len, hwp_eq, hcells_wf, hcells_val,
    hout0, hout1, hout_le⟩ := htr
  rcases hcfg_q : cfg.state with _ | q
  · rw [M.step_of_state_none hcfg_q]
    have hst_none : st.1.1 = none := by rw [hq_eq, hcfg_q]; rfl
    unfold simStep
    simp only [hst_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_pure]
    exact ⟨hc, hlen2, h0, h1, hq_eq, hpos_eq, hwp_len, hwp_eq, hcells_wf, hcells_val,
      hout0, hout1, hout_le⟩
  · have hst_some : st.1.1 = some q.val := by rw [hq_eq, hcfg_q]; rfl
    have hlookup_wf : ∀ i z ab, lookupCell st.2.1.2 i z = some ab →
        ab.1 < st.2.2.1.length ∧ ab.2 < st.2.2.1.length ∧
        (evalZCode st.2.2.1).getD ab.2 0 ≠ 0 := by
      intro i z ab hab
      obtain ⟨e, he, he2⟩ := lookupCell_mem_of_eq_some hab
      exact hcells_wf e he ab he2
    unfold simStep
    simp only [hst_some, Option.isSome_some, ↓reduceIte, OracleComp.interpret_bind]
    set sWorkList : List CellSign := OracleComp.interpret (m := Id)
      (languageOracle (encIntSLP '' PosSLP)) (queryWorkSigns k st.2.1.2 st.2.1.1 st.2.2.1)
    have hsw_eq (i : Fin k) : sWorkList.getD i.val .blank = cellSign (cfg.workTapeSymbols i) := by
      have h := getD_interpret_queryWorkSigns (cells := st.2.1.2) (workPos := st.2.1.1)
        hc hlen2 h1 (fun j _ ab hab ↦ hlookup_wf j (st.2.1.1.getD j 0) ab hab) i.isLt
      rw [h, hwp_eq i, hcells_val i (cfg.workTapePos i)]
      rfl
    have hdecSW : decodeSWork sWorkList = fun i ↦ cellSign (cfg.workTapeSymbols i) :=
      funext hsw_eq
    have hpos_lt : st.1.2 < w.length + 2 := by
      rw [hpos_eq]; simpa [length_boolListToReal] using cfg.inputPos.isLt
    have hinpSpec := inputOptOf_spec hpos_lt h0 h1
    have hinp_eq : optRatVal st.2.2.1 (inputOptOf w st.1.2) = cfg.inputSymbol := by
      rw [hinpSpec.1, hpos_eq, ← Cfg.inputSymbol_eq_inputAt]
    have hsInp_eq : inputSignOf w st.1.2 = cellSign cfg.inputSymbol := by
      rw [hinpSpec.2, hpos_eq, ← Cfg.inputSymbol_eq_inputAt]
    have hinp_wf : ∀ ab, inputOptOf w st.1.2 = some ab →
        ab.1 < st.2.2.1.length ∧ ab.2 < st.2.2.1.length ∧
        (evalZCode st.2.2.1).getD ab.2 0 ≠ 0 := by
      intro ab hab
      unfold inputOptOf at hab
      split_ifs at hab <;> cases hab <;> exact ⟨by omega, by omega, by rw [h0]; decide⟩
    set workOpts := (List.finRange k).map fun i ↦
      lookupCell st.2.1.2 i.val (st.2.1.1.getD i.val 0)
    have hwk_getD (i : Fin k) :
        workOpts.getD i.val none = lookupCell st.2.1.2 i.val (st.2.1.1.getD i.val 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [workOpts])]
      simp [workOpts]
    have hwk_val (i : Fin k) :
        optRatVal st.2.2.1 (workOpts.getD i.val none) = cfg.workTapeSymbols i := by
      rw [hwk_getD i, hwp_eq i, hcells_val i (cfg.workTapePos i)]; rfl
    have hwk_wf (i : Fin k) : ∀ ab, workOpts.getD i.val none = some ab →
        ab.1 < st.2.2.1.length ∧ ab.2 < st.2.2.1.length ∧
        (evalZCode st.2.2.1).getD ab.2 0 ≠ 0 := by
      intro ab hab; rw [hwk_getD i] at hab; exact hlookup_wf i.val _ ab hab
    set sInp := cellSign cfg.inputSymbol
    set sWork := fun i ↦ cellSign (cfg.workTapeSymbols i)
    set wRes := fun i ↦ evalBSSWriteOp cfg.inputSymbol cfg.workTapeSymbols
      (M.workAction q sInp sWork i).1
    set oRes := evalBSSWriteOp cfg.inputSymbol cfg.workTapeSymbols (M.outputOp q sInp sWork)
    have hstep_ext : ∀ (g : GateList) (ext : GateList) (op : BSSWriteOp k),
        g = st.2.2.1 ++ ext → Program.IsCodeFrom constFreeSignature 0 0 g →
        let r := evalSymOp (inputOptOf w st.1.2) workOpts sWorkList g (encodeBSSOp op)
        Program.IsCodeFrom constFreeSignature 0 0 r.1 ∧ g.length ≤ r.1.length ∧
        (∃ ext', r.1 = g ++ ext') ∧
        (∀ v, r.2.1 = some v → ∀ ab, v = some ab → ab.1 < r.1.length ∧ ab.2 < r.1.length) ∧
        (r.2.1.map (optRatVal r.1), r.2.2) = evalBSSWriteOp cfg.inputSymbol cfg.workTapeSymbols op ∧
        (∀ v, r.2.1 = some v → ∀ ab, v = some ab → (evalZCode r.1).getD ab.2 0 ≠ 0) := by
      intro g ext op hext hcg
      have hge : st.2.2.1.length ≤ g.length := by rw [hext]; simp
      have h0g : (evalZCode g).getD 0 0 = 1 := by
        rw [hext, getD_evalZCode_append_of_lt (by omega), h0]
      have h1g : (evalZCode g).getD 1 0 = 0 := by
        rw [hext, getD_evalZCode_append_of_lt (by omega), h1]
      have hinp_wfg : ∀ ab, inputOptOf w st.1.2 = some ab →
          ab.1 < g.length ∧ ab.2 < g.length ∧ (evalZCode g).getD ab.2 0 ≠ 0 := fun ab hab ↦
        let ⟨a, b, nz⟩ := hinp_wf ab hab
        ⟨by omega, by omega, by rwa [hext, getD_evalZCode_append_of_lt b]⟩
      have hwk_wfg (j : Fin k) : ∀ ab, workOpts.getD j.val none = some ab →
          ab.1 < g.length ∧ ab.2 < g.length ∧ (evalZCode g).getD ab.2 0 ≠ 0 := fun ab hab ↦
        let ⟨a, b, nz⟩ := hwk_wf j ab hab
        ⟨by omega, by omega, by rwa [hext, getD_evalZCode_append_of_lt b]⟩
      have hinp_vg : optRatVal g (inputOptOf w st.1.2) = cfg.inputSymbol := by
        rw [hext, optRatVal_append (fun ab hab ↦ let ⟨a, b, _⟩ := hinp_wf ab hab; ⟨a, b⟩), hinp_eq]
      have hwk_vg (j : Fin k) : optRatVal g (workOpts.getD j.val none) = cfg.workTapeSymbols j := by
        rw [hext, optRatVal_append (fun ab hab ↦ let ⟨a, b, _⟩ := hwk_wf j ab hab; ⟨a, b⟩),
          hwk_val j]
      have hswg (j : Fin k) : sWorkList.getD j.val .blank =
          cellSign (optRatVal g (workOpts.getD j.val none)) := by rw [hwk_vg j]; exact hsw_eq j
      have hwf := evalSymOp_wf (inpOpt := inputOptOf w st.1.2) (workOpts := workOpts)
        (sWorkList := sWorkList) (gates := g) (op := encodeBSSOp op) hcg (by omega)
        (fun ab hab ↦ let ⟨a, b, _⟩ := hinp_wfg ab hab; ⟨a, b⟩)
        (fun o ho ab hab ↦ by
          rcases List.mem_map.mp ho with ⟨j, _, rfl⟩
          have := hwk_wfg j ab (by rw [hwk_getD j]; exact hab)
          exact ⟨this.1, this.2.1⟩)
      have hsp := evalSymOp_spec op h0g h1g hwk_wfg hinp_wfg hswg
      rw [hinp_vg, show (fun j ↦ optRatVal g (workOpts.getD j.val none)) =
        cfg.workTapeSymbols from funext hwk_vg] at hsp
      exact ⟨hwf.1, hwf.2.1, hwf.2.2.2.1, hwf.2.2.2.2, hsp.1, hsp.2⟩
    have hfold_spec : ∀ l : List (Fin k),
        let wf := l.foldl
          (fun (acc : GateList × (List (Option (Option RatWire)) × Bool)) (i : Fin k) ↦
            let r := evalSymOp (inputOptOf w st.1.2) workOpts sWorkList acc.1
              (encodeBSSOp (M.workAction q sInp sWork i).1)
            (r.1, (acc.2.1 ++ [r.2.1], acc.2.2 && r.2.2)))
          (st.2.2.1, ([], true))
        Program.IsCodeFrom constFreeSignature 0 0 wf.1 ∧
        (∃ ext, wf.1 = st.2.2.1 ++ ext) ∧
        wf.2.1.length = l.length ∧
        (wf.2.2 = true ↔ ∀ i ∈ l, (wRes i).2 = true) ∧
        (∀ idx (hidx : idx < l.length),
          ((wf.2.1.getD idx none).map (optRatVal wf.1), (wRes l[idx]).2) = wRes l[idx] ∧
          ∀ v, wf.2.1.getD idx none = some v → ∀ ab, v = some ab →
            ab.1 < wf.1.length ∧ ab.2 < wf.1.length ∧ (evalZCode wf.1).getD ab.2 0 ≠ 0) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact ⟨hc, ⟨[], by simp⟩, rfl, by simp, fun _ h ↦ by simp at h⟩
      | append_singleton l i ih =>
        dsimp only at ih ⊢
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hc1, ⟨ext1, hext1⟩, hlen1, hok1, hidx1⟩ := ih
        set acc := l.foldl _ (st.2.2.1, ([], true))
        obtain ⟨hc2, hge2, ⟨ext2, hext2⟩, hr2, hsp_eq, hsp_nz⟩ :=
          hstep_ext acc.1 ext1 (M.workAction q sInp sWork i).1 hext1 hc1
        set r := evalSymOp (inputOptOf w st.1.2) workOpts sWorkList acc.1
          (encodeBSSOp (M.workAction q sInp sWork i).1)
        have hok_r : r.2.2 = (wRes i).2 := congrArg Prod.snd hsp_eq
        refine ⟨hc2, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩,
          by simp [hlen1], ?_, fun idx hidx ↦ ?_⟩
        · simp only [Bool.and_eq_true, hok1, hok_r, List.mem_append, List.mem_singleton]
          exact ⟨fun ⟨hl, hi⟩ j hj ↦ hj.elim (hl j) (fun he ↦ he ▸ hi),
            fun hall ↦ ⟨fun j hj ↦ hall j (Or.inl hj), hall i (Or.inr rfl)⟩⟩
        · simp only [List.length_append, List.length_singleton] at hidx
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
          · rw [List.getD_append _ _ _ _ (by omega), List.getElem_append_left hlt]
            obtain ⟨heq_old, hwf_old⟩ := hidx1 idx hlt
            refine ⟨?_, fun v hv ab hab ↦ ?_⟩
            · have hmap_eq : (acc.2.1.getD idx none).map (optRatVal r.1) =
                  (acc.2.1.getD idx none).map (optRatVal acc.1) := by
                rcases hv : acc.2.1.getD idx none with _ | v
                · rfl
                · rw [Option.map_some, Option.map_some]
                  congr 1; rw [hext2]
                  exact optRatVal_append fun ab hab ↦
                    let ⟨a, b, _⟩ := hwf_old v hv ab hab; ⟨a, b⟩
              rw [hmap_eq]; exact heq_old
            · obtain ⟨a, b, nz⟩ := hwf_old v hv ab hab
              exact ⟨Nat.lt_of_lt_of_le a hge2, Nat.lt_of_lt_of_le b hge2,
                by rwa [hext2, getD_evalZCode_append_of_lt b]⟩
          · have hget_l : (l ++ [i])[l.length] = i := by simp
            rw [List.getD_append_right _ _ _ _ (by omega), hlen1, Nat.sub_self,
              List.getD_cons_zero, hget_l]
            refine ⟨by rw [← hok_r]; exact hsp_eq, fun v hv ab hab ↦ ?_⟩
            obtain ⟨a, b⟩ := hr2 v hv ab hab
            exact ⟨a, b, hsp_nz v hv ab hab⟩
    obtain ⟨hcF, ⟨extF, hextF⟩, hlenF, hokF, hidxF⟩ := hfold_spec (List.finRange k)
    set workFold := (List.finRange k).foldl _ (st.2.2.1, ([], true))
    have h0F : (evalZCode workFold.1).getD 0 0 = 1 := by
      rw [hextF, getD_evalZCode_append_of_lt (by omega), h0]
    have h1F : (evalZCode workFold.1).getD 1 0 = 0 := by
      rw [hextF, getD_evalZCode_append_of_lt (by omega), h1]
    have hlen_geF : st.2.2.1.length ≤ workFold.1.length := by rw [hextF]; simp
    obtain ⟨hcO, hgeO, ⟨extO, hextO⟩, hrO, hout_eq, hout_nz⟩ :=
      hstep_ext workFold.1 extF (M.outputOp q sInp sWork) hextF hcF
    set outRes := evalSymOp (inputOptOf w st.1.2) workOpts sWorkList workFold.1
      (encodeBSSOp (M.outputOp q sInp sWork))
    have hok_iff : (workFold.2.2 && outRes.2.2) = true ↔
        (∀ i, (wRes i).2 = true) ∧ oRes.2 = true := by
      have hout_ok : outRes.2.2 = oRes.2 := congrArg Prod.snd hout_eq
      rw [Bool.and_eq_true, hokF, hout_ok]
      simp [List.mem_finRange]
    rw [M.step_of_state_some hcfg_q]
    change SimTrack (k := k) (s := s) w
      (OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
        (let res := applySymTransition M w ((some q.val).getD 0) st sWorkList
         updateOutStatus res.1 res.2)) _
    unfold applySymTransition simOutRes simWorkFold simWorkStep
    dsimp only
    rw [Option.getD_some, show decodeQ M q.val = q by simp only [decodeQ, q.isLt, ↓reduceDIte],
      hsInp_eq, hdecSW]
    change SimTrack (k := k) (s := s) w
      (OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
        (updateOutStatus (if workFold.2.2 && outRes.2.2 then (_ : SimState × Option RatWire)
          else _).1 (if workFold.2.2 && outRes.2.2 then (_ : SimState × Option RatWire)
          else _).2)) _
    by_cases hok : (workFold.2.2 && outRes.2.2) = true
    · have hok' := hok_iff.mp hok
      dsimp only [wRes, oRes, sInp, sWork] at hok'
      simp only [hok, hok', implies_true, and_self, ↓reduceIte]
      set nextQ := (M.nextState q sInp sWork).map Fin.val
      set nextInputPos := movePosInt w.length st.1.2 (M.inputMove q sInp sWork : ℤ)
      set nextWorkPos := (List.finRange k).map fun i ↦
        st.2.1.1.getD i.val 0 + ((M.workAction q sInp sWork i).2 : ℤ)
      set nextCells := (List.finRange k).foldl
        (fun (acc : List CellLogEntry) (i : Fin k) ↦
          match workFold.2.1.getD i.val none with
          | none => acc
          | some v => ((i.val, st.2.1.1.getD i.val 0), v) :: acc)
        st.2.1.2
      set outRat : Option RatWire :=
        match outRes.2.1 with
        | some (some ab) => some ab
        | _ => none
      have h0O : (evalZCode outRes.1).getD 0 0 = 1 := by
        rw [hextO, getD_evalZCode_append_of_lt (by omega), h0F]
      have h1O : (evalZCode outRes.1).getD 1 0 = 0 := by
        rw [hextO, getD_evalZCode_append_of_lt (by omega), h1F]
      have hnextInputPos_eq :
          nextInputPos = (moveInputPos cfg.inputPos (M.inputMove q sInp sWork)).val := by
        dsimp only [nextInputPos]
        rw [movePosInt_eq_moveInputPosNat, hpos_eq, ← length_boolListToReal w,
          ← val_moveInputPos_eq_moveInputPosNat]
      have hnextWorkPos_eq (i : Fin k) : nextWorkPos.getD i.val 0 =
          cfg.workTapePos i + ((M.workAction q sInp sWork i).2 : ℤ) := by
        dsimp only [nextWorkPos]
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
        simp only [Fin.cast_mk, Fin.eta, hwp_eq i]
      have hcells_ext :
          (∀ e ∈ nextCells, ∀ ab, e.2 = some ab → ab.1 < outRes.1.length ∧ ab.2 < outRes.1.length ∧
            (evalZCode outRes.1).getD ab.2 0 ≠ 0) ∧
          (∀ (i : Fin k) (z : ℤ), optRatVal outRes.1 (lookupCell nextCells i.val z) =
            match (wRes i).1 with
            | none => cfg.workTapes i z
            | some s => Function.update (cfg.workTapes i) (cfg.workTapePos i) s z) := by
        have hfold_c : ∀ (l : List (Fin k)), l.Nodup →
            let cs := l.foldl (fun (acc : List CellLogEntry) (i : Fin k) ↦
              match workFold.2.1.getD i.val none with
              | none => acc | some v => ((i.val, st.2.1.1.getD i.val 0), v) :: acc) st.2.1.2
            (∀ e ∈ cs, ∀ ab, e.2 = some ab → ab.1 < outRes.1.length ∧ ab.2 < outRes.1.length ∧
              (evalZCode outRes.1).getD ab.2 0 ≠ 0) ∧
            (∀ (i : Fin k) (z : ℤ), optRatVal outRes.1 (lookupCell cs i.val z) =
              if i ∈ l then match (wRes i).1 with
                | none => cfg.workTapes i z
                | some s => Function.update (cfg.workTapes i) (cfg.workTapePos i) s z
              else cfg.workTapes i z) := by
          intro l hnd
          induction l using List.reverseRecOn with
          | nil =>
            refine ⟨fun e he ab hab ↦ ?_, fun i z ↦ ?_⟩
            · obtain ⟨a, b, nz⟩ := hcells_wf e he ab hab
              exact ⟨by omega, by omega, by
                rw [hextO, hextF, List.append_assoc, getD_evalZCode_append_of_lt b]; exact nz⟩
            · simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
              rw [hextO, hextF, List.append_assoc,
                optRatVal_append (fun ab hab ↦ let ⟨a, b, _⟩ := hlookup_wf i.val z ab hab; ⟨a, b⟩),
                hcells_val i z]
          | append_singleton l j ih =>
            have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
            have hj_not : j ∉ l := fun hjl ↦ (List.nodup_append.mp hnd).2.2 j hjl j (by simp) rfl
            obtain ⟨hwf_l, hval_l⟩ := ih hnd_l
            dsimp only
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hj_sp := hidxF j.val (by simp)
            simp only [List.getElem_finRange] at hj_sp
            obtain ⟨hj_eq, hj_wf⟩ := hj_sp
            have hj_w1 : (workFold.2.1.getD j.val none).map (optRatVal workFold.1) = (wRes j).1 :=
              congrArg Prod.fst hj_eq
            rcases hwj : workFold.2.1.getD j.val none with _ | v
            · rw [hwj, Option.map_none] at hj_w1
              refine ⟨hwf_l, fun i z ↦ ?_⟩
              rw [hval_l i z]
              by_cases hij : i = j
              · subst hij; simp [hj_not, ← hj_w1]
              · simp [hij]
            · rw [hwj, Option.map_some] at hj_w1
              have hv_val : optRatVal outRes.1 v = optRatVal workFold.1 v := by
                rw [hextO]
                exact optRatVal_append fun ab hab ↦
                  let ⟨a, b, _⟩ := hj_wf v hwj ab hab; ⟨a, b⟩
              refine ⟨fun e he ab hab ↦ ?_, fun i z ↦ ?_⟩
              · rcases List.mem_cons.mp he with rfl | he'
                · obtain ⟨a, b, nz⟩ := hj_wf v hwj ab hab
                  exact ⟨by omega, by omega, by rwa [hextO, getD_evalZCode_append_of_lt b]⟩
                · exact hwf_l e he' ab hab
              · set cs_l := l.foldl (fun (acc : List CellLogEntry) (i : Fin k) ↦
                  match workFold.2.1.getD i.val none with
                  | none => acc | some v => ((i.val, st.2.1.1.getD i.val 0), v) :: acc) st.2.1.2
                rw [lookupCell_cons]
                by_cases hij : i = j
                · subst hij
                  simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte, ← hj_w1]
                  by_cases hz : z = cfg.workTapePos i
                  · subst hz
                    simp only [hwp_eq i, and_self, ↓reduceIte, hv_val, Function.update_self]
                  · have hne : st.2.1.1.getD i.val 0 ≠ z := by rw [hwp_eq i]; exact Ne.symm hz
                    simp only [hne, and_false, ↓reduceIte, hval_l i z, hj_not,
                      Function.update_of_ne hz]
                · have hne : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
                  have hif : (if j.val = i.val ∧ st.2.1.1.getD j.val 0 = z then v
                      else lookupCell cs_l i.val z) = lookupCell cs_l i.val z := by
                    simp only [hne, false_and, ↓reduceIte]
                  rw [hif, hval_l i z]
                  simp only [List.mem_append, List.mem_singleton, hij, or_false]
        have h := hfold_c (List.finRange k) (List.nodup_finRange k)
        refine ⟨h.1, fun i z ↦ ?_⟩
        simpa only [List.mem_finRange, ↓reduceIte] using h.2 i z
      have houtSym_eq :
          (match oRes.1 with | some (some v) => some v | _ => none) =
            outRat.map fun ab ↦
              ((evalZCode outRes.1).getD ab.1 0 : ℝ) / ((evalZCode outRes.1).getD ab.2 0 : ℝ) := by
        have ho1 : outRes.2.1.map (optRatVal outRes.1) = oRes.1 := congrArg Prod.fst hout_eq
        rw [← ho1]
        dsimp only [outRat]
        rcases outRes.2.1 with _ | (_ | ab) <;> simp [optRatVal_some]
      have hout_final :
          let stFin := OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
            (updateOutStatus ((nextQ, nextInputPos),
              ((nextWorkPos, nextCells), (outRes.1, st.2.2.2))) outRat)
          stFin.1 = (nextQ, nextInputPos) ∧
          stFin.2.1 = (nextWorkPos, nextCells) ∧
          stFin.2.2.1 = outRes.1 ∧
          (stFin.2.2.2 = 0 ↔ cfg.output ++
            (match oRes.1 with | some (some v) => some v | _ => none).toList = []) ∧
          (stFin.2.2.2 = 1 ↔ cfg.output ++
            (match oRes.1 with | some (some v) => some v | _ => none).toList = [1]) ∧
          stFin.2.2.2 ≤ 2 := by
        rw [houtSym_eq]
        unfold updateOutStatus
        rcases hor : outRat with _ | ab
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            OracleComp.interpret_pure, Option.map_none, Option.toList_none, List.append_nil]
          exact ⟨rfl, rfl, rfl, hout0, hout1, hout_le⟩
        · have hab_wf : ab.1 < outRes.1.length ∧ ab.2 < outRes.1.length ∧
              (evalZCode outRes.1).getD ab.2 0 ≠ 0 := by
            rcases ho : outRes.2.1 with _ | (_ | ab')
            · simp [outRat, ho] at hor
            · simp [outRat, ho] at hor
            · simp only [outRat, ho, Option.some.injEq] at hor
              subst hor
              obtain ⟨a, b⟩ := hrO (some ab') ho ab' rfl
              exact ⟨a, b, hout_nz (some ab') ho ab' rfl⟩
          simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, Option.map_some,
            Option.toList_some]
          by_cases hs0 : st.2.2.2 = 0
          · simp only [hs0, ↓reduceIte]
            have hcfg0 : cfg.output = [] := hout0.mp hs0
            rw [hcfg0, List.nil_append]
            have hc1 := isCodeFrom_push_bin (op := .sub) rfl ab.1 ab.2 hcO hab_wf.1 hab_wf.2.1
            have hc2 := isCodeFrom_push_bin (op := .sub) rfl ab.2 ab.1 hcO hab_wf.2.1 hab_wf.1
            set b1 : Bool := OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
              (queryPosWire (outRes.1 ++ [(.sub, [ab.1, ab.2])]) outRes.1.length)
            set b2 : Bool := OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
              (queryPosWire (outRes.1 ++ [(.sub, [ab.2, ab.1])]) outRes.1.length)
            have hq1 : b1 = decide (0 < (evalZCode outRes.1).getD ab.1 0 -
                (evalZCode outRes.1).getD ab.2 0) := by
              have hlt1 : outRes.1.length <
                  (outRes.1 ++ [(ConstFreeOp.sub, [ab.1, ab.2])]).length := by simp
              have hv : (evalZCode (outRes.1 ++ [(ConstFreeOp.sub, [ab.1, ab.2])])).getD
                  outRes.1.length 0 =
                  (evalZCode outRes.1).getD ab.1 0 - (evalZCode outRes.1).getD ab.2 0 := by
                rw [evalZCode_push_sub,
                  List.getD_append_right _ _ _ _ (by rw [length_evalZCode]),
                  length_evalZCode, Nat.sub_self, List.getD_cons_zero]
              rw [show b1 = _ from interpret_queryPosWire (outW := outRes.1.length) hc1 hlt1, hv]
            have hq2 : b2 = decide (0 < (evalZCode outRes.1).getD ab.2 0 -
                (evalZCode outRes.1).getD ab.1 0) := by
              have hlt2 : outRes.1.length <
                  (outRes.1 ++ [(ConstFreeOp.sub, [ab.2, ab.1])]).length := by simp
              have hv : (evalZCode (outRes.1 ++ [(ConstFreeOp.sub, [ab.2, ab.1])])).getD
                  outRes.1.length 0 =
                  (evalZCode outRes.1).getD ab.2 0 - (evalZCode outRes.1).getD ab.1 0 := by
                rw [evalZCode_push_sub,
                  List.getD_append_right _ _ _ _ (by rw [length_evalZCode]),
                  length_evalZCode, Nat.sub_self, List.getD_cons_zero]
              rw [show b2 = _ from interpret_queryPosWire (outW := outRes.1.length) hc2 hlt2, hv]
            have heq_iff : (!b1 && !b2) = true ↔
                ((evalZCode outRes.1).getD ab.1 0 : ℝ) /
                  ((evalZCode outRes.1).getD ab.2 0 : ℝ) = 1 := by
              rw [hq1, hq2, div_eq_one_iff_eq (Int.cast_ne_zero.mpr hab_wf.2.2), Int.cast_inj]
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
            have hst_eval : OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
                (do
                  let q1 ← queryPosWire (outRes.1 ++ [(.sub, [ab.1, ab.2])]) outRes.1.length
                  let q2 ← queryPosWire (outRes.1 ++ [(.sub, [ab.2, ab.1])]) outRes.1.length
                  pure ((nextQ, nextInputPos),
                    ((nextWorkPos, nextCells), (outRes.1, if !q1 && !q2 then 1 else 2)))) =
                ((nextQ, nextInputPos),
                  ((nextWorkPos, nextCells), (outRes.1, if !b1 && !b2 then 1 else 2))) := by
              simp only [OracleComp.interpret_bind, OracleComp.interpret_pure]; rfl
            rw [hst_eval]
            refine ⟨rfl, rfl, rfl, by split_ifs <;> simp, ?_, by split_ifs <;> (dsimp only; decide)⟩
            by_cases he : (!b1 && !b2) = true
            · simp only [he, ↓reduceIte, true_iff, List.cons.injEq, and_true]
              exact heq_iff.mp he
            · simp only [he, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one, false_iff,
                List.cons.injEq, and_true]
              exact mt heq_iff.mpr he
          · simp only [hs0, ↓reduceIte, OracleComp.interpret_pure]
            have hne0 : cfg.output ≠ [] := mt hout0.mpr hs0
            have hlen_pos : 0 < cfg.output.length := List.length_pos_iff.mpr hne0
            refine ⟨rfl, rfl, rfl, by simp, ?_, le_rfl⟩
            refine ⟨(fun h ↦ by cases h), fun h1eq ↦ ?_⟩
            have := congrArg List.length h1eq
            simp only [List.length_append, List.length_singleton] at this; omega
      obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := hout_final
      have hnextQ_eq : _ = nextQ := congrArg Prod.fst hF1
      have hnextP_eq : _ = nextInputPos := congrArg Prod.snd hF1
      have hnextWP_eq : _ = nextWorkPos := congrArg Prod.fst hF2
      have hnextC_eq : _ = nextCells := congrArg Prod.snd hF2
      refine ⟨hF3.symm ▸ hcO, by rw [hF3]; omega, by rw [hF3]; exact h0O,
        by rw [hF3]; exact h1O, hnextQ_eq, hnextP_eq.trans hnextInputPos_eq,
        by rw [hnextWP_eq]; simp [nextWorkPos], fun i ↦ by rw [hnextWP_eq]; exact hnextWorkPos_eq i,
        by rw [hnextC_eq, hF3]; exact hcells_ext.1,
        fun i z ↦ by
          rw [hnextC_eq, hF3, Action.apply_workTapes]; dsimp only
          rw [hcells_ext.2 i z]; cases (wRes i).1 <;> rfl,
        hF4, hF5, hF6⟩
    · have hok' : ¬ ((∀ i, (wRes i).2 = true) ∧ oRes.2 = true) := mt hok_iff.mpr hok
      dsimp only [wRes, oRes, sInp, sWork] at hok'
      simp only [hok, hok', Bool.false_eq_true, ↓reduceIte, updateOutStatus, Option.isSome_none,
        OracleComp.interpret_pure]
      refine ⟨hc, hlen2, h0, h1, rfl, hpos_eq, hwp_len, hwp_eq, hcells_wf, hcells_val,
        by dsimp only [pure]; simp, by dsimp only [pure]; simp, le_rfl⟩

end FixedMachine

/-! ### Main inclusion `BoolPartPR0 ⊆ PWithOracle (encIntSLP '' PosSLP) encBits` -/

private lemma computableInPolyTime_polyClock (c d : ℕ) :
    ComputableInPolyTime (fun w : List Bool ↦ c * (w.length + 1) ^ d) encBits encUnary := by
  open ComputableInPolyTime in
  have hlen1 := unary_add.comp (length_bits.prod (const 1))
  have hpow : ComputableInPolyTime (fun w : List Bool ↦ (w.length + 1) ^ d) encBits encUnary :=
    (unary_pow d).comp hlen1
  exact unary_mul.comp ((const c).prod hpow)

private lemma polyBounded_polyClock (c d : ℕ) :
    PolyBounded (fun w : List Bool ↦ (encBits w).length)
      (fun w : List Bool ↦ c * (w.length + 1) ^ d) := by
  have h := (computableInPolyTime_polyClock c d).polyBounded_length
  simpa [encUnary_apply] using h

/-- Every language in `BoolPartPR0` is decidable in polynomial time with a `PosSLP` oracle
(`PWithOracle (encIntSLP '' PosSLP) encBits`), proved unconditionally under standard Lean axioms. -/
theorem BoolPartPR0_subset_PWithPosSLP :
    BoolPartPR0 ⊆ PWithOracle (encIntSLP '' PosSLP) encBits := by
  intro L hL
  rw [mem_BoolPartPR0_iff] at hL
  obtain ⟨L_R, hLR, rfl⟩ := hL
  rw [mem_PR0_iff] at hLR
  obtain ⟨k, State, hfin, M, hM⟩ := hLR
  rw [ConstFreeBSSMachine.decidesInPolyTime_iff] at hM
  obtain ⟨c, d, hM⟩ := hM
  let eqv := Fintype.equivFin State
  let s := Fintype.card State
  let M' : ConstFreeBSSMachine k (Fin s) :=
    { q₀ := eqv M.q₀
      inputMove := fun q sI sW ↦ M.inputMove (eqv.symm q) sI sW
      workAction := fun q sI sW ↦ M.workAction (eqv.symm q) sI sW
      outputOp := fun q sI sW ↦ M.outputOp (eqv.symm q) sI sW
      nextState := fun q sI sW ↦ (M.nextState (eqv.symm q) sI sW).map eqv }
  have hmap_step : ∀ {x : List ℝ} (cfg : Cfg k ℝ State x),
      M'.step (cfg.mapState (Option.map eqv)) = (M.step cfg).mapState (Option.map eqv) := by
    intro x cfg
    rcases hq : cfg.state with _ | q
    · rw [M'.step_of_state_none (by simp [hq]), M.step_of_state_none hq]
    · rw [M'.step_of_state_some (q := eqv q) (by simp [hq]), M.step_of_state_some hq]
      have hinp : (cfg.mapState (Option.map eqv)).inputSymbol = cfg.inputSymbol := rfl
      have hwk : (cfg.mapState (Option.map eqv)).workTapeSymbols = cfg.workTapeSymbols := rfl
      simp only [M', Equiv.symm_apply_apply, hinp, hwk]
      split_ifs <;> rfl
  have hiter_rel (x : List ℝ) (n : ℕ) :
      M'.step^[n] (Cfg.init M'.q₀ x) =
        (M.step^[n] (Cfg.init M.q₀ x)).mapState (Option.map eqv) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hmap_step]
  let initSt : SimState := ((some M'.q₀.val, 1), ((List.replicate k 0, []), (initGates, 0)))
  let clock (w : List Bool) : ℕ := c * (w.length + 1) ^ d
  let prog (w : List Bool) : WordQueryComp Unit Bool :=
    (fun st : SimState ↦ decide (st.2.2.2 = 1)) <$>
      OracleComp.iterate (clock w) (simStep M' w) initSt
  have hT_poly : PolyBounded (fun w : List Bool ↦ (encBits w).length) clock :=
    polyBounded_polyClock c d
  let sizeBd (w : List Bool) : ℕ :=
    1000 * (s + k + w.length + clock w + 4) * (k + 4) * (4 * (k + 1) * clock w + 10)
  have hsize_poly : PolyBounded (fun w : List Bool ↦ (encBits w).length) sizeBd :=
    ((((PolyBounded.const 1000).mul
      ((((PolyBounded.const (s + k)).add .self).add hT_poly).add (.const 4))).mul
      (.const (k + 4))).mul
      (((PolyBounded.const (4 * (k + 1))).mul hT_poly).add (.const 10))).mono fun _ ↦ by
        dsimp only [sizeBd, encBits_apply]; omega
  have hiter_ppt : IsOraclePPTOn encBits encSimState
      (fun w ↦ OracleComp.iterate (clock w)
        (fun st ↦ OracleComp.interpret ProbOracleComp.query (simStep M' w st)) initSt) :=
    (IsOraclePPTOn.iterateWith_spec (computableInPolyTime_polyClock c d)
      (ComputableInPolyTime.const initSt) (isOraclePPTOn_simStep M')
      (SimSizeInv (k := k) (s := s)) (fun w ↦ simSizeInv_init M' w)
      (fun w i st _ hinv next hnext ↦ simSizeInv_preserve M' w i st hinv next hnext)
      hsize_poly (fun w i st hi hinv ↦ encSimState_length_le_of_inv (k := k) (s := s) w hi hinv)).1
  have hprog_ppt : IsOraclePPTOn encBits encBool
      (fun w ↦ OracleComp.interpret ProbOracleComp.query (prog w)) := by
    have hmap := hiter_ppt.map
      ((ComputableInPolyTime.snd (encPair (encOption encNat) encNat) _).snd'.snd'.decide_eq'
        (ComputableInPolyTime.const 1))
    have hmap_eq : (fun w : List Bool ↦ OracleComp.interpret ProbOracleComp.query (prog w)) =
        (fun w : List Bool ↦ (fun st : SimState ↦ decide (st.2.2.2 = 1)) <$>
          OracleComp.iterate (clock w)
            (fun st ↦ OracleComp.interpret ProbOracleComp.query (simStep M' w st)) initSt) := by
      funext w; simp only [prog, OracleComp.interpret_map, OracleComp.interpret_iterate]
    rw [hmap_eq]; exact hmap
  have htrack (w : List Bool) (n : ℕ) : SimTrack (k := k) (s := s) w
      (OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
        (OracleComp.iterate n (simStep M' w) initSt))
      (M'.step^[n] (Cfg.init M'.q₀ (boolListToReal w))) := by
    induction n with
    | zero => exact simTrack_init M' w
    | succ n ih =>
      rw [OracleComp.iterate_succ, OracleComp.interpret_bind, Function.iterate_succ_apply']
      exact simTrack_step M' w _ _ ih
  refine ⟨fun w ↦ OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP)) (prog w),
    ⟨prog, hprog_ppt, fun _ ↦ rfl⟩, fun w ↦ ?_⟩
  have hfinal := htrack w (clock w)
  have hM_w := hM (boolListToReal w)
  rw [show c * ((boolListToReal w).length + 1) ^ d = clock w by rw [length_boolListToReal]] at hM_w
  rw [mem_booleanPart_iff, ← hM_w.2.1,
    ← show (M'.step^[clock w] (Cfg.init M'.q₀ (boolListToReal w))).output =
      (M.step^[clock w] (Cfg.init M.q₀ (boolListToReal w))).output by rw [hiter_rel]; rfl]
  simp only [prog, OracleComp.interpret_map]
  change _ ↔ decide ((OracleComp.interpret (m := Id) (languageOracle (encIntSLP '' PosSLP))
    (OracleComp.iterate (clock w) (simStep M' w) initSt)).2.2.2 = 1) = true
  rw [decide_eq_true_eq]
  exact hfinal.2.2.2.2.2.2.2.2.2.2.2.1.symm

end PaperLib.Computability
