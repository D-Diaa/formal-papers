module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.SimulationBase
import PaperLib.Computability.ProofComplexity.MergeResolution.Soundness
import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Chew–Slivovsky Simulation Step Chunks and Strategy Soundness

This module defines the Phase 1 and Phase 2 executable proof-translation chunks
(`chunkStratCopy`, `chunkStratBranch`, `chunkAllStratCopy`, `chunkAllClauseAnts`,
`chunkResStrat1`, `chunkResStrat2`, `chunkPhase1Step`, `phase1Run`, `phase2Run`,
`mResToQBFeFrege`) and proves soundness of the strategy and clause antecedent sub-chunks, all
under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.chunkStratCopy`, `PaperLib.PrenexQBF.chunkStratBranch`,
  `PaperLib.PrenexQBF.chunkAllStratCopy`, `PaperLib.PrenexQBF.chunkAllClauseAnts`,
  `PaperLib.PrenexQBF.chunkResStrat1`, `PaperLib.PrenexQBF.chunkResStrat2`:
  strategy and clause antecedent derivation chunks.
* `PaperLib.PrenexQBF.chunkPhase1Step`, `PaperLib.PrenexQBF.phase1Run`,
  `PaperLib.PrenexQBF.phase2Run`, `PaperLib.PrenexQBF.mResToQBFeFrege`:
  complete Chew–Slivovsky translator.

## Main results

* `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkStratCopy`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkStratBranch`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkAllClauseAnts`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkAllStratCopy`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkResStrat1`,
  `PaperLib.PrenexQBF.isQBFeFregeDeriv_append_chunkResStrat2`: soundness of strategy and
  clause antecedent chunks.

## References

* L. Chew and F. Slivovsky, "Towards uniform certification in QBF", *STACS 2022*, LIPIcs 219,
  pp. 22:1–22:23, 2022, doi:10.4230/LIPIcs.STACS.2022.22.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Computability.ProofComplexity.ExtendedFrege

/-! ### Phase 1: Line-by-line derivation of `F_i` -/

/-- Derive `imps Γ (u ↔ s_{iSrc, j, rSrc})` in the copy/isomorphism case (Shape A). -/
@[expose] def chunkStratCopy (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ : List (Formula ℕ))
    (base uLen idStride i iSrc j u rCur rSrc : ℕ) (nsCur nsSrc : List (ℕ × MergeNode))
    (pairs : List (ℕ × ℕ)) (off : ℕ) : List (Formula ℕ × QBFeFregeStep) :=
  let (cEq, done) := chunkDagEquiv ls0 base uLen idStride i iSrc j nsCur nsSrc pairs off
  let iEq := findPairIdx done (rCur, rSrc)
  let eCur := mresExtId base uLen idStride i j rCur
  let eSrc := mresExtId base uLen idStride iSrc j rSrc
  let o1 := off + cEq.length
  let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom u) (.atom eCur))) o1
  let iMem := o1 + cMem.length - 1
  let o2 := o1 + cMem.length
  let cLift := chunkImpsLift Γ (formulaIff (.atom eCur) (.atom eSrc)) iEq o2
  let iLift := chunkImpsLiftIdx Γ iEq o2
  let o3 := o2 + cLift.length
  let cTr := chunkIffTransImps Γ (.atom u) (.atom eCur) (.atom eSrc) iMem iLift o3
  cEq ++ cMem ++ cLift ++ cTr

/-- Derive `imps Γ (u ↔ s_{iSrc, j, rSrc})` in the new-branch case (Shape B). -/
@[expose] def chunkStratBranch (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ : List (Formula ℕ))
    (base uLen idStride i iSrc j u piv r1 r2 rSrc : ℕ) (isBranchTrue : Bool)
    (iCond : ℕ) (nsCur nsSrc : List (ℕ × MergeNode)) (off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  let (cEq, done) := chunkDagEquiv ls0 base uLen idStride i iSrc j nsCur nsSrc
    (nsSrc.map fun p ↦ (p.1, p.1)) off
  let iEq := findPairIdx done (rSrc, rSrc)
  let eNew := mresExtId base uLen idStride i j (i + 2)
  let e1 := mresExtId base uLen idStride i j r1
  let e2 := mresExtId base uLen idStride i j r2
  let eCh := mresExtId base uLen idStride i j rSrc
  let eSrc := mresExtId base uLen idStride iSrc j rSrc
  let br := mergeNodeFormula base uLen idStride i j (.branch piv r1 r2)
  let iDef := findExtLineIdx ls0 eNew
  let o1 := off + cEq.length
  let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom u) (.atom eNew))) o1
  let iMem := o1 + cMem.length - 1
  let o2 := o1 + cMem.length
  let cLDef := chunkImpsLift Γ (formulaIff (.atom eNew) br) iDef o2
  let iLDef := chunkImpsLiftIdx Γ iDef o2
  let o3 := o2 + cLDef.length
  let cT1 := chunkIffTransImps Γ (.atom u) (.atom eNew) br iMem iLDef o3
  let iT1 := o3 + cT1.length - 1
  let o4 := o3 + cT1.length
  let cBr :=
    if isBranchTrue then
      instSchema schemaBranchTrue ![.atom piv, .atom e1, .atom e2] o4
    else
      instSchema schemaBranchFalse ![.atom piv, .atom e1, .atom e2] o4
  let iBr := o4 + cBr.length - 1
  let condF := if isBranchTrue then .atom piv else Proposition.neg (.atom piv)
  let o5 := o4 + cBr.length
  let cLBr := chunkImpsLift Γ (.imp condF (formulaIff br (.atom eCh))) iBr o5
  let iLBr := chunkImpsLiftIdx Γ iBr o5
  let o6 := o5 + cLBr.length
  let cMpBr := chunkImpsMp Γ condF (formulaIff br (.atom eCh)) iLBr iCond o6
  let iMpBr := o6 + cMpBr.length - 1
  let o7 := o6 + cMpBr.length
  let cT2 := chunkIffTransImps Γ (.atom u) br (.atom eCh) iT1 iMpBr o7
  let iT2 := o7 + cT2.length - 1
  let o8 := o7 + cT2.length
  let cLEq := chunkImpsLift Γ (formulaIff (.atom eCh) (.atom eSrc)) iEq o8
  let iLEq := chunkImpsLiftIdx Γ iEq o8
  let o9 := o8 + cLEq.length
  let cT3 := chunkIffTransImps Γ (.atom u) (.atom eCh) (.atom eSrc) iT2 iLEq o9
  cEq ++ cMem ++ cLDef ++ cT1 ++ cBr ++ cLBr ++ cMpBr ++ cT2 ++ cLEq ++ cT3

/-- Derive `imps Γ a` for every `a ∈ stratAnts base uLen idStride iSrc mapsSrc` when `mapsSrc` is
copied (for `.existWeak` / `.univWeak`). -/
@[expose] def chunkAllStratCopy (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ : List (Formula ℕ))
    (base uLen idStride i iSrc : ℕ) (mapsCur mapsSrc : List (ℕ × MergeMap)) (off : ℕ) :
    List (Formula ℕ × QBFeFregeStep) × List ℕ :=
  mapsSrc.zipIdx.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) p ↦
    match p.1.2 with
    | .trivial => st
    | .dag rSrc nsSrc =>
      let Mcur := (mapsCur.getD p.2 (0, .trivial)).2
      match Mcur with
      | .trivial => st
      | .dag rCur nsCur =>
        let c := chunkStratCopy ls0 Γ base uLen idStride i iSrc p.2 p.1.1 rCur rSrc nsCur nsSrc
          (nsSrc.map fun q ↦ (q.1, q.1)) (off + st.1.length)
        (st.1 ++ c, st.2 ++ [off + st.1.length + c.length - 1])) ([], [])

/-- Derive `imps Γ a` for every `a ∈ clauseAnts Csrc` by membership in `Γ`, replacing `(piv, false)`
by `some iPiv` when provided. -/
@[expose] def chunkAllClauseAnts (Γ : List (Formula ℕ)) (Csrc : Clause ℕ) (pivOpt : Option (ℕ × ℕ))
    (off : ℕ) : List (Formula ℕ × QBFeFregeStep) × List ℕ :=
  (Csrc.eraseDupsBy (· == ·)).foldl
    (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) (l : Literal ℕ) ↦
    match pivOpt with
    | some (piv, iPiv) =>
      if l == (piv, false) then (st.1, st.2 ++ [iPiv])
      else
        let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) (off + st.1.length)
        (st.1 ++ c, st.2 ++ [off + st.1.length + c.length - 1])
    | none =>
      let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) (off + st.1.length)
      (st.1 ++ c, st.2 ++ [off + st.1.length + c.length - 1])) ([], [])

/-- Derive `imps Γ₁ a` for every `a ∈ stratAnts i₁ L₁.2` during Half 1 of `.res i₁ i₂ piv`. -/
@[expose] def chunkResStrat1 (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ₁ : List (Formula ℕ))
    (base uLen idStride i i₁ piv iNegPiv : ℕ) (maps₁ maps₂ maps₃ : List (ℕ × MergeMap))
    (off : ℕ) : List (Formula ℕ × QBFeFregeStep) × List ℕ :=
  maps₁.zipIdx.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) p ↦
    match p.1.2 with
    | .trivial => st
    | .dag r₁ ns₁ =>
      let M₂ := (maps₂.getD p.2 (0, .trivial)).2
      let M₃ := (maps₃.getD p.2 (0, .trivial)).2
      match M₃ with
      | .trivial => st
      | .dag r₃ ns₃ =>
        let c :=
          match M₂ with
          | .trivial =>
            chunkStratCopy ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁ ns₃ ns₁
              (ns₁.map fun q ↦ (q.1, q.1)) (off + st.1.length)
          | .dag r₂ ns₂ =>
            if MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
              chunkStratCopy ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁ ns₃ ns₁
                (if r₁ ≤ r₂ then ns₁.map fun q ↦ (q.1, q.1)
                  else isoPairsSortedSwap r₁ r₂ ns₁ ns₂) (off + st.1.length)
            else
              chunkStratBranch ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 piv r₁ r₂ r₁ false
                iNegPiv ns₃ ns₁ (off + st.1.length)
        (st.1 ++ c, st.2 ++ [off + st.1.length + c.length - 1])) ([], [])

/-- Derive `imps Γ₂ a` for every `a ∈ stratAnts i₂ L₂.2` during Half 2 of `.res i₁ i₂ piv`. -/
@[expose] def chunkResStrat2 (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ₂ : List (Formula ℕ))
    (base uLen idStride i i₂ piv iPiv : ℕ) (maps₁ maps₂ maps₃ : List (ℕ × MergeMap))
    (off : ℕ) : List (Formula ℕ × QBFeFregeStep) × List ℕ :=
  maps₂.zipIdx.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) p ↦
    match p.1.2 with
    | .trivial => st
    | .dag r₂ ns₂ =>
      let M₁ := (maps₁.getD p.2 (0, .trivial)).2
      let M₃ := (maps₃.getD p.2 (0, .trivial)).2
      match M₃ with
      | .trivial => st
      | .dag r₃ ns₃ =>
        let c :=
          match M₁ with
          | .trivial =>
            chunkStratCopy ls0 Γ₂ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂ ns₃ ns₂
              (ns₂.map fun q ↦ (q.1, q.1)) (off + st.1.length)
          | .dag r₁ ns₁ =>
            if MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
              chunkStratCopy ls0 Γ₂ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂ ns₃ ns₂
                (if r₁ ≤ r₂ then isoPairsSorted r₁ r₂ ns₁ ns₂
                  else ns₂.map fun q ↦ (q.1, q.1)) (off + st.1.length)
            else
              chunkStratBranch ls0 Γ₂ base uLen idStride i i₂ p.2 p.1.1 piv r₁ r₂ r₂ true
                iPiv ns₃ ns₂ (off + st.1.length)
        (st.1 ++ c, st.2 ++ [off + st.1.length + c.length - 1])) ([], [])

/-- Phase 1 derivation chunk for a single `M-Res` line `i`. -/
@[expose] def chunkPhase1Step (Φ : PCNF) (ls : List (MResLine × MResStep))
    (ls0 : List (Formula ℕ × QBFeFregeStep)) (lineIdxs : List ℕ)
    (i : ℕ) (entry : MResLine × MResStep) (off : ℕ) : List (Formula ℕ × QBFeFregeStep) :=
  let base := mresExtBase Φ
  let uLen := Φ.univVars.length + 1
  let idStride := ls.length + 2
  let Γ := lineAnts base uLen idStride i entry.1
  match entry.2 with
  | .axiomIdx aIdx =>
    let A := Φ.matrix.getD aIdx []
    let iHyp := off
    let cHyp : List (Formula ℕ × QBFeFregeStep) := [(clauseToFormula A, .hyp aIdx)]
    let (cArgs, args) :=
      (A.eraseDupsBy (· == ·)).foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) l ↦
        let o := off + 1 + st.1.length
        if decide (l.1 ∈ Φ.existVars) then
          let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) o
          (st.1 ++ c, st.2 ++ [o + c.length - 1])
        else
          let j := Φ.univVars.idxOf l.1
          let e := mresExtId base uLen idStride i j (if l.2 then 0 else 1)
          let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom l.1) (.atom e))) o
          let iMem := o + cMem.length - 1
          let iExt := findExtLineIdx ls0 e
          let o2 := o + cMem.length
          let cExt := chunkImpsLift Γ (formulaIff (.atom e) (formulaBool (!l.2))) iExt o2
          let iLExt := chunkImpsLiftIdx Γ iExt o2
          let o3 := o2 + cExt.length
          let cApp :=
            if l.2 then
              chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
                (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
                (Proposition.neg (.atom l.1)) iMem iLExt o3
            else
              chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
                (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
                (.atom l.1) iMem iLExt o3
          let c := cMem ++ cExt ++ cApp
          (st.1 ++ c, st.2 ++ [o + c.length - 1])) ([], [])
    let oL := off + 1 + cArgs.length
    let cLift := chunkImpsLift Γ (clauseToFormula A) iHyp oL
    let iLift := chunkImpsLiftIdx Γ iHyp oL
    let oE := oL + cLift.length
    let cElim := chunkImpsElim Γ (clauseAnts A) ⊥ iLift args oE
    cHyp ++ cArgs ++ cLift ++ cElim
  | .existWeak i₁ _ _ | .univWeak i₁ _ _ =>
    let L₁ := (ls.getD i₁ dummyMResEntry).1
    let iF₁ := lineIdxs.getD i₁ 0
    let (cS, argsS) := chunkAllStratCopy ls0 Γ base uLen idStride i i₁ entry.1.2 L₁.2 off
    let (cC, argsC) := chunkAllClauseAnts Γ L₁.1 none (off + cS.length)
    let oL := off + cS.length + cC.length
    let cLift := chunkImpsLift Γ (lineFormula base uLen idStride i₁ L₁) iF₁ oL
    let iLift := chunkImpsLiftIdx Γ iF₁ oL
    let oE := oL + cLift.length
    let cElim := chunkImpsElim Γ (lineAnts base uLen idStride i₁ L₁) ⊥ iLift (argsS ++ argsC) oE
    cS ++ cC ++ cLift ++ cElim
  | .res i₁ i₂ piv =>
    let L₁ := (ls.getD i₁ dummyMResEntry).1
    let L₂ := (ls.getD i₂ dummyMResEntry).1
    let iF₁ := lineIdxs.getD i₁ 0
    let iF₂ := lineIdxs.getD i₂ 0
    let Γ₁ := Γ ++ [Proposition.neg (.atom piv)]
    let cNegPiv := chunkImpsMem Γ₁ (Γ₁.idxOf (Proposition.neg (.atom piv))) off
    let iNegPiv := off + cNegPiv.length - 1
    let o1 := off + cNegPiv.length
    let (cS1, argsS1) := chunkResStrat1 ls0 Γ₁ base uLen idStride i i₁ piv iNegPiv
      L₁.2 L₂.2 entry.1.2 o1
    let (cC1, argsC1) := chunkAllClauseAnts Γ₁ L₁.1 none (o1 + cS1.length)
    let oL1 := o1 + cS1.length + cC1.length
    let cLift1 := chunkImpsLift Γ₁ (lineFormula base uLen idStride i₁ L₁) iF₁ oL1
    let iLift1 := chunkImpsLiftIdx Γ₁ iF₁ oL1
    let oE1 := oL1 + cLift1.length
    let cElim1 := chunkImpsElim Γ₁ (lineAnts base uLen idStride i₁ L₁) ⊥ iLift1
      (argsS1 ++ argsC1) oE1
    let iNNPiv := oE1 + cElim1.length - 1
    let oDne := oE1 + cElim1.length
    let cDne : List (Formula ℕ × QBFeFregeStep) :=
      [((FregeAxiomTag.dne (.atom piv)).formula, .ax (.dne (.atom piv)))]
    let iDne := oDne
    let oLDne := oDne + 1
    let cLDne := chunkImpsLift Γ (FregeAxiomTag.dne (.atom piv)).formula iDne oLDne
    let iLDne := chunkImpsLiftIdx Γ iDne oLDne
    let oMpPiv := oLDne + cLDne.length
    let cMpPiv := chunkImpsMp Γ (Proposition.neg (Proposition.neg (.atom piv))) (.atom piv)
      iLDne iNNPiv oMpPiv
    let iPiv := oMpPiv + cMpPiv.length - 1
    let o2 := oMpPiv + cMpPiv.length
    let (cS2, argsS2) := chunkResStrat2 ls0 Γ base uLen idStride i i₂ piv iPiv
      L₁.2 L₂.2 entry.1.2 o2
    let (cC2, argsC2) := chunkAllClauseAnts Γ L₂.1 (some (piv, iPiv)) (o2 + cS2.length)
    let oL2 := o2 + cS2.length + cC2.length
    let cLift2 := chunkImpsLift Γ (lineFormula base uLen idStride i₂ L₂) iF₂ oL2
    let iLift2 := chunkImpsLiftIdx Γ iF₂ oL2
    let oE2 := oL2 + cLift2.length
    let cElim2 := chunkImpsElim Γ (lineAnts base uLen idStride i₂ L₂) ⊥ iLift2
      (argsS2 ++ argsC2) oE2
    cNegPiv ++ cS1 ++ cC1 ++ cLift1 ++ cElim1 ++ cDne ++ cLDne ++ cMpPiv ++
      cS2 ++ cC2 ++ cLift2 ++ cElim2

/-- Phase 1 loop deriving `F_i` for every line `i` of `ls`. -/
@[expose] def phase1Run (Φ : PCNF) (ls : List (MResLine × MResStep))
    (ls0 : List (Formula ℕ × QBFeFregeStep)) :
    List (Formula ℕ × QBFeFregeStep) × List ℕ :=
  ls.zipIdx.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) p ↦
    let c := chunkPhase1Step Φ ls ls0 st.2 p.2 p.1 st.1.length
    (st.1 ++ c, st.2 ++ [st.1.length + c.length - 1])) (ls0, [])

/-- Phase 2: eliminate remaining universal strategy antecedents from right to left via `.univRed`
and `schemaUnivElim` to obtain `⊥`. -/
@[expose] def phase2Run (Φ : PCNF) (ls : List (MResLine × MResStep))
    (ls1 : List (Formula ℕ × QBFeFregeStep)) (iLast : ℕ) :
    List (Formula ℕ × QBFeFregeStep) :=
  let base := mresExtBase Φ
  let uLen := Φ.univVars.length + 1
  let idStride := ls.length + 2
  let Llast := (ls.getD (ls.length - 1) dummyMResEntry).1
  let pairs := stratAntPairs base uLen idStride (ls.length - 1) Llast.2
  (pairs.zipIdx.reverse.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × ℕ) item ↦
    let (acc, curIdx) := st
    let ((u, s), k) := item
    let pref := (pairs.take k).map fun q ↦ formulaIff (.atom q.1) (.atom q.2)
    let fT := imps pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
    let fF := imps pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥)
    let iT := acc.length
    let iF := acc.length + 1
    let oSc := acc.length + 2
    let cSc := instSchema schemaUnivElim ![.atom s] oSc
    let iSc := oSc + cSc.length - 1
    let oL := oSc + cSc.length
    let cL := chunkImpsLift pref
      (.imp (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
        (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥)) iSc oL
    let iL := chunkImpsLiftIdx pref iSc oL
    let oM1 := oL + cL.length
    let cM1 := chunkImpsMp pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
      (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥) iL iT oM1
    let iM1 := oM1 + cM1.length - 1
    let oM2 := oM1 + cM1.length
    let cM2 := chunkImpsMp pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥
      iM1 iF oM2
    let acc' := acc ++ [(fT, .univRed curIdx u true), (fF, .univRed curIdx u false)] ++
      cSc ++ cL ++ cM1 ++ cM2
    (acc', acc'.length - 1)) (ls1, iLast)).1

/-- Complete Chew–Slivovsky translator from `M-ResW_{∃∀}` to `QBF-eFrege`. -/
@[expose] def mResToQBFeFrege (Φ : PCNF) (ls : List (MResLine × MResStep)) :
    List (Formula ℕ × QBFeFregeStep) :=
  let ls0 := phase0Lines Φ ls
  let (ls1, lineIdxs) := phase1Run Φ ls ls0
  phase2Run Φ ls ls1 (lineIdxs.getD (ls.length - 1) 0)

/-- `chunkAllStratCopy` on an empty source map list returns `([], [])`. -/
@[simp] theorem chunkAllStratCopy_nil (ls0 : List (Formula ℕ × QBFeFregeStep))
    (Γ : List (Formula ℕ)) (base uLen idStride i iSrc : ℕ)
    (mapsCur : List (ℕ × MergeMap)) (off : ℕ) :
    chunkAllStratCopy ls0 Γ base uLen idStride i iSrc mapsCur [] off = ([], []) := rfl

/-- `chunkAllClauseAnts` on an empty source clause returns `([], [])`. -/
@[simp] theorem chunkAllClauseAnts_nil (Γ : List (Formula ℕ)) (pivOpt : Option (ℕ × ℕ)) (off : ℕ) :
    chunkAllClauseAnts Γ [] pivOpt off = ([], []) := rfl

/-- `chunkResStrat1` on an empty map list returns `([], [])`. -/
@[simp] theorem chunkResStrat1_nil (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ₁ : List (Formula ℕ))
    (base uLen idStride i i₁ piv iNegPiv : ℕ) (maps₂ maps₃ : List (ℕ × MergeMap)) (off : ℕ) :
    chunkResStrat1 ls0 Γ₁ base uLen idStride i i₁ piv iNegPiv [] maps₂ maps₃ off = ([], []) := rfl

/-- `chunkResStrat2` on an empty map list returns `([], [])`. -/
@[simp] theorem chunkResStrat2_nil (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ₂ : List (Formula ℕ))
    (base uLen idStride i i₂ piv iPiv : ℕ) (maps₁ maps₃ : List (ℕ × MergeMap)) (off : ℕ) :
    chunkResStrat2 ls0 Γ₂ base uLen idStride i i₂ piv iPiv maps₁ [] maps₃ off = ([], []) := rfl

/-- Constant additive bound for `chunkIffTransImps`. -/
abbrev iffTransImpsConst : ℕ := schemaIffTrans.length + 14

/-- Constant additive bound for `chunkStratCopy`. -/
abbrev stratCopyConst : ℕ := iffTransImpsConst + 10

/-- Constant additive bound for `chunkStratBranch`. -/
abbrev stratBranchConst : ℕ :=
  schemaBranchTrue.length + schemaBranchFalse.length + 3 * iffTransImpsConst + 100

/-- Upper bound on the line count of `chunkStratCopy`. -/
theorem length_chunkStratCopy_le (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ : List (Formula ℕ))
    (base uLen idStride i iSrc j u rCur rSrc : ℕ) (nsCur nsSrc : List (ℕ × MergeNode))
    (pairs : List (ℕ × ℕ)) (off : ℕ) :
    (chunkStratCopy ls0 Γ base uLen idStride i iSrc j u rCur rSrc nsCur nsSrc pairs off).length ≤
      pairs.length * dagEquivStepLenBound + 32 * Γ.length + stratCopyConst := by
  unfold chunkStratCopy
  have h1 := length_chunkDagEquiv_le ls0 base uLen idStride i iSrc j nsCur nsSrc pairs off
  rcases heq : chunkDagEquiv ls0 base uLen idStride i iSrc j nsCur nsSrc pairs off with ⟨cEq, done⟩
  simp only [heq] at h1 ⊢
  simp only [List.length_append, length_chunkImpsLift, length_chunkIffTransImps, stratCopyConst,
    iffTransImpsConst]
  have h2 := length_chunkImpsMem_le Γ
    (Γ.idxOf (formulaIff (.atom u) (.atom (mresExtId base uLen idStride i j rCur))))
    (off + cEq.length)
  omega

/-- Upper bound on the line count of `chunkStratBranch`. -/
theorem length_chunkStratBranch_le (ls0 : List (Formula ℕ × QBFeFregeStep)) (Γ : List (Formula ℕ))
    (base uLen idStride i iSrc j u piv r1 r2 rSrc : ℕ) (isBranchTrue : Bool)
    (iCond : ℕ) (nsCur nsSrc : List (ℕ × MergeNode)) (off : ℕ) :
    (chunkStratBranch ls0 Γ base uLen idStride i iSrc j u piv r1 r2 rSrc isBranchTrue iCond
      nsCur nsSrc off).length ≤
      nsSrc.length * dagEquivStepLenBound + 90 * Γ.length + stratBranchConst := by
  unfold chunkStratBranch
  have h1 := length_chunkDagEquiv_le ls0 base uLen idStride i iSrc j nsCur nsSrc
    (nsSrc.map fun p ↦ (p.1, p.1)) off
  simp only [List.length_map] at h1
  rcases heq : chunkDagEquiv ls0 base uLen idStride i iSrc j nsCur nsSrc
    (nsSrc.map fun p ↦ (p.1, p.1)) off with ⟨cEq, done⟩
  simp only [heq] at h1 ⊢
  have h2 := length_chunkImpsMem_le Γ
    (Γ.idxOf (formulaIff (.atom u) (.atom (mresExtId base uLen idStride i j (i + 2)))))
    (off + cEq.length)
  simp only [List.length_append, length_chunkImpsLift, length_chunkImpsMp, length_chunkIffTransImps,
    apply_ite List.length, length_instSchema, stratBranchConst, iffTransImpsConst]
  cases isBranchTrue <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ### Soundness of Phase 1, Phase 2, and `mResToQBFeFrege` -/

/-- Any literal in `C` contributes its negated formula to `clauseAnts C`. -/
theorem mem_clauseAnts_iff {C : Clause ℕ} {l : Literal ℕ} :
    l ∈ C → l.negFormula ∈ clauseAnts C := fun hl ↦
  List.mem_map.2 ⟨l, mem_eraseDupsBy_beq.2 hl, rfl⟩

/-- Soundness of `chunkStratCopy`. -/
theorem isQBFeFregeDeriv_append_chunkStratCopy {Φ : PCNF}
    {ls0 ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls)
    (Γ : List (Formula ℕ)) {base uLen idStride i iSrc j u rCur rSrc : ℕ}
    {nsCur nsSrc : List (ℕ × MergeNode)} {pairs : List (ℕ × ℕ)}
    (hpw : (pairs.map Prod.fst).Pairwise (· < ·))
    (hmatch : ∀ p ∈ pairs, MergeMap.nodeMatchB nsCur nsSrc p.1 p.2 = true)
    (hExt1 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup nsCur p.1 = some nd →
      let e := mresExtId base uLen idStride i j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j nd))
    (hExt2 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup nsSrc p.2 = some nd →
      let e := mresExtId base uLen idStride iSrc j p.2
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride iSrc j nd))
    (hClosed : ∀ p ∈ pairs, ∀ x a₁ b₁ a₂ b₂,
      MergeMap.nodeLookup nsCur p.1 = some (.branch x a₁ b₁) →
      MergeMap.nodeLookup nsSrc p.2 = some (.branch x a₂ b₂) →
      a₁ < p.1 ∧ b₁ < p.1 ∧ (a₁, a₂) ∈ pairs ∧ (b₁, b₂) ∈ pairs)
    (hRoot : (rCur, rSrc) ∈ pairs)
    (hMem : formulaIff (.atom u) (.atom (mresExtId base uLen idStride i j rCur)) ∈ Γ) :
    let c :=
      chunkStratCopy ls0 Γ base uLen idStride i iSrc j u rCur rSrc nsCur nsSrc pairs ls.length
    IsQBFeFregeDeriv Φ (ls ++ c) ∧ 0 < c.length ∧
      ((ls ++ c).getD ((ls ++ c).length - 1) (.falsum, .hyp 0)).1 =
        imps Γ (formulaIff (.atom u) (.atom (mresExtId base uLen idStride iSrc j rSrc))) := by
  obtain ⟨hd1, hdone⟩ := isQBFeFregeDeriv_append_chunkDagEquiv hd hpw hmatch hExt1 hExt2 hClosed
  obtain ⟨hiEq, hEq⟩ := hdone (rCur, rSrc) hRoot
  set res := chunkDagEquiv ls0 base uLen idStride i iSrc j nsCur nsSrc pairs ls.length
  set eCur := mresExtId base uLen idStride i j rCur
  set eSrc := mresExtId base uLen idStride iSrc j rSrc
  set s1 := ls ++ res.1; have hkLt : Γ.idxOf (formulaIff (.atom u) (.atom eCur)) < Γ.length :=
    List.idxOf_lt_length_of_mem hMem
  obtain ⟨hd2, hlen2, h2⟩ := isQBFeFregeDeriv_append_chunkImpsMem hd1 Γ hkLt
  rw [List.getElem_idxOf hkLt] at h2
  set cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom u) (.atom eCur))) s1.length
  have hiMem : (s1 ++ cMem).length - 1 < (s1 ++ cMem).length := by simp; omega
  have hiEq' : findPairIdx res.2 (rCur, rSrc) < (s1 ++ cMem).length := by simp; omega
  have hEq' : ((s1 ++ cMem).getD (findPairIdx res.2 (rCur, rSrc)) (.falsum, .hyp 0)).1 =
      formulaIff (.atom eCur) (.atom eSrc) := by rw [getD_append_left hiEq]; exact hEq
  obtain ⟨hd3, hlen3, hiLift, h3⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd2 Γ _ hiEq' hEq'
  set cLift := chunkImpsLift Γ (formulaIff (.atom eCur) (.atom eSrc))
    (findPairIdx res.2 (rCur, rSrc)) (s1 ++ cMem).length
  have hiMem' : (s1 ++ cMem).length - 1 < ((s1 ++ cMem) ++ cLift).length := by simp; omega
  have h2' : (((s1 ++ cMem) ++ cLift).getD ((s1 ++ cMem).length - 1) (.falsum, .hyp 0)).1 =
      imps Γ (formulaIff (.atom u) (.atom eCur)) := by rw [getD_append_left hiMem]; exact h2
  obtain ⟨hd4, hc4Pos, h4⟩ := isQBFeFregeDeriv_append_chunkIffTransImps hd3 Γ
    (.atom u) (.atom eCur) (.atom eSrc) hiMem' hiLift h2' h3
  have hEqAll : ls ++ chunkStratCopy ls0 Γ base uLen idStride i iSrc j u rCur rSrc nsCur nsSrc
      pairs ls.length = ((s1 ++ cMem) ++ cLift) ++
        chunkIffTransImps Γ (.atom u) (.atom eCur) (.atom eSrc) ((s1 ++ cMem).length - 1)
          (chunkImpsLiftIdx Γ (findPairIdx res.2 (rCur, rSrc)) (s1 ++ cMem).length)
          ((s1 ++ cMem) ++ cLift).length := by
    simp only [chunkStratCopy, res, s1, cMem, cLift, eCur, eSrc, List.length_append,
      List.append_assoc, Nat.add_assoc]
  dsimp only; rw [hEqAll]; refine ⟨hd4, ?_, h4⟩
  have hlenEq := congrArg List.length hEqAll
  dsimp only [s1] at hlenEq; simp only [List.length_append] at hlenEq; omega

/-- Soundness of `chunkStratBranch`. -/
theorem isQBFeFregeDeriv_append_chunkStratBranch {Φ : PCNF}
    {ls0 ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls)
    (Γ : List (Formula ℕ)) {base uLen idStride i iSrc j u piv r1 r2 rSrc : ℕ}
    {isBranchTrue : Bool} {iCond : ℕ} {nsCur nsSrc : List (ℕ × MergeNode)}
    (hsCur : MergeMap.idsSortedB nsCur = true) (hsSrc : MergeMap.idsSortedB nsSrc = true)
    (hWfSrc : ∀ p ∈ nsSrc, match p.2 with
      | .const _ => True
      | .branch _ a b => a < p.1 ∧ b < p.1 ∧ (∃ nd, (a, nd) ∈ nsSrc) ∧ (∃ nd, (b, nd) ∈ nsSrc))
    (hSub : ∀ p ∈ nsSrc, p ∈ nsCur)
    (hRootSrc : ∃ nd, (rSrc, nd) ∈ nsSrc)
    (hExtCur : ∀ p ∈ nsCur,
      let e := mresExtId base uLen idStride i j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j p.2))
    (hExtSrc : ∀ p ∈ nsSrc,
      let e := mresExtId base uLen idStride iSrc j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride iSrc j p.2))
    (hNewBr : (i + 2, .branch piv r1 r2) ∈ nsCur)
    (hCh : (if isBranchTrue then r2 else r1) = rSrc)
    (hMem : formulaIff (.atom u) (.atom (mresExtId base uLen idStride i j (i + 2))) ∈ Γ)
    (hiCond : iCond < ls.length)
    (hCondEq : (ls.getD iCond (.falsum, .hyp 0)).1 =
      imps Γ (if isBranchTrue then .atom piv else Proposition.neg (.atom piv))) :
    let c := chunkStratBranch ls0 Γ base uLen idStride i iSrc j u piv r1 r2 rSrc
      isBranchTrue iCond nsCur nsSrc ls.length
    IsQBFeFregeDeriv Φ (ls ++ c) ∧ 0 < c.length ∧
      ((ls ++ c).getD ((ls ++ c).length - 1) (.falsum, .hyp 0)).1 =
        imps Γ (formulaIff (.atom u) (.atom (mresExtId base uLen idStride iSrc j rSrc))) := by
  set pairs := nsSrc.map fun p ↦ (p.1, p.1)
  have hpw : (pairs.map Prod.fst).Pairwise (· < ·) := by
    simpa [pairs, List.map_map, Function.comp_def] using MergeMap.idsSortedB_eq_true_iff.1 hsSrc
  have hmatch : ∀ p ∈ pairs, MergeMap.nodeMatchB nsCur nsSrc p.1 p.2 = true := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rw [MergeMap.nodeMatchB_eq, (MergeMap.nodeLookup_eq_some_iff_of_sorted hsCur).2 (hSub q hq),
      (MergeMap.nodeLookup_eq_some_iff_of_sorted hsSrc).2 hq]
    cases q.2 <;> simp
  have hExt1 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup nsCur p.1 = some nd →
      let e := mresExtId base uLen idStride i j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j nd) := fun p hp nd hlu ↦
    hExtCur (p.1, nd) ((MergeMap.nodeLookup_eq_some_iff_of_sorted hsCur).1 hlu)
  have hExt2 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup nsSrc p.2 = some nd →
      let e := mresExtId base uLen idStride iSrc j p.2
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride iSrc j nd) := fun p hp nd hlu ↦
    hExtSrc (p.2, nd) ((MergeMap.nodeLookup_eq_some_iff_of_sorted hsSrc).1 hlu)
  have hClosed : ∀ p ∈ pairs, ∀ x a₁ b₁ a₂ b₂,
      MergeMap.nodeLookup nsCur p.1 = some (.branch x a₁ b₁) →
      MergeMap.nodeLookup nsSrc p.2 = some (.branch x a₂ b₂) →
      a₁ < p.1 ∧ b₁ < p.1 ∧ (a₁, a₂) ∈ pairs ∧ (b₁, b₂) ∈ pairs := fun p hp x a₁ b₁ a₂ b₂ h1 h2 ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hq1 := (MergeMap.nodeLookup_eq_some_iff_of_sorted hsCur).1 h1
    have hq2 := (MergeMap.nodeLookup_eq_some_iff_of_sorted hsSrc).1 h2
    have hq3 := (MergeMap.nodeLookup_eq_some_iff_of_sorted hsCur).2 (hSub _ hq2)
    rw [h1] at hq3; cases hq3
    obtain ⟨ha, hb, ⟨nda, hma⟩, ⟨ndb, hmb⟩⟩ := hWfSrc _ hq2
    exact ⟨ha, hb, List.mem_map.2 ⟨_, hma, rfl⟩, List.mem_map.2 ⟨_, hmb, rfl⟩⟩
  obtain ⟨hd1, hdone⟩ := isQBFeFregeDeriv_append_chunkDagEquiv hd hpw hmatch hExt1 hExt2 hClosed
  obtain ⟨hiEq, hEq⟩ := hdone (rSrc, rSrc) (List.mem_map.2 ⟨(rSrc, hRootSrc.choose),
    hRootSrc.choose_spec, rfl⟩)
  set res := chunkDagEquiv ls0 base uLen idStride i iSrc j nsCur nsSrc pairs ls.length
  set eNew := mresExtId base uLen idStride i j (i + 2)
  set e1 := mresExtId base uLen idStride i j r1
  set e2 := mresExtId base uLen idStride i j r2; set eCh := mresExtId base uLen idStride i j rSrc
  set eSrc := mresExtId base uLen idStride iSrc j rSrc
  set br := mergeNodeFormula base uLen idStride i j (.branch piv r1 r2); set s1 := ls ++ res.1
  have hkLt : Γ.idxOf (formulaIff (.atom u) (.atom eNew)) < Γ.length :=
    List.idxOf_lt_length_of_mem hMem
  obtain ⟨hd2, hlen2, h2⟩ := isQBFeFregeDeriv_append_chunkImpsMem hd1 Γ hkLt
  rw [List.getElem_idxOf hkLt] at h2
  set s2 := s1 ++ chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom u) (.atom eNew))) s1.length
  obtain ⟨hiDef0, hDef0⟩ := hExtCur _ hNewBr
  change findExtLineIdx ls0 eNew < ls.length at hiDef0
  have hiDef : findExtLineIdx ls0 eNew < s2.length := by simp [s2, s1]; omega
  have hDefEq : (s2.getD (findExtLineIdx ls0 eNew) (.falsum, .hyp 0)).1 =
      formulaIff (.atom eNew) br := by
    simp only [s2, s1, List.append_assoc]; rw [getD_append_left hiDef0]; exact hDef0
  obtain ⟨hd3, _, hiLDef, h3⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd2 Γ _ hiDef hDefEq
  set iLDef := chunkImpsLiftIdx Γ (findExtLineIdx ls0 eNew) s2.length
  set s3 := s2 ++ chunkImpsLift Γ (formulaIff (.atom eNew) br) (findExtLineIdx ls0 eNew) s2.length
  have h2' : (s3.getD (s2.length - 1) (.falsum, .hyp 0)).1 =
      imps Γ (formulaIff (.atom u) (.atom eNew)) := by
    rw [getD_append_left (by simp [s2]; omega)]; exact h2
  obtain ⟨hd4, hc4Pos, h4⟩ := isQBFeFregeDeriv_append_chunkIffTransImps hd3 Γ
    (.atom u) (.atom eNew) br (by simp [s3, s2]; omega) hiLDef h2' h3
  set s4 := s3 ++ chunkIffTransImps Γ (.atom u) (.atom eNew) br (s2.length - 1) iLDef s3.length
  set condF := if isBranchTrue then .atom piv else Proposition.neg (.atom piv)
  set cBr := if isBranchTrue then
      instSchema schemaBranchTrue ![.atom piv, .atom e1, .atom e2] s4.length
    else instSchema schemaBranchFalse ![.atom piv, .atom e1, .atom e2] s4.length
  have hBr : IsQBFeFregeDeriv Φ (s4 ++ cBr) ∧ 0 < cBr.length ∧
      ((s4 ++ cBr).getD ((s4 ++ cBr).length - 1) (.falsum, .hyp 0)).1 =
        .imp condF (formulaIff br (.atom eCh)) := by
    cases isBranchTrue with
    | true =>
      simp only [↓reduceIte] at hCh
      obtain ⟨hd', hl'⟩ := isQBFeFregeDeriv_append_instSchema hd4 checkSchemaB_schemaBranchTrue
        ![.atom piv, .atom e1, .atom e2]
      refine ⟨hd', by
        dsimp only [cBr]
        exact length_pos_instSchema_of_checkSchemaB checkSchemaB_schemaBranchTrue _ _, ?_⟩
      dsimp only [cBr, condF, br, eCh, e2] at hl' ⊢
      rw [mergeNodeFormula_branch, ← hCh]; exact hl'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hCh
      obtain ⟨hd', hl'⟩ := isQBFeFregeDeriv_append_instSchema hd4 checkSchemaB_schemaBranchFalse
        ![.atom piv, .atom e1, .atom e2]
      refine ⟨hd', by
        dsimp only [cBr]
        exact length_pos_instSchema_of_checkSchemaB checkSchemaB_schemaBranchFalse _ _, ?_⟩
      dsimp only [cBr, condF, br, eCh, e1] at hl' ⊢
      rw [mergeNodeFormula_branch, ← hCh]; exact hl'
  obtain ⟨hd5, hcBrPos, h5⟩ := hBr
  set s5 := s4 ++ cBr
  obtain ⟨hd6, _, hiLBr, h6⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd5 Γ _
    (by simp [s5]; omega) h5
  set iLBr := chunkImpsLiftIdx Γ (s5.length - 1) s5.length
  set s6 := s5 ++ chunkImpsLift Γ (.imp condF (formulaIff br (.atom eCh))) (s5.length - 1) s5.length
  have hiCond' : iCond < s6.length := by simp [s6, s5, s4, s3, s2, s1]; omega
  have hCondEq' : (s6.getD iCond (.falsum, .hyp 0)).1 = imps Γ condF := by
    simp only [s6, s5, s4, s3, s2, s1, List.append_assoc]; rw [getD_append_left hiCond]
    exact hCondEq
  obtain ⟨hd7, hlen7, h7⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd6 Γ condF
    (formulaIff br (.atom eCh)) hiLBr hiCond' h6 hCondEq'
  set s7 := s6 ++ chunkImpsMp Γ condF (formulaIff br (.atom eCh)) iLBr iCond s6.length
  have hs4Pos : 0 < s4.length := by simp [s4]
  have h4' : (s7.getD (s4.length - 1) (.falsum, .hyp 0)).1 = imps Γ (formulaIff (.atom u) br) := by
    simp only [s7, s6, s5, List.append_assoc]
    rw [getD_append_left (by omega : s4.length - 1 < s4.length)]; exact h4
  obtain ⟨hd8, hc8Pos, h8⟩ := isQBFeFregeDeriv_append_chunkIffTransImps hd7 Γ
    (.atom u) br (.atom eCh) (by simp only [s7, s6, s5, List.length_append]; omega)
    (by simp [s7]; omega) h4' h7
  set s8 := s7 ++
    chunkIffTransImps Γ (.atom u) br (.atom eCh) (s4.length - 1) (s7.length - 1) s7.length
  have hiEq' : findPairIdx res.2 (rSrc, rSrc) < s8.length := by
    simp [s8, s7, s6, s5, s4, s3, s2]; omega
  have hEq' : (s8.getD (findPairIdx res.2 (rSrc, rSrc)) (.falsum, .hyp 0)).1 =
      formulaIff (.atom eCh) (.atom eSrc) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, List.append_assoc]
    rw [getD_append_left hiEq]; exact hEq
  obtain ⟨hd9, _, hiLEq, h9⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd8 Γ _ hiEq' hEq'
  set iLEq := chunkImpsLiftIdx Γ (findPairIdx res.2 (rSrc, rSrc)) s8.length
  set s9 := s8 ++ chunkImpsLift Γ (formulaIff (.atom eCh) (.atom eSrc))
    (findPairIdx res.2 (rSrc, rSrc)) s8.length
  have h8' : (s9.getD (s8.length - 1) (.falsum, .hyp 0)).1 =
      imps Γ (formulaIff (.atom u) (.atom eCh)) := by
    rw [getD_append_left (by simp [s8])]; exact h8
  obtain ⟨hd10, hc10Pos, h10⟩ := isQBFeFregeDeriv_append_chunkIffTransImps hd9 Γ
    (.atom u) (.atom eCh) (.atom eSrc) (by simp [s9, s8]; omega) hiLEq h8' h9
  have hEqAll : ls ++ chunkStratBranch ls0 Γ base uLen idStride i iSrc j u piv r1 r2 rSrc
      isBranchTrue iCond nsCur nsSrc ls.length = s9 ++ chunkIffTransImps Γ (.atom u) (.atom eCh)
      (.atom eSrc) (s8.length - 1) iLEq s9.length := by
    simp only [chunkStratBranch, s9, s8, s7, s6, s5, s4, s3, s2, s1, cBr, res, pairs, eNew, e1, e2,
      eCh, eSrc, br, condF, iLDef, iLBr, iLEq, List.length_append, List.append_assoc, Nat.add_assoc]
  dsimp only; rw [hEqAll]; refine ⟨hd10, ?_, h10⟩
  have hlenEq := congrArg List.length hEqAll
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, List.length_append] at hlenEq; omega

/-- Soundness of `chunkAllClauseAnts`. -/
theorem isQBFeFregeDeriv_append_chunkAllClauseAnts {Φ : PCNF}
    {ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls)
    (Γ : List (Formula ℕ)) (Csrc : Clause ℕ) (pivOpt : Option (ℕ × ℕ))
    (hOk : ∀ l ∈ Csrc.eraseDupsBy (· == ·),
      match pivOpt with
      | some (piv, iPiv) =>
        if l == (piv, false) then
          iPiv < ls.length ∧ (ls.getD iPiv (.falsum, .hyp 0)).1 = imps Γ l.negFormula
        else l.negFormula ∈ Γ
      | none => l.negFormula ∈ Γ) :
    let res := chunkAllClauseAnts Γ Csrc pivOpt ls.length
    IsQBFeFregeDeriv Φ (ls ++ res.1) ∧ ∃ hlen : res.2.length = (clauseAnts Csrc).length,
      ∀ (k : ℕ) (hk : k < (clauseAnts Csrc).length),
        res.2[k]'(hlen ▸ hk) < (ls ++ res.1).length ∧
        ((ls ++ res.1).getD (res.2[k]'(hlen ▸ hk)) (.falsum, .hyp 0)).1 =
          imps Γ ((clauseAnts Csrc)[k]) := by
  set ds := Csrc.eraseDupsBy (· == ·)
  let stepFn (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) (l : Literal ℕ) :=
    match pivOpt with
    | some (piv, iPiv) =>
      if l == (piv, false) then (st.1, st.2 ++ [iPiv])
      else
        let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) (ls.length + st.1.length)
        (st.1 ++ c, st.2 ++ [ls.length + st.1.length + c.length - 1])
    | none =>
      let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) (ls.length + st.1.length)
      (st.1 ++ c, st.2 ++ [ls.length + st.1.length + c.length - 1])
  have hinv : ∀ (m : ℕ) (hm : m ≤ ds.length),
      let st := (ds.take m).foldl stepFn ([], [])
      IsQBFeFregeDeriv Φ (ls ++ st.1) ∧ ∃ hlen : st.2.length = m,
      ∀ (k : ℕ) (hk : k < m),
        st.2[k]'(hlen ▸ hk) < (ls ++ st.1).length ∧
        ((ls ++ st.1).getD (st.2[k]'(hlen ▸ hk)) (.falsum, .hyp 0)).1 =
          imps Γ (ds[k]'(hk.trans_le hm)).negFormula := by
    intro m hm
    induction m with
    | zero => exact ⟨by simpa using hd, rfl, fun _ hk ↦ by omega⟩
    | succ m ih =>
      obtain ⟨hd', hlen', hget'⟩ := ih (Nat.le_of_succ_le hm)
      have hmLt : m < ds.length := hm
      rw [List.take_succ_eq_append_getElem hmLt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (ds.take m).foldl stepFn ([], [])
      set l := ds[m]
      have hlOk := hOk l (List.getElem_mem hmLt)
      have hStepMem : l.negFormula ∈ Γ →
          let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) (ls.length + st.1.length)
          IsQBFeFregeDeriv Φ (ls ++ (st.1 ++ c)) ∧
          ∃ hlen : (st.2 ++ [ls.length + st.1.length + c.length - 1]).length = m + 1,
          ∀ (k : ℕ) (hk : k < m + 1),
            (st.2 ++ [ls.length + st.1.length + c.length - 1])[k]'(hlen ▸ hk) <
              (ls ++ (st.1 ++ c)).length ∧
            ((ls ++ (st.1 ++ c)).getD ((st.2 ++ [ls.length + st.1.length + c.length - 1])[k]'(hlen
              ▸ hk)) (.falsum, .hyp 0)).1 = imps Γ (ds[k]'(hk.trans_le hm)).negFormula :=
        fun hlMem ↦ by
          have hkLt := List.idxOf_lt_length_of_mem hlMem
          obtain ⟨hd2, hlen2, h2⟩ := isQBFeFregeDeriv_append_chunkImpsMem hd' Γ hkLt
          rw [List.getElem_idxOf hkLt] at h2
          rw [List.length_append, List.append_assoc] at hd2 h2; rw [List.length_append] at hlen2
          refine ⟨hd2, by simp [hlen'], fun k hk ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · rw [List.getElem_append_left (by omega)]
            obtain ⟨h1, hg1⟩ := hget' k hlt
            exact ⟨by dsimp only [st] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega,
              by rw [← List.append_assoc, getD_append_left h1]; exact hg1⟩
          · simp only [List.getElem_append_right (by omega : st.2.length ≤ k),
              List.getElem_singleton]
            refine ⟨by simp; omega, ?_⟩
            set c := chunkImpsMem Γ (Γ.idxOf l.negFormula) (ls.length + st.1.length)
            rw [show ls.length + st.1.length + c.length - 1 = (ls ++ (st.1 ++ c)).length - 1 by
              simp; omega]; exact h2
      dsimp only [stepFn]
      cases hpiv : pivOpt with
      | none => rw [hpiv] at hlOk; exact hStepMem hlOk
      | some q =>
        rw [hpiv] at hlOk
        by_cases hbeq : (l == (q.1, false)) = true
        · simp only [hbeq, ↓reduceIte] at hlOk ⊢
          refine ⟨hd', by simp [hlen'], fun k hk ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · rw [List.getElem_append_left (by omega)]; exact hget' k hlt
          · simp only [List.getElem_append_right (by omega : st.2.length ≤ k),
              List.getElem_singleton]
            exact ⟨by simp; omega, by rw [getD_append_left hlOk.1]; exact hlOk.2⟩
        · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hlOk ⊢
          exact hStepMem hlOk
  have hfull := hinv ds.length le_rfl
  rw [List.take_length] at hfull
  obtain ⟨hd', hlen', hget'⟩ := hfull
  refine ⟨hd', by rw [length_clauseAnts]; exact hlen', fun k hk ↦ ?_⟩
  have hk' : k < ds.length := by rw [length_clauseAnts] at hk; exact hk
  rw [clauseAnts_getElem hk']
  exact hget' k hk'

/-- Identity-pair specialization of `chunkStratCopy`. -/
private theorem isQBFeFregeDeriv_append_chunkStratCopy_self {Φ : PCNF}
    {ls0 ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls)
    (Γ : List (Formula ℕ)) {base uLen idStride i iSrc j u r : ℕ}
    {ns : List (ℕ × MergeNode)}
    (hs : MergeMap.idsSortedB ns = true) (hRoot : ∃ nd, (r, nd) ∈ ns)
    (hWf : ∀ p ∈ ns, match p.2 with
      | .const _ => True
      | .branch _ a b => a < p.1 ∧ b < p.1 ∧ (∃ nd, (a, nd) ∈ ns) ∧ (∃ nd, (b, nd) ∈ ns))
    (hExt1 : ∀ p ∈ ns,
      let e := mresExtId base uLen idStride i j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j p.2))
    (hExt2 : ∀ p ∈ ns,
      let e := mresExtId base uLen idStride iSrc j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride iSrc j p.2))
    (hMem : formulaIff (.atom u) (.atom (mresExtId base uLen idStride i j r)) ∈ Γ) :
    let c := chunkStratCopy ls0 Γ base uLen idStride i iSrc j u r r ns ns
      (ns.map fun q ↦ (q.1, q.1)) ls.length
    IsQBFeFregeDeriv Φ (ls ++ c) ∧ 0 < c.length ∧
      ((ls ++ c).getD ((ls ++ c).length - 1) (.falsum, .hyp 0)).1 =
        imps Γ (formulaIff (.atom u) (.atom (mresExtId base uLen idStride iSrc j r))) := by
  set pairs := ns.map fun q ↦ (q.1, q.1)
  have hpwP : (pairs.map Prod.fst).Pairwise (· < ·) := by
    simpa [pairs, List.map_map, Function.comp_def] using MergeMap.idsSortedB_eq_true_iff.1 hs
  have hmatchP : ∀ p ∈ pairs, MergeMap.nodeMatchB ns ns p.1 p.2 = true := fun p hp ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rw [MergeMap.nodeMatchB_eq, (MergeMap.nodeLookup_eq_some_iff_of_sorted hs).2 hq]
    cases q.2 <;> simp
  have hE1 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup ns p.1 = some nd →
      let e := mresExtId base uLen idStride i j p.1
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j nd) := fun p _ nd hlu ↦
    hExt1 (p.1, nd) ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs).1 hlu)
  have hE2 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup ns p.2 = some nd →
      let e := mresExtId base uLen idStride iSrc j p.2
      findExtLineIdx ls0 e < ls.length ∧
      (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
        formulaIff (.atom e) (mergeNodeFormula base uLen idStride iSrc j nd) := fun p _ nd hlu ↦
    hExt2 (p.2, nd) ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs).1 hlu)
  have hCl : ∀ p ∈ pairs, ∀ x a₁ b₁ a₂ b₂,
      MergeMap.nodeLookup ns p.1 = some (.branch x a₁ b₁) →
      MergeMap.nodeLookup ns p.2 = some (.branch x a₂ b₂) →
      a₁ < p.1 ∧ b₁ < p.1 ∧ (a₁, a₂) ∈ pairs ∧ (b₁, b₂) ∈ pairs := fun p hp _ a₁ b₁ a₂ b₂ h1 h2 ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    rw [h1] at h2; cases h2
    obtain ⟨ha, hb, ⟨_, hma⟩, ⟨_, hmb⟩⟩ :=
      hWf _ ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs).1 h1)
    exact ⟨ha, hb, List.mem_map.2 ⟨_, hma, rfl⟩, List.mem_map.2 ⟨_, hmb, rfl⟩⟩
  exact isQBFeFregeDeriv_append_chunkStratCopy hd Γ hpwP hmatchP hE1 hE2 hCl
    (List.mem_map.2 ⟨_, hRoot.choose_spec, rfl⟩) hMem

private theorem take_length_zipIdx {α : Type*} (l : List α) :
    l.zipIdx.take l.length = l.zipIdx := by
  rw [← List.length_zipIdx (l := l), List.take_length]

private theorem resStrat_finish {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    (Γ : List (Formula ℕ)) {base uLen idStride iSrc t r : ℕ}
    {ns : List (ℕ × MergeNode)} {maps : List (ℕ × MergeMap)}
    {acc : List (Formula ℕ × QBFeFregeStep) × List ℕ}
    (ht : t < maps.length) (hMt : (maps[t]).2 = .dag r ns)
    (hlenS : acc.2.length = ((stratAntPairs base uLen idStride iSrc (maps.take t)).map
      fun p ↦ formulaIff (.atom p.1) (.atom p.2)).length)
    (hgetS : ∀ (k : ℕ) (hk : k < ((stratAntPairs base uLen idStride iSrc (maps.take t)).map
        fun p ↦ formulaIff (.atom p.1) (.atom p.2)).length),
      acc.2[k]'(hlenS ▸ hk) < (ls ++ acc.1).length ∧
      ((ls ++ acc.1).getD (acc.2[k]'(hlenS ▸ hk)) (.falsum, .hyp 0)).1 =
        imps Γ (((stratAntPairs base uLen idStride iSrc (maps.take t)).map
          fun p ↦ formulaIff (.atom p.1) (.atom p.2))[k]))
    (c : List (Formula ℕ × QBFeFregeStep))
    (hd2 : IsQBFeFregeDeriv Φ (ls ++ (acc.1 ++ c))) (hcPos : 0 < c.length)
    (h2 : ((ls ++ (acc.1 ++ c)).getD ((ls ++ (acc.1 ++ c)).length - 1) (.falsum, .hyp 0)).1 =
      imps Γ (formulaIff (.atom (maps[t]).1) (.atom (mresExtId base uLen idStride iSrc t r)))) :
    IsQBFeFregeDeriv Φ (ls ++ (acc.1 ++ c)) ∧
    ∃ hlen : (acc.2 ++ [ls.length + acc.1.length + c.length - 1]).length =
      ((stratAntPairs base uLen idStride iSrc (maps.take (t + 1))).map fun p ↦
        formulaIff (.atom p.1) (.atom p.2)).length,
    ∀ (k : ℕ) (hk : k < ((stratAntPairs base uLen idStride iSrc (maps.take (t + 1))).map
        fun p ↦ formulaIff (.atom p.1) (.atom p.2)).length),
      (acc.2 ++ [ls.length + acc.1.length + c.length - 1])[k]'(hlen ▸ hk) <
        (ls ++ (acc.1 ++ c)).length ∧
      ((ls ++ (acc.1 ++ c)).getD
        ((acc.2 ++ [ls.length + acc.1.length + c.length - 1])[k]'(hlen ▸ hk))
        (.falsum, .hyp 0)).1 =
        imps Γ (((stratAntPairs base uLen idStride iSrc (maps.take (t + 1))).map
          fun p ↦ formulaIff (.atom p.1) (.atom p.2))[k]) := by
  simp only [stratAntPairs_take_succ base uLen idStride iSrc maps ht, hMt, List.map_append,
    List.map_singleton]
  refine ⟨hd2, by simp [hlenS], fun k hk ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    obtain ⟨h1, hg1⟩ := hgetS k hlt
    exact ⟨by simp only [List.length_append] at h1 ⊢; omega,
      by rw [← List.append_assoc, getD_append_left h1]; exact hg1⟩
  · rw [List.getElem_append_right (by omega), List.getElem_append_right le_rfl]
    simp only [List.getElem_singleton]
    have hidxE : ls.length + acc.1.length + c.length - 1 = (ls ++ (acc.1 ++ c)).length - 1 := by
      simp; omega
    exact ⟨by rw [hidxE]; simp; omega, by rw [hidxE]; exact h2⟩

/-- Soundness of `chunkAllStratCopy`. -/
theorem isQBFeFregeDeriv_append_chunkAllStratCopy {Φ : PCNF}
    {ls0 ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls)
    (Γ : List (Formula ℕ)) {base uLen idStride i iSrc : ℕ}
    {mapsCur mapsSrc : List (ℕ × MergeMap)}
    (hLen : mapsSrc.length = Φ.univVars.length)
    (hSame : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (mapsSrc[j]'(hLen ▸ hj)).2 ≠ .trivial →
      mapsCur.getD j (0, .trivial) = mapsSrc[j]'(hLen ▸ hj))
    (hKey : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (mapsSrc[j]'(hLen ▸ hj)).1 = Φ.univVars[j])
    (hWfSrc : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      (mapsSrc[j]'(hLen ▸ hj)).2 = .dag r ns →
      MergeMap.idsSortedB ns = true ∧ (∃ nd, (r, nd) ∈ ns) ∧
      ∀ p ∈ ns, match p.2 with
        | .const _ => True
        | .branch _ a b => a < p.1 ∧ b < p.1 ∧ (∃ nd, (a, nd) ∈ ns) ∧ (∃ nd, (b, nd) ∈ ns))
    (hExtCur : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      mapsCur.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      ∀ p ∈ ns,
        let e := mresExtId base uLen idStride i j p.1
        findExtLineIdx ls0 e < ls.length ∧
        (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
          formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j p.2))
    (hExtSrc : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      mapsSrc.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      ∀ p ∈ ns,
        let e := mresExtId base uLen idStride iSrc j p.1
        findExtLineIdx ls0 e < ls.length ∧
        (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
          formulaIff (.atom e) (mergeNodeFormula base uLen idStride iSrc j p.2))
    (hMem : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      mapsCur.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      formulaIff (.atom Φ.univVars[j]) (.atom (mresExtId base uLen idStride i j r)) ∈ Γ) :
    let resS := chunkAllStratCopy ls0 Γ base uLen idStride i iSrc mapsCur mapsSrc ls.length
    IsQBFeFregeDeriv Φ (ls ++ resS.1) ∧
      ∃ hlen : resS.2.length = (stratAnts base uLen idStride iSrc mapsSrc).length,
      ∀ (k : ℕ) (hk : k < (stratAnts base uLen idStride iSrc mapsSrc).length),
        resS.2[k]'(hlen ▸ hk) < (ls ++ resS.1).length ∧
        ((ls ++ resS.1).getD (resS.2[k]'(hlen ▸ hk)) (.falsum, .hyp 0)).1 =
          imps Γ ((stratAnts base uLen idStride iSrc mapsSrc)[k]) := by
  let stepS (acc : List (Formula ℕ × QBFeFregeStep) × List ℕ) (p : (ℕ × MergeMap) × ℕ) :=
    match p.1.2 with
    | .trivial => acc
    | .dag rSrc nsSrc =>
      match (mapsCur.getD p.2 (0, .trivial)).2 with
      | .trivial => acc
      | .dag rCur nsCur =>
        let c := chunkStratCopy ls0 Γ base uLen idStride i iSrc p.2 p.1.1 rCur rSrc nsCur nsSrc
          (nsSrc.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) (ls.length + acc.1.length)
        (acc.1 ++ c, acc.2 ++ [ls.length + acc.1.length + c.length - 1])
  have hSinv : ∀ t, t ≤ mapsSrc.length →
      let acc := (mapsSrc.zipIdx.take t).foldl stepS ([], [])
      let antsT := (stratAntPairs base uLen idStride iSrc (mapsSrc.take t)).map fun p ↦
        formulaIff (.atom p.1) (.atom p.2)
      IsQBFeFregeDeriv Φ (ls ++ acc.1) ∧ ∃ hlen : acc.2.length = antsT.length,
      ∀ (k : ℕ) (hk : k < antsT.length),
        acc.2[k]'(hlen ▸ hk) < (ls ++ acc.1).length ∧
        ((ls ++ acc.1).getD (acc.2[k]'(hlen ▸ hk)) (.falsum, .hyp 0)).1 = imps Γ (antsT[k]) := by
    intro t ht
    induction t with
    | zero => exact ⟨by simpa using hd, by simp, fun _ hk ↦ by simp at hk⟩
    | succ t iht =>
      obtain ⟨hdS, hlenS, hgetS⟩ := iht (Nat.le_of_succ_le ht)
      have htLt : t < mapsSrc.length := ht
      have htU : t < Φ.univVars.length := hLen ▸ htLt
      have htakeZ : mapsSrc.zipIdx.take (t + 1) = mapsSrc.zipIdx.take t ++ [(mapsSrc[t], t)] := by
        rw [List.take_succ_eq_append_getElem (by simp [htLt])]; simp
      have htakeAnts := stratAntPairs_take_succ base uLen idStride iSrc mapsSrc htLt
      simp only [htakeZ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (mapsSrc.zipIdx.take t).foldl stepS ([], [])
      dsimp only [stepS]
      obtain ⟨M, hMt⟩ : ∃ M, (mapsSrc[t]).2 = M := ⟨_, rfl⟩
      cases M with
      | trivial => simp only [htakeAnts, hMt, List.append_nil]; exact ⟨hdS, hlenS, hgetS⟩
      | dag rSrc nsSrc =>
        simp only [hMt]
        have hSameT := hSame t htU (by simp [hMt])
        have hKeyT := hKey t htU
        have hCurEq : mapsCur.getD t (0, .trivial) = (Φ.univVars[t], .dag rSrc nsSrc) :=
          hSameT.trans (Prod.ext hKeyT hMt)
        have hSrcEq : mapsSrc.getD t (0, .trivial) = (Φ.univVars[t], .dag rSrc nsSrc) := by
          rw [List.getD_eq_getElem _ _ htLt]; exact Prod.ext hKeyT hMt
        obtain ⟨hsNs, hRootNs, hallNs⟩ := hWfSrc t htU rSrc nsSrc hMt
        simp only [hCurEq]
        have hE1 : ∀ p ∈ nsSrc, let e := mresExtId base uLen idStride i t p.1
            findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
            ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
              formulaIff (.atom e) (mergeNodeFormula base uLen idStride i t p.2) := fun p hp ↦ by
          obtain ⟨h1, h2⟩ := hExtCur t htU rSrc nsSrc hCurEq p hp
          exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
        have hE2 : ∀ p ∈ nsSrc, let e := mresExtId base uLen idStride iSrc t p.1
            findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
            ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
              formulaIff (.atom e) (mergeNodeFormula base uLen idStride iSrc t p.2) := fun p hp ↦ by
          obtain ⟨h1, h2⟩ := hExtSrc t htU rSrc nsSrc hSrcEq p hp
          exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
        simp only [hKeyT]
        obtain ⟨hd2, hcPos, h2⟩ := isQBFeFregeDeriv_append_chunkStratCopy_self hdS Γ hsNs hRootNs
          hallNs hE1 hE2 (hMem t htU rSrc nsSrc hCurEq)
        rw [List.length_append, List.append_assoc] at hd2 h2
        rw [List.length_append] at hcPos
        set c := chunkStratCopy ls0 Γ base uLen idStride i iSrc t Φ.univVars[t] rSrc rSrc
          nsSrc nsSrc (nsSrc.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) (ls.length + acc.1.length)
        have hidxE : ls.length + acc.1.length + c.length - 1 =
            (ls ++ (acc.1 ++ c)).length - 1 := by simp; omega
        dsimp only [c, acc, stepS] at hd2 hcPos h2 hidxE hlenS hgetS
        simp only [htakeAnts, hMt, hKeyT, List.map_append, List.map_singleton]
        refine ⟨hd2, by simp only [List.length_append, List.length_singleton, hlenS], fun k hk ↦ ?_⟩
        simp only [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          obtain ⟨h1, hg1⟩ := hgetS k hlt
          exact ⟨by simp only [List.length_append] at h1 ⊢; omega,
            by rw [← List.append_assoc, getD_append_left h1]; exact hg1⟩
        · rw [List.getElem_append_right (by omega), List.getElem_append_right le_rfl]
          simp only [List.getElem_singleton]
          refine ⟨by rw [hidxE]; simp only [List.length_append]; omega, by rw [hidxE]; exact h2⟩
  have hSfull := hSinv mapsSrc.length le_rfl
  rw [take_length_zipIdx, List.take_length] at hSfull
  have hEq : chunkAllStratCopy ls0 Γ base uLen idStride i iSrc mapsCur mapsSrc ls.length =
      mapsSrc.zipIdx.foldl stepS ([], []) := rfl
  dsimp only; rw [hEq]
  refine ⟨hSfull.1, by simpa only [length_stratAnts, List.length_map] using hSfull.2.1,
    fun k hk ↦ ?_⟩
  have hk' : k < ((stratAntPairs base uLen idStride iSrc mapsSrc).map
      fun p ↦ formulaIff (.atom p.1) (.atom p.2)).length := by
    rw [List.length_map]; rw [length_stratAnts] at hk; exact hk
  rw [stratAnts_getElem (by rw [length_stratAnts] at hk; exact hk)]
  simpa only [List.getElem_map] using hSfull.2.2 k hk'

/-- Soundness of `chunkResStrat1`. -/
theorem isQBFeFregeDeriv_append_chunkResStrat1 {Φ : PCNF}
    {ls0 ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls)
    (Γ₁ : List (Formula ℕ)) {base uLen idStride i i₁ piv iNegPiv : ℕ}
    {maps₁ maps₂ maps₃ : List (ℕ × MergeMap)}
    (hlen1 : maps₁.length = Φ.univVars.length) (hlen2 : maps₂.length = Φ.univVars.length)
    (hlen3 : maps₃.length = Φ.univVars.length)
    (hKey1 : ∀ (j : ℕ) (hj : j < Φ.univVars.length), (maps₁[j]'(hlen1 ▸ hj)).1 = Φ.univVars[j])
    (hKey3 : ∀ (j : ℕ) (hj : j < Φ.univVars.length), (maps₃[j]'(hlen3 ▸ hj)).1 = Φ.univVars[j])
    (hMergeAt : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      MergeMap.mergeStepB Φ Φ.univVars[j] piv (i + 2) (maps₁[j]'(hlen1 ▸ hj)).2
        (maps₂[j]'(hlen2 ▸ hj)).2 = some (maps₃[j]'(hlen3 ▸ hj)).2)
    (hWf1 : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (maps₁[j]'(hlen1 ▸ hj)).2.wfB Φ Φ.univVars[j] (i₁ + 3) = true)
    (hWf2 : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (maps₂[j]'(hlen2 ▸ hj)).2.wfB Φ Φ.univVars[j] (i + 3) = true)
    (hWf3 : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (maps₃[j]'(hlen3 ▸ hj)).2.wfB Φ Φ.univVars[j] (i + 3) = true)
    (hExtCur : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      maps₃.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      ∀ p ∈ ns,
        let e := mresExtId base uLen idStride i j p.1
        findExtLineIdx ls0 e < ls.length ∧
        (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
          formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j p.2))
    (hExt1 : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      maps₁.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      ∀ p ∈ ns,
        let e := mresExtId base uLen idStride i₁ j p.1
        findExtLineIdx ls0 e < ls.length ∧
        (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
          formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₁ j p.2))
    (hMem : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      maps₃.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      formulaIff (.atom Φ.univVars[j]) (.atom (mresExtId base uLen idStride i j r)) ∈ Γ₁)
    (hiNegPiv : iNegPiv < ls.length)
    (hNegPiv : (ls.getD iNegPiv (.falsum, .hyp 0)).1 = imps Γ₁ (Proposition.neg (.atom piv))) :
    let resS1 :=
      chunkResStrat1 ls0 Γ₁ base uLen idStride i i₁ piv iNegPiv maps₁ maps₂ maps₃ ls.length
    IsQBFeFregeDeriv Φ (ls ++ resS1.1) ∧
      ∃ hlen : resS1.2.length = (stratAnts base uLen idStride i₁ maps₁).length,
      ∀ (k : ℕ) (hk : k < (stratAnts base uLen idStride i₁ maps₁).length),
        resS1.2[k]'(hlen ▸ hk) < (ls ++ resS1.1).length ∧
        ((ls ++ resS1.1).getD (resS1.2[k]'(hlen ▸ hk)) (.falsum, .hyp 0)).1 =
          imps Γ₁ ((stratAnts base uLen idStride i₁ maps₁)[k]) := by
  let stepS1 (acc : List (Formula ℕ × QBFeFregeStep) × List ℕ) (p : (ℕ × MergeMap) × ℕ) :=
    match p.1.2 with
    | .trivial => acc
    | .dag r₁ ns₁ =>
      match (maps₃.getD p.2 (0, .trivial)).2 with
      | .trivial => acc
      | .dag r₃ ns₃ =>
        let c :=
          match (maps₂.getD p.2 (0, .trivial)).2 with
          | .trivial =>
            chunkStratCopy ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁ ns₃ ns₁
              (ns₁.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) (ls.length + acc.1.length)
          | .dag r₂ ns₂ =>
            if MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
              chunkStratCopy ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁ ns₃ ns₁
                (if r₁ ≤ r₂ then ns₁.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)
                  else isoPairsSortedSwap r₁ r₂ ns₁ ns₂) (ls.length + acc.1.length)
            else
              chunkStratBranch ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 piv r₁ r₂ r₁
                false iNegPiv ns₃ ns₁ (ls.length + acc.1.length)
        (acc.1 ++ c, acc.2 ++ [ls.length + acc.1.length + c.length - 1])
  have hS1inv : ∀ t, t ≤ maps₁.length →
      let acc := (maps₁.zipIdx.take t).foldl stepS1 ([], [])
      let antsT := (stratAntPairs base uLen idStride i₁ (maps₁.take t)).map fun p ↦
        formulaIff (.atom p.1) (.atom p.2)
      IsQBFeFregeDeriv Φ (ls ++ acc.1) ∧ ∃ hlen : acc.2.length = antsT.length,
      ∀ (k : ℕ) (hk : k < antsT.length),
        acc.2[k]'(hlen ▸ hk) < (ls ++ acc.1).length ∧
        ((ls ++ acc.1).getD (acc.2[k]'(hlen ▸ hk)) (.falsum, .hyp 0)).1 = imps Γ₁ (antsT[k]) := by
    intro t ht
    induction t with
    | zero => exact ⟨by simpa using hd, by simp, fun _ hk ↦ by simp at hk⟩
    | succ t iht =>
      obtain ⟨hdS, hlenS, hgetS⟩ := iht (Nat.le_of_succ_le ht)
      have htLt : t < maps₁.length := ht
      have htU : t < Φ.univVars.length := hlen1 ▸ htLt
      have htakeZ : maps₁.zipIdx.take (t + 1) = maps₁.zipIdx.take t ++ [(maps₁[t], t)] := by
        rw [List.take_succ_eq_append_getElem (by simp [htLt])]; simp
      have htakeAnts := stratAntPairs_take_succ base uLen idStride i₁ maps₁ htLt
      simp only [htakeZ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (maps₁.zipIdx.take t).foldl stepS1 ([], [])
      dsimp only [stepS1]
      obtain ⟨M1, hM1⟩ : ∃ M, (maps₁[t]).2 = M := ⟨_, rfl⟩
      cases M1 with
      | trivial => simp only [htakeAnts, hM1, List.append_nil]; exact ⟨hdS, hlenS, hgetS⟩
      | dag r₁ ns₁ =>
        simp only [hM1]
        have hMt := hMergeAt t htU
        rw [hM1] at hMt
        have hwf1t := hWf1 t htU
        rw [hM1] at hwf1t
        obtain ⟨hs1, hRoot1, hall1⟩ := MergeMap.wfB_dag_iff.1 hwf1t
        have hSrcEq : maps₁.getD t (0, .trivial) = (Φ.univVars[t], .dag r₁ ns₁) := by
          rw [List.getD_eq_getElem _ _ htLt]; exact Prod.ext (hKey1 t htU) hM1
        have hFinish := resStrat_finish (Φ := Φ) Γ₁ htLt hM1 hlenS hgetS
        have hCopyCase : (maps₃[t]'(hlen3 ▸ htU)).2 = .dag r₁ ns₁ →
            let c := chunkStratCopy ls0 Γ₁ base uLen idStride i i₁ t (maps₁[t]).1 r₁ r₁
              ns₁ ns₁ (ns₁.map fun q ↦ (q.1, q.1)) (ls.length + acc.1.length)
            IsQBFeFregeDeriv Φ (ls ++ (acc.1 ++ c)) ∧ 0 < c.length ∧
            ((ls ++ (acc.1 ++ c)).getD ((ls ++ (acc.1 ++ c)).length - 1) (.falsum, .hyp 0)).1 =
              imps Γ₁ (formulaIff (.atom (maps₁[t]).1)
                (.atom (mresExtId base uLen idStride i₁ t r₁))) := fun hEq3 ↦ by
          have hCurEq : maps₃.getD t (0, .trivial) = (Φ.univVars[t], .dag r₁ ns₁) := by
            rw [List.getD_eq_getElem _ _ (hlen3 ▸ htU)]; exact Prod.ext (hKey3 t htU) hEq3
          have hE1 : ∀ p ∈ ns₁, let e := mresExtId base uLen idStride i t p.1
              findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
              ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                formulaIff (.atom e) (mergeNodeFormula base uLen idStride i t p.2) := fun p hp ↦ by
            obtain ⟨h1, h2⟩ := hExtCur t htU r₁ ns₁ hCurEq p hp
            exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
          have hE2 : ∀ p ∈ ns₁, let e := mresExtId base uLen idStride i₁ t p.1
              findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
              ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₁ t p.2) := fun p hp ↦ by
            obtain ⟨h1, h2⟩ := hExt1 t htU r₁ ns₁ hSrcEq p hp
            exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
          rw [hKey1 t htU]
          obtain ⟨hd2, hcPos, h2⟩ := isQBFeFregeDeriv_append_chunkStratCopy_self hdS Γ₁ hs1 hRoot1
            (fun p hp ↦ by
              obtain ⟨_, hm'⟩ := hall1 p hp; cases hnd : p.2 with
              | const _ => trivial
              | branch _ a b =>
                rw [hnd] at hm'; exact ⟨hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1, hm'.2.2.2.2.2⟩)
            hE1 hE2 (hMem t htU r₁ ns₁ hCurEq)
          rw [List.length_append, List.append_assoc] at hd2 h2
          rw [List.length_append] at hcPos; exact ⟨hd2, hcPos, h2⟩
        simp only [List.getD_eq_getElem _ _ (hlen2 ▸ htU), List.getD_eq_getElem _ _ (hlen3 ▸ htU)]
        obtain ⟨M2, hM2⟩ : ∃ M, (maps₂[t]'(hlen2 ▸ htU)).2 = M := ⟨_, rfl⟩
        cases M2 with
        | trivial =>
          rw [hM2, MergeMap.mergeStepB_trivial_right, Option.some.injEq] at hMt
          simp only [hM2, ← hMt]
          obtain ⟨hd2, hcPos, h2⟩ := hCopyCase hMt.symm; exact hFinish _ hd2 hcPos h2
        | dag r₂ ns₂ =>
          rw [hM2, MergeMap.mergeStepB_dag_dag] at hMt
          split_ifs at hMt with hiso hle hcond
          · simp only [Option.some.injEq] at hMt
            simp only [hM2, ← hMt, hiso, hle, ↓reduceIte]
            obtain ⟨hd2, hcPos, h2⟩ := hCopyCase hMt.symm; exact hFinish _ hd2 hcPos h2
          · simp only [Option.some.injEq] at hMt
            simp only [hM2, ← hMt, hiso, hle, ↓reduceIte]
            have hCurEq : maps₃.getD t (0, .trivial) = (Φ.univVars[t], .dag r₂ ns₂) := by
              rw [List.getD_eq_getElem _ _ (hlen3 ▸ htU)]; exact Prod.ext (hKey3 t htU) hMt.symm
            have hwf2t := hWf2 t htU; rw [hM2] at hwf2t
            obtain ⟨hs2, _, hall2⟩ := MergeMap.wfB_dag_iff.1 hwf2t
            obtain ⟨hRlen, hRmatch, _, hRnd2⟩ := (MergeMap.isIsoB_dag_iff r₁ r₂ ns₁ ns₂).1 hiso
            have hRfix := MergeMap.isoRel_fixed_point hRlen
            set R := MergeMap.isoRel r₁ r₂ ns₁ ns₂
            set pairs := isoPairsSortedSwap r₁ r₂ ns₁ ns₂
            have hMemIso := mem_isoPairsSortedSwap_iff hs2 hRmatch hRnd2
            have hpwP := pairwise_map_fst_isoPairsSortedSwap (r₁ := r₁) (r₂ := r₂) (ns₁ := ns₁) hs2
            have hmatchSw : ∀ p ∈ pairs, MergeMap.nodeMatchB ns₂ ns₁ p.1 p.2 = true := fun p hp ↦ by
              have hm := hRmatch p.swap ((hMemIso p).1 hp)
              rw [MergeMap.nodeMatchB_eq] at hm ⊢; dsimp only [Prod.swap] at hm
              rcases h1 : MergeMap.nodeLookup ns₁ p.2 with _ | nd₁
              · rw [h1] at hm; dsimp only at hm; cases hm
              · rcases h2 : MergeMap.nodeLookup ns₂ p.1 with _ | nd₂
                · rw [h1, h2] at hm; cases nd₁ <;> cases hm
                · rw [h1, h2] at hm; cases nd₁ <;> cases nd₂ <;>
                    first | exact hm | (simp only [beq_iff_eq] at hm ⊢; exact hm.symm)
            have hE1 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup ns₂ p.1 = some nd →
                let e := mresExtId base uLen idStride i t p.1
                findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
                ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                  formulaIff (.atom e) (mergeNodeFormula base uLen idStride i t nd) :=
              fun p _ nd hlu ↦ by
                obtain ⟨h1, h2⟩ := hExtCur t htU r₂ ns₂ hCurEq (p.1, nd)
                  ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs2).1 hlu)
                exact ⟨Nat.lt_of_lt_of_le h1 (by simp), by rw [getD_append_left h1]; exact h2⟩
            have hE2 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup ns₁ p.2 = some nd →
                let e := mresExtId base uLen idStride i₁ t p.2
                findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
                ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                  formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₁ t nd) :=
              fun p _ nd hlu ↦ by
                obtain ⟨h1, h2⟩ := hExt1 t htU r₁ ns₁ hSrcEq (p.2, nd)
                  ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs1).1 hlu)
                exact ⟨Nat.lt_of_lt_of_le h1 (by simp), by rw [getD_append_left h1]; exact h2⟩
            have hCl : ∀ p ∈ pairs, ∀ x a₁ b₁ a₂ b₂,
                MergeMap.nodeLookup ns₂ p.1 = some (.branch x a₁ b₁) →
                MergeMap.nodeLookup ns₁ p.2 = some (.branch x a₂ b₂) →
                a₁ < p.1 ∧ b₁ < p.1 ∧ (a₁, a₂) ∈ pairs ∧ (b₁, b₂) ∈ pairs :=
              fun p hp x a₁ b₁ a₂ b₂ h2 h1 ↦ by
                have hnd := (hall2 _ ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs2).1 h2)).2
                dsimp only at hnd
                obtain ⟨hA, hB⟩ := hRfix p.swap ((hMemIso p).1 hp) x a₂ b₂ x a₁ b₁ h1 h2
                exact ⟨hnd.2.2.1, hnd.2.2.2.1, (hMemIso _).2 hA, (hMemIso _).2 hB⟩
            simp only [hKey1 t htU]
            obtain ⟨hd2, hcPos, h2⟩ := isQBFeFregeDeriv_append_chunkStratCopy hdS Γ₁ hpwP
              hmatchSw hE1 hE2 hCl ((hMemIso _).2 (MergeMap.root_mem_isoRel r₁ r₂ ns₁ ns₂))
              (hMem t htU r₂ ns₂ hCurEq)
            rw [List.length_append, List.append_assoc] at hd2 h2; rw [List.length_append] at hcPos
            exact hFinish _ hd2 hcPos (by rw [hKey1 t htU]; exact h2)
          · simp only [Option.some.injEq] at hMt
            simp only [hM2, ← hMt, hiso, Bool.false_eq_true, ↓reduceIte]
            set ns₃ := MergeMap.mergeSortedNodes ns₁ ns₂ ++ [(i + 2, .branch piv r₁ r₂)]
            have hCurEq : maps₃.getD t (0, .trivial) = (Φ.univVars[t], .dag (i + 2) ns₃) := by
              rw [List.getD_eq_getElem _ _ (hlen3 ▸ htU)]; exact Prod.ext (hKey3 t htU) hMt.symm
            have hwf2t := hWf2 t htU; rw [hM2] at hwf2t
            have hs2 := (MergeMap.wfB_dag_iff.1 hwf2t).1
            have hwf3t := hWf3 t htU; rw [← hMt] at hwf3t
            have hs3 := (MergeMap.wfB_dag_iff.1 hwf3t).1
            have hcompat := (Eq.mp (Bool.and_eq_true _ _) hcond).2
            have hSub1 : ∀ p ∈ ns₁, p ∈ ns₃ := fun p hp ↦ List.mem_append_left _
              ((MergeMap.mem_mergeSortedNodes_iff hs1 hs2 hcompat p).2 (Or.inl hp))
            have hEC : ∀ p ∈ ns₃, let e := mresExtId base uLen idStride i t p.1
                findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
                ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                  formulaIff (.atom e) (mergeNodeFormula base uLen idStride i t p.2) :=
              fun p hp ↦ by
                obtain ⟨h1, h2⟩ := hExtCur t htU (i + 2) ns₃ hCurEq p hp
                exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
            have hES : ∀ p ∈ ns₁, let e := mresExtId base uLen idStride i₁ t p.1
                findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
                ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                  formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₁ t p.2) :=
              fun p hp ↦ by
              obtain ⟨h1, h2⟩ := hExt1 t htU r₁ ns₁ hSrcEq p hp
              exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
            simp only [hKey1 t htU]
            obtain ⟨hd2, hcPos, h2⟩ := isQBFeFregeDeriv_append_chunkStratBranch
              (piv := piv) (r1 := r₁) (r2 := r₂) (isBranchTrue := false) (iCond := iNegPiv)
              hdS Γ₁ hs3 hs1
              (fun p hp ↦ by
                obtain ⟨_, hm'⟩ := hall1 p hp; cases hnd : p.2 with
                | const _ => trivial
                | branch _ a b =>
                rw [hnd] at hm'; exact ⟨hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1, hm'.2.2.2.2.2⟩)
              hSub1 hRoot1 hEC hES (by simp [ns₃]) rfl (hMem t htU (i + 2) ns₃ hCurEq)
              (Nat.lt_of_lt_of_le hiNegPiv (by simp))
              (by rw [getD_append_left hiNegPiv]; exact hNegPiv)
            rw [List.length_append, List.append_assoc] at hd2 h2; rw [List.length_append] at hcPos
            exact hFinish _ hd2 hcPos (by rw [hKey1 t htU]; exact h2)
  have hS1full := hS1inv maps₁.length le_rfl
  rw [take_length_zipIdx, List.take_length] at hS1full
  have hEq1 : chunkResStrat1 ls0 Γ₁ base uLen idStride i i₁ piv iNegPiv maps₁ maps₂ maps₃
      ls.length = maps₁.zipIdx.foldl stepS1 ([], []) := rfl
  dsimp only; rw [hEq1]
  refine ⟨hS1full.1, by simpa only [length_stratAnts, List.length_map] using hS1full.2.1,
    fun k hk ↦ ?_⟩
  have hk' : k < ((stratAntPairs base uLen idStride i₁ maps₁).map
      fun p ↦ formulaIff (.atom p.1) (.atom p.2)).length := by
    rw [List.length_map]; rw [length_stratAnts] at hk; exact hk
  rw [stratAnts_getElem (by rw [length_stratAnts] at hk; exact hk)]
  simpa only [List.getElem_map] using hS1full.2.2 k hk'

/-- Soundness of `chunkResStrat2`. -/
theorem isQBFeFregeDeriv_append_chunkResStrat2 {Φ : PCNF}
    {ls0 ls : List (Formula ℕ × QBFeFregeStep)} (hd : IsQBFeFregeDeriv Φ ls)
    (Γ₂ : List (Formula ℕ)) {base uLen idStride i i₂ piv iPiv : ℕ}
    {maps₁ maps₂ maps₃ : List (ℕ × MergeMap)}
    (hlen1 : maps₁.length = Φ.univVars.length) (hlen2 : maps₂.length = Φ.univVars.length)
    (hlen3 : maps₃.length = Φ.univVars.length)
    (hKey2 : ∀ (j : ℕ) (hj : j < Φ.univVars.length), (maps₂[j]'(hlen2 ▸ hj)).1 = Φ.univVars[j])
    (hKey3 : ∀ (j : ℕ) (hj : j < Φ.univVars.length), (maps₃[j]'(hlen3 ▸ hj)).1 = Φ.univVars[j])
    (hMergeAt : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      MergeMap.mergeStepB Φ Φ.univVars[j] piv (i + 2) (maps₁[j]'(hlen1 ▸ hj)).2
        (maps₂[j]'(hlen2 ▸ hj)).2 = some (maps₃[j]'(hlen3 ▸ hj)).2)
    (hWf1 : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (maps₁[j]'(hlen1 ▸ hj)).2.wfB Φ Φ.univVars[j] (i + 3) = true)
    (hWf2 : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (maps₂[j]'(hlen2 ▸ hj)).2.wfB Φ Φ.univVars[j] (i₂ + 3) = true)
    (hWf3 : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
      (maps₃[j]'(hlen3 ▸ hj)).2.wfB Φ Φ.univVars[j] (i + 3) = true)
    (hExtCur : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      maps₃.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      ∀ p ∈ ns,
        let e := mresExtId base uLen idStride i j p.1
        findExtLineIdx ls0 e < ls.length ∧
        (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
          formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j p.2))
    (hExt2 : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      maps₂.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      ∀ p ∈ ns,
        let e := mresExtId base uLen idStride i₂ j p.1
        findExtLineIdx ls0 e < ls.length ∧
        (ls.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
          formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₂ j p.2))
    (hMem : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
      maps₃.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
      formulaIff (.atom Φ.univVars[j]) (.atom (mresExtId base uLen idStride i j r)) ∈ Γ₂)
    (hiPiv : iPiv < ls.length)
    (hPiv : (ls.getD iPiv (.falsum, .hyp 0)).1 = imps Γ₂ (.atom piv)) :
    let resS2 := chunkResStrat2 ls0 Γ₂ base uLen idStride i i₂ piv iPiv maps₁ maps₂ maps₃ ls.length
    IsQBFeFregeDeriv Φ (ls ++ resS2.1) ∧
      ∃ hlen : resS2.2.length = (stratAnts base uLen idStride i₂ maps₂).length,
      ∀ (k : ℕ) (hk : k < (stratAnts base uLen idStride i₂ maps₂).length),
        resS2.2[k]'(hlen ▸ hk) < (ls ++ resS2.1).length ∧
        ((ls ++ resS2.1).getD (resS2.2[k]'(hlen ▸ hk)) (.falsum, .hyp 0)).1 =
          imps Γ₂ ((stratAnts base uLen idStride i₂ maps₂)[k]) := by
  let stepS2 (acc : List (Formula ℕ × QBFeFregeStep) × List ℕ) (p : (ℕ × MergeMap) × ℕ) :=
    match p.1.2 with
    | .trivial => acc
    | .dag r₂ ns₂ =>
      match (maps₃.getD p.2 (0, .trivial)).2 with
      | .trivial => acc
      | .dag r₃ ns₃ =>
        let c :=
          match (maps₁.getD p.2 (0, .trivial)).2 with
          | .trivial =>
            chunkStratCopy ls0 Γ₂ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂ ns₃ ns₂
              (ns₂.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) (ls.length + acc.1.length)
          | .dag r₁ ns₁ =>
            if MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
              chunkStratCopy ls0 Γ₂ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂ ns₃ ns₂
                (if r₁ ≤ r₂ then isoPairsSorted r₁ r₂ ns₁ ns₂
                  else ns₂.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) (ls.length + acc.1.length)
            else
              chunkStratBranch ls0 Γ₂ base uLen idStride i i₂ p.2 p.1.1 piv r₁ r₂ r₂
                true iPiv ns₃ ns₂ (ls.length + acc.1.length)
        (acc.1 ++ c, acc.2 ++ [ls.length + acc.1.length + c.length - 1])
  have hS2inv : ∀ t, t ≤ maps₂.length →
      let acc := (maps₂.zipIdx.take t).foldl stepS2 ([], [])
      let antsT := (stratAntPairs base uLen idStride i₂ (maps₂.take t)).map fun p ↦
        formulaIff (.atom p.1) (.atom p.2)
      IsQBFeFregeDeriv Φ (ls ++ acc.1) ∧ ∃ hlen : acc.2.length = antsT.length,
      ∀ (k : ℕ) (hk : k < antsT.length),
        acc.2[k]'(hlen ▸ hk) < (ls ++ acc.1).length ∧
        ((ls ++ acc.1).getD (acc.2[k]'(hlen ▸ hk)) (.falsum, .hyp 0)).1 = imps Γ₂ (antsT[k]) := by
    intro t ht
    induction t with
    | zero => exact ⟨by simpa using hd, by simp, fun _ hk ↦ by simp at hk⟩
    | succ t iht =>
      obtain ⟨hdS, hlenS, hgetS⟩ := iht (Nat.le_of_succ_le ht)
      have htLt : t < maps₂.length := ht
      have htU : t < Φ.univVars.length := hlen2 ▸ htLt
      have htakeZ : maps₂.zipIdx.take (t + 1) = maps₂.zipIdx.take t ++ [(maps₂[t], t)] := by
        rw [List.take_succ_eq_append_getElem (by simp [htLt])]; simp
      have htakeAnts := stratAntPairs_take_succ base uLen idStride i₂ maps₂ htLt
      simp only [htakeZ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (maps₂.zipIdx.take t).foldl stepS2 ([], [])
      dsimp only [stepS2]
      obtain ⟨M2, hM2⟩ : ∃ M, (maps₂[t]).2 = M := ⟨_, rfl⟩
      cases M2 with
      | trivial => simp only [htakeAnts, hM2, List.append_nil]; exact ⟨hdS, hlenS, hgetS⟩
      | dag r₂ ns₂ =>
        simp only [hM2]
        have hMt := hMergeAt t htU
        rw [hM2] at hMt
        have hwf2t := hWf2 t htU; rw [hM2] at hwf2t
        obtain ⟨hs2, hRoot2, hall2⟩ := MergeMap.wfB_dag_iff.1 hwf2t
        have hSrcEq : maps₂.getD t (0, .trivial) = (Φ.univVars[t], .dag r₂ ns₂) := by
          rw [List.getD_eq_getElem _ _ htLt]; exact Prod.ext (hKey2 t htU) hM2
        have hFinish := resStrat_finish (Φ := Φ) Γ₂ htLt hM2 hlenS hgetS
        have hCopyCase2 : (maps₃[t]'(hlen3 ▸ htU)).2 = .dag r₂ ns₂ →
            let c := chunkStratCopy ls0 Γ₂ base uLen idStride i i₂ t (maps₂[t]).1 r₂ r₂
              ns₂ ns₂ (ns₂.map fun q ↦ (q.1, q.1)) (ls.length + acc.1.length)
            IsQBFeFregeDeriv Φ (ls ++ (acc.1 ++ c)) ∧ 0 < c.length ∧
            ((ls ++ (acc.1 ++ c)).getD ((ls ++ (acc.1 ++ c)).length - 1) (.falsum, .hyp 0)).1 =
              imps Γ₂ (formulaIff (.atom (maps₂[t]).1)
                (.atom (mresExtId base uLen idStride i₂ t r₂))) := fun hEq3 ↦ by
          have hCurEq : maps₃.getD t (0, .trivial) = (Φ.univVars[t], .dag r₂ ns₂) := by
            rw [List.getD_eq_getElem _ _ (hlen3 ▸ htU)]; exact Prod.ext (hKey3 t htU) hEq3
          have hE1 : ∀ p ∈ ns₂, let e := mresExtId base uLen idStride i t p.1
              findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
              ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                formulaIff (.atom e) (mergeNodeFormula base uLen idStride i t p.2) := fun p hp ↦ by
            obtain ⟨h1, h2⟩ := hExtCur t htU r₂ ns₂ hCurEq p hp
            exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
          have hE2 : ∀ p ∈ ns₂, let e := mresExtId base uLen idStride i₂ t p.1
              findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
              ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₂ t p.2) := fun p hp ↦ by
            obtain ⟨h1, h2⟩ := hExt2 t htU r₂ ns₂ hSrcEq p hp
            exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
          rw [hKey2 t htU]
          obtain ⟨hd2, hcPos, h2⟩ := isQBFeFregeDeriv_append_chunkStratCopy_self hdS Γ₂ hs2 hRoot2
            (fun p hp ↦ by
              obtain ⟨_, hm'⟩ := hall2 p hp; cases hnd : p.2 with
              | const _ => trivial
              | branch _ a b =>
                rw [hnd] at hm'; exact ⟨hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1, hm'.2.2.2.2.2⟩)
            hE1 hE2 (hMem t htU r₂ ns₂ hCurEq)
          rw [List.length_append, List.append_assoc] at hd2 h2
          rw [List.length_append] at hcPos; exact ⟨hd2, hcPos, h2⟩
        simp only [List.getD_eq_getElem _ _ (hlen1 ▸ htU), List.getD_eq_getElem _ _ (hlen3 ▸ htU)]
        obtain ⟨M1, hM1⟩ : ∃ M, (maps₁[t]'(hlen1 ▸ htU)).2 = M := ⟨_, rfl⟩
        cases M1 with
        | trivial =>
          rw [hM1, MergeMap.mergeStepB_trivial_left, Option.some.injEq] at hMt
          simp only [hM1, ← hMt]
          obtain ⟨hd2, hcPos, h2⟩ := hCopyCase2 hMt.symm; exact hFinish _ hd2 hcPos h2
        | dag r₁ ns₁ =>
          rw [hM1, MergeMap.mergeStepB_dag_dag] at hMt
          split_ifs at hMt with hiso hle hcond
          · simp only [Option.some.injEq] at hMt
            simp only [hM1, ← hMt, hiso, hle, ↓reduceIte]
            have hCurEq : maps₃.getD t (0, .trivial) = (Φ.univVars[t], .dag r₁ ns₁) := by
              rw [List.getD_eq_getElem _ _ (hlen3 ▸ htU)]; exact Prod.ext (hKey3 t htU) hMt.symm
            have hwf1t := hWf1 t htU; rw [hM1] at hwf1t
            obtain ⟨hs1, _, hall1⟩ := MergeMap.wfB_dag_iff.1 hwf1t
            obtain ⟨hRlen, hRmatch, hRnd1, _⟩ := (MergeMap.isIsoB_dag_iff r₁ r₂ ns₁ ns₂).1 hiso
            have hRfix := MergeMap.isoRel_fixed_point hRlen
            set R := MergeMap.isoRel r₁ r₂ ns₁ ns₂; set pairs := isoPairsSorted r₁ r₂ ns₁ ns₂
            have hMemIso := mem_isoPairsSorted_iff hs1 hRmatch hRnd1
            have hpwP := pairwise_map_fst_isoPairsSorted (r₁ := r₁) (r₂ := r₂) (ns₂ := ns₂) hs1
            have hE1 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup ns₁ p.1 = some nd →
                let e := mresExtId base uLen idStride i t p.1
                findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
                ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                  formulaIff (.atom e) (mergeNodeFormula base uLen idStride i t nd) :=
              fun p _ nd hlu ↦ by
                obtain ⟨h1, h2⟩ := hExtCur t htU r₁ ns₁ hCurEq (p.1, nd)
                  ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs1).1 hlu)
                exact ⟨Nat.lt_of_lt_of_le h1 (by simp), by rw [getD_append_left h1]; exact h2⟩
            have hE2 : ∀ p ∈ pairs, ∀ nd, MergeMap.nodeLookup ns₂ p.2 = some nd →
                let e := mresExtId base uLen idStride i₂ t p.2
                findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
                ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                  formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₂ t nd) :=
              fun p _ nd hlu ↦ by
              obtain ⟨h1, h2⟩ := hExt2 t htU r₂ ns₂ hSrcEq (p.2, nd)
                ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs2).1 hlu)
              exact ⟨Nat.lt_of_lt_of_le h1 (by simp), by rw [getD_append_left h1]; exact h2⟩
            have hCl : ∀ p ∈ pairs, ∀ x a₁ b₁ a₂ b₂,
                MergeMap.nodeLookup ns₁ p.1 = some (.branch x a₁ b₁) →
                MergeMap.nodeLookup ns₂ p.2 = some (.branch x a₂ b₂) →
                a₁ < p.1 ∧ b₁ < p.1 ∧ (a₁, a₂) ∈ pairs ∧ (b₁, b₂) ∈ pairs :=
              fun p hp x a₁ b₁ a₂ b₂ h1 h2 ↦ by
                have hnd := (hall1 _ ((MergeMap.nodeLookup_eq_some_iff_of_sorted hs1).1 h1)).2
                dsimp only at hnd
                obtain ⟨hA, hB⟩ := hRfix p ((hMemIso p).1 hp) x a₁ b₁ x a₂ b₂ h1 h2
                exact ⟨hnd.2.2.1, hnd.2.2.2.1, (hMemIso _).2 hA, (hMemIso _).2 hB⟩
            simp only [hKey2 t htU]
            obtain ⟨hd2, hcPos, h2⟩ := isQBFeFregeDeriv_append_chunkStratCopy hdS Γ₂ hpwP
              (fun p hp ↦ hRmatch p ((hMemIso p).1 hp)) hE1 hE2 hCl
              ((hMemIso _).2 (MergeMap.root_mem_isoRel r₁ r₂ ns₁ ns₂))
              (hMem t htU r₁ ns₁ hCurEq)
            rw [List.length_append, List.append_assoc] at hd2 h2; rw [List.length_append] at hcPos
            exact hFinish _ hd2 hcPos (by rw [hKey2 t htU]; exact h2)
          · simp only [Option.some.injEq] at hMt
            simp only [hM1, ← hMt, hiso, hle, ↓reduceIte]
            obtain ⟨hd2, hcPos, h2⟩ := hCopyCase2 hMt.symm; exact hFinish _ hd2 hcPos h2
          · simp only [Option.some.injEq] at hMt
            simp only [hM1, ← hMt, hiso, Bool.false_eq_true, ↓reduceIte]
            set ns₃ := MergeMap.mergeSortedNodes ns₁ ns₂ ++ [(i + 2, .branch piv r₁ r₂)]
            have hCurEq : maps₃.getD t (0, .trivial) = (Φ.univVars[t], .dag (i + 2) ns₃) := by
              rw [List.getD_eq_getElem _ _ (hlen3 ▸ htU)]; exact Prod.ext (hKey3 t htU) hMt.symm
            have hwf1t := hWf1 t htU; rw [hM1] at hwf1t
            have hs1 := (MergeMap.wfB_dag_iff.1 hwf1t).1
            have hwf3t := hWf3 t htU; rw [← hMt] at hwf3t
            have hs3 := (MergeMap.wfB_dag_iff.1 hwf3t).1
            have hcompat := (Eq.mp (Bool.and_eq_true _ _) hcond).2
            have hSub2 : ∀ p ∈ ns₂, p ∈ ns₃ := fun p hp ↦ List.mem_append_left _
              ((MergeMap.mem_mergeSortedNodes_iff hs1 hs2 hcompat p).2 (Or.inr hp))
            have hEC : ∀ p ∈ ns₃, let e := mresExtId base uLen idStride i t p.1
                findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
                ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                  formulaIff (.atom e) (mergeNodeFormula base uLen idStride i t p.2) :=
              fun p hp ↦ by
                obtain ⟨h1, h2⟩ := hExtCur t htU (i + 2) ns₃ hCurEq p hp
                exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
            have hES : ∀ p ∈ ns₂, let e := mresExtId base uLen idStride i₂ t p.1
                findExtLineIdx ls0 e < (ls ++ acc.1).length ∧
                ((ls ++ acc.1).getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
                  formulaIff (.atom e) (mergeNodeFormula base uLen idStride i₂ t p.2) :=
              fun p hp ↦ by
              obtain ⟨h1, h2⟩ := hExt2 t htU r₂ ns₂ hSrcEq p hp
              exact ⟨by simp; omega, by rw [getD_append_left h1]; exact h2⟩
            simp only [hKey2 t htU]
            obtain ⟨hd2, hcPos, h2⟩ := isQBFeFregeDeriv_append_chunkStratBranch
              (piv := piv) (r1 := r₁) (r2 := r₂) (isBranchTrue := true) (iCond := iPiv)
              hdS Γ₂ hs3 hs2
              (fun p hp ↦ by
                obtain ⟨_, hm'⟩ := hall2 p hp; cases hnd : p.2 with
                | const _ => trivial
                | branch _ a b =>
                rw [hnd] at hm'; exact ⟨hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1, hm'.2.2.2.2.2⟩)
              hSub2 hRoot2 hEC hES (by simp [ns₃]) rfl (hMem t htU (i + 2) ns₃ hCurEq)
              (Nat.lt_of_lt_of_le hiPiv (by simp)) (by rw [getD_append_left hiPiv]; exact hPiv)
            rw [List.length_append, List.append_assoc] at hd2 h2; rw [List.length_append] at hcPos
            exact hFinish _ hd2 hcPos (by rw [hKey2 t htU]; exact h2)
  have hS2full := hS2inv maps₂.length le_rfl
  rw [take_length_zipIdx, List.take_length] at hS2full
  have hEq2 : chunkResStrat2 ls0 Γ₂ base uLen idStride i i₂ piv iPiv maps₁ maps₂ maps₃
      ls.length = maps₂.zipIdx.foldl stepS2 ([], []) := rfl
  dsimp only; rw [hEq2]
  refine ⟨hS2full.1, by simpa only [length_stratAnts, List.length_map] using hS2full.2.1,
    fun k hk ↦ ?_⟩
  have hk' : k < ((stratAntPairs base uLen idStride i₂ maps₂).map
      fun p ↦ formulaIff (.atom p.1) (.atom p.2)).length := by
    rw [List.length_map]; rw [length_stratAnts] at hk; exact hk
  rw [stratAnts_getElem (by rw [length_stratAnts] at hk; exact hk)]
  simpa only [List.getElem_map] using hS2full.2.2 k hk'

end PrenexQBF
end PaperLib
