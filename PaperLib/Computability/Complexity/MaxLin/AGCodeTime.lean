module

public import PaperLib.Computability.Complexity.MaxLin.AGCodeBuilder
public import PaperLib.Computability.Complexity.MaxLin.GSRoundTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Computability of the Constructive AG Multiplication Code Builder

This module proves `Turing.MultiTapeTM.ComputableInPolyTime` for the constructive
algebraic-geometry multiplication code builder `PaperLib.Computability.buildAGCode` and its
three auxiliary matrix constructors (`agGenSeriesList`, `agGenLaurentMatrix`, `agGenEvalMatrix`)
in unary message length `k_msg`.

## Main results

* `PaperLib.Computability.computableInPolyTime_agGenSeriesList`: polynomial-time computability of
  the truncated Laurent series generator table `{x_0 ^ b * v_i}`.
* `PaperLib.Computability.computableInPolyTime_agGenLaurentMatrix`: polynomial-time computability
  of the Laurent-vanishing constraint matrix cutting out `ℒ(r · P_∞)`.
* `PaperLib.Computability.computableInPolyTime_agGenEvalMatrix`: polynomial-time computability of
  the splitting-point evaluation matrix of `{x_0 ^ b * v_i}`.
* `PaperLib.Computability.computableInPolyTime_agEvalPipeline`: polynomial-time computability of
  the systematic AG encoding and zero-vanishing basis pipeline `agEvalPipeline`.
* `PaperLib.Computability.computableInPolyTime_agFromRoundTwo`: polynomial-time computability of
  Riemann–Roch extraction from Round-2 maximal-order output `agFromRoundTwo`.
* `PaperLib.Computability.computableInPolyTime_buildAGCode`: polynomial-time computability of
  `buildAGCode E Q` in unary message length `k_msg`.

## References

* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
* Nir Bitansky, Prahladh Harsha, Yuval Ishai, Ron D. Rothblum, and David J. Wu, *Dot-Product Proofs
  and Their Applications*, 2024 IEEE 65th Annual Symposium on Foundations of Computer Science
  (FOCS), pp. 806–825, 2024, `doi:10.1109/FOCS61266.2024.00057`.
-/

public section

open Turing.MultiTapeTM PaperLib.FieldTheory PaperLib.FieldTheory.GarciaStichtenoth
open PaperLib.PowerSeries PaperLib.Computability.Complexity.MaxLin
open PaperLib.Computability.TruncatedSeries

namespace PaperLib.Computability

section AGCodePolyTime

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

/-- Polynomial-time computability of `agGenSeriesList`. -/
theorem computableInPolyTime_agGenSeriesList :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List E × List (List E)) =>
        agGenSeriesList p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair (encVec E) (encMat E)))
      (encMat E) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encPair (encVec E) (encMat E))
  have hD : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List E × List (List E)) => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List E × List (List E)) => p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hN : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List E × List (List E)) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hs0 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List E × List (List E)) => p.2.1) eIn (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hser : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List E × List (List E)) => p.2.2) eIn (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  have hs0Pows : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List E × List (List E)) =>
        (List.range (p.1.1.2 + 1)).map fun b => polyPowTrunc p.1.2 p.2.1 b)
      eIn (encMat E) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (ComputableInPolyTime.unary_add' hB (.const 1)))
      (computableInPolyTime_comp3 (computableInPolyTime_polyPowTrunc E)
        (hN.comp' (ComputableInPolyTime.fst _ _))
        (hs0.comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  let eCtx := encPair eIn (encMat E)
  have hctx : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List E × List (List E)) =>
        (p, (List.range (p.1.1.2 + 1)).map fun b => polyPowTrunc p.1.2 p.2.1 b))
      eIn eCtx := ComputableInPolyTime.id'.prod hs0Pows
  let eRow := encPair eCtx encUnary
  let eCell := encPair eRow encUnary
  have hcell : ComputableInPolyTime
      (fun r : (((((ℕ × ℕ) × ℕ) × (List E × List (List E))) × List (List E)) × ℕ) × ℕ =>
        psShiftRight r.1.1.1.1.2 ((r.1.1.1.1.1.2 - r.2) * r.1.1.1.1.1.1)
          (polyMulTrunc r.1.1.1.1.2 (r.1.1.2.getD r.2 []) (r.1.1.1.2.2.getD r.1.2 [])))
      eCell (encVec E) := by
    have hfp : ComputableInPolyTime
        (fun r : (((((ℕ × ℕ) × ℕ) × (List E × List (List E))) × List (List E)) × ℕ) × ℕ =>
          r.1.1.1) eCell eIn :=
      (ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have hsp : ComputableInPolyTime
        (fun r : (((((ℕ × ℕ) × ℕ) × (List E × List (List E))) × List (List E)) × ℕ) × ℕ =>
          r.1.1.2) eCell (encMat E) :=
      (ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have hi : ComputableInPolyTime
        (fun r : (((((ℕ × ℕ) × ℕ) × (List E × List (List E))) × List (List E)) × ℕ) × ℕ =>
          r.1.2) eCell encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hb : ComputableInPolyTime
        (fun r : (((((ℕ × ℕ) × ℕ) × (List E × List (List E))) × List (List E)) × ℕ) × ℕ =>
          r.2) eCell encUnary := ComputableInPolyTime.snd _ _
    have hshift := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_sub' (hB.comp' hfp) hb) (hD.comp' hfp)
    have hmul := computableInPolyTime_comp3 (computableInPolyTime_polyMulTrunc E)
      (hN.comp' hfp)
      (ComputableInPolyTime.listGetDWithInput hsp hb [])
      (ComputableInPolyTime.listGetDWithInput (hser.comp' hfp) hi [])
    exact computableInPolyTime_comp3 (computableInPolyTime_psShiftRight E)
      (hN.comp' hfp) hshift hmul
  have hrow : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × (List E × List (List E))) × List (List E)) × ℕ =>
        (List.range (q.1.1.1.1.2 + 1)).map fun b =>
          psShiftRight q.1.1.1.2 ((q.1.1.1.1.2 - b) * q.1.1.1.1.1)
            (polyMulTrunc q.1.1.1.2 (q.1.2.getD b []) (q.1.1.2.2.getD q.2 [])))
      eRow (encMat E) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        (ComputableInPolyTime.unary_add'
          (hB.comp' ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
          (.const 1)))
      hcell
  have hflat : ComputableInPolyTime
      (fun c : (((ℕ × ℕ) × ℕ) × (List E × List (List E))) × List (List E) =>
        (List.range c.1.1.1.1).flatMap fun i =>
          (List.range (c.1.1.1.2 + 1)).map fun b =>
            psShiftRight c.1.1.2 ((c.1.1.1.2 - b) * c.1.1.1.1)
              (polyMulTrunc c.1.1.2 (c.2.getD b []) (c.1.2.2.getD i [])))
      eCtx (encMat E) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst _ _)))
      hrow
  exact computableInPolyTime_of_fun_eq (hflat.comp' hctx) fun ⟨⟨⟨_, _⟩, _⟩, _, _⟩ => rfl

/-- Polynomial-time computability of `agGenLaurentMatrix`. -/
theorem computableInPolyTime_agGenLaurentMatrix :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List E) => agGenLaurentMatrix p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encMat E)) (encMat E) := by
  let eIn := encPair (encPair encUnary encUnary) (encMat E)
  have hnRows : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hnGen : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hgs : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => p.2) eIn (encMat E) :=
    ComputableInPolyTime.snd _ _
  let eRow := encPair eIn encUnary
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E)) × ℕ =>
        (List.range q.1.1.2).map fun idx => (q.1.2.getD idx []).getD q.2 0)
      eRow (encVec E) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hnGen.comp' (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput
          (hgs.comp' ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _) [])
        ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)) 0)
  have hfull : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List E) =>
        (List.range p.1.1).map fun k =>
          (List.range p.1.2).map fun idx => (p.2.getD idx []).getD k 0)
      eIn (encMat E) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hnRows) hrow
  exact computableInPolyTime_of_fun_eq hfull fun _ => rfl

/-- Polynomial-time computability of `agGenEvalMatrix`. -/
theorem computableInPolyTime_agGenEvalMatrix :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List E × List (List E)) =>
        agGenEvalMatrix p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair (encVec E) (encMat E))) (encMat E) := by
  let eIn := encPair (encPair encUnary encUnary) (encPair (encVec E) (encMat E))
  have hD : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List E × List (List E)) => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List E × List (List E)) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hpts0 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List E × List (List E)) => p.2.1) eIn (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hev : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List E × List (List E)) => p.2.2) eIn (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  let eJ := encPair eIn encUnary
  let eJI := encPair eJ encUnary
  let eJIB := encPair eJI encUnary
  have hcell : ComputableInPolyTime
      (fun r : ((((ℕ × ℕ) × (List E × List (List E))) × ℕ) × ℕ) × ℕ =>
        (r.1.1.1.2.1.getD r.1.1.2 0) ^ r.2 * matGet r.1.1.1.2.2 r.1.2 r.1.1.2)
      eJIB (encE E) := by
    have hp : ComputableInPolyTime
        (fun r : ((((ℕ × ℕ) × (List E × List (List E))) × ℕ) × ℕ) × ℕ => r.1.1.1) eJIB eIn :=
      (ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have hj : ComputableInPolyTime
        (fun r : ((((ℕ × ℕ) × (List E × List (List E))) × ℕ) × ℕ) × ℕ => r.1.1.2) eJIB encUnary :=
      (ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have hi : ComputableInPolyTime
        (fun r : ((((ℕ × ℕ) × (List E × List (List E))) × ℕ) × ℕ) × ℕ => r.1.2) eJIB encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hb : ComputableInPolyTime
        (fun r : ((((ℕ × ℕ) × (List E × List (List E))) × ℕ) × ℕ) × ℕ => r.2) eJIB encUnary :=
      ComputableInPolyTime.snd _ _
    have ha0 := ComputableInPolyTime.listGetDWithInput (hpts0.comp' hp) hj 0
    have hpow := (computableInPolyTime_fieldPow E).comp' (ha0.prod hb)
    have hvij := (computableInPolyTime_matGet E).comp' (((hev.comp' hp).prod hi).prod hj)
    exact (computableInPolyTime_fieldMul E).comp' (hpow.prod hvij)
  have hinner : ComputableInPolyTime
      (fun s : (((ℕ × ℕ) × (List E × List (List E))) × ℕ) × ℕ =>
        (List.range (s.1.1.1.2 + 1)).map fun b =>
          (s.1.1.2.1.getD s.1.2 0) ^ b * matGet s.1.1.2.2 s.2 s.1.2)
      eJI (encVec E) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        (ComputableInPolyTime.unary_add'
          (hB.comp' ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
          (.const 1)))
      hcell
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List E × List (List E))) × ℕ =>
        (List.range q.1.1.1).flatMap fun i =>
          (List.range (q.1.1.2 + 1)).map fun b =>
            (q.1.2.1.getD q.2 0) ^ b * matGet q.1.2.2 i q.2)
      eJ (encVec E) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst _ _)))
      hinner
  have hfull : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List E × List (List E)) =>
        (List.range p.2.1.length).map fun j =>
          (List.range p.1.1).flatMap fun i =>
            (List.range (p.1.2 + 1)).map fun b =>
              (p.2.1.getD j 0) ^ b * matGet p.2.2 i j)
      eIn (encMat E) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list (encE E)).comp' hpts0))
      hrow
  exact computableInPolyTime_of_fun_eq hfull fun _ => rfl

/-- Polynomial-time computability of `agEvalPipeline`. -/
theorem computableInPolyTime_agEvalPipeline :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × (List (List E) × List (List E))) =>
        agEvalPipeline p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encMat E) (encPair (encMat E) (encMat E))))
      (encPair (encMat E) (encMat E)) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair (encMat E) (encPair (encMat E) (encMat E)))
  have hnPts : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × (List (List E) × List (List E))) => p.1.1.1)
      eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hk : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × (List (List E) × List (List E))) => p.1.1.2)
      eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hnGen : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × (List (List E) × List (List E))) => p.1.2)
      eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hgenEval : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × (List (List E) × List (List E))) => p.2.1)
      eIn (encMat E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hB1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × (List (List E) × List (List E))) => p.2.2.1)
      eIn (encMat E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hB2 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × (List (List E) × List (List E))) => p.2.2.2)
      eIn (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hnS := ComputableInPolyTime.unary_sub' hnPts hk
  have hB1Len := (ComputableInPolyTime.length_list (encVec E)).comp' hB1
  have hB2Len := (ComputableInPolyTime.length_list (encVec E)).comp' hB2
  have hB1T := (computableInPolyTime_matTranspose E).comp' ((hB1Len.prod hnGen).prod hB1)
  have hB2T := (computableInPolyTime_matTranspose E).comp' ((hB2Len.prod hnGen).prod hB2)
  have hgenEvalH := ComputableInPolyTime.listTakeWithInput hgenEval hk
  have hgenEvalS := ComputableInPolyTime.listDropWithInput hgenEval hk
  have hMH1 := (computableInPolyTime_matMulList E).comp'
    (((hk.prod hnGen).prod hB1Len).prod (hgenEvalH.prod hB1T))
  have hMS1 := (computableInPolyTime_matMulList E).comp'
    (((hnS.prod hnGen).prod hB1Len).prod (hgenEvalS.prod hB1T))
  have hR1 := (computableInPolyTime_rightInverse E).comp' ((hk.prod hB1Len).prod hMH1)
  have hE1 := (computableInPolyTime_matMulList E).comp'
    (((hnS.prod hB1Len).prod hk).prod (hMS1.prod hR1))
  have hMH2 := (computableInPolyTime_matMulList E).comp'
    (((hk.prod hnGen).prod hB2Len).prod (hgenEvalH.prod hB2T))
  have hMS2 := (computableInPolyTime_matMulList E).comp'
    (((hnS.prod hnGen).prod hB2Len).prod (hgenEvalS.prod hB2T))
  have hW2 := (computableInPolyTime_kernelBasis E).comp' (hB2Len.prod hMH2)
  have hW2Len := (ComputableInPolyTime.length_list (encVec E)).comp' hW2
  have hW2T := (computableInPolyTime_matTranspose E).comp' ((hW2Len.prod hB2Len).prod hW2)
  have hZ2 := (computableInPolyTime_matMulList E).comp'
    (((hnS.prod hB2Len).prod hW2Len).prod (hMS2.prod hW2T))
  exact computableInPolyTime_of_fun_eq (hE1.prod hZ2) fun _ => rfl

/-- Polynomial-time computability of `agFromRoundTwo`. -/
theorem computableInPolyTime_agFromRoundTwo :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) ×
          ((List E × List E) × (List (List E) × List (List E)))) =>
        agFromRoundTwo p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2
          p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair (encPair encUnary encUnary) encUnary))
        (encPair (encPair (encVec E) (encVec E)) (encPair (encMat E) (encMat E))))
      (encPair (encMat E) (encMat E)) := by
  have hA := ComputableInPolyTime.fst
    (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary))
    (encPair (encPair (encVec E) (encVec E)) (encPair (encMat E) (encMat E)))
  have hB_in := ComputableInPolyTime.snd
    (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary))
    (encPair (encPair (encVec E) (encVec E)) (encPair (encMat E) (encMat E)))
  have hA1 := (ComputableInPolyTime.fst _ _).comp' hA
  have hA2 := (ComputableInPolyTime.snd _ _).comp' hA
  have hD := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hA1)
  have hB := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hA1)
  have hd := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hA1)
  have hStot := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hA1)
  have hNser := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hA2)
  have hnPts := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hA2)
  have hk := (ComputableInPolyTime.snd _ _).comp' hA2
  have hpts0 := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hB_in)
  have hs0 := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hB_in)
  have hevMax := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hB_in)
  have hserMax := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hB_in)
  have hnGen := ComputableInPolyTime.unary_mul' hD (ComputableInPolyTime.unary_add' hB (.const 1))
  have hgenSers := (computableInPolyTime_agGenSeriesList E).comp'
    (((hD.prod hB).prod hNser).prod (hs0.prod hserMax))
  have hlMat1 := (computableInPolyTime_agGenLaurentMatrix E).comp'
    (((ComputableInPolyTime.unary_sub' hStot hd).prod hnGen).prod hgenSers)
  have hlMat2 := (computableInPolyTime_agGenLaurentMatrix E).comp'
    (((ComputableInPolyTime.unary_sub' hStot
      (ComputableInPolyTime.unary_mul' (.const 2) hd)).prod hnGen).prod hgenSers)
  have hB1 := (computableInPolyTime_kernelBasis E).comp' (hnGen.prod hlMat1)
  have hB2 := (computableInPolyTime_kernelBasis E).comp' (hnGen.prod hlMat2)
  have hgenEval := (computableInPolyTime_agGenEvalMatrix E).comp'
    ((hD.prod hB).prod (hpts0.prod hevMax))
  have hPipe := (computableInPolyTime_agEvalPipeline E).comp'
    (((hnPts.prod hk).prod hnGen).prod (hgenEval.prod (hB1.prod hB2)))
  exact computableInPolyTime_of_fun_eq hPipe fun _ => rfl

private theorem computableInPolyTime_agFromState :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) ×
          ((List E × List E) × RoundTwoState E)) =>
        agFromRoundTwo p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2
          p.2.1.1 p.2.1.2 p.2.2.2.1 p.2.2.2.2)
      (encPair
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair (encPair encUnary encUnary) encUnary))
        (encPair (encPair (encVec E) (encVec E)) (encRoundTwoState E)))
      (encPair (encMat E) (encMat E)) := by
  let e1 := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair (encPair encUnary encUnary) encUnary)
  let e2 := encPair (encPair (encVec E) (encVec E)) (encRoundTwoState E)
  have h1 := ComputableInPolyTime.fst e1 e2
  have h2 := ComputableInPolyTime.snd e1 e2
  have hps := (ComputableInPolyTime.fst (encPair (encVec E) (encVec E))
    (encRoundTwoState E)).comp' h2
  have hst := (ComputableInPolyTime.snd (encPair (encVec E) (encVec E))
    (encRoundTwoState E)).comp' h2
  have hst2 := (ComputableInPolyTime.snd (encTensor E) (encPair (encMat E) (encMat E))).comp' hst
  have hev := (ComputableInPolyTime.fst (encMat E) (encMat E)).comp' hst2
  have hser := (ComputableInPolyTime.snd (encMat E) (encMat E)).comp' hst2
  exact computableInPolyTime_of_fun_eq
    ((computableInPolyTime_agFromRoundTwo E).comp' (h1.prod (hps.prod (hev.prod hser))))
    fun _ => rfl

private theorem computableInPolyTime_agCore (Q : ℕ) :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          ((List E × List E) × (InitState E × (List (List E) × List (List E))))) =>
        let D := p.1.1.1.1
        let B := p.1.1.1.2
        let d := p.1.1.2.1
        let S_tot := p.1.1.2.2
        let N_ser := p.1.2.1.1
        let nPts := p.1.2.1.2
        let k_msg := p.1.2.2.1
        let L_poly := p.1.2.2.2
        let Rmax := Q * Q * D * D * D
        let stMax := gsRoundTwoLoop D L_poly N_ser (Fintype.card E) nPts Rmax
          p.2.1.1 p.2.1.2 (gsZeroLocusList E Q) (p.2.2.1.1, p.2.2.2)
        agFromRoundTwo D B d S_tot N_ser nPts k_msg p.2.1.1 p.2.1.2 stMax.2.1 stMax.2.2)
      (encPair
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
        (encPair (encPair (encVec E) (encVec E))
          (encPair (encInitState E) (encPair (encMat E) (encMat E)))))
      (encPair (encMat E) (encMat E)) := by
  let eA := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  let eB := encPair (encPair (encVec E) (encVec E))
    (encPair (encInitState E) (encPair (encMat E) (encMat E)))
  have hA := ComputableInPolyTime.fst eA eB
  have hB_in := ComputableInPolyTime.snd eA eB
  have hA1 := (ComputableInPolyTime.fst _ _).comp' hA
  have hA2 := (ComputableInPolyTime.snd _ _).comp' hA
  have hD := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hA1)
  have hNser := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hA2)
  have hnPts := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hA2)
  have hk := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hA2)
  have hLpoly := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hA2)
  have hRmax := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (.const (Q * Q)) hD) hD) hD
  have hps := (ComputableInPolyTime.fst (encPair (encVec E) (encVec E)) _).comp' hB_in
  have hinit := (ComputableInPolyTime.snd (encPair (encVec E) (encVec E)) _).comp' hB_in
  have hInitSt := (ComputableInPolyTime.fst (encInitState E) _).comp' hinit
  have hT0 := (ComputableInPolyTime.fst (encTensor E) (encPair (encMat E) (encMat E))).comp' hInitSt
  have hevser0 := (ComputableInPolyTime.snd (encInitState E) _).comp' hinit
  have hcardE : ComputableInPolyTime (fun _ => Fintype.card E) (encPair eA eB) encUnary := .const _
  have hzero : ComputableInPolyTime (fun _ => gsZeroLocusList E Q) (encPair eA eB) (encVec E) :=
    .const _
  have hstMax := (computableInPolyTime_gsRoundTwoLoop E).comp'
    (((((hD.prod hLpoly).prod (hNser.prod hcardE)).prod
      (hnPts.prod hRmax)).prod hps).prod (hzero.prod (hT0.prod hevser0)))
  have hA_out := hA1.prod (((ComputableInPolyTime.fst _ _).comp' hA2).prod hk)
  exact computableInPolyTime_of_fun_eq
    ((computableInPolyTime_agFromState E).comp' (hA_out.prod (hps.prod hstMax)))
    fun _ => rfl

private theorem computableInPolyTime_buildAGCode_of_params (Q : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × List ℕ =>
        let k_msg := p.1.1
        let m := p.1.2.1
        let D := p.1.2.2
        let shifts := p.2
        let d := 3 * Q * D
        let L_pole := 2 * D * D * D
        let B_pot := Q * Q * Q * Q * D * D + Q * Q * D * D * D
        let L_poly := B_pot + 4
        let B := 2 * D * B_pot + L_pole + 2 * d
        let S_tot := D * B + L_pole
        let N_ser := S_tot + 1
        let M_ser := D + N_ser
        let Rmax := Q * Q * D * D * D
        let pts := gsPointsListCapped E Q m D
        let pts0 := pts.map fun tup => tup.getD 0 0
        let ys := gsInvSeriesList (E := E) M_ser Q m
        let coordSeries := (List.range (m + 1)).map fun i =>
          gsShiftInvSeries N_ser (shifts.getD i 0) (ys.getD (m - i) [])
        let s0 := coordSeries.getD 0 []
        let T0 := (gsBuildInitStateCapped E L_poly Q D m).1
        let ev0 := gsBuildInitEvalCapped L_poly Q D m pts
        let ser0 := gsBuildInitSerCapped N_ser Q m D L_pole coordSeries shifts
        let stMax := gsRoundTwoLoop D L_poly N_ser (Fintype.card E) pts.length Rmax pts0 s0
          (gsZeroLocusList E Q) (T0, (ev0, ser0))
        agFromRoundTwo D B d S_tot N_ser pts.length k_msg pts0 s0 stMax.2.1 stMax.2.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encUnary))
      (encPair (encMat E) (encMat E)) := by
  let eIn := encPair (encPair encUnary (encPair encUnary encUnary)) (encList encUnary)
  have hk : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List ℕ => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hm : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List ℕ => p.1.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have hD : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List ℕ => p.1.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have hsh : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × List ℕ => p.2) eIn (encList encUnary) :=
    ComputableInPolyTime.snd _ _
  have hd := ComputableInPolyTime.unary_mul' (.const (3 * Q)) hD
  have hLpole := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' (.const 2) hD) hD) hD
  have hBpot := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (.const (Q * Q * Q * Q)) hD) hD)
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (.const (Q * Q)) hD) hD) hD)
  have hLpoly := ComputableInPolyTime.unary_add' hBpot (.const 4)
  have hB := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (.const 2) hD) hBpot) hLpole)
    (ComputableInPolyTime.unary_mul' (.const 2) hd)
  have hStot := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hD hB) hLpole
  have hNser := ComputableInPolyTime.unary_add' hStot (.const 1)
  have hMser := ComputableInPolyTime.unary_add' hD hNser
  have hpts := (computableInPolyTime_gsPointsListCapped E Q).comp' (hm.prod hD)
  have hptsLen := (ComputableInPolyTime.length_list (encVec E)).comp' hpts
  have hget0 : ComputableInPolyTime (fun tup : List E => tup.getD 0 0) (encVec E) (encE E) :=
    ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id' (.const 0) 0
  have hpts0 := (ComputableInPolyTime.map hget0).comp' hpts
  have hcs := (computableInPolyTime_gsShiftedCoordSeries_of_shifts E Q).comp'
    ((hNser.prod hMser).prod (hm.prod hsh))
  have hs0 := ComputableInPolyTime.listGetDWithInput hcs (.const 0) []
  have hInitSt := (computableInPolyTime_gsBuildInitStateCapped E Q).comp' ((hLpoly.prod hD).prod hm)
  have hev0 := (computableInPolyTime_gsBuildInitEvalCapped E Q).comp'
    (((hLpoly.prod hD).prod hm).prod hpts)
  have hser0 := (computableInPolyTime_gsBuildInitSerCapped E Q).comp'
    (((hNser.prod hm).prod (hD.prod hLpole)).prod (hcs.prod hsh))
  exact computableInPolyTime_of_fun_eq
    ((computableInPolyTime_agCore E Q).comp'
      ((((hD.prod hB).prod (hd.prod hStot)).prod ((hNser.prod hptsLen).prod (hk.prod hLpoly))).prod
        ((hpts0.prod hs0).prod (hInitSt.prod (hev0.prod hser0)))))
    fun _ => rfl

/-- Polynomial-time computability of the full constructive AG multiplication code builder
`buildAGCode E Q` in unary message length `k_msg`. -/
theorem computableInPolyTime_buildAGCode (Q : ℕ) :
    ComputableInPolyTime (buildAGCode E Q) encUnary (encPair (encMat E) (encMat E)) := by
  have htp : ComputableInPolyTime (fun k => gsTowerParams Q k) encUnary
      (encPair encUnary (encPair encUnary (encList encUnary))) :=
    computableInPolyTime_gsTowerParams Q
  have hm : ComputableInPolyTime (fun k => (gsTowerParams Q k).1) encUnary encUnary :=
    (ComputableInPolyTime.fst _ _).comp' htp
  have hD : ComputableInPolyTime (fun k => (gsTowerParams Q k).2.1) encUnary encUnary :=
    (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.snd _ _).comp' htp)
  have hsh : ComputableInPolyTime (fun k => (gsTowerParams Q k).2.2) encUnary (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.snd _ _).comp' htp)
  have hid : ComputableInPolyTime (fun k : ℕ => k) encUnary encUnary := ComputableInPolyTime.id'
  exact computableInPolyTime_of_fun_eq
    ((computableInPolyTime_buildAGCode_of_params E Q).comp' ((hid.prod (hm.prod hD)).prod hsh))
    fun _ => rfl

end AGCodePolyTime

end PaperLib.Computability
