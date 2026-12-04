module

public import PaperLib.Computability.Complexity.MaxLin.GSInitTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-Time Initial Order Builders for the GS Tower

This module proves `Turing.MultiTapeTM.ComputableInPolyTime` for the one-step initial-order
update `gsInitOrderStep` and for size-guarded builders of the initial multiplication tensor,
splitting-point evaluation matrix, and uniformly shifted Laurent-series matrix of a level-`m`
second Garcia–Stichtenoth tower, together with exact equality theorems showing that the guards
never trigger whenever `Q ^ m ≤ cap`.

## Main definitions

* `PaperLib.Computability.gsBuildInitStateCapped`,
  `PaperLib.Computability.gsBuildInitEvalCapped`,
  `PaperLib.Computability.gsBuildInitSerCapped`: size-guarded initial-order builders.

## Main results

* `PaperLib.Computability.gsBuildInitStateCapped_eq`,
  `PaperLib.Computability.gsBuildInitEvalCapped_eq`,
  `PaperLib.Computability.gsBuildInitSerCapped_eq`.
* `PaperLib.Computability.computableInPolyTime_gsInitOrderStep`,
  `PaperLib.Computability.computableInPolyTime_gsBuildInitStateCapped`,
  `PaperLib.Computability.computableInPolyTime_gsBuildInitEvalCapped`,
  `PaperLib.Computability.computableInPolyTime_gsBuildInitSerCapped`.

## References

* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Turing.MultiTapeTM PaperLib.FieldTheory PaperLib.PowerSeries
open PaperLib.Computability.TruncatedSeries
open scoped BigOperators

namespace PaperLib.Computability

/-- State tuple `(T, (g, h))` threaded through the GS initial-order recurrence. -/
abbrev InitState (E : Type*) :=
  List (List (List (List E))) × (List (List E) × List (List E))

section InitialOrderBuilders

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

/-- Framed encoding of `InitState E`. -/
noncomputable abbrev encInitState :=
  encPair (encTensor E) (encPair (encMat E) (encMat E))

/-- Helper: `gsInitOrderStep` is computable in polynomial time for fixed `Q`. -/
theorem computableInPolyTime_gsInitOrderStep (Q : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        gsInitOrderStep p.1.1 Q p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary (encPair (encVec E) (encVec E))) (encInitState E))
      (encInitState E) := by
  let ePE := encPair (encVec E) (encVec E)
  let eIn := encPair (encPair encUnary ePE) (encInitState E)
  have hL : ComputableInPolyTime (fun p : (ℕ × (List E × List E)) × InitState E => p.1.1)
      eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun p : (ℕ × (List E × List E)) × InitState E => p.1.2.1)
      eIn (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have he : ComputableInPolyTime (fun p : (ℕ × (List E × List E)) × InitState E => p.1.2.2)
      eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have hT : ComputableInPolyTime (fun p : (ℕ × (List E × List E)) × InitState E => p.2.1)
      eIn (encTensor E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hg : ComputableInPolyTime (fun p : (ℕ × (List E × List E)) × InitState E => p.2.2.1)
      eIn (encMat E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hh : ComputableInPolyTime (fun p : (ℕ × (List E × List E)) × InitState E => p.2.2.2)
      eIn (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hD : ComputableInPolyTime (fun p : (ℕ × (List E × List E)) × InitState E => p.2.1.length)
      eIn encUnary :=
    (ComputableInPolyTime.length_list (encList (encMat E))).comp' hT
  have hD' : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E => Q * p.2.1.length) eIn encUnary :=
    ComputableInPolyTime.unary_mul' (.const Q) hD
  have hzero : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E => List.replicate p.1.1 (0 : E))
      eIn (encVec E) :=
    ComputableInPolyTime.replicate hL (.const (0 : E))
  have ha : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E => polyPowTrunc p.1.1 p.1.2.1 (Q - 1))
      eIn (encVec E) :=
    (computableInPolyTime_polyPowTrunc E).comp' ((hL.prod hp).prod (.const (Q - 1)))
  have hnegA : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        polySub p.1.1 (List.replicate p.1.1 (0 : E)) (polyPowTrunc p.1.1 p.1.2.1 (Q - 1)))
      eIn (encVec E) :=
    (computableInPolyTime_polySub E).comp' ((hL.prod hzero).prod ha)
  have hpe : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E => polyMulTrunc p.1.1 p.1.2.1 p.1.2.2)
      eIn (encVec E) :=
    (computableInPolyTime_polyMulTrunc E).comp' ((hL.prod hp).prod he)
  have hgMulT : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        (List.range p.2.1.length).map fun α =>
          (List.range p.2.1.length).map fun β =>
            algMul p.1.1 p.2.1 p.2.2.1 ((p.2.1.getD α []).getD β []))
      eIn (encTensor E) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst _ _))) ?_
    have hp2 : ComputableInPolyTime
        (fun q : (((ℕ × (List E × List E)) × InitState E) × ℕ) × ℕ => q.1.1)
        (encPair (encPair eIn encUnary) encUnary) eIn :=
      (ComputableInPolyTime.fst eIn encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hα : ComputableInPolyTime
        (fun q : (((ℕ × (List E × List E)) × InitState E) × ℕ) × ℕ => q.1.2)
        (encPair (encPair eIn encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd eIn encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hβ : ComputableInPolyTime
        (fun q : (((ℕ × (List E × List E)) × InitState E) × ℕ) × ℕ => q.2)
        (encPair (encPair eIn encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hTαβ := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hT.comp' hp2) hα []) hβ []
    exact (computableInPolyTime_algMul E).comp'
      (((hL.comp' hp2).prod (hT.comp' hp2)).prod ((hg.comp' hp2).prod hTαβ))
  let eCtx := encPair eIn (encPair (encVec E) (encPair (encVec E) (encTensor E)))
  have hctx : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        (p, (polyPowTrunc p.1.1 p.1.2.1 (Q - 1),
          (polySub p.1.1 (List.replicate p.1.1 (0 : E)) (polyPowTrunc p.1.1 p.1.2.1 (Q - 1)),
            (List.range p.2.1.length).map fun α =>
              (List.range p.2.1.length).map fun β =>
                algMul p.1.1 p.2.1 p.2.2.1 ((p.2.1.getD α []).getD β [])))))
      eIn eCtx :=
    ComputableInPolyTime.id'.prod (ha.prod (hnegA.prod hgMulT))
  have hcIn : ComputableInPolyTime
      (fun c : ((ℕ × (List E × List E)) × InitState E) ×
        (List E × (List E × List (List (List (List E))))) => c.1) eCtx eIn :=
    ComputableInPolyTime.fst _ _
  have hcA : ComputableInPolyTime
      (fun c : ((ℕ × (List E × List E)) × InitState E) ×
        (List E × (List E × List (List (List (List E))))) => c.2.1) eCtx (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hcNegA : ComputableInPolyTime
      (fun c : ((ℕ × (List E × List E)) × InitState E) ×
        (List E × (List E × List (List (List (List E))))) => c.2.2.1) eCtx (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hcGM : ComputableInPolyTime
      (fun c : ((ℕ × (List E × List E)) × InitState E) ×
        (List E × (List E × List (List (List (List E))))) => c.2.2.2) eCtx (encTensor E) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hcD' : ComputableInPolyTime
      (fun c : ((ℕ × (List E × List E)) × InitState E) ×
        (List E × (List E × List (List (List (List E))))) => Q * c.1.2.1.length) eCtx encUnary :=
    hD'.comp' hcIn
  have hT'_ctx : ComputableInPolyTime
      (fun c : ((ℕ × (List E × List E)) × InitState E) ×
        (List E × (List E × List (List (List (List E))))) =>
        let D := c.1.2.1.length
        let D' := Q * D
        (List.range D').map fun i =>
          let qi := i / D; let α := i % D
          (List.range D').map fun j =>
            let qj := j / D; let β := j % D
            (List.range D').map fun k =>
              let qk := k / D; let γ := k % D
              if qi + qj < Q then
                if qk = qi + qj then ((c.1.2.1.getD α []).getD β []).getD γ []
                else List.replicate c.1.1.1 0
              else
                let r := qi + qj - Q
                if qk = r + 1 then
                  polyMulTrunc c.1.1.1 c.2.2.1 (((c.1.2.1.getD α []).getD β []).getD γ [])
                else if qk = r then
                  polyMulTrunc c.1.1.1 c.2.1 (((c.2.2.2.getD α []).getD β []).getD γ [])
                else List.replicate c.1.1.1 0)
      eCtx (encTensor E) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hcD') ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hcD'.comp' (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        ((hcD'.comp' (ComputableInPolyTime.fst _ _)).comp' (ComputableInPolyTime.fst _ _))) ?_
    let eIJK := encPair (encPair (encPair eCtx encUnary) encUnary) encUnary
    have hc : ComputableInPolyTime
        (fun q : (((((ℕ × (List E × List E)) × InitState E) ×
          (List E × (List E × List (List (List (List E)))))) × ℕ) × ℕ) × ℕ => q.1.1.1)
        eIJK eCtx :=
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
        (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime
        (fun q : (((((ℕ × (List E × List E)) × InitState E) ×
          (List E × (List E × List (List (List (List E)))))) × ℕ) × ℕ) × ℕ => q.1.1.2)
        eIJK encUnary :=
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
        (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime
        (fun q : (((((ℕ × (List E × List E)) × InitState E) ×
          (List E × (List E × List (List (List (List E)))))) × ℕ) × ℕ) × ℕ => q.1.2)
        eIJK encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hk : ComputableInPolyTime
        (fun q : (((((ℕ × (List E × List E)) × InitState E) ×
          (List E × (List E × List (List (List (List E)))))) × ℕ) × ℕ) × ℕ => q.2)
        eIJK encUnary :=
      ComputableInPolyTime.snd _ _
    have hqL := (hL.comp' hcIn).comp' hc
    have hqD := (hD.comp' hcIn).comp' hc
    have hqZero := (hzero.comp' hcIn).comp' hc
    have hqi := computableInPolyTime_unary_div.comp' (hi.prod hqD)
    have hα := computableInPolyTime_unary_mod.comp' (hi.prod hqD)
    have hqj := computableInPolyTime_unary_div.comp' (hj.prod hqD)
    have hβ := computableInPolyTime_unary_mod.comp' (hj.prod hqD)
    have hqk := computableInPolyTime_unary_div.comp' (hk.prod hqD)
    have hγ := computableInPolyTime_unary_mod.comp' (hk.prod hqD)
    have hqij := ComputableInPolyTime.unary_add' hqi hqj
    have hr := ComputableInPolyTime.unary_sub' hqij (.const Q)
    have hTentry := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput ((hT.comp' hcIn).comp' hc) hα []) hβ []) hγ []
    have hGMentry := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput (hcGM.comp' hc) hα []) hβ []) hγ []
    exact ComputableInPolyTime.ite_decide
      (computableInPolyTime_unary_lt.comp' (hqij.prod (.const Q)))
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hqk hqij) hTentry hqZero)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hqk (ComputableInPolyTime.unary_add' hr (.const 1)))
        ((computableInPolyTime_polyMulTrunc E).comp' ((hqL.prod (hcNegA.comp' hc)).prod hTentry))
        (ComputableInPolyTime.ite_decide
          (ComputableInPolyTime.decide_eq' hqk hr)
          ((computableInPolyTime_polyMulTrunc E).comp' ((hqL.prod (hcA.comp' hc)).prod hGMentry))
          hqZero))
  have hT' : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        (gsInitOrderStep p.1.1 Q p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2).1) eIn (encTensor E) :=
    computableInPolyTime_of_fun_eq (hT'_ctx.comp' hctx) fun _ => by rw [gsInitOrderStep_fst]
  have hg' : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        (gsInitOrderStep p.1.1 Q p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2).2.1) eIn (encMat E) := by
    have hbody : ComputableInPolyTime
        (fun q : ((ℕ × (List E × List E)) × InitState E) × ℕ =>
          if q.2 / q.1.2.1.length = 1 ∧ q.2 % q.1.2.1.length = 0 then
            polyMulTrunc q.1.1.1 q.1.1.2.1 q.1.1.2.2
          else if q.2 / q.1.2.1.length = 2 then
            polySub q.1.1.1 (List.replicate q.1.1.1 0) (q.1.2.2.2.getD (q.2 % q.1.2.1.length) [])
          else List.replicate q.1.1.1 0) (encPair eIn encUnary) (encVec E) := by
      have hp1 : ComputableInPolyTime (fun q : ((ℕ × (List E × List E)) × InitState E) × ℕ => q.1)
          (encPair eIn encUnary) eIn := ComputableInPolyTime.fst _ _
      have hk : ComputableInPolyTime (fun q : ((ℕ × (List E × List E)) × InitState E) × ℕ => q.2)
          (encPair eIn encUnary) encUnary := ComputableInPolyTime.snd _ _
      have hqk := computableInPolyTime_unary_div.comp' (hk.prod (hD.comp' hp1))
      have hγ := computableInPolyTime_unary_mod.comp' (hk.prod (hD.comp' hp1))
      have hcond1 : ComputableInPolyTime
          (fun q : ((ℕ × (List E × List E)) × InitState E) × ℕ =>
            decide (q.2 / q.1.2.1.length = 1 ∧ q.2 % q.1.2.1.length = 0))
          (encPair eIn encUnary) encBool := by
        convert ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.decide_eq' hqk (.const 1))
          (ComputableInPolyTime.decide_eq' hγ (.const 0)) using 1
      have hsub := computableInPolyTime_comp3 (computableInPolyTime_polySub E)
        (hL.comp' hp1) (hzero.comp' hp1)
        (ComputableInPolyTime.listGetDWithInput (hh.comp' hp1) hγ [])
      exact ComputableInPolyTime.ite_decide hcond1 (hpe.comp' hp1)
        (ComputableInPolyTime.ite_decide
          (ComputableInPolyTime.decide_eq' hqk (.const 2)) hsub (hzero.comp' hp1))
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun p k =>
        if k / p.2.1.length = 1 ∧ k % p.2.1.length = 0 then polyMulTrunc p.1.1 p.1.2.1 p.1.2.2
        else if k / p.2.1.length = 2 then
          polySub p.1.1 (List.replicate p.1.1 0) (p.2.2.2.getD (k % p.2.1.length) [])
        else List.replicate p.1.1 0)
      (ComputableInPolyTime.range.comp' hD') hbody
    convert hmap using 1
    funext ⟨⟨L, p, e⟩, T, g, h⟩
    rfl
  have hw : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        let D := p.2.1.length
        let a := polyPowTrunc p.1.1 p.1.2.1 (Q - 1)
        (List.range (Q * D)).map fun k =>
          let qk := k / D; let γ := k % D
          if qk = Q - 1 then p.2.2.2.getD γ []
          else if qk = 0 then polyMulTrunc p.1.1 a (p.2.2.2.getD γ [])
          else List.replicate p.1.1 0)
      eIn (encMat E) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD') ?_
    have hp1 : ComputableInPolyTime (fun q : ((ℕ × (List E × List E)) × InitState E) × ℕ => q.1)
        (encPair eIn encUnary) eIn := ComputableInPolyTime.fst _ _
    have hk : ComputableInPolyTime (fun q : ((ℕ × (List E × List E)) × InitState E) × ℕ => q.2)
        (encPair eIn encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hqk := computableInPolyTime_unary_div.comp' (hk.prod (hD.comp' hp1))
    have hγ := computableInPolyTime_unary_mod.comp' (hk.prod (hD.comp' hp1))
    have hhγ := ComputableInPolyTime.listGetDWithInput (hh.comp' hp1) hγ []
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hqk (.const (Q - 1))) hhγ
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hqk (.const 0))
        ((computableInPolyTime_polyMulTrunc E).comp'
          (((hL.comp' hp1).prod (ha.comp' hp1)).prod hhγ))
        (hzero.comp' hp1))
  have hcoeffW : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        polyPowTrunc p.1.1 (polyMulTrunc p.1.1 (polyPowTrunc p.1.1 p.1.2.1 (Q - 1)) p.1.2.2)
          (Q - 1)) eIn (encVec E) :=
    (computableInPolyTime_polyPowTrunc E).comp'
      ((hL.prod ((computableInPolyTime_polyMulTrunc E).comp' ((hL.prod ha).prod he))).prod
        (.const (Q - 1)))
  have hwPowQ : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        algPowPos p.1.1
          (gsInitOrderStep p.1.1 Q p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2).1
          (let D := p.2.1.length
           let a := polyPowTrunc p.1.1 p.1.2.1 (Q - 1)
           (List.range (Q * D)).map fun k =>
             let qk := k / D; let γ := k % D
             if qk = Q - 1 then p.2.2.2.getD γ []
             else if qk = 0 then polyMulTrunc p.1.1 a (p.2.2.2.getD γ [])
             else List.replicate p.1.1 0) Q) eIn (encMat E) :=
    (computableInPolyTime_algPowPos E).comp' (((hL.prod hT').prod hw).prod (.const Q))
  let eH := encPair (encPair encUnary encUnary) (encPair (encVec E) (encPair (encMat E) (encMat E)))
  have hh'_build : ComputableInPolyTime
      (fun c : (ℕ × ℕ) × (List E × (List (List E) × List (List E))) =>
        (List.range c.1.2).map fun k =>
          polyAdd c.1.1 (polyMulTrunc c.1.1 c.2.1 (c.2.2.1.getD k [])) (c.2.2.2.getD k []))
      eH (encMat E) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        ((ComputableInPolyTime.snd encUnary encUnary).comp' (ComputableInPolyTime.fst _ _))) ?_
    have hc1 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List E × (List (List E) × List (List E)))) × ℕ => q.1)
        (encPair eH encUnary) eH := ComputableInPolyTime.fst _ _
    have hk : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List E × (List (List E) × List (List E)))) × ℕ => q.2)
        (encPair eH encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hcL : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List E × (List (List E) × List (List E)))) × ℕ => q.1.1.1)
        (encPair eH encUnary) encUnary :=
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).comp' hc1
    have hcCW : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List E × (List (List E) × List (List E)))) × ℕ => q.1.2.1)
        (encPair eH encUnary) (encVec E) :=
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)).comp' hc1
    have hcW : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List E × (List (List E) × List (List E)))) × ℕ => q.1.2.2.1)
        (encPair eH encUnary) (encMat E) :=
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))).comp' hc1
    have hcWP : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List E × (List (List E) × List (List E)))) × ℕ => q.1.2.2.2)
        (encPair eH encUnary) (encMat E) :=
      ((ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))).comp' hc1
    exact (computableInPolyTime_polyAdd E).comp'
      ((hcL.prod ((computableInPolyTime_polyMulTrunc E).comp'
        ((hcL.prod hcCW).prod (ComputableInPolyTime.listGetDWithInput hcW hk [])))).prod
        (ComputableInPolyTime.listGetDWithInput hcWP hk []))
  have hh' : ComputableInPolyTime
      (fun p : (ℕ × (List E × List E)) × InitState E =>
        (gsInitOrderStep p.1.1 Q p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2).2.2) eIn (encMat E) :=
    computableInPolyTime_of_fun_eq
      (hh'_build.comp' ((hL.prod hD').prod (hcoeffW.prod (hw.prod hwPowQ))))
      fun _ => by rw [gsInitOrderStep_snd_snd]
  exact computableInPolyTime_of_fun_eq (hT'.prod (hg'.prod hh')) fun _ => rfl

end InitialOrderBuilders

/-- Size-guarded initial-order state builder agreeing with `gsBuildInitState E L Q m` whenever
`1 ≤ Q` and `Q ^ m ≤ cap`. -/
@[expose]
def gsBuildInitStateCapped (E : Type*) [Ring E] (L Q cap m : ℕ) :
    List (List (List (List E))) × List (List E) × List (List E) :=
  let denoms := gsDenomList E L Q m
  let initSt : List (List (List (List E))) × List (List E) × List (List E) :=
    ([[[psOne L]]], [polyMonomial E L Q], [polyAdd L (polyMonomial E L (Q - 1)) (psOne L)])
  let step : ℕ × (List (List (List (List E))) × List (List E) × List (List E)) →
      ℕ × (List (List (List (List E))) × List (List E) × List (List E)) := fun st =>
    let k := st.1
    let cur := st.2
    let pe := denoms.getD k ([], [])
    let nxt := if Q * cur.1.length ≤ cap then
      gsInitOrderStep L Q pe.1 pe.2 cur.1 cur.2.1 cur.2.2 else cur
    (k + 1, nxt)
  (step^[m] (0, initSt)).2

/-- `gsBuildInitStateCapped` equals `gsBuildInitState` whenever `1 ≤ Q` and `Q ^ m ≤ cap`. -/
theorem gsBuildInitStateCapped_eq {E : Type*} [Ring E] {L Q cap m : ℕ}
    (hQ : 1 ≤ Q) (hcap : Q ^ m ≤ cap) :
    gsBuildInitStateCapped E L Q cap m = gsBuildInitState E L Q m := by
  let denoms := gsDenomList E L Q m
  let initSt : InitState E :=
    ([[[psOne L]]], [polyMonomial E L Q], [polyAdd L (polyMonomial E L (Q - 1)) (psOne L)])
  let step : ℕ × InitState E → ℕ × InitState E := fun st =>
    let k := st.1; let cur := st.2; let pe := denoms.getD k ([], [])
    let nxt := if Q * cur.1.length ≤ cap then
      gsInitOrderStep L Q pe.1 pe.2 cur.1 cur.2.1 cur.2.2 else cur
    (k + 1, nxt)
  have hinv : ∀ k : ℕ, k ≤ m → step^[k] (0, initSt) = (k, gsBuildInitState E L Q k) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      dsimp only [step, denoms]
      have hle : Q * (gsBuildInitState E L Q k).1.length ≤ cap := by
        rw [length_gsBuildInitState_fst, ← pow_succ']
        exact (Nat.pow_le_pow_right hQ hk).trans hcap
      rw [ite_eq_left hle, getD_gsDenomList_of_le L Q (by omega : k ≤ m)]
      rfl
  exact congrArg Prod.snd (hinv m le_rfl)

private def gsBuildInitStateStep {E : Type*} [Ring E] (Q : ℕ)
    (par : (ℕ × ℕ) × List (List E × List E)) (st : ℕ × InitState E) : ℕ × InitState E :=
  let pe := par.2.getD st.1 ([], [])
  let nxt := if Q * st.2.1.length ≤ par.1.2 then
    gsInitOrderStep par.1.1 Q pe.1 pe.2 st.2.1 st.2.2.1 st.2.2.2 else st.2
  (st.1 + 1, nxt)

section InitialOrderBuilders

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

private theorem computableInPolyTime_gsBuildInitStateStep (Q : ℕ) :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) =>
        gsBuildInitStateStep Q q.1 q.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair (encVec E) (encVec E))))
        (encPair encUnary (encInitState E)))
      (encPair encUnary (encInitState E)) := by
  let ePE := encPair (encVec E) (encVec E)
  let ePar := encPair (encPair encUnary encUnary) (encList ePE)
  let eSt := encPair encUnary (encInitState E)
  let eQ := encPair ePar eSt
  have hqL : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) => q.1.1.1) eQ encUnary :=
    ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
      (ComputableInPolyTime.fst ePar eSt)
  have hqCap : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) => q.1.1.2) eQ encUnary :=
    ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
      (ComputableInPolyTime.fst ePar eSt)
  have hqDen : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) => q.1.2) eQ (encList ePE) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst ePar eSt)
  have hqk : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) => q.2.1) eQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd ePar eSt)
  have hqCur : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) => q.2.2)
      eQ (encInitState E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd ePar eSt)
  have hqLen : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) => q.2.2.1.length)
      eQ encUnary :=
    (ComputableInPolyTime.length_list (encList (encMat E))).comp'
      ((ComputableInPolyTime.fst _ _).comp' hqCur)
  have hpe : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) => q.1.2.getD q.2.1 ([], []))
      eQ ePE :=
    ComputableInPolyTime.listGetDWithInput hqDen hqk ([], [])
  have hupd : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List E × List E)) × (ℕ × InitState E) =>
        let pe := q.1.2.getD q.2.1 ([], [])
        gsInitOrderStep q.1.1.1 Q pe.1 pe.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      eQ (encInitState E) :=
    computableInPolyTime_comp3
      (f := fun L (pe : List E × List E) (cur : InitState E) =>
        gsInitOrderStep L Q pe.1 pe.2 cur.1 cur.2.1 cur.2.2)
      (computableInPolyTime_gsInitOrderStep E Q) hqL hpe hqCur
  have hnxt := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_le.comp'
      ((ComputableInPolyTime.unary_mul' (.const Q) hqLen).prod hqCap))
    hupd hqCur
  convert (ComputableInPolyTime.unary_add' hqk (.const 1)).prod hnxt using 1
  funext ⟨⟨⟨L, cap⟩, den⟩, k, cur⟩
  rfl

/-- Polynomial-time computability of `gsBuildInitStateCapped` in unary `((L, cap), m)`. -/
theorem computableInPolyTime_gsBuildInitStateCapped (Q : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => gsBuildInitStateCapped E p.1.1 Q p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encInitState E) := by
  let eIn := encPair (encPair encUnary encUnary) encUnary
  let ePE := encPair (encVec E) (encVec E)
  let eSt := encPair encUnary (encInitState E)
  let ePar := encPair (encPair encUnary encUnary) (encList ePE)
  have hL : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hpar : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => ((p.1.1, p.1.2), gsDenomList E p.1.1 Q p.2)) eIn ePar :=
    (ComputableInPolyTime.fst _ _).prod ((computableInPolyTime_gsDenomList E Q).comp' (hL.prod hm))
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        (0, ([[[psOne (E := E) p.1.1]]], [polyMonomial E p.1.1 Q],
          [polyAdd p.1.1 (polyMonomial E p.1.1 (Q - 1)) (psOne p.1.1)]))) eIn eSt := by
    have h1 := (computableInPolyTime_psOne E).comp' hL
    have hT0 := (ComputableInPolyTime.cons (encList (encMat E))).comp'
      (((ComputableInPolyTime.cons (encMat E)).comp'
        (((ComputableInPolyTime.cons (encVec E)).comp' (h1.prod (.const []))).prod
          (.const []))).prod (.const []))
    have hg0 := (ComputableInPolyTime.cons (encVec E)).comp'
      (((computableInPolyTime_polyMonomial E).comp' (hL.prod (.const Q))).prod (.const []))
    have hh0 := (ComputableInPolyTime.cons (encVec E)).comp'
      (((computableInPolyTime_polyAdd E).comp'
        ((hL.prod ((computableInPolyTime_polyMonomial E).comp' (hL.prod (.const (Q - 1))))).prod
          h1)).prod (.const []))
    exact (ComputableInPolyTime.const 0).prod (hT0.prod (hg0.prod hh0))
  let Dbd (p : (ℕ × ℕ) × ℕ) : ℕ := p.1.2 + 1
  let Tbd (p : (ℕ × ℕ) × ℕ) : ℕ :=
    Dbd p * (2 * (Dbd p * (2 * (Dbd p *
      (2 * (p.1.1 * (2 * Fintype.card E + 1)) + 1)) + 1)) + 1)
  let Mbd (p : (ℕ × ℕ) × ℕ) : ℕ :=
    Dbd p * (2 * (p.1.1 * (2 * Fintype.card E + 1)) + 1)
  let sizeFn (p : (ℕ × ℕ) × ℕ) : ℕ :=
    2 * p.2 + 1 + (2 * Tbd p + 1 + (2 * Mbd p + 1 + Mbd p))
  have hDbd_pb : PolyBounded (fun p => (eIn p).length) Dbd := hcap.polyBounded.add (.const 1)
  have hL_enc : PolyBounded (fun p => (eIn p).length)
      (fun p => 2 * (p.1.1 * (2 * Fintype.card E + 1)) + 1) :=
    ((PolyBounded.const 2).mul (hL.polyBounded.mul (.const _))).add (.const 1)
  have hMbd_pb : PolyBounded (fun p => (eIn p).length) Mbd := hDbd_pb.mul hL_enc
  have hTbd_pb : PolyBounded (fun p => (eIn p).length) Tbd :=
    hDbd_pb.mul (((PolyBounded.const 2).mul
      (hDbd_pb.mul (((PolyBounded.const 2).mul (hDbd_pb.mul hL_enc)).add (.const 1)))).add
      (.const 1))
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    (((PolyBounded.const 2).mul hm.polyBounded).add (.const 1)).add
      ((((PolyBounded.const 2).mul hTbd_pb).add (.const 1)).add
        ((((PolyBounded.const 2).mul hMbd_pb).add (.const 1)).add hMbd_pb))
  have hshape_step : ∀ (L cap : ℕ) (pe : List E × List E) (cur : InitState E),
      Q * cur.1.length ≤ cap →
      (∀ a ∈ cur.1, ∀ b ∈ a, ∀ r ∈ b, r.length ≤ L) →
      let out := gsInitOrderStep L Q pe.1 pe.2 cur.1 cur.2.1 cur.2.2
      out.1.length ≤ cap + 1 ∧
      (∀ a ∈ out.1, a.length ≤ cap + 1 ∧ ∀ b ∈ a, b.length ≤ cap + 1 ∧
        ∀ r ∈ b, r.length ≤ L) ∧
      out.2.1.length ≤ cap + 1 ∧ (∀ r ∈ out.2.1, r.length ≤ L) ∧
      out.2.2.length ≤ cap + 1 ∧ (∀ r ∈ out.2.2, r.length ≤ L) := by
    intro L cap pe cur hle hcur_L
    have hget_L : ∀ α β γ : ℕ, (((cur.1.getD α []).getD β []).getD γ []).length ≤ L := by
      have hmem : ∀ {X : Type} (l : List X) (d : X) {i : ℕ}, i < l.length → l.getD i d ∈ l :=
        fun {_} l d {i} hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have hdef : ∀ {X : Type} (l : List X) (d : X) {i : ℕ}, ¬i < l.length → l.getD i d = d :=
        fun {_} l d {i} hi => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      intro α β γ
      by_cases hα : α < cur.1.length
      · by_cases hβ : β < (cur.1.getD α []).length
        · by_cases hγ : γ < ((cur.1.getD α []).getD β []).length
          · exact hcur_L _ (hmem _ _ hα) _ (hmem _ _ hβ) _ (hmem _ _ hγ)
          · rw [hdef ((cur.1.getD α []).getD β []) [] hγ]; simp
        · rw [hdef (cur.1.getD α []) [] hβ]; simp
      · rw [hdef cur.1 [] hα]; simp
    refine ⟨by rw [length_gsInitOrderStep_fst]; omega, fun a ha => ?_,
      by rw [length_gsInitOrderStep_snd_fst]; omega, fun r hr => ?_,
      by rw [length_gsInitOrderStep_snd_snd]; omega, fun r hr => ?_⟩
    · rw [gsInitOrderStep_fst] at ha; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      refine ⟨by simp; omega, fun b hb => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      refine ⟨by simp; omega, fun r hr => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      split_ifs <;> first | exact hget_L _ _ _ | exact (length_polyMulTrunc L _ _).le | simp
    · rw [gsInitOrderStep_snd_fst] at hr; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      split_ifs <;>
        first | exact (length_polyMulTrunc L _ _).le | exact (length_polySub L _ _).le | simp
    · rw [gsInitOrderStep_snd_snd] at hr; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      exact (length_polyAdd L _ _).le
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := gsBuildInitStateStep (E := E) Q) hpar hm hinit
    (computableInPolyTime_gsBuildInitStateStep E Q)
    (fun p t st => st.1 = t ∧
      st.2.1.length ≤ p.1.2 + 1 ∧
      (∀ a ∈ st.2.1, a.length ≤ p.1.2 + 1 ∧ ∀ b ∈ a, b.length ≤ p.1.2 + 1 ∧
        ∀ r ∈ b, r.length ≤ p.1.1) ∧
      st.2.2.1.length ≤ p.1.2 + 1 ∧ (∀ r ∈ st.2.2.1, r.length ≤ p.1.1) ∧
      st.2.2.2.length ≤ p.1.2 + 1 ∧ (∀ r ∈ st.2.2.2, r.length ≤ p.1.1))
    (fun p => ⟨rfl, by simp, fun a ha => by
      simp only [List.mem_singleton] at ha; rw [ha]
      refine ⟨by simp, fun b hb => by
        simp only [List.mem_singleton] at hb; rw [hb]
        refine ⟨by simp, fun r hr => by
          simp only [List.mem_singleton] at hr; rw [hr]; exact (length_psOne p.1.1).le⟩⟩,
      by simp, fun r hr => by
        simp only [List.mem_singleton] at hr; rw [hr]; exact (length_polyMonomial E p.1.1 Q).le,
      by simp, fun r hr => by
        simp only [List.mem_singleton] at hr; rw [hr]; exact (length_polyAdd p.1.1 _ _).le⟩)
    (fun p t st _ ⟨h1, hT0, hT1, hg0, hg1, hh0, hh1⟩ => by
      dsimp only [gsBuildInitStateStep]
      refine ⟨by omega, ?_⟩
      split_ifs with hle
      · exact hshape_step p.1.1 p.1.2 _ st.2 hle (fun a ha b hb r hr => ((hT1 a ha).2 b hb).2 r hr)
      · exact ⟨hT0, hT1, hg0, hg1, hh0, hh1⟩)
    (size := sizeFn) hsize
    (fun p t st ht ⟨h1, hT0, hT1, hg0, hg1, hh0, hh1⟩ => by
      have hT_enc := length_encTensor_le E hT0 hT1
      have hg_enc : (encMat E st.2.2.1).length ≤ Mbd p :=
        (length_encMat_le E hg1).trans (Nat.mul_le_mul_right _ hg0)
      have hh_enc : (encMat E st.2.2.2).length ≤ Mbd p :=
        (length_encMat_le E hh1).trans (Nat.mul_le_mul_right _ hh0)
      simp only [eSt, encInitState, length_encPair, encUnary_apply, List.length_replicate, sizeFn,
        Tbd, Mbd, Dbd] at hT_enc hg_enc hh_enc ⊢
      omega)).1
  convert (ComputableInPolyTime.snd encUnary (encInitState E)).comp' hit using 1
  funext ⟨⟨L, cap⟩, m⟩
  rfl

end InitialOrderBuilders

/-- Size-guarded initial evaluation matrix builder agreeing with `gsBuildInitEval L Q m pts`
whenever `1 ≤ Q` and `Q ^ m ≤ cap`. -/
@[expose]
def gsBuildInitEvalCapped {E : Type*} [Semiring E] (L Q cap m : ℕ) (pts : List (List E)) :
    List (List E) :=
  let denoms := gsDenomList E L Q m
  let step : ℕ × List (List E) → ℕ × List (List E) := fun st =>
    let k := st.1
    let curEval := st.2
    let pk := (denoms.getD k ([], [])).1
    let uVals : List E := pts.map fun tup => polyEval (tup.getD 0 0) pk * tup.getD (k + 1) 0
    let nextEval := (List.range Q).flatMap fun q =>
      curEval.map fun row =>
        (List.range pts.length).map fun idx => (uVals.getD idx 0) ^ q * row.getD idx 0
    (k + 1, if Q * curEval.length ≤ cap then nextEval else curEval)
  (step^[m] (0, [List.replicate pts.length 1])).2

private theorem sum_map_const_nat (l : List ℕ) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp [Nat.add_mul, add_comm]

/-- `gsBuildInitEvalCapped` equals `gsBuildInitEval` whenever `1 ≤ Q` and `Q ^ m ≤ cap`. -/
theorem gsBuildInitEvalCapped_eq {E : Type*} [Semiring E] {L Q cap m : ℕ}
    (hQ : 1 ≤ Q) (hcap : Q ^ m ≤ cap) (pts : List (List E)) :
    gsBuildInitEvalCapped L Q cap m pts = gsBuildInitEval L Q m pts := by
  let denoms := gsDenomList E L Q m
  let stepU : ℕ × List (List E) → ℕ × List (List E) := fun st =>
    let k := st.1; let curEval := st.2; let pk := (denoms.getD k ([], [])).1
    let uVals : List E := pts.map fun tup => polyEval (tup.getD 0 0) pk * tup.getD (k + 1) 0
    let nextEval := (List.range Q).flatMap fun q =>
      curEval.map fun row =>
        (List.range pts.length).map fun idx => (uVals.getD idx 0) ^ q * row.getD idx 0
    (k + 1, nextEval)
  let stepC : ℕ × List (List E) → ℕ × List (List E) := fun st =>
    let k := st.1; let curEval := st.2; let pk := (denoms.getD k ([], [])).1
    let uVals : List E := pts.map fun tup => polyEval (tup.getD 0 0) pk * tup.getD (k + 1) 0
    let nextEval := (List.range Q).flatMap fun q =>
      curEval.map fun row =>
        (List.range pts.length).map fun idx => (uVals.getD idx 0) ^ q * row.getD idx 0
    (k + 1, if Q * curEval.length ≤ cap then nextEval else curEval)
  have hinv : ∀ k : ℕ, k ≤ m →
      stepC^[k] (0, [List.replicate pts.length 1]) =
        stepU^[k] (0, [List.replicate pts.length 1]) ∧
      (stepU^[k] (0, [List.replicate pts.length 1])).2.length = Q ^ k := by
    intro k; induction k with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨heq, hlen⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
      have hle : Q * (stepU^[k] (0, [List.replicate pts.length 1])).2.length ≤ cap := by
        rw [hlen, ← pow_succ']
        exact (Nat.pow_le_pow_right hQ hk).trans hcap
      have hflat :
          (stepU (stepU^[k] (0, [List.replicate pts.length 1]))).2.length = Q ^ (k + 1) := by
        dsimp only [stepU]
        rw [List.length_flatMap]
        simp only [List.length_map]
        rw [sum_map_const_nat, List.length_range, hlen, pow_succ']
      refine ⟨?_, hflat⟩
      dsimp only [stepC, stepU]
      rw [ite_eq_left hle]
  exact congrArg Prod.snd (hinv m le_rfl).1

private def gsBuildInitEvalStep {E : Type*} [Semiring E] (Q : ℕ)
    (par : (ℕ × List (List E)) × List (List E × List E))
    (st : ℕ × List (List E)) : ℕ × List (List E) :=
  let k := st.1; let curEval := st.2; let pk := (par.2.getD k ([], [])).1
  let uVals : List E := par.1.2.map fun tup => polyEval (tup.getD 0 0) pk * tup.getD (k + 1) 0
  let nextEval := (List.range Q).flatMap fun q =>
    curEval.map fun row =>
      (List.range par.1.2.length).map fun idx => (uVals.getD idx 0) ^ q * row.getD idx 0
  (k + 1, if Q * curEval.length ≤ par.1.1 then nextEval else curEval)

section InitialOrderBuilders

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

private theorem computableInPolyTime_gsBuildInitEvalStep (Q : ℕ) :
    ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) =>
        gsBuildInitEvalStep Q q.1 q.2)
      (encPair (encPair (encPair encUnary (encMat E)) (encList (encPair (encVec E) (encVec E))))
        (encPair encUnary (encMat E)))
      (encPair encUnary (encMat E)) := by
  let ePE := encPair (encVec E) (encVec E)
  let ePar := encPair (encPair encUnary (encMat E)) (encList ePE)
  let eSt := encPair encUnary (encMat E)
  let eQ := encPair ePar eSt
  have hqCap : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) => q.1.1.1)
      eQ encUnary :=
    ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
      (ComputableInPolyTime.fst ePar eSt)
  have hqPts : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) => q.1.1.2)
      eQ (encMat E) :=
    ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
      (ComputableInPolyTime.fst ePar eSt)
  have hqDen : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) => q.1.2)
      eQ (encList ePE) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst ePar eSt)
  have hqk : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) => q.2.1)
      eQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd ePar eSt)
  have hqCur : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) => q.2.2)
      eQ (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd ePar eSt)
  have hqPk : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) =>
        (q.1.2.getD q.2.1 ([], [])).1) eQ (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.listGetDWithInput hqDen hqk ([], []))
  have huVals : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) =>
        q.1.1.2.map fun tup => polyEval (tup.getD 0 0) (q.1.2.getD q.2.1 ([], [])).1 *
          tup.getD (q.2.1 + 1) 0) eQ (encVec E) := by
    refine ComputableInPolyTime.mapWithInput hqPts ?_
    have htup := ComputableInPolyTime.snd eQ (encVec E)
    have hq1 := ComputableInPolyTime.fst eQ (encVec E)
    have h0 := ComputableInPolyTime.listGetDWithInput htup (.const 0) 0
    have hk1 := ComputableInPolyTime.listGetDWithInput htup
      (ComputableInPolyTime.unary_add' (hqk.comp' hq1) (.const 1)) 0
    exact (computableInPolyTime_fieldMul E).comp'
      (((computableInPolyTime_polyEval E).comp' (h0.prod (hqPk.comp' hq1))).prod hk1)
  let eCtx := encPair (encPair encUnary (encMat E)) (encVec E)
  have hqPtsLen : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) =>
        q.1.1.2.length) eQ encUnary :=
    (ComputableInPolyTime.length_list (encVec E)).comp' hqPts
  have hctx : ComputableInPolyTime
      (fun q : ((ℕ × List (List E)) × List (List E × List E)) × (ℕ × List (List E)) =>
        ((q.1.1.2.length, q.2.2),
          q.1.1.2.map fun tup => polyEval (tup.getD 0 0) (q.1.2.getD q.2.1 ([], [])).1 *
            tup.getD (q.2.1 + 1) 0)) eQ eCtx :=
    (hqPtsLen.prod hqCur).prod huVals
  have hnext_ctx : ComputableInPolyTime
      (fun c : (ℕ × List (List E)) × List E =>
        (List.range Q).flatMap fun q =>
          c.1.2.map fun row =>
            (List.range c.1.1).map fun idx => (c.2.getD idx 0) ^ q * row.getD idx 0)
      eCtx (encMat E) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (.const (encOut := encList encUnary) (List.range Q)) ?_
    refine ComputableInPolyTime.mapWithInput
      (((ComputableInPolyTime.snd encUnary (encMat E)).comp'
        (ComputableInPolyTime.fst (encPair encUnary (encMat E)) (encVec E))).comp'
          (ComputableInPolyTime.fst eCtx encUnary)) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        ((((ComputableInPolyTime.fst encUnary (encMat E)).comp'
          (ComputableInPolyTime.fst (encPair encUnary (encMat E)) (encVec E))).comp'
          (ComputableInPolyTime.fst eCtx encUnary)).comp'
          (ComputableInPolyTime.fst (encPair eCtx encUnary) (encVec E)))) ?_
    let eR := encPair (encPair (encPair eCtx encUnary) (encVec E)) encUnary
    have hc : ComputableInPolyTime
        (fun r : ((((ℕ × List (List E)) × List E) × ℕ) × List E) × ℕ => r.1.1.1) eR eCtx :=
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
        (ComputableInPolyTime.fst _ _)
    have hq : ComputableInPolyTime
        (fun r : ((((ℕ × List (List E)) × List E) × ℕ) × List E) × ℕ => r.1.1.2) eR encUnary :=
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
        (ComputableInPolyTime.fst _ _)
    have hrow : ComputableInPolyTime
        (fun r : ((((ℕ × List (List E)) × List E) × ℕ) × List E) × ℕ => r.1.2) eR (encVec E) :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hidx : ComputableInPolyTime
        (fun r : ((((ℕ × List (List E)) × List E) × ℕ) × List E) × ℕ => r.2) eR encUnary :=
      ComputableInPolyTime.snd _ _
    have hu := ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp' hc) hidx 0
    have hr := ComputableInPolyTime.listGetDWithInput hrow hidx 0
    exact (computableInPolyTime_fieldMul E).comp'
      (((computableInPolyTime_fieldPow E).comp' (hu.prod hq)).prod hr)
  have hguard := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_le.comp'
      ((ComputableInPolyTime.unary_mul' (.const Q)
        ((ComputableInPolyTime.length_list (encVec E)).comp' hqCur)).prod hqCap))
    (hnext_ctx.comp' hctx) hqCur
  exact computableInPolyTime_of_fun_eq
    ((ComputableInPolyTime.unary_add' hqk (.const 1)).prod hguard)
    fun _ => by simp only [gsBuildInitEvalStep]

/-- Polynomial-time computability of `gsBuildInitEvalCapped` in unary `(((L, cap), m), pts)`. -/
theorem computableInPolyTime_gsBuildInitEvalCapped (Q : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (List E) =>
        gsBuildInitEvalCapped p.1.1.1 Q p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encMat E)) (encMat E) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encMat E)
  let ePE := encPair (encVec E) (encVec E)
  let ePar := encPair (encPair encUnary (encMat E)) (encList ePE)
  let eSt := encPair encUnary (encMat E)
  have hL : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List E) => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hcap : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List E) => p.1.1.2)
      eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List E) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hpts : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × List (List E) => p.2) eIn (encMat E) :=
    ComputableInPolyTime.snd _ _
  have hpar : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (List E) =>
        ((p.1.1.2, p.2), gsDenomList E p.1.1.1 Q p.1.2)) eIn ePar :=
    (hcap.prod hpts).prod ((computableInPolyTime_gsDenomList E Q).comp' (hL.prod hm))
  have hptsLen := (ComputableInPolyTime.length_list (encVec E)).comp' hpts
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List (List E) => (0, [List.replicate p.2.length (1 : E)]))
      eIn eSt :=
    (ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.cons (encVec E)).comp'
        ((ComputableInPolyTime.replicate hptsLen (.const 1)).prod (.const [])))
  let sizeFn (p : ((ℕ × ℕ) × ℕ) × List (List E)) : ℕ :=
    2 * p.1.2 + 1 +
      (p.1.1.2 + 1) * (2 * (p.2.length * (2 * Fintype.card E + 1)) + 1)
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    (((PolyBounded.const 2).mul hm.polyBounded).add (.const 1)).add
      ((hcap.polyBounded.add (.const 1)).mul
        (((PolyBounded.const 2).mul (hptsLen.polyBounded.mul (.const _))).add (.const 1)))
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := gsBuildInitEvalStep (E := E) Q) hpar hm hinit
    (computableInPolyTime_gsBuildInitEvalStep E Q)
    (fun p t st => st.1 = t ∧ st.2.length ≤ p.1.1.2 + 1 ∧
      ∀ r ∈ st.2, r.length = p.2.length)
    (fun _ => ⟨rfl, by simp, fun r hr => by
      simp only [List.mem_singleton] at hr; rw [hr]; exact List.length_replicate⟩)
    (fun p t st _ ⟨h1, h2, h3⟩ => by
      dsimp only [gsBuildInitEvalStep]
      refine ⟨by omega, ?_, ?_⟩
      · split_ifs with hle
        · rw [List.length_flatMap]
          simp only [List.length_map]
          rw [sum_map_const_nat, List.length_range]
          omega
        · exact h2
      · intro r hr
        split_ifs at hr with hle
        · simp only [List.mem_flatMap, List.mem_map] at hr
          obtain ⟨_, _, _, _, rfl⟩ := hr
          simp
        · exact h3 r hr)
    (size := sizeFn) hsize
    (fun p t st ht ⟨h1, h2, h3⟩ => by
      have hmat := length_encMat_le E (W := p.2.length) (fun r hr => (h3 r hr).le)
      have hmul : st.2.length * (2 * (p.2.length * (2 * Fintype.card E + 1)) + 1) ≤
          (p.1.1.2 + 1) * (2 * (p.2.length * (2 * Fintype.card E + 1)) + 1) :=
        Nat.mul_le_mul_right _ h2
      simp only [eSt, length_encPair, encUnary_apply, List.length_replicate, sizeFn]
      omega)).1
  convert (ComputableInPolyTime.snd encUnary (encMat E)).comp' hit using 1
  funext ⟨⟨⟨L, cap⟩, m⟩, pts⟩
  rfl

end InitialOrderBuilders

/-- Size-guarded denominator series step capping tracked shift integers at `sCap`. -/
@[expose]
def gsDenomSerStepCapped {E : Type*} [Semiring E] (N Q sCap : ℕ)
    (st : (List E × ℕ) × (List E × ℕ)) : (List E × ℕ) × (List E × ℕ) :=
  let res := gsDenomSerStep N Q st
  ((res.1.1, min res.1.2 sCap), (res.2.1, min res.2.2 sCap))

@[simp]
theorem length_gsDenomSerStepCapped_fst {E : Type*} [Semiring E] (N Q sCap : ℕ)
    (st : (List E × ℕ) × (List E × ℕ)) :
    (gsDenomSerStepCapped N Q sCap st).1.1.length = N := by
  rw [gsDenomSerStepCapped, gsDenomSerStep_eq]; exact length_polyMulTrunc N _ _

@[simp]
theorem length_gsDenomSerStepCapped_snd {E : Type*} [Semiring E] (N Q sCap : ℕ)
    (st : (List E × ℕ) × (List E × ℕ)) :
    (gsDenomSerStepCapped N Q sCap st).2.1.length = N := by
  rw [gsDenomSerStepCapped, gsDenomSerStep_eq]; exact length_polyPowTrunc N _ _

/-- Size-guarded initial shifted Laurent-series builder agreeing with `gsBuildInitSer` whenever
`4 ≤ Q`, `D = Q ^ m`, and `shifts.getD i 0 = Q ^ (m - i)`. -/
@[expose]
def gsBuildInitSerCapped {E : Type*} [Semiring E] (N Q m D L_pole : ℕ)
    (coordSeries : List (List E)) (shifts : List ℕ) : List (List E) :=
  let sCap := Q * Q * D * D * D + L_pole + 1
  let s0 := coordSeries.getD 0 []
  let p0Ser := polyAdd N (polyPowTrunc N s0 (Q - 1)) (polyMonomial E N ((Q - 1) * D))
  let e0Ser := polyPowTrunc N s0 Q
  let initDen : (List E × ℕ) × (List E × ℕ) :=
    ((p0Ser, min ((Q - 1) * D) sCap), (e0Ser, min (Q * D) sCap))
  let step : (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) →
      (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) := fun st =>
    let k := st.1.1
    let den := st.1.2
    let cur := st.2
    let pS := den.1.1; let sp := den.1.2
    let xNextS := coordSeries.getD (k + 1) []
    let sxNext := shifts.getD (k + 1) 0
    let uS := polyMulTrunc N pS xNextS
    let su := min (sp + sxNext) sCap
    let next := (List.range Q).flatMap fun q =>
      let uPow := polyPowTrunc N uS q
      cur.map fun pair => (polyMulTrunc N uPow pair.1, min (q * su + pair.2) sCap)
    ((k + 1, gsDenomSerStepCapped N Q sCap den), if Q * cur.length ≤ D then next else cur)
  let raw := (step^[m] ((0, initDen), [(psOne N, 0)])).2
  raw.map fun pair => psShiftRight N (L_pole - pair.2) pair.1

/-- `gsBuildInitSerCapped` agrees identically with `gsBuildInitSer` on valid GS tower parameters. -/
theorem gsBuildInitSerCapped_eq {E : Type*} [Semiring E] {N Q m L_pole : ℕ}
    (hQ : 4 ≤ Q) (coordSeries : List (List E)) {shifts : List ℕ}
    (hshifts : ∀ i : Fin (m + 1), shifts.getD i.val 0 = Q ^ (m - i.val)) :
    gsBuildInitSerCapped N Q m (Q ^ m) L_pole coordSeries shifts =
      gsBuildInitSer N Q m (Q ^ m) L_pole coordSeries shifts := by
  let D := Q ^ m
  let sCap := Q * Q * D * D * D + L_pole + 1
  have hQ_pos : 1 ≤ Q := by omega
  have hD_pos : 1 ≤ D := Nat.one_le_pow m Q hQ_pos
  have hD2_ge : D ≤ D * D := Nat.le_mul_self D
  have hD3_ge : D ≤ D * D * D := hD2_ge.trans (Nat.le_mul_of_pos_right _ hD_pos)
  have hQ2_ge : Q ≤ Q * Q := Nat.le_mul_self Q
  have hQD_le_cap : Q * D ≤ Q * Q * D * D * D := by
    calc Q * D ≤ (Q * Q) * D := Nat.mul_le_mul_right D hQ2_ge
      _ ≤ (Q * Q) * (D * D * D) := Nat.mul_le_mul_left (Q * Q) hD3_ge
      _ = Q * Q * D * D * D := by ring
  have hD3_eq : Q * Q * D * D * D = D * Q ^ (2 * m + 2) := by
    dsimp only [D]
    rw [pow_add, mul_comm 2 m, pow_mul]
    ring
  let s0 := coordSeries.getD 0 []
  let p0Ser := polyAdd N (polyPowTrunc N s0 (Q - 1)) (polyMonomial E N ((Q - 1) * D))
  let e0Ser := polyPowTrunc N s0 Q
  let initU : (List E × ℕ) × (List E × ℕ) := ((p0Ser, (Q - 1) * D), (e0Ser, Q * D))
  let initC : (List E × ℕ) × (List E × ℕ) :=
    ((p0Ser, min ((Q - 1) * D) sCap), (e0Ser, min (Q * D) sCap))
  have hinit_eq : initC = initU := by
    have h1 : (Q - 1) * D ≤ sCap :=
      (Nat.mul_le_mul_right D (Nat.sub_le Q 1)).trans (hQD_le_cap.trans (by omega))
    have h2 : Q * D ≤ sCap := hQD_le_cap.trans (by omega)
    simp [initC, initU, Nat.min_eq_left h1, Nat.min_eq_left h2]
  let stepU : (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) →
      (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) := fun st =>
    let k := st.1.1; let den := st.1.2; let cur := st.2
    let uS := polyMulTrunc N den.1.1 (coordSeries.getD (k + 1) [])
    let su := den.1.2 + shifts.getD (k + 1) 0
    let next := (List.range Q).flatMap fun q =>
      let uPow := polyPowTrunc N uS q
      cur.map fun pair => (polyMulTrunc N uPow pair.1, q * su + pair.2)
    ((k + 1, gsDenomSerStep N Q den), next)
  let stepC : (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) →
      (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) := fun st =>
    let k := st.1.1; let den := st.1.2; let cur := st.2
    let uS := polyMulTrunc N den.1.1 (coordSeries.getD (k + 1) [])
    let su := min (den.1.2 + shifts.getD (k + 1) 0) sCap
    let next := (List.range Q).flatMap fun q =>
      let uPow := polyPowTrunc N uS q
      cur.map fun pair => (polyMulTrunc N uPow pair.1, min (q * su + pair.2) sCap)
    ((k + 1, gsDenomSerStepCapped N Q sCap den), if Q * cur.length ≤ D then next else cur)
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (Q - 1) * Q ^ (2 * j + 1) ≤ Q ^ (2 * n) := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_add, pow_one]
      have h1 : 1 + (Q - 1) * Q ≤ Q ^ 2 := by zify [hQ_pos]; nlinarith
      calc ∑ j ∈ Finset.range n, (Q - 1) * Q ^ (2 * j + 1) + (Q - 1) * (Q ^ (2 * n) * Q)
          ≤ Q ^ (2 * n) + (Q - 1) * (Q ^ (2 * n) * Q) := Nat.add_le_add_right ihn _
        _ = Q ^ (2 * n) * (1 + (Q - 1) * Q) := by ring
        _ ≤ Q ^ (2 * n) * Q ^ 2 := Nat.mul_le_mul_left _ h1
  have hm_le : ∀ k : ℕ, k * (Q - 1) ≤ Q ^ (2 * k) := by
    intro k; induction k with
    | zero => simp
    | succ n ihn =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      have h1 : 1 ≤ Q ^ (2 * n) := Nat.one_le_pow _ _ hQ_pos
      have hQ2 : Q - 1 + 1 ≤ Q ^ 2 := by zify [hQ_pos]; nlinarith
      calc (n + 1) * (Q - 1) = n * (Q - 1) + (Q - 1) := by ring
        _ ≤ Q ^ (2 * n) + (Q - 1) := Nat.add_le_add_right ihn _
        _ ≤ Q ^ (2 * n) * Q ^ 2 := by nlinarith
  have hinv : ∀ n : ℕ, n ≤ m →
      stepC^[n] ((0, initC), [(psOne N, 0)]) = stepU^[n] ((0, initU), [(psOne N, 0)]) ∧
      let st := stepU^[n] ((0, initU), [(psOne N, 0)])
      st.1.1 = n ∧ st.1.2.1.2 ≤ D * Q ^ (2 * n + 1) ∧ st.1.2.2.2 ≤ D * Q ^ (2 * n + 2) ∧
        st.2.length = Q ^ n ∧
        ∀ pair ∈ st.2, pair.2 ≤ ∑ j ∈ Finset.range n, (Q - 1) * (D * Q ^ (2 * j + 1) + D) := by
    intro n; induction n with
    | zero =>
      intro _
      refine ⟨by simp [hinit_eq], rfl, ?_, ?_, rfl, fun pair hpair => ?_⟩
      · change (Q - 1) * D ≤ D * Q ^ 1
        rw [pow_one, mul_comm]; exact Nat.mul_le_mul_left D (Nat.sub_le Q 1)
      · change Q * D ≤ D * Q ^ 2
        rw [sq, mul_comm]; exact Nat.mul_le_mul_left D hQ2_ge
      · simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hpair
        rw [hpair]; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      obtain ⟨heq, hk_eq, hsp_le, hse_le, hlen_cur, hpair_le⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
      set st := stepU^[n] ((0, initU), [(psOne N, 0)])
      set den := st.1.2
      set cur := st.2
      have hsp1 : 2 * den.1.2 + den.2.2 ≤ D * Q ^ (2 * (n + 1) + 1) := by
        have hpow : Q ^ (2 * n + 2) = Q * Q ^ (2 * n + 1) := by rw [pow_succ']
        have hpow2 : Q ^ (2 * (n + 1) + 1) = Q * Q * Q ^ (2 * n + 1) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; ring
        have hQ2 : Q + 2 ≤ Q * Q := by nlinarith
        calc 2 * den.1.2 + den.2.2
            ≤ 2 * (D * Q ^ (2 * n + 1)) + D * Q ^ (2 * n + 2) := by omega
          _ = D * ((Q + 2) * Q ^ (2 * n + 1)) := by rw [hpow]; ring
          _ ≤ D * (Q * Q * Q ^ (2 * n + 1)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ hQ2)
          _ = D * Q ^ (2 * (n + 1) + 1) := by rw [hpow2]
      have hse1 : Q * ((Q - 1) * den.1.2 + den.2.2) ≤ D * Q ^ (2 * (n + 1) + 2) := by
        have hpow : Q ^ (2 * n + 2) = Q * Q ^ (2 * n + 1) := by rw [pow_succ']
        have hpow2 : Q ^ (2 * (n + 1) + 2) = Q * Q * Q ^ (2 * n + 2) := by
          rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add]; ring
        have h2Q : 2 * Q - 1 ≤ Q * Q := by
          have : 2 * Q ≤ Q * Q := by nlinarith
          omega
        have hinner : (Q - 1) * (D * Q ^ (2 * n + 1)) + D * Q ^ (2 * n + 2) ≤
            D * ((2 * Q - 1) * Q ^ (2 * n + 1)) := by
          rw [hpow]; have h12Q : 1 ≤ 2 * Q := by omega
          zify [hQ_pos, h12Q]; ring_nf; exact le_rfl
        calc Q * ((Q - 1) * den.1.2 + den.2.2)
            ≤ Q * ((Q - 1) * (D * Q ^ (2 * n + 1)) + D * Q ^ (2 * n + 2)) :=
              Nat.mul_le_mul_left Q (Nat.add_le_add (Nat.mul_le_mul_left _ hsp_le) hse_le)
          _ ≤ Q * (D * ((2 * Q - 1) * Q ^ (2 * n + 1))) := Nat.mul_le_mul_left Q hinner
          _ = D * ((2 * Q - 1) * Q ^ (2 * n + 2)) := by rw [hpow]; ring
          _ ≤ D * (Q * Q * Q ^ (2 * n + 2)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ h2Q)
          _ = D * Q ^ (2 * (n + 1) + 2) := by rw [hpow2]
      have hsp1_cap : 2 * den.1.2 + den.2.2 ≤ sCap := by
        have hpow_le : Q ^ (2 * (n + 1) + 1) ≤ Q ^ (2 * m + 2) :=
          Nat.pow_le_pow_right hQ_pos (by omega)
        have hle := hsp1.trans (Nat.mul_le_mul_left D hpow_le)
        rw [← hD3_eq] at hle; omega
      have hse1_cap : Q * ((Q - 1) * den.1.2 + den.2.2) ≤ sCap := by
        have hpow_le : Q ^ (2 * (n + 1) + 2) ≤ Q ^ (2 * m + 2) :=
          Nat.pow_le_pow_right hQ_pos (by omega)
        have hle := hse1.trans (Nat.mul_le_mul_left D hpow_le)
        rw [← hD3_eq] at hle; omega
      have hsh_n1 : shifts.getD (n + 1) 0 = Q ^ (m - (n + 1)) := hshifts ⟨n + 1, by omega⟩
      have hsu_le : den.1.2 + shifts.getD (n + 1) 0 ≤ D * Q ^ (2 * n + 1) + D := by
        rw [hsh_n1]
        exact Nat.add_le_add hsp_le (Nat.pow_le_pow_right hQ_pos (Nat.sub_le _ _))
      have h2D3_le_Q2D3 : 2 * (D * D * D) ≤ Q * Q * D * D * D := by
        have h2leQ2 : 2 ≤ Q * Q := by nlinarith
        calc 2 * (D * D * D) ≤ (Q * Q) * (D * D * D) := Nat.mul_le_mul_right _ h2leQ2
          _ = Q * Q * D * D * D := by ring
      have hsu_cap : den.1.2 + shifts.getD (n + 1) 0 ≤ sCap := by
        have hpow_le : Q ^ (2 * n + 1) ≤ Q ^ (2 * m) := Nat.pow_le_pow_right hQ_pos (by omega)
        have h2m : D * Q ^ (2 * m) = D * D * D := by
          dsimp only [D]; rw [mul_comm 2 m, pow_mul]; ring
        have h1 : D * Q ^ (2 * n + 1) ≤ D * D * D :=
          (Nat.mul_le_mul_left D hpow_le).trans_eq h2m
        have h2 : D * Q ^ (2 * n + 1) + D ≤ 2 * (D * D * D) := by omega
        exact hsu_le.trans (h2.trans (h2D3_le_Q2D3.trans (by omega)))
      have hsum_le_cap :
          ∑ j ∈ Finset.range (n + 1), (Q - 1) * (D * Q ^ (2 * j + 1) + D) ≤ sCap := by
        have hsum_m : ∑ j ∈ Finset.range (n + 1), (Q - 1) * (D * Q ^ (2 * j + 1) + D) ≤
            2 * (D * D * D) := by
          have hsub : ∑ j ∈ Finset.range (n + 1), (Q - 1) * (D * Q ^ (2 * j + 1) + D) ≤
              ∑ j ∈ Finset.range m, (Q - 1) * (D * Q ^ (2 * j + 1) + D) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hn)
          calc _ ≤ D * (∑ j ∈ Finset.range m, (Q - 1) * Q ^ (2 * j + 1)) + D * (m * (Q - 1)) := by
                refine hsub.trans_eq ?_
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun j _ => by ring
                · simp [Finset.sum_const, smul_eq_mul]; ring
            _ ≤ D * Q ^ (2 * m) + D * Q ^ (2 * m) :=
                Nat.add_le_add (Nat.mul_le_mul_left D (hgeom m)) (Nat.mul_le_mul_left D (hm_le m))
            _ = 2 * (D * D * D) := by
                have : Q ^ (2 * m) = D ^ 2 := by dsimp only [D]; rw [mul_comm, pow_mul]
                rw [this]; ring
        exact hsum_m.trans (h2D3_le_Q2D3.trans (by omega))
      have hcur_le : Q * cur.length ≤ D := by
        rw [hlen_cur, ← pow_succ']
        exact Nat.pow_le_pow_right hQ_pos hn
      have hstep_eq : stepC st = stepU st := by
        dsimp only [stepC, stepU]
        rw [hk_eq, ite_eq_left hcur_le, Nat.min_eq_left hsu_cap]
        have hden_eq : gsDenomSerStepCapped N Q sCap den = gsDenomSerStep N Q den := by
          simp only [gsDenomSerStepCapped, gsDenomSerStep_eq, Nat.min_eq_left hsp1_cap,
            Nat.min_eq_left hse1_cap]
        rw [hden_eq]
        congr 1
        refine List.flatMap_congr fun q hq => ?_
        have hq_le : q ≤ Q - 1 := by have := List.mem_range.mp hq; omega
        refine List.map_congr_left fun pair hpair => ?_
        have hpair_bd : q * (den.1.2 + shifts.getD (n + 1) 0) + pair.2 ≤ sCap := by
          have h1 : q * (den.1.2 + shifts.getD (n + 1) 0) + pair.2 ≤
              ∑ j ∈ Finset.range (n + 1), (Q - 1) * (D * Q ^ (2 * j + 1) + D) := by
            rw [Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range n, _)]
            exact Nat.add_le_add (Nat.mul_le_mul hq_le hsu_le) (hpair_le pair hpair)
          exact h1.trans hsum_le_cap
        rw [Nat.min_eq_left hpair_bd]
      have hlen_next : (stepU st).2.length = Q ^ (n + 1) := by
        dsimp only [stepU]
        rw [List.length_flatMap]
        simp only [List.length_map]
        rw [sum_map_const_nat, List.length_range]
        change Q * cur.length = Q ^ (n + 1)
        rw [hlen_cur, pow_succ']
      refine ⟨hstep_eq, by simp [stepU, hk_eq], hsp1, hse1, hlen_next, fun pair hpair => ?_⟩
      simp only [stepU, List.mem_flatMap, List.mem_map, List.mem_range] at hpair
      obtain ⟨q, hq, prev, hprev, rfl⟩ := hpair
      rw [hk_eq, Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range n, _)]
      exact Nat.add_le_add (Nat.mul_le_mul (by omega) hsu_le) (hpair_le prev hprev)
  change ((stepC^[m] ((0, initC), [(psOne N, 0)])).2).map
    (fun pair => psShiftRight N (L_pole - pair.2) pair.1) =
    ((stepU^[m] ((0, initU), [(psOne N, 0)])).2).map
      (fun pair => psShiftRight N (L_pole - pair.2) pair.1)
  rw [(hinv m le_rfl).1]

private def gsBuildInitSerStep {E : Type*} [Semiring E] (Q : ℕ)
    (p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ))
    (st : (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) :
    (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) :=
  let N := p.1.1.1; let D := p.1.2.1; let L_pole := p.1.2.2
  let sCap := Q * Q * D * D * D + L_pole + 1
  let k := st.1.1; let den := st.1.2; let cur := st.2
  let uS := polyMulTrunc N den.1.1 (p.2.1.getD (k + 1) [])
  let su := min (den.1.2 + p.2.2.getD (k + 1) 0) sCap
  let next := (List.range Q).flatMap fun q =>
    let uPow := polyPowTrunc N uS q
    cur.map fun pair => (polyMulTrunc N uPow pair.1, min (q * su + pair.2) sCap)
  ((k + 1, gsDenomSerStepCapped N Q sCap den), if Q * cur.length ≤ D then next else cur)

section InitialOrderBuilders

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

private theorem computableInPolyTime_gsDenomSerStepCapped (Q : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((List E × ℕ) × (List E × ℕ)) =>
        gsDenomSerStepCapped q.1.1 Q q.1.2 q.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair (encVec E) encUnary) (encPair (encVec E) encUnary)))
      (encPair (encPair (encVec E) encUnary) (encPair (encVec E) encUnary)) := by
  let eSP := encPair (encVec E) encUnary
  let eDen := encPair eSP eSP
  let eQ := encPair (encPair encUnary encUnary) eDen
  have hqN : ComputableInPolyTime (fun q : (ℕ × ℕ) × ((List E × ℕ) × (List E × ℕ)) => q.1.1)
      eQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hqC : ComputableInPolyTime (fun q : (ℕ × ℕ) × ((List E × ℕ) × (List E × ℕ)) => q.1.2)
      eQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hpS : ComputableInPolyTime (fun q : (ℕ × ℕ) × ((List E × ℕ) × (List E × ℕ)) => q.2.1.1)
      eQ (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _))
  have hsp : ComputableInPolyTime (fun q : (ℕ × ℕ) × ((List E × ℕ) × (List E × ℕ)) => q.2.1.2)
      eQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _))
  have heS : ComputableInPolyTime (fun q : (ℕ × ℕ) × ((List E × ℕ) × (List E × ℕ)) => q.2.2.1)
      eQ (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hse : ComputableInPolyTime (fun q : (ℕ × ℕ) × ((List E × ℕ) × (List E × ℕ)) => q.2.2.2)
      eQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hpNext := (computableInPolyTime_polyMulTrunc E).comp'
    ((hqN.prod ((computableInPolyTime_polyMulTrunc E).comp' ((hqN.prod hpS).prod hpS))).prod heS)
  have hspNext := ComputableInPolyTime.unary_min.comp'
    ((ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) hsp) hse).prod hqC)
  have heBase := (computableInPolyTime_polyMulTrunc E).comp'
    ((hqN.prod ((computableInPolyTime_polyPowTrunc E).comp'
      ((hqN.prod hpS).prod (.const (Q - 1))))).prod heS)
  have heNext := (computableInPolyTime_polyPowTrunc E).comp' ((hqN.prod heBase).prod (.const Q))
  have hseNext := ComputableInPolyTime.unary_min.comp'
    ((ComputableInPolyTime.unary_mul' (.const Q)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const (Q - 1)) hsp) hse)).prod hqC)
  exact computableInPolyTime_of_fun_eq ((hpNext.prod hspNext).prod (heNext.prod hseNext))
    fun _ => by simp only [gsDenomSerStepCapped, gsDenomSerStep_eq]

private theorem computableInPolyTime_gsBuildInitSerStep (Q : ℕ) :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
          ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) =>
        gsBuildInitSerStep Q q.1 q.2)
      (encPair
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair (encMat E) (encList encUnary)))
        (encPair (encPair encUnary (encPair (encPair (encVec E) encUnary)
          (encPair (encVec E) encUnary))) (encList (encPair (encVec E) encUnary))))
      (encPair (encPair encUnary (encPair (encPair (encVec E) encUnary)
        (encPair (encVec E) encUnary))) (encList (encPair (encVec E) encUnary))) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair (encMat E) (encList encUnary))
  let eSP := encPair (encVec E) encUnary
  let eDen := encPair eSP eSP
  let eSt := encPair (encPair encUnary eDen) (encList eSP)
  let eQ := encPair eIn eSt
  have hqN : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.1.1.1.1) eQ encUnary :=
    ((ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp'
      (ComputableInPolyTime.fst _ _))).comp' (ComputableInPolyTime.fst eIn eSt)
  have hqD : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.1.1.2.1) eQ encUnary :=
    ((ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.snd _ _).comp'
      (ComputableInPolyTime.fst _ _))).comp' (ComputableInPolyTime.fst eIn eSt)
  have hqLpole : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.1.1.2.2) eQ encUnary :=
    ((ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.snd _ _).comp'
      (ComputableInPolyTime.fst _ _))).comp' (ComputableInPolyTime.fst eIn eSt)
  have hqCS : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.1.2.1) eQ (encMat E) :=
    ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)).comp'
      (ComputableInPolyTime.fst eIn eSt)
  have hqSh : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.1.2.2)
      eQ (encList encUnary) :=
    ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)).comp'
      (ComputableInPolyTime.fst eIn eSt)
  have hqk : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.2.1.1) eQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd eIn eSt))
  have hqDen : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.2.1.2) eQ eDen :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd eIn eSt))
  have hqCur : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.2.2) eQ (encList eSP) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd eIn eSt)
  have hqCap : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) =>
        Q * Q * q.1.1.2.1 * q.1.1.2.1 * q.1.1.2.1 + q.1.1.2.2 + 1) eQ encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_mul' (.const (Q * Q)) hqD) hqD) hqD)
        hqLpole)
      (.const 1)
  have hk1 := ComputableInPolyTime.unary_add' hqk (.const 1)
  have hxNext := ComputableInPolyTime.listGetDWithInput hqCS hk1 []
  have hsxNext := ComputableInPolyTime.listGetDWithInput hqSh hk1 0
  have hpS : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.2.1.2.1.1)
      eQ (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hqDen)
  have hsp : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) => q.2.1.2.1.2)
      eQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hqDen)
  have huS := (computableInPolyTime_polyMulTrunc E).comp' ((hqN.prod hpS).prod hxNext)
  have hsu := ComputableInPolyTime.unary_min.comp'
    ((ComputableInPolyTime.unary_add' hsp hsxNext).prod hqCap)
  let eNC := encPair (encPair encUnary encUnary) (encPair eSP (encList eSP))
  have hnc : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ)) ×
        ((ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ)) =>
        ((q.1.1.1.1, Q * Q * q.1.1.2.1 * q.1.1.2.1 * q.1.1.2.1 + q.1.1.2.2 + 1),
          ((polyMulTrunc q.1.1.1.1 q.2.1.2.1.1 (q.1.2.1.getD (q.2.1.1 + 1) []),
            min (q.2.1.2.1.2 + q.1.2.2.getD (q.2.1.1 + 1) 0)
              (Q * Q * q.1.1.2.1 * q.1.1.2.1 * q.1.1.2.1 + q.1.1.2.2 + 1)), q.2.2)))
      eQ eNC :=
    (hqN.prod hqCap).prod ((huS.prod hsu).prod hqCur)
  have hnext_nc : ComputableInPolyTime
      (fun c : (ℕ × ℕ) × ((List E × ℕ) × List (List E × ℕ)) =>
        (List.range Q).flatMap fun q =>
          let uPow := polyPowTrunc c.1.1 c.2.1.1 q
          c.2.2.map fun pair => (polyMulTrunc c.1.1 uPow pair.1, min (q * c.2.1.2 + pair.2) c.1.2))
      eNC (encList eSP) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (.const (encOut := encList encUnary) (List.range Q)) ?_
    refine ComputableInPolyTime.mapWithInput
      (((ComputableInPolyTime.snd eSP (encList eSP)).comp'
        (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair eSP (encList eSP)))).comp'
        (ComputableInPolyTime.fst eNC encUnary)) ?_
    let eR := encPair (encPair eNC encUnary) eSP
    have hc : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ((List E × ℕ) × List (List E × ℕ))) × ℕ) × (List E × ℕ) => r.1.1)
        eR eNC :=
      (ComputableInPolyTime.fst eNC encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hq : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ((List E × ℕ) × List (List E × ℕ))) × ℕ) × (List E × ℕ) => r.1.2)
        eR encUnary :=
      (ComputableInPolyTime.snd eNC encUnary).comp' (ComputableInPolyTime.fst _ _)
    have hpair : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ((List E × ℕ) × List (List E × ℕ))) × ℕ) × (List E × ℕ) => r.2)
        eR eSP :=
      ComputableInPolyTime.snd _ _
    have hcN : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ((List E × ℕ) × List (List E × ℕ))) × ℕ) × (List E × ℕ) => r.1.1.1.1)
        eR encUnary :=
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).comp' hc
    have hcCap : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ((List E × ℕ) × List (List E × ℕ))) × ℕ) × (List E × ℕ) => r.1.1.1.2)
        eR encUnary :=
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).comp' hc
    have hcUS : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ((List E × ℕ) × List (List E × ℕ))) × ℕ) × (List E × ℕ) =>
          r.1.1.2.1.1) eR (encVec E) :=
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _))).comp' hc
    have hcSu : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × ((List E × ℕ) × List (List E × ℕ))) × ℕ) × (List E × ℕ) =>
          r.1.1.2.1.2) eR encUnary :=
      ((ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _))).comp' hc
    have huPow := (computableInPolyTime_polyPowTrunc E).comp' ((hcN.prod hcUS).prod hq)
    have hmul := (computableInPolyTime_polyMulTrunc E).comp'
      ((hcN.prod huPow).prod ((ComputableInPolyTime.fst _ _).comp' hpair))
    have hshNew := ComputableInPolyTime.unary_min.comp'
      ((ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hq hcSu)
        ((ComputableInPolyTime.snd _ _).comp' hpair)).prod hcCap)
    exact hmul.prod hshNew
  have hguard := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_le.comp'
      ((ComputableInPolyTime.unary_mul' (.const Q)
        ((ComputableInPolyTime.length_list eSP).comp' hqCur)).prod hqD))
    (hnext_nc.comp' hnc) hqCur
  exact computableInPolyTime_of_fun_eq
    ((hk1.prod ((computableInPolyTime_gsDenomSerStepCapped E Q).comp'
      ((hqN.prod hqCap).prod hqDen))).prod hguard)
    fun _ => by simp only [gsBuildInitSerStep]

/-- Polynomial-time computability of `gsBuildInitSerCapped` in unary parameters. -/
theorem computableInPolyTime_gsBuildInitSerCapped (Q : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ) =>
        gsBuildInitSerCapped p.1.1.1 Q p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair (encMat E) (encList encUnary))) (encMat E) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair (encMat E) (encList encUnary))
  let eSP := encPair (encVec E) encUnary
  let eDen := encPair eSP eSP
  let eSt := encPair (encPair encUnary eDen) (encList eSP)
  have hN := (ComputableInPolyTime.fst encUnary encUnary).comp'
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encUnary encUnary)).comp'
      (ComputableInPolyTime.fst _ (encPair (encMat E) (encList encUnary))))
  have hm := (ComputableInPolyTime.snd encUnary encUnary).comp'
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encUnary encUnary)).comp'
      (ComputableInPolyTime.fst _ (encPair (encMat E) (encList encUnary))))
  have hD := (ComputableInPolyTime.fst encUnary encUnary).comp'
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp'
      (ComputableInPolyTime.fst _ (encPair (encMat E) (encList encUnary))))
  have hLpole := (ComputableInPolyTime.snd encUnary encUnary).comp'
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp'
      (ComputableInPolyTime.fst _ (encPair (encMat E) (encList encUnary))))
  have hcs := (ComputableInPolyTime.fst (encMat E) (encList encUnary)).comp'
    (ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) _)
  have hsCap : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ) =>
        Q * Q * p.1.2.1 * p.1.2.1 * p.1.2.1 + p.1.2.2 + 1) eIn encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (.const (Q * Q)) hD) hD) hD) hLpole) (.const 1)
  have hs0 := ComputableInPolyTime.listGetDWithInput hcs (.const 0) []
  have hp0Pow := computableInPolyTime_comp3 (computableInPolyTime_polyPowTrunc E)
    hN hs0 (.const (Q - 1))
  have hp0Mon := computableInPolyTime_comp2 (computableInPolyTime_polyMonomial E)
    hN (ComputableInPolyTime.unary_mul' (.const (Q - 1)) hD)
  have hp0Ser := computableInPolyTime_comp3 (computableInPolyTime_polyAdd E) hN hp0Pow hp0Mon
  have he0Ser := computableInPolyTime_comp3 (computableInPolyTime_polyPowTrunc E)
    hN hs0 (.const Q)
  have hmin1 := computableInPolyTime_comp2 ComputableInPolyTime.unary_min
    (ComputableInPolyTime.unary_mul' (.const (Q - 1)) hD) hsCap
  have hmin2 := computableInPolyTime_comp2 ComputableInPolyTime.unary_min
    (ComputableInPolyTime.unary_mul' (.const Q) hD) hsCap
  have hinitDen := (hp0Ser.prod hmin1).prod (he0Ser.prod hmin2)
  have hinit := ((ComputableInPolyTime.const (encOut := encUnary) 0).prod hinitDen).prod
    ((ComputableInPolyTime.cons eSP).comp'
      ((((computableInPolyTime_psOne E).comp' hN).prod (.const (encOut := encUnary) 0)).prod
        (.const (encOut := encList eSP) [])))
  let sCapFn := fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List E) × List ℕ) =>
    Q * Q * p.1.2.1 * p.1.2.1 * p.1.2.1 + p.1.2.2 + 1
  let spBd := fun p => 2 * (p.1.1.1 * (2 * Fintype.card E + 1)) + 1 + sCapFn p
  let denBd := fun p => 2 * spBd p + 1 + spBd p
  let sizeFn := fun p => 2 * (2 * p.1.1.2 + 1 + denBd p) + 1 + (p.1.2.1 + 1) * (2 * spBd p + 1)
  have hsp_pb : PolyBounded (fun p => (eIn p).length) spBd :=
    (((PolyBounded.const 2).mul (hN.polyBounded.mul (.const _))).add (.const 1)).add
      hsCap.polyBounded
  have hden_pb : PolyBounded (fun p => (eIn p).length) denBd :=
    (((PolyBounded.const 2).mul hsp_pb).add (.const 1)).add hsp_pb
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    (((PolyBounded.const 2).mul
      ((((PolyBounded.const 2).mul hm.polyBounded).add (.const 1)).add hden_pb)).add (.const 1)).add
      ((hD.polyBounded.add (.const 1)).mul (((PolyBounded.const 2).mul hsp_pb).add (.const 1)))
  have hraw := (ComputableInPolyTime.snd (encPair encUnary eDen) (encList eSP)).comp'
    (ComputableInPolyTime.iterateWith_spec (step := gsBuildInitSerStep (E := E) Q) .id' hm hinit
      (computableInPolyTime_gsBuildInitSerStep E Q)
      (fun p t st => st.1.1 = t ∧ st.1.2.1.1.length = p.1.1.1 ∧ st.1.2.1.2 ≤ sCapFn p ∧
        st.1.2.2.1.length = p.1.1.1 ∧ st.1.2.2.2 ≤ sCapFn p ∧ st.2.length ≤ p.1.2.1 + 1 ∧
        ∀ pair ∈ st.2, pair.1.length = p.1.1.1 ∧ pair.2 ≤ sCapFn p)
      (fun p => ⟨rfl, length_polyAdd p.1.1.1 _ _, Nat.min_le_right _ _,
        length_polyPowTrunc p.1.1.1 _ Q, Nat.min_le_right _ _, by simp, fun pair hpair => by
          simp only [List.mem_singleton] at hpair; rw [hpair]
          exact ⟨length_psOne p.1.1.1, Nat.zero_le _⟩⟩)
      (fun p t st _ ⟨h1, _, _, _, _, hlen, hall⟩ => by
        dsimp only [gsBuildInitSerStep, gsDenomSerStepCapped]
        rw [gsDenomSerStep_eq]
        dsimp only
        refine ⟨by omega, length_polyMulTrunc p.1.1.1 _ _, Nat.min_le_right _ _,
          length_polyPowTrunc p.1.1.1 _ Q, Nat.min_le_right _ _, ?_, ?_⟩
        · split_ifs with hle
          · rw [List.length_flatMap]
            simp only [List.length_map]
            rw [sum_map_const_nat, List.length_range]
            omega
          · exact hlen
        · intro pair hpair
          split_ifs at hpair with hle
          · simp only [List.mem_flatMap, List.mem_map] at hpair
            obtain ⟨_, _, _, _, rfl⟩ := hpair
            exact ⟨length_polyMulTrunc p.1.1.1 _ _, Nat.min_le_right _ _⟩
          · exact hall pair hpair)
      (size := sizeFn) hsize
      (fun p t st ht ⟨h1, h2, h3, h4, h5, h6, hall⟩ => by
        have hsp_enc : ∀ pr : List E × ℕ, pr.1.length = p.1.1.1 → pr.2 ≤ sCapFn p →
            (eSP pr).length ≤ spBd p := fun pr ha hb => by
          simp only [eSP, length_encPair, length_encVec, ha, encUnary_apply,
            List.length_replicate, spBd]; omega
        have hden_enc : (eDen st.1.2).length ≤ denBd p := by
          have ha := hsp_enc st.1.2.1 h2 h3; have hb := hsp_enc st.1.2.2 h4 h5
          simp only [eDen, length_encPair, denBd]; omega
        have hlst_enc := length_encList_le (enc := eSP) (B := spBd p)
          (fun pr hpr => hsp_enc pr (hall pr hpr).1 (hall pr hpr).2)
        have hmul : st.2.length * (2 * spBd p + 1) ≤ (p.1.2.1 + 1) * (2 * spBd p + 1) :=
          Nat.mul_le_mul_right _ h6
        change (encPair (encPair encUnary eDen) (encList eSP) st).length ≤ sizeFn p
        rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate]
        dsimp only [sizeFn]; omega)).1
  have hshift := computableInPolyTime_comp3 (computableInPolyTime_psShiftRight E)
    (hN.comp' (ComputableInPolyTime.fst eIn eSP))
    (ComputableInPolyTime.unary_sub' (hLpole.comp' (ComputableInPolyTime.fst eIn eSP))
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd eIn eSP)))
    ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd eIn eSP))
  have hres := ComputableInPolyTime.mapWithInput
    (f := fun p pair => psShiftRight p.1.1.1 (p.1.2.2 - pair.2) pair.1) hraw hshift
  convert hres using 1; funext ⟨⟨⟨N, m⟩, D, L_pole⟩, cs, sh⟩; rfl

end InitialOrderBuilders

end PaperLib.Computability
