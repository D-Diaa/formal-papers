module

public import PaperLib.Computability.Complexity.MaxLin.GSInitBuilders
public import PaperLib.Computability.Complexity.MaxLin.GSRoundTwo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-Time Computability of Constructive Round-2 Maximal Orders

This module proves `Turing.MultiTapeTM.ComputableInPolyTime` for every constructive routine in
`PaperLib.RingTheory.IntegralClosure.RoundTwoFiber` and
`PaperLib.Computability.Complexity.MaxLin.GSFiber`: fiber evaluation and derivative tensors,
Frobenius matrices, matrix multiplication and powering, radical and multiplier subspace bases,
truncated linear-factor power-series inversion, factored tensor basis change and scaling,
splitting-point evaluation and Laurent-series updates, and the full Pohst–Zassenhaus Round-2
loop `gsRoundTwoLoop`.

## Main definitions

* `PaperLib.Computability.encScalarTensor`: framed encoding of 3D scalar tensors over `E`.
* `PaperLib.Computability.encRoundTwoState`: framed encoding of `RoundTwoState E`.

## Main results

* `PaperLib.Computability.computableInPolyTime_matMulList`,
  `PaperLib.Computability.computableInPolyTime_matPowList`.
* `PaperLib.Computability.computableInPolyTime_multiplierBasis`.
* `PaperLib.Computability.computableInPolyTime_gsRoundTwoStep`,
  `PaperLib.Computability.computableInPolyTime_gsRoundTwoAtPlace`,
  `PaperLib.Computability.computableInPolyTime_gsRoundTwoLoop`.

## References

* Henri Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer, 1993,
  Section 6.1 (Algorithm 6.1.8).
* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Turing.MultiTapeTM PaperLib.PowerSeries PaperLib.RingTheory
open PaperLib.Computability.Complexity.MaxLin
open PaperLib.Computability.TruncatedSeries
open scoped BigOperators

namespace PaperLib.Computability

section RoundTwoPolyTime

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

/-- Framed encoding of 3D scalar tensors `List (List (List E))` over `E`. -/
noncomputable abbrev encScalarTensor := encList (encMat E)

/-- Framed encoding of `RoundTwoState E`. -/
noncomputable abbrev encRoundTwoState := encPair (encTensor E) (encPair (encMat E) (encMat E))

/-- Polynomial-time computability of `stdBasisVec E`. -/
theorem computableInPolyTime_stdBasisVec :
    ComputableInPolyTime (fun p : ℕ × ℕ => stdBasisVec E p.1 p.2)
      (encPair encUnary encUnary) (encVec E) :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp' (ComputableInPolyTime.fst encUnary encUnary))
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd encUnary encUnary).comp' (ComputableInPolyTime.fst _ _)))
      (.const 1) (.const 0))

private theorem computableInPolyTime_range3 {α β : Type} {eIn : α ↪ List Bool}
    {eOut : β ↪ List Bool} {n : α → ℕ} {f : α → ℕ → ℕ → ℕ → β}
    (hn : ComputableInPolyTime n eIn encUnary)
    (hf : ComputableInPolyTime (fun q : ((α × ℕ) × ℕ) × ℕ => f q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary) eOut) :
    ComputableInPolyTime
      (fun p => (List.range (n p)).map fun i => (List.range (n p)).map fun j =>
        (List.range (n p)).map fun k => f p i j k)
      eIn (encList (encList (encList eOut))) := by
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hn) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp' (hn.comp' (ComputableInPolyTime.fst eIn encUnary))) ?_
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp'
      ((hn.comp' (ComputableInPolyTime.fst eIn encUnary)).comp'
        (ComputableInPolyTime.fst (encPair eIn encUnary) encUnary))) hf

omit [Field E] in
private theorem computableInPolyTime_tensorEval {ev : E → List E → E}
    (hev : ComputableInPolyTime (fun p : E × List E => ev p.1 p.2)
      (encPair (encE E) (encVec E)) (encE E)) :
    ComputableInPolyTime
      (fun p : (ℕ × E) × List (List (List (List E))) =>
        (List.range p.1.1).map fun i => (List.range p.1.1).map fun j =>
          (List.range p.1.1).map fun k => ev p.1.2 (((p.2.getD i []).getD j []).getD k []))
      (encPair (encPair encUnary (encE E)) (encTensor E)) (encScalarTensor E) := by
  let eIn := encPair (encPair encUnary (encE E)) (encTensor E)
  have hD : ComputableInPolyTime (fun p : (ℕ × E) × List (List (List (List E))) => p.1.1)
      eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hα : ComputableInPolyTime (fun p : (ℕ × E) × List (List (List (List E))) => p.1.2)
      eIn (encE E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hT : ComputableInPolyTime (fun p : (ℕ × E) × List (List (List (List E))) => p.2)
      eIn (encTensor E) :=
    ComputableInPolyTime.snd _ _
  refine computableInPolyTime_range3 hD ?_
  have hq : ComputableInPolyTime id
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary)
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary) := .id'
  have hp := hq.fst'.fst'.fst'
  have hi := hq.fst'.fst'.snd'
  have hj := hq.fst'.snd'
  have hk := hq.snd'
  have hijk := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hT.comp' hp) hi []) hj []) hk []
  exact hev.comp' ((hα.comp' hp).prod hijk)

/-- Polynomial-time computability of `fiberTensor`. -/
theorem computableInPolyTime_fiberTensor :
    ComputableInPolyTime
      (fun p : (ℕ × E) × List (List (List (List E))) => fiberTensor p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encE E)) (encTensor E)) (encScalarTensor E) :=
  computableInPolyTime_tensorEval E (computableInPolyTime_polyEval E)

/-- Polynomial-time computability of `derivFiberTensor`. -/
theorem computableInPolyTime_derivFiberTensor :
    ComputableInPolyTime
      (fun p : (ℕ × E) × List (List (List (List E))) => derivFiberTensor p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encE E)) (encTensor E)) (encScalarTensor E) :=
  computableInPolyTime_tensorEval E (computableInPolyTime_polyDerivEval E)

/-- Polynomial-time computability of `fiberMul`. -/
theorem computableInPolyTime_fiberMul :
    ComputableInPolyTime
      (fun p : (ℕ × List (List (List E))) × (List E × List E) =>
        fiberMul p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encScalarTensor E)) (encPair (encVec E) (encVec E)))
      (encVec E) := by
  let eIn := encPair (encPair encUnary (encScalarTensor E)) (encPair (encVec E) (encVec E))
  have hD : ComputableInPolyTime
      (fun p : (ℕ × List (List (List E))) × (List E × List E) => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hF : ComputableInPolyTime
      (fun p : (ℕ × List (List (List E))) × (List E × List E) => p.1.2)
      eIn (encScalarTensor E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hu : ComputableInPolyTime
      (fun p : (ℕ × List (List (List E))) × (List E × List E) => p.2.1) eIn (encVec E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hv : ComputableInPolyTime
      (fun p : (ℕ × List (List (List E))) × (List E × List E) => p.2.2) eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD) ?_
  refine (computableInPolyTime_listSumE E).comp' ?_
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst eIn encUnary))) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp'
      ((hD.comp' (ComputableInPolyTime.fst eIn encUnary)).comp'
        (ComputableInPolyTime.fst (encPair eIn encUnary) encUnary))) ?_
  have hq : ComputableInPolyTime id
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary)
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary) := .id'
  have hp := hq.fst'.fst'.fst'
  have hk := hq.fst'.fst'.snd'
  have hi := hq.fst'.snd'
  have hj := hq.snd'
  have hFijk := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hF.comp' hp) hi []) hj []) hk 0
  have hui := ComputableInPolyTime.listGetDWithInput (hu.comp' hp) hi 0
  have hvj := ComputableInPolyTime.listGetDWithInput (hv.comp' hp) hj 0
  exact (computableInPolyTime_fieldMul E).comp'
    (((computableInPolyTime_fieldMul E).comp' (hFijk.prod hui)).prod hvj)

/-- Polynomial-time computability of `fiberPowPos`. -/
theorem computableInPolyTime_fiberPowPos :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List (List E))) × List E) × ℕ =>
        fiberPowPos p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encScalarTensor E)) (encVec E)) encUnary)
      (encVec E) := by
  let ePar := encPair (encPair encUnary (encScalarTensor E)) (encVec E)
  let eIn := encPair ePar encUnary
  have hD : ComputableInPolyTime
      (fun p : ((ℕ × List (List (List E))) × List E) × ℕ => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hu : ComputableInPolyTime
      (fun p : ((ℕ × List (List (List E))) × List E) × ℕ => p.1.2) eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List (List (List E))) × List E) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (List (List E))) × List E) × List E =>
        fiberMul q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair ePar (encVec E)) (encVec E) := by
    have hq : ComputableInPolyTime id (encPair ePar (encVec E)) (encPair ePar (encVec E)) := .id'
    have hres := computableInPolyTime_comp2
      (f := fun (a : ℕ × List (List (List E))) (b : List E × List E) => fiberMul a.1 a.2 b.1 b.2)
      (computableInPolyTime_fiberMul E) hq.fst'.fst' (hq.fst'.snd'.prod hq.snd')
    convert hres using 1
    funext ⟨⟨⟨D, F⟩, u⟩, acc⟩; rfl
  let sizeFn : ((ℕ × List (List (List E))) × List E) × ℕ → ℕ := fun p =>
    (encVec E p.1.2).length + p.1.1.1 * (2 * Fintype.card E + 1)
  have hu_pb : PolyBounded (fun p => (eIn p).length) (fun p => (encVec E p.1.2).length) :=
    PolyBounded.self.mono fun p => by simp only [eIn, ePar, length_encPair]; omega
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    hu_pb.add (hD.polyBounded.mul (.const _))
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := fun (par : (ℕ × List (List (List E))) × List E) (acc : List E) =>
      fiberMul par.1.1 par.1.2 par.2 acc)
    (ComputableInPolyTime.fst _ _) hn hu hstep
    (fun p t acc => (t = 0 ∧ acc = p.1.2) ∨ acc.length = p.1.1.1)
    (fun _ => Or.inl ⟨rfl, rfl⟩)
    (fun p _ _ _ _ => Or.inr (length_fiberMul p.1.1.1 _ _ _))
    (size := sizeFn) hsize
    (fun p _ acc _ hinv => by
      rcases hinv with ⟨_, rfl⟩ | hlen
      · exact Nat.le_add_right _ _
      · rw [length_encVec, hlen]; exact Nat.le_add_left _ _)).1
  convert hit using 1
  funext ⟨⟨⟨D, F⟩, u⟩, n⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- Polynomial-time computability of `frobMatrix`. -/
theorem computableInPolyTime_frobMatrix :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List (List E)) => frobMatrix p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encScalarTensor E)) (encMat E) := by
  let eIn := encPair (encPair encUnary encUnary) (encScalarTensor E)
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List (List E)) => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hqE : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List (List E)) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hF : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List (List E)) => p.2)
      eIn (encScalarTensor E) :=
    ComputableInPolyTime.snd _ _
  have hcols : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List (List E)) =>
        (List.range p.1.1).map fun j => fiberPowPos p.1.1 p.2 (stdBasisVec E p.1.1 j) (p.1.2 - 1))
      eIn (encMat E) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD) ?_
    have hp := ComputableInPolyTime.fst eIn encUnary
    have hj := ComputableInPolyTime.snd eIn encUnary
    have hqD := hD.comp' hp
    have hvec := (computableInPolyTime_stdBasisVec E).comp' (hqD.prod hj)
    have hpow := ComputableInPolyTime.unary_sub' (hqE.comp' hp) (.const 1)
    exact (computableInPolyTime_fiberPowPos E).comp'
      (((hqD.prod (hF.comp' hp)).prod hvec).prod hpow)
  exact (computableInPolyTime_matTranspose E).comp' ((hD.prod hD).prod hcols)

/-- Polynomial-time computability of `matMulList`. -/
theorem computableInPolyTime_matMulList :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × List (List E)) =>
        matMulList p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair (encMat E) (encMat E)))
      (encMat E) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) encUnary) (encPair (encMat E) (encMat E))
  have hm : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × List (List E)) => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hk : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × List (List E)) => p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × List (List E)) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hA : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × List (List E)) => p.2.1) eIn (encMat E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hB : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List E) × List (List E)) => p.2.2) eIn (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hm) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp' (hn.comp' (ComputableInPolyTime.fst eIn encUnary))) ?_
  refine (computableInPolyTime_listSumE E).comp' ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp'
      ((hk.comp' (ComputableInPolyTime.fst eIn encUnary)).comp'
        (ComputableInPolyTime.fst (encPair eIn encUnary) encUnary))) ?_
  have hq : ComputableInPolyTime id
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary)
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary) := .id'
  have hp := hq.fst'.fst'.fst'
  have hi := hq.fst'.fst'.snd'
  have hj := hq.fst'.snd'
  have hl := hq.snd'
  have hAil := (computableInPolyTime_matGet E).comp' (((hA.comp' hp).prod hi).prod hl)
  have hBlj := (computableInPolyTime_matGet E).comp' (((hB.comp' hp).prod hl).prod hj)
  exact (computableInPolyTime_fieldMul E).comp' (hAil.prod hBlj)

/-- Polynomial-time computability of `matPowList`. -/
theorem computableInPolyTime_matPowList :
    ComputableInPolyTime (fun p : (ℕ × List (List E)) × ℕ => matPowList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encMat E)) encUnary) (encMat E) := by
  let ePar := encPair encUnary (encMat E)
  let eIn := encPair ePar encUnary
  have hD : ComputableInPolyTime (fun p : (ℕ × List (List E)) × ℕ => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have he : ComputableInPolyTime (fun p : (ℕ × List (List E)) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime (fun p : (ℕ × List (List E)) × ℕ => identityMatList E p.1.1)
      eIn (encMat E) :=
    (computableInPolyTime_identityMatList E).comp' hD
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (List E)) × List (List E) => matMulList q.1.1 q.1.1 q.1.1 q.1.2 q.2)
      (encPair ePar (encMat E)) (encMat E) := by
    have hq : ComputableInPolyTime id (encPair ePar (encMat E)) (encPair ePar (encMat E)) := .id'
    have hqD := hq.fst'.fst'
    have hqA := hq.fst'.snd'
    have hres := computableInPolyTime_comp2
      (f := fun (dims : (ℕ × ℕ) × ℕ) (AB : List (List E) × List (List E)) =>
        matMulList dims.1.1 dims.1.2 dims.2 AB.1 AB.2)
      (computableInPolyTime_matMulList E) ((hqD.prod hqD).prod hqD) (hqA.prod hq.snd')
    convert hres using 1
    funext ⟨⟨D, A⟩, B⟩; rfl
  let sizeFn (p : (ℕ × List (List E)) × ℕ) : ℕ :=
    p.1.1 * (2 * (p.1.1 * (2 * Fintype.card E + 1)) + 1)
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    hD.polyBounded.mul (((PolyBounded.const 2).mul (hD.polyBounded.mul (.const _))).add (.const 1))
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := fun (par : ℕ × List (List E)) (B : List (List E)) =>
      matMulList par.1 par.1 par.1 par.2 B)
    (ComputableInPolyTime.fst _ _) he hinit hstep
    (fun p _ B => MatDims p.1.1 p.1.1 B)
    (fun p => matDims_identityMatList E p.1.1)
    (fun p _ _ _ _ => matDims_matMulList p.1.1 p.1.1 p.1.1 _ _)
    (size := sizeFn) hsize
    (fun p _ B _ hB => by
      have h1 := length_encMat_le E (W := p.1.1) (fun r hr => (hB.2 r hr).le)
      rw [hB.1] at h1
      exact h1)).1
  convert hit using 1
  funext ⟨⟨D, A⟩, e⟩; rfl

/-- Polynomial-time computability of `radicalBasis`. -/
theorem computableInPolyTime_radicalBasis :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List (List E)) => radicalBasis p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encScalarTensor E)) (encMat E) := by
  let eIn := encPair (encPair encUnary encUnary) (encScalarTensor E)
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List (List E)) => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hfrob := computableInPolyTime_frobMatrix E
  have hpow := computableInPolyTime_comp3 (computableInPolyTime_matPowList E) hD hfrob hD
  exact computableInPolyTime_comp2 (computableInPolyTime_kernelBasis E) hD hpow

/-- Polynomial-time computability of `multiplierMatrix`. -/
theorem computableInPolyTime_multiplierMatrix :
    ComputableInPolyTime
      (fun p : (ℕ × (List (List (List E)) × List (List (List E)))) × List (List E) =>
        multiplierMatrix p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair (encScalarTensor E) (encScalarTensor E))) (encMat E))
      (encMat E) := by
  let eIn := encPair (encPair encUnary (encPair (encScalarTensor E) (encScalarTensor E)))
    (encMat E)
  have hD : ComputableInPolyTime
      (fun p : (ℕ × (List (List (List E)) × List (List (List E)))) × List (List E) => p.1.1)
      eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hF : ComputableInPolyTime
      (fun p : (ℕ × (List (List (List E)) × List (List (List E)))) × List (List E) => p.1.2.1)
      eIn (encScalarTensor E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have hF' : ComputableInPolyTime
      (fun p : (ℕ × (List (List (List E)) × List (List (List E)))) × List (List E) => p.1.2.2)
      eIn (encScalarTensor E) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have hN : ComputableInPolyTime
      (fun p : (ℕ × (List (List (List E)) × List (List (List E)))) × List (List E) => p.2)
      eIn (encMat E) :=
    ComputableInPolyTime.snd _ _
  have hHN := (computableInPolyTime_kernelBasis E).comp' (hD.prod hN)
  have hrows2 : ComputableInPolyTime
      (fun p : (ℕ × (List (List (List E)) × List (List (List E)))) × List (List E) =>
        p.2.flatMap fun nb =>
          (List.range p.1.1).map fun k =>
            (List.range p.1.1).map fun i =>
              ((List.range p.1.1).map fun j =>
                (((p.1.2.1.getD i []).getD j []).getD k 0) * nb.getD j 0).sum)
      eIn (encMat E) := by
    refine ComputableInPolyTime.flatMapWithInput hN ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst eIn (encVec E)))) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        ((hD.comp' (ComputableInPolyTime.fst eIn (encVec E))).comp'
          (ComputableInPolyTime.fst (encPair eIn (encVec E)) encUnary))) ?_
    refine (computableInPolyTime_listSumE E).comp' ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        (((hD.comp' (ComputableInPolyTime.fst eIn (encVec E))).comp'
          (ComputableInPolyTime.fst (encPair eIn (encVec E)) encUnary)).comp'
          (ComputableInPolyTime.fst (encPair (encPair eIn (encVec E)) encUnary) encUnary))) ?_
    let eR := encPair (encPair (encPair (encPair eIn (encVec E)) encUnary) encUnary) encUnary
    have hq : ComputableInPolyTime id eR eR := .id'
    have hp := hq.fst'.fst'.fst'.fst'
    have hnb := hq.fst'.fst'.fst'.snd'
    have hk := hq.fst'.fst'.snd'
    have hi := hq.fst'.snd'
    have hj := hq.snd'
    have hFijk := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput (hF.comp' hp) hi []) hj []) hk 0
    exact (computableInPolyTime_fieldMul E).comp'
      (hFijk.prod (ComputableInPolyTime.listGetDWithInput hnb hj 0))
  let eCtx := encPair eIn (encMat E)
  have hctx := ComputableInPolyTime.id'.prod hHN
  have hrows3_ctx : ComputableInPolyTime
      (fun c : ((ℕ × (List (List (List E)) × List (List (List E)))) × List (List E)) ×
          List (List E) =>
        c.1.2.flatMap fun nb =>
          c.2.map fun wc =>
            (List.range c.1.1.1).map fun i =>
              ((List.range c.1.1.1).flatMap fun k =>
                (List.range c.1.1.1).map fun j =>
                  wc.getD k 0 * ((((c.1.1.2.2.getD i []).getD j []).getD k 0) * nb.getD j 0)).sum)
      eCtx (encMat E) := by
    have hcIn := ComputableInPolyTime.fst eIn (encMat E)
    have hcHN := ComputableInPolyTime.snd eIn (encMat E)
    have hcD := hD.comp' hcIn
    refine ComputableInPolyTime.flatMapWithInput (hN.comp' hcIn) ?_
    refine ComputableInPolyTime.mapWithInput
      (hcHN.comp' (ComputableInPolyTime.fst eCtx (encVec E))) ?_
    let e2 := encPair (encPair eCtx (encVec E)) (encVec E)
    have hD2 := (hcD.comp' (ComputableInPolyTime.fst eCtx (encVec E))).comp'
      (ComputableInPolyTime.fst (encPair eCtx (encVec E)) (encVec E))
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD2) ?_
    refine (computableInPolyTime_listSumE E).comp' ?_
    have hD3 := hD2.comp' (ComputableInPolyTime.fst e2 encUnary)
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hD3) ?_
    have hD4 := hD3.comp' (ComputableInPolyTime.fst (encPair e2 encUnary) encUnary)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD4) ?_
    let eR := encPair (encPair (encPair e2 encUnary) encUnary) encUnary
    have hq : ComputableInPolyTime id eR eR := .id'
    have hc := hq.fst'.fst'.fst'.fst'.fst'
    have hnb := hq.fst'.fst'.fst'.fst'.snd'
    have hwc := hq.fst'.fst'.fst'.snd'
    have hi := hq.fst'.fst'.snd'
    have hk := hq.fst'.snd'
    have hj := hq.snd'
    have hF'ijk := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput ((hF'.comp' hcIn).comp' hc) hi []) hj []) hk 0
    exact (computableInPolyTime_fieldMul E).comp'
      ((ComputableInPolyTime.listGetDWithInput hwc hk 0).prod
        ((computableInPolyTime_fieldMul E).comp'
          (hF'ijk.prod (ComputableInPolyTime.listGetDWithInput hnb hj 0))))
  have h12 := (ComputableInPolyTime.listAppend (encVec E)).comp' (hHN.prod hrows2)
  exact (ComputableInPolyTime.listAppend (encVec E)).comp' (h12.prod (hrows3_ctx.comp' hctx))

/-- Polynomial-time computability of `multiplierBasis`. -/
theorem computableInPolyTime_multiplierBasis :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × E) × List (List (List (List E))) =>
        multiplierBasis p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encE E)) (encTensor E)) (encMat E) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) (encE E)) (encTensor E)
  have hD : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × E) × List (List (List (List E))) => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hqE : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × E) × List (List (List (List E))) => p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hα : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × E) × List (List (List (List E))) => p.1.2) eIn (encE E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hT : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × E) × List (List (List (List E))) => p.2) eIn (encTensor E) :=
    ComputableInPolyTime.snd _ _
  have hF := computableInPolyTime_comp3 (computableInPolyTime_fiberTensor E) hD hα hT
  have hF' := computableInPolyTime_comp3 (computableInPolyTime_derivFiberTensor E) hD hα hT
  have hN := computableInPolyTime_comp3 (computableInPolyTime_radicalBasis E) hD hqE hF
  have hM := computableInPolyTime_comp2
    (f := fun (a : ℕ × (List (List (List E)) × List (List (List E)))) (b : List (List E)) =>
      multiplierMatrix a.1 a.2.1 a.2.2 b)
    (computableInPolyTime_multiplierMatrix E) (hD.prod (hF.prod hF')) hN
  have hres := computableInPolyTime_comp2 (computableInPolyTime_kernelBasis E) hD hM
  convert hres using 1
  funext ⟨⟨⟨D, qE⟩, α⟩, T⟩; rfl

/-- Polynomial-time computability of `gsInvLinSer`. -/
theorem computableInPolyTime_gsInvLinSer :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List E) × E => gsInvLinSer p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encVec E)) (encE E)) (encVec E) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) (encVec E)) (encE E)
  have hN : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List E) × E => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hD : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List E) × E => p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hs0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List E) × E => p.1.2) eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hα : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List E) × E => p.2) eIn (encE E) :=
    ComputableInPolyTime.snd _ _
  have hmon := (computableInPolyTime_polyMonomial E).comp' (hN.prod hD)
  have hsc := (computableInPolyTime_polyScale E).comp' ((hN.prod hα).prod hmon)
  have hraw := (computableInPolyTime_polySub E).comp' ((hN.prod hs0).prod hsc)
  have hg : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List E) × E =>
        let raw := polySub p.1.1.1 p.1.2 (polyScale p.1.1.1 p.2 (polyMonomial E p.1.1.1 p.1.1.2))
        (List.range p.1.1.1).map fun k => if k = 0 then (0 : E) else raw.getD k 0)
      eIn (encVec E) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hN)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _) (.const 0))
        (.const 0)
        (ComputableInPolyTime.listGetDWithInput (hraw.comp' (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) 0))
  have hinv := (computableInPolyTime_psInvOnePlus E).comp' (hN.prod hg)
  exact (computableInPolyTime_psShiftRight E).comp' ((hN.prod hD).prod hinv)

/-- Polynomial-time computability of `tensorChangeBasis`. -/
theorem computableInPolyTime_tensorChangeBasis :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((List (List E) × List (List E)) × List (List (List (List E)))) =>
        tensorChangeBasis p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair (encMat E) (encMat E)) (encTensor E)))
      (encTensor E) := by
  -- Helper for each of the 3 mode contractions `(D, L, M, T) ↦ ...`!
  let eMode := encPair (encPair encUnary encUnary) (encPair (encMat E) (encTensor E))
  have hmode0 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E)))) =>
        (List.range q.1.1).map fun i =>
          (List.range q.1.1).map fun b =>
            (List.range q.1.1).map fun c =>
              polySum q.1.2 ((List.range q.1.1).map fun a =>
                polyScale q.1.2 (matGet q.2.1 i a) (((q.2.2.getD a []).getD b []).getD c [])))
      eMode (encTensor E) := by
    have hD : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.1.1) eMode encUnary :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
    have hL : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.1.2) eMode encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hM : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.2.1) eMode (encMat E) :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
    have hT : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.2.2) eMode (encTensor E) :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst eMode encUnary))) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        ((hD.comp' (ComputableInPolyTime.fst eMode encUnary)).comp'
          (ComputableInPolyTime.fst (encPair eMode encUnary) encUnary))) ?_
    let e3 := encPair (encPair (encPair eMode encUnary) encUnary) encUnary
    have hq3 : ComputableInPolyTime id e3 e3 := .id'
    have hbase3 := hq3.fst'.fst'.fst'
    refine (computableInPolyTime_polySum E).comp' ((hL.comp' hbase3).prod ?_)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' (hD.comp' hbase3)) ?_
    have hq4 : ComputableInPolyTime id (encPair e3 encUnary) (encPair e3 encUnary) := .id'
    have hq := hq4.fst'.fst'.fst'.fst'
    have hi := hq4.fst'.fst'.fst'.snd'
    have hb := hq4.fst'.fst'.snd'
    have hc := hq4.fst'.snd'
    have ha := hq4.snd'
    have hMia := (computableInPolyTime_matGet E).comp' (((hM.comp' hq).prod hi).prod ha)
    have hTabc := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput (hT.comp' hq) ha []) hb []) hc []
    exact (computableInPolyTime_polyScale E).comp' (((hL.comp' hq).prod hMia).prod hTabc)
  have hmode1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E)))) =>
        (List.range q.1.1).map fun i =>
          (List.range q.1.1).map fun j =>
            (List.range q.1.1).map fun c =>
              polySum q.1.2 ((List.range q.1.1).map fun b =>
                polyScale q.1.2 (matGet q.2.1 j b) (((q.2.2.getD i []).getD b []).getD c [])))
      eMode (encTensor E) := by
    have hD : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.1.1) eMode encUnary :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
    have hL : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.1.2) eMode encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hM : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.2.1) eMode (encMat E) :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
    have hT : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.2.2) eMode (encTensor E) :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst eMode encUnary))) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        ((hD.comp' (ComputableInPolyTime.fst eMode encUnary)).comp'
          (ComputableInPolyTime.fst (encPair eMode encUnary) encUnary))) ?_
    let e3 := encPair (encPair (encPair eMode encUnary) encUnary) encUnary
    have hq3 : ComputableInPolyTime id e3 e3 := .id'
    have hbase3 := hq3.fst'.fst'.fst'
    refine (computableInPolyTime_polySum E).comp' ((hL.comp' hbase3).prod ?_)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' (hD.comp' hbase3)) ?_
    have hq4 : ComputableInPolyTime id (encPair e3 encUnary) (encPair e3 encUnary) := .id'
    have hq := hq4.fst'.fst'.fst'.fst'
    have hi := hq4.fst'.fst'.fst'.snd'
    have hj := hq4.fst'.fst'.snd'
    have hc := hq4.fst'.snd'
    have hb := hq4.snd'
    have hMjb := (computableInPolyTime_matGet E).comp' (((hM.comp' hq).prod hj).prod hb)
    have hTibc := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput (hT.comp' hq) hi []) hb []) hc []
    exact (computableInPolyTime_polyScale E).comp' (((hL.comp' hq).prod hMjb).prod hTibc)
  have hmode2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E)))) =>
        (List.range q.1.1).map fun i =>
          (List.range q.1.1).map fun j =>
            (List.range q.1.1).map fun k =>
              polySum q.1.2 ((List.range q.1.1).map fun c =>
                polyScale q.1.2 (matGet q.2.1 c k) (((q.2.2.getD i []).getD j []).getD c [])))
      eMode (encTensor E) := by
    have hD : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.1.1) eMode encUnary :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
    have hL : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.1.2) eMode encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hM : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.2.1) eMode (encMat E) :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
    have hT : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List E) × List (List (List (List E))))
        => q.2.2) eMode (encTensor E) :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst eMode encUnary))) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp'
        ((hD.comp' (ComputableInPolyTime.fst eMode encUnary)).comp'
          (ComputableInPolyTime.fst (encPair eMode encUnary) encUnary))) ?_
    let e3 := encPair (encPair (encPair eMode encUnary) encUnary) encUnary
    have hq3 : ComputableInPolyTime id e3 e3 := .id'
    have hbase3 := hq3.fst'.fst'.fst'
    refine (computableInPolyTime_polySum E).comp' ((hL.comp' hbase3).prod ?_)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' (hD.comp' hbase3)) ?_
    have hq4 : ComputableInPolyTime id (encPair e3 encUnary) (encPair e3 encUnary) := .id'
    have hq := hq4.fst'.fst'.fst'.fst'
    have hi := hq4.fst'.fst'.fst'.snd'
    have hj := hq4.fst'.fst'.snd'
    have hk := hq4.fst'.snd'
    have hc := hq4.snd'
    have hMck := (computableInPolyTime_matGet E).comp' (((hM.comp' hq).prod hc).prod hk)
    have hTijc := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput (hT.comp' hq) hi []) hj []) hc []
    exact (computableInPolyTime_polyScale E).comp' (((hL.comp' hq).prod hMck).prod hTijc)
  let eIn := encPair (encPair encUnary encUnary)
    (encPair (encPair (encMat E) (encMat E)) (encTensor E))
  have hid : ComputableInPolyTime id eIn eIn := .id'
  have hDL := hid.fst'
  have hM := hid.snd'.fst'.fst'
  have hMinv := hid.snd'.fst'.snd'
  have hT := hid.snd'.snd'
  have hT1 := hmode0.comp' (hDL.prod (hM.prod hT))
  have hT2 := hmode1.comp' (hDL.prod (hM.prod hT1))
  exact hmode2.comp' (hDL.prod (hMinv.prod hT2))

/-- Polynomial-time computability of `tensorScaleAt`. -/
theorem computableInPolyTime_tensorScaleAt :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × E) × List (List (List (List E))) =>
        tensorScaleAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) (encE E)) (encTensor E))
      (encTensor E) := by
  let eIn := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) (encE E))
    (encTensor E)
  have hD : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × E) × List (List (List (List E))) =>
      p.1.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hL : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × E) × List (List (List (List E))) =>
      p.1.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hr : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × E) × List (List (List (List E))) =>
      p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hα : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × E) × List (List (List (List E))) =>
      p.1.2) eIn (encE E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hT : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × E) × List (List (List (List E))) =>
      p.2) eIn (encTensor E) :=
    ComputableInPolyTime.snd _ _
  refine computableInPolyTime_range3 hD ?_
  let eQ := encPair (encPair (encPair eIn encUnary) encUnary) encUnary
  have hq : ComputableInPolyTime id eQ eQ := .id'
  have hp := hq.fst'.fst'.fst'
  have hi := hq.fst'.fst'.snd'
  have hj := hq.fst'.snd'
  have hk := hq.snd'
  have hqL := hL.comp' hp
  have hqr := hr.comp' hp
  have hqα := hα.comp' hp
  have hP := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hT.comp' hp) hi []) hj []) hk []
  have hdiv1 := (computableInPolyTime_polyDivLin E).comp' ((hqL.prod hqα).prod hP)
  have hdiv2 := (computableInPolyTime_polyDivLin E).comp' ((hqL.prod hqα).prod hdiv1)
  have hpad := (computableInPolyTime_padTrunc E).comp' (hqL.prod hP)
  have hmul := (computableInPolyTime_polyMulLinTrunc E).comp' ((hqL.prod hqα).prod hP)
  have hil := computableInPolyTime_unary_lt.comp' (hi.prod hqr)
  have hjl := computableInPolyTime_unary_lt.comp' (hj.prod hqr)
  have hkl := computableInPolyTime_unary_lt.comp' (hk.prod hqr)
  have hand : ComputableInPolyTime
      (fun q : (((((((ℕ × ℕ) × ℕ) × E) × List (List (List (List E)))) × ℕ) × ℕ) × ℕ) =>
        decide (q.1.1.2 < q.1.1.1.1.1.2 ∧ q.1.2 < q.1.1.1.1.1.2))
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary) encBool := by
    convert ComputableInPolyTime.bool_and' hil hjl using 1
    funext q; simp
  have hor : ComputableInPolyTime
      (fun q : (((((((ℕ × ℕ) × ℕ) × E) × List (List (List (List E)))) × ℕ) × ℕ) × ℕ) =>
        decide (q.1.1.2 < q.1.1.1.1.1.2 ∨ q.1.2 < q.1.1.1.1.1.2))
      (encPair (encPair (encPair eIn encUnary) encUnary) encUnary) encBool := by
    convert ComputableInPolyTime.bool_or' hil hjl using 1
    funext q; simp
  exact ComputableInPolyTime.ite_decide hand
    (ComputableInPolyTime.ite_decide hkl hdiv1 hdiv2)
    (ComputableInPolyTime.ite_decide hor
      (ComputableInPolyTime.ite_decide hkl hpad hdiv1)
      (ComputableInPolyTime.ite_decide hkl hmul hpad))

/-- Polynomial-time computability of `evalMatUpdate`. -/
theorem computableInPolyTime_evalMatUpdate :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (E × List E)) × (List (List E) × List (List E)) =>
        evalMatUpdate p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encE E) (encVec E))) (encPair (encMat E) (encMat E)))
      (encMat E) := by
  let eIn := encPair
    (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair (encE E) (encVec E)))
    (encPair (encMat E) (encMat E))
  have hD : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (E × List E)) × (List (List E) × List (List E)) => p.1.1.1.1)
      eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hr : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (E × List E)) × (List (List E) × List (List E)) => p.1.1.1.2)
      eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hnPts : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (E × List E)) × (List (List E) × List (List E)) => p.1.1.2)
      eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hα : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (E × List E)) × (List (List E) × List (List E)) => p.1.2.1)
      eIn (encE E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have hpts0 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (E × List E)) × (List (List E) × List (List E)) => p.1.2.2)
      eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have hM : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (E × List E)) × (List (List E) × List (List E)) => p.2.1)
      eIn (encMat E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have heval : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × (E × List E)) × (List (List E) × List (List E)) => p.2.2)
      eIn (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp' (hnPts.comp' (ComputableInPolyTime.fst eIn encUnary))) ?_
  let e2 := encPair (encPair eIn encUnary) encUnary
  have hq2 : ComputableInPolyTime id e2 e2 := .id'
  have hp2 := hq2.fst'.fst'
  have hi2 := hq2.fst'.snd'
  have hidx2 := hq2.snd'
  have hscale := ComputableInPolyTime.ite_decide
    (computableInPolyTime_unary_lt.comp' (hi2.prod (hr.comp' hp2)))
    ((computableInPolyTime_fieldInv E).comp'
      ((computableInPolyTime_fieldSub E).comp'
        ((ComputableInPolyTime.listGetDWithInput (hpts0.comp' hp2) hidx2 0).prod (hα.comp' hp2))))
    (.const 1)
  have hsum := (computableInPolyTime_listSumE E).comp'
    (ComputableInPolyTime.mapWithInput
      (f := fun q l => matGet q.1.1.2.1 q.1.2 l * matGet q.1.1.2.2 l q.2)
      (ComputableInPolyTime.range.comp' (hD.comp' hp2)) (by
      have hq3 : ComputableInPolyTime id (encPair e2 encUnary) (encPair e2 encUnary) := .id'
      have hm1 := computableInPolyTime_comp3 (computableInPolyTime_matGet E)
        (hM.comp' (hp2.comp' hq3.fst')) (hi2.comp' hq3.fst') hq3.snd'
      have hm2 := computableInPolyTime_comp3 (computableInPolyTime_matGet E)
        (heval.comp' (hp2.comp' hq3.fst')) hq3.snd' (hidx2.comp' hq3.fst')
      exact computableInPolyTime_comp2 (computableInPolyTime_fieldMul E) hm1 hm2))
  exact computableInPolyTime_comp2 (computableInPolyTime_fieldMul E) hscale hsum

/-- Polynomial-time computability of `serMatUpdate`. -/
theorem computableInPolyTime_serMatUpdate :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List E) × (List (List E) × List (List E)) =>
        serMatUpdate p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) (encVec E))
        (encPair (encMat E) (encMat E)))
      (encMat E) := by
  let eIn := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) (encVec E))
    (encPair (encMat E) (encMat E))
  have hD : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List E) × (List (List E) × List (List E)) => p.1.1.1.1)
      eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hN : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List E) × (List (List E) × List (List E)) => p.1.1.1.2)
      eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hr : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List E) × (List (List E) × List (List E)) => p.1.1.2)
      eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hinv : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List E) × (List (List E) × List (List E)) => p.1.2)
      eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List E) × (List (List E) × List (List E)) => p.2.1)
      eIn (encMat E) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hser : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List E) × (List (List E) × List (List E)) => p.2.2)
      eIn (encMat E) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hD) ?_
  let e1 := encPair eIn encUnary
  have hp1 := ComputableInPolyTime.fst eIn encUnary
  have hi1 := ComputableInPolyTime.snd eIn encUnary
  have hrow := computableInPolyTime_comp2 (computableInPolyTime_polySum E) (hN.comp' hp1)
    (ComputableInPolyTime.mapWithInput
      (f := fun q l => polyScale q.1.1.1.1.2 (matGet q.1.2.1 q.2 l) (q.1.2.2.getD l []))
      (ComputableInPolyTime.range.comp' (hD.comp' hp1)) (by
        have hq2 : ComputableInPolyTime id (encPair e1 encUnary) (encPair e1 encUnary) := .id'
        have hm := computableInPolyTime_comp3 (computableInPolyTime_matGet E)
          (hM.comp' (hp1.comp' hq2.fst')) (hi1.comp' hq2.fst') hq2.snd'
        have hs := ComputableInPolyTime.listGetDWithInput
          (hser.comp' (hp1.comp' hq2.fst')) hq2.snd' []
        exact computableInPolyTime_comp3 (computableInPolyTime_polyScale E)
          (hN.comp' (hp1.comp' hq2.fst')) hm hs))
  exact ComputableInPolyTime.ite_decide
    (computableInPolyTime_unary_lt.comp' (hi1.prod (hr.comp' hp1)))
    (computableInPolyTime_comp3 (computableInPolyTime_polyMulTrunc E)
      (hN.comp' hp1) (hinv.comp' hp1) hrow)
    hrow

/-- Polynomial-time computability of `gsRoundTwoStep`. -/
theorem computableInPolyTime_gsRoundTwoStep :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List E)) × (E × List E)) × RoundTwoState E =>
        gsRoundTwoStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2)
      (encPair
        (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair encUnary (encVec E))) (encPair (encE E) (encVec E)))
        (encRoundTwoState E))
      (encRoundTwoState E) := by
  let ePar := encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encUnary (encVec E))) (encPair (encE E) (encVec E))
  let eIn := encPair ePar (encRoundTwoState E)
  have hid : ComputableInPolyTime id eIn eIn := .id'
  have hPar := hid.fst'
  have hSt := hid.snd'
  have hD := hPar.fst'.fst'.fst'.fst'
  have hL := hPar.fst'.fst'.fst'.snd'
  have hN := hPar.fst'.fst'.snd'.fst'
  have hqE := hPar.fst'.fst'.snd'.snd'
  have hnPts := hPar.fst'.snd'.fst'
  have hpts0 := hPar.fst'.snd'.snd'
  have hα := hPar.snd'.fst'
  have hinv := hPar.snd'.snd'
  have hT := hSt.fst'
  have heval := hSt.snd'.fst'
  have hser := hSt.snd'.snd'
  have hU := (computableInPolyTime_multiplierBasis E).comp' (((hD.prod hqE).prod hα).prod hT)
  have hU_empty : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List E)) × (E × List E)) × RoundTwoState E =>
        decide ((multiplierBasis p.1.1.1.1.1 p.1.1.1.2.2 p.1.2.1 p.2.1).isEmpty = true))
      eIn encBool := by
    have h0 := ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list (encVec E)).comp' hU) (.const 0)
    convert h0 using 1
    funext p
    rw [decide_eq_decide]
    exact List.isEmpty_iff_length_eq_zero
  have hext := (computableInPolyTime_extendToBasis E).comp' (hD.prod hU)
  have hr := hext.fst'
  have hM := hext.snd'
  have hMinv := (computableInPolyTime_invertMatrix E).comp' (hD.prod hM)
  have htildeT := (computableInPolyTime_tensorChangeBasis E).comp'
    ((hD.prod hL).prod ((hM.prod hMinv).prod hT))
  have hT' := (computableInPolyTime_tensorScaleAt E).comp'
    ((((hD.prod hL).prod hr).prod hα).prod htildeT)
  have heval' := (computableInPolyTime_evalMatUpdate E).comp'
    ((((hD.prod hr).prod hnPts).prod (hα.prod hpts0)).prod (hM.prod heval))
  have hser' := (computableInPolyTime_serMatUpdate E).comp'
    ((((hD.prod hN).prod hr).prod hinv).prod (hM.prod hser))
  have hite := ComputableInPolyTime.ite_decide hU_empty hSt (hT'.prod (heval'.prod hser'))
  convert hite using 1
  funext p
  by_cases hU : (multiplierBasis p.1.1.1.1.1 p.1.1.1.2.2 p.1.2.1 p.2.1).isEmpty = true
  · rw [gsRoundTwoStep_of_isEmpty hU, ite_eq_left hU]; rfl
  · rw [gsRoundTwoStep_of_not_isEmpty (Bool.eq_false_iff.mpr hU), ite_eq_right hU]; rfl

omit [Fintype E] in
/-- Shape preservation helper for `gsRoundTwoStep` (on arbitrary inputs!). -/
private theorem gsRoundTwoStep_shape {D L N qE nPts : ℕ} {pts0 : List E} {α : E}
    {invLin : List E} {st st0 : RoundTwoState E}
    (hinv : st = st0 ∨ (TensorShape D L st.1 ∧ MatDims D nPts st.2.1 ∧ MatDims D N st.2.2)) :
    let st' := gsRoundTwoStep D L N qE nPts pts0 α invLin st
    st' = st0 ∨ (TensorShape D L st'.1 ∧ MatDims D nPts st'.2.1 ∧ MatDims D N st'.2.2) := by
  by_cases hEmpty : (multiplierBasis D qE α st.1).isEmpty = true
  · dsimp only; rw [gsRoundTwoStep_of_isEmpty hEmpty]; exact hinv
  · dsimp only; rw [gsRoundTwoStep_of_not_isEmpty (Bool.eq_false_iff.mpr hEmpty)]
    exact Or.inr ⟨tensorShape_tensorScaleAt D L _ α _, matDims_evalMatUpdate D _ nPts α pts0 _ _,
      matDims_serMatUpdate D N _ invLin _ _⟩

/-- Polynomial-time computability of `gsRoundTwoAtPlace`. -/
theorem computableInPolyTime_gsRoundTwoAtPlace :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × (E × List E))) × RoundTwoState E =>
        gsRoundTwoAtPlace p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair
        (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary)) (encPair (encVec E) (encPair (encE E) (encVec E))))
        (encRoundTwoState E))
      (encRoundTwoState E) := by
  let eParFull := encPair
    (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair encUnary encUnary))
    (encPair (encVec E) (encPair (encE E) (encVec E)))
  let eIn := encPair eParFull (encRoundTwoState E)
  let eStepPar := encPair
    (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair encUnary (encVec E)))
    (encPair (encE E) (encVec E))
  have hid : ComputableInPolyTime id eIn eIn := .id'
  have hPar := hid.fst'
  have hSt0 := hid.snd'
  have hDL := hPar.fst'.fst'.fst'
  have hNqE := hPar.fst'.fst'.snd'
  have hD := hDL.fst'
  have hL := hDL.snd'
  have hN := hNqE.fst'
  have hnPts := hPar.fst'.snd'.fst'
  have hRmax := hPar.fst'.snd'.snd'
  have hpts0 := hPar.snd'.fst'
  have hαInv := hPar.snd'.snd'
  have hStepPar : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × (E × List E))) × RoundTwoState E =>
        ((((p.1.1.1.1.1, p.1.1.1.1.2), (p.1.1.1.2.1, p.1.1.1.2.2)),
          (p.1.1.2.1, p.1.2.1)), (p.1.2.2.1, p.1.2.2.2)))
      eIn eStepPar :=
    (((hDL.prod hNqE).prod (hnPts.prod hpts0)).prod hαInv)
  let cE : ℕ := 2 * Fintype.card E + 1
  let stateBd (D L N nPts : ℕ) : ℕ :=
    2 * (D * (2 * (D * (2 * (D * (2 * (L * cE) + 1)) + 1)) + 1)) + 1 +
      (2 * (D * (2 * (nPts * cE) + 1)) + 1 + D * (2 * (N * cE) + 1))
  let sizeFn (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × (E × List E))) ×
      RoundTwoState E) : ℕ :=
    (encRoundTwoState E p.2).length + stateBd p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.2.1
  have hst0_pb : PolyBounded (fun p => (eIn p).length)
      (fun p => (encRoundTwoState E p.2).length) :=
    PolyBounded.self.mono fun p => by simp only [eIn, length_encPair]; omega
  have hL_pb := ((PolyBounded.const 2).mul (hL.polyBounded.mul (.const cE))).add (.const 1)
  have hT_pb := hD.polyBounded.mul (((PolyBounded.const 2).mul
    (hD.polyBounded.mul (((PolyBounded.const 2).mul
      (hD.polyBounded.mul hL_pb)).add (.const 1)))).add (.const 1))
  have hEv_pb := hD.polyBounded.mul
    (((PolyBounded.const 2).mul (hnPts.polyBounded.mul (.const cE))).add (.const 1))
  have hSr_pb := hD.polyBounded.mul
    (((PolyBounded.const 2).mul (hN.polyBounded.mul (.const cE))).add (.const 1))
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    hst0_pb.add
      ((((PolyBounded.const 2).mul hT_pb).add (.const 1)).add
        ((((PolyBounded.const 2).mul hEv_pb).add (.const 1)).add hSr_pb))
  exact (ComputableInPolyTime.iterateWith_spec
    (step := fun (par : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List E)) × (E × List E))
      (st : RoundTwoState E) =>
      gsRoundTwoStep par.1.1.1.1 par.1.1.1.2 par.1.1.2.1 par.1.1.2.2
        par.1.2.1 par.1.2.2 par.2.1 par.2.2 st)
    hStepPar hRmax hSt0 (computableInPolyTime_gsRoundTwoStep E)
    (fun p _ st => st = p.2 ∨
      (TensorShape p.1.1.1.1.1 p.1.1.1.1.2 st.1 ∧
        MatDims p.1.1.1.1.1 p.1.1.2.1 st.2.1 ∧
        MatDims p.1.1.1.1.1 p.1.1.1.2.1 st.2.2))
    (fun _ => Or.inl rfl)
    (fun _ _ _ _ hinv => gsRoundTwoStep_shape E hinv)
    (size := sizeFn) hsize
    (fun p _ st _ hinv => by
      rcases hinv with rfl | ⟨hTsh, hEvd, hSrd⟩
      · exact Nat.le_add_right _ _
      · have hTenc := length_encTensor_le E hTsh.1.le fun a ha =>
          ⟨(hTsh.2 a ha).1.le, fun b hb =>
            ⟨((hTsh.2 a ha).2 b hb).1.le, fun r hr => (((hTsh.2 a ha).2 b hb).2 r hr).le⟩⟩
        have hEvenc : (encMat E st.2.1).length ≤
            p.1.1.1.1.1 * (2 * (p.1.1.2.1 * cE) + 1) := by
          have h1 := length_encMat_le E (W := p.1.1.2.1) (fun r hr => (hEvd.2 r hr).le)
          rw [hEvd.1] at h1; exact h1
        have hSrenc : (encMat E st.2.2).length ≤
            p.1.1.1.1.1 * (2 * (p.1.1.1.2.1 * cE) + 1) := by
          have h1 := length_encMat_le E (W := p.1.1.1.2.1) (fun r hr => (hSrd.2 r hr).le)
          rw [hSrd.1] at h1; exact h1
        simp only [encRoundTwoState, length_encPair, sizeFn, stateBd, cE] at hTenc hEvenc hSrenc ⊢
        omega)).1

/-- Polynomial-time computability of `gsRoundTwoLoop`. -/
theorem computableInPolyTime_gsRoundTwoLoop :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) ×
          (List E × RoundTwoState E) =>
        gsRoundTwoLoop p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair
        (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary)) (encPair (encVec E) (encVec E)))
        (encPair (encVec E) (encRoundTwoState E)))
      (encRoundTwoState E) := by
  let ePar := encPair
    (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair encUnary encUnary))
    (encPair (encVec E) (encVec E))
  let eIn := encPair ePar (encPair (encVec E) (encRoundTwoState E))
  let loopStep
      (par : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E))
      (st : RoundTwoState E) (α : E) : RoundTwoState E :=
    gsRoundTwoAtPlace par.1.1.1.1 par.1.1.1.2 par.1.1.2.1 par.1.1.2.2
      par.1.2.1 par.1.2.2 par.2.1 α (gsInvLinSer par.1.1.2.1 par.1.1.1.1 par.2.2 α) st
  have hPar : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) ×
        (List E × RoundTwoState E) => p.1) eIn ePar :=
    ComputableInPolyTime.fst ePar _
  have hvs : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) ×
        (List E × RoundTwoState E) => p.2.1) eIn (encVec E) :=
    (ComputableInPolyTime.fst (encVec E) (encRoundTwoState E)).comp'
      (ComputableInPolyTime.snd ePar _)
  have hSt0 : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) ×
        (List E × RoundTwoState E) => p.2.2) eIn (encRoundTwoState E) :=
    (ComputableInPolyTime.snd (encVec E) (encRoundTwoState E)).comp'
      (ComputableInPolyTime.snd ePar _)
  have hD := hPar.fst'.fst'.fst'.fst'
  have hL := hPar.fst'.fst'.fst'.snd'
  have hN := hPar.fst'.fst'.snd'.fst'
  have hnPts := hPar.fst'.snd'.fst'
  have hfoldStep : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
        loopStep q.1.1 q.1.2 q.2)
      (encPair (encPair ePar (encRoundTwoState E)) (encE E)) (encRoundTwoState E) := by
    let eQ := encPair (encPair ePar (encRoundTwoState E)) (encE E)
    have hqPar : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          q.1.1) eQ ePar :=
      (ComputableInPolyTime.fst ePar (encRoundTwoState E)).comp' (ComputableInPolyTime.fst _ _)
    have hqSt : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          q.1.2) eQ (encRoundTwoState E) :=
      (ComputableInPolyTime.snd ePar (encRoundTwoState E)).comp' (ComputableInPolyTime.fst _ _)
    have hqα : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          q.2) eQ (encE E) :=
      ComputableInPolyTime.snd _ (encE E)
    have hqNums : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          q.1.1.1)
        eQ (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary)) := hqPar.fst'
    have hqD : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          q.1.1.1.1.1.1) eQ encUnary := hqNums.fst'.fst'.fst'
    have hqN : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          q.1.1.1.1.2.1) eQ encUnary := hqNums.fst'.snd'.fst'
    have hqPts0 : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          q.1.1.2.1) eQ (encVec E) := hqPar.snd'.fst'
    have hqS0 : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          q.1.1.2.2) eQ (encVec E) := hqPar.snd'.snd'
    have hqInv : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) × RoundTwoState E) × E =>
          gsInvLinSer q.1.1.1.1.2.1 q.1.1.1.1.1.1 q.1.1.2.2 q.2) eQ (encVec E) :=
      computableInPolyTime_comp2
        (f := fun (a : (ℕ × ℕ) × List E) (b : E) => gsInvLinSer a.1.1 a.1.2 a.2 b)
        (computableInPolyTime_gsInvLinSer E) ((hqN.prod hqD).prod hqS0) hqα
    have hres := computableInPolyTime_comp2
      (f := fun (a : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × (E × List E)))
          (st : RoundTwoState E) =>
        gsRoundTwoAtPlace a.1.1.1.1 a.1.1.1.2 a.1.1.2.1 a.1.1.2.2 a.1.2.1 a.1.2.2
          a.2.1 a.2.2.1 a.2.2.2 st)
      (computableInPolyTime_gsRoundTwoAtPlace E)
      (hqNums.prod (hqPts0.prod (hqα.prod hqInv))) hqSt
    have hfun : (fun q : (((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) ×
          RoundTwoState E) × E =>
        gsRoundTwoAtPlace q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2.1 q.1.1.1.1.2.2
          q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2.1 q.2
          (gsInvLinSer q.1.1.1.1.2.1 q.1.1.1.1.1.1 q.1.1.2.2 q.2) q.1.2) =
        (fun q => loopStep q.1.1 q.1.2 q.2) := rfl
    exact hfun ▸ hres
  let cE : ℕ := 2 * Fintype.card E + 1
  let stateBd (D L N nPts : ℕ) : ℕ :=
    2 * (D * (2 * (D * (2 * (D * (2 * (L * cE) + 1)) + 1)) + 1)) + 1 +
      (2 * (D * (2 * (nPts * cE) + 1)) + 1 + D * (2 * (N * cE) + 1))
  let sizeFn (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) ×
      (List E × RoundTwoState E)) : ℕ :=
    (encRoundTwoState E p.2.2).length + stateBd p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.2.1
  have hst0_pb : PolyBounded (fun p => (eIn p).length)
      (fun p => (encRoundTwoState E p.2.2).length) :=
    PolyBounded.self.mono fun p => by simp only [eIn, length_encPair]; omega
  have hL_pb := ((PolyBounded.const 2).mul (hL.polyBounded.mul (.const cE))).add (.const 1)
  have hT_pb := hD.polyBounded.mul (((PolyBounded.const 2).mul
    (hD.polyBounded.mul (((PolyBounded.const 2).mul
      (hD.polyBounded.mul hL_pb)).add (.const 1)))).add (.const 1))
  have hEv_pb := hD.polyBounded.mul
    (((PolyBounded.const 2).mul (hnPts.polyBounded.mul (.const cE))).add (.const 1))
  have hSr_pb := hD.polyBounded.mul
    (((PolyBounded.const 2).mul (hN.polyBounded.mul (.const cE))).add (.const 1))
  have hsize : PolyBounded (fun p => (eIn p).length) sizeFn :=
    hst0_pb.add
      ((((PolyBounded.const 2).mul hT_pb).add (.const 1)).add
        ((((PolyBounded.const 2).mul hEv_pb).add (.const 1)).add hSr_pb))
  have hloop := (ComputableInPolyTime.foldlWith_spec (step := loopStep) hPar hvs hSt0 hfoldStep
    (fun p _ st => st = p.2.2 ∨
      (TensorShape p.1.1.1.1.1 p.1.1.1.1.2 st.1 ∧
        MatDims p.1.1.1.1.1 p.1.1.2.1 st.2.1 ∧
        MatDims p.1.1.1.1.1 p.1.1.1.2.1 st.2.2))
    (fun _ => Or.inl rfl)
    (fun p _ st α _ hinv => by
      dsimp only [loopStep]
      rw [gsRoundTwoAtPlace_eq_iterate]
      induction p.1.1.2.2 with
      | zero => exact hinv
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact gsRoundTwoStep_shape E ih)
    (size := sizeFn) hsize
    (fun p _ st _ hinv => by
      rcases hinv with rfl | ⟨hTsh, hEvd, hSrd⟩
      · exact Nat.le_add_right _ _
      · have hTenc := length_encTensor_le E hTsh.1.le fun a ha =>
          ⟨(hTsh.2 a ha).1.le, fun b hb =>
            ⟨((hTsh.2 a ha).2 b hb).1.le, fun r hr => (((hTsh.2 a ha).2 b hb).2 r hr).le⟩⟩
        have hEvenc : (encMat E st.2.1).length ≤
            p.1.1.1.1.1 * (2 * (p.1.1.2.1 * cE) + 1) := by
          have h1 := length_encMat_le E (W := p.1.1.2.1) (fun r hr => (hEvd.2 r hr).le)
          rw [hEvd.1] at h1; exact h1
        have hSrenc : (encMat E st.2.2).length ≤
            p.1.1.1.1.1 * (2 * (p.1.1.1.2.1 * cE) + 1) := by
          have h1 := length_encMat_le E (W := p.1.1.1.2.1) (fun r hr => (hSrd.2 r hr).le)
          rw [hSrd.1] at h1; exact h1
        simp only [encRoundTwoState, length_encPair, sizeFn, stateBd, cE] at hTenc hEvenc hSrenc ⊢
        omega)).1
  have hgoal : (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List E × List E)) ×
        (List E × RoundTwoState E) =>
      p.2.1.foldl (loopStep p.1) p.2.2) =
      (fun p => gsRoundTwoLoop p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2
        p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
    funext p
    exact (gsRoundTwoLoop_eq_foldl ..).symm
  exact hgoal ▸ hloop

end RoundTwoPolyTime

end PaperLib.Computability
