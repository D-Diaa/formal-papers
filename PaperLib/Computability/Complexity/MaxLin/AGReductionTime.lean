module

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import PaperLib.Computability.Complexity.MaxLin.AGCodeTime
public import PaperLib.Computability.Complexity.MaxLin.AGReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Polynomial-Time Bounded-Occurrence `3`-SAT to `GapMaxLin` Reduction

This module proves `Turing.MultiTapeTM.ComputableInPolyTime` for the constructive AG-code reduction
`PaperLib.Computability.cnfToGapMaxLin` from `PaperLib.Computability.Complexity.MaxLin.AGReduction`
and transports it across universes via `FiniteField.ringEquivOfCardEq` to establish the full
Bitansky–Harsha–Ishai–Rothblum–Wu linear-size reduction from bounded-occurrence `3`-SAT to
`GapMaxLin F c s` for every finite field `F : Type*` under standard Lean axioms.

## Main results

* `PaperLib.Computability.computableInPolyTime_agToMaxLinERaw`: polynomial-time computability of
  the bilinear AG multiplication-code reduction over `E`.
* `PaperLib.Computability.computableInPolyTime_fieldDescentRaw`: polynomial-time computability of
  degree-`8` finite-field descent from `E` to `F₀`.
* `PaperLib.Computability.computableInPolyTime_cnfToGapMaxLinRaw`: polynomial-time computability of
  the raw reduction from `CNF ℕ` to `RawLinearSystem F₀`.
* `PaperLib.Computability.bitanskyEtAl_boundedOccThreeSAT_to_gapMaxLin_proved`: unconditional proof
  under standard Lean axioms of the Bitansky–Harsha–Ishai–Rothblum–Wu bounded-occurrence `3`-SAT to
  `GapMaxLin` reduction over every finite field `F : Type*`.

## References

* Nir Bitansky, Prahladh Harsha, Yuval Ishai, Ron D. Rothblum, and David J. Wu, *Dot-Product Proofs
  and Their Applications*, 2024 IEEE 65th Annual Symposium on Foundations of Computer Science
  (FOCS), pp. 806–825, 2024, `doi:10.1109/FOCS61266.2024.00057`.
* Ken W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar, *A
  low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Cslib.Complexity Cslib.Logic.PL Matrix Turing.MultiTapeTM PaperLib.FieldTheory
open PaperLib.Computability.TruncatedSeries
open scoped BigOperators

namespace PaperLib.Computability

section AGReductionTime

/-! ### 1. Polynomial-Time Primitives for Arithmetization and Bilinear AG Systems -/

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

/-- Polynomial-time computability of `matVecMulList`. -/
theorem computableInPolyTime_matVecMulList :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List E) × List E) => matVecMulList p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair (encMat E) (encVec E))) (encVec E) := by
  let eIn := encPair (encPair encUnary encUnary) (encPair (encMat E) (encVec E))
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List E) × List E) => p.1.1)
      eIn encUnary := (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List E) × List E) => p.1.2)
      eIn encUnary := (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hA : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List E) × List E) => p.2.1)
      eIn (encMat E) := (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List E) × List E) => p.2.2)
      eIn (encVec E) := (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  let eI := encPair eIn encUnary
  let eIJ := encPair eI encUnary
  have hterm : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (List (List E) × List E)) × ℕ) × ℕ =>
        matGet r.1.1.2.1 r.1.2 r.2 * r.1.1.2.2.getD r.2 0) eIJ (encE E) := by
    have hp := (ComputableInPolyTime.fst eIn encUnary).comp' (ComputableInPolyTime.fst eI encUnary)
    have hi := (ComputableInPolyTime.snd eIn encUnary).comp' (ComputableInPolyTime.fst eI encUnary)
    have hj := ComputableInPolyTime.snd eI encUnary
    have hAij := (computableInPolyTime_matGet E).comp' (((hA.comp' hp).prod hi).prod hj)
    have hvj := ComputableInPolyTime.listGetDWithInput (hv.comp' hp) hj 0
    exact (computableInPolyTime_fieldMul E).comp' (hAij.prod hvj)
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List (List E) × List E)) × ℕ =>
        ((List.range q.1.1.2).map fun j => matGet q.1.2.1 q.2 j * q.1.2.2.getD j 0).sum)
      eI (encE E) :=
    (computableInPolyTime_listSumE E).comp'
      (ComputableInPolyTime.mapWithInput
        (f := fun q j => matGet q.1.2.1 q.2 j * q.1.2.2.getD j 0)
        (ComputableInPolyTime.range.comp' (hk.comp' (ComputableInPolyTime.fst eIn encUnary))) hterm)
  exact computableInPolyTime_of_fun_eq
    (ComputableInPolyTime.mapWithInput
      (f := fun p i => ((List.range p.1.2).map fun j => matGet p.2.1 i j * p.2.2.getD j 0).sum)
      (ComputableInPolyTime.range.comp' hm) hrow)
    fun ⟨⟨_, _⟩, _, _⟩ => rfl

/-- Polynomial-time computability of `singleEntryVec`. -/
theorem computableInPolyTime_singleEntryVec :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × E => singleEntryVec E p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encE E)) (encVec E) := by
  let eIn := encPair (encPair encUnary encUnary) (encE E)
  have hlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × E => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hidx : ComputableInPolyTime (fun p : (ℕ × ℕ) × E => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hval : ComputableInPolyTime (fun p : (ℕ × ℕ) × E => p.2) eIn (encE E) :=
    ComputableInPolyTime.snd _ _
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × E) × ℕ => if decide (q.2 = q.1.1.2) = true then q.1.2 else 0)
      (encPair eIn encUnary) (encE E) :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd eIn encUnary)
        (hidx.comp' (ComputableInPolyTime.fst eIn encUnary)))
      (hval.comp' (ComputableInPolyTime.fst eIn encUnary)) (.const 0)
  exact computableInPolyTime_of_fun_eq
    (ComputableInPolyTime.mapWithInput
      (f := fun (p : (ℕ × ℕ) × E) (j : ℕ) => if decide (j = p.1.2) = true then p.2 else 0)
      (ComputableInPolyTime.range.comp' hlen) hbody)
    fun ⟨⟨_, idx⟩, _⟩ => by
      rw [singleEntryVec_eq_map]
      exact List.map_congr_left fun j _ => by by_cases h : j = idx <;> simp [h]

/-- Polynomial-time computability of `litFormRow`. -/
theorem computableInPolyTime_litFormRow :
    ComputableInPolyTime
      (fun p : ℕ × Literal ℕ => litFormRow E p.1 p.2)
      (encPair encUnary (encPair encUnary encBool)) (encPair (encVec E) (encE E)) := by
  let eIn := encPair encUnary (encPair encUnary encBool)
  have hnX : ComputableInPolyTime (fun p : ℕ × Literal ℕ => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hv : ComputableInPolyTime (fun p : ℕ × Literal ℕ => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hpol : ComputableInPolyTime (fun p : ℕ × Literal ℕ => p.2.2) eIn encBool :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  have h0E : ComputableInPolyTime (fun _ : ℕ × Literal ℕ => (0 : E)) eIn (encE E) := .const 0
  have h1E : ComputableInPolyTime (fun _ : ℕ × Literal ℕ => (1 : E)) eIn (encE E) := .const 1
  have hm1E : ComputableInPolyTime (fun _ : ℕ × Literal ℕ => (-1 : E)) eIn (encE E) := .const (-1)
  have hpos := ((computableInPolyTime_singleEntryVec E).comp' ((hnX.prod hv).prod hm1E)).prod h1E
  have hneg := ((computableInPolyTime_singleEntryVec E).comp' ((hnX.prod hv).prod h1E)).prod h0E
  exact computableInPolyTime_of_fun_eq (ComputableInPolyTime.ite' hpol hpos hneg)
    fun ⟨_, _, _⟩ => rfl

private theorem computableInPolyTime_cnfRowU :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => cnfRowU E p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encCNFOver encUnary)) encUnary)
      (encPair (encVec E) (encE E)) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) (encCNFOver encUnary)) encUnary
  have hV : ComputableInPolyTime (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hψ : ComputableInPolyTime (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => p.1.2)
      eIn (encCNFOver encUnary) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hnX := ComputableInPolyTime.unary_add' hV hM
  have hc1 := computableInPolyTime_unary_lt.comp' (hj.prod hV)
  have hc2 := computableInPolyTime_unary_lt.comp' (hj.prod hnX)
  have h0E : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × CNF ℕ) × ℕ => (0 : E)) eIn (encE E) :=
    .const 0
  have h1E : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × CNF ℕ) × ℕ => (1 : E)) eIn (encE E) :=
    .const 1
  have hb1 := ((computableInPolyTime_singleEntryVec E).comp' ((hnX.prod hj).prod h1E)).prod h0E
  have hcl := ComputableInPolyTime.listGetDWithInput hψ (ComputableInPolyTime.unary_sub' hj hV) []
  have hl0 := ComputableInPolyTime.listGetDWithInput hcl (.const 0) (0, true)
  have hb2 := (computableInPolyTime_litFormRow E).comp' (hnX.prod hl0)
  have hb3 := ((computableInPolyTime_singleEntryVec E).comp'
    ((hnX.prod (ComputableInPolyTime.unary_add' hV (ComputableInPolyTime.unary_sub' hj hnX))).prod
      h1E)).prod h0E
  exact computableInPolyTime_of_fun_eq
    (ComputableInPolyTime.ite_decide hc1 hb1 (ComputableInPolyTime.ite_decide hc2 hb2 hb3))
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

private theorem computableInPolyTime_cnfRowV :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => cnfRowV E p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encCNFOver encUnary)) encUnary)
      (encPair (encVec E) (encE E)) := by
  let eIn := encPair (encPair (encPair encUnary encUnary) (encCNFOver encUnary)) encUnary
  have hV : ComputableInPolyTime (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hψ : ComputableInPolyTime (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => p.1.2)
      eIn (encCNFOver encUnary) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : ((ℕ × ℕ) × CNF ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hnX := ComputableInPolyTime.unary_add' hV hM
  have hc1 := computableInPolyTime_unary_lt.comp' (hj.prod hV)
  have hc2 := computableInPolyTime_unary_lt.comp' (hj.prod hnX)
  have h1E : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × CNF ℕ) × ℕ => (1 : E)) eIn (encE E) :=
    .const 1
  have hm1E : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × CNF ℕ) × ℕ => (-1 : E)) eIn (encE E) :=
    .const (-1)
  have hb1 := ((computableInPolyTime_singleEntryVec E).comp' ((hnX.prod hj).prod hm1E)).prod h1E
  have hcl2 := ComputableInPolyTime.listGetDWithInput hψ (ComputableInPolyTime.unary_sub' hj hV) []
  have hl0_2 := ComputableInPolyTime.listGetDWithInput hcl2 (.const 0) (0, true)
  have h1N : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × CNF ℕ) × ℕ => (1 : ℕ)) eIn encUnary :=
    .const 1
  have h2N : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × CNF ℕ) × ℕ => (2 : ℕ)) eIn encUnary :=
    .const 2
  have hl1_2 := ComputableInPolyTime.ite_decide
    (computableInPolyTime_unary_lt.comp'
      (h1N.prod ((ComputableInPolyTime.length_list _).comp' hcl2)))
    (ComputableInPolyTime.listGetDWithInput hcl2 h1N (0, true)) hl0_2
  have hb2 := (computableInPolyTime_litFormRow E).comp' (hnX.prod hl1_2)
  have hcl3 := ComputableInPolyTime.listGetDWithInput hψ
    (ComputableInPolyTime.unary_sub' hj hnX) []
  have hl0_3 := ComputableInPolyTime.listGetDWithInput hcl3 (.const 0) (0, true)
  have hl2_3 := ComputableInPolyTime.ite_decide
    (computableInPolyTime_unary_lt.comp'
      (h2N.prod ((ComputableInPolyTime.length_list _).comp' hcl3)))
    (ComputableInPolyTime.listGetDWithInput hcl3 h2N (0, true)) hl0_3
  have hb3 := (computableInPolyTime_litFormRow E).comp' (hnX.prod hl2_3)
  refine computableInPolyTime_of_fun_eq
    (ComputableInPolyTime.ite_decide hc1 hb1 (ComputableInPolyTime.ite_decide hc2 hb2 hb3))
    fun ⟨⟨⟨V, M⟩, ψ⟩, j⟩ => ?_
  rw [cnfRowV_eq_ite]
  by_cases h1 : j < V
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j < V + M
    · simp only [h2, ↓reduceIte]
      congr 1
      set cl := ψ.getD (j - V) []
      by_cases hlen : 1 < cl.length
      · simp only [hlen, ↓reduceIte, List.getD_eq_getElem cl _ hlen]
      · simp only [hlen, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : cl.length ≤ 1), Option.getD_none]
    · simp only [h2, ↓reduceIte]
      congr 1
      set cl := ψ.getD (j - (V + M)) []
      by_cases hlen : 2 < cl.length
      · simp only [hlen, ↓reduceIte, List.getD_eq_getElem cl _ hlen]
      · simp only [hlen, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : cl.length ≤ 2), Option.getD_none]

private theorem computableInPolyTime_cnfRowW :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => cnfRowW E p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encPair (encVec E) (encE E)) := by
  let eIn := encPair (encPair encUnary encUnary) encUnary
  have hV : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hnX := ComputableInPolyTime.unary_add' hV hM
  have hc1 := computableInPolyTime_unary_lt.comp' (hj.prod hV)
  have hc2 := computableInPolyTime_unary_lt.comp' (hj.prod hnX)
  have h0E : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ => (0 : E)) eIn (encE E) := .const 0
  have h1E : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ => (1 : E)) eIn (encE E) := .const 1
  have hzero := (ComputableInPolyTime.replicate hnX h0E).prod h0E
  have hb2 := ((computableInPolyTime_singleEntryVec E).comp'
    ((hnX.prod (ComputableInPolyTime.unary_add' hV (ComputableInPolyTime.unary_sub' hj hV))).prod
      h1E)).prod h0E
  exact computableInPolyTime_of_fun_eq
    (ComputableInPolyTime.ite_decide hc1 hzero (ComputableInPolyTime.ite_decide hc2 hb2 hzero))
    fun ⟨⟨_, _⟩, _⟩ => rfl

private noncomputable def agRowsRhsFn
    (p : (ℕ × (ℕ × ℕ)) ×
      ((List (List E) × ((List (List E) × List (List E)) × List (List E))) ×
        ((List E × List E) × List E))) : RawLinearSystem E :=
  let nS := p.1.1
  let nX := p.1.2.1
  let r0 := p.1.2.2
  let Z2 := p.2.1.1
  let PU := p.2.1.2.1.1
  let PV := p.2.1.2.1.2
  let PW := p.2.1.2.2
  let qU := p.2.2.1.1
  let qV := p.2.2.1.2
  let qW := p.2.2.2
  let pairs := fieldPairsList E
  let rows : List (List E) :=
    (List.range nS).flatMap fun i =>
      pairs.map fun ab =>
        ((List.range nX).map fun t =>
          ab.2 * matGet PU i t + ab.1 * matGet PV i t - matGet PW i t) ++
        ((List.range r0).map fun s => -(matGet Z2 i s))
  let rhs : List E :=
    (List.range nS).flatMap fun i =>
      pairs.map fun ab =>
        ab.1 * ab.2 - ab.2 * qU.getD i 0 - ab.1 * qV.getD i 0 + qW.getD i 0
  (nS * pairs.length, (nX + r0, (rows, rhs)))

private def agMatVecsFn (p : (ℕ × CNF ℕ) × (List (List E) × List (List E))) :
    (ℕ × (ℕ × ℕ)) ×
      ((List (List E) × ((List (List E) × List (List E)) × List (List E))) ×
        ((List E × List E) × List E)) :=
  let V := p.1.1
  let ψ := p.1.2
  let M := ψ.length
  let nX := V + M
  let kMsg := V + 2 * M
  let E1 := p.2.1
  let Z2 := p.2.2
  let nS := E1.length
  let r0 := (Z2.getD 0 []).length
  let PU := matMulList nS kMsg nX E1 (cnfMatU E V ψ)
  let qU := matVecMulList nS kMsg E1 (cnfVecU E V ψ)
  let PV := matMulList nS kMsg nX E1 (cnfMatV E V ψ)
  let qV := matVecMulList nS kMsg E1 (cnfVecV E V ψ)
  let PW := matMulList nS kMsg nX E1 (cnfMatW E V ψ)
  let qW := matVecMulList nS kMsg E1 (cnfVecW E V ψ)
  ((nS, (nX, r0)), ((Z2, ((PU, PV), PW)), ((qU, qV), qW)))

private theorem computableInPolyTime_agRowsRhs :
    ComputableInPolyTime (agRowsRhsFn E)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encPair (encMat E) (encPair (encPair (encMat E) (encMat E)) (encMat E)))
          (encPair (encPair (encVec E) (encVec E)) (encVec E))))
      (encRawLinearSystem E) := by
  let e1 := encPair encUnary (encPair encUnary encUnary)
  let e21 := encPair (encMat E) (encPair (encPair (encMat E) (encMat E)) (encMat E))
  let e22 := encPair (encPair (encVec E) (encVec E)) (encVec E)
  let e2 := encPair e21 e22
  let eIn := encPair e1 e2
  have h1 := ComputableInPolyTime.fst e1 e2
  have h2 := ComputableInPolyTime.snd e1 e2
  have hnS := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp' h1
  have hnXr0 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' h1
  have hnX := (ComputableInPolyTime.fst encUnary encUnary).comp' hnXr0
  have hr0 := (ComputableInPolyTime.snd encUnary encUnary).comp' hnXr0
  have hM := (ComputableInPolyTime.fst e21 e22).comp' h2
  have hQ := (ComputableInPolyTime.snd e21 e22).comp' h2
  let eCtx := encPair (encPair encUnary encUnary) e21
  have hctx := hnXr0.prod hM
  let eCtxI := encPair eCtx encUnary
  let eCtxIAB := encPair eCtxI (encPair (encE E) (encE E))
  have hrowAB : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (List E) × ((List (List E) × List (List E)) × List (List E)))) ×
          ℕ) × (E × E) =>
        ((List.range q.1.1.1.1).map fun t =>
          q.2.2 * matGet q.1.1.2.2.1.1 q.1.2 t + q.2.1 * matGet q.1.1.2.2.1.2 q.1.2 t -
            matGet q.1.1.2.2.2 q.1.2 t) ++
        ((List.range q.1.1.1.2).map fun s => -(matGet q.1.1.2.1 q.1.2 s)))
      eCtxIAB (encVec E) := by
    have hqCtx := (ComputableInPolyTime.fst eCtx encUnary).comp'
      (ComputableInPolyTime.fst eCtxI (encPair (encE E) (encE E)))
    have hqI := (ComputableInPolyTime.snd eCtx encUnary).comp'
      (ComputableInPolyTime.fst eCtxI (encPair (encE E) (encE E)))
    have hqAB := ComputableInPolyTime.snd eCtxI (encPair (encE E) (encE E))
    have hqα := (ComputableInPolyTime.fst (encE E) (encE E)).comp' hqAB
    have hqβ := (ComputableInPolyTime.snd (encE E) (encE E)).comp' hqAB
    have hqnXr0 := (ComputableInPolyTime.fst (encPair encUnary encUnary) e21).comp' hqCtx
    have hqnX := (ComputableInPolyTime.fst encUnary encUnary).comp' hqnXr0
    have hqr0 := (ComputableInPolyTime.snd encUnary encUnary).comp' hqnXr0
    have hqM := (ComputableInPolyTime.snd (encPair encUnary encUnary) e21).comp' hqCtx
    have hqZ2 := (ComputableInPolyTime.fst (encMat E) _).comp' hqM
    have hqP := (ComputableInPolyTime.snd (encMat E) _).comp' hqM
    have hqPU := (ComputableInPolyTime.fst (encMat E) (encMat E)).comp'
      ((ComputableInPolyTime.fst (encPair (encMat E) (encMat E)) (encMat E)).comp' hqP)
    have hqPV := (ComputableInPolyTime.snd (encMat E) (encMat E)).comp'
      ((ComputableInPolyTime.fst (encPair (encMat E) (encMat E)) (encMat E)).comp' hqP)
    have hqPW := (ComputableInPolyTime.snd (encPair (encMat E) (encMat E)) (encMat E)).comp' hqP
    have hleft := ComputableInPolyTime.mapWithInput
      (f := fun q t => q.2.2 * matGet q.1.1.2.2.1.1 q.1.2 t +
        q.2.1 * matGet q.1.1.2.2.1.2 q.1.2 t - matGet q.1.1.2.2.2 q.1.2 t)
      (ComputableInPolyTime.range.comp' hqnX) (by
        have hf := ComputableInPolyTime.fst eCtxIAB encUnary
        have ht := ComputableInPolyTime.snd eCtxIAB encUnary
        have hpu := (computableInPolyTime_matGet E).comp'
          (((hqPU.comp' hf).prod (hqI.comp' hf)).prod ht)
        have hpv := (computableInPolyTime_matGet E).comp'
          (((hqPV.comp' hf).prod (hqI.comp' hf)).prod ht)
        have hpw := (computableInPolyTime_matGet E).comp'
          (((hqPW.comp' hf).prod (hqI.comp' hf)).prod ht)
        have hm1 := (computableInPolyTime_fieldMul E).comp' ((hqβ.comp' hf).prod hpu)
        have hm2 := (computableInPolyTime_fieldMul E).comp' ((hqα.comp' hf).prod hpv)
        exact (computableInPolyTime_fieldSub E).comp'
          (((computableInPolyTime_fieldAdd E).comp' (hm1.prod hm2)).prod hpw))
    have hright := ComputableInPolyTime.mapWithInput
      (f := fun q s => -(matGet q.1.1.2.1 q.1.2 s))
      (ComputableInPolyTime.range.comp' hqr0) (by
        have hf := ComputableInPolyTime.fst eCtxIAB encUnary
        have hs := ComputableInPolyTime.snd eCtxIAB encUnary
        exact (computableInPolyTime_fieldNeg E).comp'
          ((computableInPolyTime_matGet E).comp' (((hqZ2.comp' hf).prod (hqI.comp' hf)).prod hs)))
    exact (ComputableInPolyTime.listAppend (encE E)).comp' (hleft.prod hright)
  have hpairsC : ComputableInPolyTime (fun _ => fieldPairsList E) eCtxI
      (encList (encPair (encE E) (encE E))) := .const _
  have hrows := ComputableInPolyTime.flatMapWith
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : (((ℕ × ℕ) × (List (List E) × ((List (List E) × List (List E)) ×
            List (List E)))) × ℕ)) (ab : E × E) =>
        ((List.range q.1.1.1).map fun t =>
          ab.2 * matGet q.1.2.2.1.1 q.2 t + ab.1 * matGet q.1.2.2.1.2 q.2 t -
            matGet q.1.2.2.2 q.2 t) ++
        ((List.range q.1.1.2).map fun s => -(matGet q.1.2.1 q.2 s)))
      hpairsC hrowAB) hctx (ComputableInPolyTime.range.comp' hnS)
  let eQI := encPair e22 encUnary
  let eQIAB := encPair eQI (encPair (encE E) (encE E))
  have hrhsAB : ComputableInPolyTime
      (fun q : (((List E × List E) × List E) × ℕ) × (E × E) =>
        q.2.1 * q.2.2 - q.2.2 * q.1.1.1.1.getD q.1.2 0 - q.2.1 * q.1.1.1.2.getD q.1.2 0 +
          q.1.1.2.getD q.1.2 0) eQIAB (encE E) := by
    have hq1 := (ComputableInPolyTime.fst e22 encUnary).comp'
      (ComputableInPolyTime.fst eQI (encPair (encE E) (encE E)))
    have hqI := (ComputableInPolyTime.snd e22 encUnary).comp'
      (ComputableInPolyTime.fst eQI (encPair (encE E) (encE E)))
    have hqAB := ComputableInPolyTime.snd eQI (encPair (encE E) (encE E))
    have hqα := (ComputableInPolyTime.fst (encE E) (encE E)).comp' hqAB
    have hqβ := (ComputableInPolyTime.snd (encE E) (encE E)).comp' hqAB
    have hu := ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.fst (encVec E) (encVec E)).comp'
        ((ComputableInPolyTime.fst (encPair (encVec E) (encVec E)) (encVec E)).comp' hq1)) hqI 0
    have hv := ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd (encVec E) (encVec E)).comp'
        ((ComputableInPolyTime.fst (encPair (encVec E) (encVec E)) (encVec E)).comp' hq1)) hqI 0
    have hw := ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd (encPair (encVec E) (encVec E)) (encVec E)).comp' hq1) hqI 0
    have hab := (computableInPolyTime_fieldMul E).comp' (hqα.prod hqβ)
    have hbu := (computableInPolyTime_fieldMul E).comp' (hqβ.prod hu)
    have hav := (computableInPolyTime_fieldMul E).comp' (hqα.prod hv)
    exact (computableInPolyTime_fieldAdd E).comp'
      (((computableInPolyTime_fieldSub E).comp'
        (((computableInPolyTime_fieldSub E).comp' (hab.prod hbu)).prod hav)).prod hw)
  have hpairsQ : ComputableInPolyTime (fun _ => fieldPairsList E) eQI
      (encList (encPair (encE E) (encE E))) := .const _
  have hrhs := ComputableInPolyTime.flatMapWith
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : ((List E × List E) × List E) × ℕ) (ab : E × E) =>
        ab.1 * ab.2 - ab.2 * q.1.1.1.getD q.2 0 - ab.1 * q.1.1.2.getD q.2 0 +
          q.1.2.getD q.2 0)
      hpairsQ hrhsAB) hQ (ComputableInPolyTime.range.comp' hnS)
  have hmE := ComputableInPolyTime.unary_mul' hnS (.const (fieldPairsList E).length)
  have hnE := ComputableInPolyTime.unary_add' hnX hr0
  exact computableInPolyTime_of_fun_eq (hmE.prod (hnE.prod (hrows.prod hrhs))) fun _ => by
    unfold agRowsRhsFn; rfl

omit [Field E] in
private theorem computableInPolyTime_cnfMatVec {g : ℕ → ℕ → CNF ℕ → ℕ → List E × E}
    (hg : ComputableInPolyTime (fun q : ((ℕ × ℕ) × CNF ℕ) × ℕ => g q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) (encCNFOver encUnary)) encUnary)
      (encPair (encVec E) (encE E))) :
    ComputableInPolyTime
      (fun p : ℕ × CNF ℕ => (List.range (p.1 + 2 * p.2.length)).map fun j =>
        (g p.1 p.2.length p.2 j).1)
      (encPair encUnary (encCNFOver encUnary)) (encMat E) ∧
    ComputableInPolyTime
      (fun p : ℕ × CNF ℕ => (List.range (p.1 + 2 * p.2.length)).map fun j =>
        (g p.1 p.2.length p.2 j).2)
      (encPair encUnary (encCNFOver encUnary)) (encVec E) := by
  let eIn := encPair encUnary (encCNFOver encUnary)
  have hV := ComputableInPolyTime.fst encUnary (encCNFOver encUnary)
  have hψ := ComputableInPolyTime.snd encUnary (encCNFOver encUnary)
  have hM := (ComputableInPolyTime.length_list (encClause encUnary)).comp' hψ
  have hkMsg := ComputableInPolyTime.unary_add' hV (ComputableInPolyTime.unary_mul' (.const 2) hM)
  have hrow := hg.comp'
    ((((hV.prod hM).prod hψ).comp' (ComputableInPolyTime.fst eIn encUnary)).prod
      (ComputableInPolyTime.snd eIn encUnary))
  exact ⟨ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hkMsg)
      ((ComputableInPolyTime.fst (encVec E) (encE E)).comp' hrow),
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hkMsg)
      ((ComputableInPolyTime.snd (encVec E) (encE E)).comp' hrow)⟩

private theorem computableInPolyTime_cnfMatU :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => cnfMatU E p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) (encMat E) :=
  computableInPolyTime_of_fun_eq
    (computableInPolyTime_cnfMatVec E (computableInPolyTime_cnfRowU E)).1 fun _ => rfl

private theorem computableInPolyTime_cnfVecU :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => cnfVecU E p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) (encVec E) :=
  computableInPolyTime_of_fun_eq
    (computableInPolyTime_cnfMatVec E (computableInPolyTime_cnfRowU E)).2 fun _ => rfl

private theorem computableInPolyTime_cnfMatV :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => cnfMatV E p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) (encMat E) :=
  computableInPolyTime_of_fun_eq
    (computableInPolyTime_cnfMatVec E (computableInPolyTime_cnfRowV E)).1 fun _ => rfl

private theorem computableInPolyTime_cnfVecV :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => cnfVecV E p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) (encVec E) :=
  computableInPolyTime_of_fun_eq
    (computableInPolyTime_cnfMatVec E (computableInPolyTime_cnfRowV E)).2 fun _ => rfl

private theorem computableInPolyTime_cnfRowW' :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × CNF ℕ) × ℕ => cnfRowW E q.1.1.1 q.1.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) (encCNFOver encUnary)) encUnary)
      (encPair (encVec E) (encE E)) :=
  (computableInPolyTime_cnfRowW E).comp'
    (((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_cnfMatW :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => cnfMatW E p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) (encMat E) :=
  computableInPolyTime_of_fun_eq
    (computableInPolyTime_cnfMatVec E (g := fun V M _ j => cnfRowW E V M j)
      (computableInPolyTime_cnfRowW' E)).1 fun _ => rfl

private theorem computableInPolyTime_cnfVecW :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => cnfVecW E p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) (encVec E) :=
  computableInPolyTime_of_fun_eq
    (computableInPolyTime_cnfMatVec E (g := fun V M _ j => cnfRowW E V M j)
      (computableInPolyTime_cnfRowW' E)).2 fun _ => rfl

private theorem computableInPolyTime_agMatVecs :
    ComputableInPolyTime (agMatVecsFn E)
      (encPair (encPair encUnary (encCNFOver encUnary)) (encPair (encMat E) (encMat E)))
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encPair (encMat E) (encPair (encPair (encMat E) (encMat E)) (encMat E)))
          (encPair (encPair (encVec E) (encVec E)) (encVec E)))) := by
  have h1 := ComputableInPolyTime.fst (encPair encUnary (encCNFOver encUnary))
    (encPair (encMat E) (encMat E))
  have h2 := ComputableInPolyTime.snd (encPair encUnary (encCNFOver encUnary))
    (encPair (encMat E) (encMat E))
  have hV := (ComputableInPolyTime.fst encUnary (encCNFOver encUnary)).comp' h1
  have hψ := (ComputableInPolyTime.snd encUnary (encCNFOver encUnary)).comp' h1
  have hM := (ComputableInPolyTime.length_list (encClause encUnary)).comp' hψ
  have hnX := ComputableInPolyTime.unary_add' hV hM
  have hkMsg := ComputableInPolyTime.unary_add' hV (ComputableInPolyTime.unary_mul' (.const 2) hM)
  have hE1 := (ComputableInPolyTime.fst (encMat E) (encMat E)).comp' h2
  have hZ2 := (ComputableInPolyTime.snd (encMat E) (encMat E)).comp' h2
  have hnS := (ComputableInPolyTime.length_list (encVec E)).comp' hE1
  have hr0 := (ComputableInPolyTime.length_list (encE E)).comp'
    (ComputableInPolyTime.listGetDWithInput hZ2 (.const 0) [])
  have hAU := (computableInPolyTime_cnfMatU E).comp' h1
  have hbU := (computableInPolyTime_cnfVecU E).comp' h1
  have hAV := (computableInPolyTime_cnfMatV E).comp' h1
  have hbV := (computableInPolyTime_cnfVecV E).comp' h1
  have hAW := (computableInPolyTime_cnfMatW E).comp' h1
  have hbW := (computableInPolyTime_cnfVecW E).comp' h1
  have hPU := (computableInPolyTime_matMulList E).comp'
    (((hnS.prod hkMsg).prod hnX).prod (hE1.prod hAU))
  have hqU := (computableInPolyTime_matVecMulList E).comp' ((hnS.prod hkMsg).prod (hE1.prod hbU))
  have hPV := (computableInPolyTime_matMulList E).comp'
    (((hnS.prod hkMsg).prod hnX).prod (hE1.prod hAV))
  have hqV := (computableInPolyTime_matVecMulList E).comp' ((hnS.prod hkMsg).prod (hE1.prod hbV))
  have hPW := (computableInPolyTime_matMulList E).comp'
    (((hnS.prod hkMsg).prod hnX).prod (hE1.prod hAW))
  have hqW := (computableInPolyTime_matVecMulList E).comp' ((hnS.prod hkMsg).prod (hE1.prod hbW))
  exact computableInPolyTime_of_fun_eq
    ((hnS.prod (hnX.prod hr0)).prod ((hZ2.prod ((hPU.prod hPV).prod hPW)).prod
      ((hqU.prod hqV).prod hqW)))
    fun _ => by unfold agMatVecsFn; rfl

/-- Polynomial-time computability of `agToMaxLinERaw`. -/
theorem computableInPolyTime_agToMaxLinERaw (Q : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × CNF ℕ => agToMaxLinERaw E Q p.1 p.2)
      (encPair encUnary (encCNFOver encUnary)) (encRawLinearSystem E) := by
  let eIn := encPair encUnary (encCNFOver encUnary)
  have hV : ComputableInPolyTime (fun p : ℕ × CNF ℕ => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hψ : ComputableInPolyTime (fun p : ℕ × CNF ℕ => p.2) eIn (encCNFOver encUnary) :=
    ComputableInPolyTime.snd _ _
  have hM : ComputableInPolyTime (fun p : ℕ × CNF ℕ => p.2.length) eIn encUnary :=
    (ComputableInPolyTime.length_list (encClause encUnary)).comp' hψ
  have hkMsg : ComputableInPolyTime (fun p : ℕ × CNF ℕ => p.1 + 2 * p.2.length) eIn encUnary :=
    ComputableInPolyTime.unary_add' hV (ComputableInPolyTime.unary_mul' (.const 2) hM)
  have hcode : ComputableInPolyTime (fun p : ℕ × CNF ℕ => buildAGCode E Q (p.1 + 2 * p.2.length))
      eIn (encPair (encMat E) (encMat E)) :=
    (computableInPolyTime_buildAGCode E Q).comp' hkMsg
  exact computableInPolyTime_of_fun_eq
    ((computableInPolyTime_agRowsRhs E).comp'
      ((computableInPolyTime_agMatVecs E).comp' (ComputableInPolyTime.id'.prod hcode)))
    fun ⟨_, _⟩ => rfl

end AGReductionTime

/-! ### 2. Polynomial-Time Degree-`8` Field Descent and Full Raw Reduction -/

/-- Polynomial-time computability of `fieldDescentRaw`. -/
theorem computableInPolyTime_fieldDescentRaw (F₀ E : Type) [Field F₀] [Fintype F₀] [DecidableEq F₀]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) :
    ComputableInPolyTime (fieldDescentRaw b)
      (encRawLinearSystem E) (encRawLinearSystem F₀) := by
  let eIn := encRawLinearSystem E
  let eLam := encFintypeFixed (Fin 8 → F₀)
  let eFin8 := encFintypeFixed (Fin 8)
  have hmE : ComputableInPolyTime (fun r : RawLinearSystem E => r.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hnE : ComputableInPolyTime (fun r : RawLinearSystem E => r.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hrowsE : ComputableInPolyTime (fun r : RawLinearSystem E => r.2.2.1) eIn (encMat E) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hrhsE : ComputableInPolyTime (fun r : RawLinearSystem E => r.2.2.2) eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _))
  have hdescCoeff : ComputableInPolyTime
      (fun q : (Fin 8 → F₀) × (E × Fin 8) => descCoeff b q.1 q.2.1 q.2.2)
      (encPair eLam (encPair (encE E) eFin8)) (encE F₀) := ComputableInPolyTime.of_finite _
  have hdescRhs : ComputableInPolyTime
      (fun q : (Fin 8 → F₀) × E => descRhs b q.1 q.2)
      (encPair eLam (encE E)) (encE F₀) := ComputableInPolyTime.of_finite _
  let eI := encPair eIn encUnary
  let eIL := encPair eI eLam
  let eILJ := encPair eIL encUnary
  have hblock : ComputableInPolyTime
      (fun q : ((RawLinearSystem E × ℕ) × (Fin 8 → F₀)) × ℕ =>
        (List.finRange 8).map fun s => descCoeff b q.1.2 (matGet q.1.1.1.2.2.1 q.1.1.2 q.2) s)
      eILJ (encVec F₀) :=
    ComputableInPolyTime.mapWithInput (.const (List.finRange 8)) (by
      have hq := ComputableInPolyTime.fst eILJ eFin8
      have hs := ComputableInPolyTime.snd eILJ eFin8
      have hlam := (ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hq)
      have hr := (ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hq))
      have hi := (ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.fst _ _).comp' hq))
      have hj := (ComputableInPolyTime.snd _ _).comp' hq
      have ha := (computableInPolyTime_matGet E).comp' (((hrowsE.comp' hr).prod hi).prod hj)
      exact hdescCoeff.comp' (hlam.prod (ha.prod hs)))
  have hrowIL : ComputableInPolyTime
      (fun q : (RawLinearSystem E × ℕ) × (Fin 8 → F₀) =>
        (List.range q.1.1.2.1).flatMap fun j =>
          (List.finRange 8).map fun s => descCoeff b q.2 (matGet q.1.1.2.2.1 q.1.2 j) s)
      eIL (encVec F₀) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp'
        (hnE.comp' ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))))
      hblock
  have hrowsF : ComputableInPolyTime
      (fun r : RawLinearSystem E =>
        (List.range r.1).flatMap fun i =>
          (functionalList F₀).map fun lam =>
            (List.range r.2.1).flatMap fun j =>
              (List.finRange 8).map fun s => descCoeff b lam (matGet r.2.2.1 i j) s)
      eIn (encMat F₀) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hmE)
      (ComputableInPolyTime.mapWithInput (.const (functionalList F₀)) hrowIL)
  have hrhsF : ComputableInPolyTime
      (fun r : RawLinearSystem E =>
        (List.range r.1).flatMap fun i =>
          (functionalList F₀).map fun lam => descRhs b lam (r.2.2.2.getD i 0))
      eIn (encVec F₀) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hmE)
      (ComputableInPolyTime.mapWithInput (.const (functionalList F₀)) (by
        have hlam := ComputableInPolyTime.snd eI eLam
        have hr := (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst eI eLam)
        have hi := (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst eI eLam)
        have hrhs_i := ComputableInPolyTime.listGetDWithInput (hrhsE.comp' hr) hi 0
        exact hdescRhs.comp' (hlam.prod hrhs_i)))
  have hmF := ComputableInPolyTime.unary_mul' hmE (.const (functionalList F₀).length)
  have hnF := ComputableInPolyTime.unary_mul' hnE (.const 8)
  exact computableInPolyTime_of_fun_eq (hmF.prod (hnF.prod (hrowsF.prod hrhsF)))
    fun ⟨_, _, _, _⟩ => rfl

/-- Polynomial-time computability of `cnfToGapMaxLinRaw`. -/
theorem computableInPolyTime_cnfToGapMaxLinRaw (F₀ E : Type) [Field F₀] [Fintype F₀]
    [DecidableEq F₀] [Field E] [Fintype E] [DecidableEq E] [Algebra F₀ E]
    (b : Module.Basis (Fin 8) F₀ E) (Q : ℕ) :
    ComputableInPolyTime (cnfToGapMaxLinRaw F₀ E b Q) encCNF (encRawLinearSystem F₀) := by
  have hempty : ComputableInPolyTime (List.isEmpty : CNF ℕ → Bool) encCNF encBool := by fun_prop
  have hany : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool := by
    fun_prop
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    CNF.computableInPolyTime_vars_length (encV := encNat) ComputableInPolyTime.id'
  have hcomp : ComputableInPolyTime (CNF.compact (V := ℕ)) encCNF (encCNFOver encUnary) :=
    CNF.isPolyTime_compact encNat
  have hmain := (computableInPolyTime_fieldDescentRaw F₀ E b).comp'
    ((computableInPolyTime_agToMaxLinERaw E Q).comp' (hV.prod hcomp))
  have htriv0 : ComputableInPolyTime
      (fun _ : CNF ℕ => ((1, (1, ([[0]], [0]))) : RawLinearSystem F₀))
      encCNF (encRawLinearSystem F₀) := .const _
  have htriv1 : ComputableInPolyTime
      (fun _ : CNF ℕ => ((1, (1, ([[0]], [1]))) : RawLinearSystem F₀))
      encCNF (encRawLinearSystem F₀) := .const _
  exact computableInPolyTime_of_fun_eq
    (ComputableInPolyTime.ite' hempty htriv0 (ComputableInPolyTime.ite' hany htriv1 hmain))
    fun _ => rfl

/-! ### 3. Universe-Polymorphic Transport and Main Reduction Theorem -/

private def mapLinearSystem {F₀ F : Type*} [Ring F₀] [Ring F] (e : F₀ ≃+* F)
    (I : LinearSystemInstance F₀) : LinearSystemInstance F where
  numEqs := I.numEqs
  numVars := I.numVars
  matrix := Matrix.of fun i j => e (I.matrix i j)
  rhs := fun i => e (I.rhs i)

private theorem hammingNorm_mapLinearSystem {F₀ F : Type*} [Ring F₀] [DecidableEq F₀]
    [Ring F] [DecidableEq F] (e : F₀ ≃+* F) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F₀) (rhs : Fin m → F₀) (x : Fin n → F) :
    hammingNorm ((Matrix.of fun i j => e (A i j)) *ᵥ x - fun i => e (rhs i)) =
      hammingNorm (A *ᵥ (fun j => e.symm (x j)) - rhs) := by
  simp only [hammingNorm]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hmap : ∑ j : Fin n, e (A i j) * x j - e (rhs i) =
      e (∑ j : Fin n, A i j * e.symm (x j) - rhs i) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [map_mul, e.apply_symm_apply]
  rw [hmap]
  exact ⟨fun h h0 => h (by rw [h0, map_zero]),
    fun h h0 => h (e.injective (h0.trans (map_zero e).symm))⟩

private theorem unsatCount_mapLinearSystem {F₀ F : Type*} [Ring F₀] [DecidableEq F₀]
    [Ring F] [DecidableEq F] (e : F₀ ≃+* F) (I : LinearSystemInstance F₀)
    (x : Fin (mapLinearSystem e I).numVars → F) :
    (mapLinearSystem e I).unsatCount x =
      I.unsatCount (fun j : Fin I.numVars => e.symm (x j)) := by
  rcases I with ⟨m, n, A, rhs⟩
  exact hammingNorm_mapLinearSystem e A rhs x

private theorem encList_map_comp {α : Type} {β : Type*} (enc : β ↪ List Bool)
    (f : α → β) (hf : Function.Injective f) :
    ∀ l : List α,
      encList enc (l.map f) =
        encList ⟨fun a => enc (f a), fun _ _ h => hf (enc.injective h)⟩ l
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, encList_cons, encList_map_comp enc f hf as]; rfl

/-- **Constructive Proof of the Bitansky–Harsha–Ishai–Rothblum–Wu Reduction:**
for every finite field `F : Type*` and variable-occurrence bound `C : ℕ`, there exist explicit
constants `0 < s < c < 1`, `K : ℕ`, and a polynomial-time reduction `f` from bounded-occurrence
`3`-SAT to `GapMaxLin F c s` with linear variable and equation counts (`1 ≤ m' ≤ K * n + K` and
`n' ≤ K * n + K`), proved strictly under standard Lean axioms. -/
theorem bitanskyEtAl_boundedOccThreeSAT_to_gapMaxLin_proved
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (C : ℕ) :
    ∃ (c s : ℝ) (hcs : s ≤ c) (K : ℕ) (f : CNF ℕ → LinearSystemInstance F),
      0 < s ∧ s < c ∧ c < 1 ∧
      ComputableInPolyTime f encCNF (encLinearSystemInstance F) ∧
      ∀ φ : CNF ℕ, (∀ cl ∈ φ, cl.length ≤ 3) → (∀ v, φ.occurrences v ≤ C) →
        1 ≤ (f φ).numEqs ∧
        (f φ).numVars ≤ K * φ.numVars + K ∧
        (f φ).numEqs ≤ K * φ.numVars + K ∧
        (φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).yes) ∧
        (¬ φ.Satisfiable → f φ ∈ (GapMaxLin F c s hcs).no) := by
  obtain ⟨p, _, r, hp, hcardF⟩ := FiniteField.card' F
  have _ : Fact p.Prime := ⟨hp⟩
  let F₀ : Type := GaloisField p r
  let _ : Fintype F₀ := Fintype.ofFinite F₀
  let _ : DecidableEq F₀ := Classical.decEq F₀
  have hcardF₀ : Fintype.card F₀ = p ^ (r : ℕ) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p r r.ne_zero
  let e : F₀ ≃+* F := FiniteField.ringEquivOfCardEq (hcardF₀.trans hcardF.symm)
  let E : Type := GSConstField F₀
  let _ : Finite E := finite_gsConstField F₀
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  let Q : ℕ := Fintype.card F₀ ^ 4
  have hQ : 16 ≤ Q := by
    have h2 : 2 ≤ Fintype.card F₀ := Fintype.one_lt_card
    have : 2 ^ 4 ≤ Fintype.card F₀ ^ 4 := Nat.pow_le_pow_left h2 4
    omega
  have hcardE : Fintype.card E = Q ^ 2 := card_gsConstField F₀
  let b : Module.Basis (Fin 8) F₀ E :=
    Module.finBasisOfFinrankEq F₀ E (finrank_gsConstField F₀)
  obtain ⟨c, s, hcs, K, hs0, hsc, hc1, hspec⟩ :=
    cnfToGapMaxLin_spec F₀ E b hQ hcardE C
  let f : CNF ℕ → LinearSystemInstance F := fun φ =>
    mapLinearSystem e (cnfToGapMaxLin F₀ E b Q φ)
  have hf_poly : ComputableInPolyTime f encCNF (encLinearSystemInstance F) := by
    let encF0ViaF : F₀ ↪ List Bool :=
      ⟨fun a => encFintypeFixed F (e a), fun _ _ h => e.injective ((encFintypeFixed F).injective h)⟩
    have hid_enc : ComputableInPolyTime (id : F₀ → F₀) (encFintypeFixed F₀) encF0ViaF :=
      ComputableInPolyTime.of_finite _
    have hraw0 := computableInPolyTime_cnfToGapMaxLinRaw F₀ E b Q
    have hm := (ComputableInPolyTime.fst _ _).comp' hraw0
    have hn := (ComputableInPolyTime.fst _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hraw0)
    have hrows0 := (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hraw0))
    have hrhs0 := (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp' ((ComputableInPolyTime.snd _ _).comp' hraw0))
    have hrows_enc : ComputableInPolyTime (fun φ => (cnfToGapMaxLinRaw F₀ E b Q φ).2.2.1)
        encCNF (encList (encList encF0ViaF)) :=
      computableInPolyTime_of_fun_eq
        ((ComputableInPolyTime.map (ComputableInPolyTime.map hid_enc)).comp' hrows0)
        fun φ => by simp
    have hrhs_enc : ComputableInPolyTime (fun φ => (cnfToGapMaxLinRaw F₀ E b Q φ).2.2.2)
        encCNF (encList encF0ViaF) :=
      computableInPolyTime_of_fun_eq ((ComputableInPolyTime.map hid_enc).comp' hrhs0)
        fun φ => by simp
    let encRawViaF : RawLinearSystem F₀ ↪ List Bool :=
      encPair encUnary (encPair encUnary
        (encPair (encList (encList encF0ViaF)) (encList encF0ViaF)))
    have hraw_via : ComputableInPolyTime (cnfToGapMaxLinRaw F₀ E b Q) encCNF encRawViaF :=
      hm.prod (hn.prod (hrows_enc.prod hrhs_enc))
    refine hraw_via.of_enc_eq fun φ => ?_
    obtain ⟨hmat, hrhs⟩ := cnfToGapMaxLinRaw_dims F₀ E b Q φ
    have htoRaw0 := rawToLinearSystem_toRaw (cnfToGapMaxLinRaw F₀ E b Q φ) hmat hrhs
    have htoRawF : (f φ).toRaw =
        ((cnfToGapMaxLinRaw F₀ E b Q φ).1,
          ((cnfToGapMaxLinRaw F₀ E b Q φ).2.1,
            ((cnfToGapMaxLinRaw F₀ E b Q φ).2.2.1.map fun row => row.map e,
              (cnfToGapMaxLinRaw F₀ E b Q φ).2.2.2.map e))) := by
      have h1 : (f φ).toRaw =
          ((cnfToGapMaxLin F₀ E b Q φ).toRaw.1,
            ((cnfToGapMaxLin F₀ E b Q φ).toRaw.2.1,
              ((cnfToGapMaxLin F₀ E b Q φ).toRaw.2.2.1.map fun row => row.map e,
                (cnfToGapMaxLin F₀ E b Q φ).toRaw.2.2.2.map e))) := by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
        · simp [f, mapLinearSystem, LinearSystemInstance.toRaw_rows, List.map_ofFn,
            Function.comp_def]
          rfl
        · simp [f, mapLinearSystem, LinearSystemInstance.toRaw_rhs, List.map_ofFn,
            Function.comp_def]
      rw [h1]
      change _ = _
      have hrawEq : (cnfToGapMaxLin F₀ E b Q φ).toRaw = cnfToGapMaxLinRaw F₀ E b Q φ := htoRaw0
      rw [hrawEq]
    rw [encLinearSystemInstance_apply, htoRawF, encRawLinearSystem_apply]
    dsimp only [encRawViaF, encPair_apply]
    have hrows_eq : encList (encList (encFintypeFixed F))
        ((cnfToGapMaxLinRaw F₀ E b Q φ).2.2.1.map fun row => row.map e) =
        encList (encList encF0ViaF) (cnfToGapMaxLinRaw F₀ E b Q φ).2.2.1 := by
      have hinner : ∀ l : List (List F₀),
          encList (encList (encFintypeFixed F)) (l.map fun row => row.map e) =
            encList (encList encF0ViaF) l := by
        intro l
        induction l with
        | nil => rfl
        | cons row rs ih =>
          simp only [List.map_cons, encList_cons, ih,
            encList_map_comp (encFintypeFixed F) e e.injective row]
          rfl
      exact hinner _
    have hrhs_eq : encList (encFintypeFixed F) ((cnfToGapMaxLinRaw F₀ E b Q φ).2.2.2.map e) =
        encList encF0ViaF (cnfToGapMaxLinRaw F₀ E b Q φ).2.2.2 :=
      encList_map_comp (encFintypeFixed F) e e.injective _
    rw [hrows_eq, hrhs_eq]
  refine ⟨c, s, hcs, K, f, hs0, hsc, hc1, hf_poly, fun φ h3 hocc => ?_⟩
  obtain ⟨h1, h2, h3', hyes, hno⟩ := hspec φ h3 hocc
  refine ⟨h1, h2, h3', fun hsat => ?_, fun hnsat => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := mem_yes_gapMaxLin_iff.mp (hyes hsat)
    refine mem_yes_gapMaxLin_iff.mpr ⟨fun j => e (x₀ j), ?_⟩
    dsimp only [f]
    rw [unsatCount_mapLinearSystem]
    have hinv : (fun j => e.symm (e (x₀ j))) = x₀ := by ext j; exact e.symm_apply_apply _
    rw [hinv]; exact hx₀
  · refine mem_no_gapMaxLin_iff.mpr fun x => ?_
    dsimp only [f]
    rw [unsatCount_mapLinearSystem]
    exact mem_no_gapMaxLin_iff.mp (hno hnsat) (fun j => e.symm (x j))

end PaperLib.Computability
