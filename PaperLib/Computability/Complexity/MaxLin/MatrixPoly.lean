module

public import PaperLib.Computability.Complexity.MaxLin.Defs
public import PaperLib.Computability.Complexity.MaxLin.LinearAlgebra

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-Time Computability of Finite-Field Matrix Operations

This module proves `Turing.MultiTapeTM.ComputableInPolyTime` for the finite-field linear algebra
routines defined in `PaperLib.Computability.Complexity.MaxLin.LinearAlgebra`: `matGet`, `vecScale`,
`vecSubScale`, `listSwap`, `gjStep`, `gaussJordan`, `identityMatList`, `matTranspose`,
`kernelBasis`, `extendToBasis`, `invertMatrix`, and `rightInverse`.

## Main results

* `PaperLib.Computability.computableInPolyTime_gaussJordan`
* `PaperLib.Computability.computableInPolyTime_kernelBasis`
* `PaperLib.Computability.computableInPolyTime_extendToBasis`
* `PaperLib.Computability.computableInPolyTime_invertMatrix`
* `PaperLib.Computability.computableInPolyTime_rightInverse`

## References

* Joachim von zur Gathen and Jürgen Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge
  University Press, 2013, Chapter 2.
-/

public section

open Turing.MultiTapeTM
open PaperLib.Computability.TruncatedSeries
open scoped BigOperators Matrix

namespace PaperLib.Computability

/-! ### 4. Polynomial-Time Computability Proofs -/

section PolyTimePrimitives

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

omit [Field E] in
theorem length_encMat {m w : ℕ} {M : List (List E)} (hdim : MatDims m w M) :
    (encMat E M).length = m * (2 * (w * (2 * Fintype.card E + 1)) + 1) := by
  rw [length_encMat_of_all E hdim.2, hdim.1]

theorem computableInPolyTime_matGet :
    ComputableInPolyTime (fun p : (List (List E) × ℕ) × ℕ => matGet p.1.1 p.1.2 p.2)
      (encPair (encPair (encMat E) encUnary) encUnary) (encE E) := by
  let eIn := encPair (encPair (encMat E) encUnary) encUnary
  have hM : ComputableInPolyTime (fun p : (List (List E) × ℕ) × ℕ => p.1.1) eIn (encMat E) :=
    (ComputableInPolyTime.fst (encMat E) encUnary).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun p : (List (List E) × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd (encMat E) encUnary).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : (List (List E) × ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hrow : ComputableInPolyTime (fun p : (List (List E) × ℕ) × ℕ => p.1.1.getD p.1.2 [])
      eIn (encVec E) :=
    ComputableInPolyTime.listGetDWithInput hM hi []
  exact ComputableInPolyTime.listGetDWithInput hrow hj 0

theorem computableInPolyTime_vecScale :
    ComputableInPolyTime (fun p : E × List E => vecScale p.1 p.2)
      (encPair (encE E) (encVec E)) (encVec E) := by
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd (encE E) (encVec E))
    ((computableInPolyTime_fieldMul E).comp'
      (((ComputableInPolyTime.fst (encE E) (encVec E)).comp' (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))

theorem computableInPolyTime_vecSubScale :
    ComputableInPolyTime (fun p : (E × List E) × List E => vecSubScale p.1.1 p.1.2 p.2)
      (encPair (encPair (encE E) (encVec E)) (encVec E)) (encVec E) := by
  let eIn := encPair (encPair (encE E) (encVec E)) (encVec E)
  have hs : ComputableInPolyTime (fun p : (E × List E) × List E => p.1.1) eIn (encE E) :=
    (ComputableInPolyTime.fst (encE E) (encVec E)).comp' (ComputableInPolyTime.fst _ _)
  have hu : ComputableInPolyTime (fun p : (E × List E) × List E => p.1.2) eIn (encVec E) :=
    (ComputableInPolyTime.snd (encE E) (encVec E)).comp' (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime (fun p : (E × List E) × List E => p.2) eIn (encVec E) :=
    ComputableInPolyTime.snd _ _
  have hzip : ComputableInPolyTime (fun p : (E × List E) × List E => p.1.2.zip p.2)
      eIn (encList (encPair (encE E) (encE E))) :=
    (ComputableInPolyTime.zip (encE E) (encE E)).comp' (hu.prod hv)
  have hfn : ComputableInPolyTime (fun q : E × (E × E) => q.2.1 - q.1 * q.2.2)
      (encPair (encE E) (encPair (encE E) (encE E))) (encE E) :=
    ComputableInPolyTime.of_finite _
  exact ComputableInPolyTime.mapWithInput hzip
    (hfn.comp' ((hs.comp' (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))

theorem computableInPolyTime_listSwap {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (List α × ℕ) × ℕ => listSwap p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encA) encUnary) encUnary) (encList encA) := by
  let eIn := encPair (encPair (encList encA) encUnary) encUnary
  have hl : ComputableInPolyTime (fun p : (List α × ℕ) × ℕ => p.1.1) eIn (encList encA) :=
    (ComputableInPolyTime.fst (encList encA) encUnary).comp' (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun p : (List α × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd (encList encA) encUnary).comp' (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : (List α × ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hzi : ComputableInPolyTime (fun p : (List α × ℕ) × ℕ => p.1.1.zipIdx)
      eIn (encList (encPair encA encUnary)) :=
    (ComputableInPolyTime.zipIdx encA).comp' hl
  let eBody := encPair eIn (encPair encA encUnary)
  have hL : ComputableInPolyTime (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => q.1.1.1)
      eBody (encList encA) :=
    hl.comp' (ComputableInPolyTime.fst _ _)
  have hI : ComputableInPolyTime (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => q.1.1.2) eBody encUnary :=
    hi.comp' (ComputableInPolyTime.fst _ _)
  have hJ : ComputableInPolyTime (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => q.1.2) eBody encUnary :=
    hj.comp' (ComputableInPolyTime.fst _ _)
  have hP1 : ComputableInPolyTime (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => q.2.1) eBody encA :=
    (ComputableInPolyTime.fst encA encUnary).comp' (ComputableInPolyTime.snd _ _)
  have hP2 : ComputableInPolyTime (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => q.2.2) eBody encUnary :=
    (ComputableInPolyTime.snd encA encUnary).comp' (ComputableInPolyTime.snd _ _)
  have hdrop_headD : ∀ (l : List α) (k : ℕ) (d : α), (l.drop k).headD d = l.getD k d := by
    intro l k d
    by_cases hk : k < l.length
    · simp [List.getD_eq_getElem?_getD, List.head?_drop,
        List.getElem?_eq_getElem hk]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk),
        List.drop_of_length_le (Nat.le_of_not_lt hk)]
  have hgetJ : ComputableInPolyTime
      (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => q.1.1.1.getD q.1.2 q.2.1)
      eBody encA := by
    have h := ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listDropWithInput hL hJ) hP1
    convert h using 1
    ext q
    exact (hdrop_headD _ _ _).symm
  have hgetI : ComputableInPolyTime
      (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => q.1.1.1.getD q.1.1.2 q.2.1)
      eBody encA := by
    have h := ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.listDropWithInput hL hI) hP1
    convert h using 1
    ext q
    exact (hdrop_headD _ _ _).symm
  have hcond1 : ComputableInPolyTime (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => decide (q.2.2 =
    q.1.1.2))
      eBody encBool :=
    ComputableInPolyTime.decide_eq' hP2 hI
  have hcond2 : ComputableInPolyTime (fun q : ((List α × ℕ) × ℕ) × (α × ℕ) => decide (q.2.2 =
    q.1.2))
      eBody encBool :=
    ComputableInPolyTime.decide_eq' hP2 hJ
  exact ComputableInPolyTime.mapWithInput hzi
    (ComputableInPolyTime.ite_decide hcond1 hgetJ
      (ComputableInPolyTime.ite_decide hcond2 hgetI hP1))

/-- Polynomial-time computability of `gjStep`. -/
theorem computableInPolyTime_gjStep :
    ComputableInPolyTime (fun p : (List ℕ × List (List E)) × ℕ => gjStep p.1 p.2)
      (encPair (encPair (encList encUnary) (encMat E)) encUnary)
      (encPair (encList encUnary) (encMat E)) := by
  let eSt := encPair (encList encUnary) (encMat E)
  let eIn := encPair eSt encUnary
  have hpivs : ComputableInPolyTime (fun p : (List ℕ × List (List E)) × ℕ => p.1.1)
      eIn (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hrows : ComputableInPolyTime (fun p : (List ℕ × List (List E)) × ℕ => p.1.2) eIn (encMat E)
    :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcol : ComputableInPolyTime (fun p : (List ℕ × List (List E)) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hpRow : ComputableInPolyTime (fun p : (List ℕ × List (List E)) × ℕ => p.1.1.length)
      eIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hpivs
  have hzi : ComputableInPolyTime (fun p : (List ℕ × List (List E)) × ℕ => p.1.2.zipIdx)
      eIn (encList (encPair (encVec E) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encVec E)).comp hrows
  -- `cand` via `findWithInput`!
  let eFind := encPair eIn (encPair (encVec E) encUnary)
  have hge : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) => decide (q.1.1.1.length ≤ q.2.2))
      eFind encBool := by
    have h1 := hpRow.comp (ComputableInPolyTime.fst eIn (encPair (encVec E) encUnary))
    have h2 := (ComputableInPolyTime.snd (encVec E) encUnary).comp
      (ComputableInPolyTime.snd eIn _)
    exact (ComputableInPolyTime.unary_le).comp (h1.prod h2)
  have hnz : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) => decide (q.2.1.getD q.1.2 0 ≠ 0))
      eFind encBool := by
    have hv := (ComputableInPolyTime.fst (encVec E) encUnary).comp
      (ComputableInPolyTime.snd eIn _)
    have hc := hcol.comp (ComputableInPolyTime.fst eIn (encPair (encVec E) encUnary))
    exact ComputableInPolyTime.decide_ne
      (ComputableInPolyTime.listGetDWithInput hv hc 0) (.const 0)
  have hpred : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) =>
        decide (q.1.1.1.length ≤ q.2.2 ∧ q.2.1.getD q.1.2 0 ≠ 0))
      eFind encBool := by
    have hband := ComputableInPolyTime.bool_and' hge hnz
    convert hband using 1
  have hcand : ComputableInPolyTime
      (fun p : (List ℕ × List (List E)) × ℕ =>
        p.1.2.zipIdx.find? fun q => decide (p.1.1.length ≤ q.2 ∧ q.1.getD p.2 0 ≠ 0))
      eIn (encOption (encPair (encVec E) encUnary)) :=
    ComputableInPolyTime.findWithInput hzi hpred
  -- Branch when `cand = some p`: compute `swapped`, `normPiv`, `newRows`, and `(pivCols ++ [col],
  -- newRows)`!
  let eSome := encPair eIn (encPair (encVec E) encUnary)
  have hswapped : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) =>
        listSwap q.1.1.2 q.1.1.1.length q.2.2) eSome (encMat E) :=
    (computableInPolyTime_listSwap (encVec E)).comp
      (((hrows.comp (ComputableInPolyTime.fst _ _)).prod
        (hpRow.comp (ComputableInPolyTime.fst _ _))).prod
        ((ComputableInPolyTime.snd (encVec E) encUnary).comp (ComputableInPolyTime.snd _ _)))
  have hpiv : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) =>
        (listSwap q.1.1.2 q.1.1.1.length q.2.2).getD q.1.1.1.length []) eSome (encVec E) :=
    ComputableInPolyTime.listGetDWithInput hswapped (hpRow.comp (ComputableInPolyTime.fst _ _)) []
  have hinvVal : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) =>
        (((listSwap q.1.1.2 q.1.1.1.length q.2.2).getD q.1.1.1.length []).getD q.1.2 0)⁻¹)
      eSome (encE E) :=
    (computableInPolyTime_fieldInv E).comp
      (ComputableInPolyTime.listGetDWithInput hpiv (hcol.comp (ComputableInPolyTime.fst _ _)) 0)
  have hnormPiv : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) =>
        vecScale (((listSwap q.1.1.2 q.1.1.1.length q.2.2).getD q.1.1.1.length []).getD q.1.2 0)⁻¹
          ((listSwap q.1.1.2 q.1.1.1.length q.2.2).getD q.1.1.1.length [])) eSome (encVec E) :=
    (computableInPolyTime_vecScale E).comp (hinvVal.prod hpiv)
  have hsw_zi : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) =>
        (listSwap q.1.1.2 q.1.1.1.length q.2.2).zipIdx)
      eSome (encList (encPair (encVec E) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encVec E)).comp hswapped
  let eRowMap := encPair eSome (encPair (encVec E) encUnary)
  have hrow_eq : ComputableInPolyTime
      (fun r : (((List ℕ × List (List E)) × ℕ) × (List E × ℕ)) × (List E × ℕ) =>
        decide (r.2.2 = r.1.1.1.1.length)) eRowMap encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.snd (encVec E) encUnary).comp (ComputableInPolyTime.snd _ _))
      ((hpRow.comp (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _))
  have hrow_sub : ComputableInPolyTime
      (fun r : (((List ℕ × List (List E)) × ℕ) × (List E × ℕ)) × (List E × ℕ) =>
        vecSubScale (r.2.1.getD r.1.1.2 0) r.2.1
          (vecScale (((listSwap r.1.1.1.2 r.1.1.1.1.length r.1.2.2).getD
              r.1.1.1.1.length []).getD r.1.1.2 0)⁻¹
            ((listSwap r.1.1.1.2 r.1.1.1.1.length r.1.2.2).getD r.1.1.1.1.length [])))
      eRowMap (encVec E) := by
    have hr1 : ComputableInPolyTime
        (fun r : (((List ℕ × List (List E)) × ℕ) × (List E × ℕ)) × (List E × ℕ) => r.2.1)
        eRowMap (encVec E) :=
      (ComputableInPolyTime.fst (encVec E) encUnary).comp (ComputableInPolyTime.snd _ _)
    have hcoeff : ComputableInPolyTime
        (fun r : (((List ℕ × List (List E)) × ℕ) × (List E × ℕ)) × (List E × ℕ) =>
          r.2.1.getD r.1.1.2 0)
        eRowMap (encE E) :=
      ComputableInPolyTime.listGetDWithInput hr1
        ((hcol.comp (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)) 0
    exact (computableInPolyTime_vecSubScale E).comp
      ((hcoeff.prod hr1).prod (hnormPiv.comp (ComputableInPolyTime.fst _ _)))
  have hnewRows : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) =>
        (listSwap q.1.1.2 q.1.1.1.length q.2.2).zipIdx.map fun r =>
          if r.2 = q.1.1.1.length then
            vecScale
              (((listSwap q.1.1.2 q.1.1.1.length q.2.2).getD q.1.1.1.length []).getD q.1.2 0)⁻¹
              ((listSwap q.1.1.2 q.1.1.1.length q.2.2).getD q.1.1.1.length [])
          else
            vecSubScale (r.1.getD q.1.2 0) r.1
              (vecScale
                (((listSwap q.1.1.2 q.1.1.1.length q.2.2).getD q.1.1.1.length []).getD q.1.2 0)⁻¹
                ((listSwap q.1.1.2 q.1.1.1.length q.2.2).getD q.1.1.1.length [])))
      eSome (encMat E) :=
    ComputableInPolyTime.mapWithInput hsw_zi
      (ComputableInPolyTime.ite_decide hrow_eq
        (hnormPiv.comp' (ComputableInPolyTime.fst _ _)) hrow_sub)
  have hnewPivs : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) => q.1.1.1 ++ [q.1.2])
      eSome (encList encUnary) :=
    (ComputableInPolyTime.listAppend encUnary).comp'
      ((hpivs.comp' (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.cons encUnary).comp'
          ((hcol.comp' (ComputableInPolyTime.fst _ _)).prod (.const []))))
  let someFn (p : (List ℕ × List (List E)) × ℕ) (cand : List E × ℕ) :
      List ℕ × List (List E) :=
    (p.1.1 ++ [p.2],
      (listSwap p.1.2 p.1.1.length cand.2).zipIdx.map fun r =>
        if r.2 = p.1.1.length then
          vecScale
            (((listSwap p.1.2 p.1.1.length cand.2).getD p.1.1.length []).getD p.2 0)⁻¹
            ((listSwap p.1.2 p.1.1.length cand.2).getD p.1.1.length [])
        else
          vecSubScale (r.1.getD p.2 0) r.1
            (vecScale
              (((listSwap p.1.2 p.1.1.length cand.2).getD p.1.1.length []).getD p.2 0)⁻¹
              ((listSwap p.1.2 p.1.1.length cand.2).getD p.1.1.length [])))
  have hsomeBranch : ComputableInPolyTime
      (fun q : ((List ℕ × List (List E)) × ℕ) × (List E × ℕ) => someFn q.1 q.2)
      eSome eSt :=
    hnewPivs.prod hnewRows
  have hres :=
    ComputableInPolyTime.optionElimWithInput hcand (ComputableInPolyTime.fst _ _) hsomeBranch
  convert hres using 1
  funext p
  dsimp only [someFn]
  cases h : p.1.2.zipIdx.find? (fun q => decide (p.1.1.length ≤ q.2 ∧ q.1.getD p.2 0 ≠ 0)) with
  | none => rw [gjStep_of_find_none h]; rfl
  | some q => rw [gjStep_of_find_some h]; rfl

/-- Polynomial-time computability of `gaussJordan`. -/
theorem computableInPolyTime_gaussJordan :
    ComputableInPolyTime (fun p : ℕ × List (List E) => gaussJordan p.1 p.2)
      (encPair encUnary (encMat E)) (encPair (encList encUnary) (encMat E)) := by
  let eIn := encPair encUnary (encMat E)
  let eSt := encPair (encList encUnary) (encMat E)
  have hn : ComputableInPolyTime (fun p : ℕ × List (List E) => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hrows : ComputableInPolyTime (fun p : ℕ × List (List E) => p.2) eIn (encMat E) :=
    ComputableInPolyTime.snd _ _
  have hrange : ComputableInPolyTime (fun p : ℕ × List (List E) => List.range p.1)
      eIn (encList encUnary) :=
    (ComputableInPolyTime.range).comp hn
  have hinit : ComputableInPolyTime (fun p : ℕ × List (List E) => (([] : List ℕ), p.2)) eIn eSt :=
    (ComputableInPolyTime.const ([] : List ℕ)).prod hrows
  -- In `gjStep`, each row's length never increases (in fact `vecSubScale` has length `min ≤`,
  -- `vecScale` has same length, `listSwap` preserves row lengths, and `pivCols` adds at most 1
  -- element `col ≤ p.1`), so we bound the state size via `maxRowLen`.
  let maxRowLen (rows : List (List E)) : ℕ := rows.foldl (fun acc r => max acc r.length) 0
  have hmax_le : ∀ (rows : List (List E)) (r : List E), r ∈ rows → r.length ≤ maxRowLen rows := by
    intro rows
    have hfold : ∀ (l : List (List E)) (a : ℕ), a ≤ l.foldl (fun acc r => max acc r.length) a ∧
        ∀ r ∈ l, r.length ≤ l.foldl (fun acc r => max acc r.length) a := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a
        obtain ⟨h1, h2⟩ := ih (max a x.length)
        refine ⟨(le_max_left a x.length).trans h1, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hxs
        · exact (le_max_right a r.length).trans h1
        · exact h2 r hxs
    exact (hfold rows 0).2
  have hgj_inv : ∀ (_rows : List (List E)) (M_len W_len col : ℕ) (pivs : List ℕ)
    (cur : List (List E)),
      cur.length = M_len → (∀ r ∈ cur, r.length ≤ W_len) →
      (gjStep (pivs, cur) col).2.length = M_len ∧
        (∀ r ∈ (gjStep (pivs, cur) col).2, r.length ≤ W_len) ∧
        (gjStep (pivs, cur) col).1.length ≤ pivs.length + 1 ∧
        (∀ c ∈ (gjStep (pivs, cur) col).1, c ≤ max col (pivs.foldl max 0)) := by
    intro _ M_len W_len col pivs cur hcl hcw
    have hfm : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
      intro l; induction l with
      | nil => intro a; exact ⟨le_rfl, fun _ h => nomatch h⟩
      | cons y ys ih =>
        intro a; obtain ⟨h1, h2⟩ := ih (max a y)
        refine ⟨(le_max_left a y).trans h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hys
        · exact (le_max_right a x).trans h1
        · exact h2 x hys
    cases hfind : cur.zipIdx.find? (fun p => decide (pivs.length ≤ p.2 ∧ p.1.getD col 0 ≠ 0)) with
    | none =>
      rw [gjStep_of_find_none hfind]
      exact ⟨hcl, hcw, Nat.le_succ _, fun c hc => ((hfm pivs 0).2 c hc).trans (le_max_right _ _)⟩
    | some p =>
      rw [gjStep_of_find_some hfind]
      have hmem_zip : ∀ {l : List (List E)} {q : List E × ℕ}, q ∈ l.zipIdx → q.1 ∈ l := by
        intro l q hq; obtain ⟨k, hk, hkq⟩ := List.mem_iff_getElem.mp hq
        simp only [List.length_zipIdx] at hk; simp only [List.getElem_zipIdx, zero_add] at hkq
        rw [← congrArg Prod.fst hkq]; exact List.getElem_mem _
      have hsw_w : ∀ r ∈ listSwap cur pivs.length p.2, r.length ≤ W_len := by
        intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        have hq1 := hmem_zip hq
        have hget : ∀ idx, (cur.getD idx q.1).length ≤ W_len := fun idx => by
          rw [List.getD_eq_getElem?_getD]
          cases h : cur[idx]? with
          | none => exact hcw q.1 hq1
          | some x => exact hcw x (List.mem_of_getElem? h)
        split_ifs <;> first | exact hget _ | exact hcw q.1 hq1
      have hpiv_le : ((listSwap cur pivs.length p.2).getD pivs.length []).length ≤ W_len := by
        rw [List.getD_eq_getElem?_getD]
        cases h : (listSwap cur pivs.length p.2)[pivs.length]? with
        | none => simp
        | some x => exact hsw_w x (List.mem_of_getElem? h)
      refine ⟨by simp [length_listSwap, hcl], fun r hr => ?_, by simp, fun c hc => ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        split_ifs
        · simpa [length_vecScale] using hpiv_le
        · rw [length_vecSubScale]; exact (Nat.min_le_left _ _).trans (hsw_w q.1 (hmem_zip hq))
      · rcases List.mem_append.mp hc with hc' | hc'
        · exact ((hfm pivs 0).2 c hc').trans (le_max_right _ _)
        · rw [List.mem_singleton.mp hc']; exact le_max_left _ _
  -- Bound encoding length of `(pivs, cur)` using `p.1` and `(encMat E p.2).length`!
  have hmat_enc_le : ∀ (cur : List (List E)) (M_len W_len : ℕ),
      cur.length = M_len → (∀ r ∈ cur, r.length ≤ W_len) →
      (encMat E cur).length ≤ M_len * (2 * (W_len * (2 * Fintype.card E + 1)) + 1) := by
    intro cur
    induction cur with
    | nil => intro M_len _ h _; subst h; rw [length_encMat_nil]; exact Nat.zero_le _
    | cons r rs ih =>
      intro M_len W_len hlen hw
      cases M_len with
      | zero => simp at hlen
      | succ m =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have h1 := ih m W_len hlen fun x hx => hw x (List.mem_cons_of_mem _ hx)
        have h2 := hw r List.mem_cons_self
        rw [length_encMat_cons E r rs]
        have hmul : r.length * (2 * Fintype.card E + 1) ≤ W_len * (2 * Fintype.card E + 1) :=
          Nat.mul_le_mul_right _ h2
        rw [Nat.add_mul, one_mul]
        omega
  have hpiv_enc_le : ∀ (pivs : List ℕ) (K B : ℕ),
      pivs.length ≤ K → (∀ c ∈ pivs, c ≤ B) →
      (encList encUnary pivs).length ≤ K * (2 * B + 1) := by
    intro pivs
    induction pivs with
    | nil => intro _ _ _ _; simp
    | cons a as ih =>
      intro K B hlen hbd
      cases K with
      | zero => simp at hlen
      | succ k =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
        have h1 := ih k B hlen fun c hc => hbd c (List.mem_cons_of_mem _ hc)
        have h2 := hbd a List.mem_cons_self
        simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
          List.length_replicate]
        rw [Nat.add_mul, one_mul]
        omega
  -- Every input `p` has `p.1 ≤ (eIn p).length`, `p.2.length ≤ (eIn p).length`, and `maxRowLen p.2 ≤
  -- (eIn p).length`!
  let sizeFn : ℕ × List (List E) → ℕ := fun p =>
    2 * (p.1 * (2 * p.1 + 1)) + 1 +
      p.2.length * (2 * (maxRowLen p.2 * (2 * Fintype.card E + 1)) + 1)
  have hsize_poly : PolyBounded (fun p => (eIn p).length) sizeFn := by
    have hp1 : PolyBounded (fun p : ℕ × List (List E) => (eIn p).length) (fun p => p.1) :=
      hn.polyBounded
    have hMlen : PolyBounded (fun p : ℕ × List (List E) => (eIn p).length) (fun p => p.2.length) :=
      ((ComputableInPolyTime.length_list (encVec E)).comp hrows).polyBounded
    have hmaxW : PolyBounded (fun p : ℕ × List (List E) => (eIn p).length) (fun p => maxRowLen p.2)
      := by
      refine PolyBounded.self.mono fun p => ?_
      -- Every row's length is `≤ (encMat E p.2).length ≤ (eIn p).length`!
      have hle_mat : maxRowLen p.2 ≤ (encMat E p.2).length := by
        have hfold : ∀ (l : List (List E)) (a : ℕ), a ≤ (encMat E p.2).length →
            (∀ r ∈ l, r.length ≤ (encMat E p.2).length) →
            l.foldl (fun acc r => max acc r.length) a ≤ (encMat E p.2).length := by
          intro l
          induction l with
          | nil => intro a ha _; exact ha
          | cons r rs ih =>
            intro a ha hr
            exact ih (max a r.length) (max_le ha (hr r List.mem_cons_self))
              fun x hx => hr x (List.mem_cons_of_mem _ hx)
        refine hfold p.2 0 (Nat.zero_le _) fun r hr => ?_
        have hmem_le : ∀ (l : List (List E)), ∀ r ∈ l, r.length ≤ (encMat E l).length := by
          intro l
          induction l with
          | nil => intro _ h; cases h
          | cons x xs ih =>
            intro r hr
            rw [length_encMat_cons E x xs]
            rcases List.mem_cons.mp hr with rfl | hxs
            · have hpos : 1 ≤ 2 * Fintype.card E + 1 := by omega
              calc r.length ≤ r.length * (2 * Fintype.card E + 1) := Nat.le_mul_of_pos_right _ hpos
                _ ≤ _ := by omega
            · exact (ih r hxs).trans (Nat.le_add_left _ _)
        exact hmem_le p.2 r hr
      exact hle_mat.trans (by simp [eIn])
    -- Compose `PolyBounded` arithmetically!
    have hA : PolyBounded (fun p : ℕ × List (List E) => (eIn p).length)
        (fun p => 2 * (p.1 * (2 * p.1 + 1)) + 1) :=
      ((PolyBounded.const 2).mul
        (hp1.mul (((PolyBounded.const 2).mul hp1).add (.const 1)))).add (.const 1)
    have hB : PolyBounded (fun p : ℕ × List (List E) => (eIn p).length)
        (fun p => p.2.length * (2 * (maxRowLen p.2 * (2 * Fintype.card E + 1)) + 1)) :=
      hMlen.mul (((PolyBounded.const 2).mul (hmaxW.mul (.const _))).add (.const 1))
    exact hA.add hB
  refine (ComputableInPolyTime.foldl_spec hrange hinit (computableInPolyTime_gjStep E)
    (fun p consumed st =>
      st.2.length = p.2.length ∧ (∀ r ∈ st.2, r.length ≤ maxRowLen p.2) ∧
      st.1.length ≤ consumed.length ∧ (∀ c ∈ st.1, c ≤ p.1))
    (fun x => ⟨rfl, hmax_le x.2, by simp, by simp⟩)
    (fun p consumed st col hpref ⟨h1, h2, h3, h4⟩ => by
      rcases st with ⟨pivs, cur⟩
      obtain ⟨h1', h2', h3', h4'⟩ := hgj_inv p.2 p.2.length (maxRowLen p.2) col pivs cur h1 h2
      have hcol_le : col ≤ p.1 := by
        have hmem : col ∈ List.range p.1 := hpref.subset (by simp)
        exact Nat.le_of_lt (List.mem_range.mp hmem)
      have hfold_le : pivs.foldl max 0 ≤ p.1 := by
        have hf : ∀ (l : List ℕ) (a : ℕ), a ≤ p.1 → (∀ x ∈ l, x ≤ p.1) → l.foldl max a ≤ p.1 := by
          intro l; induction l with
          | nil => intro a ha _; exact ha
          | cons y ys ih =>
            intro a ha hy
            exact ih (max a y) (max_le ha (hy y List.mem_cons_self))
              fun x hx => hy x (List.mem_cons_of_mem _ hx)
        exact hf pivs 0 (Nat.zero_le _) h4
      dsimp only at h3
      refine ⟨h1', h2', by simp; omega, fun c hc => (h4' c hc).trans (max_le hcol_le hfold_le)⟩)
    hsize_poly
    (fun p consumed st hpref ⟨h1, h2, h3, h4⟩ => by
      have hlen_le : consumed.length ≤ p.1 := by simpa using hpref.length_le
      have hA := hpiv_enc_le st.1 p.1 p.1 (h3.trans hlen_le) h4
      have hB := hmat_enc_le st.2 p.2.length (maxRowLen p.2) h1 h2
      simp only [eSt, length_encPair, sizeFn]
      omega)).1

/-- Polynomial-time computability of `identityMatList E`. -/
theorem computableInPolyTime_identityMatList :
    ComputableInPolyTime (identityMatList E) encUnary (encMat E) := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  let eRow := encPair encUnary encUnary
  have hrow : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.1).map fun j => if p.2 =
    j then (1 : E) else 0)
      eRow (encVec E) :=
    ComputableInPolyTime.mapWithInput (hrange.comp' (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq'
          ((ComputableInPolyTime.snd encUnary encUnary).comp' (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))
        (.const 1) (.const 0))
  exact ComputableInPolyTime.mapWithInput hrange hrow

/-- Polynomial-time computability of `matTranspose`. -/
theorem computableInPolyTime_matTranspose :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => matTranspose p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encMat E)) (encMat E) := by
  let eIn := encPair (encPair encUnary encUnary) (encMat E)
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => p.2) eIn (encMat E) :=
    ComputableInPolyTime.snd _ _
  have hrangeD : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => List.range p.1.2)
      eIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hD
  let eOuter := encPair eIn encUnary
  have hrangeK : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List E)) × ℕ => List.range q.1.1.1)
      eOuter (encList encUnary) :=
    ComputableInPolyTime.range.comp (hk.comp (ComputableInPolyTime.fst _ _))
  have hinner : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × List (List E)) × ℕ) × ℕ => matGet r.1.1.2 r.2 r.1.2)
      (encPair eOuter encUnary) (encE E) :=
    (computableInPolyTime_matGet E).comp
      ((((hM.comp (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  exact ComputableInPolyTime.mapWithInput hrangeD
    (ComputableInPolyTime.mapWithInput hrangeK hinner)

/-- Polynomial-time computability of `pivotRowOf`. -/
private theorem computableInPolyTime_pivotRowOf :
    ComputableInPolyTime (fun p : List ℕ × ℕ => pivotRowOf p.1 p.2)
      (encPair (encList encUnary) encUnary) (encOption encUnary) := by
  let eIn := encPair (encList encUnary) encUnary
  have hzi : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      eIn (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.zipIdx encUnary).comp (ComputableInPolyTime.fst _ _)
  have hfind : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.find? fun q => decide (q.1 = p.2))
      eIn (encOption (encPair encUnary encUnary)) :=
    ComputableInPolyTime.findWithInput hzi
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd (encList encUnary) encUnary).comp
          (ComputableInPolyTime.fst _ _)))
  exact ComputableInPolyTime.optionMapWithInput hfind
    ((ComputableInPolyTime.snd encUnary encUnary).comp' (ComputableInPolyTime.snd eIn _))

/-- Polynomial-time computability of `kernelBasis`. -/
theorem computableInPolyTime_kernelBasis :
    ComputableInPolyTime (fun p : ℕ × List (List E) => kernelBasis p.1 p.2)
      (encPair encUnary (encMat E)) (encMat E) := by
  let eIn := encPair encUnary (encMat E)
  let eRes := encPair (encList encUnary) (encMat E)
  have hgj := computableInPolyTime_gaussJordan E
  let eCtx := encPair encUnary eRes
  have hctx : ComputableInPolyTime (fun p : ℕ × List (List E) => (p.1, gaussJordan p.1 p.2))
      eIn eCtx :=
    (ComputableInPolyTime.fst _ _).prod hgj
  have hn : ComputableInPolyTime (fun c : ℕ × (List ℕ × List (List E)) => c.1) eCtx encUnary :=
    ComputableInPolyTime.fst _ _
  have hpivs : ComputableInPolyTime (fun c : ℕ × (List ℕ × List (List E)) => c.2.1)
      eCtx (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hrref : ComputableInPolyTime (fun c : ℕ × (List ℕ × List (List E)) => c.2.2) eCtx (encMat E)
    :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hfree : ComputableInPolyTime
      (fun c : ℕ × (List ℕ × List (List E)) => (List.range c.1).filter fun f => !c.2.1.contains f)
      eCtx (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp' hn) ?_
    have hcont : ComputableInPolyTime
        (fun q : (ℕ × (List ℕ × List (List E))) × ℕ => q.1.2.1.contains q.2)
        (encPair eCtx encUnary) encBool := by
      have hany : ComputableInPolyTime
          (fun q : (ℕ × (List ℕ × List (List E))) × ℕ => q.1.2.1.any fun y => y == q.2)
          (encPair eCtx encUnary) encBool :=
        ComputableInPolyTime.anyWithInput (hpivs.comp' (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.beq
            (ComputableInPolyTime.snd _ _)
            ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)))
      convert hany using 1
      funext q
      rw [Bool.eq_iff_iff]
      simp
    exact ComputableInPolyTime.bool_not.comp' hcont
  let eOuter := encPair eCtx encUnary
  let eInner := encPair eOuter encUnary
  have hbody : ComputableInPolyTime
      (fun r : ((ℕ × (List ℕ × List (List E))) × ℕ) × ℕ =>
        if r.2 = r.1.2 then (1 : E)
        else match pivotRowOf r.1.1.2.1 r.2 with
          | some row => -(matGet r.1.1.2.2 row r.1.2)
          | none => 0)
      eInner (encE E) := by
    have hcond := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd eOuter encUnary)
      ((ComputableInPolyTime.snd eCtx encUnary).comp' (ComputableInPolyTime.fst eOuter encUnary))
    have hopt : ComputableInPolyTime
        (fun r : ((ℕ × (List ℕ × List (List E))) × ℕ) × ℕ => pivotRowOf r.1.1.2.1 r.2)
        eInner (encOption encUnary) :=
      (computableInPolyTime_pivotRowOf).comp'
        (((hpivs.comp' (ComputableInPolyTime.fst eCtx encUnary)).comp'
            (ComputableInPolyTime.fst eOuter encUnary)).prod
          (ComputableInPolyTime.snd eOuter encUnary))
    let someFn (r : ((ℕ × (List ℕ × List (List E))) × ℕ) × ℕ) (row : ℕ) : E :=
      -(matGet r.1.1.2.2 row r.1.2)
    have hsome : ComputableInPolyTime
        (fun s : (((ℕ × (List ℕ × List (List E))) × ℕ) × ℕ) × ℕ => someFn s.1 s.2)
        (encPair eInner encUnary) (encE E) :=
      (computableInPolyTime_fieldNeg E).comp'
        ((computableInPolyTime_matGet E).comp'
          (((((hrref.comp' (ComputableInPolyTime.fst _ _)).comp'
              (ComputableInPolyTime.fst _ _)).comp'
              (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _)).prod
            (((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).comp'
              (ComputableInPolyTime.fst _ _))))
    have helim := ComputableInPolyTime.optionElimWithInput hopt (ComputableInPolyTime.const 0) hsome
    convert ComputableInPolyTime.ite_decide hcond (.const 1) helim using 1
    funext r
    dsimp only [someFn]
    split_ifs <;> cases pivotRowOf r.1.1.2.1 r.2 <;> rfl
  have hbuild : ComputableInPolyTime
      (fun c : ℕ × (List ℕ × List (List E)) =>
        ((List.range c.1).filter fun f => !c.2.1.contains f).map fun f =>
          (List.range c.1).map fun j =>
            if j = f then (1 : E)
            else match pivotRowOf c.2.1 j with
              | some row => -(matGet c.2.2 row f)
              | none => 0)
      eCtx (encMat E) :=
    ComputableInPolyTime.mapWithInput hfree
      (ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp' (hn.comp' (ComputableInPolyTime.fst _ _))) hbody)
  exact hbuild.comp' hctx

/-- Polynomial-time computability of `extendToBasis`. -/
theorem computableInPolyTime_extendToBasis :
    ComputableInPolyTime (fun p : ℕ × List (List E) => extendToBasis p.1 p.2)
      (encPair encUnary (encMat E)) (encPair encUnary (encMat E)) := by
  let eIn := encPair encUnary (encMat E)
  let eRes := encPair (encList encUnary) (encMat E)
  let eCtx := encPair encUnary eRes
  have hctx : ComputableInPolyTime (fun p : ℕ × List (List E) => (p.1, gaussJordan p.1 p.2))
      eIn eCtx :=
    (ComputableInPolyTime.fst _ _).prod (computableInPolyTime_gaussJordan E)
  have hD : ComputableInPolyTime (fun c : ℕ × (List ℕ × List (List E)) => c.1) eCtx encUnary :=
    ComputableInPolyTime.fst _ _
  have hpivs : ComputableInPolyTime (fun c : ℕ × (List ℕ × List (List E)) => c.2.1)
      eCtx (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hrref : ComputableInPolyTime (fun c : ℕ × (List ℕ × List (List E)) => c.2.2) eCtx (encMat E)
    :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hr : ComputableInPolyTime (fun c : ℕ × (List ℕ × List (List E)) => c.2.1.length)
      eCtx encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hpivs
  have htop : ComputableInPolyTime (fun c : ℕ × (List ℕ × List (List E)) => c.2.2.take c.2.1.length)
      eCtx (encMat E) :=
    ComputableInPolyTime.listTakeWithInput hrref hr
  have hfree : ComputableInPolyTime
      (fun c : ℕ × (List ℕ × List (List E)) => (List.range c.1).filter fun f => !c.2.1.contains f)
      eCtx (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp' hD) ?_
    have hany : ComputableInPolyTime
        (fun q : (ℕ × (List ℕ × List (List E))) × ℕ => q.1.2.1.any fun y => y == q.2)
        (encPair eCtx encUnary) encBool :=
      ComputableInPolyTime.anyWithInput (hpivs.comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)))
    have hcont : ComputableInPolyTime
        (fun q : (ℕ × (List ℕ × List (List E))) × ℕ => q.1.2.1.contains q.2)
        (encPair eCtx encUnary) encBool := by
      convert hany using 1; funext q; rw [Bool.eq_iff_iff]; simp
    exact ComputableInPolyTime.bool_not.comp' hcont
  have hbot : ComputableInPolyTime
      (fun c : ℕ × (List ℕ × List (List E)) =>
        ((List.range c.1).filter fun f => !c.2.1.contains f).map fun f =>
          (List.range c.1).map fun j => if j = f then (1 : E) else 0)
      eCtx (encMat E) :=
    ComputableInPolyTime.mapWithInput hfree
      (ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp' (hD.comp' (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.ite_decide
          (ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.snd _ _)
            ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)))
          (.const 1) (.const 0)))
  have hbuild := hr.prod ((ComputableInPolyTime.listAppend (encVec E)).comp' (htop.prod hbot))
  exact hbuild.comp' hctx

/-- Polynomial-time computability of `invertMatrix`. -/
theorem computableInPolyTime_invertMatrix :
    ComputableInPolyTime (fun p : ℕ × List (List E) => invertMatrix p.1 p.2)
      (encPair encUnary (encMat E)) (encMat E) := by
  let eIn := encPair encUnary (encMat E)
  have hD : ComputableInPolyTime (fun p : ℕ × List (List E) => p.1) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hM : ComputableInPolyTime (fun p : ℕ × List (List E) => p.2) eIn (encMat E) :=
    ComputableInPolyTime.snd _ _
  have hId : ComputableInPolyTime (fun p : ℕ × List (List E) => identityMatList E p.1)
      eIn (encMat E) :=
    (computableInPolyTime_identityMatList E).comp hD
  have haug : ComputableInPolyTime
      (fun p : ℕ × List (List E) => (p.2.zip (identityMatList E p.1)).map fun q => q.1 ++ q.2)
      eIn (encMat E) :=
    ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.zip (encVec E) (encVec E)).comp (hM.prod hId))
      ((ComputableInPolyTime.listAppend (encE E)).comp (ComputableInPolyTime.snd _ _))
  have hrref : ComputableInPolyTime
      (fun p : ℕ × List (List E) =>
        (gaussJordan p.1 (p.2.zipWith (· ++ ·) (identityMatList E p.1))).2)
      eIn (encMat E) := by
    have h1 := ((ComputableInPolyTime.snd (encList encUnary) (encMat E)).comp'
      (computableInPolyTime_gaussJordan E)).comp' (hD.prod haug)
    convert h1 using 1
    funext p
    congr 2
    clear h1 haug hId hM hD
    generalize identityMatList E p.1 = B
    induction p.2 generalizing B with
    | nil => rfl
    | cons a as ih =>
      cases B with
      | nil => rfl
      | cons b bs => exact congrArg (_ :: ·) (ih bs)
  exact ComputableInPolyTime.mapWithInput hrref
    (ComputableInPolyTime.listDropWithInput (ComputableInPolyTime.snd _ _)
      (hD.comp (ComputableInPolyTime.fst _ _)))

/-- Polynomial-time computability of `rightInverse`. -/
theorem computableInPolyTime_rightInverse :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => rightInverse p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encMat E)) (encMat E) := by
  let eIn := encPair (encPair encUnary encUnary) (encMat E)
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List E) => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hMT : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List E) => matTranspose p.1.1 p.1.2 p.2) eIn (encMat E) :=
    computableInPolyTime_matTranspose E
  have hId : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List E) => identityMatList E p.1.2) eIn (encMat E) :=
    (computableInPolyTime_identityMatList E).comp hD
  have haug : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List E) =>
        (matTranspose p.1.1 p.1.2 p.2).zipWith (· ++ ·) (identityMatList E p.1.2))
      eIn (encMat E) := by
    have h1 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (List E) =>
          ((matTranspose p.1.1 p.1.2 p.2).zip (identityMatList E p.1.2)).map fun q => q.1 ++ q.2)
        eIn (encMat E) :=
      ComputableInPolyTime.mapWithInput
        ((ComputableInPolyTime.zip (encVec E) (encVec E)).comp (hMT.prod hId))
        ((ComputableInPolyTime.listAppend (encE E)).comp (ComputableInPolyTime.snd _ _))
    convert h1 using 1
    funext p
    clear h1 hId hMT hD hk
    generalize matTranspose p.1.1 p.1.2 p.2 = A
    generalize identityMatList E p.1.2 = B
    induction A generalizing B with
    | nil => rfl
    | cons a as ih =>
      cases B with
      | nil => rfl
      | cons b bs => exact congrArg (_ :: ·) (ih bs)
  have hrref : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List E) =>
        (gaussJordan p.1.1 ((matTranspose p.1.1 p.1.2 p.2).zipWith (· ++ ·)
          (identityMatList E p.1.2))).2) eIn (encMat E) :=
    ((ComputableInPolyTime.snd _ _).comp (computableInPolyTime_gaussJordan E)).comp (hk.prod haug)
  have htake : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List E) =>
        ((gaussJordan p.1.1 ((matTranspose p.1.1 p.1.2 p.2).zipWith (· ++ ·)
          (identityMatList E p.1.2))).2).take p.1.1) eIn (encMat E) :=
    ComputableInPolyTime.listTakeWithInput hrref hk
  have hRT : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List E) =>
        (((gaussJordan p.1.1 ((matTranspose p.1.1 p.1.2 p.2).zipWith (· ++ ·)
          (identityMatList E p.1.2))).2).take p.1.1).map fun row => row.drop p.1.1)
      eIn (encMat E) :=
    ComputableInPolyTime.mapWithInput htake
      (ComputableInPolyTime.listDropWithInput (ComputableInPolyTime.snd _ _)
        (hk.comp (ComputableInPolyTime.fst _ _)))
  exact (computableInPolyTime_matTranspose E).comp ((ComputableInPolyTime.fst _ _).prod hRT)

end PolyTimePrimitives

end PaperLib.Computability
