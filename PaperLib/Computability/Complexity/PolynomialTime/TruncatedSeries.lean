/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Fintype.Card
public import PaperLib.RingTheory.PowerSeries.TruncatedList

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Univariate Polynomials and Truncated Power Series over Finite Types

This module proves `Turing.MultiTapeTM.ComputableInPolyTime` under standard Lean axioms for
constant-width finite-type encodings and constructive fixed-length univariate polynomial and
truncated power series operations from `PaperLib.RingTheory.PowerSeries.TruncatedList`:

* constant-width finite-type indicator encoding `encFintypeFixed` and framed list encodings
  `encE`, `encVec`, `encMat` for finite-type elements, vectors, and matrices;
* polynomial-time computability of finite algebraic operations and fixed-length polynomial
  operations (`padTrunc`, `polyAdd`, `polySub`, `polyMulTrunc`, `polyEval`, `polyDerivEval`,
  `polyDivLin`);
* polynomial-time computability of truncated power series operations (`psOne`, `psVarT`,
  fixed-exponent `psPowTrunc`, fixed-parameter `psPowQTrunc`, `psInvOnePlus`, and
  fixed-parameter `psSolveAS`).

## Main definitions

* `PaperLib.Computability.TruncatedSeries.encFintypeFixed`: constant-width indicator encoding
  of a finite type.
* `PaperLib.Computability.TruncatedSeries.encE`,
  `PaperLib.Computability.TruncatedSeries.encVec`,
  `PaperLib.Computability.TruncatedSeries.encMat`,
  `PaperLib.Computability.TruncatedSeries.encEPair`,
  `PaperLib.Computability.TruncatedSeries.encLenVec`,
  `PaperLib.Computability.TruncatedSeries.encLenVecPair`: fixed-width finite-type element,
  vector, matrix, and composite pair encodings.

## Main results

* `PaperLib.Computability.TruncatedSeries.computableInPolyTime_polyMulTrunc`,
  `PaperLib.Computability.TruncatedSeries.computableInPolyTime_polyDivLin`,
  `PaperLib.Computability.TruncatedSeries.computableInPolyTime_psPowTrunc`,
  `PaperLib.Computability.TruncatedSeries.computableInPolyTime_psPowQTrunc`,
  `PaperLib.Computability.TruncatedSeries.computableInPolyTime_psInvOnePlus`,
  `PaperLib.Computability.TruncatedSeries.computableInPolyTime_psSolveAS`.

## References

* Joachim von zur Gathen and Jürgen Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge
  University Press, 2013, Chapters 8 and 9, `doi:10.1017/cbo9781139856065`,
  ISBN `978-1-107-03903-2`.
-/

public section

open Turing.MultiTapeTM PaperLib.PowerSeries
open scoped BigOperators

namespace PaperLib.Computability.TruncatedSeries

/-! ### 1. Constant-Width Finite-Type Encodings and Algebraic Operations -/

section FiniteTypeEncodings

/-- Constant-width indicator encoding of elements of a finite type `α` into `List Bool`. Every
element `a : α` is encoded as a bit list of exact length `Fintype.card α`. -/
noncomputable def encFintypeFixed (α : Type*) [Fintype α] [DecidableEq α] : α ↪ List Bool where
  toFun a := (Finset.univ : Finset α).toList.map fun y => decide (a = y)
  inj' a b h := by
    have hmem : b ∈ (Finset.univ : Finset α).toList := Finset.mem_toList.mpr (Finset.mem_univ b)
    have heq := (List.map_eq_map_iff.mp h) b hmem
    simpa using heq

/-- Every codeword of `encFintypeFixed α` has exact length `Fintype.card α`. -/
@[simp]
theorem length_encFintypeFixed {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (encFintypeFixed α a).length = Fintype.card α := by
  change ((Finset.univ : Finset α).toList.map fun y => decide (a = y)).length = Fintype.card α
  simp

variable (E : Type*) [Fintype E] [DecidableEq E]

/-- Fixed-width bit-string encoding of elements of a finite type `E`. -/
noncomputable abbrev encE := encFintypeFixed E

/-- Framed list encoding of vectors over `E`. -/
noncomputable abbrev encVec := encList (encE E)

/-- Framed list-of-lists encoding of matrices over `E`. -/
noncomputable abbrev encMat := encList (encVec E)

/-- Framed pair encoding of a finite-type element pair over `E`. -/
noncomputable abbrev encEPair := encPair (encE E) (encE E)

/-- Framed encoding of a unary bound paired with a coefficient vector over `E`. -/
noncomputable abbrev encLenVec := encPair encUnary (encVec E)

/-- Framed encoding of a length-vector pair paired with a second vector over `E`. -/
noncomputable abbrev encLenVecPair := encPair (encLenVec E) (encVec E)

/-- Encoded length formula for framed lists of constant-width elements. -/
theorem length_encList_fixed {α : Type*} {enc : α ↪ List Bool} {w : ℕ}
    (hw : ∀ a : α, (enc a).length = w) :
    ∀ l : List α, (encList enc l).length = l.length * (2 * w + 1)
  | [] => by simp
  | a :: as => by
    simp only [encList_cons, List.length_append, length_frame, hw a, length_encList_fixed hw as,
      List.length_cons]
    ring

/-- Encoded bit-length of a finite-type element under `encE E`. -/
theorem length_encE (a : E) : (encE E a).length = Fintype.card E :=
  length_encFintypeFixed a

/-- Encoded bit-length of a finite-type vector under `encVec E`. -/
@[simp]
theorem length_encVec (v : List E) :
    (encVec E v).length = v.length * (2 * Fintype.card E + 1) :=
  length_encList_fixed (length_encFintypeFixed (α := E)) v

/-- Encoded bit-length of the empty matrix under `encMat E`. -/
@[simp]
theorem length_encMat_nil : (encMat E ([] : List (List E))).length = 0 := by
  simp [encMat]

/-- Encoded bit-length of a cons matrix under `encMat E`. -/
theorem length_encMat_cons (r : List E) (rs : List (List E)) :
    (encMat E (r :: rs)).length =
      (2 * (r.length * (2 * Fintype.card E + 1)) + 1) + (encMat E rs).length := by
  simp [encMat, encVec, encList_cons, length_frame,
    length_encList_fixed (length_encFintypeFixed (α := E)) r]

/-- Encoded bit-length of a uniform-width matrix under `encMat E`. -/
theorem length_encMat_of_all {w : ℕ} {M : List (List E)} (hw : ∀ r ∈ M, r.length = w) :
    (encMat E M).length = M.length * (2 * (w * (2 * Fintype.card E + 1)) + 1) := by
  induction M with
  | nil => simp [encMat]
  | cons r rs ih =>
    have hr1 := hw r List.mem_cons_self
    have hrs := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [encMat, encVec, encList_cons, List.length_append, length_frame,
      length_encList_fixed (length_encFintypeFixed (α := E)) r, hr1, List.length_cons] at hrs ⊢
    rw [hrs]
    ring

end FiniteTypeEncodings

section FiniteAlgebraicOperations

variable (E : Type) [Fintype E] [DecidableEq E]

/-- Polynomial-time computability of addition on `encE E`. -/
theorem computableInPolyTime_fieldAdd [Add E] :
    ComputableInPolyTime (fun p : E × E => p.fst + p.snd) (encEPair E) (encE E) :=
  ComputableInPolyTime.of_finite _

/-- Polynomial-time computability of subtraction on `encE E`. -/
theorem computableInPolyTime_fieldSub [Sub E] :
    ComputableInPolyTime (fun p : E × E => p.fst - p.snd) (encEPair E) (encE E) :=
  ComputableInPolyTime.of_finite _

/-- Polynomial-time computability of multiplication on `encE E`. -/
theorem computableInPolyTime_fieldMul [Mul E] :
    ComputableInPolyTime (fun p : E × E => p.fst * p.snd) (encEPair E) (encE E) :=
  ComputableInPolyTime.of_finite _

/-- Polynomial-time computability of inversion on `encE E`. -/
theorem computableInPolyTime_fieldInv [Inv E] :
    ComputableInPolyTime (fun a : E => a⁻¹) (encE E) (encE E) :=
  ComputableInPolyTime.of_finite _

/-- Polynomial-time computability of negation on `encE E`. -/
theorem computableInPolyTime_fieldNeg [Neg E] :
    ComputableInPolyTime (fun a : E => -a) (encE E) (encE E) :=
  ComputableInPolyTime.of_finite _

end FiniteAlgebraicOperations

/-! ### 2. Polynomial-Time Truncated Polynomial & Power Series Primitives -/

section PolySeriesPolyTime

variable (E : Type) [Fintype E] [DecidableEq E]

/-- Polynomial-time computability of `padTrunc`. -/
theorem computableInPolyTime_padTrunc [Zero E] :
    ComputableInPolyTime (fun p : ℕ × List E => padTrunc p.fst p.snd)
      (encLenVec E) (encVec E) := by
  have hrep : ComputableInPolyTime (fun p : ℕ × List E => List.replicate p.fst (0 : E))
      (encLenVec E) (encVec E) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.fst _ _) (.const 0)
  have happ : ComputableInPolyTime (fun p : ℕ × List E => p.snd ++ List.replicate p.fst (0 : E))
      (encLenVec E) (encVec E) :=
    (ComputableInPolyTime.listAppend (encE E)).comp ((ComputableInPolyTime.snd _ _).prod hrep)
  exact ComputableInPolyTime.listTakeWithInput happ (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_polyZipOp [Zero E] (op : E × E → E)
    (hop : ComputableInPolyTime op (encEPair E) (encE E)) :
    ComputableInPolyTime
      (fun p : (ℕ × List E) × List E =>
        (List.range p.fst.fst).map fun k => op (p.fst.snd.getD k 0, p.snd.getD k 0))
      (encLenVecPair E) (encVec E) := by
  let eIn := encLenVecPair E
  have hL : ComputableInPolyTime (fun p : (ℕ × List E) × List E => p.fst.fst) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun p : (ℕ × List E) × List E => p.fst.snd) eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hq : ComputableInPolyTime (fun p : (ℕ × List E) × List E => p.snd) eIn (encVec E) :=
    ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL)
    (hop.comp
      ((ComputableInPolyTime.listGetDWithInput (hp.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) 0).prod
        (ComputableInPolyTime.listGetDWithInput (hq.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) 0)))

/-- Polynomial-time computability of `polyAdd`. -/
theorem computableInPolyTime_polyAdd [Add E] [Zero E] :
    ComputableInPolyTime (fun p : (ℕ × List E) × List E => polyAdd p.fst.fst p.fst.snd p.snd)
      (encLenVecPair E) (encVec E) :=
  computableInPolyTime_polyZipOp E (fun p : E × E => p.fst + p.snd)
    (computableInPolyTime_fieldAdd E)

/-- Polynomial-time computability of `polySub`. -/
theorem computableInPolyTime_polySub [Sub E] [Zero E] :
    ComputableInPolyTime (fun p : (ℕ × List E) × List E => polySub p.fst.fst p.fst.snd p.snd)
      (encLenVecPair E) (encVec E) :=
  computableInPolyTime_polyZipOp E (fun p : E × E => p.fst - p.snd)
    (computableInPolyTime_fieldSub E)

/-- Polynomial-time computability of `List.sum` on finite additive monoid lists. -/
theorem computableInPolyTime_listSumE [AddMonoid E] :
    ComputableInPolyTime (List.sum (α := E)) (encVec E) (encE E) := by
  have hfold : ComputableInPolyTime (fun l : List E => l.foldl (· + ·) 0) (encVec E) (encE E) :=
    ComputableInPolyTime.foldl_of_bounded_growth .id' (.const 0)
      (computableInPolyTime_fieldAdd E) (growth := 0) (fun a b => by simp)
  convert hfold using 1
  funext l
  have : ∀ (xs : List E) (a : E), xs.foldl (· + ·) a = a + xs.sum := by
    intro xs; induction xs with
    | nil => intro a; simp only [List.foldl_nil, List.sum_nil, add_zero]
    | cons x xs ih => intro a; simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]
  simpa using (this l 0).symm

/-- Polynomial-time computability of `polyMulTrunc`. -/
theorem computableInPolyTime_polyMulTrunc [Semiring E] :
    ComputableInPolyTime (fun p : (ℕ × List E) × List E => polyMulTrunc p.fst.fst p.fst.snd p.snd)
      (encLenVecPair E) (encVec E) := by
  let eIn := encLenVecPair E
  have hL : ComputableInPolyTime (fun p : (ℕ × List E) × List E => p.fst.fst) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun p : (ℕ × List E) × List E => p.fst.snd) eIn (encVec E) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hq : ComputableInPolyTime (fun p : (ℕ × List E) × List E => p.snd) eIn (encVec E) :=
    ComputableInPolyTime.snd _ _
  let eOut := encPair eIn encUnary
  have hrangeK :
      ComputableInPolyTime (fun q : ((ℕ × List E) × List E) × ℕ => List.range (q.snd + 1))
        eOut (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _) (.const 1))
  let eIn2 := encPair eOut encUnary
  have hpi : ComputableInPolyTime
      (fun r : (((ℕ × List E) × List E) × ℕ) × ℕ => r.fst.fst.fst.snd.getD r.snd 0)
      eIn2 (encE E) :=
    ComputableInPolyTime.listGetDWithInput
      ((hp.comp (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) 0
  have hqk : ComputableInPolyTime
      (fun r : (((ℕ × List E) × List E) × ℕ) × ℕ => r.fst.fst.snd.getD (r.fst.snd - r.snd) 0)
      eIn2 (encE E) :=
    ComputableInPolyTime.listGetDWithInput
      ((hq.comp (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
      0
  have hterm : ComputableInPolyTime
      (fun q : ((ℕ × List E) × List E) × ℕ =>
        (List.range (q.snd + 1)).map fun i => q.fst.fst.snd.getD i 0 * q.fst.snd.getD (q.snd - i) 0)
      eOut (encVec E) :=
    ComputableInPolyTime.mapWithInput hrangeK
      ((computableInPolyTime_fieldMul E).comp (hpi.prod hqk))
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL)
    ((computableInPolyTime_listSumE E).comp hterm)

/-- Polynomial-time computability of `polyEval`. -/
theorem computableInPolyTime_polyEval [Semiring E] :
    ComputableInPolyTime (fun p : E × List E => polyEval p.fst p.snd)
      (encPair (encE E) (encVec E)) (encE E) := by
  let eIn := encPair (encE E) (encVec E)
  have hrev : ComputableInPolyTime (fun p : E × List E => p.snd.reverse) eIn (encVec E) :=
    (ComputableInPolyTime.listReverse (encE E)).comp' (ComputableInPolyTime.snd _ _)
  have hstep : ComputableInPolyTime (fun q : (E × E) × E => q.snd + q.fst.fst * q.fst.snd)
      (encPair (encPair (encE E) (encE E)) (encE E)) (encE E) :=
    ComputableInPolyTime.of_finite _
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encB := encE E) (step := fun α acc c => c + α * acc)
    (ComputableInPolyTime.fst (encE E) (encVec E)) hrev (.const (0 : E)) hstep
    (growth := fun _ => 0) (.const 0) (fun _ _ _ _ => by simp)
  convert hfold using 1
  funext p
  exact polyEval_eq_foldl_reverse p.fst p.snd

/-- Polynomial-time computability of `polyDerivEval`. -/
theorem computableInPolyTime_polyDerivEval [Semiring E] :
    ComputableInPolyTime (fun p : E × List E => polyDerivEval p.fst p.snd)
      (encPair (encE E) (encVec E)) (encE E) := by
  let eIn := encPair (encE E) (encVec E)
  have hnatCast : ComputableInPolyTime (fun n : ℕ => (n : E)) encUnary (encE E) := by
    have hstep : ComputableInPolyTime (fun a : E => a + 1) (encE E) (encE E) :=
      ComputableInPolyTime.of_finite _
    have hit := ComputableInPolyTime.iterate_of_bounded_growth .id' (.const (0 : E)) hstep
      (growth := 0) (fun a => by simp)
    convert hit using 1
    funext n
    induction n with
    | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero]
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]; simp only [Nat.cast_add, Nat.cast_one]
  have htailzi : ComputableInPolyTime (fun p : E × List E => p.snd.tail.zipIdx)
      eIn (encList (encPair (encE E) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encE E)).comp'
      ((ComputableInPolyTime.listTail (encE E)).comp' (ComputableInPolyTime.snd _ _))
  have hmapped : ComputableInPolyTime
      (fun p : E × List E => (p.snd.tail.zipIdx).map fun q => ((q.snd + 1 : ℕ) : E) * q.fst)
      eIn (encVec E) :=
    ComputableInPolyTime.mapWithInput htailzi
      ((computableInPolyTime_fieldMul E).comp'
        ((hnatCast.comp' (ComputableInPolyTime.unary_add'
            ((ComputableInPolyTime.snd (encE E) encUnary).comp' (ComputableInPolyTime.snd _ _))
            (.const 1))).prod
          ((ComputableInPolyTime.fst (encE E) encUnary).comp' (ComputableInPolyTime.snd _ _))))
  exact (computableInPolyTime_polyEval E).comp' ((ComputableInPolyTime.fst _ _).prod hmapped)

/-- Polynomial-time computability of `polyDivLin`. -/
theorem computableInPolyTime_polyDivLin [Ring E] :
    ComputableInPolyTime (fun p : (ℕ × E) × List E => polyDivLin p.fst.fst p.fst.snd p.snd)
      (encPair (encPair encUnary (encE E)) (encVec E)) (encVec E) := by
  let eIn := encPair (encPair encUnary (encE E)) (encVec E)
  let eSt := encPair (encVec E) (encE E)
  have hL : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.fst.fst) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hα : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.fst.snd) eIn (encE E) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun p : (ℕ × E) × List E => p.snd) eIn (encVec E) :=
    ComputableInPolyTime.snd _ _
  have hrev : ComputableInPolyTime (fun p : (ℕ × E) × List E => (padTrunc p.fst.fst p.snd).reverse)
      eIn (encVec E) :=
    (ComputableInPolyTime.listReverse (encE E)).comp
      ((computableInPolyTime_padTrunc E).comp (hL.prod hp))
  have hstep : ComputableInPolyTime
      (fun q : (E × (List E × E)) × E =>
        let qn := q.snd + q.fst.fst * q.fst.snd.snd
        (qn :: q.fst.snd.fst, qn))
      (encPair (encPair (encE E) eSt) (encE E)) eSt := by
    have hqn : ComputableInPolyTime
        (fun q : (E × (List E × E)) × E => q.snd + q.fst.fst * q.fst.snd.snd)
        (encPair (encPair (encE E) eSt) (encE E)) (encE E) :=
      (ComputableInPolyTime.of_finite (fun t : E × (E × E) => t.fst + t.snd.fst * t.snd.snd)).comp
        ((ComputableInPolyTime.snd _ _).prod
          (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
            ((ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))))
    have hacc : ComputableInPolyTime
        (fun q : (E × (List E × E)) × E => q.fst.snd.fst)
        (encPair (encPair (encE E) eSt) (encE E)) (encVec E) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ((ComputableInPolyTime.cons (encE E)).comp (hqn.prod hacc)).prod hqn
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encB := eSt) (step := fun α st c => ((c + α * st.snd) :: st.fst, c + α * st.snd))
    hα hrev (.const (([], 0) : List E × E)) hstep
    (growth := fun _ => 2 * (2 * Fintype.card E + 1)) (.const _)
    (fun _ st c _ => by
      simp only [eSt, length_encPair, length_encVec, List.length_cons,
        length_encE, Nat.add_mul, one_mul]
      omega)
  have htail := (ComputableInPolyTime.listTail (encE E)).comp'
    ((ComputableInPolyTime.fst _ _).comp' hfold)
  exact (computableInPolyTime_padTrunc E).comp' (hL.prod htail)

/-- Polynomial-time computability of `psOne`. -/
theorem computableInPolyTime_psOne [Zero E] [One E] :
    ComputableInPolyTime (psOne (E := E)) encUnary (encVec E) :=
  ComputableInPolyTime.mapWithInput ComputableInPolyTime.range
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _) (.const 0))
      (.const 1) (.const 0))

/-- Polynomial-time computability of `psVarT`. -/
theorem computableInPolyTime_psVarT [Zero E] [One E] :
    ComputableInPolyTime (psVarT E) encUnary (encVec E) :=
  ComputableInPolyTime.mapWithInput ComputableInPolyTime.range
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _) (.const 1))
      (.const 1) (.const 0))

/-- Polynomial-time computability of fixed-exponent `psPowTrunc`. -/
theorem computableInPolyTime_psPowTrunc [Semiring E] (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List E => psPowTrunc p.fst p.snd k)
      (encLenVec E) (encVec E) := by
  induction k with
  | zero => exact (computableInPolyTime_psOne E).comp (ComputableInPolyTime.fst _ _)
  | succ k ih =>
    exact (computableInPolyTime_polyMulTrunc E).comp (ComputableInPolyTime.id'.prod ih)

/-- Polynomial-time computability of fixed-parameter `psPowQTrunc`. -/
theorem computableInPolyTime_psPowQTrunc [Semiring E] (Q : ℕ) :
    ComputableInPolyTime (fun q : ℕ × List E => psPowQTrunc q.fst Q q.snd)
      (encLenVec E) (encVec E) := by
  have hqN : ComputableInPolyTime (fun q : ℕ × List E => q.fst)
      (encLenVec E) encUnary :=
    ComputableInPolyTime.fst _ _
  have hqf : ComputableInPolyTime (fun q : ℕ × List E => q.snd) (encLenVec E)
      (encVec E) :=
    ComputableInPolyTime.snd _ _
  have hmod_div : ComputableInPolyTime (fun k : ℕ => (k % Q, k / Q)) encUnary
      (encPair encUnary encUnary) := by
    by_cases hQ0 : Q = 0
    · subst hQ0
      convert (ComputableInPolyTime.id' (encIn := encUnary)).prod
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 0) using 1
      funext k; simp only [Nat.mod_zero, Nat.div_zero]
    · have hstep : ComputableInPolyTime
          (fun st : ℕ × ℕ => if st.fst + 1 = Q then (0, st.snd + 1) else (st.fst + 1, st.snd))
          (encPair encUnary encUnary) (encPair encUnary encUnary) :=
        ComputableInPolyTime.ite_decide
          (ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
              (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const Q))
          ((ComputableInPolyTime.const 0).prod
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encUnary encUnary)
              (ComputableInPolyTime.const 1)))
          ((ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
              (ComputableInPolyTime.const 1)).prod
            (ComputableInPolyTime.snd encUnary encUnary))
      have hit := ComputableInPolyTime.iterate_of_bounded_growth .id' (.const (0, 0)) hstep
        (growth := 4) (fun st => by
          split_ifs <;> simp only [length_encPair, encUnary_apply,
            List.length_replicate] <;> omega)
      convert hit using 1
      funext k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← ih]
        dsimp only
        split_ifs with h
        · have hq : k + 1 = Q * (k / Q + 1) := by nlinarith [Nat.div_add_mod k Q]
          ext
          · dsimp only; rw [hq, Nat.mul_mod_right]
          · dsimp only; rw [hq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hQ0)]
        · have hlt : k % Q < Q := Nat.mod_lt k (Nat.pos_of_ne_zero hQ0)
          have hlt1 : k % Q + 1 < Q := by omega
          have hq : k + 1 = (k % Q + 1) + Q * (k / Q) := by nlinarith [Nat.div_add_mod k Q]
          ext
          · dsimp only; rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
          · dsimp only; rw [hq, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hQ0),
              Nat.div_eq_of_lt hlt1, zero_add]
  have hpowE : ComputableInPolyTime (fun a : E => a ^ Q) (encE E) (encE E) :=
    ComputableInPolyTime.of_finite _
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hqN)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.fst encUnary encUnary).comp'
          (hmod_div.comp' (ComputableInPolyTime.snd _ _)))
        (.const 0))
      (hpowE.comp' (ComputableInPolyTime.listGetDWithInput
        (hqf.comp' (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd encUnary encUnary).comp'
          (hmod_div.comp' (ComputableInPolyTime.snd _ _)))
        0))
      (.const 0))

/-- Polynomial-time computability of `psInvOnePlus`. -/
theorem computableInPolyTime_psInvOnePlus [Ring E] :
    ComputableInPolyTime (fun p : ℕ × List E => psInvOnePlus p.fst p.snd)
      (encLenVec E) (encVec E) := by
  let eIn := encLenVec E
  have hN : ComputableInPolyTime (fun p : ℕ × List E => p.fst) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hinit : ComputableInPolyTime (fun p : ℕ × List E => psOne (E := E) p.fst) eIn (encVec E) :=
    (computableInPolyTime_psOne E).comp hN
  have hstep :
      ComputableInPolyTime (fun q : (ℕ × List E) × List E => psInvStep q.fst.fst q.fst.snd q.snd)
        (encPair eIn (encVec E)) (encVec E) := by
    have hqN : ComputableInPolyTime (fun q : (ℕ × List E) × List E => q.fst.fst)
        (encPair eIn (encVec E)) encUnary := hN.comp (ComputableInPolyTime.fst _ _)
    have h1 := (computableInPolyTime_psOne E).comp hqN
    have hmul := (computableInPolyTime_polyMulTrunc E).comp .id'
    exact (computableInPolyTime_polySub E).comp ((hqN.prod h1).prod hmul)
  exact (ComputableInPolyTime.iterateWith_spec
    (step := fun (p : ℕ × List E) (h : List E) => psInvStep p.fst p.snd h)
    .id' hN hinit hstep
    (fun p _ h => h.length = p.fst) (fun p => length_psOne p.fst)
    (fun p _ _ _ _ => length_psInvStep p.fst p.snd _)
    (size := fun p => p.fst * (2 * Fintype.card E + 1))
    (hN.polyBounded.mul (.const _))
    (fun p _ h _ hh => by rw [length_encVec, hh])).left

/-- Polynomial-time computability of fixed-parameter `psSolveAS`. -/
theorem computableInPolyTime_psSolveAS [Ring E] (Q : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List E => psSolveAS p.fst Q p.snd)
      (encLenVec E) (encVec E) := by
  let eIn := encLenVec E
  have hN : ComputableInPolyTime (fun p : ℕ × List E => p.fst) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hinit : ComputableInPolyTime (fun p : ℕ × List E => List.replicate p.fst (0 : E))
      eIn (encVec E) :=
    ComputableInPolyTime.replicate hN (.const 0)
  have hstep :
      ComputableInPolyTime (fun q : (ℕ × List E) × List E => psASStep q.fst.fst Q q.fst.snd q.snd)
        (encPair eIn (encVec E)) (encVec E) := by
    have hqN : ComputableInPolyTime (fun q : (ℕ × List E) × List E => q.fst.fst)
        (encPair eIn (encVec E)) encUnary := hN.comp (ComputableInPolyTime.fst _ _)
    have hqr : ComputableInPolyTime (fun q : (ℕ × List E) × List E => q.fst.snd)
        (encPair eIn (encVec E)) (encVec E) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hpow :=
      (computableInPolyTime_psPowQTrunc E Q).comp (hqN.prod (ComputableInPolyTime.snd _ _))
    exact (computableInPolyTime_polySub E).comp ((hqN.prod hqr).prod hpow)
  exact (ComputableInPolyTime.iterateWith_spec
    (step := fun (p : ℕ × List E) (f : List E) => psASStep p.fst Q p.snd f)
    .id' hN hinit hstep
    (fun p _ f => f.length = p.fst) (fun p => by simp)
    (fun p _ _ _ _ => length_psASStep p.fst Q p.snd _)
    (size := fun p => p.fst * (2 * Fintype.card E + 1))
    (hN.polyBounded.mul (.const _))
    (fun p _ f _ hf => by rw [length_encVec, hf])).left

end PolySeriesPolyTime

end PaperLib.Computability.TruncatedSeries
