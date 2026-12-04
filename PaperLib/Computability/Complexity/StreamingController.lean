/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.StreamingOracle
public import PaperLib.Computability.ProbabilisticPolynomial.OrthogonalVectorsReduction

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Streaming Controller for Split-and-List CNF-to-Closest-Pair Queries

This module constructs the deterministic polynomial-time streaming controller
`PaperLib.Computability.ctrlCNFToCP : List Bool → List Bool` that translates a bounded-variable
CNF instance `encodeBoundedCNF Φ` into the sequence of $(m + 1)^2$ tagged Bichromatic Hamming
Closest Pair query strings `encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)` while
maintaining intermediate controller states of linear length $O(|w|)$ throughout all
$O(m^2 \cdot 2^{n/2})$ streaming rounds. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

- `PaperLib.Computability.packBucketState`: compact linear-size controller state string encoding
  the phase, weight-bucket indices `(I, J)`, counter bit-vector `bits`, and immutable input `w`.
- `PaperLib.Computability.evalTaggedRedRow` and `PaperLib.Computability.evalTaggedBlueRow`:
  combinational $(3 m + 2)$-bit weight-tagged red and blue row evaluators.
- `PaperLib.Computability.ctrlCNFToCP`: deterministic 5-phase streaming controller mapping a
  packed state string to its next self-delimiting binary packet (`packCtrlPacket`).
- `PaperLib.Computability.IsBucketQueryOf`: predicate characterizing exact tagged bucket query
  strings of a bounded-variable CNF instance `Φ`.

## Main results

- `PaperLib.Computability.length_packBucketState`,
  `PaperLib.Computability.length_evalTaggedRedRow`, and
  `PaperLib.Computability.length_evalTaggedBlueRow`: exact bit-length formulas for packed states
  and emitted rows.
- `PaperLib.Computability.computableInPolyTime_ctrlCNFToCP`: proof that `ctrlCNFToCP` belongs to
  `Computability.ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)`.
- `PaperLib.Computability.ctrlExec_encodeBoundedCNF`: exact `BitCtrlExec` certificate proving
  that iterating `ctrlCNFToCP` from `[false, false, false, false] ++ encodeBoundedCNF Φ` decides
  `Φ.IsSatisfiable` within $(m + 2)^2 (3 \cdot 2^{\lceil n / 2 \rceil} + 2) + 1$ controller
  rounds while keeping every visited state of length at most `3 * (encodeBoundedCNF Φ).length + 10`
  and querying `oracle` only on valid bucket instances `IsBucketQueryOf Φ`.

## References

- R. Williams, *A new algorithm for optimal 2-constraint satisfaction and its implications*,
  Theoretical Computer Science **348** (2005), 357–365, doi:10.1016/j.tcs.2005.09.023.
- J. Alman, T. M. Chan, and R. Williams, *Polynomial representations of threshold functions and
  algorithmic applications*, FOCS 2016, doi:10.1109/focs.2016.57.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Chapters 1–2, DOI `10.1017/CBO9780511804090`, ISBN 978-0-521-42426-4.

## Tags

complexity theory, fine-grained complexity, SETH, streaming controller, closest pair
-/

public section

open Computability

namespace PaperLib.Computability

/-! ### 1. Packed Bucket State, Private Combinational Helpers, and 5-Phase Controller -/

private lemma poly_nthTok {α αΓ : Type} {ea : α → List αΓ} {fL : α → List Bool} {fi : α → ℕ}
    (hfL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthUnaryToken (fL x) (fi x)) :=
  (hfL.prodMk hfi).comp computableInPolyTime_nthUnaryToken

/-- Packed controller state string concatenating `encodeUnaryNat` headers for `(phase, I, J, B)`
with `bits` and `w`. -/
def packBucketState (phase I J : ℕ) (bits w : List Bool) : List Bool :=
  encodeUnaryNat phase ++ encodeUnaryNat I ++ encodeUnaryNat J ++
    encodeUnaryNat bits.length ++ bits ++ w

/-- Exact length formula for `packBucketState`. -/
@[simp] theorem length_packBucketState (phase I J : ℕ) (bits w : List Bool) :
    (packBucketState phase I J bits w).length =
      phase + I + J + 2 * bits.length + w.length + 4 := by
  simp only [packBucketState, List.length_append, encodeUnaryNat_def, List.length_replicate,
    List.length_singleton]
  ring

private def incCarry (bits : List Bool) : Bool :=
  (List.range bits.length).all fun t ↦ bits.getD t false

private def incBits (bits : List Bool) : List Bool :=
  (List.range bits.length).map fun r ↦
    bne (bits.getD r false) ((List.range r).all fun t ↦ bits.getD t false)

private lemma incBits_incCarry_eq :
    ∀ bits : List Bool, (incBits bits, incCarry bits) = incLittleEndian bits
  | [] => rfl
  | false :: bs => by
    have h1 : incBits (false :: bs) = true :: bs := by
      refine List.ext_getElem (by simp [incBits]) fun r hr1 hr2 ↦ ?_
      cases r with
      | zero => simp [incBits]
      | succ r' =>
        simp only [incBits, List.getElem_map, List.getElem_range, List.getD_cons_succ,
          List.getElem_cons_succ, List.range_succ_eq_map, List.all_cons, List.getD_cons_zero,
          Bool.false_and, Bool.bne_false]
        have hr' : r' < bs.length := Nat.lt_of_succ_lt_succ hr2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']
    have h2 : incCarry (false :: bs) = false := by
      simp [incCarry, List.range_succ_eq_map]
    rw [h1, h2]
    rfl
  | true :: bs => by
    have ih := incBits_incCarry_eq bs
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    dsimp only at h1 h2
    have hall_succ : ∀ k : ℕ,
        ((List.range k).map Nat.succ).all (fun t ↦ (true :: bs).getD t false) =
          (List.range k).all (fun t ↦ bs.getD t false) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k' ihk =>
        simp only [List.range_succ, List.map_append, List.map_singleton, List.all_append,
          List.all_cons, List.all_nil, Bool.and_true, List.getD_cons_succ, ihk]
    have hbits : incBits (true :: bs) = false :: incBits bs := by
      refine List.ext_getElem (by simp [incBits]) fun r hr1 hr2 ↦ ?_
      cases r with
      | zero => simp [incBits]
      | succ r' =>
        simp only [incBits, List.getElem_map, List.getElem_range, List.getD_cons_succ,
          List.getElem_cons_succ, List.range_succ_eq_map, List.all_cons, List.getD_cons_zero,
          Bool.true_and, hall_succ]
    have hcarry : incCarry (true :: bs) = incCarry bs := by
      simp only [incCarry, List.length_cons, List.range_succ_eq_map, List.all_cons,
        List.getD_cons_zero, Bool.true_and, hall_succ]
    rw [hbits, hcarry, h1, h2]
    rfl

private def cnfHasPosBit (w : List Bool) (n m r v : ℕ) : Bool :=
  w.getD (n + m + 2 + r * (2 * n) + 2 * v) false

private def cnfHasNegBit (w : List Bool) (n m r v : ℕ) : Bool :=
  w.getD (n + m + 2 + r * (2 * n) + 2 * v + 1) false

private def evalRawRedBit (w : List Bool) (n m : ℕ) (bits : List Bool) (r : ℕ) : Bool :=
  !((List.range ((n + 1) / 2)).any fun v ↦
    (bits.getD v false && cnfHasPosBit w n m r v) ||
      (!(bits.getD v false) && cnfHasNegBit w n m r v))

private def evalRawBlueBit (w : List Bool) (n m : ℕ) (bits : List Bool) (r : ℕ) : Bool :=
  !((List.range (n - (n + 1) / 2)).any fun v ↦
    (bits.getD v false && cnfHasPosBit w n m r ((n + 1) / 2 + v)) ||
      (!(bits.getD v false) && cnfHasNegBit w n m r ((n + 1) / 2 + v)))

/-- Combinational evaluation of the `(3 * m + 2)`-bit tagged red vector from
`(w, n, m, I, bits)`. -/
def evalTaggedRedRow (w : List Bool) (n m I : ℕ) (bits : List Bool) : List Bool :=
  let wt := ((List.range m).filter fun r ↦ evalRawRedBit w n m bits r).length
  let act := decide (wt = I)
  (((List.range m).map fun r ↦ act && evalRawRedBit w n m bits r) ++
    List.replicate (m + 1) (!act)) ++ List.replicate (m + 1) false

/-- Every tagged red row has exact bit length `3 * m + 2`. -/
@[simp] theorem length_evalTaggedRedRow (w : List Bool) (n m I : ℕ) (bits : List Bool) :
    (evalTaggedRedRow w n m I bits).length = 3 * m + 2 := by
  simp only [evalTaggedRedRow, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  ring

/-- Combinational evaluation of the `(3 * m + 2)`-bit tagged blue vector from
`(w, n, m, J, bits)`. -/
def evalTaggedBlueRow (w : List Bool) (n m J : ℕ) (bits : List Bool) : List Bool :=
  let wt := ((List.range m).filter fun r ↦ evalRawBlueBit w n m bits r).length
  let act := decide (wt = J)
  (((List.range m).map fun r ↦ act && !(evalRawBlueBit w n m bits r)) ++
    List.replicate (m + 1) false) ++ List.replicate (m + 1) (!act)

/-- Every tagged blue row has exact bit length `3 * m + 2`. -/
@[simp] theorem length_evalTaggedBlueRow (w : List Bool) (n m J : ℕ) (bits : List Bool) :
    (evalTaggedBlueRow w n m J bits).length = 3 * m + 2 := by
  simp only [evalTaggedBlueRow, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  ring

/-- Deterministic 5-phase polynomial-time streaming controller mapping a packed state `S` to its
next self-delimiting binary packet (`packCtrlPacket .halt`, `packCtrlPacket (.emit ..)`, or
`packCtrlPacket (.call ..)`). -/
def ctrlCNFToCP (S : List Bool) : List Bool :=
  let phase := nthUnaryToken S 0
  let I := nthUnaryToken S 1
  let J := nthUnaryToken S 2
  let B := nthUnaryToken S 3
  let off := phase + I + J + B + 4
  let bits := (List.range B).map fun q ↦ S.getD (off + q) false
  let w := S.drop (off + B)
  let n := nthUnaryToken w 0
  let m := nthUnaryToken w 1
  let B₀ := (n + 1) / 2
  if decide (phase = 0) then
    if decide (m < I) then
      packCtrlPacket .halt
    else if decide (m < I + J) then
      packCtrlPacket (.emit [] (packBucketState 0 (I + 1) 0 [] w))
    else
      packCtrlPacket (.emit [] (packBucketState 1 I J (List.replicate B₀ false) w))
  else if decide (phase = 1) then
    if incCarry bits then
      packCtrlPacket (.emit
        ([true, false] ++ encodeUnaryNat (3 * m + 2) ++ encodeUnaryNat (m - (I + J)))
        (packBucketState 2 I J (List.replicate B₀ false) w))
    else
      packCtrlPacket (.emit [true] (packBucketState 1 I J (incBits bits) w))
  else if decide (phase = 2) then
    let row := evalTaggedRedRow w n m I bits
    if incCarry bits then
      packCtrlPacket (.emit row (packBucketState 3 I J (List.replicate B₀ false) w))
    else
      packCtrlPacket (.emit row (packBucketState 2 I J (incBits bits) w))
  else if decide (phase = 3) then
    let row := evalTaggedBlueRow w n m J bits
    if incCarry bits then
      packCtrlPacket (.emit row (packBucketState 4 I J [] w))
    else
      packCtrlPacket (.emit row (packBucketState 3 I J (incBits bits) w))
  else
    packCtrlPacket (.call (packBucketState 0 I (J + 1) [] w))

/-! ### 2. Proof of `ComputableInPolyTime` for `ctrlCNFToCP` -/

private lemma poly_packBucketState {α αΓ : Type} {ea : α → List αΓ}
    {fPh fI fJ : α → ℕ} {fBits fW : α → List Bool}
    (hPh : ComputableInPolyTime ea unaryUnit fPh)
    (hI : ComputableInPolyTime ea unaryUnit fI)
    (hJ : ComputableInPolyTime ea unaryUnit fJ)
    (hBits : ComputableInPolyTime ea (id : List Bool → List Bool) fBits)
    (hW : ComputableInPolyTime ea (id : List Bool → List Bool) fW) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ packBucketState (fPh x) (fI x) (fJ x) (fBits x) (fW x)) := by
  have hB : ComputableInPolyTime ea unaryUnit (fun x ↦ (fBits x).length) :=
    hBits.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have encU : ∀ {g : α → ℕ}, ComputableInPolyTime ea unaryUnit g →
      ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (g x)) :=
    fun hg ↦ (hg.comp computableInPolyTime_encodeUnaryNat).of_eq fun _ ↦ rfl
  exact (polyTime_list_append (encU hPh)
    (polyTime_list_append (encU hI)
      (polyTime_list_append (encU hJ)
        (polyTime_list_append (encU hB) (polyTime_list_append hBits hW))))).of_eq fun _ ↦ by
    simp [packBucketState, List.append_assoc]

private lemma poly_incCarry {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fBits : α → List Bool}
    (hBits : ComputableInPolyTime ea (id : List Bool → List Bool) fBits) :
    ComputableInPolyTime ea encodeBool (fun x ↦ incCarry (fBits x)) :=
  (hBits.comp (computableInPolyTime_length (id : List Bool → List Bool))).forall_lt
    (polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hBits)
      (computableInPolyTime_snd ea unaryUnit))

private lemma poly_incBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fBits : α → List Bool}
    (hBits : ComputableInPolyTime ea (id : List Bool → List Bool) fBits) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ incBits (fBits x)) := by
  let enc1 := encodeProdList ea unaryUnit
  have hlen : ComputableInPolyTime ea unaryUnit (fun x ↦ (fBits x).length) :=
    hBits.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hget_r : ComputableInPolyTime enc1 encodeBool
      (fun p : α × ℕ ↦ (fBits p.1).getD p.2 false) :=
    polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hBits)
      (computableInPolyTime_snd ea unaryUnit)
  have hall_r : ComputableInPolyTime enc1 encodeBool
      (fun p : α × ℕ ↦ (List.range p.2).all fun t ↦ (fBits p.1).getD t false) :=
    (computableInPolyTime_snd ea unaryUnit).forall_lt
      (polyTime_list_getD (((computableInPolyTime_fst enc1 unaryUnit).comp
        (computableInPolyTime_fst ea unaryUnit)).comp hBits)
        (computableInPolyTime_snd enc1 unaryUnit))
  have hbne : ComputableInPolyTime enc1 encodeBool
      (fun p : α × ℕ ↦ bne ((fBits p.1).getD p.2 false)
        ((List.range p.2).all fun t ↦ (fBits p.1).getD t false)) :=
    (hget_r.beq_bool hall_r).not.of_eq fun p ↦ by
      cases (fBits p.1).getD p.2 false <;>
        cases ((List.range p.2).all fun t ↦ (fBits p.1).getD t false) <;> rfl
  exact hlen.build_bool_list hbne

private lemma poly_evalRawRedBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fW fBits : α → List Bool} {fN fM fR : α → ℕ}
    (hW : ComputableInPolyTime ea (id : List Bool → List Bool) fW)
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hBits : ComputableInPolyTime ea (id : List Bool → List Bool) fBits)
    (hR : ComputableInPolyTime ea unaryUnit fR) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ evalRawRedBit (fW x) (fN x) (fM x) (fBits x) (fR x)) := by
  let enc := encodeProdList ea unaryUnit
  have pFst := computableInPolyTime_fst ea unaryUnit
  have pSnd := computableInPolyTime_snd ea unaryUnit
  have hB₀ : ComputableInPolyTime ea unaryUnit (fun x ↦ (fN x + 1) / 2) :=
    polyTime_div (polyTime_add hN (computableInPolyTime_const ea unaryUnit 1))
      (computableInPolyTime_const ea unaryUnit 2)
  have hBase : ComputableInPolyTime enc unaryUnit
      (fun p : α × ℕ ↦ fN p.1 + fM p.1 + 2 + fR p.1 * (2 * fN p.1) + 2 * p.2) :=
    polyTime_add
      (polyTime_add
        (polyTime_add (polyTime_add (pFst.comp hN) (pFst.comp hM))
          (computableInPolyTime_const enc unaryUnit 2))
        (polyTime_mul (pFst.comp hR)
          (polyTime_mul (computableInPolyTime_const enc unaryUnit 2) (pFst.comp hN))))
      (polyTime_mul (computableInPolyTime_const enc unaryUnit 2) pSnd)
  have hPos : ComputableInPolyTime enc encodeBool
      (fun p : α × ℕ ↦ cnfHasPosBit (fW p.1) (fN p.1) (fM p.1) (fR p.1) p.2) :=
    polyTime_list_getD (pFst.comp hW) hBase
  have hNeg : ComputableInPolyTime enc encodeBool
      (fun p : α × ℕ ↦ cnfHasNegBit (fW p.1) (fN p.1) (fM p.1) (fR p.1) p.2) :=
    polyTime_list_getD (pFst.comp hW)
      (polyTime_add hBase (computableInPolyTime_const enc unaryUnit 1))
  have hBit : ComputableInPolyTime enc encodeBool (fun p : α × ℕ ↦ (fBits p.1).getD p.2 false) :=
    polyTime_list_getD (pFst.comp hBits) pSnd
  exact (hB₀.exists_lt ((hBit.and hPos).or (hBit.not.and hNeg))).not

private lemma poly_evalRawBlueBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fW fBits : α → List Bool} {fN fM fR : α → ℕ}
    (hW : ComputableInPolyTime ea (id : List Bool → List Bool) fW)
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hM : ComputableInPolyTime ea unaryUnit fM)
    (hBits : ComputableInPolyTime ea (id : List Bool → List Bool) fBits)
    (hR : ComputableInPolyTime ea unaryUnit fR) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ evalRawBlueBit (fW x) (fN x) (fM x) (fBits x) (fR x)) := by
  let enc := encodeProdList ea unaryUnit
  have pFst := computableInPolyTime_fst ea unaryUnit
  have pSnd := computableInPolyTime_snd ea unaryUnit
  have hB₀ : ComputableInPolyTime ea unaryUnit (fun x ↦ (fN x + 1) / 2) :=
    polyTime_div (polyTime_add hN (computableInPolyTime_const ea unaryUnit 1))
      (computableInPolyTime_const ea unaryUnit 2)
  have hRlen : ComputableInPolyTime ea unaryUnit (fun x ↦ fN x - (fN x + 1) / 2) :=
    polyTime_sub hN hB₀
  have hVar : ComputableInPolyTime enc unaryUnit (fun p : α × ℕ ↦ (fN p.1 + 1) / 2 + p.2) :=
    polyTime_add (pFst.comp hB₀) pSnd
  have hBase : ComputableInPolyTime enc unaryUnit
      (fun p : α × ℕ ↦
        fN p.1 + fM p.1 + 2 + fR p.1 * (2 * fN p.1) + 2 * ((fN p.1 + 1) / 2 + p.2)) :=
    polyTime_add
      (polyTime_add
        (polyTime_add (polyTime_add (pFst.comp hN) (pFst.comp hM))
          (computableInPolyTime_const enc unaryUnit 2))
        (polyTime_mul (pFst.comp hR)
          (polyTime_mul (computableInPolyTime_const enc unaryUnit 2) (pFst.comp hN))))
      (polyTime_mul (computableInPolyTime_const enc unaryUnit 2) hVar)
  have hPos : ComputableInPolyTime enc encodeBool
      (fun p : α × ℕ ↦
        cnfHasPosBit (fW p.1) (fN p.1) (fM p.1) (fR p.1) ((fN p.1 + 1) / 2 + p.2)) :=
    polyTime_list_getD (pFst.comp hW) hBase
  have hNeg : ComputableInPolyTime enc encodeBool
      (fun p : α × ℕ ↦
        cnfHasNegBit (fW p.1) (fN p.1) (fM p.1) (fR p.1) ((fN p.1 + 1) / 2 + p.2)) :=
    polyTime_list_getD (pFst.comp hW)
      (polyTime_add hBase (computableInPolyTime_const enc unaryUnit 1))
  have hBit : ComputableInPolyTime enc encodeBool (fun p : α × ℕ ↦ (fBits p.1).getD p.2 false) :=
    polyTime_list_getD (pFst.comp hBits) pSnd
  exact (hRlen.exists_lt ((hBit.and hPos).or (hBit.not.and hNeg))).not

/-- `ctrlCNFToCP` is computable in polynomial time on `List Bool`. -/
theorem computableInPolyTime_ctrlCNFToCP :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      ctrlCNFToCP := by
  let ea : List Bool → List Bool := id
  have hId := computableInPolyTime_id ea
  have hPh := poly_nthTok hId (computableInPolyTime_const ea unaryUnit 0)
  have hI := poly_nthTok hId (computableInPolyTime_const ea unaryUnit 1)
  have hJ := poly_nthTok hId (computableInPolyTime_const ea unaryUnit 2)
  have hB := poly_nthTok hId (computableInPolyTime_const ea unaryUnit 3)
  have hOff : ComputableInPolyTime ea unaryUnit
      (fun S ↦ nthUnaryToken S 0 + nthUnaryToken S 1 + nthUnaryToken S 2 +
        nthUnaryToken S 3 + 4) :=
    polyTime_add (polyTime_add (polyTime_add (polyTime_add hPh hI) hJ) hB)
      (computableInPolyTime_const ea unaryUnit 4)
  have hBits : ComputableInPolyTime ea ea
      (fun S ↦ (List.range (nthUnaryToken S 3)).map fun q ↦
        S.getD (nthUnaryToken S 0 + nthUnaryToken S 1 + nthUnaryToken S 2 +
          nthUnaryToken S 3 + 4 + q) false) :=
    hB.build_bool_list
      (polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hId)
        (polyTime_add ((computableInPolyTime_fst ea unaryUnit).comp hOff)
          (computableInPolyTime_snd ea unaryUnit)))
  have hW := polyTime_list_drop hId (polyTime_add hOff hB)
  have hN := poly_nthTok hW (computableInPolyTime_const ea unaryUnit 0)
  have hM := poly_nthTok hW (computableInPolyTime_const ea unaryUnit 1)
  have hB₀ := polyTime_div (polyTime_add hN (computableInPolyTime_const ea unaryUnit 1))
    (computableInPolyTime_const ea unaryUnit 2)
  have hZeroBits := polyTime_list_replicate hB₀ (computableInPolyTime_const ea encodeBool false)
  have hCarry := poly_incCarry hBits
  have hNextBits := poly_incBits hBits
  have hM1 := polyTime_add hM (computableInPolyTime_const ea unaryUnit 1)
  have pFst := computableInPolyTime_fst ea unaryUnit
  have pSnd := computableInPolyTime_snd ea unaryUnit
  -- Tagged red row in poly time:
  have hRawR := poly_evalRawRedBit (pFst.comp hW) (pFst.comp hN) (pFst.comp hM)
    (pFst.comp hBits) pSnd
  have hActR := polyTime_eq (hM.count_lt hRawR) hI
  have hRowR : ComputableInPolyTime ea ea
      (fun S ↦ evalTaggedRedRow (S.drop (nthUnaryToken S 0 + nthUnaryToken S 1 +
        nthUnaryToken S 2 + nthUnaryToken S 3 + 4 + nthUnaryToken S 3))
        (nthUnaryToken (S.drop (nthUnaryToken S 0 + nthUnaryToken S 1 +
          nthUnaryToken S 2 + nthUnaryToken S 3 + 4 + nthUnaryToken S 3)) 0)
        (nthUnaryToken (S.drop (nthUnaryToken S 0 + nthUnaryToken S 1 +
          nthUnaryToken S 2 + nthUnaryToken S 3 + 4 + nthUnaryToken S 3)) 1)
        (nthUnaryToken S 1)
        ((List.range (nthUnaryToken S 3)).map fun q ↦
          S.getD (nthUnaryToken S 0 + nthUnaryToken S 1 + nthUnaryToken S 2 +
            nthUnaryToken S 3 + 4 + q) false)) :=
    polyTime_list_append
      (polyTime_list_append (hM.build_bool_list ((pFst.comp hActR).and hRawR))
        (polyTime_list_replicate hM1 hActR.not))
      (polyTime_list_replicate hM1 (computableInPolyTime_const ea encodeBool false))
  -- Tagged blue row in poly time:
  have hRawB := poly_evalRawBlueBit (pFst.comp hW) (pFst.comp hN) (pFst.comp hM)
    (pFst.comp hBits) pSnd
  have hActB := polyTime_eq (hM.count_lt hRawB) hJ
  have hRowB : ComputableInPolyTime ea ea
      (fun S ↦ evalTaggedBlueRow (S.drop (nthUnaryToken S 0 + nthUnaryToken S 1 +
        nthUnaryToken S 2 + nthUnaryToken S 3 + 4 + nthUnaryToken S 3))
        (nthUnaryToken (S.drop (nthUnaryToken S 0 + nthUnaryToken S 1 +
          nthUnaryToken S 2 + nthUnaryToken S 3 + 4 + nthUnaryToken S 3)) 0)
        (nthUnaryToken (S.drop (nthUnaryToken S 0 + nthUnaryToken S 1 +
          nthUnaryToken S 2 + nthUnaryToken S 3 + 4 + nthUnaryToken S 3)) 1)
        (nthUnaryToken S 2)
        ((List.range (nthUnaryToken S 3)).map fun q ↦
          S.getD (nthUnaryToken S 0 + nthUnaryToken S 1 + nthUnaryToken S 2 +
            nthUnaryToken S 3 + 4 + q) false)) :=
    polyTime_list_append
      (polyTime_list_append (hM.build_bool_list ((pFst.comp hActB).and hRawB.not))
        (polyTime_list_replicate hM1 (computableInPolyTime_const ea encodeBool false)))
      (polyTime_list_replicate hM1 hActB.not)
  -- Phase branches:
  have hNil := computableInPolyTime_const ea ea ([] : List Bool)
  have hPh0 := (polyTime_lt hM hI).ite (computableInPolyTime_const ea ea (packCtrlPacket .halt))
    ((polyTime_lt hM (polyTime_add hI hJ)).ite
      (polyPackCtrlEmit hNil
        (poly_packBucketState (computableInPolyTime_const ea unaryUnit 0)
          (polyTime_add hI (computableInPolyTime_const ea unaryUnit 1))
          (computableInPolyTime_const ea unaryUnit 0) hNil hW))
      (polyPackCtrlEmit hNil
        (poly_packBucketState (computableInPolyTime_const ea unaryUnit 1) hI hJ hZeroBits hW)))
  let encU {g : List Bool → ℕ} (hg : ComputableInPolyTime ea unaryUnit g) :
      ComputableInPolyTime ea ea (fun x ↦ encodeUnaryNat (g x)) :=
    (hg.comp computableInPolyTime_encodeUnaryNat).of_eq fun _ ↦ rfl
  have hHdrChunk := polyTime_list_append
    (polyTime_list_append (computableInPolyTime_const ea ea [true, false])
      (encU (polyTime_add (polyTime_mul (computableInPolyTime_const ea unaryUnit 3) hM)
        (computableInPolyTime_const ea unaryUnit 2))))
    (encU (polyTime_sub hM (polyTime_add hI hJ)))
  have hPh1 := hCarry.ite
    (polyPackCtrlEmit hHdrChunk
      (poly_packBucketState (computableInPolyTime_const ea unaryUnit 2) hI hJ hZeroBits hW))
    (polyPackCtrlEmit (computableInPolyTime_const ea ea [true])
      (poly_packBucketState (computableInPolyTime_const ea unaryUnit 1) hI hJ hNextBits hW))
  have hPh2 := hCarry.ite
    (polyPackCtrlEmit hRowR
      (poly_packBucketState (computableInPolyTime_const ea unaryUnit 3) hI hJ hZeroBits hW))
    (polyPackCtrlEmit hRowR
      (poly_packBucketState (computableInPolyTime_const ea unaryUnit 2) hI hJ hNextBits hW))
  have hPh3 := hCarry.ite
    (polyPackCtrlEmit hRowB
      (poly_packBucketState (computableInPolyTime_const ea unaryUnit 4) hI hJ hNil hW))
    (polyPackCtrlEmit hRowB
      (poly_packBucketState (computableInPolyTime_const ea unaryUnit 3) hI hJ hNextBits hW))
  have hPh4 := polyPackCtrlCall
    (poly_packBucketState (computableInPolyTime_const ea unaryUnit 0) hI
      (polyTime_add hJ (computableInPolyTime_const ea unaryUnit 1)) hNil hW)
  exact ((polyTime_eq hPh (computableInPolyTime_const ea unaryUnit 0)).ite hPh0
    ((polyTime_eq hPh (computableInPolyTime_const ea unaryUnit 1)).ite hPh1
      ((polyTime_eq hPh (computableInPolyTime_const ea unaryUnit 2)).ite hPh2
        ((polyTime_eq hPh (computableInPolyTime_const ea unaryUnit 3)).ite hPh3 hPh4)))).of_eq
    fun S ↦ rfl

/-! ### 3. Exact Unpacking, Row Agreement, and Streaming Execution Certificate -/

private lemma unpack_packBucketState (phase I J : ℕ) (bits w : List Bool) :
    let S := packBucketState phase I J bits w
    nthUnaryToken S 0 = phase ∧
    nthUnaryToken S 1 = I ∧
    nthUnaryToken S 2 = J ∧
    nthUnaryToken S 3 = bits.length ∧
    ((List.range bits.length).map fun q ↦ S.getD (phase + I + J + bits.length + 4 + q) false) =
      bits ∧
    S.drop (phase + I + J + bits.length + 4 + bits.length) = w := by
  intro S
  have hS : S = encodeUnaryNat phase ++ (encodeUnaryNat I ++ (encodeUnaryNat J ++
      (encodeUnaryNat bits.length ++ (bits ++ w)))) := by
    simp [S, packBucketState, List.append_assoc]
  have ht0 : nthUnaryToken S 0 = phase := by
    rw [hS, nthUnaryToken_encodeUnaryNat_append]
  have ht1 : nthUnaryToken S 1 = I := by
    rw [hS, nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_encodeUnaryNat_append]
  have ht2 : nthUnaryToken S 2 = J := by
    rw [hS, nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_encodeUnaryNat_append]
  have ht3 : nthUnaryToken S 3 = bits.length := by
    rw [hS, nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_encodeUnaryNat_append]
    dsimp only
    rw [nthUnaryToken_encodeUnaryNat_append]
  let pref := encodeUnaryNat phase ++ encodeUnaryNat I ++ encodeUnaryNat J ++
    encodeUnaryNat bits.length
  have hplen : pref.length = phase + I + J + bits.length + 4 := by
    simp only [pref, List.length_append, encodeUnaryNat_def, List.length_replicate,
      List.length_singleton]
    ring
  have hS_pref : S = pref ++ (bits ++ w) := by simp [S, pref, packBucketState, List.append_assoc]
  have hbits : ((List.range bits.length).map fun q ↦
      S.getD (phase + I + J + bits.length + 4 + q) false) = bits := by
    refine List.ext_getElem (by simp) fun q hq1 hq2 ↦ ?_
    simp only [List.length_map, List.length_range] at hq1
    rw [List.getElem_map, List.getElem_range, hS_pref, ← hplen]
    have hlt1 : pref.length + q < (pref ++ (bits ++ w)).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, Option.getD_some]
    exact List.getElem_append_left hq1
  have hdrop : S.drop (phase + I + J + bits.length + 4 + bits.length) = w := by
    have hS2 : S = (pref ++ bits) ++ w := by simp [hS_pref, List.append_assoc]
    have hlen2 : (pref ++ bits).length = phase + I + J + bits.length + 4 + bits.length := by
      rw [List.length_append, hplen]
    rw [hS2, ← hlen2, List.drop_left]
  exact ⟨ht0, ht1, ht2, ht3, hbits, hdrop⟩

private lemma getD_append_add (A B : List Bool) (q : ℕ) :
    (A ++ B).getD (A.length + q) false = B.getD q false := by
  induction A with
  | nil => simp
  | cons _ _ ih =>
    rw [List.cons_append, List.length_cons, Nat.succ_add, List.getD_cons_succ]
    exact ih

private lemma getD_flatMap_encodeClauseBits {n : ℕ} (cs : List (Fin n → Bool × Bool))
    {r t : ℕ} (hr : r < cs.length) (ht : t < 2 * n) :
    (cs.flatMap encodeClauseBits).getD (r * (2 * n) + t) false =
      (encodeClauseBits (cs[r]'hr)).getD t false := by
  induction cs generalizing r with
  | nil => exact absurd hr (Nat.not_lt_zero _)
  | cons c cs' ih =>
    cases r with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      have hlen : (encodeClauseBits c).length = 2 * n := length_encodeClauseBits c
      have hlt_app : t < (encodeClauseBits c ++ cs'.flatMap encodeClauseBits).length := by
        rw [List.length_append, hlen]; omega
      have hlt_c : t < (encodeClauseBits c).length := by rw [hlen]; exact ht
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_app,
        List.getElem_append_left hlt_c, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt_c]
    | succ r' =>
      have hr' : r' < cs'.length := Nat.lt_of_succ_lt_succ hr
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (encodeClauseBits c).length = 2 * n := length_encodeClauseBits c
      have hidx : (r' + 1) * (2 * n) + t = (encodeClauseBits c).length + (r' * (2 * n) + t) := by
        rw [hlen]; ring
      rw [hidx, getD_append_add]
      exact ih hr'

private lemma cnfHasPosNeg_encodeBoundedCNF (Φ : BoundedCNFInstance)
    {r v : ℕ} (hr : r < Φ.clauses.length) (hv : v < Φ.numVars) :
    cnfHasPosBit (encodeBoundedCNF Φ) Φ.numVars Φ.clauses.length r v =
      ((Φ.clauses[r]'hr) ⟨v, hv⟩).1 ∧
    cnfHasNegBit (encodeBoundedCNF Φ) Φ.numVars Φ.clauses.length r v =
      ((Φ.clauses[r]'hr) ⟨v, hv⟩).2 := by
  let hdr := encodeUnaryNat Φ.numVars ++ encodeUnaryNat Φ.clauses.length
  have hhdr_len : hdr.length = Φ.numVars + Φ.clauses.length + 2 := by
    simp only [hdr, List.length_append, encodeUnaryNat_def, List.length_replicate,
      List.length_singleton]
    ring
  have hw : encodeBoundedCNF Φ = hdr ++ Φ.clauses.flatMap encodeClauseBits := by
    simp [encodeBoundedCNF_def, hdr, List.append_assoc]
  have h2v : 2 * v < 2 * Φ.numVars := by omega
  have h2v1 : 2 * v + 1 < 2 * Φ.numVars := by omega
  have hpair := getElem?_encodeClauseBits (Φ.clauses[r]'hr) ⟨v, hv⟩
  constructor
  · dsimp only [cnfHasPosBit]
    rw [hw, show Φ.numVars + Φ.clauses.length + 2 + r * (2 * Φ.numVars) + 2 * v =
      hdr.length + (r * (2 * Φ.numVars) + 2 * v) by rw [hhdr_len]; ring]
    rw [getD_append_add, getD_flatMap_encodeClauseBits Φ.clauses hr h2v,
      List.getD_eq_getElem?_getD, hpair.1]
    rfl
  · dsimp only [cnfHasNegBit]
    rw [hw, show Φ.numVars + Φ.clauses.length + 2 + r * (2 * Φ.numVars) + 2 * v + 1 =
      hdr.length + (r * (2 * Φ.numVars) + (2 * v + 1)) by rw [hhdr_len]; ring]
    rw [getD_append_add, getD_flatMap_encodeClauseBits Φ.clauses hr h2v1,
      List.getD_eq_getElem?_getD, hpair.2]
    rfl

private lemma evalRawRedBit_eq_cnfRedVec (Φ : BoundedCNFInstance)
    (i : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) (r : Fin Φ.clauses.length) :
    evalRawRedBit (encodeBoundedCNF Φ) Φ.numVars Φ.clauses.length
      (natBitList (cnfSplitLeftLen Φ.numVars) i.val) r.val = cnfRedVec Φ i r := by
  dsimp only [evalRawRedBit]
  rw [cnfRedVec_def, ← cnfSplitLeftLen_def, Bool.not_inj_iff, Bool.eq_iff_iff, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv_mem, hv_sat⟩
    have hv_lt : v < cnfSplitLeftLen Φ.numVars := List.mem_range.mp hv_mem
    let vf : Fin (cnfSplitLeftLen Φ.numVars) := ⟨v, hv_lt⟩
    have hbit : (natBitList (cnfSplitLeftLen Φ.numVars) i.val).getD v false =
        cnfLeftAssign Φ.numVars i vf := by
      simp [natBitList_def, cnfLeftAssign_def, List.getD_eq_getElem?_getD, hv_lt, vf]
    have hpn := cnfHasPosNeg_encodeBoundedCNF Φ r.isLt (leftIdx_lt vf)
    rw [hbit, hpn.1, hpn.2] at hv_sat
    refine ⟨vf, ?_⟩
    cases hb : cnfLeftAssign Φ.numVars i vf
    · simp only [hb, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or] at hv_sat
      exact Or.inr ⟨rfl, hv_sat⟩
    · simp only [hb, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false] at hv_sat
      exact Or.inl ⟨rfl, hv_sat⟩
  · rintro ⟨vf, hsat⟩
    refine ⟨vf.val, List.mem_range.mpr vf.isLt, ?_⟩
    have hbit : (natBitList (cnfSplitLeftLen Φ.numVars) i.val).getD vf.val false =
        cnfLeftAssign Φ.numVars i vf := by
      simp [natBitList_def, cnfLeftAssign_def, List.getD_eq_getElem?_getD, vf.isLt]
    have hpn := cnfHasPosNeg_encodeBoundedCNF Φ r.isLt (leftIdx_lt vf)
    rw [hbit, hpn.1, hpn.2]
    rcases hsat with ⟨ht, hp⟩ | ⟨hf, hn⟩
    · simp [ht, hp]
    · simp [hf, hn]

private lemma evalRawBlueBit_eq_cnfBlueVec (Φ : BoundedCNFInstance)
    (j : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) (r : Fin Φ.clauses.length) :
    evalRawBlueBit (encodeBoundedCNF Φ) Φ.numVars Φ.clauses.length
      (natBitList (cnfSplitLeftLen Φ.numVars) j.val) r.val = cnfBlueVec Φ j r := by
  dsimp only [evalRawBlueBit]
  rw [cnfBlueVec_def, ← cnfSplitRightLen_def, ← cnfSplitLeftLen_def, Bool.not_inj_iff,
    Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv_mem, hv_sat⟩
    have hv_lt : v < cnfSplitRightLen Φ.numVars := List.mem_range.mp hv_mem
    let vf : Fin (cnfSplitRightLen Φ.numVars) := ⟨v, hv_lt⟩
    have hv_left : v < cnfSplitLeftLen Φ.numVars := rightIdx_lt_left vf
    have hbit : (natBitList (cnfSplitLeftLen Φ.numVars) j.val).getD v false =
        cnfRightAssign Φ.numVars j vf := by
      simp [natBitList_def, cnfRightAssign_def, List.getD_eq_getElem?_getD, hv_left, vf]
    have hpn := cnfHasPosNeg_encodeBoundedCNF Φ r.isLt (addRightIdx_lt vf)
    rw [hbit, hpn.1, hpn.2] at hv_sat
    refine ⟨vf, ?_⟩
    cases hb : cnfRightAssign Φ.numVars j vf
    · simp only [hb, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or] at hv_sat
      exact Or.inr ⟨rfl, hv_sat⟩
    · simp only [hb, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false] at hv_sat
      exact Or.inl ⟨rfl, hv_sat⟩
  · rintro ⟨vf, hsat⟩
    refine ⟨vf.val, List.mem_range.mpr vf.isLt, ?_⟩
    have hv_left : vf.val < cnfSplitLeftLen Φ.numVars := rightIdx_lt_left vf
    have hbit : (natBitList (cnfSplitLeftLen Φ.numVars) j.val).getD vf.val false =
        cnfRightAssign Φ.numVars j vf := by
      simp [natBitList_def, cnfRightAssign_def, List.getD_eq_getElem?_getD, hv_left]
    have hpn := cnfHasPosNeg_encodeBoundedCNF Φ r.isLt (addRightIdx_lt vf)
    rw [hbit, hpn.1, hpn.2]
    rcases hsat with ⟨ht, hp⟩ | ⟨hf, hn⟩
    · simp [ht, hp]
    · simp [hf, hn]

private lemma filter_range_length_eq_hammingWeight {m : ℕ} (f : Fin m → Bool)
    (g : ℕ → Bool) (hfg : ∀ r : Fin m, g r.val = f r) :
    ((List.range m).filter g).length = BooleanCircuit.hammingWeight f := by
  have hmap : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun k hk1 hk2 ↦ by simp
  rw [← hmap, List.filter_map, List.length_map]
  have hfeq : (g ∘ Fin.val) = f := funext fun r ↦ hfg r
  rw [hfeq, BooleanCircuit.hammingWeight_def]
  have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext r
  simp

private lemma evalTaggedRedRow_eq (Φ : BoundedCNFInstance) (I J : ℕ)
    (i : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) :
    evalTaggedRedRow (encodeBoundedCNF Φ) Φ.numVars Φ.clauses.length I
      (natBitList (cnfSplitLeftLen Φ.numVars) i.val) =
      (List.finRange (3 * Φ.clauses.length + 2)).map
        (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inl (i, idx))) := by
  rw [map_finRange_cnfTaggedBucket_inl]
  dsimp only [evalTaggedRedRow]
  have hwt := filter_range_length_eq_hammingWeight (cnfRedVec Φ i)
    (evalRawRedBit (encodeBoundedCNF Φ) Φ.numVars Φ.clauses.length
      (natBitList (cnfSplitLeftLen Φ.numVars) i.val))
    (evalRawRedBit_eq_cnfRedVec Φ i)
  rw [hwt]
  congr 2
  refine List.ext_getElem (by simp) fun r hr1 hr2 ↦ ?_
  simp only [List.length_map, List.length_range] at hr1
  simp [evalRawRedBit_eq_cnfRedVec Φ i ⟨r, hr1⟩]

private lemma evalTaggedBlueRow_eq (Φ : BoundedCNFInstance) (I J : ℕ)
    (j : Fin (2 ^ cnfSplitLeftLen Φ.numVars)) :
    evalTaggedBlueRow (encodeBoundedCNF Φ) Φ.numVars Φ.clauses.length J
      (natBitList (cnfSplitLeftLen Φ.numVars) j.val) =
      (List.finRange (3 * Φ.clauses.length + 2)).map
        (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inr (j, idx))) := by
  rw [map_finRange_cnfTaggedBucket_inr]
  dsimp only [evalTaggedBlueRow]
  have hwt := filter_range_length_eq_hammingWeight (cnfBlueVec Φ j)
    (evalRawBlueBit (encodeBoundedCNF Φ) Φ.numVars Φ.clauses.length
      (natBitList (cnfSplitLeftLen Φ.numVars) j.val))
    (evalRawBlueBit_eq_cnfBlueVec Φ j)
  rw [hwt]
  congr 2
  refine List.ext_getElem (by simp) fun r hr1 hr2 ↦ ?_
  simp only [List.length_map, List.length_range] at hr1
  simp [evalRawBlueBit_eq_cnfBlueVec Φ j ⟨r, hr1⟩]

private lemma state_len_le_bound (Φ : BoundedCNFInstance) (phase I J : ℕ) (bits : List Bool)
    (hph : phase ≤ 4) (hI : I ≤ Φ.clauses.length + 1) (hJ : J ≤ Φ.clauses.length + 1)
    (hB : bits.length ≤ cnfSplitLeftLen Φ.numVars) :
    (packBucketState phase I J bits (encodeBoundedCNF Φ)).length ≤
      3 * (encodeBoundedCNF Φ).length + 10 := by
  rw [length_packBucketState, length_encodeBoundedCNF]
  have hBL : cnfSplitLeftLen Φ.numVars ≤ Φ.numVars := cnfSplitLeftLen_le Φ.numVars
  omega

private lemma w_tokens_eq (Φ : BoundedCNFInstance) :
    nthUnaryToken (encodeBoundedCNF Φ) 0 = Φ.numVars ∧
    nthUnaryToken (encodeBoundedCNF Φ) 1 = Φ.clauses.length := by
  have hw : encodeBoundedCNF Φ =
      encodeUnaryNat Φ.numVars ++ (encodeUnaryNat Φ.clauses.length ++
        Φ.clauses.flatMap encodeClauseBits) := by
    simp [encodeBoundedCNF_def, List.append_assoc]
  refine ⟨by rw [hw, nthUnaryToken_encodeUnaryNat_append], ?_⟩
  rw [hw, nthUnaryToken_encodeUnaryNat_append]
  dsimp only
  rw [nthUnaryToken_encodeUnaryNat_append]

private lemma flatMap_drop_finRange_succ {N r : ℕ} (f : Fin N → List Bool) (hr : r < N) :
    ((List.finRange N).drop (N - (r + 1))).flatMap f =
      f ⟨N - (r + 1), by omega⟩ ++ ((List.finRange N).drop (N - r)).flatMap f := by
  have hlt : N - (r + 1) < (List.finRange N).length := by simp; omega
  have hdrop : (List.finRange N).drop (N - (r + 1)) =
      (List.finRange N)[N - (r + 1)] :: (List.finRange N).drop (N - (r + 1) + 1) :=
    List.drop_eq_getElem_cons hlt
  have hidx : N - (r + 1) + 1 = N - r := by omega
  rw [hdrop, hidx, List.flatMap_cons]
  simp

private lemma flatMap_drop_finRange_one {N : ℕ} (f : Fin N → List Bool) (hN : 0 < N) :
    ((List.finRange N).drop (N - 1)).flatMap f = f ⟨N - 1, by omega⟩ := by
  have hs := flatMap_drop_finRange_succ (r := 0) f hN
  have hnil : (List.finRange N).drop N = [] := List.drop_of_length_le (by simp)
  simpa [hnil] using hs

private def bucketHdrTail (m I J : ℕ) : List Bool :=
  [false] ++ encodeUnaryNat (3 * m + 2) ++ encodeUnaryNat (m - (I + J))

private lemma ctrlExec_vec_phase (Φ : BoundedCNFInstance)
    {oracle : List Bool → Bool} {validQuery : List Bool → Prop} {callCost : List Bool → ℕ}
    {ph I J : ℕ} (hph : ph ≤ 4) (hI : I ≤ Φ.clauses.length) (hJ : J ≤ Φ.clauses.length)
    (nextBits : List Bool) (row : Fin (2 ^ cnfSplitLeftLen Φ.numVars) → List Bool)
    (hrow_len : ∀ i, (row i).length = 3 * Φ.clauses.length + 2)
    (hstep_last : ∀ (k : ℕ) (hk : k < 2 ^ cnfSplitLeftLen Φ.numVars),
      incCarry (natBitList (cnfSplitLeftLen Φ.numVars) k) = true →
      ctrlCNFToCP (packBucketState ph I J
        (natBitList (cnfSplitLeftLen Φ.numVars) k) (encodeBoundedCNF Φ)) =
        packCtrlPacket (.emit (row ⟨k, hk⟩)
          (packBucketState (ph + 1) I J nextBits (encodeBoundedCNF Φ))))
    (hstep_mid : ∀ (k : ℕ) (hk : k < 2 ^ cnfSplitLeftLen Φ.numVars) (b' : List Bool),
      incCarry (natBitList (cnfSplitLeftLen Φ.numVars) k) = false →
      incBits (natBitList (cnfSplitLeftLen Φ.numVars) k) = b' →
      ctrlCNFToCP (packBucketState ph I J
        (natBitList (cnfSplitLeftLen Φ.numVars) k) (encodeBoundedCNF Φ)) =
        packCtrlPacket (.emit (row ⟨k, hk⟩) (packBucketState ph I J b' (encodeBoundedCNF Φ))))
    {ans : Bool} {R_next C_next : ℕ} :
    ∀ (r : ℕ), r < 2 ^ cnfSplitLeftLen Φ.numVars → ∀ (qRev : List Bool),
      BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
        (packBucketState (ph + 1) I J nextBits (encodeBoundedCNF Φ))
        ((((List.finRange (2 ^ cnfSplitLeftLen Φ.numVars)).drop
            (2 ^ cnfSplitLeftLen Φ.numVars - (r + 1))).flatMap row).reverse ++ qRev)
        ans R_next C_next →
      BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
        (packBucketState ph I J
          (natBitList (cnfSplitLeftLen Φ.numVars) (2 ^ cnfSplitLeftLen Φ.numVars - (r + 1)))
          (encodeBoundedCNF Φ))
        qRev ans ((r + 1) + R_next) ((r + 1) * (3 * Φ.clauses.length + 2) + C_next)
  | 0, hr, qRev, hpost => by
    let B := cnfSplitLeftLen Φ.numVars
    let k := 2 ^ B - 1
    have hk_lt : k < 2 ^ B := by dsimp only [k, B] at hr ⊢; omega
    have hk_succ : ¬ (k + 1 < 2 ^ B) := by dsimp only [k, B] at hr ⊢; omega
    have hinc := incLittleEndian_natBitList B k hk_lt
    simp only [hk_succ, ↓reduceIte, ← incBits_incCarry_eq] at hinc
    have hstep := hstep_last k hk_lt (congrArg Prod.snd hinc)
    have hdrop1 := flatMap_drop_finRange_one (N := 2 ^ B) row (by dsimp only [B] at hr ⊢; omega)
    dsimp only [B, k] at hdrop1 hstep ⊢
    rw [Nat.zero_add, hdrop1] at hpost
    have hslen := state_len_le_bound Φ ph I J (natBitList B k) hph (by omega) (by omega)
      (by simp [natBitList_def, B])
    have hemit := BitCtrlExec.emit hslen hstep hpost
    rw [hrow_len] at hemit
    simpa [Nat.one_mul, Nat.add_comm] using hemit
  | r + 1, hr, qRev, hpost => by
    let B := cnfSplitLeftLen Φ.numVars
    let k := 2 ^ B - (r + 2)
    have hk_lt : k < 2 ^ B := by dsimp only [k, B] at hr ⊢; omega
    have hk_succ : k + 1 < 2 ^ B := by dsimp only [k, B] at hr ⊢; omega
    have hk1_eq : k + 1 = 2 ^ B - (r + 1) := by dsimp only [k, B] at hr ⊢; omega
    have hinc := incLittleEndian_natBitList B k hk_lt
    simp only [hk_succ, ↓reduceIte, ← incBits_incCarry_eq] at hinc
    rw [hk1_eq] at hinc
    have hstep := hstep_mid k hk_lt _ (congrArg Prod.snd hinc) (congrArg Prod.fst hinc)
    have hdrop2 := flatMap_drop_finRange_succ (N := 2 ^ B) (r := r + 1) row
      (by dsimp only [B] at hr ⊢; exact hr)
    dsimp only [B, k] at hdrop2 hstep ⊢
    rw [hdrop2, List.reverse_append, List.append_assoc] at hpost
    have ih := ctrlExec_vec_phase Φ hph hI hJ nextBits row hrow_len hstep_last hstep_mid
      r (by omega) _ hpost
    have hslen := state_len_le_bound Φ ph I J (natBitList B k) hph (by omega) (by omega)
      (by simp [natBitList_def, B])
    have hemit := BitCtrlExec.emit hslen hstep ih
    rw [hrow_len] at hemit
    have hR_eq : (r + 1 + R_next) + 1 = (r + 1 + 1) + R_next := by omega
    have hC_eq : (3 * Φ.clauses.length + 2) + ((r + 1) * (3 * Φ.clauses.length + 2) + C_next) =
        (r + 1 + 1) * (3 * Φ.clauses.length + 2) + C_next := by ring
    rw [hR_eq, hC_eq] at hemit
    exact hemit

private lemma ctrlExec_phase3 (Φ : BoundedCNFInstance)
    {oracle : List Bool → Bool} {validQuery : List Bool → Prop} {callCost : List Bool → ℕ}
    {I J : ℕ} (hI : I ≤ Φ.clauses.length) (hJ : J ≤ Φ.clauses.length) {ans : Bool} {R₄ C₄ : ℕ}
    (r : ℕ) (hr : r < 2 ^ cnfSplitLeftLen Φ.numVars) (qRev : List Bool)
    (hpost : BitCtrlExec ctrlCNFToCP oracle validQuery callCost
      (3 * (encodeBoundedCNF Φ).length + 10)
      (packBucketState 4 I J [] (encodeBoundedCNF Φ))
      ((((List.finRange (2 ^ cnfSplitLeftLen Φ.numVars)).drop
          (2 ^ cnfSplitLeftLen Φ.numVars - (r + 1))).flatMap fun j ↦
        (List.finRange (3 * Φ.clauses.length + 2)).map
          (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inr (j, idx)))).reverse ++ qRev)
      ans R₄ C₄) :
    BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
      (packBucketState 3 I J
        (natBitList (cnfSplitLeftLen Φ.numVars) (2 ^ cnfSplitLeftLen Φ.numVars - (r + 1)))
        (encodeBoundedCNF Φ))
      qRev ans ((r + 1) + R₄) ((r + 1) * (3 * Φ.clauses.length + 2) + C₄) := by
  have hwtok := w_tokens_eq Φ
  refine ctrlExec_vec_phase Φ (by omega) hI hJ [] _ (fun _ ↦ by simp) ?_ ?_ r hr qRev hpost
  · intro k hk hcarry
    have hunp := unpack_packBucketState 3 I J (natBitList (cnfSplitLeftLen Φ.numVars) k)
      (encodeBoundedCNF Φ)
    dsimp only [ctrlCNFToCP]
    rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2,
      hwtok.1, hwtok.2, hcarry, evalTaggedBlueRow_eq Φ I J ⟨k, hk⟩]
    rfl
  · intro k hk b' hcarry hbits'
    have hunp := unpack_packBucketState 3 I J (natBitList (cnfSplitLeftLen Φ.numVars) k)
      (encodeBoundedCNF Φ)
    dsimp only [ctrlCNFToCP]
    rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2,
      hwtok.1, hwtok.2, hcarry, hbits', evalTaggedBlueRow_eq Φ I J ⟨k, hk⟩]
    rfl

private lemma ctrlExec_phase2 (Φ : BoundedCNFInstance)
    {oracle : List Bool → Bool} {validQuery : List Bool → Prop} {callCost : List Bool → ℕ}
    {I J : ℕ} (hI : I ≤ Φ.clauses.length) (hJ : J ≤ Φ.clauses.length) {ans : Bool} {R₃ C₃ : ℕ}
    (r : ℕ) (hr : r < 2 ^ cnfSplitLeftLen Φ.numVars) (qRev : List Bool)
    (hpost : BitCtrlExec ctrlCNFToCP oracle validQuery callCost
      (3 * (encodeBoundedCNF Φ).length + 10)
      (packBucketState 3 I J (natBitList (cnfSplitLeftLen Φ.numVars) 0) (encodeBoundedCNF Φ))
      ((((List.finRange (2 ^ cnfSplitLeftLen Φ.numVars)).drop
          (2 ^ cnfSplitLeftLen Φ.numVars - (r + 1))).flatMap fun i ↦
        (List.finRange (3 * Φ.clauses.length + 2)).map
          (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inl (i, idx)))).reverse ++ qRev)
      ans R₃ C₃) :
    BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
      (packBucketState 2 I J
        (natBitList (cnfSplitLeftLen Φ.numVars) (2 ^ cnfSplitLeftLen Φ.numVars - (r + 1)))
        (encodeBoundedCNF Φ))
      qRev ans ((r + 1) + R₃) ((r + 1) * (3 * Φ.clauses.length + 2) + C₃) := by
  have hwtok := w_tokens_eq Φ
  refine ctrlExec_vec_phase Φ (by omega) hI hJ (natBitList (cnfSplitLeftLen Φ.numVars) 0) _
    (fun _ ↦ by simp) ?_ ?_ r hr qRev hpost
  · intro k hk hcarry
    have hunp := unpack_packBucketState 2 I J (natBitList (cnfSplitLeftLen Φ.numVars) k)
      (encodeBoundedCNF Φ)
    dsimp only [ctrlCNFToCP]
    rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2,
      hwtok.1, hwtok.2, hcarry, evalTaggedRedRow_eq Φ I J ⟨k, hk⟩]
    simp only [cnfSplitLeftLen_def, natBitList_zero]
    rfl
  · intro k hk b' hcarry hbits'
    have hunp := unpack_packBucketState 2 I J (natBitList (cnfSplitLeftLen Φ.numVars) k)
      (encodeBoundedCNF Φ)
    dsimp only [ctrlCNFToCP]
    rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2,
      hwtok.1, hwtok.2, hcarry, hbits', evalTaggedRedRow_eq Φ I J ⟨k, hk⟩]
    rfl

private lemma ctrlExec_phase1 (Φ : BoundedCNFInstance)
    {oracle : List Bool → Bool} {validQuery : List Bool → Prop} {callCost : List Bool → ℕ}
    {I J : ℕ} (hI : I ≤ Φ.clauses.length) (hJ : J ≤ Φ.clauses.length)
    {ans : Bool} {R₂ C₂ : ℕ} :
    ∀ (r : ℕ), r < 2 ^ cnfSplitLeftLen Φ.numVars → ∀ (qRev : List Bool),
      BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
        (packBucketState 2 I J (natBitList (cnfSplitLeftLen Φ.numVars) 0) (encodeBoundedCNF Φ))
        ((List.replicate (r + 1) true ++ bucketHdrTail Φ.clauses.length I J).reverse ++ qRev)
        ans R₂ C₂ →
      BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
        (packBucketState 1 I J
          (natBitList (cnfSplitLeftLen Φ.numVars) (2 ^ cnfSplitLeftLen Φ.numVars - (r + 1)))
          (encodeBoundedCNF Φ))
        qRev ans ((r + 1) + R₂) ((r + 1) + (bucketHdrTail Φ.clauses.length I J).length + C₂)
  | 0, hr, qRev, hpost => by
    let B := cnfSplitLeftLen Φ.numVars
    let k := 2 ^ B - 1
    have hk_lt : k < 2 ^ B := by dsimp only [k, B] at hr ⊢; omega
    have hk_succ : ¬ (k + 1 < 2 ^ B) := by dsimp only [k, B] at hr ⊢; omega
    have hinc := incLittleEndian_natBitList B k hk_lt
    simp only [hk_succ, ↓reduceIte, ← incBits_incCarry_eq] at hinc
    have hcarry : incCarry (natBitList B k) = true := congrArg Prod.snd hinc
    have hunp := unpack_packBucketState 1 I J (natBitList B k) (encodeBoundedCNF Φ)
    have hwtok := w_tokens_eq Φ
    have hchunk_eq : [true, false] ++ encodeUnaryNat (3 * Φ.clauses.length + 2) ++
        encodeUnaryNat (Φ.clauses.length - (I + J)) =
        List.replicate 1 true ++ bucketHdrTail Φ.clauses.length I J := by
      simp [bucketHdrTail]
    have hstep : ctrlCNFToCP (packBucketState 1 I J (natBitList B k) (encodeBoundedCNF Φ)) =
        packCtrlPacket (.emit (List.replicate 1 true ++ bucketHdrTail Φ.clauses.length I J)
          (packBucketState 2 I J (natBitList B 0) (encodeBoundedCNF Φ))) := by
      dsimp only [ctrlCNFToCP]
      rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2,
        hwtok.1, hwtok.2, hcarry, hchunk_eq]
      simp only [B, cnfSplitLeftLen_def, natBitList_zero]
      rfl
    have hslen := state_len_le_bound Φ 1 I J (natBitList B k) (by omega) (by omega) (by omega)
      (by simp [natBitList_def, B])
    have hemit := BitCtrlExec.emit hslen hstep hpost
    simpa [List.length_append, Nat.add_assoc, Nat.add_comm] using hemit
  | r + 1, hr, qRev, hpost => by
    let B := cnfSplitLeftLen Φ.numVars
    let k := 2 ^ B - (r + 2)
    have hk_lt : k < 2 ^ B := by dsimp only [k, B] at hr ⊢; omega
    have hk_succ : k + 1 < 2 ^ B := by dsimp only [k, B] at hr ⊢; omega
    have hk1_eq : k + 1 = 2 ^ B - (r + 1) := by dsimp only [k, B] at hr ⊢; omega
    have hinc := incLittleEndian_natBitList B k hk_lt
    simp only [hk_succ, ↓reduceIte, ← incBits_incCarry_eq] at hinc
    rw [hk1_eq] at hinc
    have hbits' : incBits (natBitList B k) = natBitList B (2 ^ B - (r + 1)) :=
      congrArg Prod.fst hinc
    have hcarry : incCarry (natBitList B k) = false := congrArg Prod.snd hinc
    have hunp := unpack_packBucketState 1 I J (natBitList B k) (encodeBoundedCNF Φ)
    have hwtok := w_tokens_eq Φ
    have hstep : ctrlCNFToCP (packBucketState 1 I J (natBitList B k) (encodeBoundedCNF Φ)) =
        packCtrlPacket (.emit [true]
          (packBucketState 1 I J (natBitList B (2 ^ B - (r + 1))) (encodeBoundedCNF Φ))) := by
      dsimp only [ctrlCNFToCP]
      rw [hunp.1, hunp.2.1, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2,
        hwtok.1, hwtok.2, hcarry, hbits']
      rfl
    have hrep_eq :
        (List.replicate (r + 2) true ++ bucketHdrTail Φ.clauses.length I J).reverse ++ qRev =
        (List.replicate (r + 1) true ++ bucketHdrTail Φ.clauses.length I J).reverse ++
          ([true].reverse ++ qRev) := by
      rw [List.replicate_succ, List.cons_append, List.reverse_cons, List.append_assoc]
      rfl
    rw [hrep_eq] at hpost
    have ih := ctrlExec_phase1 Φ hI hJ r (by omega) ([true].reverse ++ qRev) hpost
    have hslen := state_len_le_bound Φ 1 I J (natBitList B k) (by omega) (by omega) (by omega)
      (by simp [natBitList_def, B])
    have hemit := BitCtrlExec.emit hslen hstep ih
    simp only [List.length_singleton] at hemit
    have hR_eq : (r + 1 + R₂) + 1 = (r + 1 + 1) + R₂ := by omega
    have hC_eq : 1 + (r + 1 + (bucketHdrTail Φ.clauses.length I J).length + C₂) =
        (r + 1 + 1) + (bucketHdrTail Φ.clauses.length I J).length + C₂ := by
      omega
    rw [hR_eq, hC_eq] at hemit
    exact hemit

private lemma ctrlExec_valid_bucket (Φ : BoundedCNFInstance)
    {oracle : List Bool → Bool} {validQuery : List Bool → Prop} {callCost : List Bool → ℕ}
    {I J : ℕ} (hIJ : I + J ≤ Φ.clauses.length)
    (hValid : validQuery (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)))
    {ans : Bool} {R_rem C_rem : ℕ}
    (hCont : oracle (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) = true ∧
        ans = true ∧ R_rem = 0 ∧ C_rem = 0 ∨
      oracle (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) = false ∧
        BitCtrlExec ctrlCNFToCP oracle validQuery callCost
          (3 * (encodeBoundedCNF Φ).length + 10)
          (packBucketState 0 I (J + 1) [] (encodeBoundedCNF Φ)) [] ans R_rem C_rem) :
    let q := encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)
    ∃ R_tot C_tot : ℕ,
      R_tot ≤ (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) + R_rem ∧
      C_tot ≤ 2 * q.length + callCost q + C_rem ∧
      BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
        (packBucketState 0 I J [] (encodeBoundedCNF Φ)) [] ans R_tot C_tot := by
  intro q
  have hI : I ≤ Φ.clauses.length := by omega
  have hJ : J ≤ Φ.clauses.length := by omega
  let B := cnfSplitLeftLen Φ.numVars
  let N := 2 ^ B
  have hN_pos : 1 ≤ N := Nat.one_le_pow B 2 (by norm_num)
  have hrN : N - 1 < 2 ^ cnfSplitLeftLen Φ.numVars := by dsimp only [N, B] at hN_pos ⊢; omega
  have hsubN : 2 ^ cnfSplitLeftLen Φ.numVars - (N - 1 + 1) = 0 := by
    dsimp only [N, B] at hN_pos ⊢; omega
  have hq_decomp : q =
      (List.replicate N true ++ bucketHdrTail Φ.clauses.length I J) ++
      ((List.finRange N).flatMap fun i ↦
        (List.finRange (3 * Φ.clauses.length + 2)).map
          (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inl (i, idx)))) ++
      ((List.finRange N).flatMap fun j ↦
        (List.finRange (3 * Φ.clauses.length + 2)).map
          (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inr (j, idx)))) := by
    simp [q, bucketHdrTail, encodeBichromaticHamming_def, encodeVecFamily_def, encodeUnaryNat_def,
      List.append_assoc, N, B]
  -- Phase 4 call step:
  have hunp4 := unpack_packBucketState 4 I J [] (encodeBoundedCNF Φ)
  have hstep4 : ctrlCNFToCP (packBucketState 4 I J [] (encodeBoundedCNF Φ)) =
      packCtrlPacket (.call (packBucketState 0 I (J + 1) [] (encodeBoundedCNF Φ))) := by
    dsimp only [ctrlCNFToCP]
    rw [hunp4.1, hunp4.2.1, hunp4.2.2.1, hunp4.2.2.2.1, hunp4.2.2.2.2.2]
    rfl
  have hslen4 := state_len_le_bound Φ 4 I J [] (by omega) (by omega) (by omega) (by simp)
  have hslen_next := state_len_le_bound Φ 0 I (J + 1) [] (by omega) (by omega) (by omega) (by simp)
  have hPh4 : ∃ R₄ C₄ : ℕ, R₄ ≤ 1 + R_rem ∧ C₄ ≤ q.length + callCost q + C_rem ∧
      BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
        (packBucketState 4 I J [] (encodeBoundedCNF Φ)) q.reverse ans R₄ C₄ := by
    rcases hCont with ⟨ht, rfl, rfl, rfl⟩ | ⟨hf, hnext⟩
    · refine ⟨1, q.length + callCost q, by omega, by omega, ?_⟩
      have hc := BitCtrlExec.call_true (validQuery := validQuery) (callCost := callCost)
        hslen4 hslen_next hstep4 (qRev := q.reverse)
        (by simpa using hValid) (by simpa using ht)
      simpa using hc
    · refine ⟨R_rem + 1, q.length + callCost q + C_rem, by omega, by omega, ?_⟩
      have hc := BitCtrlExec.call_false hslen4 hstep4 (qRev := q.reverse)
        (by simpa using hValid) (by simpa using hf) hnext
      simpa using hc
  rcases hPh4 with ⟨R₄, C₄, hR₄, hC₄, hex4⟩
  -- Rewrite `q.reverse` to feed Phases 3, 2, 1:
  let hdr := List.replicate N true ++ bucketHdrTail Φ.clauses.length I J
  let redAll := (List.finRange N).flatMap fun i ↦
    (List.finRange (3 * Φ.clauses.length + 2)).map
      (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inl (i, idx)))
  let blueAll := (List.finRange N).flatMap fun j ↦
    (List.finRange (3 * Φ.clauses.length + 2)).map
      (fun idx ↦ (cnfTaggedBucketInstance Φ I J).points (Sum.inr (j, idx)))
  have hq_rev : q.reverse = blueAll.reverse ++ (redAll.reverse ++ (hdr.reverse ++ [])) := by
    rw [hq_decomp, List.reverse_append, List.reverse_append]
    exact congrArg (blueAll.reverse ++ ·)
      (congrArg (redAll.reverse ++ ·) (List.append_nil hdr.reverse).symm)
  rw [hq_rev] at hex4
  have hex3 := ctrlExec_phase3 Φ hI hJ (N - 1) hrN (redAll.reverse ++ (hdr.reverse ++ []))
    (by simpa [hsubN, blueAll, N, B] using hex4)
  rw [hsubN] at hex3
  have hex2 := ctrlExec_phase2 Φ hI hJ (N - 1) hrN (hdr.reverse ++ [])
    (by simpa [hsubN, redAll, N, B] using hex3)
  rw [hsubN] at hex2
  have hex1 := ctrlExec_phase1 Φ hI hJ (N - 1) hrN []
    (by simpa [Nat.sub_add_cancel hN_pos, hdr, N, B] using hex2)
  rw [hsubN] at hex1
  -- Phase 0 step:
  have hunp0 := unpack_packBucketState 0 I J [] (encodeBoundedCNF Φ)
  have hwtok := w_tokens_eq Φ
  have hnot_mI : ¬ (Φ.clauses.length < I) := by omega
  have hnot_mIJ : ¬ (Φ.clauses.length < I + J) := by omega
  have hstep0 : ctrlCNFToCP (packBucketState 0 I J [] (encodeBoundedCNF Φ)) =
      packCtrlPacket (.emit [] (packBucketState 1 I J (natBitList B 0) (encodeBoundedCNF Φ))) := by
    dsimp only [ctrlCNFToCP]
    rw [hunp0.1, hunp0.2.1, hunp0.2.2.1, hunp0.2.2.2.1, hunp0.2.2.2.2.2,
      hwtok.1, hwtok.2, decide_eq_false hnot_mI, decide_eq_false hnot_mIJ]
    simp only [B, cnfSplitLeftLen_def, natBitList_zero]
    rfl
  have hslen0 := state_len_le_bound Φ 0 I J [] (by omega) (by omega) (by omega) (by simp)
  have hex0 := BitCtrlExec.emit hslen0 hstep0 (by simpa using hex1)
  have hq_len : q.length = N + (bucketHdrTail Φ.clauses.length I J).length +
      2 * (N * (3 * Φ.clauses.length + 2)) := by
    rw [length_encodeBichromaticHamming]
    simp only [bucketHdrTail, cnfTaggedBucketInstance_numPoints, cnfTaggedBucketInstance_dim,
      cnfTaggedBucketInstance_threshold, List.length_append, List.length_singleton,
      encodeUnaryNat_def, List.length_replicate, N, B]
    ring
  refine ⟨_, _, ?_, ?_, hex0⟩
  · have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
    dsimp only [N, B] at hN1 ⊢
    omega
  · simp only [List.length_nil, Nat.zero_add]
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
    rw [hN1]
    dsimp only [N, B] at hq_len ⊢
    linarith

/-- Valid-query predicate characterizing exact bucket queries of `Φ`. -/
@[expose] def IsBucketQueryOf (Φ : BoundedCNFInstance) (q : List Bool) : Prop :=
  ∃ I J : ℕ, I + J ≤ Φ.clauses.length ∧
    q = encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)

private def suffixHasClosePair (Φ : BoundedCNFInstance) (I₀ J₀ : ℕ) : Prop :=
  ∃ I J : ℕ, I + J ≤ Φ.clauses.length ∧
    (I₀ < I ∨ (I₀ = I ∧ J₀ ≤ J)) ∧
    (cnfTaggedBucketInstance Φ I J).HasClosePair

private instance instDecidableSuffixHasClosePair (Φ : BoundedCNFInstance) (I₀ J₀ : ℕ) :
    Decidable (suffixHasClosePair Φ I₀ J₀) := by
  have heq : suffixHasClosePair Φ I₀ J₀ ↔
      ∃ I : Fin (Φ.clauses.length + 1), ∃ J : Fin (Φ.clauses.length + 1),
        I.val + J.val ≤ Φ.clauses.length ∧
        (I₀ < I.val ∨ (I₀ = I.val ∧ J₀ ≤ J.val)) ∧
        bichromaticHammingClosestPairBool (cnfTaggedBucketInstance Φ I.val J.val).dim
          (cnfTaggedBucketInstance Φ I.val J.val).threshold
          (cnfTaggedBucketInstance Φ I.val J.val).numPoints
          (cnfTaggedBucketInstance Φ I.val J.val).points = true := by
    simp only [suffixHasClosePair, ← BichromaticHammingInstance.hasClosePair_def]
    constructor
    · rintro ⟨I, J, hIJ, hlex, hcp⟩
      exact ⟨⟨I, by omega⟩, ⟨J, by omega⟩, hIJ, hlex, hcp⟩
    · rintro ⟨I, J, hIJ, hlex, hcp⟩
      exact ⟨I.val, J.val, hIJ, hlex, hcp⟩
  exact decidable_of_iff' _ heq

private lemma ctrlExec_halt_gt (Φ : BoundedCNFInstance)
    {oracle : List Bool → Bool} {validQuery : List Bool → Prop} {callCost : List Bool → ℕ}
    {I J : ℕ} (hmI : Φ.clauses.length < I) (hI : I ≤ Φ.clauses.length + 1)
    (hJ : J ≤ Φ.clauses.length + 1) :
    BitCtrlExec ctrlCNFToCP oracle validQuery callCost (3 * (encodeBoundedCNF Φ).length + 10)
      (packBucketState 0 I J [] (encodeBoundedCNF Φ)) []
      (decide (suffixHasClosePair Φ I J)) 1 0 := by
  have hnsuf : ¬ suffixHasClosePair Φ I J := by
    rintro ⟨I', J', hIJ', hlex, _⟩; omega
  have hunp0 := unpack_packBucketState 0 I J [] (encodeBoundedCNF Φ)
  have hwtok := w_tokens_eq Φ
  have hstep : ctrlCNFToCP (packBucketState 0 I J [] (encodeBoundedCNF Φ)) =
      packCtrlPacket .halt := by
    dsimp only [ctrlCNFToCP]
    rw [hunp0.1, hunp0.2.1, hunp0.2.2.1, hunp0.2.2.2.1, hunp0.2.2.2.2.2,
      hwtok.1, hwtok.2, decide_eq_true hmI]
    rfl
  rw [decide_eq_false hnsuf]
  exact BitCtrlExec.halt (state_len_le_bound Φ 0 I J [] (by omega) hI hJ (by simp)) hstep

private lemma suffixHasClosePair_step_col (Φ : BoundedCNFInstance) {I J : ℕ}
    (hcp : ¬ (cnfTaggedBucketInstance Φ I J).HasClosePair) :
    suffixHasClosePair Φ I J ↔ suffixHasClosePair Φ I (J + 1) := by
  simp only [suffixHasClosePair]
  constructor
  · rintro ⟨I', J', hIJ', hlex, hcp'⟩
    refine ⟨I', J', hIJ', ?_, hcp'⟩
    rcases hlex with hlt | ⟨rfl, hle⟩
    · exact Or.inl hlt
    · rcases eq_or_lt_of_le hle with rfl | hltJ
      · exact absurd hcp' hcp
      · exact Or.inr ⟨rfl, hltJ⟩
  · rintro ⟨I', J', hIJ', hlex, hcp'⟩
    exact ⟨I', J', hIJ', by omega, hcp'⟩

private lemma query_step_cost_bound (Φ : BoundedCNFInstance) {callCost : List Bool → ℕ}
    {K_call I J : ℕ} (hIJ : I + J ≤ Φ.clauses.length)
    (hCost : ∀ I' J' : ℕ, I' + J' ≤ Φ.clauses.length →
      callCost (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I' J')) ≤ K_call) :
    2 * (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)).length +
      callCost (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) ≤
      24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call := by
  have hN_pos : 1 ≤ 2 ^ cnfSplitLeftLen Φ.numVars := Nat.one_le_pow _ 2 (by norm_num)
  have hql : (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)).length ≤
      12 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars := by
    rw [length_encodeBichromaticHamming]
    simp only [cnfTaggedBucketInstance_numPoints, cnfTaggedBucketInstance_dim,
      cnfTaggedBucketInstance_threshold]
    have hm_le : Φ.clauses.length - (I + J) ≤ Φ.clauses.length := Nat.sub_le _ _
    nlinarith
  have hc_le := hCost I J hIJ
  linarith

private lemma ctrlExec_from_bucket (Φ : BoundedCNFInstance)
    {oracle : List Bool → Bool} {callCost : List Bool → ℕ} {K_call : ℕ}
    (hOracle : ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      oracle (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) =
        decide (cnfTaggedBucketInstance Φ I J).HasClosePair)
    (hCost : ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      callCost (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) ≤ K_call) :
    ∀ (fuel I J : ℕ),
      (Φ.clauses.length + 1 - I) * (Φ.clauses.length + 2) + (Φ.clauses.length + 1 - J) ≤ fuel →
      I ≤ Φ.clauses.length + 1 → J ≤ Φ.clauses.length + 1 →
      ∃ R C_cost : ℕ,
        R ≤ fuel * (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) + 1 ∧
        C_cost ≤ fuel * (24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call) ∧
        BitCtrlExec ctrlCNFToCP oracle (IsBucketQueryOf Φ) callCost
          (3 * (encodeBoundedCNF Φ).length + 10)
          (packBucketState 0 I J [] (encodeBoundedCNF Φ)) []
          (decide (suffixHasClosePair Φ I J)) R C_cost
  | 0, I, J, hfuel, hI, hJ => by
    have hgtI : Φ.clauses.length < I := by
      by_contra hle
      have hprod : Φ.clauses.length + 2 ≤
          (Φ.clauses.length + 1 - I) * (Φ.clauses.length + 2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact ⟨1, 0, by simp, by simp, ctrlExec_halt_gt Φ hgtI hI hJ⟩
  | fuel + 1, I, J, hfuel, hI, hJ => by
    by_cases hmI : Φ.clauses.length < I
    · exact ⟨1, 0, by omega, by omega, ctrlExec_halt_gt Φ hmI hI hJ⟩
    · by_cases hmIJ : Φ.clauses.length < I + J
      · have hsuf_eq : suffixHasClosePair Φ I J ↔ suffixHasClosePair Φ (I + 1) 0 := by
          simp only [suffixHasClosePair]
          refine exists_congr fun I' ↦ exists_congr fun J' ↦ and_congr_right fun hIJ' ↦ ?_
          exact and_congr_left fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        have hfuel' : (Φ.clauses.length + 1 - (I + 1)) * (Φ.clauses.length + 2) +
            (Φ.clauses.length + 1 - 0) ≤ fuel := by
          have hsub : Φ.clauses.length + 1 - I = (Φ.clauses.length + 1 - (I + 1)) + 1 := by omega
          have hmul_eq : (Φ.clauses.length + 1 - I) * (Φ.clauses.length + 2) =
              (Φ.clauses.length + 1 - (I + 1)) * (Φ.clauses.length + 2) +
                (Φ.clauses.length + 2) := by
            rw [hsub, Nat.add_one_mul]
          omega
        rcases ctrlExec_from_bucket Φ hOracle hCost fuel (I + 1) 0 hfuel' (by omega) (by omega)
          with ⟨R', C', hR', hC', hex'⟩
        have hunp0 := unpack_packBucketState 0 I J [] (encodeBoundedCNF Φ)
        have hwtok := w_tokens_eq Φ
        have hstep : ctrlCNFToCP (packBucketState 0 I J [] (encodeBoundedCNF Φ)) =
            packCtrlPacket (.emit [] (packBucketState 0 (I + 1) 0 [] (encodeBoundedCNF Φ))) := by
          dsimp only [ctrlCNFToCP]
          rw [hunp0.1, hunp0.2.1, hunp0.2.2.1, hunp0.2.2.2.1, hunp0.2.2.2.2.2,
            hwtok.1, hwtok.2, decide_eq_false hmI, decide_eq_true hmIJ]
          rfl
        have hslen := state_len_le_bound Φ 0 I J [] (by omega) hI hJ (by simp)
        have hex0 := BitCtrlExec.emit hslen hstep (by simpa using hex')
        have hdec_eq : decide (suffixHasClosePair Φ (I + 1) 0) =
            decide (suffixHasClosePair Φ I J) := decide_eq_decide.mpr hsuf_eq.symm
        rw [hdec_eq] at hex0
        have h1_le : 1 ≤ 3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2 := by omega
        refine ⟨R' + 1, 0 + C', ?_, ?_, hex0⟩
        · calc R' + 1 ≤ (fuel * (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) + 1) +
                (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) := Nat.add_le_add hR' h1_le
            _ = (fuel + 1) * (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) + 1 := by ring
        · calc 0 + C' ≤ fuel *
                (24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call) := by
                simpa using hC'
            _ ≤ (fuel + 1) *
                (24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call) :=
                Nat.mul_le_mul_right _ (Nat.le_succ fuel)
      · have hIJ_le : I + J ≤ Φ.clauses.length := by omega
        have hValid : IsBucketQueryOf Φ
            (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) :=
          ⟨I, J, hIJ_le, rfl⟩
        have hq_bound := query_step_cost_bound Φ hIJ_le hCost
        by_cases hcp : (cnfTaggedBucketInstance Φ I J).HasClosePair
        · have hsuf_true : suffixHasClosePair Φ I J :=
            ⟨I, J, hIJ_le, Or.inr ⟨rfl, le_rfl⟩, hcp⟩
          have hor_eq :
              oracle (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) = true := by
            rw [hOracle I J hIJ_le, decide_eq_true hcp]
          rcases ctrlExec_valid_bucket Φ hIJ_le hValid (ans := true) (R_rem := 0) (C_rem := 0)
            (Or.inl ⟨hor_eq, rfl, rfl, rfl⟩) with ⟨R_tot, C_tot, hR_tot, hC_tot, hex⟩
          rw [decide_eq_true hsuf_true]
          refine ⟨R_tot, C_tot, ?_, ?_, hex⟩
          · have hmul : 3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2 ≤
                (fuel + 1) * (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) :=
              Nat.le_mul_of_pos_left _ (by omega)
            linarith
          · have hmul : 24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call ≤
                (fuel + 1) *
                  (24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call) :=
              Nat.le_mul_of_pos_left _ (by omega)
            linarith
        · have hsuf_eq := suffixHasClosePair_step_col Φ hcp
          have hor_eq : oracle (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) =
              false := by
            rw [hOracle I J hIJ_le, decide_eq_false hcp]
          have hfuel' : (Φ.clauses.length + 1 - I) * (Φ.clauses.length + 2) +
              (Φ.clauses.length + 1 - (J + 1)) ≤ fuel := by omega
          rcases ctrlExec_from_bucket Φ hOracle hCost fuel I (J + 1) hfuel' hI (by omega)
            with ⟨R', C', hR', hC', hex'⟩
          have hdec_eq : decide (suffixHasClosePair Φ I (J + 1)) =
              decide (suffixHasClosePair Φ I J) := decide_eq_decide.mpr hsuf_eq.symm
          rw [hdec_eq] at hex'
          rcases ctrlExec_valid_bucket Φ hIJ_le hValid (Or.inr ⟨hor_eq, hex'⟩)
            with ⟨R_tot, C_tot, hR_tot, hC_tot, hex⟩
          refine ⟨R_tot, C_tot, ?_, ?_, hex⟩
          · calc R_tot ≤ (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) +
                  (fuel * (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) + 1) :=
                  (hR_tot.trans (Nat.add_le_add_left hR' _))
              _ = (fuel + 1) * (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) + 1 := by ring
          · calc C_tot ≤ (24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call) +
                  fuel *
                    (24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call) :=
                  (hC_tot.trans (Nat.add_le_add hq_bound hC'))
              _ = (fuel + 1) *
                  (24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call) := by ring

/-- **Main Streaming Execution Theorem**: starting from
`[false, false, false, false] ++ encodeBoundedCNF Φ`, `ctrlCNFToCP` decides `Φ.IsSatisfiable` in at
most `(m + 2) ^ 2 * (3 * 2 ^ cnfSplitLeftLen n + 2) + 1` controller rounds while keeping every
visited state of length at most `3 * (encodeBoundedCNF Φ).length + 10` and querying `oracle` only on
valid bucket instances `IsBucketQueryOf Φ`. -/
theorem ctrlExec_encodeBoundedCNF (Φ : BoundedCNFInstance)
    {oracle : List Bool → Bool} {callCost : List Bool → ℕ} {K_call : ℕ}
    (hOracle : ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      oracle (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) =
        decide (cnfTaggedBucketInstance Φ I J).HasClosePair)
    (hCost : ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      callCost (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) ≤ K_call) :
    ∃ R C_cost : ℕ,
      R ≤ (Φ.clauses.length + 2) ^ 2 * (3 * 2 ^ cnfSplitLeftLen Φ.numVars + 2) + 1 ∧
      C_cost ≤ (Φ.clauses.length + 2) ^ 2 *
        (24 * (Φ.clauses.length + 2) * 2 ^ cnfSplitLeftLen Φ.numVars + K_call) ∧
      BitCtrlExec ctrlCNFToCP oracle (IsBucketQueryOf Φ) callCost
        (3 * (encodeBoundedCNF Φ).length + 10)
        ([false, false, false, false] ++ encodeBoundedCNF Φ) []
        (decide Φ.IsSatisfiable) R C_cost := by
  let fuel := (Φ.clauses.length + 2) ^ 2
  have hfuel : (Φ.clauses.length + 1 - 0) * (Φ.clauses.length + 2) +
      (Φ.clauses.length + 1 - 0) ≤ fuel := by
    simp only [Nat.sub_zero, fuel]
    nlinarith
  rcases ctrlExec_from_bucket Φ hOracle hCost fuel 0 0 hfuel (by omega) (by omega)
    with ⟨R, C_cost, hR, hC, hex⟩
  have hsuf0 : suffixHasClosePair Φ 0 0 ↔ Φ.IsSatisfiable := by
    rw [isSatisfiable_iff_exists_taggedBucket_hasClosePair]
    simp only [suffixHasClosePair]
    constructor
    · rintro ⟨I, J, hIJ, _, hcp⟩
      exact ⟨⟨I, by omega⟩, ⟨J, by omega⟩, hIJ, hcp⟩
    · rintro ⟨I, J, hIJ, hcp⟩
      exact ⟨I.val, J.val, hIJ, by omega, hcp⟩
  have hinit_eq : packBucketState 0 0 0 [] (encodeBoundedCNF Φ) =
      [false, false, false, false] ++ encodeBoundedCNF Φ := by
    simp [packBucketState, encodeUnaryNat_def]
  have hdec0 : decide (suffixHasClosePair Φ 0 0) = decide Φ.IsSatisfiable :=
    decide_eq_decide.mpr hsuf0
  rw [hdec0, hinit_eq] at hex
  exact ⟨R, C_cost, hR, hC, hex⟩

/-! ### 4. Non-Vacuity Witness -/

/-- Non-vacuity witness: a satisfiable 2-variable, 1-clause CNF instance admits an explicit valid
bucket query and a concrete `ctrlExec_encodeBoundedCNF` execution certificate. -/
example : ∃ (Φ : BoundedCNFInstance) (oracle : List Bool → Bool) (R C_cost : ℕ),
    2 ≤ Φ.numVars ∧ 1 ≤ Φ.clauses.length ∧ Φ.IsSatisfiable ∧
    IsBucketQueryOf Φ (encodeBichromaticHamming (cnfTaggedBucketInstance Φ 0 0)) ∧
    BitCtrlExec ctrlCNFToCP oracle (IsBucketQueryOf Φ) (fun _ ↦ 1)
      (3 * (encodeBoundedCNF Φ).length + 10)
      ([false, false, false, false] ++ encodeBoundedCNF Φ) [] true R C_cost := by
  classical
  let c : Fin 2 → Bool × Bool := fun v ↦ if v.val = 0 then (true, false) else (false, true)
  let Φ : BoundedCNFInstance := ⟨2, [c]⟩
  have hsat : Φ.IsSatisfiable := by
    refine ⟨fun _ ↦ true, ?_⟩
    simp only [BoundedCNFInstance.satisfies_iff, Φ, List.mem_singleton]
    rintro _ rfl
    exact ⟨⟨0, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩
  let oracle : List Bool → Bool := fun q ↦
    if h : ∃ p : ℕ × ℕ, p.1 + p.2 ≤ Φ.clauses.length ∧
        q = encodeBichromaticHamming (cnfTaggedBucketInstance Φ p.1 p.2) then
      let p := Classical.choose h
      decide (cnfTaggedBucketInstance Φ p.1 p.2).HasClosePair
    else false
  have hOracle : ∀ I J : ℕ, I + J ≤ Φ.clauses.length →
      oracle (encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J)) =
        decide (cnfTaggedBucketInstance Φ I J).HasClosePair := by
    intro I J hIJ
    have hex : ∃ p : ℕ × ℕ, p.1 + p.2 ≤ Φ.clauses.length ∧
        encodeBichromaticHamming (cnfTaggedBucketInstance Φ I J) =
          encodeBichromaticHamming (cnfTaggedBucketInstance Φ p.1 p.2) := ⟨(I, J), hIJ, rfl⟩
    dsimp only [oracle]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hinj := encodeBichromaticHamming_injective (Classical.choose_spec hex).2.symm
    rw [hinj]
  rcases ctrlExec_encodeBoundedCNF Φ (callCost := fun _ ↦ 1) hOracle (K_call := 1)
      (fun _ _ _ ↦ le_rfl) with ⟨R, C_cost, _, _, hex⟩
  rw [decide_eq_true hsat] at hex
  exact ⟨Φ, oracle, R, C_cost, le_rfl, le_rfl, hsat, ⟨0, 0, Nat.zero_le _, rfl⟩, hex⟩

end PaperLib.Computability
