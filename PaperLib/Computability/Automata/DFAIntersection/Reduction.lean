module

public import PaperLib.Computability.Automata.DFAIntersection.Automata

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Input/Work-Cell Reduction Automata and Polynomial-Time Reduction

Defines the parity-split input-cell checkers (`dfaIn`) and work-cell checkers (`dfaWork`),
assembles `reductionInstance`, and proves well-formedness and polynomial-time computability.
-/

public section

namespace PaperLib

open Cslib Cslib.Complexity
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### 6. Parity-split input-cell checkers `D_in` -/

/-- Symbol-level transition function for `dfaIn j isOdd` (`j < n + 2`).
States (`pMax := if j = n + 1 then n + 2 else j + 2`, `baseDst := 10 + 12 * (pMax + 1)`):
`0` dead, `1` accept, `2` init, `3` skip `B_0`, `4` read source header or `$`,
`5`/`6` wait source `#` (`bExp = false/true`), `7`/`8` at target boundary, `9` wait target `#`,
`10 + slot * (pMax + 1) + pos` (`slot : Fin 12`, `pos ≤ pMax`),
`baseDst + bExp.toNat * (j + 2) + pos` (`bExp : Fin 2`, `pos ≤ j + 1`). -/
@[expose] noncomputable def dfaInStepSym {k : ℕ} {Q : Type}
    (M : MultiTapeTM k Bool Q) (n j : ℕ) (isOdd : Bool) (q : ℕ) (sym : HistSym k Q) : ℕ :=
  let pMax := if j = n + 1 then n + 2 else j + 2
  let baseDst := 10 + 12 * (pMax + 1)
  if q = 2 then match sym with | .hash => if isOdd then 3 else 4 | _ => 0
  else if q = 3 then match sym with | .hash => 4 | .dollar => 0 | _ => 3
  else if q = 4 then
    match sym with
    | .dollar => 1
    | .hdr h => 10 + (inSlotEquiv (moveInputDir M h, false, false)).val * (pMax + 1) + 1
    | _ => 0
  else if q = 5 then match sym with | .hash => 7 | .dollar => 0 | _ => 5
  else if q = 6 then match sym with | .hash => 8 | .dollar => 0 | _ => 6
  else if q = 7 then
    match sym with | .dollar => 1 | .hdr _ => baseDst + 1 | _ => 0
  else if q = 8 then
    match sym with | .dollar => 1 | .hdr _ => baseDst + (j + 2) + 1 | _ => 0
  else if q = 9 then match sym with | .hash => 4 | .dollar => 0 | _ => 9
  else
    findSlot 12 10 (pMax + 1) q
      (fun slot pos =>
        let (d, bPrev, bCur) := inSlotEquiv.symm slot
        if 1 ≤ pos ∧ pos ≤ pMax then
          match sym with
          | .inBit b =>
            let bPrev' := if pos = j then b else bPrev
            let bCur' := if pos = j + 1 then b else bCur
            if pos < pMax then
              10 + (inSlotEquiv (d, bPrev', bCur')).val * (pMax + 1) + (pos + 1)
            else
              let bNext := if j = n + 1 then false else b
              let bExp := nextInputBit n j d bPrev' bCur' bNext
              if bExp then 6 else 5
          | _ => 0
        else 0)
      (findSlot 2 baseDst (j + 2) q
        (fun bExpFin pos =>
          let bExp := decide (bExpFin.val = 1)
          if 1 ≤ pos ∧ pos ≤ j + 1 then
            if pos < j + 1 then
              match sym with
              | .hash | .dollar => 0
              | _ => baseDst + bExpFin.val * (j + 2) + (pos + 1)
            else
              match sym with
              | .inBit b => if b == bExp then 9 else 0
              | _ => 0
          else 0)
        0)

/-- Transition function for `dfaIn j isOdd`. -/
@[expose] noncomputable def dfaInStep {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (n j : ℕ) (isOdd : Bool) (q c : ℕ) : ℕ :=
  if hc : c < Fintype.card (HistSym k Q) then
    dfaInStepSym M n j isOdd q ((symEquiv k Q).symm ⟨c, hc⟩)
  else 0

/-- Parity-split local input-cell checker `D_in,j,p`. -/
@[expose] noncomputable def dfaIn {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (n j : ℕ) (isOdd : Bool) : SingleAcceptDFA :=
  let pMax := if j = n + 1 then n + 2 else j + 2
  mkSingleAcceptDFA (10 + 12 * (pMax + 1) + 2 * (j + 2)) 2 1 (dfaInStep M n j isOdd)
    (Fintype.card (HistSym k Q))

private lemma mul_add_lt_of_lt {v c M a : ℕ} (hv : v + 1 ≤ c) (ha : a < M) :
    v * M + a < c * M := by
  nlinarith

private lemma add_mul_add_lt_add {b v c M a d : ℕ} (hv : v + 1 ≤ c) (ha : a < M) :
    b + v * M + a < b + c * M + d := by
  nlinarith

theorem dfaIn_wellFormed {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (n j : ℕ) (isOdd : Bool) :
    (dfaIn M n j isOdd).WellFormed (Fintype.card (HistSym k Q)) := by
  have hpMax : 2 ≤ if j = n + 1 then n + 2 else j + 2 := by split_ifs <;> omega
  refine wellFormed_mkSingleAcceptDFA (by omega) (by omega) (by omega) ?_
  intro q hq c hc
  simp only [dfaInStep, hc, ↓reduceDIte]
  dsimp only [dfaInStepSym]
  by_cases h2 : q = 2
  · simp only [h2, ↓reduceIte]
    cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> split_ifs <;> omega
  simp only [h2, ↓reduceIte]; by_cases h3 : q = 3
  · simp only [h3, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [h3, ↓reduceIte]; by_cases h4 : q = 4
  · simp only [h4, ↓reduceIte]
    cases (symEquiv k Q).symm ⟨c, hc⟩ with
    | hdr h =>
      dsimp only
      have := Nat.mul_le_mul_right ((if j = n + 1 then n + 2 else j + 2) + 1)
        (Nat.le_of_lt_succ (inSlotEquiv (moveInputDir M h, false, false)).isLt)
      omega
    | _ => dsimp only; omega
  simp only [h4, ↓reduceIte]; by_cases h5 : q = 5
  · simp only [h5, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [h5, ↓reduceIte]; by_cases h6 : q = 6
  · simp only [h6, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [h6, ↓reduceIte]; by_cases h7 : q = 7
  · simp only [h7, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [h7, ↓reduceIte]; by_cases h8 : q = 8
  · simp only [h8, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [h8, ↓reduceIte]; by_cases h9 : q = 9
  · simp only [h9, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [h9, ↓reduceIte]
  refine findSlot_lt 10 ((if j = n + 1 then n + 2 else j + 2) + 1) q _ _
    (fun slot pos hpos => ?_) ?_
  · by_cases hpb : 1 ≤ pos ∧ pos ≤ (if j = n + 1 then n + 2 else j + 2)
    · simp only [eq_true hpb, ↓reduceIte]
      cases (symEquiv k Q).symm ⟨c, hc⟩ with
      | inBit b =>
        dsimp only; by_cases hlt : pos < (if j = n + 1 then n + 2 else j + 2)
        · simp only [hlt, ↓reduceIte]; exact add_mul_add_lt_add (Fin.isLt _) (by omega)
        · simp only [hlt, ↓reduceIte]; split_ifs <;> omega
      | _ => dsimp only; omega
    · simp only [eq_false hpb, ↓reduceIte]; omega
  · refine findSlot_lt (10 + 12 * ((if j = n + 1 then n + 2 else j + 2) + 1))
      (j + 2) q _ 0 (fun bExpFin pos hpos => ?_) (by omega)
    by_cases hpb : 1 ≤ pos ∧ pos ≤ j + 1
    · simp only [eq_true hpb, ↓reduceIte]
      by_cases hlt : pos < j + 1
      · simp only [hlt, ↓reduceIte]
        cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> try omega
        all_goals
          have := Nat.mul_le_mul_right (j + 2) (Nat.le_of_lt_succ bExpFin.isLt)
          omega
      · simp only [hlt, ↓reduceIte]
        cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> split_ifs <;> omega
    · simp only [eq_false hpb, ↓reduceIte]; omega

theorem dfaIn_def {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (n j : ℕ) (isOdd : Bool) :
    dfaIn M n j isOdd = mkSingleAcceptDFA
      (10 + 12 * ((if j = n + 1 then n + 2 else j + 2) + 1) + 2 * (j + 2))
      2 1 (dfaInStep M n j isOdd) (Fintype.card (HistSym k Q)) := rfl

theorem dfaInStep_eq {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (n j : ℕ) (isOdd : Bool) (q c : ℕ)
    (hc : c < Fintype.card (HistSym k Q)) :
    dfaInStep M n j isOdd q c = dfaInStepSym M n j isOdd q ((symEquiv k Q).symm ⟨c, hc⟩) := by
  simp [dfaInStep, hc]

theorem dfaInStepSym_zero {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) (sym : HistSym k Q) :
    dfaInStepSym M n j isOdd 0 sym = 0 := by
  let pMax := if j = n + 1 then n + 2 else j + 2
  dsimp only [dfaInStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [findSlot_eq_default (K := 12) 10 (pMax + 1) 0 _ _ (Or.inl (by omega)),
    findSlot_eq_default (K := 2) (10 + 12 * (pMax + 1)) (j + 2) 0 _ 0 (Or.inl (by omega))]

theorem dfaInStepSym_three_of_ne {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) {sym : HistSym k Q} (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaInStepSym M n j true 3 sym = 3 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaInStepSym_four_hdr {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) (h : Header k Q) :
    dfaInStepSym M n j isOdd 4 (.hdr h) =
      10 + (inSlotEquiv (moveInputDir M h, false, false)).val *
        ((if j = n + 1 then n + 2 else j + 2) + 1) + 1 := rfl

theorem dfaInStepSym_five_of_ne {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) {sym : HistSym k Q} (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaInStepSym M n j isOdd 5 sym = 5 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaInStepSym_five_hash {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) : dfaInStepSym M n j isOdd 5 .hash = 7 := rfl

theorem dfaInStepSym_six_of_ne {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) {sym : HistSym k Q} (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaInStepSym M n j isOdd 6 sym = 6 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaInStepSym_six_hash {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) : dfaInStepSym M n j isOdd 6 .hash = 8 := rfl

theorem dfaInStepSym_seven_hdr {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) (h : Header k Q) :
    dfaInStepSym M n j isOdd 7 (.hdr h) =
      10 + 12 * ((if j = n + 1 then n + 2 else j + 2) + 1) + 1 := rfl

theorem dfaInStepSym_eight_hdr {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) (h : Header k Q) :
    dfaInStepSym M n j isOdd 8 (.hdr h) =
      10 + 12 * ((if j = n + 1 then n + 2 else j + 2) + 1) + (j + 2) + 1 := rfl

theorem dfaInStepSym_nine_of_ne {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) {sym : HistSym k Q} (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaInStepSym M n j isOdd 9 sym = 9 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaInStepSym_nine_hash {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) : dfaInStepSym M n j isOdd 9 .hash = 4 := rfl

theorem dfaInStepSym_src {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) (slot : Fin 12) {pos : ℕ}
    (hp1 : 1 ≤ pos) (hp2 : pos ≤ if j = n + 1 then n + 2 else j + 2) (sym : HistSym k Q) :
    let pMax := if j = n + 1 then n + 2 else j + 2
    dfaInStepSym M n j isOdd (10 + slot.val * (pMax + 1) + pos) sym =
      let (d, bPrev, bCur) := inSlotEquiv.symm slot
      match sym with
      | .inBit b =>
        let bPrev' := if pos = j then b else bPrev
        let bCur' := if pos = j + 1 then b else bCur
        if pos < pMax then
          10 + (inSlotEquiv (d, bPrev', bCur')).val * (pMax + 1) + (pos + 1)
        else
          let bNext := if j = n + 1 then false else b
          if nextInputBit n j d bPrev' bCur' bNext then 6 else 5
      | _ => 0 := by
  dsimp only [dfaInStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [findSlot_eq 10 _ _ _ slot (by omega)]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hp1, hp2⟩)

theorem dfaInStepSym_dst {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (n j : ℕ) (isOdd : Bool) (bExpFin : Fin 2) {pos : ℕ}
    (hp1 : 1 ≤ pos) (hp2 : pos ≤ j + 1) (sym : HistSym k Q) :
    let pMax := if j = n + 1 then n + 2 else j + 2
    let baseDst := 10 + 12 * (pMax + 1)
    dfaInStepSym M n j isOdd (baseDst + bExpFin.val * (j + 2) + pos) sym =
      if pos < j + 1 then
        match sym with | .hash | .dollar => 0 | _ => baseDst + bExpFin.val * (j + 2) + (pos + 1)
      else
        match sym with | .inBit b => if b == decide (bExpFin.val = 1) then 9 else 0 | _ => 0 := by
  dsimp only [dfaInStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [findSlot_eq_default (K := 12) 10 _ _ _ _ (Or.inr (by omega)),
    findSlot_eq (10 + 12 * ((if j = n + 1 then n + 2 else j + 2) + 1)) (j + 2) _ _ bExpFin
      (by omega)]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hp1, hp2⟩)

private lemma computableInPolyTime_dfaInSrcCore {k : ℕ} {Q : Type}
    (s : HistSym k Q) (slot : Fin 12) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        let (d, bPrev, bCur) := inSlotEquiv.symm slot
        match s with
        | .inBit b =>
          let bPrev' := if p.2 = p.1.2 then b else bPrev
          let bCur' := if p.2 = p.1.2 + 1 then b else bCur
          let pMax := if p.1.2 = p.1.1 + 1 then p.1.1 + 2 else p.1.2 + 2
          if p.2 < pMax then
            10 + (inSlotEquiv (d, bPrev', bCur')).val * (pMax + 1) + (p.2 + 1)
          else
            let bNext := if p.1.2 = p.1.1 + 1 then false else b
            let bExp := nextInputBit p.1.1 p.1.2 d bPrev' bCur' bNext
            if bExp then 6 else 5
        | _ => 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNJ := encPair encUnary encUnary
  let encNJQ := encPair encNJ encUnary
  let d := (inSlotEquiv.symm slot).1
  let bPrev := (inSlotEquiv.symm slot).2.1
  let bCur := (inSlotEquiv.symm slot).2.2
  cases s with
  | inBit b =>
    dsimp only
    have hnj : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1) encNJQ encNJ := fst _ _
    have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNJQ encUnary := snd _ _
    have hn' : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encNJQ encUnary :=
      (fst _ _).comp hnj
    have hj' : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encNJQ encUnary :=
      (snd _ _).comp hnj
    have hj1' := unary_add' hj' (const 1)
    have hpMax' : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => if p.1.2 = p.1.1 + 1 then p.1.1 + 2 else p.1.2 + 2)
        encNJQ encUnary :=
      computableInPolyTime_iteDec (computableInPolyTime_eqDec hj' (unary_add' hn' (const 1)))
        (unary_add' hn' (const 2)) (unary_add' hj' (const 2))
    have hpMax1' := unary_add' hpMax' (const 1)
    have hPrev : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => if p.2 = p.1.2 then b else bPrev) encNJQ encBool :=
      computableInPolyTime_iteDec (computableInPolyTime_eqDec hq hj') (const b) (const bPrev)
    have hCur : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ => if p.2 = p.1.2 + 1 then b else bCur) encNJQ encBool :=
      computableInPolyTime_iteDec (computableInPolyTime_eqDec hq hj1') (const b) (const bCur)
    have hSlotIdx : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ =>
          (inSlotEquiv (d, if p.2 = p.1.2 then b else bPrev,
            if p.2 = p.1.2 + 1 then b else bCur)).val)
        encNJQ encUnary :=
      computableInPolyTime_congr
        (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq hj')
          (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq hj1')
            (const (inSlotEquiv (d, b, b)).val) (const (inSlotEquiv (d, b, bCur)).val))
          (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq hj1')
            (const (inSlotEquiv (d, bPrev, b)).val) (const (inSlotEquiv (d, bPrev, bCur)).val)))
        fun _ => by split_ifs <;> rfl
    have hLtBranch := unary_add'
      (unary_add' (const 10) (unary_mul' hSlotIdx hpMax1')) (unary_add' hq (const 1))
    have hEqTop := computableInPolyTime_eqDec hj' (unary_add' hn' (const 1))
    have hEqZero := computableInPolyTime_eqDec hj' (const 0)
    have hExpBool : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ =>
          nextInputBit p.1.1 p.1.2 d
            (if p.2 = p.1.2 then b else bPrev)
            (if p.2 = p.1.2 + 1 then b else bCur)
            (if p.1.2 = p.1.1 + 1 then false else b))
        encNJQ encBool := by
      rcases d with ⟨dv, hdv⟩
      interval_cases dv
      · exact computableInPolyTime_congr hCur fun _ => rfl
      · exact computableInPolyTime_congr
          (computableInPolyTime_iteDec hEqZero (const false)
            (computableInPolyTime_iteDec hEqTop (computableInPolyTime_boolOr hPrev hCur) hPrev))
          fun _ => by simp
      · exact computableInPolyTime_congr
          (computableInPolyTime_iteDec hEqTop (const false)
            (computableInPolyTime_iteDec hEqZero
              (computableInPolyTime_boolOr hCur (const b)) (const b)))
          fun p => by
            rw [show (⟨2, hdv⟩ : Fin 3) = 2 from rfl, nextInputBit_two]
            by_cases h1 : p.1.2 = p.1.1 + 1 <;> by_cases h0 : p.1.2 = 0 <;> simp [h1, h0]
    have hGeBranch : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ =>
          if nextInputBit p.1.1 p.1.2 d
              (if p.2 = p.1.2 then b else bPrev)
              (if p.2 = p.1.2 + 1 then b else bCur)
              (if p.1.2 = p.1.1 + 1 then false else b)
          then 6 else 5)
        encNJQ encUnary :=
      ComputableInPolyTime.ite hExpBool (const (encOut := encUnary) 6)
        (const (encOut := encUnary) 5)
    exact computableInPolyTime_iteDec (unary_lt' hq hpMax') hLtBranch hGeBranch
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma cpt_njq_pMax :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => if p.1.2 = p.1.1 + 1 then p.1.1 + 2 else p.1.2 + 2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNJ := encPair encUnary encUnary
  let encNJQ := encPair encNJ encUnary
  have hn' := (fst encUnary encUnary).comp (fst encNJ encUnary)
  have hj' := (snd encUnary encUnary).comp (fst encNJ encUnary)
  exact computableInPolyTime_iteDec (computableInPolyTime_eqDec hj' (unary_add' hn' (const 1)))
    (unary_add' hn' (const 2)) (unary_add' hj' (const 2))

private lemma computableInPolyTime_dfaInSrc {k : ℕ} {Q : Type}
    (s : HistSym k Q) (slot : Fin 12) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        let n := p.1.1
        let j := p.1.2
        let pMax := if j = n + 1 then n + 2 else j + 2
        let pos := p.2
        let (d, bPrev, bCur) := inSlotEquiv.symm slot
        if 1 ≤ pos ∧ pos ≤ pMax then
          match s with
          | .inBit b =>
            let bPrev' := if pos = j then b else bPrev
            let bCur' := if pos = j + 1 then b else bCur
            if pos < pMax then
              10 + (inSlotEquiv (d, bPrev', bCur')).val * (pMax + 1) + (pos + 1)
            else
              let bNext := if j = n + 1 then false else b
              let bExp := nextInputBit n j d bPrev' bCur' bNext
              if bExp then 6 else 5
          | _ => 0
        else 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNJQ := encPair (encPair encUnary encUnary) encUnary
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNJQ encUnary := snd _ _
  have hIn : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        decide (1 ≤ p.2 ∧ p.2 ≤ if p.1.2 = p.1.1 + 1 then p.1.1 + 2 else p.1.2 + 2))
      encNJQ encBool :=
    computableInPolyTime_andDec (unary_le' (const 1) hq)
      (computableInPolyTime_congr (unary_lt' hq (unary_add' cpt_njq_pMax (const 1))) fun p => by
        simp only [Nat.lt_succ_iff])
  exact computableInPolyTime_iteDec hIn (computableInPolyTime_dfaInSrcCore s slot) (const 0)

private lemma computableInPolyTime_dfaInDstLt {k : ℕ} {Q : Type}
    (s : HistSym k Q) (bExpFin : Fin 2) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        match s with
        | .hash | .dollar => 0
        | _ =>
          (10 + 12 * ((if p.1.2 = p.1.1 + 1 then p.1.1 + 2 else p.1.2 + 2) + 1)) +
            bExpFin.val * (p.1.2 + 2) + (p.2 + 1))
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNJ := encPair encUnary encUnary
  let encNJQ := encPair encNJ encUnary
  cases s with
  | hash => exact computableInPolyTime_congr (const 0) fun _ => rfl
  | dollar => exact computableInPolyTime_congr (const 0) fun _ => rfl
  | _ =>
    have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNJQ encUnary := snd _ _
    have hj' := (snd encUnary encUnary).comp (fst encNJ encUnary)
    have hBaseDst' := unary_add' (const 10)
      (unary_mul' (const 12) (unary_add' cpt_njq_pMax (const 1)))
    exact computableInPolyTime_congr
      (unary_add' (unary_add' hBaseDst' (unary_mul' (const bExpFin.val) (unary_add' hj' (const 2))))
        (unary_add' hq (const 1)))
      fun _ => rfl

private lemma computableInPolyTime_dfaInDst {k : ℕ} {Q : Type}
    (s : HistSym k Q) (bExpFin : Fin 2) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        let n := p.1.1
        let j := p.1.2
        let pMax := if j = n + 1 then n + 2 else j + 2
        let baseDst := 10 + 12 * (pMax + 1)
        let pos := p.2
        let bExp := decide (bExpFin.val = 1)
        if 1 ≤ pos ∧ pos ≤ j + 1 then
          if pos < j + 1 then
            match s with
            | .hash | .dollar => 0
            | _ => baseDst + bExpFin.val * (j + 2) + (pos + 1)
          else
            match s with
            | .inBit b => if b == bExp then 9 else 0
            | _ => 0
        else 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNJ := encPair encUnary encUnary
  let encNJQ := encPair encNJ encUnary
  let eqV : ℕ := match s with
    | .inBit b => if b == decide (bExpFin.val = 1) then 9 else 0
    | _ => 0
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNJQ encUnary := snd _ _
  have hj' := (snd encUnary encUnary).comp (fst encNJ encUnary)
  have hIn : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide (1 ≤ p.2 ∧ p.2 ≤ p.1.2 + 1)) encNJQ encBool :=
    computableInPolyTime_andDec (unary_le' (const 1) hq)
      (computableInPolyTime_congr (unary_lt' hq (unary_add' hj' (const 2))) fun p => by
        simp [Nat.lt_succ_iff])
  exact computableInPolyTime_congr
    (computableInPolyTime_iteDec hIn
      (computableInPolyTime_iteDec (unary_lt' hq (unary_add' hj' (const 1)))
        (computableInPolyTime_dfaInDstLt s bExpFin) (const eqV))
      (const 0))
    fun _ => rfl

private lemma computableInPolyTime_dfaInV4 {k : ℕ} {Q : Type}
    (M : MultiTapeTM k Bool Q) (s : HistSym k Q) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        match s with
        | .dollar => 1
        | .hdr h => 10 + (inSlotEquiv (moveInputDir M h, false, false)).val *
            ((if p.1.2 = p.1.1 + 1 then p.1.1 + 2 else p.1.2 + 2) + 1) + 1
        | _ => 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  cases s with
  | dollar => exact computableInPolyTime_congr (const 1) fun _ => rfl
  | hdr h =>
    exact computableInPolyTime_congr
      (unary_add'
        (unary_add' (const 10)
          (unary_mul' (const (inSlotEquiv (moveInputDir M h, false, false)).val)
            (unary_add' cpt_njq_pMax (const 1))))
        (const 1))
      fun _ => rfl
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaInV7 {k : ℕ} {Q : Type} (s : HistSym k Q) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        match s with
        | .dollar => 1
        | .hdr _ => 10 + 12 * ((if p.1.2 = p.1.1 + 1 then p.1.1 + 2 else p.1.2 + 2) + 1) + 1
        | _ => 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  cases s with
  | dollar => exact computableInPolyTime_congr (const 1) fun _ => rfl
  | hdr _ =>
    have hBaseDst' := unary_add' (const 10)
      (unary_mul' (const 12) (unary_add' cpt_njq_pMax (const 1)))
    exact computableInPolyTime_congr (unary_add' hBaseDst' (const 1)) fun _ => rfl
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaInV8 {k : ℕ} {Q : Type} (s : HistSym k Q) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        match s with
        | .dollar => 1
        | .hdr _ => 10 + 12 * ((if p.1.2 = p.1.1 + 1 then p.1.1 + 2 else p.1.2 + 2) + 1) +
            (p.1.2 + 2) + 1
        | _ => 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encNJ := encPair encUnary encUnary
  cases s with
  | dollar => exact computableInPolyTime_congr (const 1) fun _ => rfl
  | hdr _ =>
    have hj' := (snd encUnary encUnary).comp (fst encNJ encUnary)
    have hBaseDst' := unary_add' (const 10)
      (unary_mul' (const 12) (unary_add' cpt_njq_pMax (const 1)))
    exact computableInPolyTime_congr
      (unary_add' (unary_add' hBaseDst' (unary_add' hj' (const 2))) (const 1))
      fun _ => rfl
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaIn {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => dfaIn M p.1 p.2 isOdd)
      (encPair encUnary encUnary) encSingleAcceptDFA := by
  let encNJ := encPair encUnary encUnary
  let encNJQ := encPair encNJ encUnary
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encNJ encUnary := fst _ _
  have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encNJ encUnary := snd _ _
  have hpMax : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 = p.1 + 1 then p.1 + 2 else p.2 + 2) encNJ encUnary :=
    computableInPolyTime_iteDec (computableInPolyTime_eqDec hj (unary_add' hn (const 1)))
      (unary_add' hn (const 2)) (unary_add' hj (const 2))
  have hpMax1 := unary_add' hpMax (const 1)
  have hj2 := unary_add' hj (const 2)
  have hBaseDst : ComputableInPolyTime
      (fun p : ℕ × ℕ => 10 + 12 * ((if p.2 = p.1 + 1 then p.1 + 2 else p.2 + 2) + 1))
      encNJ encUnary :=
    unary_add' (const 10) (unary_mul' (const 12) hpMax1)
  have hNum : ComputableInPolyTime
      (fun p : ℕ × ℕ => 10 + 12 * ((if p.2 = p.1 + 1 then p.1 + 2 else p.2 + 2) + 1) +
        2 * (p.2 + 2))
      encNJ encUnary :=
    unary_add' hBaseDst (unary_mul' (const 2) hj2)
  have hSym : ∀ s : HistSym k Q, ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => dfaInStepSym M p.1.1 p.1.2 isOdd p.2 s) encNJQ encUnary := by
    intro s
    let v2 : ℕ := match s with | .hash => if isOdd then 3 else 4 | _ => 0
    let v3 : ℕ := match s with | .hash => 4 | .dollar => 0 | _ => 3
    let v5 : ℕ := match s with | .hash => 7 | .dollar => 0 | _ => 5
    let v6 : ℕ := match s with | .hash => 8 | .dollar => 0 | _ => 6
    let v9 : ℕ := match s with | .hash => 4 | .dollar => 0 | _ => 9
    have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNJQ encUnary := snd _ _
    have hFindDst := computableInPolyTime_findSlot hBaseDst hj2
      (fun bExpFin => computableInPolyTime_dfaInDst s bExpFin) (const 0)
    have hFindSrc' := computableInPolyTime_findSlot (const 10) hpMax1
      (fun slot => computableInPolyTime_dfaInSrc s slot) hFindDst
    have hStep :=
      computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 2)) (const v2)
        (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 3)) (const v3)
          (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 4))
            (computableInPolyTime_dfaInV4 M s)
            (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 5)) (const v5)
              (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 6)) (const v6)
                (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 7))
                  (computableInPolyTime_dfaInV7 s)
                  (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 8))
                    (computableInPolyTime_dfaInV8 s)
                    (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 9))
                      (const v9) hFindSrc')))))))
    exact computableInPolyTime_congr hStep fun _ => by dsimp only [dfaInStepSym]; rfl
  refine computableInPolyTime_mkSingleAcceptDFA (Fintype.card (HistSym k Q))
    hNum (const 2) (const 1) ?_
  intro c hc
  rw [List.mem_range] at hc
  exact computableInPolyTime_congr (hSym ((symEquiv k Q).symm ⟨c, hc⟩)) fun p => by
    simp only [dfaInStep, hc, ↓reduceDIte]

/-! ### 7. Parity-split work-cell checkers `D_work` -/

/-- Number of work-scan slots `10 * 2 * 3 * 2 = 120`. -/
@[expose] noncomputable def workSlotCount : ℕ :=
  Fintype.card (Option (Option (Option Bool) × SignType) × Bool × Option Bool × Bool)

/-- Symbol-level transition function for `dfaWork i n S u isOdd` (`u < 2 * S + 1`).
States (`p0 := (n + 3) + i * (2 * S + 1) + u`,
`pMax := (n + 3) + i * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1)`,
`baseDst := 18 + workSlotCount * (pMax + 1)`):
`0` dead, `1` accept, `2` init, `3` skip `B_0`, `4` read source header or `$`,
`5 + cExp` (`waitSrcHash`), `11 + cExp` (`atDstBoundary`), `17` (`waitDstHash`),
`18 + slot * (pMax + 1) + pos` (`scanSrc`), `baseDst + cExp * (p0 + 1) + pos` (`scanDst`). -/
@[expose] noncomputable def dfaWorkStepSym {k : ℕ} {Q : Type}
    (M : MultiTapeTM k Bool Q) (i : Fin k) (n S u : ℕ) (isOdd : Bool) (q : ℕ)
    (sym : HistSym k Q) : ℕ :=
  let W := 2 * S + 1
  let p0 := (n + 3) + i.val * W + u
  let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
  let baseDst := 18 + workSlotCount * (pMax + 1)
  if q = 2 then match sym with | .hash => if isOdd then 3 else 4 | _ => 0
  else if q = 3 then match sym with | .hash => 4 | .dollar => 0 | _ => 3
  else if q = 4 then
    match sym with
    | .dollar => 1
    | .hdr h =>
      18 + (workSlotEquiv (workLocalAction M i h, false, none, false)).val * (pMax + 1) + 1
    | _ => 0
  else if 5 ≤ q ∧ q < 11 then
    match sym with | .hash => q + 6 | .dollar => 0 | _ => q
  else if 11 ≤ q ∧ q < 17 then
    let cExp := q - 11
    match sym with
    | .dollar => 1
    | .hdr _ => baseDst + cExp * (p0 + 1) + 1
    | _ => 0
  else if q = 17 then
    match sym with | .hash => 4 | .dollar => 0 | _ => 17
  else
    findSlot workSlotCount 18 (pMax + 1) q
      (fun slot pos =>
        let (act, hdPrev, symCur, hdCur) := workSlotEquiv.symm slot
        if 1 ≤ pos ∧ pos ≤ pMax then
          if pos < n + 3 then
            match sym with
            | .inBit _ =>
              18 + (workSlotEquiv (act, hdPrev, symCur, hdCur)).val * (pMax + 1) + (pos + 1)
            | _ => 0
          else
            match sym with
            | .workCell s hd =>
              let hdPrev' := if u ≠ 0 ∧ pos + 1 = p0 then hd else hdPrev
              let symCur' := if pos = p0 then s else symCur
              let hdCur' := if pos = p0 then hd else hdCur
              if pos < pMax then
                18 + (workSlotEquiv (act, hdPrev', symCur', hdCur')).val * (pMax + 1) + (pos + 1)
              else
                let hdNext := if u + 1 = W then false else hd
                let cExp := workCellEquiv (nextWorkCell act symCur' hdPrev' hdCur' hdNext)
                5 + cExp.val
            | _ => 0
        else 0)
      (findSlot 6 baseDst (p0 + 1) q
        (fun cExpFin pos =>
          if 1 ≤ pos ∧ pos ≤ p0 then
            if pos < p0 then
              match sym with
              | .hash | .dollar => 0
              | _ => baseDst + cExpFin.val * (p0 + 1) + (pos + 1)
            else
              match sym with
              | .workCell s hd =>
                if workCellEquiv (s, hd) == cExpFin then 17 else 0
              | _ => 0
          else 0)
        0)

/-- Transition function for `dfaWork i n S u isOdd` (`u < 2 * S + 1`). -/
@[expose] noncomputable def dfaWorkStep {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (i : Fin k) (n S u : ℕ) (isOdd : Bool) (q c : ℕ) : ℕ :=
  if hc : c < Fintype.card (HistSym k Q) then
    dfaWorkStepSym M i n S u isOdd q ((symEquiv k Q).symm ⟨c, hc⟩)
  else 0

/-- Parity-split local work-cell checker `D_work,i,u,p`. -/
@[expose] noncomputable def dfaWork {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (i : Fin k) (n S u : ℕ) (isOdd : Bool) : SingleAcceptDFA :=
  let W := 2 * S + 1
  let p0 := (n + 3) + i.val * W + u
  let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
  mkSingleAcceptDFA (18 + workSlotCount * (pMax + 1) + 6 * (p0 + 1)) 2 1
    (dfaWorkStep M i n S u isOdd) (Fintype.card (HistSym k Q))

theorem dfaWork_wellFormed {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (i : Fin k) (n S u : ℕ) (isOdd : Bool) :
    (dfaWork M i n S u isOdd).WellFormed (Fintype.card (HistSym k Q)) := by
  have hp0 : 3 ≤ (n + 3) + i.val * (2 * S + 1) + u := by omega
  have hpMax : (n + 3) + i.val * (2 * S + 1) + u ≤
      (n + 3) + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1) := by
    split_ifs <;> omega
  refine wellFormed_mkSingleAcceptDFA (by omega) (by omega) (by omega) ?_
  intro q hq c hc
  simp only [dfaWorkStep, hc, ↓reduceDIte]
  dsimp only [dfaWorkStepSym]
  by_cases h2 : q = 2
  · simp only [h2, ↓reduceIte]
    cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> split_ifs <;> omega
  simp only [h2, ↓reduceIte]; by_cases h3 : q = 3
  · simp only [h3, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [h3, ↓reduceIte]; by_cases h4 : q = 4
  · simp only [h4, ↓reduceIte]
    cases (symEquiv k Q).symm ⟨c, hc⟩ with
    | hdr h =>
      dsimp only
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (mul_add_lt_of_lt (Fin.isLt _) (show 1 < _ by omega)) 18)
        (Nat.le_add_right _ _)
    | _ => dsimp only; omega
  simp only [h4, ↓reduceIte]; by_cases h5 : 5 ≤ q ∧ q < 11
  · simp only [eq_true h5, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [eq_false h5, ↓reduceIte]; by_cases h11 : 11 ≤ q ∧ q < 17
  · simp only [eq_true h11, ↓reduceIte]
    have hmul := Nat.mul_le_mul_right ((n + 3) + i.val * (2 * S + 1) + u + 1)
      (show q - 11 ≤ 5 by omega)
    cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [eq_false h11, ↓reduceIte]; by_cases h17 : q = 17
  · simp only [h17, ↓reduceIte]; cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> omega
  simp only [h17, ↓reduceIte]
  refine findSlot_lt 18
    (((n + 3) + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1)) + 1)
    q _ _ (fun slot pos hpos => ?_) ?_
  · by_cases hpb : 1 ≤ pos ∧ pos ≤
        (n + 3) + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1)
    · simp only [eq_true hpb, ↓reduceIte]; by_cases hlt1 : pos < n + 3
      · simp only [hlt1, ↓reduceIte]
        cases (symEquiv k Q).symm ⟨c, hc⟩ with
        | inBit _ => dsimp only; exact add_mul_add_lt_add (Fin.isLt _) (by omega)
        | _ => dsimp only; omega
      · simp only [hlt1, ↓reduceIte]
        cases (symEquiv k Q).symm ⟨c, hc⟩ with
        | workCell s hd =>
          dsimp only
          by_cases hlt2 : pos <
              (n + 3) + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1)
          · simp only [hlt2, ↓reduceIte]; exact add_mul_add_lt_add (Fin.isLt _) (by omega)
          · simp only [hlt2, ↓reduceIte]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Fin.isLt _) 5) (by omega)
        | _ => dsimp only; omega
    · simp only [eq_false hpb, ↓reduceIte]; omega
  · refine findSlot_lt
      (18 + workSlotCount *
        (((n + 3) + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1)) + 1))
      (((n + 3) + i.val * (2 * S + 1) + u) + 1) q _ 0 (fun cExpFin pos hpos => ?_) (by omega)
    by_cases hpb : 1 ≤ pos ∧ pos ≤ (n + 3) + i.val * (2 * S + 1) + u
    · simp only [eq_true hpb, ↓reduceIte]; by_cases hlt : pos < (n + 3) + i.val * (2 * S + 1) + u
      · simp only [hlt, ↓reduceIte]
        cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> try omega
        all_goals
          rw [Nat.add_assoc]
          exact Nat.add_lt_add_left (mul_add_lt_of_lt cExpFin.isLt
            (show pos + 1 < (n + 3) + i.val * (2 * S + 1) + u + 1 by omega)) _
      · simp only [hlt, ↓reduceIte]
        cases (symEquiv k Q).symm ⟨c, hc⟩ <;> dsimp only <;> split_ifs <;> omega
    · simp only [eq_false hpb, ↓reduceIte]; omega

theorem dfaWork_def {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (i : Fin k) (n S u : ℕ) (isOdd : Bool) :
    let W := 2 * S + 1
    let p0 := (n + 3) + i.val * W + u
    let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
    dfaWork M i n S u isOdd = mkSingleAcceptDFA
      (18 + workSlotCount * (pMax + 1) + 6 * (p0 + 1)) 2 1
      (dfaWorkStep M i n S u isOdd) (Fintype.card (HistSym k Q)) := rfl

theorem dfaWorkStep_eq {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (i : Fin k) (n S u : ℕ) (isOdd : Bool) (q c : ℕ)
    (hc : c < Fintype.card (HistSym k Q)) :
    dfaWorkStep M i n S u isOdd q c =
      dfaWorkStepSym M i n S u isOdd q ((symEquiv k Q).symm ⟨c, hc⟩) := by
  simp [dfaWorkStep, hc]

theorem dfaWorkStepSym_zero {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) (isOdd : Bool) (sym : HistSym k Q) :
    dfaWorkStepSym M i n S u isOdd 0 sym = 0 := by
  let W := 2 * S + 1
  let p0 := (n + 3) + i.val * W + u
  let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
  dsimp only [dfaWorkStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [findSlot_eq_default (K := workSlotCount) 18 (pMax + 1) 0 _ _ (Or.inl (by omega)),
    findSlot_eq_default (K := 6) (18 + workSlotCount * (pMax + 1)) (p0 + 1) 0 _ 0
      (Or.inl (by omega))]

theorem dfaWorkStepSym_three_of_ne {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) {sym : HistSym k Q} (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaWorkStepSym M i n S u true 3 sym = 3 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaWorkStepSym_four_hdr {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) (isOdd : Bool) (h : Header k Q) :
    dfaWorkStepSym M i n S u isOdd 4 (.hdr h) =
      18 + (workSlotEquiv (workLocalAction M i h, false, none, false)).val *
        (((n + 3) + i.val * (2 * S + 1) +
          (if u + 1 = 2 * S + 1 then u else u + 1)) + 1) + 1 := rfl

theorem dfaWorkStepSym_five_add {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) (isOdd : Bool) {cExp : ℕ} (hc : cExp < 6) (sym : HistSym k Q) :
    dfaWorkStepSym M i n S u isOdd (5 + cExp) sym =
      match sym with | .hash => 5 + cExp + 6 | .dollar => 0 | _ => 5 + cExp := by
  dsimp only [dfaWorkStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)

theorem dfaWorkStepSym_eleven_add {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) (isOdd : Bool) {cExp : ℕ} (hc : cExp < 6) (sym : HistSym k Q) :
    let W := 2 * S + 1
    let p0 := (n + 3) + i.val * W + u
    let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
    let baseDst := 18 + workSlotCount * (pMax + 1)
    dfaWorkStepSym M i n S u isOdd (11 + cExp) sym =
      match sym with | .dollar => 1 | .hdr _ => baseDst + cExp * (p0 + 1) + 1 | _ => 0 := by
  dsimp only [dfaWorkStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
    show 11 + cExp - 11 = cExp by omega]

theorem dfaWorkStepSym_seventeen_of_ne {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) (isOdd : Bool) {sym : HistSym k Q}
    (h1 : sym ≠ .hash) (h2 : sym ≠ .dollar) :
    dfaWorkStepSym M i n S u isOdd 17 sym = 17 := by
  cases sym <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem dfaWorkStepSym_seventeen_hash {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) (isOdd : Bool) :
    dfaWorkStepSym M i n S u isOdd 17 .hash = 4 := rfl

theorem dfaWorkStepSym_src {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) (isOdd : Bool) (slot : Fin workSlotCount) {pos : ℕ}
    (hp1 : 1 ≤ pos)
    (hp2 : pos ≤ (n + 3) + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1))
    (sym : HistSym k Q) :
    let W := 2 * S + 1
    let p0 := (n + 3) + i.val * W + u
    let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
    dfaWorkStepSym M i n S u isOdd (18 + slot.val * (pMax + 1) + pos) sym =
      let (act, hdPrev, symCur, hdCur) := workSlotEquiv.symm slot
      if pos < n + 3 then
        match sym with
        | .inBit _ => 18 + (workSlotEquiv (act, hdPrev, symCur, hdCur)).val * (pMax + 1) + (pos + 1)
        | _ => 0
      else
        match sym with
        | .workCell s hd =>
          let hdPrev' := if u ≠ 0 ∧ pos + 1 = p0 then hd else hdPrev
          let symCur' := if pos = p0 then s else symCur
          let hdCur' := if pos = p0 then hd else hdCur
          if pos < pMax then
            18 + (workSlotEquiv (act, hdPrev', symCur', hdCur')).val * (pMax + 1) + (pos + 1)
          else
            let hdNext := if u + 1 = W then false else hd
            5 + (workCellEquiv (nextWorkCell act symCur' hdPrev' hdCur' hdNext)).val
        | _ => 0 := by
  dsimp only [dfaWorkStepSym]
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [findSlot_eq 18 _ _ _ slot (by omega)]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hp1, hp2⟩)

theorem dfaWorkStepSym_dst {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (i : Fin k) (n S u : ℕ) (isOdd : Bool) (cExpFin : Fin 6) {pos : ℕ}
    (hp1 : 1 ≤ pos) (hp2 : pos ≤ (n + 3) + i.val * (2 * S + 1) + u) (sym : HistSym k Q) :
    let W := 2 * S + 1
    let p0 := (n + 3) + i.val * W + u
    let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
    let baseDst := 18 + workSlotCount * (pMax + 1)
    dfaWorkStepSym M i n S u isOdd (baseDst + cExpFin.val * (p0 + 1) + pos) sym =
      if pos < p0 then
        match sym with | .hash | .dollar => 0 | _ => baseDst + cExpFin.val * (p0 + 1) + (pos + 1)
      else
        match sym with
        | .workCell s hd => if workCellEquiv (s, hd) == cExpFin then 17 else 0
        | _ => 0 := by
  dsimp only [dfaWorkStepSym]
  have hp0_le : (n + 3) + i.val * (2 * S + 1) + u ≤
      (n + 3) + i.val * (2 * S + 1) + (if u + 1 = 2 * S + 1 then u else u + 1) := by
    split_ifs <;> omega
  repeat rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [findSlot_eq_default (K := workSlotCount) 18 _ _ _ _ (Or.inr (by omega)),
    findSlot_eq _ _ _ _ cExpFin (by omega)]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hp1, hp2⟩)

private lemma cpt_nsuq_base {k : ℕ} (i : Fin k) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSU := encPair (encPair encUnary encUnary) encUnary
  let encNSUQ := encPair encNSU encUnary
  have hnsu : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1) encNSUQ encNSU := fst _ _
  have hn' := ((fst _ _).comp (fst _ _)).comp hnsu
  have hS' := ((snd _ _).comp (fst _ _)).comp hnsu
  exact unary_add' (unary_add' hn' (const 3))
    (unary_mul' (const i.val) (unary_add' (unary_mul' (const 2) hS') (const 1)))

private lemma cpt_nsuq_p0 {k : ℕ} (i : Fin k) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
  unary_add' (cpt_nsuq_base i) ((snd _ _).comp (fst _ _))

private lemma cpt_nsuq_pMax {k : ℕ} (i : Fin k) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) +
          (if p.1.2 + 1 = 2 * p.1.1.2 + 1 then p.1.2 else p.1.2 + 1))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSU := encPair (encPair encUnary encUnary) encUnary
  let encNSUQ := encPair encNSU encUnary
  have hnsu : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1) encNSUQ encNSU := fst _ _
  have hS' := ((snd _ _).comp (fst _ _)).comp hnsu
  have hu' := (snd _ _).comp hnsu
  have hW' := unary_add' (unary_mul' (const 2) hS') (const 1)
  exact unary_add' (cpt_nsuq_base i)
    (computableInPolyTime_iteDec (computableInPolyTime_eqDec (unary_add' hu' (const 1)) hW')
      hu' (unary_add' hu' (const 1)))

private lemma computableInPolyTime_dfaWorkSrcIn {k : ℕ} {Q : Type}
    (i : Fin k) (sym₀ : HistSym k Q) (slot : Fin workSlotCount) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        let (act, hdPrev, symCur, hdCur) := workSlotEquiv.symm slot
        match sym₀ with
        | .inBit _ =>
          18 + (workSlotEquiv (act, hdPrev, symCur, hdCur)).val *
            (((p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) +
              (if p.1.2 + 1 = 2 * p.1.1.2 + 1 then p.1.2 else p.1.2 + 1)) + 1) + (p.2 + 1)
        | _ => 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSUQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let act := (workSlotEquiv.symm slot).1
  let hdPrev := (workSlotEquiv.symm slot).2.1
  let symCur := (workSlotEquiv.symm slot).2.2.1
  let hdCur := (workSlotEquiv.symm slot).2.2.2
  cases sym₀ with
  | inBit _ =>
    have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encNSUQ encUnary := snd _ _
    have hpMax1' := unary_add' (cpt_nsuq_pMax i) (const 1)
    exact computableInPolyTime_congr
      (unary_add'
        (unary_add' (const 18)
          (unary_mul' (const (workSlotEquiv (act, hdPrev, symCur, hdCur)).val) hpMax1'))
        (unary_add' hq (const 1)))
      fun _ => rfl
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaWorkSrcWork {k : ℕ} {Q : Type}
    (i : Fin k) (sym₀ : HistSym k Q) (slot : Fin workSlotCount) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        let (act, hdPrev, symCur, hdCur) := workSlotEquiv.symm slot
        match sym₀ with
        | .workCell s hd =>
          let hdPrev' := if p.1.2 ≠ 0 ∧ p.2 + 1 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2
            then hd else hdPrev
          let symCur' :=
            if p.2 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2 then s else symCur
          let hdCur' :=
            if p.2 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2 then hd else hdCur
          let pMax := (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) +
            (if p.1.2 + 1 = 2 * p.1.1.2 + 1 then p.1.2 else p.1.2 + 1)
          if p.2 < pMax then
            18 + (workSlotEquiv (act, hdPrev', symCur', hdCur')).val * (pMax + 1) + (p.2 + 1)
          else
            let hdNext := if p.1.2 + 1 = 2 * p.1.1.2 + 1 then false else hd
            5 + (workCellEquiv (nextWorkCell act symCur' hdPrev' hdCur' hdNext)).val
        | _ => 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSU := encPair (encPair encUnary encUnary) encUnary
  let encNSUQ := encPair encNSU encUnary
  let act := (workSlotEquiv.symm slot).1
  let hdPrev := (workSlotEquiv.symm slot).2.1
  let symCur := (workSlotEquiv.symm slot).2.2.1
  let hdCur := (workSlotEquiv.symm slot).2.2.2
  cases sym₀ with
  | workCell s hd =>
    dsimp only
    have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encNSUQ encUnary := snd _ _
    have hS' := ((snd _ _).comp (fst _ _)).comp (fst encNSU encUnary)
    have hu' := (snd _ _).comp (fst encNSU encUnary)
    have hW' := unary_add' (unary_mul' (const 2) hS') (const 1)
    have hp0' := cpt_nsuq_p0 i
    have hpMax' := cpt_nsuq_pMax i
    have hpos1 := unary_add' hq (const 1)
    have hcPrev : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
          decide (p.1.2 ≠ 0 ∧ p.2 + 1 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2))
        encNSUQ encBool :=
      computableInPolyTime_andDec
        (computableInPolyTime_congr (bool_not.comp (computableInPolyTime_eqDec hu' (const 0)))
          fun _ => by simp)
        (computableInPolyTime_eqDec hpos1 hp0')
    have hcAt : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
          decide (p.2 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2))
        encNSUQ encBool :=
      computableInPolyTime_congr (computableInPolyTime_eqDec hq hp0') fun _ => by simp
    have hcEnd : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ => decide (p.1.2 + 1 = 2 * p.1.1.2 + 1))
        encNSUQ encBool :=
      computableInPolyTime_congr (computableInPolyTime_eqDec (unary_add' hu' (const 1)) hW')
        fun _ => by simp
    have hSlotVal : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
          (workSlotEquiv (act,
            if p.1.2 ≠ 0 ∧ p.2 + 1 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2
              then hd else hdPrev,
            if p.2 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2 then s else symCur,
            if p.2 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2 then hd else hdCur)).val)
        encNSUQ encUnary :=
      computableInPolyTime_congr
        (computableInPolyTime_iteDec hcPrev
          (computableInPolyTime_iteDec hcAt
            (const (workSlotEquiv (act, hd, s, hd)).val)
            (const (workSlotEquiv (act, hd, symCur, hdCur)).val))
          (computableInPolyTime_iteDec hcAt
            (const (workSlotEquiv (act, hdPrev, s, hd)).val)
            (const (workSlotEquiv (act, hdPrev, symCur, hdCur)).val)))
        fun _ => by split_ifs <;> rfl
    have hLtB := unary_add'
      (unary_add' (const 18) (unary_mul' hSlotVal (unary_add' hpMax' (const 1)))) hpos1
    have hEndB : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
          5 + (workCellEquiv (nextWorkCell act
            (if p.2 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2 then s else symCur)
            (if p.1.2 ≠ 0 ∧ p.2 + 1 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2
              then hd else hdPrev)
            (if p.2 = (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2 then hd else hdCur)
            (if p.1.2 + 1 = 2 * p.1.1.2 + 1 then false else hd))).val)
        encNSUQ encUnary :=
      computableInPolyTime_congr
        (computableInPolyTime_iteDec hcPrev
          (computableInPolyTime_iteDec hcAt
            (computableInPolyTime_iteDec hcEnd
              (const (5 + (workCellEquiv (nextWorkCell act s hd hd false)).val))
              (const (5 + (workCellEquiv (nextWorkCell act s hd hd hd)).val)))
            (computableInPolyTime_iteDec hcEnd
              (const (5 + (workCellEquiv (nextWorkCell act symCur hd hdCur false)).val))
              (const (5 + (workCellEquiv (nextWorkCell act symCur hd hdCur hd)).val))))
          (computableInPolyTime_iteDec hcAt
            (computableInPolyTime_iteDec hcEnd
              (const (5 + (workCellEquiv (nextWorkCell act s hdPrev hd false)).val))
              (const (5 + (workCellEquiv (nextWorkCell act s hdPrev hd hd)).val)))
            (computableInPolyTime_iteDec hcEnd
              (const (5 + (workCellEquiv (nextWorkCell act symCur hdPrev hdCur false)).val))
              (const (5 + (workCellEquiv (nextWorkCell act symCur hdPrev hdCur hd)).val)))))
        fun _ => by split_ifs <;> rfl
    exact computableInPolyTime_iteDec (unary_lt' hq hpMax') hLtB hEndB
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaWorkSrc {k : ℕ} {Q : Type}
    (i : Fin k) (sym₀ : HistSym k Q) (slot : Fin workSlotCount) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        let n := p.1.1.1
        let S := p.1.1.2
        let u := p.1.2
        let W := 2 * S + 1
        let p0 := (n + 3) + i.val * W + u
        let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
        let pos := p.2
        let (act, hdPrev, symCur, hdCur) := workSlotEquiv.symm slot
        if 1 ≤ pos ∧ pos ≤ pMax then
          if pos < n + 3 then
            match sym₀ with
            | .inBit _ =>
              18 + (workSlotEquiv (act, hdPrev, symCur, hdCur)).val * (pMax + 1) + (pos + 1)
            | _ => 0
          else
            match sym₀ with
            | .workCell s hd =>
              let hdPrev' := if u ≠ 0 ∧ pos + 1 = p0 then hd else hdPrev
              let symCur' := if pos = p0 then s else symCur
              let hdCur' := if pos = p0 then hd else hdCur
              if pos < pMax then
                18 + (workSlotEquiv (act, hdPrev', symCur', hdCur')).val * (pMax + 1) + (pos + 1)
              else
                let hdNext := if u + 1 = W then false else hd
                let cExp := workCellEquiv (nextWorkCell act symCur' hdPrev' hdCur' hdNext)
                5 + cExp.val
            | _ => 0
        else 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSU := encPair (encPair encUnary encUnary) encUnary
  let encNSUQ := encPair encNSU encUnary
  have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encNSUQ encUnary := snd _ _
  have hn' := ((fst _ _).comp (fst _ _)).comp (fst encNSU encUnary)
  have hIn : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        decide (1 ≤ p.2 ∧ p.2 ≤ (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) +
          (if p.1.2 + 1 = 2 * p.1.1.2 + 1 then p.1.2 else p.1.2 + 1)))
      encNSUQ encBool :=
    computableInPolyTime_andDec (unary_le' (const 1) hq)
      (computableInPolyTime_congr (unary_lt' hq (unary_add' (cpt_nsuq_pMax i) (const 1)))
        fun p => by simp)
  exact computableInPolyTime_iteDec hIn
    (computableInPolyTime_iteDec (unary_lt' hq (unary_add' hn' (const 3)))
      (computableInPolyTime_dfaWorkSrcIn i sym₀ slot)
      (computableInPolyTime_dfaWorkSrcWork i sym₀ slot))
    (const 0)

private lemma computableInPolyTime_dfaWorkDstLt {k : ℕ} {Q : Type}
    (i : Fin k) (sym₀ : HistSym k Q) (cExpFin : Fin 6) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        match sym₀ with
        | .hash | .dollar => 0
        | _ =>
          (18 + workSlotCount *
            (((p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) +
              (if p.1.2 + 1 = 2 * p.1.1.2 + 1 then p.1.2 else p.1.2 + 1)) + 1)) +
            cExpFin.val * (((p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2) + 1) +
            (p.2 + 1))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSUQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  cases sym₀ with
  | hash => exact computableInPolyTime_congr (const 0) fun _ => rfl
  | dollar => exact computableInPolyTime_congr (const 0) fun _ => rfl
  | _ =>
    have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encNSUQ encUnary := snd _ _
    have hBaseDst' := unary_add' (const 18)
      (unary_mul' (const workSlotCount) (unary_add' (cpt_nsuq_pMax i) (const 1)))
    exact computableInPolyTime_congr
      (unary_add'
        (unary_add' hBaseDst'
          (unary_mul' (const cExpFin.val) (unary_add' (cpt_nsuq_p0 i) (const 1))))
        (unary_add' hq (const 1)))
      fun _ => rfl

private lemma computableInPolyTime_dfaWorkDst {k : ℕ} {Q : Type}
    (i : Fin k) (sym₀ : HistSym k Q) (cExpFin : Fin 6) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        let n := p.1.1.1
        let S := p.1.1.2
        let u := p.1.2
        let W := 2 * S + 1
        let p0 := (n + 3) + i.val * W + u
        let pMax := (n + 3) + i.val * W + (if u + 1 = W then u else u + 1)
        let baseDst := 18 + workSlotCount * (pMax + 1)
        let pos := p.2
        if 1 ≤ pos ∧ pos ≤ p0 then
          if pos < p0 then
            match sym₀ with
            | .hash | .dollar => 0
            | _ => baseDst + cExpFin.val * (p0 + 1) + (pos + 1)
          else
            match sym₀ with
            | .workCell s hd => if workCellEquiv (s, hd) == cExpFin then 17 else 0
            | _ => 0
        else 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSUQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let eqV : ℕ := match sym₀ with
    | .workCell s hd => if workCellEquiv (s, hd) == cExpFin then 17 else 0
    | _ => 0
  have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encNSUQ encUnary := snd _ _
  have hp0' := cpt_nsuq_p0 i
  have hIn : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        decide (1 ≤ p.2 ∧ p.2 ≤ (p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2))
      encNSUQ encBool :=
    computableInPolyTime_andDec (unary_le' (const 1) hq)
      (computableInPolyTime_congr (unary_lt' hq (unary_add' hp0' (const 1))) fun p => by simp)
  exact computableInPolyTime_congr
    (computableInPolyTime_iteDec hIn
      (computableInPolyTime_iteDec (unary_lt' hq hp0')
        (computableInPolyTime_dfaWorkDstLt i sym₀ cExpFin) (const eqV))
      (const 0))
    fun _ => rfl

private lemma computableInPolyTime_dfaWorkV4 {k : ℕ} {Q : Type}
    (M : MultiTapeTM k Bool Q) (i : Fin k) (sym₀ : HistSym k Q) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        match sym₀ with
        | .dollar => 1
        | .hdr h => 18 + (workSlotEquiv (workLocalAction M i h, false, none, false)).val *
            (((p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) +
              (if p.1.2 + 1 = 2 * p.1.1.2 + 1 then p.1.2 else p.1.2 + 1)) + 1) + 1
        | _ => 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  cases sym₀ with
  | dollar => exact computableInPolyTime_congr (const 1) fun _ => rfl
  | hdr h =>
    exact computableInPolyTime_congr
      (unary_add'
        (unary_add' (const 18)
          (unary_mul' (const (workSlotEquiv (workLocalAction M i h, false, none, false)).val)
            (unary_add' (cpt_nsuq_pMax i) (const 1))))
        (const 1))
      fun _ => rfl
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaWorkV5_11 {k : ℕ} {Q : Type} (sym₀ : HistSym k Q) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        match sym₀ with | .hash => p.2 + 6 | .dollar => 0 | _ => p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSUQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encNSUQ encUnary := snd _ _
  cases sym₀ with
  | hash => exact computableInPolyTime_congr (unary_add' hq (const 6)) fun _ => rfl
  | dollar => exact computableInPolyTime_congr (const 0) fun _ => rfl
  | _ => exact computableInPolyTime_congr hq fun _ => rfl

private lemma computableInPolyTime_dfaWorkV11_17 {k : ℕ} {Q : Type}
    (i : Fin k) (sym₀ : HistSym k Q) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        match sym₀ with
        | .dollar => 1
        | .hdr _ =>
          (18 + workSlotCount *
            (((p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) +
              (if p.1.2 + 1 = 2 * p.1.1.2 + 1 then p.1.2 else p.1.2 + 1)) + 1)) +
            (p.2 - 11) * (((p.1.1.1 + 3) + i.val * (2 * p.1.1.2 + 1) + p.1.2) + 1) + 1
        | _ => 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encNSUQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  cases sym₀ with
  | dollar => exact computableInPolyTime_congr (const 1) fun _ => rfl
  | hdr _ =>
    have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encNSUQ encUnary := snd _ _
    have hBaseDst' := unary_add' (const 18)
      (unary_mul' (const workSlotCount) (unary_add' (cpt_nsuq_pMax i) (const 1)))
    exact computableInPolyTime_congr
      (unary_add'
        (unary_add' hBaseDst'
          (unary_mul' (unary_sub' hq (const 11)) (unary_add' (cpt_nsuq_p0 i) (const 1))))
        (const 1))
      fun _ => rfl
  | _ => exact computableInPolyTime_congr (const 0) fun _ => rfl

private lemma computableInPolyTime_dfaWork {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (i : Fin k) (isOdd : Bool) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => dfaWork M i p.1.1 p.1.2 p.2 isOdd)
      (encPair (encPair encUnary encUnary) encUnary) encSingleAcceptDFA := by
  let encNSU := encPair (encPair encUnary encUnary) encUnary
  let encNSUQ := encPair encNSU encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encNSU encUnary :=
    (fst _ _).comp (fst _ _)
  have hS : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encNSU encUnary :=
    (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encNSU encUnary := snd _ _
  have hW := unary_add' (unary_mul' (const 2) hS) (const 1)
  have hBase := unary_add' (unary_add' hn (const 3)) (unary_mul' (const i.val) hW)
  have hp01 := unary_add' (unary_add' hBase hu) (const 1)
  have hpMax1 := unary_add' (unary_add' hBase
    (computableInPolyTime_iteDec (computableInPolyTime_eqDec (unary_add' hu (const 1)) hW)
      hu (unary_add' hu (const 1)))) (const 1)
  have hBaseDst := unary_add' (const 18) (unary_mul' (const workSlotCount) hpMax1)
  have hNum := unary_add' hBaseDst (unary_mul' (const 6) hp01)
  have hSym : ∀ sym₀ : HistSym k Q, ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => dfaWorkStepSym M i p.1.1.1 p.1.1.2 p.1.2 isOdd p.2 sym₀)
      encNSUQ encUnary := by
    intro sym₀
    let v2 : ℕ := match sym₀ with | .hash => if isOdd then 3 else 4 | _ => 0
    let v3 : ℕ := match sym₀ with | .hash => 4 | .dollar => 0 | _ => 3
    let v17 : ℕ := match sym₀ with | .hash => 4 | .dollar => 0 | _ => 17
    have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encNSUQ encUnary := snd _ _
    have hFindDst := computableInPolyTime_findSlot hBaseDst hp01
      (fun cExpFin => computableInPolyTime_dfaWorkDst i sym₀ cExpFin) (const 0)
    have hFindSrc := computableInPolyTime_findSlot (const 18) hpMax1
      (fun slot => computableInPolyTime_dfaWorkSrc i sym₀ slot) hFindDst
    have hStep := computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 2)) (const v2)
      (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 3)) (const v3)
        (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 4))
          (computableInPolyTime_dfaWorkV4 M i sym₀)
          (computableInPolyTime_iteDec
            (computableInPolyTime_andDec (unary_le' (const 5) hq) (unary_lt' hq (const 11)))
            (computableInPolyTime_dfaWorkV5_11 sym₀)
            (computableInPolyTime_iteDec
              (computableInPolyTime_andDec (unary_le' (const 11) hq) (unary_lt' hq (const 17)))
              (computableInPolyTime_dfaWorkV11_17 i sym₀)
              (computableInPolyTime_iteDec (computableInPolyTime_eqDec hq (const 17))
                (const v17) hFindSrc)))))
    exact computableInPolyTime_congr hStep fun _ => by dsimp only [dfaWorkStepSym]; rfl
  refine computableInPolyTime_mkSingleAcceptDFA (Fintype.card (HistSym k Q))
    hNum (const 2) (const 1) fun c hc => ?_
  rw [List.mem_range] at hc
  exact computableInPolyTime_congr (hSym ((symEquiv k Q).symm ⟨c, hc⟩)) fun p => by
    simp only [dfaWorkStep, hc, ↓reduceDIte]

/-! ### Assembled reduction instance, well-formedness, and polynomial-time computability -/

/-- Space bound `S(n) = max 1 (C * (n + 1) ^ d)`. -/
@[expose] def reductionSpace (C d n : ℕ) : ℕ :=
  max 1 (C * (n + 1) ^ d)

theorem one_le_reductionSpace (C d n : ℕ) : 1 ≤ reductionSpace C d n :=
  le_max_left 1 _

/-- Complete list of DFAs `F(x)` for a fixed Turing machine `M` and parameters `(x, S)`. -/
@[expose] noncomputable def reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) : List SingleAcceptDFA :=
  [ dfaFmt k Q x.length S,
    dfaInit M x S,
    dfaAcc k Q,
    dfaHdrIn k Q x,
    dfaHdrStep M false,
    dfaHdrStep M true ] ++
    ((List.finRange k).map fun i => dfaHdrWork k Q i x.length S) ++
    ((List.range (x.length + 2)).map fun j => dfaIn M x.length j false) ++
    ((List.range (x.length + 2)).map fun j => dfaIn M x.length j true) ++
    ((List.finRange k).flatMap fun i =>
      (List.range (2 * S + 1)).map fun u => dfaWork M i x.length S u false) ++
    ((List.finRange k).flatMap fun i =>
      (List.range (2 * S + 1)).map fun u => dfaWork M i x.length S u true)

/-- Reduction instance `R_L(x)` mapping binary input `x` to a `DFAIntersectionInstance`. -/
@[expose] noncomputable def reductionInstance {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) (x : List Bool) : DFAIntersectionInstance where
  alphabetSize := Fintype.card (HistSym k Q)
  dfas := reductionDFAs M x (reductionSpace C d x.length)

@[simp]
theorem reductionInstance_alphabetSize {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) (x : List Bool) :
    (reductionInstance M C d x).alphabetSize = Fintype.card (HistSym k Q) := rfl

@[simp]
theorem reductionInstance_dfas {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) (x : List Bool) :
    (reductionInstance M C d x).dfas = reductionDFAs M x (reductionSpace C d x.length) := rfl

theorem dfaFmt_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) :
    dfaFmt k Q x.length S ∈ reductionDFAs M x S := by simp [reductionDFAs]

theorem dfaInit_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) :
    dfaInit M x S ∈ reductionDFAs M x S := by simp [reductionDFAs]

theorem dfaAcc_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) :
    dfaAcc k Q ∈ reductionDFAs M x S := by simp [reductionDFAs]

theorem dfaHdrIn_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) :
    dfaHdrIn k Q x ∈ reductionDFAs M x S := by simp [reductionDFAs]

theorem dfaHdrStep_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) (isOdd : Bool) :
    dfaHdrStep M isOdd ∈ reductionDFAs M x S := by cases isOdd <;> simp [reductionDFAs]

theorem dfaHdrWork_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) (i : Fin k) :
    dfaHdrWork k Q i x.length S ∈ reductionDFAs M x S := by simp [reductionDFAs]

theorem dfaIn_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S j : ℕ) (hj : j < x.length + 2)
    (isOdd : Bool) : dfaIn M x.length j isOdd ∈ reductionDFAs M x S := by
  cases isOdd <;> simp only [reductionDFAs, List.mem_append, List.mem_map, List.mem_range]
  · left; left; left; right; exact ⟨j, hj, rfl⟩
  · left; left; right; exact ⟨j, hj, rfl⟩

theorem dfaWork_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) (i : Fin k) (u : ℕ)
    (hu : u < 2 * S + 1) (isOdd : Bool) :
    dfaWork M i x.length S u isOdd ∈ reductionDFAs M x S := by
  cases isOdd <;> simp only [reductionDFAs, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_finRange, List.mem_range]
  · left; right; exact ⟨i, trivial, u, hu, rfl⟩
  · right; exact ⟨i, trivial, u, hu, rfl⟩

theorem forall_mem_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    {M : MultiTapeTM k Bool Q} {x : List Bool} {S : ℕ} {P : SingleAcceptDFA → Prop}
    (h1 : P (dfaFmt k Q x.length S)) (h2 : P (dfaInit M x S)) (h3 : P (dfaAcc k Q))
    (h4 : P (dfaHdrIn k Q x)) (h5 : ∀ isOdd, P (dfaHdrStep M isOdd))
    (h6 : ∀ i : Fin k, P (dfaHdrWork k Q i x.length S))
    (h7 : ∀ j < x.length + 2, ∀ isOdd, P (dfaIn M x.length j isOdd))
    (h8 : ∀ i : Fin k, ∀ u < 2 * S + 1, ∀ isOdd, P (dfaWork M i x.length S u isOdd)) :
    ∀ D ∈ reductionDFAs M x S, P D := by
  intro D hD
  simp only [reductionDFAs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range] at hD
  rcases hD with ((((h0 | h9) | h10) | h11) | h12) | h13
  · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact h1; exact h2; exact h3; exact h4; exact h5 false; exact h5 true]
  · rcases h9 with ⟨i, _, rfl⟩; exact h6 i
  · rcases h10 with ⟨j, hj, rfl⟩; exact h7 j hj false
  · rcases h11 with ⟨j, hj, rfl⟩; exact h7 j hj true
  · rcases h12 with ⟨i, _, u, hu, rfl⟩; exact h8 i u hu false
  · rcases h13 with ⟨i, _, u, hu, rfl⟩; exact h8 i u hu true

theorem reductionDFAs_wellFormed {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (x : List Bool) (S : ℕ) :
    0 < (reductionDFAs M x S).length ∧
      ∀ D ∈ reductionDFAs M x S, D.WellFormed (Fintype.card (HistSym k Q)) :=
  ⟨by simp [reductionDFAs], forall_mem_reductionDFAs (dfaFmt_wellFormed k Q x.length S)
    (dfaInit_wellFormed M x S) (dfaAcc_wellFormed k Q) (dfaHdrIn_wellFormed k Q x)
    (dfaHdrStep_wellFormed M) (fun i => dfaHdrWork_wellFormed k Q i x.length S)
    (fun j _ isOdd => dfaIn_wellFormed M x.length j isOdd)
    (fun i u _ isOdd => dfaWork_wellFormed M i x.length S u isOdd)⟩

theorem reductionInstance_wellFormed {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) (x : List Bool) :
    (reductionInstance M C d x).WellFormed := by
  rcases reductionDFAs_wellFormed M x (reductionSpace C d x.length) with ⟨hlen, hall⟩
  exact ⟨List.ne_nil_of_length_pos hlen, hall⟩

private lemma computableInPolyTime_reductionSpace (C d : ℕ) :
    ComputableInPolyTime (fun x : List Bool => reductionSpace C d x.length)
      encBits encUnary :=
  computableInPolyTime_congr
    (unary_max.comp ((const 1).prod
      (unary_mul' (const C) ((unary_pow d).comp (unary_add' length_bits (const 1))))))
    fun _ => rfl

private lemma cpt_cons {α β : Type} {encIn : α ↪ List Bool} {encEl : β ↪ List Bool}
    {f : α → β} {g : α → List β} (hf : ComputableInPolyTime f encIn encEl)
    (hg : ComputableInPolyTime g encIn (encList encEl)) :
    ComputableInPolyTime (fun x => f x :: g x) encIn (encList encEl) :=
  computableInPolyTime_congr ((cons encEl).comp (hf.prod hg)) fun _ => rfl

private lemma cpt_append {α β : Type} {encIn : α ↪ List Bool} {encEl : β ↪ List Bool}
    {f g : α → List β} (hf : ComputableInPolyTime f encIn (encList encEl))
    (hg : ComputableInPolyTime g encIn (encList encEl)) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn (encList encEl) :=
  computableInPolyTime_congr ((listAppend encEl).comp (hf.prod hg)) fun _ => rfl

private lemma computableInPolyTime_reductionFixed {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) :
    ComputableInPolyTime
      (fun x : List Bool =>
        [ dfaFmt k Q x.length (reductionSpace C d x.length),
          dfaInit M x (reductionSpace C d x.length),
          dfaAcc k Q, dfaHdrIn k Q x, dfaHdrStep M false, dfaHdrStep M true ])
      encBits (encList encSingleAcceptDFA) := by
  have hxS := (id' (encIn := encBits)).prod (computableInPolyTime_reductionSpace C d)
  have hf1 : ComputableInPolyTime
      (fun x : List Bool => dfaFmt k Q x.length (reductionSpace C d x.length))
      encBits encSingleAcceptDFA :=
    computableInPolyTime_congr ((computableInPolyTime_dfaFmt k Q).comp hxS) fun _ => rfl
  have hf2 : ComputableInPolyTime
      (fun x : List Bool => dfaInit M x (reductionSpace C d x.length))
      encBits encSingleAcceptDFA :=
    computableInPolyTime_congr ((computableInPolyTime_dfaInit M).comp hxS) fun _ => rfl
  exact cpt_cons hf1 (cpt_cons hf2 (cpt_cons (const _) (cpt_cons (computableInPolyTime_dfaHdrIn k Q)
    (cpt_cons (const _) (cpt_cons (const _)
      (const (encOut := encList encSingleAcceptDFA) ([] : List SingleAcceptDFA)))))))

private lemma computableInPolyTime_reductionHdrWork {k : ℕ} {Q : Type} [Fintype Q]
    (C d : ℕ) :
    ComputableInPolyTime
      (fun x : List Bool =>
        (List.finRange k).map fun i => dfaHdrWork k Q i x.length (reductionSpace C d x.length))
      encBits (encList encSingleAcceptDFA) := by
  have hxS := (id' (encIn := encBits)).prod (computableInPolyTime_reductionSpace C d)
  exact mapConst (List.finRange k) fun i _ =>
    computableInPolyTime_congr ((computableInPolyTime_dfaHdrWork k Q i).comp hxS) fun _ => rfl

private lemma computableInPolyTime_reductionInList {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (isOdd : Bool) :
    ComputableInPolyTime
      (fun x : List Bool => (List.range (x.length + 2)).map fun j => dfaIn M x.length j isOdd)
      encBits (encList encSingleAcceptDFA) := by
  have hrIn := range.comp (unary_add' length_bits (const 2))
  have hInArg := (length_bits.comp (fst encBits encUnary)).prod (snd encBits encUnary)
  exact mapWithInput hrIn
    (computableInPolyTime_congr ((computableInPolyTime_dfaIn M isOdd).comp hInArg) fun _ => rfl)

private lemma computableInPolyTime_reductionWorkList {k : ℕ} {Q : Type} [Fintype Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) (isOdd : Bool) :
    ComputableInPolyTime
      (fun x : List Bool =>
        (List.finRange k).flatMap fun i =>
          (List.range (2 * reductionSpace C d x.length + 1)).map fun u =>
            dfaWork M i x.length (reductionSpace C d x.length) u isOdd)
      encBits (encList encSingleAcceptDFA) := by
  have hS := computableInPolyTime_reductionSpace C d
  have hrW := range.comp (unary_add' (unary_mul' (const 2) hS) (const 1))
  have hWorkArg := ((length_bits.prod hS).comp (fst encBits encUnary)).prod (snd encBits encUnary)
  exact flatMapConst (List.finRange k) fun i _ => mapWithInput hrW
    (computableInPolyTime_congr ((computableInPolyTime_dfaWork M i isOdd).comp hWorkArg)
      fun _ => rfl)

private lemma computableInPolyTime_reductionDFAs {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) :
    ComputableInPolyTime (fun x : List Bool => reductionDFAs M x (reductionSpace C d x.length))
      encBits (encList encSingleAcceptDFA) :=
  cpt_append (cpt_append (cpt_append (cpt_append (cpt_append
    (computableInPolyTime_reductionFixed M C d)
    (computableInPolyTime_reductionHdrWork (k := k) (Q := Q) C d))
    (computableInPolyTime_reductionInList M false))
    (computableInPolyTime_reductionInList M true))
    (computableInPolyTime_reductionWorkList M C d false))
    (computableInPolyTime_reductionWorkList M C d true)

theorem computableInPolyTime_reductionInstance {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : MultiTapeTM k Bool Q) (C d : ℕ) :
    ComputableInPolyTime (reductionInstance M C d) encBits encDFAIntersection :=
  computableInPolyTime_congr
    (encDFAIntersection_mk_polyTime
      (const (encOut := encNat) (Fintype.card (HistSym k Q)))
      (computableInPolyTime_reductionDFAs M C d))
    fun _ => rfl

end PaperLib
